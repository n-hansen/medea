{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE DeriveAnyClass #-}
{-# LANGUAGE DeriveDataTypeable #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE DerivingStrategies #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE GeneralizedNewtypeDeriving #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE MultiWayIf #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE Trustworthy #-}
{-# LANGUAGE TupleSections #-}

module Data.Medea.DetailedValidate
  ( ValidatedJSON',
    validate',
  ) where

import Control.Applicative (Alternative (..))
import Control.Comonad (extract)
import Control.Comonad.Cofree (Cofree (..))
import Control.DeepSeq (NFData (..))
import Control.Monad (unless)
import Control.Monad.Except (MonadError (..))
import Control.Monad.IO.Class (MonadIO (..))
import Control.Monad.RWS.Strict (RWS, rws, evalRWS, runRWS)
import Control.Monad.Reader (MonadReader, asks)
import Control.Monad.State.Strict (MonadState (..), gets)
import Data.Aeson (Array, Object, Value (..), eitherDecodeStrict)
import qualified Data.Aeson.Key as AK
import qualified Data.Aeson.KeyMap as KM
import qualified Data.ByteString as BS
import Data.ByteString (ByteString)
import Data.Can (Can (..))
import Data.Coerce (coerce)
import Data.Data (Data)
import Data.Either (isRight)
import Data.Foldable (asum, traverse_)
import Data.Functor (($>))
import Data.Hashable (Hashable (..))
import qualified Data.Map.Strict as M
import Data.Medea
  ( ValidationError(..),
    SchemaInformation(..),
  )
import Data.Medea.Analysis (ArrayType (..), CompiledSchema (..), TypeNode (..), arrayBounds)
import Data.Medea.JSONType (JSONType (..), typeOf)
import Data.Medea.Loader
  ( LoaderError (..),
    buildSchema,
    loadSchemaFromFile,
    loadSchemaFromHandle,
  )
import Data.Medea.Parser.Primitive (Identifier (..), ReservedIdentifier (..), identFromReserved)
import Data.Medea.Parser.Types (ParseError (..))
import Data.Medea.Schema (Schema (..))
import Data.Medea.ValidJSON (ValidJSONF (..))
import qualified Data.Set as S
import Data.Set.NonEmpty
  ( NESet,
    dropWhileAntitone,
    findMin,
    member,
    singleton,
  )
import Data.Text (Text)
import Data.These (These(..))
import qualified Data.Vector as V
import GHC.Generics (Generic)
import System.IO (Handle)
import Witherable (catMaybes)


type ValidatedJSON' = Cofree ValidJSONF (Either ValidationError SchemaInformation)

newtype ValidationM a = ValidationM
  { runValidationM ::
      RWS
        Schema
        ()
        (NESet TypeNode, Maybe Identifier)
        a
  }
  deriving newtype
    ( Functor,
      Applicative,
      Monad,
      MonadReader Schema,
      MonadState (NESet TypeNode, Maybe Identifier)
    )

type ValidationComp = ValidationM ValidatedJSON'

instance Semigroup ValidationComp where
  ValidationM comp1 <> ValidationM comp2 = ValidationM . rws $ go
    where
      go r s = case runRWS comp1 r s of
        lhs@(Right _ :< _, _, ()) -> lhs
        lhs@(Left _ :< _, _, ()) -> case runRWS comp2 r s of
          rhs@(Right _ :< _, _, ()) -> rhs
          (Left _ :< _, _, ()) -> lhs

instance Monoid ValidationComp where
  mempty = ValidationM . rws $ \_ s -> (Left EmptyError :< NullF, s, ())


validate' :: Schema -> ByteString -> Either String ValidatedJSON'
validate' scm bs = go <$> eitherDecodeStrict bs
  where
    go v = fst . evalRWS (runValidationM . checkTypes $ v) scm $ (initialSet, Nothing)
    initialSet = singleton . CustomNode . identFromReserved $ RStart


succeedV :: SchemaInformation -> ValidJSONF ValidatedJSON' -> ValidationComp
succeedV scm val = pure $ Right scm :< val

failV :: ValidationError -> ValidJSONF ValidatedJSON' -> ValidationComp
failV err = pure . (Left err :<)

checkTypes :: Value -> ValidationComp
checkTypes v = checkAny v <> checkPrim v <> checkCustoms v

checkAny :: Value -> ValidationComp
checkAny v = do
  minNode <- gets (findMin . fst)
  case minNode of
    AnyNode -> succeedV AnySchema $ AnythingF v
    _ -> failV EmptyError $ AnythingF v

checkPrim :: Value -> ValidationComp
checkPrim v = do
  (nodes, par) <- get
  if not $ member (PrimitiveNode . typeOf $ v) nodes
    then (failV (NotOneOfOptions v) $ AnythingF v)
    else case v of
    Null -> succeedV NullSchema NullF
    Bool b -> succeedV BooleanSchema $ BooleanF b
    Number n -> succeedV NumberSchema $ NumberF n
    String s -> case par of
      -- if we are checking a dependent string, we match against the supplied
      -- values
      Nothing -> succeedV StringSchema $ StringF s
      Just parIdent -> do
        scm <- lookupSchema parIdent
        let validVals = stringVals scm
        if
            | V.length validVals == 0 -> succeedV StringSchema $ StringF s
            | s `V.elem` validVals ->  succeedV StringSchema $ StringF s
            | otherwise -> failV (NotOneOfOptions v) $ AnythingF v
    Array arr -> case par of
      Nothing -> do
        put (anySet, Nothing)
        succeedV ArraySchema . ArrayF =<< traverse checkTypes arr
      Just parIdent -> checkArray arr parIdent
    Object obj -> case par of
      -- Fast path (no object spec)
      Nothing -> do
        put (anySet, Nothing)
        succeedV ObjectSchema . ObjectF =<< traverse checkTypes obj
      Just parIdent -> checkObject obj parIdent

checkArray :: Array -> Identifier -> ValidationComp
checkArray arr parIdent = do
  scm <- lookupSchema parIdent
  let arrLen = fromIntegral . V.length $ arr
      lenCheck = case arrayBounds scm of
        Non -> True -- no bounds, so any array will do
        One lo -> arrLen >= lo
        Eno hi -> arrLen <= hi
        Two lo hi -> arrLen >= lo && arrLen <= hi
  if not lenCheck
    then failV outOfBounds (AnythingF $ Array arr)
    else do
    let valsAndTypes = pairValsWithTypes . arrayTypes $ scm
    checkedArray <- traverse go valsAndTypes
    if V.all (isRight . extract) checkedArray
      then succeedV ArraySchema $ ArrayF checkedArray
      else failV NestedError $ ArrayF checkedArray
  where
    outOfBounds = OutOfBoundsArrayLength (textify parIdent) . Array $ arr
    pairValsWithTypes = \case
      Nothing -> (,AnyNode) <$> arr
      Just (ListType node) -> (,node) <$> arr
      Just (TupleType nodes) -> V.zip arr nodes
    go (val, typeNode) = do
      put (singleton typeNode, Nothing)
      checkTypes val

checkObject :: Object -> Identifier -> ValidationComp
checkObject obj parIdent = do
  scm <- lookupSchema parIdent
  let aligned = catMaybes $
                KM.alignWithKey
                (\k -> \case
                    This (_, optional) -> if optional
                      then Nothing
                      else Just $ Left (RequiredPropertyIsMissing (AK.fromText $ textify parIdent) k, NullF)
                    That val -> if additionalProps scm
                      then Just $ Right (val, additionalPropSchema scm)
                      else Just $ Left (AdditionalPropFoundButBanned (AK.fromText $ textify parIdent) k, AnythingF val)
                    These (typeNode, _) val ->
                      Just $ Right (val, typeNode)
                )
                (props scm)
                obj
  checkedObj <- traverse go aligned
  if all (isRight . extract) . KM.elems $ checkedObj
    then succeedV ObjectSchema $ ObjectF checkedObj
    else failV NestedError $ ObjectF checkedObj
  where
    go = either (uncurry failV) $ \(val, typeNode) -> do
      put (singleton typeNode, Nothing)
      checkTypes val

checkCustoms :: Value -> ValidationComp
checkCustoms v = do
  -- Here we drop all non-custom nodes
  customNodes <- gets (dropWhileAntitone (not . isCustom) . fst)
  mconcat . fmap checkCustom . S.toList $ customNodes
  where
    checkCustom = \case
      CustomNode ident -> do
        neighbourhood <- typesAs <$> lookupSchema ident
        put (neighbourhood, Just ident)
        fmap ($> (UserDefined . textify $ ident)) <$> checkTypes v
      -- TODO: Implement a safer filter to avoid having this.
      _ -> error "Implementation error" -- TODO safely handle -- failWith . ImplementationError $ "Unreachable code: these nodes must be custom."

lookupSchema :: (MonadReader Schema m) => Identifier -> m CompiledSchema
lookupSchema ident = do
  x <- asks $ M.lookup ident . compiledSchemata
  case x of
    Just scm -> pure scm
    Nothing -> error "Implementation error" -- TODO safely handle -- throwError . ImplementationError $ "Unreachable state: We should be able to find this schema"

anySet :: NESet TypeNode
anySet = singleton AnyNode

textify :: Identifier -> Text
textify (Identifier t) = t

isCustom :: TypeNode -> Bool
isCustom (CustomNode _) = True
isCustom _ = False
