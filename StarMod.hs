import Text.ParserCombinators.ReadP
  ( ReadP
  , get
  , char
  , string
  , munch
  , munch1
  , skipSpaces
  , skipMany
  , between
  , chainl1
  , many
  , eof
  , (<++)
  , readP_to_S
  )
import Data.List (map , uncons , intercalate)
import Data.Set
  ( Set
  , empty
  , singleton
  , insert
  , member
  , union
  , unions
  , toList
  )
import Data.Char (isAlphaNum)
import Data.Functor (($>))
import Control.Applicative ((*>), liftA2)
import Control.Monad (guard)
import System.Environment (getArgs)
import System.FilePath (splitExtension)
import System.Process (callCommand)

type Name = String
type Ctxt = Set Name

data Expr
  = Star
  | Var Name
  | Lam Name Expr Expr
  | Pi Name Expr Expr
  | App Expr Expr
  deriving (Show)

data Stmt
  = Decl Name Expr
  | Defn Name [Expr] Expr
  | Prf Name Expr
  | Dedukti String
  deriving (Show)

type Prog = [Stmt]

-- PARSING

commentP :: ReadP ()
commentP = char '{' *> close 1 where
  close 0 = pure ()
  close n = do
    munch $ liftA2 (&&) (/= '{') (/= '}')
    c <- get
    case c of
      '{' -> close (n + 1)
      '}' -> close (n - 1)

spaces :: ReadP ()
spaces = skipSpaces *> skipMany (commentP *> skipSpaces)

token :: String -> ReadP String
token s = string s <* spaces

parenP :: ReadP a -> ReadP a
parenP = between (token "(") (token ")")

nameP :: ReadP Name
nameP = do
  name <-
    (munch1 $ liftA2 (||) isAlphaNum (== '_'))
    <* spaces
  guard $ not $ elem name
    [ "PI"
    , "TERM"
    , "TYPE"
    , "DCL"
    , "DEF"
    , "PRF"
    , "DKT"
    ]
  return name

starP :: ReadP Expr
starP = token "⋆" $> Star

varP :: ReadP Expr
varP = Var <$> nameP

patternP :: ReadP Expr
patternP = varP <++ parenP (chainl1 (varP <++ patternP) (pure App))

piP :: ReadP Expr
piP = do
  token "Π"
  x <- nameP
  token "∶"
  a <- exprP
  token "→"
  b <- exprP
  return $ Pi x a b

lambdaP :: ReadP Expr
lambdaP = do
  token "λ"
  x <- nameP
  token "∶"
  a <- exprP
  token "⇒"
  m <- exprP
  return $ Lam x a m

exprP :: ReadP Expr
exprP = lambdaP <++ piP <++ chainl1 exprP' (pure App) where
  exprP' = starP <++ varP <++ parenP exprP

declP :: ReadP Stmt
declP = do
  token "DCL "
  x <- nameP
  token ":"
  a <- exprP
  return $ Decl x a

defnP :: ReadP Stmt
defnP = do
  token "DEF "
  x <- nameP
  args <- many patternP
  spaces
  token "="
  a <- exprP
  return $ Defn x args a

prfP :: ReadP Stmt
prfP = do
  token "PRF "
  x <- nameP
  token "="
  p <- exprP
  return $ Prf x p

dktP :: ReadP Stmt
dktP = token "DKT " *> (Dedukti <$> munch (/= '\n')) <* spaces

stmtP :: ReadP Stmt
stmtP = declP <++ defnP <++ prfP <++ dktP

progP :: ReadP Prog
progP =
  spaces *> many stmtP <* eof

parse :: String -> Maybe Prog
parse s =
  case readP_to_S progP s of
    [(prog, "")] -> Just prog
    _ -> Nothing

-- SERIALIZE

fvs :: Ctxt -> Expr -> Set Name
fvs ctxt = go where
  go Star = empty
  go (Var x) =
    if member x ctxt || x == "_"
    then empty
    else singleton x
  go (App m n) = union (go m) (go n)
  go _ = empty -- DUMB WILL FIX (MAYBE)

serializeExpr :: Expr -> String
serializeExpr = go where
  go Star = "STAR"
  go (Var x) = x
  go (Lam x a b) = "(" ++ x ++ " => " ++ go b ++ ")"
  go (Pi x a b) = "(PI " ++ go a ++ " (" ++ x ++ " => " ++ go b ++ "))"
  go (App m n) = "(" ++ go m ++ " " ++ go n ++ ")"

serializeFvs :: Set Name -> String
serializeFvs fvs = "[" ++ intercalate ", " (toList fvs) ++ "]"

serializeStmt :: Ctxt -> Stmt -> String
serializeStmt ctxt = go where
  go (Decl x e) = "def " ++ x ++ " : TERM " ++ serializeExpr e ++ "."
  go (Defn x args e) =
    serializeFvs (unions (map (fvs ctxt) args))
    ++ " " ++ x ++ " "
    ++ intercalate " " (map serializeExpr args)
    ++ " --> "
    ++ serializeExpr e
    ++ "."
  go (Dedukti line) = line
  go (Prf x e) =
    go (Defn x [] e) ++ "\n"
    ++ "#PRINT \"\".\n"
    ++ "#PRINT \"Checking " ++ x ++ "...\".\n"
    ++ "#EVAL " ++ x ++ "."
    ++ "#PRINT \"DONE!\"."

serialize :: Prog -> String
serialize p = unlines (reverse lines) where
  (lines, _, _) = go ([], empty, p)

  go :: ([String], Set Name, Prog) -> ([String], Set Name, Prog)
  go (out, ctxt, []) = (out, ctxt, [])
  go (out, ctxt, Decl x e : stmts) =
    go (serializeStmt ctxt (Decl x e) : out, insert x ctxt, stmts)
  go (out, ctxt, Defn x args e : stmts) =
    go (serializeStmt ctxt (Defn x args e) : out, ctxt, stmts)
  go (out, ctxt, Prf x e : stmts) =
    go (serializeStmt ctxt (Prf x e) : out, ctxt, stmts)
  go (out, ctxt, Dedukti line : stmts) =
    go (line : out, ctxt, stmts)

header :: String
header = unlines
  [ "TYPE : Type."
  , "def TERM : TYPE -> Type."
  , ""
  , "def STAR : TYPE."
  , "[] TERM STAR --> TYPE."
  , ""
  , "PI : a : TYPE -> b : (TERM a -> TYPE) -> TYPE."
  , "[a, b] TERM (PI a b) --> x : TERM a -> TERM (b x)."
  ]

-- MAIN

main :: IO ()
main = do
  args <- getArgs
  case uncons args of
    Just (file, _) -> do
      progStr <- readFile file
      case parse progStr of
        Just prog -> do
          let target = (fst $ splitExtension file) ++ ".dk"
          let dProg = header ++ "\n" ++ (serialize prog)
          writeFile target dProg
          callCommand $ "dk check " ++ target -- ++ " && rm " ++ target
        Nothing -> putStrLn "Parse Error..."
    Nothing -> putStrLn "No file given..."
