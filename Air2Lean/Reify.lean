import Lean.Elab.Deriving.ToExpr
import Air2Lean.Program

/-!
# Complete source-program terms

Certificates retain the complete original program, including instructions outside their
proof fragment. Constructor quotation follows the source datatypes automatically: adding
a field or an operation cannot silently substitute a default body or omit a graph edge.
The native printer is part of the existing translation correspondence trust boundary;
the resulting term and the canonically derived policy are checked by Lean.
-/

namespace Air2Lean.Reify

open Lean

deriving instance ToExpr for ZigVersion
deriving instance ToExpr for Endian
deriving instance ToExpr for FloatSemantics
deriving instance ToExpr for Dialect
deriving instance ToExpr for IoModel
deriving instance ToExpr for Ty
deriving instance ToExpr for Val
deriving instance ToExpr for ReduceOp
deriving instance ToExpr for ShuffleLane
deriving instance ToExpr for AsmOperand
deriving instance ToExpr for Mode
deriving instance ToExpr for ArithOp
deriving instance ToExpr for DivOp
deriving instance ToExpr for BitOp
deriving instance ToExpr for BitCountOp
deriving instance ToExpr for BitPermuteOp
deriving instance ToExpr for ShiftOp
deriving instance ToExpr for CmpOp
deriving instance ToExpr for FloatRoundOp
deriving instance ToExpr for LibmOp
deriving instance ToExpr for AtomicOrder
deriving instance ToExpr for RmwOp
deriving instance ToExpr for FastBin
deriving instance ToExpr for FastUn

deriving instance ToExpr for Op, SwitchCase, Inst
deriving instance ToExpr for SentinelItem
deriving instance ToExpr for Layout
deriving instance ToExpr for Global
deriving instance ToExpr for Identity.Record
deriving instance ToExpr for ExternDecl
deriving instance ToExpr for ExportDecl
deriving instance ToExpr for AbiPtrForm
deriving instance ToExpr for AbiPtrConv
deriving instance ToExpr for AbiCall
deriving instance ToExpr for NameBlocks
deriving instance ToExpr for ProjectionStep
deriving instance ToExpr for ConstProjection
deriving instance ToExpr for FnSigParam
deriving instance ToExpr for FnSig
deriving instance ToExpr for RawValues
deriving instance ToExpr for Func
deriving instance ToExpr for BuildProfile
deriving instance ToExpr for ModelFootprint
deriving instance ToExpr for ExternBinding
deriving instance ToExpr for JsonNumber

/-- JSON objects are quoted through their complete key/value contents, independently of
the parser's balanced-tree representation. No key or value is discarded. -/
private partial def jsonExpr (j : Json) : Expr :=
  let _ : ToExpr Json := { toExpr := jsonExpr, toTypeExpr := mkConst ``Json }
  match j with
  | .null => mkConst ``Json.null
  | .bool b => mkApp (mkConst ``Json.bool) (toExpr b)
  | .num n => mkApp (mkConst ``Json.num) (toExpr n)
  | .str s => mkApp (mkConst ``Json.str) (toExpr s)
  | .arr xs => mkApp (mkConst ``Json.arr) (toExpr xs)
  | .obj xs => mkApp (mkConst ``Json.mkObj) (toExpr xs.toList)

private instance : ToExpr Json where
  toExpr := jsonExpr
  toTypeExpr := mkConst ``Json

deriving instance ToExpr for ModelBinding

/-- The items that a list keeps in one constructor term (`splitList`): below the about 400 that Lean's compiler
takes, and above the 134 error codes of Linux, whose list `rfl` then compares without evaluating an append. -/
private def listChunk : Nat := 256

/-- A list literal of more than `listChunk` items as the first of them, `List.append`ed to the rest: a constructor
term is one level deeper for each item, and Lean's compiler has a recursion depth that no option raises. -/
private def splitList (e : Expr) : Option Expr := Id.run do
  let mut items := #[]
  let mut rest := e
  while items.size < listChunk do
    unless rest.isAppOfArity ``List.cons 3 do return none
    items := items.push rest.appFn!
    rest := rest.appArg!
  unless rest.isAppOf ``List.cons do return none
  let α := e.appFn!.appFn!.appArg!
  return mkApp3 (mkConst ``List.append [0]) α (items.foldr mkApp (mkApp (mkConst ``List.nil [0]) α)) rest

/-- Render constructor quotations with all term arguments explicit. The quotation API
supplies constructors, applications and literals; any unexpected expression is rejected,
not replaced by an inhabited value. Universe arguments are inferred from the explicit
types and values supplied by `ToExpr`. An application spine stays in one parenthesized
term so elaboration does not insert implicit arguments at an intermediate boundary.

Each argument starts a line of its own (inside the parentheses the layout means nothing to the
parser). On one line a function's term was up to 324 000 characters long, and Lean's `.ilean`
writer, which Lake runs for every module, converts each identifier's position by scanning its
line from the start: `Proofs/Iogroup/AirCert.lean` took 31 s to elaborate and 420 s with
`-i` (2026-11-24, x86_64-linux), 34 s with the same term one argument per line. -/
partial def term (e : Expr) (inApp : Bool := false) : Except String String :=
  if let some split := splitList e then term split inApp else
  match e with
  | .const n _ => pure ("@_root_." ++ n.toString)
  | .fvar x => pure x.name.toString  -- a definition of the certificate itself (`Reify.quote`)
  | .app f a => do
    let application := (← term f true) ++ "\n" ++ (← term a)
    pure (if inApp then application else "(" ++ application ++ ")")
  | .lit (.natVal n) => pure s!"(nat_lit {n})"
  | .lit (.strVal s) => pure s.quote
  | .mdata _ e => term e inApp
  | _ => throw "source-program quotation produced a non-constructor expression"

/-- Every field and instruction of an original function, including outside the semantic
certificate fragment. -/
def func (f : Func) : Except String String := term (toExpr f)

/-- Every instruction of a body, as `func` quotes it. -/
def body (insts : Array Inst) : Except String String := term (toExpr insts)

/-- Complete validated model bindings from the same translation invocation. Their symbol
projection participates in the canonical memory analysis, rather than a separate list of
policy flags supplied by a certificate. -/
def models (ms : Array ModelBinding) : Except String String := term (toExpr ms)

end Air2Lean.Reify
