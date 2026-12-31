import Air2Lean.Reify

/-!
# The quoted functions of a program, with their equal parts written once

Each decoded function has its own table of types with their layouts. The tables of two functions of a program are
seldom equal, because a type names its parts by their places in the table, but most of their entries are: an
`Io.VTable` is in every function that passes an `Io`. Quoted whole (`Reify.func`), such a function has about 20,000 lines.

`quote` finds the terms that occur more than once in the quoted functions, outside their bodies, and gives each a
definition (`shared_<k>`), which the functions and the later definitions name. The definitions are ordinary ones, so a
function is still the constructor term of `Reify.func` by unfolding, and everything that evaluates it (the kernel,
`rfl`, `cbv`) does so. Only `simp` needs them by name (`Quoted.names`). A body stays whole: the proofs read it instruction
by instruction.
-/

namespace Air2Lean.Reify

open Lean

/-- The type of a term that may get a definition of its own: an array, or a constructor of this library's data types,
none of which has parameters. -/
private def sharedType? (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const ``List.toArray us => if e.getAppNumArgs == 2 then some (mkApp (mkConst ``Array us) (e.getArg! 0)) else none
  | .const n _ => if (`Air2Lean).isPrefixOf n.getPrefix && n.getPrefix != `Air2Lean then some (mkConst n.getPrefix) else none
  | _ => none

/-- The quoted functions of a program. -/
structure Quoted where
  /-- The definitions `shared_<k>` (name, type and term), each after those that it names. -/
  defs : Array (String × String × String) := #[]
  funcs : Array String := #[]

def Quoted.names (q : Quoted) : Array String := q.defs.map (·.1)

/-- The state of the count: how often a term is named by different terms, and its lines as `term` writes it. -/
private structure Count where
  uses : Std.HashMap Expr Nat := {}
  lines : Std.HashMap Expr Nat := {}

/-- One more use of `e`, with its lines; the terms in it are counted at its first use only. -/
private partial def count (e : Expr) : StateM Count Nat := do
  if e.getAppNumArgs == 0 then return 1
  let n := (← get).uses.getD e 0
  modify fun s => { s with uses := s.uses.insert e (n + 1) }
  if n > 0 then return (← get).lines.getD e 0
  let k ← e.getAppArgs.foldlM (init := 1) fun k a => return k + (← count a)
  modify fun s => { s with lines := s.lines.insert e k }
  return k

/-- A term of fewer lines stays where it is: a definition costs the elaborator more than such a term. -/
private def minLines : Nat := 24

/-- The definitions so far, each with the variable that stands for it in the terms (`term` writes its name). -/
private structure Write where
  names : Std.HashMap Expr Expr := {}
  defs : Array (String × String × String) := #[]

/-- `e` with its shared parts by name. `again`: a term around `e` occurs more than once and has no definition (it is
no `sharedType?`), so `e` does too, where `count` saw one use. -/
private partial def name (counts : Count) (e : Expr) (again : Bool := false) : ExceptT String (StateM Write) Expr := do
  if e.getAppNumArgs == 0 then return e
  if let some x := (← get).names[e]? then return x
  let again := again || counts.uses.getD e 0 > 1
  let type? := if again && counts.lines.getD e 0 ≥ minLines then sharedType? e else none
  let e' := mkAppN e.getAppFn (← e.getAppArgs.mapM (name counts · (again && type?.isNone)))
  let some type := type? | return e'
  let n := s!"shared_{(← get).defs.size}"
  let entry := (n, ← term type, ← term e')
  let x := .fvar ⟨.mkSimple n⟩
  modify fun s => { names := s.names.insert e x, defs := s.defs.push entry }
  return x

private def isBody (e : Expr) : Bool := e.isAppOfArity ``List.toArray 2 && (e.getArg! 0).isConstOf ``Inst

/-- The functions `funcs` as terms over the definitions of their shared parts. -/
def quote (funcs : Array Func) : Except String Quoted := do
  let es := funcs.map toExpr
  let counts := ((es.forM fun e : Expr => e.getAppArgs.forM fun a => do
    unless isBody a do discard <| count a).run {}).2
  let write : ExceptT String (StateM Write) (Array String) := es.mapM fun e : Expr => do
    term (mkAppN e.getAppFn (← e.getAppArgs.mapM fun a => if isBody a then pure a else name counts a))
  let (funcs, s) := write.run.run {}
  return { defs := s.defs, funcs := ← funcs }

end Air2Lean.Reify
