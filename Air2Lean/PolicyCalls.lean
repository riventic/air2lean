import Air2Lean.PolicyNames
import Air2Lean.Program

/-!
# The calls that a step policy certificate reads

Definitions only: the translator writes the certificate with them (`PolicyCert.lean`), and `PolicyEval.lean` proves what
they are.
-/

namespace Air2Lean.Eval

/-- The pairs of `fnRefs`, as they are found. -/
def refs (funcs : Array Func) : List (String × String) :=
  (funcs.toList.flatMap fun f => f.globals.toList.filterMap fun g =>
    match g.init with
    | some (.func name ..) => match forceNat g.ty fun i => f.types.toList[i]? with
      | some (.other tn) => some (tn, name)
      | _ => none
    | _ => none) ++
  funcs.toList.flatMap fun f => f.abiCalls.toList.filterMap fun c =>
    match c.via with
    | some tn => some (tn, c.callee)
    | none => none

/-- The calls of `f` in the call graph (`calleesOf`), before the names without a function and the repeated ones go. -/
def edges (f : Func) (refs : Array (String × String)) : Array String :=
  f.allInsts.flatMap (fun i => match i.op with
    | .call (.func nm _ spawnFn) _ => #[nm] ++ spawnFn.toArray
    | _ => #[]) ++ f.indirectCallees refs

end Air2Lean.Eval
