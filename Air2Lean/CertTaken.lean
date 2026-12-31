import Air2Lean.SemModels

/-!
# Registry models that a program calls through their address alone

The equation of a registry model (`Sem.modelCall_of_ext`) is over the types of its calls. A model with a direct call
has them from its first one. The program can also only take the address of the model's function (`&ext_visit`, a field
of a vtable, a callback argument): then the exported signature of the address's function type (`Func.fnTypes`) has them,
as `Program.callRet?` has the result (`Program.takenRet?`). The generated code calls the model with the values of the
same types, since a call through a pointer coerces its arguments to the parameter types.

A signature without the types (`auto`, a parameter whose type the call decides, variable arguments) gives no
equation, and neither does a function type whose result no type table has whole.
-/

namespace Air2Lean.Sem

/-- `callRet?` for a name without a direct call: the first function whose type table has the result of the signature is
the one at `i`. `tns`: the function types of the name's address. -/
theorem callRet?_of_taken {p : Prog} {name : String} {tns : List String} {i : Nat} {f : Func} {t : TyId}
    (hd : (p.funcs.toList.all fun f => (callTy? f name).isNone) = true) (hn : p.takenTys name = tns)
    (hi : (p.funcs.toList.map fun f => tns.findSome? f.sigRet?).findIdx? (·.isSome) = some i)
    (hf : p.funcs.toList[i]? = some f) (ht : tns.findSome? f.sigRet? = some t) :
    p.callRet? name = some (f, t) := by
  have hnone : p.directRet? name = none := by
    rw [directRet?_callTy, List.findSome?_eq_none_iff]
    intro g hg
    rw [Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hd g hg)]
    rfl
  rw [Program.callRet?, hnone, Program.takenRet?, hn, ← Array.findSome?_toList]
  exact firstRet_of (ty? := fun f => tns.findSome? f.sigRet?) hi hf ht

end Air2Lean.Sem

namespace Air2Lean.Certificate

/-- Has the program a direct call of `name`? -/
def calledDirectly (program : Program) (name : String) : Bool := (program.directRet? name).isSome

/-- The parameter types of `name` in the type table of `f`, the function of `Program.takenRet?`: those of the signature
that gives the result. -/
def takenParams (program : Program) (f : Func) (name : String) : Except String (Array TyId) := do
  let some tn := (program.takenTys name).find? (f.sigRet? · |>.isSome)
    | throw "a registry model without a direct call and without a signature"
  let some sig := f.fnTypes.find? fun (s : FnSig) => f.types[s.ty]? == some (.other tn)
    | throw "a registry model without a direct call and without a signature"
  if sig.varargs then throw "a registry model without a direct call that takes variable arguments"
  sig.params.mapM fun p => match p.ty with
    | some t => if p.isComptime then throw "a registry model with a comptime parameter" else pure t
    | none => throw "a registry model without a direct call and with a parameter whose type its calls decide"

/-- The proof that the calls of `name` have the type of the signature in the function at `source` of the program. -/
def takenType (program : Program) (name : String) (source : Nat) : String :=
  s!"callRet?_of_taken (tns := [{", ".intercalate ((program.takenTys name).map String.quote)}]) (i := {source}) " ++
    "(by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)"

end Air2Lean.Certificate
