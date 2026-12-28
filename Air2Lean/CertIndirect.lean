import Air2Lean.Sem
import Air2Lean.SemTargets

/-!
# Certificates of calls through a function pointer

The generated call compares the pointer with the address of each function of its type, in the order of the
program's table, and ends in `throw .illegal`, or for an open type in the call of the environment's function
(`FCtx.lowerCall`). `Sem.callPtr` asks the program which
function the address is (`Program.fnAt`). The two meet in one generic theorem, `Program.fnAt_rows`: the
lookup is the chain of the table's rows. A certificate states its instance once per function and type of a
callee (`indirectFacts`), where the kernel evaluates the table; each arm is then a direct call, which the
call oracle of the certificate answers as every other call.

The table of `Program.fnTargets` bounds what a call through a pointer can reach, so the certified functions
are closed under those calls too (`Sem.callsIn`).
-/

namespace Air2Lean.Certificate

/-- The types of the pointers that `f` calls, each once, with the first call's instruction. -/
def indirectTys (f : Func) : List (InstId × TyId) :=
  (f.allInsts.toList.filterMap fun i => match i.op with
    | .call (.func ..) _ => none
    | .call (.inst k) _ => (f.allInsts.find? (·.id == k)).map fun j => (i.id, j.ty)
    | .call v _ => v.constTy?.map (i.id, ·)
    | _ => none).foldl (init := []) fun acc p => if acc.any (·.2 == p.2) then acc else acc ++ [p]

/-- Does `f` call through a function pointer? -/
def callsIndirect (f : Func) : Bool := f.allInsts.any fun i => match i.op with
  | .call (.func ..) _ => false
  | .call .. => true
  | _ => false

/-- The functions that the calls through a pointer in `f` can run (`Sem.callsIn`). -/
def indirectTargets (program : Program) (f : Func) : Array String :=
  if callsIndirect f then (program.fnTargets f).toArray else #[]

/-- Which parameters of `f` and is its result carried as bytes (`Sem.carriedTy?`)? -/
def carriedSig (f : Func) : Array Bool := (f.params.push f.ret).map fun t => (Sem.carriedTy? f t).isSome

/-- Why a call through a pointer in `f` has no certificate rule: it has no meaning (`Program.fnTypeReason`), or it
reaches functions of which only some take or return bytes, where the generated call converts per function. The
environment's functions of an open type take and return values. -/
def indirectReason (program : Program) (f : Func) : Except String Unit :=
  (indirectTys f).forM fun (id, t) => do
    if let some why := program.fnTypeReason f t then throw s!"inst {id}: {why}"
    let (rows, last) := (program.fnRowsAt f t).getD ([], none)
    let sigs := (rows.filterMap (·.2)).filterMap fun n => (program.funcs.find? (·.name == n)).map carriedSig
    if sigs.any (· != sigs.headD #[]) || (last.isSome && sigs.any (·.contains true)) then
      throw s!"inst {id}: a call through a pointer of functions of which only some carry a value as bytes"

/-- Per type of a called pointer, the lookup as the chain that the generated code is; and the functions that
the calls can run. `air`: the AIR of `f` in the certificate. -/
def indirectFacts (program : Program) (f : Func) (air : String) : Array String := Id.run do
  let mut out := #[]
  let mut names := []
  for (_, t) in indirectTys f do
    let some (rows, last) := program.fnRowsAt f t | continue
    let row (r : Nat × Option String) := s!"({r.1}, {match r.2 with | some n => s!"some {n.quote}" | none => "none"})"
    let arms := rows.map fun (b, name) =>
      s!"if q == (⟨some {b}, 0⟩ : Zig.Ptr) then {match name with | some n => s!"pure (_root_.Air2Lean.Callee.fn {n.quote})" | none => "throw .illegal"} else "
    names := names ++ [s!"{air}_fn{t}"]
    out := out ++ #[s!"/-- The function behind a pointer of the type {t} of `{f.name}`. -/",
      s!"theorem {air}_fn{t} (q : Zig.Ptr) : program.fnAt {air} (some {t}) q =",
      s!"    ({String.join arms}{match last with
        | some tn => s!"pure (_root_.Air2Lean.Callee.env {tn.quote})" | none => "throw .illegal"}) :=",
      s!"  _root_.Air2Lean.Program.fnAt_rows (rows := [{", ".intercalate (rows.map row)}]) (last := {match last with
        | some tn => s!"some {tn.quote}" | none => "none"}) (by decide +kernel) q"]
  unless callsIndirect f do return #[]
  let targets := (program.fnTargets f).map String.quote
  -- `↓`: before `simp` opens the function (`Certificate.localFacts`).
  return out ++ #[s!"theorem {air}_targets : program.fnTargets {air} = [{", ".intercalate targets}] := by decide +kernel",
    s!"attribute [local air_sem ↓] {air}_targets", s!"attribute [local air_sem] {" ".intercalate names}", ""]

end Air2Lean.Certificate

/-! The step of a call through a pointer, for the certificates' simp set. -/
attribute [air_sem] Air2Lean.Sem.callPtr Air2Lean.Sem.Value.asPtr
