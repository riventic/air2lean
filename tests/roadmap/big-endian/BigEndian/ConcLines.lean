import ZigLean

/-! T03: the result of a concurrent program under 24 scheduler oracles, as the native programs
print it (`BigEndian.Conc.<V>.<T>.Run`, `BigEndian.HeapWordRun.<V>.Diff`). -/

open Zig

namespace BigEndian.ConcLines

/-- The line of `x` under 24 scheduler oracles from the memory `m`: their common result (`f`
formats a value), or `schedule-dependent`. -/
def runAll {Tgt α : Type} (dispatch : Tgt → ConcM Tgt Unit) (m : Mem) (f : α → String)
    (x : ConcM Tgt α) : String :=
  let rs := (List.range 24).map fun seed =>
    match (Sched.run ⟨.any, .available⟩ dispatch 2000 (fun turn => seed + turn * 7) x m).run with
    | some (.ok (v, _)) => f v
    | some (.error e) => s!"error {repr e}"
    | none => "none"
  match rs with
  | r :: rest => if rest.all (· == r) then r else "schedule-dependent"
  | [] => "none"

def bv {n : Nat} (v : BitVec n) : String := toString v.toNat
def ebv {n : Nat} : Except ErrName (BitVec n) → String
  | .ok v => bv v
  | .error e => s!"error.{e}"

end BigEndian.ConcLines
