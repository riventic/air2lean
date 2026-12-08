-- Appended by check.sh to the freshly emitted translations of group_handles.zig and
-- future_handles.zig, before the `main` of each: every schedule and every choice of the
-- environment (the scheduler's choice tree, depth first), so a row that reads a model handle's
-- bytes must be `.unspecified` or `.illegal` in all of them, never a value.
open Zig

private def require (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

/-- Every result of `main` over all schedules (each choice of each turn), at most `cap` runs. -/
private partial def allOutcomes {Tgt α : Type} (dispatch : Tgt → ConcM Tgt Unit) (fuel cap : Nat)
    (main : ConcM Tgt α) (m0 : Mem) : Array (Option (Except Error α)) := Id.run do
  let mut out := #[]
  let mut todo : List (Array Nat) := [#[]]
  while !todo.isEmpty && out.size < cap do
    let pre := todo.head!
    todo := todo.tail!
    let (r, opts) := Sched.runTrace ⟨.any, .available⟩ dispatch fuel (fun i => pre.getD i 0) main m0
    out := out.push (r.map (·.map (·.1)))
    for i in [pre.size:opts.size] do
      for c in [1:opts[i]!] do
        todo := (pre ++ Array.replicate (i - pre.size) 0 |>.push c) :: todo
  return out

private def cap : Nat := 4000

/-- Every outcome of `x`; the search must finish below `cap` runs. -/
private def outcomes {Tgt α : Type} (what : String) (dispatch : Tgt → ConcM Tgt Unit) (m0 : Mem)
    (x : ConcM Tgt α) : IO (Array (Option (Except Error α))) := do
  let rs := allOutcomes dispatch 400 cap x m0
  require (!rs.isEmpty && rs.size < cap) s!"{what}: {rs.size} runs (the search did not finish)"
  pure rs

/-- No run of `x` gives a value: each ends with `.unspecified` or `.illegal`. -/
private def noValue {Tgt α : Type} (what : String) (dispatch : Tgt → ConcM Tgt Unit) (m0 : Mem)
    (x : ConcM Tgt α) : IO Unit := do
  let rs ← outcomes what dispatch m0 x
  require (rs.all fun r => r matches some (.error .unspecified) | some (.error .illegal))
    s!"{what}: a run of the model gave a value or another outcome for the handle's bytes"
  require (rs.any (· matches some (.error .unspecified))) s!"{what}: no run was .unspecified"

/-- Every run of `x` gives `v`. -/
private def always {Tgt α : Type} [BEq α] (what : String) (dispatch : Tgt → ConcM Tgt Unit)
    (m0 : Mem) (x : ConcM Tgt α) (v : α) : IO Unit := do
  let rs ← outcomes what dispatch m0 x
  require (rs.all fun r => match r with | some (.ok a) => a == v | _ => false)
    s!"{what}: a control did not give its native result"
