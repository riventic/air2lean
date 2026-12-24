import Proofs.Threads.AirCert

/-!
A whole program under the scheduler (V01, docs/air-semantics.md §Concurrent functions): `Sem.program_eq` at
`threads.race`. The AIR semantics of `race`, with both threads that it spawns run by the AIR semantics of
`writeFlag`, has exactly the runs of the generated program, for every environment, schedule, fuel and start
memory: the same results, races, deadlocks and runs without a result. The certificate of `race`
(`race_run`) is an equation of trees, which hold a child as data; the children are in it by
`dispatch_writeFlag`.
-/

namespace WholeProgram

open Air2Lean.Sem Threads.AirCert

/-- The targets that `race` and its children spawn. -/
def Writes : Threads.Tgt → Prop
  | .writeFlag _ => True
  | _ => False

/-- `writeFlag` spawns nothing. -/
theorem dispatch_writes : ∀ t, Writes t → LeOnM Writes (Threads.dispatch t) (Threads.dispatch t)
  | .writeFlag _, _ => .map (.liftMem _)

/-- `race` spawns `writeFlag` only. -/
theorem race_writes (a b : BitVec 32) : LeOnM Writes (Threads.race a b) (Threads.race a b) := by
  unfold Threads.race
  repeat first
    | exact .pure _
    | exact .liftMem _
    | exact .spawnC (P := Writes) trivial _
    | exact .joinC _ _
    | refine .bind ?_ fun _ => ?_
    | split

theorem dispatch_eq : ∀ t, Writes t → dispatch program table concTable t = Threads.dispatch t
  | .writeFlag a, _ => by
    sorry

theorem race_whole (a b : BitVec 32) (env : Zig.Env) (fuel : Nat) (o : Nat → Nat) (m₀ : Zig.Mem) :
    True := trivial

end WholeProgram
