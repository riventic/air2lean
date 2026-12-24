import SpawnAvailable0171Cert

/-!
Whole programs under the scheduler (V01, docs/air-semantics.md §Concurrent functions): `Sem.program_eq` at
two functions of `tests/roadmap/spawn-arms`. The AIR semantics of the function, with every thread that it
or a child spawns run by the AIR semantics too, has exactly the runs of the generated program, for every
environment, schedule, fuel and start memory: the same results, races, deadlocks and runs without a
result.

* `both` starts two threads that run at the same time.
* `relay` spawns itself: a chain of threads of any length. Its certificate is not circular: the tree of
  `relay` has the child as data (`relay_run`), and the child enters by the dispatcher's equation.

`test_lean.py` (`check_spawns`) generates the program and its certificate.
-/

namespace WholeProgram

open Air2Lean.Sem SpawnAvailable0171.AirCert
open SpawnAvailable0171 (Tgt)

/-- The targets that `both`, `relay` and their children spawn. -/
def Spawned : Tgt → Prop
  | .publish _ | .raise _ | .relay _ => True
  | _ => False

/-- `both` and `relay` spawn only these targets, `publish` and `raise` none. -/
theorem spawned_targets (p : Zig.Ptr) (v : BitVec 32) :
    LeOnM Spawned (SpawnAvailable0171.publish p v) (SpawnAvailable0171.publish p v) ∧
    LeOnM Spawned (SpawnAvailable0171.raise p v) (SpawnAvailable0171.raise p v) ∧
    LeOnM Spawned (SpawnAvailable0171.both p v) (SpawnAvailable0171.both p v) ∧
    LeOnM Spawned (SpawnAvailable0171.relay p) (SpawnAvailable0171.relay p) := by
  unfold SpawnAvailable0171.publish SpawnAvailable0171.raise SpawnAvailable0171.both SpawnAvailable0171.relay
  refine ⟨?_, ?_, ?_, .bind (.liftMem _) fun _ => ?_⟩
  all_goals
    refine .bind (LeOnS.run' ?_ _) fun e => ?_
    · repeat first
        | exact .pure _
        | exact .spawnC (P := Spawned) trivial
        | exact .joinC _
        | exact .callRC _
        | exact LeOnS.liftM _
        | exact LeOnS.liftR _
        | exact LeOnS.pickMC _ _
        | refine .bind ?_ fun _ => ?_
        | split
    · split <;> first | exact .pure _ | exact LeOnM.throw _

/-- The two dispatchers run the same tree for each of them. -/
theorem dispatch_eq : ∀ t, Spawned t → dispatch program table concTable t = SpawnAvailable0171.dispatch t
  | .publish (p, v), _ => by
    show (discard (runConc Tgt program table concTable "spawn_arms.publish" [.ptr p, .int false 32 v]) :
      Zig.ConcM Tgt Unit) = _
    rw [publish_run]
    exact Cert.discard_map _ _
  | .raise (p, v), _ => by
    show (discard (runConc Tgt program table concTable "spawn_arms.raise" [.ptr p, .int false 32 v]) :
      Zig.ConcM Tgt Unit) = _
    rw [raise_run]
    exact Cert.discard_map _ _
  | .relay p, _ => by
    show (discard (runConc Tgt program table concTable "spawn_arms.relay" [.ptr p]) : Zig.ConcM Tgt Unit) = _
    rw [relay_run]
    exact Cert.discard_map _ _

theorem dispatch_targets : ∀ t, Spawned t →
    LeOnM Spawned (SpawnAvailable0171.dispatch t) (SpawnAvailable0171.dispatch t)
  | .publish (p, v), _ => (spawned_targets p v).1.discard
  | .raise (p, v), _ => (spawned_targets p v).2.1.discard
  | .relay p, _ => (spawned_targets p 0).2.2.2.discard

/-- Every run of `both`, its two threads included. -/
theorem both_whole (p : Zig.Ptr) (v : BitVec 32) (env : Zig.Env) (fuel : Nat) (o : Nat → Nat) (m₀ : Zig.Mem) :
    Zig.Sched.run env (dispatch program table concTable) fuel o
        (runConc Tgt program table concTable "spawn_arms.both" [.ptr p, .int false 32 v]) m₀ =
      Zig.Sched.run env SpawnAvailable0171.dispatch fuel o
        (Value.ofExcept (fun _ => .void) <$> SpawnAvailable0171.both p v) m₀ :=
  program_eq Spawned dispatch_eq dispatch_targets (both_run p v) ((spawned_targets p v).2.2.1.map _) env fuel o m₀

/-- Every run of `relay`, with every thread of its chain. -/
theorem relay_whole (p : Zig.Ptr) (env : Zig.Env) (fuel : Nat) (o : Nat → Nat) (m₀ : Zig.Mem) :
    Zig.Sched.run env (dispatch program table concTable) fuel o
        (runConc Tgt program table concTable "spawn_arms.relay" [.ptr p]) m₀ =
      Zig.Sched.run env SpawnAvailable0171.dispatch fuel o
        ((fun _ => .void) <$> SpawnAvailable0171.relay p) m₀ :=
  program_eq Spawned dispatch_eq dispatch_targets (relay_run p) ((spawned_targets p 0).2.2.2.map _) env fuel o m₀

end WholeProgram
