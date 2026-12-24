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

/-- The targets that `both` spawns. -/
def Pair : Tgt → Prop
  | .publish _ | .raise _ => True
  | _ => False

/-- `publish` spawns nothing. -/
theorem publish_targets (p : Zig.Ptr) (v : BitVec 32) :
    LeOnM Pair (SpawnAvailable0171.publish p v) (SpawnAvailable0171.publish p v) := by
  unfold SpawnAvailable0171.publish
  refine .bind (LeOnS.run' ?_ _) fun e => ?_
  · repeat first
      | exact .pure _
      | exact .spawnC (P := Pair) trivial
      | exact .joinC _
      | exact .callRC _
      | exact LeOnS.liftM _
      | exact LeOnS.liftR _
      | exact LeOnS.pickMC _ _
      | refine .bind ?_ fun _ => ?_
      | split
  · split <;> first | exact .pure _ | exact LeOnM.throw _

/-- `raise` spawns nothing. -/
theorem raise_targets (p : Zig.Ptr) (v : BitVec 32) :
    LeOnM Pair (SpawnAvailable0171.raise p v) (SpawnAvailable0171.raise p v) := by
  unfold SpawnAvailable0171.raise
  refine .bind (LeOnS.run' ?_ _) fun e => ?_
  · repeat first
      | exact .pure _
      | exact .spawnC (P := Pair) trivial
      | exact .joinC _
      | exact .callRC _
      | exact LeOnS.liftM _
      | exact LeOnS.liftR _
      | exact LeOnS.pickMC _ _
      | refine .bind ?_ fun _ => ?_
      | split
  · split <;> first | exact .pure _ | exact LeOnM.throw _

theorem both_targets (p : Zig.Ptr) (v : BitVec 32) :
    LeOnM Pair (SpawnAvailable0171.both p v) (SpawnAvailable0171.both p v) := by
  unfold SpawnAvailable0171.both
  refine .bind (LeOnS.run' ?_ _) fun e => ?_
  · repeat first
      | exact .pure _
      | exact .spawnC (P := Pair) trivial
      | exact .joinC _
      | exact .callRC _
      | exact LeOnS.liftM _
      | exact LeOnS.liftR _
      | exact LeOnS.pickMC _ _
      | refine .bind ?_ fun _ => ?_
      | split
  · split <;> first | exact .pure _ | exact LeOnM.throw _

theorem dispatch_pair_eq : ∀ t, Pair t → dispatch program table concTable t = SpawnAvailable0171.dispatch t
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

/-- Every run of `both`, its two threads included. -/
theorem both_whole (p : Zig.Ptr) (v : BitVec 32) (env : Zig.Env) (fuel : Nat) (o : Nat → Nat) (m₀ : Zig.Mem) :
    Zig.Sched.run env (dispatch program table concTable) fuel o
        (runConc Tgt program table concTable "spawn_arms.both" [.ptr p, .int false 32 v]) m₀ =
      Zig.Sched.run env SpawnAvailable0171.dispatch fuel o
        (Value.ofExcept (fun _ => .void) <$> SpawnAvailable0171.both p v) m₀ :=
  program_eq Pair dispatch_pair_eq
    (fun
      | .publish (p, v), _ => (publish_targets p v).discard
      | .raise (p, v), _ => (raise_targets p v).discard)
    (both_run p v) ((both_targets p v).map _) env fuel o m₀

/-- A target of `relay`: what `relay` spawns. -/
def Relay : Tgt → Prop
  | .relay _ => True
  | _ => False

theorem relay_targets (p : Zig.Ptr) :
    LeOnM Relay (SpawnAvailable0171.relay p) (SpawnAvailable0171.relay p) := by
  unfold SpawnAvailable0171.relay
  refine .bind (.liftMem _) fun _ => ?_
  refine .bind (LeOnS.run' ?_ _) fun e => ?_
  · repeat first
      | exact .pure _
      | exact .spawnC (P := Relay) trivial
      | exact .joinC _
      | exact .callRC _
      | exact LeOnS.liftM _
      | exact LeOnS.liftR _
      | exact LeOnS.pickMC _ _
      | refine .bind ?_ fun _ => ?_
      | split
  · split <;> first | exact .pure _ | exact LeOnM.throw _

theorem dispatch_relay_eq : ∀ t, Relay t → dispatch program table concTable t = SpawnAvailable0171.dispatch t
  | .relay p, _ => by
    show (discard (runConc Tgt program table concTable "spawn_arms.relay" [.ptr p]) : Zig.ConcM Tgt Unit) = _
    rw [relay_run]
    exact Cert.discard_map _ _

/-- Every run of `relay`, with every thread of its chain. -/
theorem relay_whole (p : Zig.Ptr) (env : Zig.Env) (fuel : Nat) (o : Nat → Nat) (m₀ : Zig.Mem) :
    Zig.Sched.run env (dispatch program table concTable) fuel o
        (runConc Tgt program table concTable "spawn_arms.relay" [.ptr p]) m₀ =
      Zig.Sched.run env SpawnAvailable0171.dispatch fuel o
        ((fun _ => .void) <$> SpawnAvailable0171.relay p) m₀ :=
  program_eq Relay dispatch_relay_eq (fun | .relay p, _ => (relay_targets p).discard)
    (relay_run p) ((relay_targets p).map _) env fuel o m₀

end WholeProgram
