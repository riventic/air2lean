import EventReuse.GroupSpec
import Proofs.Shared.GroupRounds.Code

/-!
# A wait group used twice, under every schedule

`group.zig`'s `twice` in the translations of 0.14.1 and 0.15.2 is an instance of `GroupTwiceCode`
(`Proofs/Shared/GroupRounds/Code.lean`: the client's protocol and walks, for every implementation of the
mutex, wait-group and event contracts). Its `Thread.WaitGroup` is `GroupSpec.waitGroup`, the contract
with `reset` and `isDone`. The file supplies the generated names and the code equations only.
-/

namespace EventReuse.GroupClient

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn EventReuse.Group EventReuse.GroupSpec
open Zig.GroupRounds Threadsync.WG

/-- `twice`'s match on its exit. -/
def finTwice : twiceExit → ConcM Tgt (Except ErrName (BitVec 32))
  | .ret v => pure v
  | _ => throw .panic

/-- The `Tally`'s start value, which `main` stores. -/
abbrev tallyInit : Tally :=
  { wg := { state := { raw := 0 }, event := { impl := { state := { raw := 0 } } } },
    m := mutexCode.mutexOf 0,
    v := 0 }

/-- `main` after the second spawn's block: its match on the block's exit. -/
def rest [Zig.Os.HasEnv] (p : Ptr) (t : ThreadId) : twiceExit → CM Tgt twiceLocals twiceExit
  | .br26 u => GroupTwiceCode.tailOf Thread_WaitGroup_wait (fun x : Tally => x.v) twiceExit.ret p t u
  | e => pure e

theorem twice_eq [Zig.Os.HasEnv] :
    twice = GroupTwiceCode.mainOf Tgt.task tallyInit Thread_WaitGroup_startMany Thread_WaitGroup_wait
      Thread_WaitGroup_reset Thread_WaitGroup_isDone Thread_ResetEvent_isSet debug_assert twiceExit.ret
      twiceExit.br26 rest finTwice (fun p => { (default : twiceLocals) with s := p }) (fun s => s.s) := by
  simp only [twice, GroupTwiceCode.mainOf, pure_bind]
  rfl

/-- `twice`'s generated code is `GroupTwiceCode`'s. -/
def code [Zig.Os.HasEnv] : GroupTwiceCode Tgt where
  M := mutex
  Wg := waitGroup
  Ev := resetEventR
  c_ok := by decide
  asrt := debug_assert
  μT := Tally
  zT := tallyInit
  zT_bytes := by decide +kernel
  nOf t := t.v
  size_eq := rfl
  -- the `Tally`'s decode from its fields' (`Enc.record_decode_of_reads`)
  decode ha hb hc hd := ⟨_, Enc.record_decode_of_reads
    (.cons (Enc.record_decodeAt_of_reads
      (.cons ((Enc.decodeAt_extract rfl (by decide)).trans
          (Enc.record_decodeAt_last rfl (by decide) (Enc.decodeAt_int (by decide) ha)))
        (.last ((Enc.decodeAt_extract rfl (by decide)).trans
          (Enc.record_decodeAt_last rfl (by decide) (Enc.record_decodeAt_last rfl (by decide)
            (Enc.record_decodeAt_last rfl (by decide) (Enc.decodeAt_int (by decide) hb))))))))
    (.cons (Enc.record_decodeAt_last rfl (by decide) (Enc.record_decodeAt_last rfl (by decide)
        (Enc.record_decodeAt_last rfl (by decide) (Enc.decodeAt_int (by decide) hc))))
      (.last (Enc.decodeAt_int (by decide) hd)))), rfl⟩
  sw := Tgt.task
  taskOf | .task p => some p
  FT := { σ := taskLocals, E := taskExit, ret := .ret, fin := fun | .ret => pure () }
  task := task
  task_eq _ := by simp only [task, ThreadWaitGroupCode.taskFn, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt; cases h; rfl
  main := twice
  main_eq := ⟨twiceLocals, twiceExit, .ret, .br26, rest, finTwice, _, _, twice_eq,
    fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- **`group.zig`'s `twice` gives 2 under every schedule** (every oracle `o`, every `fuel`). -/
theorem twice_spec [Zig.Os.HasEnv] (env : Env) (henv : env.spawn = .available) {σ : Placement}
    {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o twice (mem0 σ)).run = some (.ok (v, m))) : v = .ok 2 :=
  code.run_spec env henv (gs := []) (by decide) (.sep Persistent.emp .emp .emp) h

/-- **No run of `twice` gives an error** other than a stack overflow, under every schedule: no data
race, no deadlock at a futex, no failed assertion on `isDone` or `isSet`, no panic. -/
theorem twice_safe [Zig.Os.HasEnv] (env : Env) (henv : env.spawn = .available) {σ : Placement}
    {fuel : Nat} {o : Nat → Nat} {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o twice (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv (gs := []) (by decide) (.sep Persistent.emp .emp .emp) he

end EventReuse.GroupClient
