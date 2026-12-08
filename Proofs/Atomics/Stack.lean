import ZigLean.Conc.RunResult
import Proofs.Atomics.Gen
import Proofs.Atomics.StackCode
import ZigLean.Mem.Witness

/-!
# `stackPush` over all schedules: a lock-free stack

`stackPush` of `examples/atomics` (the public translation) is an instance of the lock-free
stack's code (`StackCode`, `Proofs/Atomics/StackCode.lean`): `code` gives the translation's names
and its code equations. The results are the generic ones (`StackCode.run_spec`,
`StackCode.run_safe`): the result is 120 or 210 under every schedule (`stackPush_spec`), and no
schedule gives an error (`stackPush_safe`). The protocol and its invariant are
`Proofs/Atomics/StackInv.lean`.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.Full Atomics

namespace Atomics.Stack

/-- `stackPush`'s generated code is the lock-free stack's (`StackCode`). -/
def code : StackCode Tgt where
  sw := .push
  pushOf
    | .push p => some p
    | _ => none
  σp := pushLocals
  hOf s := s.h
  setH v s := { s with h := v }
  Ep := pushExit
  pret := .ret
  pstop := .br11
  prep := .rep12
  pagain := push.again12
  pbody := push.loop12
  pbody_eq _ := by
    simp only [push.loop12, StackCode.bodyOf, bind_assoc, pure_bind, Norm.ite_bind]; rfl
  pk
    | .br11 => pure .ret
    | e => pure e
  pfin
    | .ret => pure ()
    | _ => throw .panic
  push := push
  push_eq _ := by simp only [push, StackCode.pusherOf, bind_assoc, pure_bind]; rfl
  dispatch := dispatch
  dispatch_eq tgt p h := by cases tgt <;> cases h; rfl
  AV := atomic_Value_u32
  avInit := atomic_Value_u32_init
  av0 := ⟨0⟩
  avInit_zero := rfl
  av0_bytes := by decide +kernel
  σ := stackPushLocals
  init a b c := { (default : stackPushLocals) with s := a, c1 := b, c2 := c }
  sOf l := l.s
  c1Of l := l.c1
  c2Of l := l.c2
  E := stackPushExit
  ret := .ret
  Stk := Stack
  nextOf s := s.next
  tail := StackCode.tailPtrOf .ret
  tail_eq := .inl rfl
  fin
    | .ret v => pure v
    | _ => throw .panic
  main := stackPush
  main_eq := by
    simp only [stackPush, StackCode.mainOf, StackCode.tailPtrOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl

/-! ## The results -/

/-- **`stackPush` gives 120 or 210 under every schedule** (every oracle `o`, every `fuel`): both
nodes are on the stack, the top one first, then the other, then 0. -/
theorem stackPush_spec (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env dispatch fuel o stackPush (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 120 ∨ v = .ok 210 :=
  code.run_spec env henv h

/-- **No run of `stackPush` gives an error**: no data race on `next`, no out-of-bounds index, no
overflow, under every schedule. -/
theorem stackPush_safe (env : Env) (henv : env.spawn = .available) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o stackPush (mem0 σ)).run ≠ some (.error e) :=
  code.run_safe env henv

/-- One schedule completes: under the oracle that always picks option 0, the lock-free stack client returns 210 within
fuel 1000, from `mem0` with the translation's spawn policy. The kernel computes the run once the
loops on its path are unfolded by their defining equation (`docs/proof-tools.md`, concrete runs of
programs with loops). -/
theorem stackPush_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0) stackPush (mem0 σ)) = some 210 := by
  refine ⟨.fresh, ?_⟩
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

end Atomics.Stack
