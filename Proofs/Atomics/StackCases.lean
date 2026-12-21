import Proofs.Atomics.Gen.V0_15_2.H_6c696e7578.Gen
import Proofs.Atomics.StackCode

/-!
# `stackPush` for each golden case with its own translation

The theorems of `Proofs/Atomics/Stack.lean`, with the same statements, over the committed module
of each golden case whose translation is not the public one (0.15.2 on Linux: the end of `main`
loads the whole `Stack` and indexes its `next`, `StackCode.tailValOf`). The case is an instance
of the lock-free stack's code (`StackCode`, `Proofs/Atomics/StackCode.lean`): its names, its code
equations and the decoding of its `Stack` type.
-/

open Zig Zig.Conc Zig.Conc.Proto

namespace Atomics.CaseContracts.V0_15_2.H_6c696e7578.Stack

open Atomics.Stack Atomics.Gen.V0_15_2.H_6c696e7578

/-- This translation's `Stack` has 16 bytes and decodes as the head and `next` (`StackDec`). -/
theorem stackDec : StackDec Stack (·.next) := by
  refine And.intro rfl ?_
  intro B v0 v1 v2 v3 h0 h1 h2 h3
  refine ⟨⟨⟨v0⟩, #v[v1, v2, v3]⟩, ?_, rfl⟩
  have hr : Array.range 3 = #[0, 1, 2] := rfl
  have e1 : Enc.size (BitVec 32) = 4 := rfl
  have e2 : Enc.size atomic_Value_u32 = 4 := rfl
  have e3 : Enc.size (Vector (BitVec 32) 3) = 12 := rfl
  simp only [Enc.decode, Enc.record, Enc.Parts.decode, Enc.decodeAt, Array.extract_extract, hr,
    Array.mapM_eq_mapM_toList]
  simp [e1, e2, e3, h0, h1, h2, h3]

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
  tail := StackCode.tailValOf (Stk := Stack) (·.next) .ret
  tail_eq := .inr ⟨Stack, inferInstance, (·.next), stackDec, rfl⟩
  fin
    | .ret v => pure v
    | _ => throw .panic
  main := stackPush
  main_eq := by
    simp only [stackPush, StackCode.mainOf, StackCode.tailValOf, bind_assoc, pure_bind,
      Norm.ite_bind]
    rfl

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

end Atomics.CaseContracts.V0_15_2.H_6c696e7578.Stack
