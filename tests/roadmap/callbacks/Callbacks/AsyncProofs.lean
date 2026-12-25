import Callbacks.Async
import CallbackModel
import ZigLean.External.Callback
import ZigLean.Mem.Run
import Proofs.Asm.Effects

/-!
# An asynchronous callback (E02, premise EXT-04)

`Callbacks/Async.lean` is the translation of `air-async/0.17.1` (`async_cb.zig`): `runBoth`
spawns a thread that calls a callback through a function pointer while the caller calls it on
another context. The program is concurrent, so the registry binding of `ext_visit` needs a
footprint, and the emitted model call first claims the context block for writing
(`Zig.External.claim`): a call on a context that another thread accesses without
synchronization is a race, `.illegal`, like any other conflicting access.

* `model_claims`: the bound model is `claim ctx .write *> visit`.
* `worker_eq`: the call is a step on shared state (`Zig.callSharedC`): the thread stops, then runs
  the model.
* `worker_spec`: from whatever memory the other threads left at that stop, a call that returns
  changes no block other than the context's and keeps the context live; the claim changes no block,
  the rest is the callback contract. The contract is an assumption about external code (EXT-04)
  that covers blocks only, so the statement is one about the step and not a `CTriple`, which would
  also owe that the callback leaves the thread table and the clocks alone.
-/

namespace AsyncProofs

open Zig Zig.External Callbacks.Async CallbackModel

theorem model_claims (ctx : Ptr) (x : BitVec 32) :
    air2lean_model_0 ctx x = (claim ctx .write *> visit (ctx, x)) := rfl

theorem visit_holds : visitCallback.Holds visit :=
  contract_weaker air2lean_model_0_evidence.1

theorem worker_eq (cb ctx : Ptr) (x : BitVec 32) :
    worker cb ctx x = (if cb = ⟨some 0, 0⟩ then
      ConcM.shared (air2lean_model_0 ctx x) >>= fun _ => pure () else throw .illegal) := by
  by_cases h : cb = ⟨some 0, 0⟩
  · subst h
    simp [worker, StateT.run'_eq, callSharedC, callC]
  · simp [worker, h, StateT.run'_eq]
    rfl

/-- A callback call in any thread, from the memory `before` in which the scheduler resumes it: the
context stays live and no other block changes. -/
theorem worker_spec {cb ctx : Ptr} {x : BitVec 32} {n : Nat} {start stopped before after : Mem}
    {rest : Unit → Mem → CoN Tgt (Unit × Mem) n}
    (stop : worker cb ctx x (n + 1) start = .sync .yield stopped rest)
    (run : rest () before = .leaf (some (.ok ((), after)))) :
    (Live before ctx → Live after ctx) ∧
      ∀ b, some b ≠ ctx.block → after.blocks[b]? = before.blocks[b]? := by
  rw [worker_eq] at stop
  split at stop
  · have stop : CoN.sync .yield start (fun _ m => (CoN.leaf ((air2lean_model_0 ctx x).run m)).bind
        fun (_, m') _ => .leaf (some (.ok ((), m')))) = CoN.sync .yield stopped rest := stop
    cases stop
    cases hA : (air2lean_model_0 ctx x).run before with
    | none => simp [hA, CoN.bind] at run
    | some r =>
      rcases r with e | ⟨r, m₁⟩
      · simp [hA, CoN.bind] at run
      · obtain rfl : m₁ = after := by simpa [hA, CoN.bind] using run
        obtain ⟨_, m₀, hc, hv⟩ := Asm.run_bind_ok (x := claim ctx .write)
          (f := fun _ => visit (ctx, x)) hA
        have hb := claim_blocks hc
        have hcall := CallbackContract.call visit_holds (cc := visitCallback) trivial hv
        refine ⟨fun hl => hcall.2.1 ?_, fun b hne => ?_⟩
        · obtain ⟨b, blk, h1, h2, h3⟩ := hl
          exact ⟨b, blk, h1, hb ▸ h2, h3⟩
        · rw [hcall.2.2 b hne (by simp [visitCallback]), hb]
  · cases stop

end AsyncProofs
