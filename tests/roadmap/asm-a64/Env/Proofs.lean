import Env.Gen
import Proofs.Asm.Effects

/-!
# aarch64 environment reads (A02, premise ASM-05)

`Env/Gen.lean` is the translation of `env.zig` for aarch64-linux. Every `mrs` is one query of the
environment oracle, so nothing is known about its result, two reads are two answers, and a read
changes no byte. The hints around it have no effect.
-/

open Zig Zig.Asm

namespace Env

theorem elapsed_eq :
    elapsed = (envWord 64 >>= fun a => envWord 64 >>= fun b => pure (subWrap b a)) := by
  simp [elapsed, ticks, StateT.run'_eq, StateT.run_bind, callM, StateT.run_lift]

/-- Two reads of the counter, two answers: with the oracle `0, 1` the difference is `1`. -/
theorem elapsed_counter :
    (elapsed.run { arbitrary := #[0, 1] }).run =
      some (.ok (1, { arbitrary := #[0, 1], arbitraryNext := 2 })) := by
  rw [elapsed_eq]
  rfl

theorem threadPointer_eq : threadPointer = envWord 64 := by
  simp [threadPointer, StateT.run'_eq, callM, StateT.run_lift]

theorem isaFeatures_eq : isaFeatures = envWord 64 := by
  simp [isaFeatures, StateT.run'_eq, callM, StateT.run_lift]

/-- Every value is a possible answer: no constant and no fact about the CPU is assumed. -/
theorem isaFeatures_any (v : BitVec 64) :
    ∃ m m' : Mem, (isaFeatures.run m).run = some (.ok (v, m')) := by
  refine ⟨{ arbitrary := #[v.toNat] }, { arbitrary := #[v.toNat], arbitraryNext := 1 }, ?_⟩
  rw [isaFeatures_eq, envWord_run]
  simp

/-- A read changes no byte. -/
theorem threadPointer_reads {m m' : Mem} {v : BitVec 64} (locs : List Loc)
    (h : (threadPointer.run m) = pure (v, m')) : Frame locs m m' := by
  rw [threadPointer_eq] at h
  exact Frame.of_envWord_run locs h

/-- `yield` has no effect. -/
theorem pauseThen_eq (x : BitVec 64) : pauseThen x = pure x := by
  simp [pauseThen]

end Env
