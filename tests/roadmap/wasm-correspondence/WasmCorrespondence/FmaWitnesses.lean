import WasmCorrespondence.V0_16_0.FloatProofs
import WasmCorrespondence.V0_17_1.FloatProofs

/-!
# T05: operands on which a compiled `@mulAdd` has more than one result

For each version two facts next to each other: the translations of the targets that call `fmaf` have no
value, and the call's word (`fmaf_routine_word`) is not the word of the single rounding, which LLVM's
folding gives and which aarch64's translation returns. A theorem that gave these targets one word for
all operands was false of a build that folds the call.
-/

namespace WasmCorrespondence.FmaWitnesses

open Zig

/-- The word that the call of `fmaf` returns, for a rule of `FmaRule`. -/
def routineWord (rule : FmaRule) (a b c : BitVec 64) : Result (BitVec 64) :=
  rule.routine (Zig.Float.ofBits (a.setWidth 32)) (Zig.Float.ofBits (b.setWidth 32))
    (Zig.Float.ofBits (c.setWidth 32)) >>= f32Word

/-- **Zig 0.16.0**, a normal result: `fmaf` gives `0x3f800000`, one rounding `0x3f800001`. -/
theorem v0_16_0 :
    V0_16_0.X64.f32_fma 0x3f800001 0x3f7fffff 0x28000001 = throw .unspecified ∧
      V0_16_0.Wasm32.f32_fma 0x3f800001 0x3f7fffff 0x28000001 = throw .unspecified ∧
      V0_16_0.Wasi.f32_fma 0x3f800001 0x3f7fffff 0x28000001 = throw .unspecified ∧
      routineWord .routine 0x3f800001 0x3f7fffff 0x28000001 = pure 0x3f800000 ∧
      V0_16_0.A64.f32_fma 0x3f800001 0x3f7fffff 0x28000001 = pure 0x3f800001 := by
  refine ⟨(V0_16_0.FloatProofs.meets .x64).f32_fma_witnesses.1,
    (V0_16_0.FloatProofs.meets .wasm32).f32_fma_witnesses.1,
    (V0_16_0.FloatProofs.meets .wasi).f32_fma_witnesses.1, ?_,
    (V0_16_0.FloatProofs.meets .a64).f32_fma_witnesses.1⟩
  rw [routineWord, fmaf_routine_word, f32Word, (FmaRule.eval_witnesses .routine).1]; rfl

/-- **Zig 0.17.1**, a subnormal result: `fmaf` gives `0x00400002`, one rounding `0x00400001`. -/
theorem v0_17_1 :
    V0_17_1.X64.f32_fma 0x1a000001 0x19fffffe 0x00400001 = throw .unspecified ∧
      V0_17_1.Wasm32.f32_fma 0x1a000001 0x19fffffe 0x00400001 = throw .unspecified ∧
      V0_17_1.Wasi.f32_fma 0x1a000001 0x19fffffe 0x00400001 = throw .unspecified ∧
      routineWord .routine017 0x1a000001 0x19fffffe 0x00400001 = pure 0x00400002 ∧
      V0_17_1.A64.f32_fma 0x1a000001 0x19fffffe 0x00400001 = pure 0x00400001 := by
  refine ⟨(V0_17_1.FloatProofs.meets .x64).f32_fma_witnesses.2,
    (V0_17_1.FloatProofs.meets .wasm32).f32_fma_witnesses.2,
    (V0_17_1.FloatProofs.meets .wasi).f32_fma_witnesses.2, ?_,
    (V0_17_1.FloatProofs.meets .a64).f32_fma_witnesses.2⟩
  rw [routineWord, fmaf_routine_word, f32Word, (FmaRule.eval_witnesses .routine017).2]; rfl

end WasmCorrespondence.FmaWitnesses
