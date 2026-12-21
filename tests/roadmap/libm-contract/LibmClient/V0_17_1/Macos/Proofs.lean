import LibmClient.Logistic
import LibmClient.V0_17_1.Macos.Gen
import ZigLean.Sep.Full.AutoAll

/-!
`logistic` of this translation, for every `@exp` with the contract. The numbers are the bits of
`1.0` in each format.
-/

open Zig Zig.Full Zig.Full.FAssn Zig.LibmClient

namespace LibmClient.V0_17_1.Macos

theorem logistic32_total (C : LibmContract .exp .f32 (Zig.Float.libm libmImpl .exp)) (P : FAssn)
    (x : F32) :
    FTotalTriple P (StateT.lift (logistic32 x) : MemM F32) (fun r => ⟪LogisticSpec x r⟫ ⋆ P) := by
  have h1 : (Zig.Float.ofBits 1065353216#32 : F32).toRat? = some 1 := by decide +kernel
  have h0 : (Zig.Float.ofBits 0#32 : F32).toRat? = some 0 := by decide +kernel
  fsym
  · exact logistic_nonneg C h1 h0 ‹_›
  · exact logistic_neg C h1 h0 (Bool.eq_false_iff.mpr ‹_›)

theorem logistic64_total (C : LibmContract .exp .f64 (Zig.Float.libm libmImpl .exp)) (P : FAssn)
    (x : F64) :
    FTotalTriple P (StateT.lift (logistic64 x) : MemM F64) (fun r => ⟪LogisticSpec x r⟫ ⋆ P) := by
  have h1 : (Zig.Float.ofBits 4607182418800017408#64 : F64).toRat? = some 1 := by decide +kernel
  have h0 : (Zig.Float.ofBits 0#64 : F64).toRat? = some 0 := by decide +kernel
  fsym
  · exact logistic_nonneg C h1 h0 ‹_›
  · exact logistic_neg C h1 h0 (Bool.eq_false_iff.mpr ‹_›)

end LibmClient.V0_17_1.Macos
