import LibmClient.Logistic
import LibmClient.V0_15_2.Macos.Gen
import ZigLean.Sep.Fsym.AutoAll

/-!
`logistic` of this translation, if every implementation of `@exp` that the profile uses meets the
contract (`LibmMeets`). The numbers are the bits of `1.0` in each format.
-/

open Zig Zig.FAssn Zig.LibmClient

namespace LibmClient.V0_15_2.Macos

theorem logistic32_total (C : LibmMeets libmImpl .exp .f32) (P : FAssn) (x : F32) :
    FTotalTriple P (logistic32 x) (fun r => ⟪LogisticPost x r⟫ ⋆ P) := by
  have h1 : (Zig.Float.ofBits 1065353216#32 : F32).toRat? = some 1 := by decide +kernel
  have h0 : (Zig.Float.ofBits 0#32 : F32).toRat? = some 0 := by decide +kernel
  fsym
  · exact logistic_nonneg (C _ ‹_›) h1 h0 ‹_›
  · exact logistic_neg (C _ ‹_›) h1 h0 (Bool.eq_false_iff.mpr ‹_›)

theorem logistic64_total (C : LibmMeets libmImpl .exp .f64) (P : FAssn) (x : F64) :
    FTotalTriple P (logistic64 x) (fun r => ⟪LogisticPost x r⟫ ⋆ P) := by
  have h1 : (Zig.Float.ofBits 4607182418800017408#64 : F64).toRat? = some 1 := by decide +kernel
  have h0 : (Zig.Float.ofBits 0#64 : F64).toRat? = some 0 := by decide +kernel
  fsym
  · exact logistic_nonneg (C _ ‹_›) h1 h0 ‹_›
  · exact logistic_neg (C _ ‹_›) h1 h0 (Bool.eq_false_iff.mpr ‹_›)

end LibmClient.V0_15_2.Macos
