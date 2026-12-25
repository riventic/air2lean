import LibmClient.Hann
import LibmClient.V0_15_2.Hann.Gen
import ZigLean.Sep.Fsym.AutoAll

/-!
`hann` of this translation, if every implementation of `@cos` that the profile uses is faithful
(`LibmBound 0`). `13176795 / 2^21` and `884279719003555 / 2^47` are the values of the constant `2 pi` in `f32` and
`f64`.
-/

open Zig Zig.FAssn Zig.LibmClient

namespace LibmClient.V0_15_2.Hann

theorem hann32_total (B : libmImpl.Every .cos (LibmBound 0 .cos .f32)) (P : FAssn) (i n : BitVec 32) (hn : n ≠ 0) :
    FTotalTriple P (hann32 i n) (fun r => ⟪HannPost (13176795 / 2 ^ 21) i n r⟫ ⋆ P) := by
  fsym
  exact hann_post (B _ ‹_›) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) i hn

theorem hann64_total (B : libmImpl.Every .cos (LibmBound 0 .cos .f64)) (P : FAssn) (i n : BitVec 32) (hn : n ≠ 0) :
    FTotalTriple P (hann64 i n) (fun r => ⟪HannPost (884279719003555 / 2 ^ 47) i n r⟫ ⋆ P) := by
  fsym
  exact hann_post (B _ ‹_›) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) i hn

end LibmClient.V0_15_2.Hann
