import ZigLean.Float.PlatformLibm
import LibmClient.V0_14_1.Musl.Proofs
import LibmClient.V0_15_2.Macos.Proofs

/-!
`logistic` with the platform's `@exp`: premise MTH-08 gives the contract of every linked routine, and
these Debug builds use no other implementation (`LibmImpl.folds`, by `rfl`). The same proof takes the
contract as a hypothesis for a program that uses compiler_rt.
-/

open Zig Zig.FAssn Zig.LibmClient

namespace LibmClient.V0_14_1.Musl

theorem logistic32_platform (h : PlatformLibm libmImpl) (P : FAssn) (x : F32) :
    FTotalTriple P (logistic32 x) (fun r => ⟪LogisticPost x r⟫ ⋆ P) :=
  logistic32_total (.of_linked rfl (h.f32 .exp)) P x

theorem logistic64_platform (h : PlatformLibm libmImpl) (P : FAssn) (x : F64) :
    FTotalTriple P (logistic64 x) (fun r => ⟪LogisticPost x r⟫ ⋆ P) :=
  logistic64_total (.of_linked rfl (h.f64 .exp)) P x

end LibmClient.V0_14_1.Musl

namespace LibmClient.V0_15_2.Macos

theorem logistic32_platform (h : PlatformLibm libmImpl) (P : FAssn) (x : F32) :
    FTotalTriple P (logistic32 x) (fun r => ⟪LogisticPost x r⟫ ⋆ P) :=
  logistic32_total (.of_linked rfl (h.f32 .exp)) P x

theorem logistic64_platform (h : PlatformLibm libmImpl) (P : FAssn) (x : F64) :
    FTotalTriple P (logistic64 x) (fun r => ⟪LogisticPost x r⟫ ⋆ P) :=
  logistic64_total (.of_linked rfl (h.f64 .exp)) P x

end LibmClient.V0_15_2.Macos
