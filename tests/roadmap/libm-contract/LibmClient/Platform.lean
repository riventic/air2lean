import ZigLean.Float.PlatformLibm
import LibmClient.V0_14_1.Musl.Proofs
import LibmClient.V0_15_2.Macos.Proofs

/-!
`logistic` with the platform's `@exp`: premise MTH-08 gives the contract that the same proof takes
as a hypothesis for a program that uses compiler_rt.
-/

open Zig Zig.Full Zig.Full.FAssn Zig.LibmClient

namespace LibmClient

theorem V0_14_1.Musl.logistic32_platform (h : PlatformLibm libmImpl) (P : FAssn) (x : F32) :
    FTotalTriple P (StateT.lift (logistic32 x) : MemM F32) (fun r => ⟪LogisticSpec x r⟫ ⋆ P) :=
  logistic32_total (h.f32 .exp) P x

theorem V0_14_1.Musl.logistic64_platform (h : PlatformLibm libmImpl) (P : FAssn) (x : F64) :
    FTotalTriple P (StateT.lift (logistic64 x) : MemM F64) (fun r => ⟪LogisticSpec x r⟫ ⋆ P) :=
  logistic64_total (h.f64 .exp) P x

theorem V0_15_2.Macos.logistic32_platform (h : PlatformLibm libmImpl) (P : FAssn) (x : F32) :
    FTotalTriple P (StateT.lift (logistic32 x) : MemM F32) (fun r => ⟪LogisticSpec x r⟫ ⋆ P) :=
  logistic32_total (h.f32 .exp) P x

theorem V0_15_2.Macos.logistic64_platform (h : PlatformLibm libmImpl) (P : FAssn) (x : F64) :
    FTotalTriple P (StateT.lift (logistic64 x) : MemM F64) (fun r => ⟪LogisticSpec x r⟫ ⋆ P) :=
  logistic64_total (h.f64 .exp) P x

end LibmClient
