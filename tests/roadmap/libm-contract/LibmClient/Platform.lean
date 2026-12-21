import ZigLean.Float.PlatformLibm
import LibmClient.V0_17_1.Glibc.Proofs
import LibmClient.V0_17_1.Macos.Proofs

/-!
`logistic` with the platform's `@exp`: premise MTH-08 gives the contract that the same proof takes
as a hypothesis for a program without libc.
-/

open Zig Zig.Full Zig.Full.FAssn Zig.LibmClient

namespace LibmClient.V0_17_1

theorem Glibc.logistic32_platform (h : PlatformLibm libmImpl) (P : FAssn) (x : F32) :
    FTotalTriple P (StateT.lift (logistic32 x) : MemM F32) (fun r => ⟪LogisticSpec x r⟫ ⋆ P) :=
  logistic32_total (h.f32 .exp (by decide)) P x

theorem Glibc.logistic64_platform (h : PlatformLibm libmImpl) (P : FAssn) (x : F64) :
    FTotalTriple P (StateT.lift (logistic64 x) : MemM F64) (fun r => ⟪LogisticSpec x r⟫ ⋆ P) :=
  logistic64_total (h.f64 .exp (by decide)) P x

theorem Macos.logistic32_platform (h : PlatformLibm libmImpl) (P : FAssn) (x : F32) :
    FTotalTriple P (StateT.lift (logistic32 x) : MemM F32) (fun r => ⟪LogisticSpec x r⟫ ⋆ P) :=
  logistic32_total (h.f32 .exp (by decide)) P x

theorem Macos.logistic64_platform (h : PlatformLibm libmImpl) (P : FAssn) (x : F64) :
    FTotalTriple P (StateT.lift (logistic64 x) : MemM F64) (fun r => ⟪LogisticSpec x r⟫ ⋆ P) :=
  logistic64_total (h.f64 .exp (by decide)) P x

end LibmClient.V0_17_1
