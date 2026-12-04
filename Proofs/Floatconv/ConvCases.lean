import Proofs.Floatconv.Cases
import Proofs.Floatconv.Conv

/-!
# The Floatconv conversion code of each golden case with its own translation

The macOS and aarch64-linux cases have their own translation (`f80ToF64` follows the aarch64
float rules, `docs/floats.md` §Targets). Each case's `toByte` and `bits32` have the code that
`Proofs/Floatconv/Conv.lean` states (`Conv.ToByte`, `Conv.Bits32`), so every theorem there holds
for the case: `Conv.toByte_ok toByte_code …`. The Linux cases have the public module's body.
-/

namespace Floatconv.CaseContracts.V0_17_1.H_64617277696e
open Floatconv Floatconv.Gen.V0_17_1.H_64617277696e

theorem toByte_code : Conv.ToByte toByte := by
  intro x
  unfold toByte
  generalize Zig.Float.toInt false 8 true x = r
  rcases r with _ | _ | _ <;> rfl

theorem bits32_code : Conv.Bits32 bits32 := by
  intro x
  unfold bits32
  generalize Zig.Float.toBits? x = r
  rcases r with _ | _ | _ <;> rfl

end Floatconv.CaseContracts.V0_17_1.H_64617277696e

namespace Floatconv.CaseContracts.V0_17_1.H_6c696e75782d61617263683634
open Floatconv Floatconv.Gen.V0_17_1.H_6c696e75782d61617263683634

theorem toByte_code : Conv.ToByte toByte := by
  intro x
  unfold toByte
  generalize Zig.Float.toInt false 8 true x = r
  rcases r with _ | _ | _ <;> rfl

theorem bits32_code : Conv.Bits32 bits32 := by
  intro x
  unfold bits32
  generalize Zig.Float.toBits? x = r
  rcases r with _ | _ | _ <;> rfl

end Floatconv.CaseContracts.V0_17_1.H_6c696e75782d61617263683634

namespace Floatconv.CaseContracts.V0_16_0.H_64617277696e
open Floatconv Floatconv.Gen.V0_16_0.H_64617277696e

theorem toByte_code : Conv.ToByte toByte := by
  intro x
  unfold toByte
  generalize Zig.Float.toInt false 8 true x = r
  rcases r with _ | _ | _ <;> rfl

theorem bits32_code : Conv.Bits32 bits32 := by
  intro x
  unfold bits32
  generalize Zig.Float.toBits? x = r
  rcases r with _ | _ | _ <;> rfl

end Floatconv.CaseContracts.V0_16_0.H_64617277696e

namespace Floatconv.CaseContracts.V0_16_0.H_6c696e75782d61617263683634
open Floatconv Floatconv.Gen.V0_16_0.H_6c696e75782d61617263683634

theorem toByte_code : Conv.ToByte toByte := by
  intro x
  unfold toByte
  generalize Zig.Float.toInt false 8 true x = r
  rcases r with _ | _ | _ <;> rfl

theorem bits32_code : Conv.Bits32 bits32 := by
  intro x
  unfold bits32
  generalize Zig.Float.toBits? x = r
  rcases r with _ | _ | _ <;> rfl

end Floatconv.CaseContracts.V0_16_0.H_6c696e75782d61617263683634

namespace Floatconv.CaseContracts.V0_15_2.H_64617277696e
open Floatconv Floatconv.Gen.V0_15_2.H_64617277696e

theorem toByte_code : Conv.ToByte toByte := by
  intro x
  unfold toByte
  generalize Zig.Float.toInt false 8 true x = r
  rcases r with _ | _ | _ <;> rfl

theorem bits32_code : Conv.Bits32 bits32 := by
  intro x
  unfold bits32
  generalize Zig.Float.toBits? x = r
  rcases r with _ | _ | _ <;> rfl

end Floatconv.CaseContracts.V0_15_2.H_64617277696e

namespace Floatconv.CaseContracts.V0_15_2.H_6c696e75782d61617263683634
open Floatconv Floatconv.Gen.V0_15_2.H_6c696e75782d61617263683634

theorem toByte_code : Conv.ToByte toByte := by
  intro x
  unfold toByte
  generalize Zig.Float.toInt false 8 true x = r
  rcases r with _ | _ | _ <;> rfl

theorem bits32_code : Conv.Bits32 bits32 := by
  intro x
  unfold bits32
  generalize Zig.Float.toBits? x = r
  rcases r with _ | _ | _ <;> rfl

end Floatconv.CaseContracts.V0_15_2.H_6c696e75782d61617263683634
