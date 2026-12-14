import PackedCasts.V0_17_1.ZeroBits
import PackedCasts.Show

/-! `zero_bits.zig` (Zig 0.15.2, 0.16.0, 0.17.1): constants with zero-bit fields (`u0`, `void`,
`enum(u0)`, `[3]u0`), which the export writes as `undef`. A zero-bit field has one value and no
bits, so the translation's constant has that value there (`Json.lean`'s `zeroBitVal?`), and the
other fields keep their bits. Kernel-checked results, then `main` prints the lines of
`native.zig`'s cases (prefixed `z_`). Each function runs in its version's monad (`Runs`). It is
written for Zig 0.17.1; the 0.16.0 and 0.15.2 modules are that one with the version renamed
(`check.sh`, `scripts/fixtures.py instance`). -/

open Zig PackedCasts.V0_17_1.ZeroBits PackedCastsShow

namespace PackedCasts.V0_17_1.ModelZero

theorem zeroField_ok : Runs.result zeroField = some (.ok 0x93#8) := by decide +kernel
theorem zeroDefault_ok : Runs.result zeroDefault = some (.ok 0x65#8) := by decide +kernel
/-- A zero-bit first field: the next field starts at bit 0. -/
theorem zeroFirst_ok : Runs.result zeroFirst = some (.ok 0xA7#8) := by decide +kernel
theorem zeroNested_ok : Runs.result zeroNested = some (.ok 0x3C#8) := by decide +kernel
theorem zeroEnum_ok : Runs.result zeroEnum = some (.ok 0xF1#8) := by decide +kernel
theorem zeroStruct_ok : Runs.result zeroStruct = some (.ok 0x123B#16) := by decide +kernel
theorem zeroExtern_ok : Runs.result zeroExtern = some (.ok 0x123B#16) := by decide +kernel
theorem zeroArray_ok : Runs.result zeroArray = some (.ok 9#8) := by decide +kernel

def main : IO Unit := do
  lineR "z_zeroField" zeroField
  lineR "z_zeroDefault" zeroDefault
  lineR "z_zeroFirst" zeroFirst
  lineR "z_zeroNested" zeroNested
  lineR "z_zeroEnum" zeroEnum
  lineR "z_zeroStruct" zeroStruct
  lineR "z_zeroExtern" zeroExtern
  lineR "z_zeroArray" zeroArray

end PackedCasts.V0_17_1.ModelZero
