import ZigLean.Basic
import Air2Lean.Air.Dialect

/-! The model's values for the native rows of
`docs/architecture-audit/2026-12-17-stage2-0141-u128-mul-overflow.md`, kernel-checked: the
functions generated code calls for `@mulWithOverflow` (`Zig.mulWithOverflow`) and `*%`
(`Zig.mulWrap`). Zig 0.14.1's self-hosted x86_64 backend gives overflow bit 1 on rows 1–3 and
`0x10000000000000000000000000` on row 4; the LLVM backend and 0.15.2 agree with the model. -/

namespace WideMul0141T06

open Zig

/-- Row 1: `@mulWithOverflow(@as(u128, 1 << 123), 16)`: `2^127`, no overflow. -/
example : mulWithOverflow false (BitVec.ofNat 128 (2 ^ 123)) (BitVec.ofNat 128 16)
    = (BitVec.ofNat 128 (2 ^ 127), 0) := by decide +kernel

/-- Row 2: `0x0fff…ff * 16` (124 one bits): `0xffff…f0`, no overflow. -/
example : mulWithOverflow false (BitVec.ofNat 128 (2 ^ 124 - 1)) (BitVec.ofNat 128 16)
    = (BitVec.ofNat 128 (2 ^ 128 - 16), 0) := by decide +kernel

/-- Row 3: `2^62 * 2^65`: `2^127`, no overflow. -/
example : mulWithOverflow false (BitVec.ofNat 128 (2 ^ 62)) (BitVec.ofNat 128 (2 ^ 65))
    = (BitVec.ofNat 128 (2 ^ 127), 0) := by decide +kernel

/-- Row 4: `@as(u100, 1 << 99) *% 2` wraps to 0. -/
example : mulWrap (BitVec.ofNat 100 (2 ^ 99)) (BitVec.ofNat 100 2) = 0 := by decide +kernel

/-! The rejected set (`Dialect.intMulLowered`): above 64 bits on 0.14.1's self-hosted x86_64
backend only; 64 bits there, every width on the later versions and on LLVM are the model's. -/

open Air2Lean in
example : [(ZigVersion.v0_14_1, "stage2_x86_64", 64, true), (.v0_14_1, "stage2_x86_64", 65, false),
    (.v0_14_1, "stage2_x86_64", 128, false), (.v0_14_1, "stage2_llvm", 128, true),
    (.v0_15_2, "stage2_x86_64", 128, true), (.v0_16_0, "stage2_x86_64", 128, true),
    (.v0_17_1, "stage2_x86_64", 128, true)].all
    (fun (v, b, bits, ok) => ({ version := v, backend := b } : Dialect).intMulLowered bits == ok) := by
  decide +kernel

end WideMul0141T06
