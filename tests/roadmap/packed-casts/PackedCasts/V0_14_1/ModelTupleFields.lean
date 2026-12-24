import PackedCasts.V0_14_1.TupleFields
import PackedCasts.Show

/-! `tuple_fields.zig` (Zig 0.14.1, 0.15.2; LLVM backend): tuple fields of representation-cast
items decoded by the cast's own dictionaries (`Zig.Enc.tupleCons` over `Zig.errorCodeEnc`,
`Zig.Enc.optionRepr`, the registered `auto` struct and tagged union encodings). Errors are codes
in the exported compilation's numbering (`codeIn`), as for `ModelErr.lean`; results are mapped
back to `A` to `D` (`ixs`, `native.zig`'s `ix`). Kernel-checked results, then `main` prints the
lines of `native.zig`'s cases. It is written for Zig 0.15.2; the module of 0.14.1 is that one with
the version renamed (`check.sh`, `scripts/fixtures.py instance`). -/

open Zig PackedCasts.V0_14_1.TupleFields PackedCastsShow

namespace PackedCasts.V0_14_1.ModelTupleFields

/-- The code of `e` in the exported compilation's numbering (`codeIn`). -/
def code (e : ErrName) : Nat := codeIn errorTable e

/-- `native.zig`'s `ixs` (`ixsIn`): the code at bit `16 i` in nibble `i`. -/
def ixs {w : Nat} (x : BitVec w) : BitVec 32 := ixsIn errorTable x

/-- `struct { E, u8, u8 }`: the code at 0, the bytes at 2 and 3. -/
theorem errFieldsToInt_ok :
    (errFieldsToInt #v[("A", 0x11, 0x22), ("B", 0x33, 0x44)]).run =
      some (.ok (bits 64 (code "A" + 0x2211 * 2 ^ 16 + code "B" * 2 ^ 32 + 0x4433 * 2 ^ 48))) := by
  decide +kernel
theorem intToErrFields_ok :
    (intToErrFields (bits 64 (code "A" + 0x2211 * 2 ^ 16 + code "B" * 2 ^ 32 + 0x4433 * 2 ^ 48))).run =
      some (.ok 0x4421) := by
  decide +kernel
/-- Code 0 in an error set field; natively the cast goes on with a corrupt value. -/
theorem intToErrFields_zero :
    (intToErrFields (bits 64 (code "A" + 0x2211 * 2 ^ 16 + 0x4433 * 2 ^ 48))).run =
      some (.error .unspecified) := by
  decide +kernel
/-- The code of `C`, an error of the compilation outside the field's set `E`. -/
theorem intToErrFields_other : (intToErrFields (bits 64 (code "A" + code "C" * 2 ^ 32))).run =
    some (.error .unspecified) := by
  decide +kernel
/-- An `anyerror` field: every error of the numbering. -/
theorem intToAnyFields_ok :
    (intToAnyFields (bits 64 (0x1111 + code "C" * 2 ^ 16 + 0x2222 * 2 ^ 32 + code "D" * 2 ^ 48))).run =
      some (.ok 0x22220043) := by
  decide +kernel
/-- A `?E` field: null is code 0. -/
theorem intToOptErrFields_null : (intToOptErrFields (bits 64 (0x5555 * 2 ^ 48))).run =
    some (.ok 0xf) := by
  decide +kernel
/-- An `E!u8` field after a padding byte: the code at the field's offset 2. -/
theorem intToUnionFields_err : (intToUnionFields (bits 96 (code "A" * 2 ^ 64))).run =
    some (.ok 0x101) := by
  decide +kernel
/-- A `?(E!u8)` field whose flag byte holds 2 (`Zig.Enc.optionRepr`): `.unspecified`. -/
theorem intToOptUnionFields_badFlag : (intToOptUnionFields (bits 128 (2 * 2 ^ 96))).run =
    some (.error .unspecified) := by
  decide +kernel
/-- A `?u8` field: the flag after the payload, the next field after the flag. -/
theorem intToOptFields_ok : (intToOptFields (bits 48 (0x330144 * 2 ^ 24))).run =
    some (.ok 0x3344) := by
  decide +kernel
theorem intToOptFields_badFlag : (intToOptFields (bits 48 (0x330244 * 2 ^ 24))).run =
    some (.error .unspecified) := by
  decide +kernel
/-- A null field's payload byte is undefined. -/
theorem optFieldsToInt_null : (optFieldsToInt #v[(some 0x11, 0x22), (none, 0x33)]).run =
    some (.error .unspecified) := by
  decide +kernel
/-- An `auto` struct field and a tagged union field: the compiler's layouts. -/
theorem intToAutoFields_ok : (intToAutoFields (bits 64 (0x051234 * 2 ^ 32))).run =
    some (.ok 0x1239) := by
  decide +kernel
theorem intToTaggedFields_ok :
    (intToTaggedFields (bits 96 (0x07 * 2 ^ 80 + 0x01 * 2 ^ 64 + 0x1234 * 2 ^ 48))).run =
      some (.ok 0x123b) := by
  decide +kernel
/-- An error in a tuple field of an error union's payload tuple: `F`'s code `D`. -/
theorem intToUnionTuples_ok :
    (intToUnionTuples (bits 96 (code "C" + code "D" * 2 ^ 48 + 0x1234 * 2 ^ 64))).run =
      some (.ok 0x123404) := by
  decide +kernel
/-- `A` is outside the payload field's set `F`. -/
theorem intToUnionTuples_other :
    (intToUnionTuples (bits 96 (code "C" + code "A" * 2 ^ 48 + 0x1234 * 2 ^ 64))).run =
      some (.error .unspecified) := by
  decide +kernel

/-- A comptime field has no storage: the item is its `u16`. -/
theorem comptimeFieldToInt_ok : (comptimeFieldToInt #v[0x1111, 0x2222]).run =
    some (.ok 0x22221111) := by
  decide +kernel
theorem intToComptimeField_ok : (intToComptimeField 0x22221111).run = some (.ok 0x52222) := by
  decide +kernel

def main : IO Unit := do
  let cA := code "A"
  let cB := code "B"
  let cC := code "C"
  let cD := code "D"
  let ef := errFieldsToInt #v[("A", 0x11, 0x22), ("B", 0x33, 0x44)]
  line "tf_errFieldsToInt" ((fun r => ixs (r &&& 0x0000ffff0000ffff#64)) <$> ef)
  line "tf_errFieldsToIntBytes" ((· &&& 0xffff0000ffff0000#64) <$> ef)
  line "tf_intToErrFields" (intToErrFields (bits 64 (0x4433 * 2 ^ 48 + cB * 2 ^ 32 + 0x2211 * 2 ^ 16 + cA)))
  line "tf_intToErrFieldsZero" (intToErrFields (bits 64 (0x4433 * 2 ^ 48 + 0x2211 * 2 ^ 16 + cA)))
  line "tf_intToErrFieldsOther" (intToErrFields (bits 64 (cC * 2 ^ 32 + cA)))
  let af := anyFieldsToInt #v[(0x1111, "C"), (0x2222, "D")]
  line "tf_anyFieldsToInt" ((fun r => ixs (r &&& 0xffff0000ffff0000#64)) <$> af)
  line "tf_anyFieldsToIntData" ((· &&& 0x0000ffff0000ffff#64) <$> af)
  line "tf_intToAnyFields" (intToAnyFields (bits 64 (cD * 2 ^ 48 + 0x2222 * 2 ^ 32 + cC * 2 ^ 16 + 0x1111)))
  line "tf_intToAnyFieldsZero" (intToAnyFields (bits 64 (cC * 2 ^ 16)))
  line "tf_intToOptErrFields" (intToOptErrFields (bits 64 (0x5555 * 2 ^ 48 + cB * 2 ^ 32)))
  line "tf_intToOptErrFieldsNull" (intToOptErrFields (bits 64 (0x5555 * 2 ^ 48)))
  line "tf_intToUnionFields" (intToUnionFields (bits 96 (0x5A * 2 ^ 80 + 0x77 * 2 ^ 48)))
  line "tf_intToUnionFieldsErr" (intToUnionFields (bits 96 (cA * 2 ^ 64)))
  line "tf_intToOptUnionFields" (intToOptUnionFields (bits 128 (2 ^ 96 + 0x5A * 2 ^ 80)))
  line "tf_intToOptUnionFieldsErr" (intToOptUnionFields (bits 128 (2 ^ 96 + cB * 2 ^ 64)))
  line "tf_intToOptUnionFieldsNull" (intToOptUnionFields (bits 128 (0x5A * 2 ^ 80)))
  line "tf_intToOptUnionFieldsBadFlag" (intToOptUnionFields (bits 128 (2 * 2 ^ 96)))
  line "tf_optFieldsToInt" (optFieldsToInt #v[(some 0x11, 0x22), (some 0x44, 0x33)])
  line "tf_optFieldsToIntNull" (optFieldsToInt #v[(some 0x11, 0x22), (none, 0x33)])
  line "tf_intToOptFields" (intToOptFields (bits 48 (0x330144 * 2 ^ 24)))
  line "tf_intToOptFieldsNull" (intToOptFields (bits 48 (0x330044 * 2 ^ 24)))
  line "tf_intToOptFieldsBadFlag" (intToOptFields (bits 48 (0x330244 * 2 ^ 24)))
  line "tf_intToAutoFields" (intToAutoFields (bits 64 (0x051234 * 2 ^ 32)))
  line "tf_intToTaggedFields" (intToTaggedFields (bits 96 (0x07 * 2 ^ 80 + 0x01 * 2 ^ 64 + 0x1234 * 2 ^ 48)))
  line "tf_intToTaggedFieldsA" (intToTaggedFields (bits 96 (0x07 * 2 ^ 80 + 0x12 * 2 ^ 48)))
  line "tf_nestedToInt" ((fun r => ixs (r &&& 0x0000ffff0000ffff#64)) <$>
    nestedToInt #v[(("B", 0x1111)), (("A", 0x2222))])
  line "tf_intToNested" (intToNested (bits 64 (cA * 2 ^ 32 + cB)))
  line "tf_intToOptTuples" (intToOptTuples (bits 96 (2 ^ 80 + 0xBEEF * 2 ^ 64 + cB * 2 ^ 48)))
  line "tf_intToOptTuplesNull" (intToOptTuples (bits 96 (0xBEEF * 2 ^ 64)))
  line "tf_intToUnionTuples" (intToUnionTuples (bits 96 (0x1234 * 2 ^ 64 + cD * 2 ^ 48 + cC)))
  line "tf_intToUnionTuplesErr" (intToUnionTuples (bits 96 (cB * 2 ^ 80 + cC)))
  line "tf_intToUnionTuplesOther" (intToUnionTuples (bits 96 (0x1234 * 2 ^ 64 + cA * 2 ^ 48 + cC)))
  line "tf_comptimeFieldToInt" (comptimeFieldToInt #v[0x1111, 0x2222])
  line "tf_intToComptimeField" (intToComptimeField 0x22221111)

end PackedCasts.V0_14_1.ModelTupleFields
