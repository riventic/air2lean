import PackedCasts.V0_14_1.StructFields
import PackedCasts.Show

/-! `struct_fields.zig` (Zig 0.14.1, 0.15.2; LLVM backend): fields of `auto` struct items of
representation casts, decoded by the cast's own dictionaries (`Zig.Enc.record` over
`Zig.errorCodeEnc` & co., `Zig.Enc.optionRepr`, `Zig.Enc.tupleCons`) at the compiler's field order
(`SE`: `e` at 0, `a` at 2, `b` at 3). A struct's registered instance is that same
`Zig.Enc.record` at its fields' storage dictionaries (`instEnc_record`). Errors are codes in the
exported compilation's numbering (`codeIn`), as for `ModelErr.lean`; results are mapped back to
`A` to `D` (`ixs`, `native.zig`'s `ix`). Kernel-checked results, then `main` prints the lines of
`native.zig`'s cases. It is written for Zig 0.15.2; the module of 0.14.1 is that one with the
version renamed (`check.sh`, `scripts/fixtures.py instance`). -/

open Zig PackedCasts.V0_14_1.StructFields PackedCastsShow

namespace PackedCasts.V0_14_1.ModelStructFields

/-- The code of `e` in the exported compilation's numbering (`codeIn`). -/
def code (e : ErrName) : Nat := codeIn errorTable e

/-- `native.zig`'s `ixs` (`ixsIn`): the code at bit `16 i` in nibble `i`. -/
def ixs {w : Nat} (x : BitVec w) : BitVec 32 := ixsIn errorTable x

/-- The registered instance of a struct is `Zig.Enc.record` at its fields' storage dictionaries,
definitionally: the cast's dictionary (`Zig.errorCodeEnc` for `e`) differs from it in that field
dictionary only. -/
theorem instEnc_record :
    (inferInstance : Enc SE) = Enc.record 4 2 (fun (v : SE) => (v.a, v.e, v.b))
      (fun t => ({ a := t.1, e := t.2.1, b := t.2.2 } : SE))
      (Enc.Parts.cons 2 inferInstance
        (Enc.Parts.cons 0 (errorEnc (⟨#["A", "B"], by decide, by decide⟩ : ErrorDomain))
          (Enc.Parts.last 3 inferInstance))) :=
  rfl
/-- So is a nested struct's, at its inner struct's registered instance. -/
theorem instEnc_record_nested :
    (inferInstance : Enc SNested) = Enc.record 6 2 (fun (v : SNested) => (v.x, v.s))
      (fun t => ({ x := t.1, s := t.2 } : SNested))
      (Enc.Parts.cons 0 inferInstance (Enc.Parts.last 2 inferInstance)) :=
  rfl

/-- `SE`: the code at 0, `a` at 2, `b` at 3. -/
theorem errStructsToInt_ok :
    (errStructsToInt #v[{ a := 0x11, e := "A", b := 0x22 }, { a := 0x33, e := "B", b := 0x44 }]).run =
      some (.ok (bits 64 (code "A" + 0x2211 * 2 ^ 16 + code "B" * 2 ^ 32 + 0x4433 * 2 ^ 48))) := by
  decide +kernel
theorem intToErrStructs_ok :
    (intToErrStructs (bits 64 (code "A" + 0x2211 * 2 ^ 16 + code "B" * 2 ^ 32 + 0x4433 * 2 ^ 48))).run =
      some (.ok 0x4421) := by
  decide +kernel
/-- Code 0 in an error set field; natively the cast goes on with a corrupt value. -/
theorem intToErrStructs_zero :
    (intToErrStructs (bits 64 (code "A" + 0x2211 * 2 ^ 16 + 0x4433 * 2 ^ 48))).run =
      some (.error .unspecified) := by
  decide +kernel
/-- The code of `C`, an error of the compilation outside the field's set `E`. -/
theorem intToErrStructs_other : (intToErrStructs (bits 64 (code "A" + code "C" * 2 ^ 32))).run =
    some (.error .unspecified) := by
  decide +kernel
/-- An `anyerror` field: every error of the numbering. -/
theorem intToAnyStructs_ok :
    (intToAnyStructs (bits 64 (0x1111 + code "C" * 2 ^ 16 + 0x2222 * 2 ^ 32 + code "D" * 2 ^ 48))).run =
      some (.ok 0x22220043) := by
  decide +kernel
/-- A `?E` field: null is code 0. -/
theorem intToOptErrStructs_null : (intToOptErrStructs (bits 64 (0x5555 * 2 ^ 48))).run =
    some (.ok 0xf) := by
  decide +kernel
/-- An `E!u8` field at 0, the code first, then `a` at 4. -/
theorem intToUnionStructs_err :
    (intToUnionStructs (bits 96 (code "A" * 2 ^ 48 + 0x77 * 2 ^ 80))).run = some (.ok 0x770101) := by
  decide +kernel
/-- A `?(E!u8)` field whose flag byte holds 2 (`Zig.Enc.optionRepr`): `.unspecified`. -/
theorem intToOptUnionStructs_badFlag : (intToOptUnionStructs (bits 128 (2 * 2 ^ 96))).run =
    some (.error .unspecified) := by
  decide +kernel
/-- A `?u8` field: the flag after the payload, `b` after the flag. -/
theorem intToOptStructs_ok : (intToOptStructs (bits 48 (0x330144 * 2 ^ 24))).run =
    some (.ok 0x3344) := by
  decide +kernel
theorem intToOptStructs_badFlag : (intToOptStructs (bits 48 (0x330244 * 2 ^ 24))).run =
    some (.error .unspecified) := by
  decide +kernel
/-- A null field's payload byte is undefined. -/
theorem optStructsToInt_null :
    (optStructsToInt #v[{ o := some 0x11, b := 0x22 }, { o := none, b := 0x33 }]).run =
      some (.error .unspecified) := by
  decide +kernel
/-- A tuple field holding an error and one holding an optional. -/
theorem intToTupleStructs_ok :
    (intToTupleStructs (bits 64 (code "A" + code "B" * 2 ^ 32 + 0x44 * 2 ^ 56))).run =
      some (.ok 0x4421) := by
  decide +kernel
theorem intToTupleOptStructs_badFlag :
    (intToTupleOptStructs (bits 48 (0x330344 * 2 ^ 24))).run = some (.error .unspecified) := by
  decide +kernel
/-- A nested struct holding an error of `F`: `Inner` at 2 (`e` at 2, `y` at 4). -/
theorem intToNestedStructs_ok :
    (intToNestedStructs (bits 96
      (code "C" * 2 ^ 16 + 0x3355 * 2 ^ 48 + code "D" * 2 ^ 64 + 0x4444 * 2 ^ 80))).run =
      some (.ok 0x55444443) := by
  decide +kernel
/-- `A` is outside the nested field's set `F`. -/
theorem intToNestedStructs_other :
    (intToNestedStructs (bits 96 (code "C" * 2 ^ 16 + code "A" * 2 ^ 64))).run =
      some (.error .unspecified) := by
  decide +kernel
/-- A tagged union field (its registered instance: the payload, then the tag at 2) beside an
error at 4. -/
theorem intToWithUnionStructs_ok :
    (intToWithUnionStructs (bits 96
      (code "A" * 2 ^ 32 + 0x011234 * 2 ^ 48 + code "B" * 2 ^ 80))).run = some (.ok 0x21234) := by
  decide +kernel
/-- A tagged union item whose payload is an `auto` struct (`a` at 0, `b` at 2, the tag at 4). -/
theorem intToStructUnions_ok : (intToStructUnions (bits 96 (0x051234 * 2 ^ 48))).run =
    some (.ok 0x1239) := by
  decide +kernel
/-- A struct holding an error as a tuple field, as an optional payload and as an error union
payload (the payload at 0, the code at 4). -/
theorem intToStructTuples_ok :
    (intToStructTuples (bits 96
      (code "C" + code "D" * 2 ^ 48 + 0x2222 * 2 ^ 64 + 0x3344 * 2 ^ 80))).run =
      some (.ok 0x44222204) := by
  decide +kernel
theorem intToOptStructItems_ok :
    (intToOptStructItems (bits 96 ((code "C" + 0x2222 * 2 ^ 16 + 2 ^ 32) * 2 ^ 48))).run =
      some (.ok 0x222203) := by
  decide +kernel
theorem intToUnionStructItems_ok :
    (intToUnionStructItems (bits 96 (code "C" + (code "D" + 0x2222 * 2 ^ 16) * 2 ^ 48))).run =
      some (.ok 0x222204) := by
  decide +kernel
/-- `A` is outside the payload's field set `F`. -/
theorem intToUnionStructItems_other :
    (intToUnionStructItems (bits 96 (code "C" + (code "A" + 0x2222 * 2 ^ 16) * 2 ^ 48))).run =
      some (.error .unspecified) := by
  decide +kernel

def main : IO Unit := do
  let cA := code "A"
  let cB := code "B"
  let cC := code "C"
  let cD := code "D"
  let se := errStructsToInt #v[{ a := 0x11, e := "A", b := 0x22 }, { a := 0x33, e := "B", b := 0x44 }]
  line "sf_errStructsToInt" ((fun r => ixs (r &&& 0x0000ffff0000ffff#64)) <$> se)
  line "sf_errStructsToIntBytes" ((· &&& 0xffff0000ffff0000#64) <$> se)
  let seIn := 0x2211 * 2 ^ 16 + 0x4433 * 2 ^ 48
  line "sf_intToErrStructs" (intToErrStructs (bits 64 (seIn + cA + cB * 2 ^ 32)))
  line "sf_intToErrStructsZero" (intToErrStructs (bits 64 (seIn + cA)))
  line "sf_intToErrStructsOther" (intToErrStructs (bits 64 (seIn + cA + cC * 2 ^ 32)))
  line "sf_intToAnyStructs" (intToAnyStructs (bits 64 (0x1111 + cC * 2 ^ 16 + 0x2222 * 2 ^ 32 + cD * 2 ^ 48)))
  line "sf_intToAnyStructsZero" (intToAnyStructs (bits 64 (cC * 2 ^ 16)))
  line "sf_intToOptErrStructs" (intToOptErrStructs (bits 64 (0x5555 * 2 ^ 48 + cB * 2 ^ 32)))
  line "sf_intToOptErrStructsNull" (intToOptErrStructs (bits 64 (0x5555 * 2 ^ 48)))
  line "sf_intToUnionStructs" (intToUnionStructs (bits 96 (0x77 * 2 ^ 80 + 0x5A * 2 ^ 64)))
  line "sf_intToUnionStructsErr" (intToUnionStructs (bits 96 (0x77 * 2 ^ 80 + cA * 2 ^ 48)))
  line "sf_intToOptUnionStructs" (intToOptUnionStructs (bits 128 (2 ^ 96 + 0x5A * 2 ^ 80)))
  line "sf_intToOptUnionStructsErr" (intToOptUnionStructs (bits 128 (2 ^ 96 + cB * 2 ^ 64)))
  line "sf_intToOptUnionStructsNull" (intToOptUnionStructs (bits 128 (0x5A * 2 ^ 80)))
  line "sf_intToOptUnionStructsBadFlag" (intToOptUnionStructs (bits 128 (2 * 2 ^ 96)))
  line "sf_optStructsToInt" (optStructsToInt #v[{ o := some 0x11, b := 0x22 }, { o := some 0x44, b := 0x33 }])
  line "sf_optStructsToIntNull" (optStructsToInt #v[{ o := some 0x11, b := 0x22 }, { o := none, b := 0x33 }])
  line "sf_intToOptStructs" (intToOptStructs (bits 48 (0x330144 * 2 ^ 24)))
  line "sf_intToOptStructsNull" (intToOptStructs (bits 48 (0x330044 * 2 ^ 24)))
  line "sf_intToOptStructsBadFlag" (intToOptStructs (bits 48 (0x330244 * 2 ^ 24)))
  line "sf_intToTupleStructs" (intToTupleStructs (bits 64 (cA + cB * 2 ^ 32 + 0x44 * 2 ^ 56)))
  line "sf_intToTupleOptStructs" (intToTupleOptStructs (bits 48 (0x330144 * 2 ^ 24)))
  line "sf_intToTupleOptStructsBadFlag" (intToTupleOptStructs (bits 48 (0x330344 * 2 ^ 24)))
  let sn := nestedStructsToInt #v[{ x := 0x1111, s := { e := "C", y := 0x2222 } },
    { x := 0x3333, s := { e := "D", y := 0x4444 } }]
  line "sf_nestedStructsToInt" ((fun r => ixs (r &&& 0x0000ffff00000000ffff0000#96)) <$> sn)
  line "sf_nestedStructsToIntData" ((· &&& 0xffff0000ffffffff0000ffff#96) <$> sn)
  line "sf_intToNestedStructs" (intToNestedStructs (bits 96
    (cC * 2 ^ 16 + 0x3355 * 2 ^ 48 + cD * 2 ^ 64 + 0x4444 * 2 ^ 80)))
  line "sf_intToNestedStructsOther" (intToNestedStructs (bits 96 (cC * 2 ^ 16 + cA * 2 ^ 64)))
  line "sf_intToWithUnionStructs" (intToWithUnionStructs (bits 96 (cA * 2 ^ 32 + 0x011234 * 2 ^ 48 + cB * 2 ^ 80)))
  line "sf_intToWithUnionStructsA" (intToWithUnionStructs (bits 96 (cB * 2 ^ 32 + 0x12 * 2 ^ 48 + cA * 2 ^ 80)))
  line "sf_intToStructUnions" (intToStructUnions (bits 96 (0x051234 * 2 ^ 48)))
  line "sf_intToStructUnionsX" (intToStructUnions (bits 96 ((0x77 + 2 ^ 32) * 2 ^ 48)))
  line "sf_intToStructTuples" (intToStructTuples (bits 96 (cC + cD * 2 ^ 48 + 0x2222 * 2 ^ 64 + 0x3344 * 2 ^ 80)))
  line "sf_intToOptStructItems" (intToOptStructItems (bits 96 ((cC + 0x2222 * 2 ^ 16 + 2 ^ 32) * 2 ^ 48)))
  line "sf_intToOptStructItemsNull" (intToOptStructItems (bits 96 ((cC + 0x2222 * 2 ^ 16) * 2 ^ 48)))
  line "sf_intToUnionStructItems" (intToUnionStructItems (bits 96 (cC + (cD + 0x2222 * 2 ^ 16) * 2 ^ 48)))
  line "sf_intToUnionStructItemsErr" (intToUnionStructItems (bits 96 (cC + cB * 2 ^ 80)))
  line "sf_intToUnionStructItemsOther" (intToUnionStructItems (bits 96 (cC + (cA + 0x2222 * 2 ^ 16) * 2 ^ 48)))

end PackedCasts.V0_14_1.ModelStructFields
