import PackedCasts.V0_14_1.UnionPayloads
import PackedCasts.Show

/-! `union_payloads.zig` (Zig 0.14.1, 0.15.2; LLVM backend): payloads of tagged union items of
representation casts, decoded by the cast's own dictionaries (`Zig.Enc.tagged` at the union's
arms `encArms` over `Zig.errorCodeEnc` & co., `Zig.Enc.optionRepr`, `Zig.Enc.record`). A union's
registered instance is that same `Zig.Enc.tagged` at its payloads' storage dictionaries
(`instEnc_tagged`). Unions with a `u16` tag (`UE`, `UO`, `US`) have the tag at 0 and the payload
at 2; the others the payload at 0 and the tag after it. Errors are codes in the exported
compilation's numbering (`codeIn`), as for `ModelErr.lean`; results are mapped back to `A` to `D`
(`ixs`, `native.zig`'s `ix`). Kernel-checked results, then `main` prints the lines of
`native.zig`'s cases. It is written for Zig 0.15.2; the module of 0.14.1 is that one with the
version renamed (`check.sh`, `scripts/fixtures.py instance`). -/

open Zig PackedCasts.V0_14_1.UnionPayloads PackedCastsShow

namespace PackedCasts.V0_14_1.ModelUnionPayloads

/-- The code of `e` in the exported compilation's numbering (`codeIn`). -/
def code (e : ErrName) : Nat := codeIn errorTable e

/-- `native.zig`'s `ixs` (`ixsIn`): the code at bit `16 i` in nibble `i`. -/
def ixs {w : Nat} (x : BitVec w) : BitVec 32 := ixsIn errorTable x

/-- The registered instance of a tagged union is `Zig.Enc.tagged` at its arms and its payloads'
storage dictionaries: the cast's dictionary (`Zig.errorCodeEnc` for `e`) differs from it in that
argument of `UE.encArms` only. -/
theorem instEnc_tagged :
    (inferInstance : Enc UE) = Enc.tagged 4 2 0 inferInstance UE.tag
      (UE.encArms (errorEnc (⟨#["A", "B"], by decide, by decide⟩ : ErrorDomain)) inferInstance) :=
  rfl

/-- `UE`: the tag at 0, the code (or the integer) at 2. -/
theorem unionErrToInt_ok :
    (unionErrToInt #v[.e "A", .x 0x1234]).run =
      some (.ok (bits 64 (code "A" * 2 ^ 16 + (1 + 0x1234 * 2 ^ 16) * 2 ^ 32))) := by
  decide +kernel
theorem intToErrUnions_ok :
    (intToErrUnions (bits 64 (code "B" * 2 ^ 16 + (1 + 0x5678 * 2 ^ 16) * 2 ^ 32))).run =
      some (.ok 0x56780102) := by
  decide +kernel
/-- Code 0 in an error set payload; natively the cast goes on with a corrupt value. -/
theorem intToErrUnions_zero :
    (intToErrUnions (bits 64 ((1 + 0x5678 * 2 ^ 16) * 2 ^ 32))).run = some (.error .unspecified) := by
  decide +kernel
/-- The code of `C`, an error of the compilation outside the payload's set `E`. -/
theorem intToErrUnions_other :
    (intToErrUnions (bits 64 (code "C" * 2 ^ 16 + (1 + 0x5678 * 2 ^ 16) * 2 ^ 32))).run =
      some (.error .unspecified) := by
  decide +kernel
/-- An `anyerror` payload at 0, the tag at 2: every error of the numbering. -/
theorem intToAnyUnions_ok :
    (intToAnyUnions (bits 64 (0x1111 + 2 ^ 16 + code "D" * 2 ^ 32))).run = some (.ok 0x41111) := by
  decide +kernel
/-- A `?E` payload: null is code 0. -/
theorem intToOptErrUnions_null : (intToOptErrUnions (bits 64 0)).run = some (.ok 0xf) := by
  decide +kernel
/-- An `E!u8` payload at 0 (the code at 0, the byte at 2), the tag at 4. -/
theorem intToErrPayloadUnions_err :
    (intToErrPayloadUnions (bits 96 (code "A" * 2 ^ 48))).run = some (.ok 0x101) := by
  decide +kernel
/-- A `?(E!u8)` payload whose flag byte holds 2 (`Zig.Enc.optionRepr`): `.unspecified`. -/
theorem intToOptErrPayloadUnions_badFlag :
    (intToOptErrPayloadUnions (bits 128 (2 * 2 ^ 96))).run = some (.error .unspecified) := by
  decide +kernel
/-- `UO`: the tag at 0, a `?u8` payload's byte at 2 and its flag at 3. -/
theorem unionOptToInt_ok :
    (unionOptToInt #v[.o (some 0x11), .x 0x2233]).run = some (.ok 0x2233000101110000) := by
  decide +kernel
/-- A null payload's byte is undefined, and so is the payload of the `void` field `n`. -/
theorem unionOptToInt_null : (unionOptToInt #v[.o none, .n]).run = some (.error .unspecified) := by
  decide +kernel
theorem intToOptUnions_ok : (intToOptUnions (bits 64 (0x01440000 * 2 ^ 32))).run =
    some (.ok 0x44) := by
  decide +kernel
theorem intToOptUnions_badFlag : (intToOptUnions (bits 64 (0x02440000 * 2 ^ 32))).run =
    some (.error .unspecified) := by
  decide +kernel
/-- The `void` field: its tag alone. -/
theorem intToOptUnions_void : (intToOptUnions (bits 64 (2 * 2 ^ 32))).run = some (.ok 0x20000) := by
  decide +kernel
/-- `US`: the tag at 0, an `auto` struct holding an error of `F` at 2 (`e` at 2, `y` at 4). -/
theorem unionStructErrToInt_ok :
    (unionStructErrToInt #v[.s { e := "C", y := 0x1111 }, .s { e := "D", y := 0x2222 }]).run =
      some (.ok (bits 96 (code "C" * 2 ^ 16 + 0x1111 * 2 ^ 32 +
        (code "D" * 2 ^ 16 + 0x2222 * 2 ^ 32) * 2 ^ 48))) := by
  decide +kernel
theorem intToStructErrUnions_ok :
    (intToStructErrUnions (bits 96 (1 + (code "D" * 2 ^ 16 + 0x2222 * 2 ^ 32) * 2 ^ 48))).run =
      some (.ok 0x222204) := by
  decide +kernel
/-- `A` is outside the struct field's set `F`. -/
theorem intToStructErrUnions_other :
    (intToStructErrUnions (bits 96 (1 + (code "A" * 2 ^ 16 + 0x2222 * 2 ^ 32) * 2 ^ 48))).run =
      some (.error .unspecified) := by
  decide +kernel
/-- A union holding an error as an `auto` struct's field (`v` at 0, `x` at 4) and as a tuple's. -/
theorem structUnionErrToInt_ok :
    (structUnionErrToInt #v[{ v := .e "A", x := 0x1111 }, { v := .x 0x2222, x := 0x3333 }]).run =
      some (.ok (bits 96 (code "A" * 2 ^ 16 + 0x1111 * 2 ^ 32 + 0x333322220001 * 2 ^ 48))) := by
  decide +kernel
theorem intToTupleUnionFields_ok :
    (intToTupleUnionFields (bits 96 (1 + (code "A" * 2 ^ 16 + 0x4444 * 2 ^ 32) * 2 ^ 48))).run =
      some (.ok 0x44440101) := by
  decide +kernel

def main : IO Unit := do
  let cA := code "A"
  let cB := code "B"
  let cC := code "C"
  let cD := code "D"
  let ue := unionErrToInt #v[.e "A", .x 0x1234]
  line "up_unionErrToInt" ((fun r => ixs (r &&& 0xffff0000#64)) <$> ue)
  line "up_unionErrToIntBytes" ((· &&& ~~~0xffff0000#64) <$> ue)
  line "up_intToErrUnions" (intToErrUnions (bits 64 (cB * 2 ^ 16 + (1 + 0x5678 * 2 ^ 16) * 2 ^ 32)))
  line "up_intToErrUnionsZero" (intToErrUnions (bits 64 ((1 + 0x5678 * 2 ^ 16) * 2 ^ 32)))
  line "up_intToErrUnionsOther" (intToErrUnions (bits 64 (cC * 2 ^ 16 + (1 + 0x5678 * 2 ^ 16) * 2 ^ 32)))
  line "up_intToAnyUnions" (intToAnyUnions (bits 64 (0x1111 + 2 ^ 16 + cD * 2 ^ 32)))
  line "up_intToAnyUnionsZero" (intToAnyUnions (bits 64 (0x1111 + 2 ^ 16)))
  line "up_intToOptErrUnions" (intToOptErrUnions (bits 64 (cB * 2 ^ 32)))
  line "up_intToOptErrUnionsNull" (intToOptErrUnions (bits 64 0))
  line "up_intToOptErrUnionsX" (intToOptErrUnions (bits 64 (2 ^ 16 * 2 ^ 32)))
  line "up_intToErrPayloadUnions" (intToErrPayloadUnions (bits 96 (0x5A * 2 ^ 16 * 2 ^ 48)))
  line "up_intToErrPayloadUnionsErr" (intToErrPayloadUnions (bits 96 (cA * 2 ^ 48)))
  line "up_intToErrPayloadUnionsX" (intToErrPayloadUnions (bits 96 ((0x33 + 2 ^ 32) * 2 ^ 48)))
  line "up_intToOptErrPayloadUnions" (intToOptErrPayloadUnions (bits 128 ((2 ^ 32 + 0x5A * 2 ^ 16) * 2 ^ 64)))
  line "up_intToOptErrPayloadUnionsErr" (intToOptErrPayloadUnions (bits 128 ((2 ^ 32 + cB) * 2 ^ 64)))
  line "up_intToOptErrPayloadUnionsNull" (intToOptErrPayloadUnions (bits 128 (0x5A * 2 ^ 16 * 2 ^ 64)))
  line "up_intToOptErrPayloadUnionsBadFlag" (intToOptErrPayloadUnions (bits 128 (2 * 2 ^ 32 * 2 ^ 64)))
  line "up_intToOptErrPayloadUnionsX" (intToOptErrPayloadUnions (bits 128 ((0x44 + 2 ^ 48) * 2 ^ 64)))
  line "up_unionOptToInt" (unionOptToInt #v[.o (some 0x11), .x 0x2233])
  line "up_unionOptToIntNull" (unionOptToInt #v[.o none, .n])
  line "up_intToOptUnions" (intToOptUnions (bits 64 (0x01440000 * 2 ^ 32)))
  line "up_intToOptUnionsNull" (intToOptUnions (bits 64 (0x00440000 * 2 ^ 32)))
  line "up_intToOptUnionsBadFlag" (intToOptUnions (bits 64 (0x02440000 * 2 ^ 32)))
  line "up_intToOptUnionsX" (intToOptUnions (bits 64 (0x22330001 * 2 ^ 32)))
  line "up_intToOptUnionsN" (intToOptUnions (bits 64 (2 * 2 ^ 32)))
  -- The codes of item 0 (bits 16 to 31) and item 1 (bits 64 to 79).
  let usCodes : BitVec 96 := 0x0000ffff00000000ffff0000#96
  let us := unionStructErrToInt #v[.s { e := "C", y := 0x1111 }, .s { e := "D", y := 0x2222 }]
  line "up_unionStructErrToInt" ((fun r => ixs (r &&& usCodes)) <$> us)
  line "up_unionStructErrToIntBytes" ((· &&& ~~~usCodes) <$> us)
  line "up_intToStructErrUnions" (intToStructErrUnions (bits 96 (1 + (cD * 2 ^ 16 + 0x2222 * 2 ^ 32) * 2 ^ 48)))
  line "up_intToStructErrUnionsOther" (intToStructErrUnions (bits 96 (1 + (cA * 2 ^ 16 + 0x2222 * 2 ^ 32) * 2 ^ 48)))
  line "up_intToStructErrUnionsZ" (intToStructErrUnions (bits 96 (1 + (1 + 0x77 * 2 ^ 16) * 2 ^ 48)))
  let su := structUnionErrToInt #v[{ v := .e "A", x := 0x1111 }, { v := .x 0x2222, x := 0x3333 }]
  line "up_structUnionErrToInt" ((fun r => ixs (r &&& usCodes)) <$> su)
  line "up_structUnionErrToIntBytes" ((· &&& ~~~usCodes) <$> su)
  line "up_intToStructUnionFields" (intToStructUnionFields (bits 96 (1 + (cB * 2 ^ 16 + 0x4444 * 2 ^ 32) * 2 ^ 48)))
  let tu := tupleUnionErrToInt #v[(.e "B", 0x1111), (.x 0x2222, 0x3333)]
  line "up_tupleUnionErrToInt" ((fun r => ixs (r &&& usCodes)) <$> tu)
  line "up_tupleUnionErrToIntBytes" ((· &&& ~~~usCodes) <$> tu)
  line "up_intToTupleUnionFields" (intToTupleUnionFields (bits 96 (1 + (cA * 2 ^ 16 + 0x4444 * 2 ^ 32) * 2 ^ 48)))

end PackedCasts.V0_14_1.ModelUnionPayloads
