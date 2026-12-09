import ZigLean.Mem.ErrWidth
import ZigLean.Mem.Repr

/-!
# Error storage in a representation cast (L07)

Zig 0.14.1 and 0.15.2 check only the outer types of a `@bitCast`, so they accept an array whose
items are error sets, error unions or optionals of these (`[2]E` ↔ `u32`, `[2]E!u16` ↔ `u64`).
The cast reinterprets memory, and there an error's bytes are its code in the compilation's
numbering (`errorTable`, `docs/air-json.md` §Error table): the error integer's storage bytes,
0 for no error. The symbolic `errFrag` bytes the model stores elsewhere are not those bytes, so
these dictionaries replace the storage ones for the two operands of such a cast only (`Emit.lean`,
`reprOpt`); a value never reaches memory with them.

Natively the cast checks no code (`tests/roadmap/packed-casts/error_items.zig`): code 0 in an
error set, a code without an error, and the code of an error outside the item's set all go on as
a corrupt value (`==` is false, `@intFromError` returns the code, a later `switch` panics
"switch on corrupt value" in a safe build). Nothing makes the cast itself stop, so the model says
`.unspecified` for those codes, never `.illegal`, which a partial-correctness proof may drop
(`Error.nativeStops`; the same rule as an optional's flag, `Enc.optionRepr`). An error that has
no code (outside the numbering, or the item's set) encodes as undefined bytes.

`dom`: the item's declared error set, `none` for `anyerror` (every error of the numbering).
-/

namespace Zig

/-- The error of code `c` in the numbering `names` (code `i + 1` is `names[i]`), within `dom`:
`none` for code 0; a code without an error, or one outside `dom`, is `.unspecified`. -/
def errOfCode (names : Array ErrName) (dom : Option ErrorDomain) (c : Nat) :
    Result (Option ErrName) :=
  if c = 0 then pure none
  else if h : c - 1 < names.size then
    let e := names[c - 1]
    if dom.all (·.names.contains e) then pure (some e) else throw .unspecified
  else throw .unspecified

/-- The code of `e` in `names` within `dom` at width `bits`, if it has one (`intFromErrorIn`'s
code). -/
def codeOfErr (bits : Nat) (names : Array ErrName) (dom : Option ErrorDomain) (e : ErrName) :
    Option Nat :=
  match errIndex e names.toList with
  | some i => if dom.all (·.names.contains e) && i + 1 ≤ errCapacity bits then some (i + 1) else none
  | none => none

/-- The error integer's bytes for `e` (`none`: code 0); undefined for an error without a code. -/
def codeBytes (bits : Nat) (names : Array ErrName) (dom : Option ErrorDomain) :
    Option ErrName → Array Byte
  | none => Enc.encode (0 : BitVec bits)
  | some e => match codeOfErr bits names dom e with
    | some c => Enc.encode (BitVec.ofNat bits c)
    | none => Array.replicate (errCodeSize bits) .undef

/-- The error of the error integer's bytes `bs` (`errOfCode`); undefined bytes are
`.unspecified` (`intOfBytes`). -/
def errOfCodeBytes (bits : Nat) (names : Array ErrName) (dom : Option ErrorDomain)
    (bs : Array Byte) : Result (Option ErrName) := do
  let c : BitVec bits ← Enc.decode bs
  errOfCode names dom c.toNat

/-- `?E` (`?anyerror`) as a cast operand: no flag, null is code 0. -/
def optionalErrorCodeEnc (bits : Nat) (names : Array ErrName) (dom : Option ErrorDomain) :
    Enc (Option ErrName) where
  size := errCodeSize bits
  align := errCodeAlign bits
  encode := codeBytes bits names dom
  decode := errOfCodeBytes bits names dom

/-- `E` (`anyerror`) as a cast operand: code 0 is `.unspecified`. -/
def errorCodeEnc (bits : Nat) (names : Array ErrName) (dom : Option ErrorDomain) : Enc ErrName where
  size := errCodeSize bits
  align := errCodeAlign bits
  encode e := codeBytes bits names dom (some e)
  decode bs := do
    match ← errOfCodeBytes bits names dom bs with
    | some e => pure e
    | none => throw .unspecified

/-- `E!T` as a cast operand: the error integer and the payload at `errUnionOffsetsW`, code 0 for
a payload (whose bytes are then decoded with `payload`), the payload bytes of an error undefined. -/
def errorUnionCodeEnc {α : Type} (bits : Nat) (names : Array ErrName) (dom : Option ErrorDomain)
    (payload : Enc α) : Enc (Except ErrName α) where
  size := errUnionSizeW bits payload.size payload.align
  align := Nat.max payload.align (errCodeAlign bits)
  encode v :=
    let (eo, po) := errUnionOffsetsW bits payload.size payload.align
    let size := errUnionSizeW bits payload.size payload.align
    match v with
    | .ok x => writeBytes (writeBytes (Array.replicate size .undef) eo (codeBytes bits names dom none))
        po (payload.encode x)
    | .error e => writeBytes (Array.replicate size .undef) eo (codeBytes bits names dom (some e))
  decode bs := do
    let (eo, po) := errUnionOffsetsW bits payload.size payload.align
    match ← errOfCodeBytes bits names dom (bs.extract eo (eo + errCodeSize bits)) with
    | none => .ok <$> payload.decode (bs.extract po (po + payload.size))
    | some e => pure (.error e)

/-- Code 0 is no error of an error set. -/
theorem errorCodeEnc_decode_zero (bits : Nat) (names : Array ErrName) (dom : Option ErrorDomain)
    (bs : Array Byte) (h : (Enc.decode bs : Result (BitVec bits)) = pure 0) :
    (errorCodeEnc bits names dom).decode bs = throw .unspecified := by
  show (do match ← errOfCodeBytes bits names dom bs with
    | some e => pure e
    | none => throw .unspecified : Result ErrName) = _
  simp only [errOfCodeBytes, h, pure_bind, errOfCode, BitVec.toNat_zero, if_true]
  rfl

end Zig
