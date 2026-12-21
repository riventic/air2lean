import ZigLean
import ZigLean.Mem.Lemmas

/-!
# `noreturn` in memory: the encodings (B1)

`noreturn` is `Empty`. Its encoding has no bytes and decodes nothing (`.illegal`); `?noreturn`
has no bytes and always decodes as null; an `E!noreturn` is its error code, and a code that names
no error (the success arm) is `.illegal`. `??noreturn` is a flag byte at offset 0.
-/

open Zig

namespace NoreturnMemoryLaws

theorem noreturn_size : Enc.size Empty = 0 ∧ Enc.align Empty = 1 := ⟨rfl, rfl⟩

theorem noreturn_decode (bs : Array Byte) : (Enc.decode bs : Result Empty).run = some (.error .illegal) :=
  rfl

theorem optional_size : Enc.size (Option Empty) = 0 ∧ Enc.align (Option Empty) = 1 := ⟨rfl, rfl⟩

/-- Whatever the bytes, `?noreturn` is null. -/
theorem optional_decode (bs : Array Byte) : (Enc.decode bs : Result (Option Empty)) = pure none :=
  rfl

theorem optional_lawful : LawfulEnc (Option Empty) := inferInstance

/-- `??noreturn`: a flag byte, null (0) or the inner null (1). -/
theorem optional2_size : Enc.size (Option (Option Empty)) = 1 := rfl
theorem optional2_inner :
    (Enc.decode #[.int 1] : Result (Option (Option Empty))).run = some (.ok (some none)) := by
  decide +kernel
theorem optional2_null :
    (Enc.decode #[.int 0] : Result (Option (Option Empty))).run = some (.ok none) := by
  decide +kernel

/-- `[3]?noreturn` has no bytes. -/
theorem array_size : Enc.size (Vector (Option Empty) 3) = 0 := rfl

/-- `anyerror!noreturn`: the 2-byte error code; the zero code (success) has no payload. -/
theorem errorUnion_size : Enc.size (Except ErrName Empty) = 2 ∧ Enc.align (Except ErrName Empty) = 2 :=
  ⟨rfl, rfl⟩
theorem errorUnion_zero :
    (Enc.decode #[.int 0, .int 0] : Result (Except ErrName Empty)).run = some (.error .illegal) := by
  decide +kernel
theorem errorUnion_error :
    (Enc.decode (Enc.encode (Except.error "Alpha" : Except ErrName Empty)) :
      Result (Except ErrName Empty)) = pure (.error "Alpha") :=
  LawfulEnc.decode_encode _

end NoreturnMemoryLaws
