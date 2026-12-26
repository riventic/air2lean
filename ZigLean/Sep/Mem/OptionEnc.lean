import ZigLean.Sep.Mem.Try

/-!
# The encoding of an optional is lawful

`?T` (`T` not a pointer) reads back what it wrote when `T` does and `T`'s decoding looks only at
`T`'s own bytes (`PrefixDecode`: the flag follows the payload). With this instance the typed store
and load rules apply to an optional as a whole, for example a struct field `?u64`.
-/

namespace Zig

instance {α : Type} [Enc α] [LawfulEnc α] [PrefixDecode α] : LawfulEnc (Option α) where
  size_encode v := by
    have hlt : Enc.size α < alignUp (Enc.size α + 1) (Enc.align α) := opt_size_lt
    cases v with
    | none => simp [Enc.encode, Enc.size, padTo]; omega
    | some x =>
      have := LawfulEnc.size_encode x
      simp [Enc.encode, Enc.size, padTo]; omega
  decode_encode v := by
    have hlt : Enc.size α < alignUp (Enc.size α + 1) (Enc.align α) := opt_size_lt
    cases v with
    | none => simp [Enc.encode, Enc.decode, padTo, Array.getElem?_append, Array.getElem_push]
    | some x =>
      have hx := LawfulEnc.size_encode x
      have hs : (Enc.encode (some x)).size = Enc.size (Option α) := by
        simp [Enc.encode, Enc.size, padTo]; omega
      refine opt_decode_of (hs ▸ opt_size_lt) ?_ ?_
      · simp [Enc.encode, padTo, Array.getElem?_append, Array.getElem_push, hx]
      · have : (Enc.encode (some x)).extract 0 (Enc.size α) = Enc.encode x := by
          simp [Enc.encode, padTo, Array.extract_append, hx]
        rw [this]; exact LawfulEnc.decode_encode x

end Zig
