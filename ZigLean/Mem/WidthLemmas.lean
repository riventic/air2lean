import ZigLean.Mem.ThreadWidth
import ZigLean.Mem.Thread
import ZigLean.Mem.Lemmas

/-!
# Pointer-width encodings: round trips and bounds (T02)

Proof-only (`ZigLean/Mem/Lemmas.lean`), so outside `ZigLean.lean`. For both widths: a pointer,
an optional pointer and a slice decode to what was encoded, with `PtrWidth.bytes`-sized
pointers; a decoded slice length, and so every byte count of a slice, is below
`PtrWidth.bound`. The 64-bit `Enc Slice` is lawful (`LawfulEnc Slice`).

The checked integer operations at every width (§Integer widths): an increment, a negation, a
product and a same-width `@intCast` in closed form, so that each target's translation of a C
integer type (`c_long` is 32 bits on wasm32, 64 on x86_64) is an instance of one statement.
An unsigned sum whose maximum is reserved (`addBelowMaxOpt`) is the closed form of
`@addWithOverflow` followed by a comparison with `maxInt` (`addWithOverflow_max_cases`).
-/

namespace Zig

/-! ## Thread handles -/

/-- A store of a `std.Thread` handle, at either width, is a store of an encoding: `w.bytes` bytes
that read back as the handle. -/
theorem threadEnc_lawful (w : PtrWidth) : @LawfulEnc ThreadId (threadEnc w) :=
  letI := threadEnc w
  have hn : w.bytes ≤ 16 := by cases w <;> decide
  { size_encode := fun _ => handleBytes_size _ hn
    decode_encode := fun t => by
      show (do match ← handleOfBytes w.bytes (handleBytes (.thread t) w.bytes) with
        | .thread tid => pure tid
        | _ => throw .unspecified : Result ThreadId) = pure t
      rw [handleOfBytes_handleBytes _ (by cases w <;> decide) hn]; rfl }

/-- The 64-bit handle is `ZigLean/Mem/Thread.lean`'s. -/
theorem threadEnc_w64 : threadEnc .w64 = (inferInstance : Enc ThreadId) := rfl

/-! ## Integer widths -/

/-- A checked signed increment of a `w`-bit integer: overflow exactly at the maximum. -/
def succSigned {w : Nat} (n : BitVec w) : Result (BitVec w) :=
  if 2 ^ (w - 1) ≤ n.toInt + 1 then throw .overflow else pure (n + 1)

/-- A checked unsigned increment of a `w`-bit integer. -/
def succUnsigned {w : Nat} (n : BitVec w) : Result (BitVec w) :=
  if 2 ^ w ≤ n.toNat + 1 then throw .overflow else pure (n + 1)

/-- A checked signed negation: overflow exactly at the minimum. -/
def negSigned {w : Nat} (n : BitVec w) : Result (BitVec w) :=
  if n.toInt = -2 ^ (w - 1) then throw .overflow else pure (-n)

/-- An unsigned product, `none` when it does not fit `w` bits. -/
def mulUnsignedOpt {w : Nat} (a b : BitVec w) : Option (BitVec w) :=
  if 2 ^ w ≤ a.toNat * b.toNat then none else some (a * b)

/-- An unsigned sum whose maximum is reserved: `none` when the sum does not fit `w` bits or is
the maximum `2 ^ w - 1` itself. -/
def addBelowMaxOpt {w : Nat} (a b : BitVec w) : Option (BitVec w) :=
  if 2 ^ w - 1 ≤ a.toNat + b.toNat then none else some (a + b)

theorem two_pow_pred {w : Nat} (hw : 1 ≤ w) : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  simp [Int.pow_succ]; omega

theorem add_one_signed_eq {w : Nat} (hw : 2 ≤ w) (n : BitVec w) :
    add true n 1 = succSigned n := by
  have h1 : (1#w).toInt = 1 := BitVec.toInt_one (by omega)
  have hlo := BitVec.le_two_mul_toInt (x := n)
  have hp := two_pow_pred (w := w) (by omega)
  unfold succSigned add
  by_cases h : 2 ^ (w - 1) ≤ n.toInt + 1
  · simp [BitVec.saddOverflow, Error.ifSafe, h1, h]
  · have : ¬ (n.toInt + 1 < -2 ^ (w - 1)) := by omega
    simp [BitVec.saddOverflow, h1, h, this]

theorem add_one_unsigned_eq {w : Nat} (hw : 1 ≤ w) (n : BitVec w) :
    add false n 1 = succUnsigned n := by
  have h1 : (1#w).toNat = 1 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  unfold succUnsigned add
  by_cases h : 2 ^ w ≤ n.toNat + 1 <;> simp [BitVec.uaddOverflow, Error.ifSafe, h1, h]

/-- `@addWithOverflow` on unsigned operands, then a comparison of the sum with the maximum `m`
(`maxInt`): the overflow bit is set, or the sum is `m`, or neither and the sum is
`addBelowMaxOpt`'s. Each case fixes what the code's two tests read, so a translation of
`r[1] != 0 or r[0] == maxInt` is decided by `simp` in each. -/
theorem addWithOverflow_max_cases {w : Nat} (a b m : BitVec w) (hm : m.toNat = 2 ^ w - 1) :
    ((addWithOverflow false a b).2 = 1 ∧ addBelowMaxOpt a b = none) ∨
    ((addWithOverflow false a b).2 = 0 ∧ (addWithOverflow false a b).1 = m ∧
      addBelowMaxOpt a b = none) ∨
    ((addWithOverflow false a b).2 = 0 ∧ (addWithOverflow false a b).1 ≠ m ∧
      addBelowMaxOpt a b = some (addWithOverflow false a b).1) := by
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  by_cases hov : 2 ^ w ≤ a.toNat + b.toNat
  · have : 2 ^ w - 1 ≤ a.toNat + b.toNat := by omega
    exact .inl (by simp [addWithOverflow, BitVec.uaddOverflow, addBelowMaxOpt, hov, this])
  · have hlt : a.toNat + b.toNat < 2 ^ w := by omega
    have he : a + b = m ↔ a.toNat + b.toNat = 2 ^ w - 1 := by
      constructor
      · intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt, hm] at this; exact this
      · intro h; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt, hm]; exact h
    by_cases hr : a.toNat + b.toNat = 2 ^ w - 1
    · have h1 : 2 ^ w - 1 < 2 ^ w := by omega
      exact .inr (.inl (by
        simp [addWithOverflow, BitVec.uaddOverflow, addBelowMaxOpt, he.mpr hr, hr, h1]))
    · have : ¬ 2 ^ w - 1 ≤ a.toNat + b.toNat := by omega
      exact .inr (.inr (by
        simp [addWithOverflow, BitVec.uaddOverflow, addBelowMaxOpt, hov, mt he.mp hr, this]))

/-- An unsigned `@intCast` to `m` bits, from any width: the value when it fits, else the check's
outcome (`Error.ifSafe`). -/
theorem intCast_unsigned_eq {n : Nat} (m : Nat) (a : BitVec n) (safe : Bool) :
    intCast false false m a safe =
      if a.toNat < 2 ^ m then pure (BitVec.ofNat m a.toNat) else throw (.ifSafe safe .overflow) := by
  have hp : ((2 ^ m : Nat) : Int) = (2 : Int) ^ m := by push_cast; rfl
  have hc : (0 ≤ (a.toNat : Int) ∧ (a.toNat : Int) ≤ 2 ^ m - 1) ↔ a.toNat < 2 ^ m := by omega
  simp only [intCast, val, intLo_unsigned, intHi_unsigned, Bool.false_eq_true, ↓reduceIte, hc,
    BitVec.ofInt_natCast]

/-- `@mulWithOverflow` on unsigned operands: the wrapped product and whether the exact product
reaches `2 ^ w`. -/
theorem mulWithOverflow_unsigned {w : Nat} (a b : BitVec w) :
    mulWithOverflow false a b = (a * b, if 2 ^ w ≤ a.toNat * b.toNat then 1 else 0) := by
  simp [mulWithOverflow, BitVec.umulOverflow]

/-- A sum below the reserved maximum is the exact sum. -/
theorem addBelowMaxOpt_eq_some {w : Nat} (a b : BitVec w) (h : a.toNat + b.toNat < 2 ^ w - 1) :
    addBelowMaxOpt a b = some (a + b) ∧ (a + b).toNat = a.toNat + b.toNat := by
  refine ⟨by simp [addBelowMaxOpt, Nat.not_le.mpr h], ?_⟩
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

theorem addBelowMaxOpt_eq_none_iff {w : Nat} (a b : BitVec w) :
    addBelowMaxOpt a b = none ↔ 2 ^ w - 1 ≤ a.toNat + b.toNat := by
  unfold addBelowMaxOpt; split <;> simp [*]

theorem sub_zero_signed_eq {w : Nat} (hw : 1 ≤ w) (n : BitVec w) :
    sub true 0 n = negSigned n := by
  have hlo := BitVec.le_two_mul_toInt (x := n)
  have hhi := BitVec.two_mul_toInt_lt (x := n)
  have hp := two_pow_pred (w := w) hw
  unfold negSigned sub
  by_cases h : n.toInt = -2 ^ (w - 1)
  · simp [BitVec.ssubOverflow, Error.ifSafe, h]
  · have h2 : ¬ (2 ^ (w - 1) ≤ -n.toInt) := by omega
    have h3 : ¬ (-n.toInt < -2 ^ (w - 1)) := by omega
    simp [BitVec.ssubOverflow, h, h2, h3]

/-- A signed `@intCast` to the same width never fails. -/
theorem intCast_signed_same {w : Nat} (hw : 1 ≤ w) (n : BitVec w) :
    intCast true true w n = pure n := by
  have hlo := BitVec.le_two_mul_toInt (x := n)
  have hhi := BitVec.two_mul_toInt_lt (x := n)
  have hp := two_pow_pred (w := w) hw
  have h0 : 0 < w := by omega
  have : intLo true w ≤ n.toInt ∧ n.toInt ≤ intHi true w := by
    simp only [intLo, intHi, h0, and_self, ↓reduceIte]; constructor <;> omega
  simp [intCast, val, this, BitVec.ofInt_toInt]

theorem ptrFrags_size (w : PtrWidth) (p : Ptr) : (ptrFrags w p).size = w.bytes := by
  cases w <;> simp [ptrFrags, PtrWidth.bytes]

theorem ptrEnc_size_encode (w : PtrWidth) (p : Ptr) : ((ptrEnc w).encode p).size = w.bytes :=
  ptrFrags_size w p

theorem ptrEnc_roundtrip (w : PtrWidth) (p : Ptr) : (ptrEnc w).decode ((ptrEnc w).encode p) = pure p := by
  delta ptrEnc ptrFrags
  cases w
  · have hr : (Array.finRange 8).extract 0 4 = #[0, 1, 2, 3] := by decide
    simp [PtrWidth.bytes, hr, pure, ExceptT.pure, ExceptT.mk]
  · have hr : (Array.finRange 8).extract 0 8 = #[0, 1, 2, 3, 4, 5, 6, 7] := by decide
    simp [PtrWidth.bytes, hr, pure, ExceptT.pure, ExceptT.mk]

theorem optPtrEnc_roundtrip (w : PtrWidth) (v : Option Ptr) :
    (optPtrEnc w).decode ((optPtrEnc w).encode v) = pure v := by
  delta optPtrEnc ptrEnc ptrFrags
  cases v with
  | none => cases w <;> simp [PtrWidth.bytes, pure, ExceptT.pure, ExceptT.mk]
  | some p =>
    cases w
    · have hr : (Array.finRange 8).extract 0 4 = #[0, 1, 2, 3] := by decide
      simp [PtrWidth.bytes, hr, pure, ExceptT.pure, ExceptT.mk, Functor.map, ExceptT.map]
      intro h
      have := congrArg (·[0]?) h
      simp at this
    · have hr : (Array.finRange 8).extract 0 8 = #[0, 1, 2, 3, 4, 5, 6, 7] := by decide
      simp [PtrWidth.bytes, hr, pure, ExceptT.pure, ExceptT.mk, Functor.map, ExceptT.map]
      intro h
      have := congrArg (·[0]?) h
      simp at this

/-- The length bytes of a `usize` of the width: `bytes` bytes, decoding to the value. -/
theorem usizeEnc_lawful (w : PtrWidth) (n : BitVec w.bits) :
    (Enc.encode n).size = w.bytes ∧ Enc.decode (Enc.encode n) = pure n := by
  cases w
  · exact ⟨LawfulEnc.size_encode (α := BitVec 32) n, LawfulEnc.decode_encode (α := BitVec 32) n⟩
  · exact ⟨LawfulEnc.size_encode (α := BitVec 64) n, LawfulEnc.decode_encode (α := BitVec 64) n⟩

theorem sliceEnc_size_encode (w : PtrWidth) (s : SliceOf w.bits) :
    ((sliceEnc w).encode s).size = 2 * w.bytes := by
  show ((ptrEnc w).encode s.ptr ++ Enc.encode s.len).size = _
  rw [Array.size_append, ptrEnc_size_encode, (usizeEnc_lawful w s.len).1]
  omega

/-- The first half of a stored slice is its stored pointer. -/
theorem sliceEnc_extract_ptr (w : PtrWidth) (s : SliceOf w.bits) :
    ((sliceEnc w).encode s).extract 0 w.bytes = (ptrEnc w).encode s.ptr := by
  show ((ptrEnc w).encode s.ptr ++ Enc.encode s.len).extract 0 w.bytes = _
  rw [Array.extract_append, ← ptrEnc_size_encode w s.ptr, Array.extract_size]
  simp

/-- A stored pointer is never the zero bytes of `null`. -/
theorem ptrEnc_ne_zero (w : PtrWidth) (p : Ptr) : (ptrEnc w).encode p ≠ Array.replicate w.bytes (.int 0) := by
  delta ptrEnc ptrFrags
  intro h
  have h := congrArg (·[0]?) h
  cases w <;> simp [PtrWidth.bytes] at h

/-- A slice of either width decodes to what was encoded: the pointer's `bytes` fragments,
then the length's `bytes` little-endian bytes. -/
theorem sliceEnc_roundtrip (w : PtrWidth) (s : SliceOf w.bits) :
    (sliceEnc w).decode ((sliceEnc w).encode s) = pure s := by
  have hp := ptrEnc_roundtrip w s.ptr
  have hs := ptrEnc_size_encode w s.ptr
  obtain ⟨hls, hl⟩ := usizeEnc_lawful w s.len
  show (do pure (⟨← (ptrEnc w).decode
      (((ptrEnc w).encode s.ptr ++ Enc.encode s.len).extract 0 w.bytes),
    ← (Enc.decode (((ptrEnc w).encode s.ptr ++ Enc.encode s.len).extract w.bytes (2 * w.bytes)) :
      Result (BitVec w.bits))⟩ : SliceOf w.bits)) = pure s
  have h1 : ((ptrEnc w).encode s.ptr ++ Enc.encode s.len).extract 0 w.bytes = (ptrEnc w).encode s.ptr :=
    sliceEnc_extract_ptr w s
  have h2 : ((ptrEnc w).encode s.ptr ++ Enc.encode s.len).extract w.bytes (2 * w.bytes) =
      Enc.encode s.len := by
    rw [Array.extract_append, hs, show 2 * w.bytes - w.bytes = (Enc.encode s.len).size by omega]
    simp only [Nat.sub_self, Array.extract_size]
    have : ((ptrEnc w).encode s.ptr).extract w.bytes (2 * w.bytes) = #[] := by
      simp [hs, Nat.min_le_right]
    rw [this, Array.empty_append]
  simp only [h1, h2, hp, hl, pure_bind]

instance : LawfulEnc Slice32 where
  size_encode s := by
    delta instEncSlice32
    exact sliceEnc_size_encode .w32 s
  decode_encode s := by
    delta instEncSlice32
    exact sliceEnc_roundtrip .w32 s

/-- `?[]T` of either width reads back as stored: a slice's first byte is a pointer's, never `null`'s zero. -/
theorem optSliceEnc_lawful (w : PtrWidth) : @LawfulEnc (Option (SliceOf w.bits)) (optSliceEnc w) := by
  refine @LawfulEnc.mk _ (optSliceEnc w) (fun v => ?_) (fun v => ?_)
  · cases v with
    | none => cases w <;> rfl
    | some s => exact sliceEnc_size_encode w s
  · cases v with
    | none => cases w <;> rfl
    | some s =>
      have hn : ((sliceEnc w).encode s).extract 0 w.bytes ≠ Array.replicate w.bytes (.int 0) :=
        sliceEnc_extract_ptr w s ▸ ptrEnc_ne_zero w s.ptr
      show (if ((sliceEnc w).encode s).extract 0 w.bytes == Array.replicate w.bytes (.int 0) then pure none
        else some <$> (sliceEnc w).decode ((sliceEnc w).encode s)) = pure (some s)
      rw [beq_false_of_ne hn, sliceEnc_roundtrip]
      rfl

/-! ### C/allowzero pointers in memory at either width -/

/-- A stored C/allowzero pointer has the bytes of the optional pointer that is `none` exactly at
`Ptr.null`. -/
theorem nullablePtrEncOf_encode (w : PtrWidth) (p : Ptr) : (nullablePtrEncOf w).encode p =
    (optPtrEnc w).encode (if p = Ptr.null then none else some p) := by
  show (if p = Ptr.null then Array.replicate w.bytes (.int 0) else (ptrEnc w).encode p) = _
  by_cases h : p = Ptr.null
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl

/-- Reading a C/allowzero pointer is reading an optional pointer, `none` read as `Ptr.null`. -/
theorem nullablePtrEncOf_decode (w : PtrWidth) (bs : Array Byte) : (nullablePtrEncOf w).decode bs =
    (fun o => o.getD Ptr.null) <$> (optPtrEnc w).decode bs := by
  show (if bs.extract 0 w.bytes == Array.replicate w.bytes (.int 0) then pure Ptr.null
      else (ptrEnc w).decode bs) = (fun o => o.getD Ptr.null) <$>
    (if bs.extract 0 w.bytes == Array.replicate w.bytes (.int 0) then pure none
      else some <$> (ptrEnc w).decode bs)
  by_cases hz : (bs.extract 0 w.bytes == Array.replicate w.bytes (.int 0)) = true
  · rw [if_pos hz, if_pos hz, map_pure]; rfl
  · rw [if_neg hz, if_neg hz, Functor.map_map]
    exact (id_map _).symm

theorem nullablePtrEncOf_size_encode (w : PtrWidth) (p : Ptr) :
    ((nullablePtrEncOf w).encode p).size = w.bytes := by
  show (if p = Ptr.null then Array.replicate w.bytes (.int 0) else (ptrEnc w).encode p).size = _
  by_cases h : p = Ptr.null
  · rw [if_pos h, Array.size_replicate]
  · rw [if_neg h]; exact ptrEnc_size_encode w p

/-- A stored C/allowzero pointer reads back as written, `Ptr.null` included. -/
theorem nullablePtrEncOf_roundtrip (w : PtrWidth) (p : Ptr) :
    (nullablePtrEncOf w).decode ((nullablePtrEncOf w).encode p) = pure p := by
  rw [nullablePtrEncOf_decode, nullablePtrEncOf_encode, optPtrEnc_roundtrip]
  by_cases h : p = Ptr.null
  · rw [if_pos h, map_pure, h]; rfl
  · rw [if_neg h, map_pure]; rfl

theorem nullablePtrEncOf_lawful (w : PtrWidth) : @LawfulEnc Ptr (nullablePtrEncOf w) :=
  @LawfulEnc.mk Ptr (nullablePtrEncOf w) (nullablePtrEncOf_size_encode w) (nullablePtrEncOf_roundtrip w)

/-- `w.bytes` zero bytes (from `@memset`, a zero-initialised global or a null `?*T`) read as
address zero, never as an allocation. -/
theorem nullablePtrEncOf_decode_zero (w : PtrWidth) :
    (nullablePtrEncOf w).decode (Array.replicate w.bytes (.int 0)) = pure Ptr.null := by
  show (if (Array.replicate w.bytes (Byte.int 0)).extract 0 w.bytes ==
        Array.replicate w.bytes (Byte.int 0)
      then pure Ptr.null else (ptrEnc w).decode (Array.replicate w.bytes (Byte.int 0))) = _
  rw [if_pos (by cases w <;> decide)]

theorem nullableSliceEncOf_size_encode (w : PtrWidth) (s : SliceOf w.bits) :
    ((nullableSliceEncOf w).encode s).size = 2 * w.bytes := by
  show ((nullablePtrEncOf w).encode s.ptr ++ Enc.encode s.len).size = _
  rw [Array.size_append, nullablePtrEncOf_size_encode, (usizeEnc_lawful w s.len).1]
  omega

/-- A stored nullable slice (`[]allowzero T`) reads back as written, at address zero too. -/
theorem nullableSliceEncOf_roundtrip (w : PtrWidth) (s : SliceOf w.bits) :
    (nullableSliceEncOf w).decode ((nullableSliceEncOf w).encode s) = pure s := by
  have hp := nullablePtrEncOf_roundtrip w s.ptr
  have hs := nullablePtrEncOf_size_encode w s.ptr
  obtain ⟨hls, hl⟩ := usizeEnc_lawful w s.len
  show (do pure (⟨← (nullablePtrEncOf w).decode
      (((nullablePtrEncOf w).encode s.ptr ++ Enc.encode s.len).extract 0 w.bytes),
    ← (Enc.decode (((nullablePtrEncOf w).encode s.ptr ++ Enc.encode s.len).extract w.bytes
      (2 * w.bytes)) : Result (BitVec w.bits))⟩ : SliceOf w.bits)) = pure s
  have h1 : ((nullablePtrEncOf w).encode s.ptr ++ Enc.encode s.len).extract 0 w.bytes =
      (nullablePtrEncOf w).encode s.ptr := by
    rw [Array.extract_append, ← hs, Array.extract_size]
    simp
  have h2 : ((nullablePtrEncOf w).encode s.ptr ++ Enc.encode s.len).extract w.bytes (2 * w.bytes) =
      Enc.encode s.len := by
    rw [Array.extract_append, hs, show 2 * w.bytes - w.bytes = (Enc.encode s.len).size by omega]
    simp only [Nat.sub_self, Array.extract_size]
    have : ((nullablePtrEncOf w).encode s.ptr).extract w.bytes (2 * w.bytes) = #[] := by
      simp [hs, Nat.min_le_right]
    rw [this, Array.empty_append]
  simp only [h1, h2, hp, hl, pure_bind]

theorem nullableSliceEncOf_lawful (w : PtrWidth) : @LawfulEnc (SliceOf w.bits) (nullableSliceEncOf w) :=
  @LawfulEnc.mk (SliceOf w.bits) (nullableSliceEncOf w) (nullableSliceEncOf_size_encode w)
    (nullableSliceEncOf_roundtrip w)

/-- A decoded slice length, and so the byte count of every slice of items of at most 1 byte,
is below `2 ^ bits`. -/
theorem sliceEnc_len_lt (w : PtrWidth) {bs : Array Byte} {s : SliceOf w.bits}
    (_ : (sliceEnc w).decode bs = pure s) : s.len.toNat < w.bound :=
  s.len.isLt

/-! ## The `.w64` definitions are the 64-bit model

Moved from `ZigLean/Mem/Width.lean`, which `ZigLean.lean` imports: these equations unfold
the 64-bit runtime definitions, so a differential mutation of one of them (`scripts/mutate.sh`)
must not break the runtime build. -/

theorem ptrFrags_w64 (p : Ptr) : ptrFrags .w64 p = (Array.finRange 8).map (.ptrFrag p) := by
  simp only [ptrFrags, PtrWidth.bytes]
  rw [show (Array.finRange 8).extract 0 8 = Array.finRange 8 by decide]

/-- The 64-bit instance is the existing `Enc Ptr` (`ZigLean/Mem/Enc.lean`). -/
theorem ptrEnc_w64 : ptrEnc .w64 = (inferInstance : Enc Ptr) := by
  have h : ∀ p, ptrFrags .w64 p = (Array.finRange 8).map (.ptrFrag p) := ptrFrags_w64
  simp only [ptrEnc, h]
  rfl

/-- The 64-bit instance is the existing `Enc (Option Ptr)`. -/
theorem optPtrEnc_w64 : optPtrEnc .w64 = (inferInstance : Enc (Option Ptr)) := by
  have h : ∀ p, ptrFrags .w64 p = (Array.finRange 8).map (.ptrFrag p) := ptrFrags_w64
  have he : ptrEnc .w64 = (inferInstance : Enc Ptr) := ptrEnc_w64
  simp only [optPtrEnc, h]
  rfl

/-- At `.w64`, a slice has the bytes of the existing `Enc Slice`. -/
theorem sliceEnc_w64_encode (s : Slice) : (sliceEnc .w64).encode s.toOf = Enc.encode s := by
  have he : ptrEnc .w64 = (inferInstance : Enc Ptr) := ptrEnc_w64
  show (ptrEnc .w64).encode s.ptr ++ Enc.encode s.len = _
  rw [he]
  rfl

theorem sliceEnc_w64_decode (bs : Array Byte) :
    (sliceEnc .w64).decode bs = Slice.toOf <$> (Enc.decode bs : Result Slice) := by
  have he : ptrEnc .w64 = (inferInstance : Enc Ptr) := ptrEnc_w64
  show (do pure (⟨← (ptrEnc .w64).decode (bs.extract 0 8),
      ← (Enc.decode (bs.extract 8 16) : Result (BitVec 64))⟩ : SliceOf 64)) = _
  rw [he]
  show _ = Slice.toOf <$> (do pure (⟨← (Enc.decode (bs.extract 0 8) : Result Ptr),
      ← (Enc.decode (bs.extract 8 16) : Result (BitVec 64))⟩ : Slice))
  simp only [map_bind, map_pure]
  rfl

theorem sliceEnc_w64_size : (sliceEnc .w64).size = Enc.size Slice := rfl

/-- The 64-bit slice (`Enc Slice`) reads back as stored: its pointer, then its length (a slice in
an error union `E![]T` that a rule stores and loads whole, `LawfulEnc (Except ErrName α)`). -/
instance : LawfulEnc Slice where
  size_encode s := by
    rw [← sliceEnc_w64_encode, ← sliceEnc_w64_size]
    exact sliceEnc_size_encode .w64 s.toOf
  decode_encode s := by
    have h := sliceEnc_roundtrip .w64 s.toOf
    rw [sliceEnc_w64_encode, sliceEnc_w64_decode] at h
    obtain ⟨d, hd⟩ : ∃ d, (Enc.decode (Enc.encode s) : Result Slice) = ExceptT.mk d := ⟨_, rfl⟩
    rw [hd] at h ⊢
    rcases d with _ | _ | ⟨p, l⟩ <;> cases h <;> rfl

theorem sliceEnc_w64_align : (sliceEnc .w64).align = Enc.align Slice := rfl

/-- The 64-bit C/allowzero storage dictionary is the existing `nullablePtrEnc`. -/
theorem nullablePtrEncOf_w64 : nullablePtrEncOf .w64 = nullablePtrEnc := by
  simp only [nullablePtrEncOf]
  rfl

/-- At `.w64`, a nullable slice has the bytes of the existing `nullableSliceEnc`. -/
theorem nullableSliceEncOf_w64_encode (s : Slice) :
    (nullableSliceEncOf .w64).encode s.toOf = nullableSliceEnc.encode s := by
  show (nullablePtrEncOf .w64).encode s.ptr ++ Enc.encode s.len = _
  rw [nullablePtrEncOf_w64]
  rfl

theorem Ptr.elemSubOf_64 (p : Ptr) (size : Nat) (i : BitVec 64) :
    p.elemSubOf size i = p.elemSub size i := rfl

/-- The signed and the unsigned reading of an item index agree below half the address space. -/
theorem Ptr.elemSigned_eq_elemOf (p : Ptr) (size : Nat) {w : Nat} {i : BitVec w}
    (h : 2 * i.toNat < 2 ^ w) : p.elemSigned size i = p.elemOf size i := by
  simp only [Ptr.elemSigned, Ptr.elemOf, BitVec.toInt_eq_toNat_of_lt h]

theorem Ptr.elemSubSigned_eq_elemSubOf (p : Ptr) (size : Nat) {w : Nat} {i : BitVec w}
    (h : 2 * i.toNat < 2 ^ w) : p.elemSubSigned size i = p.elemSubOf size i := by
  simp only [Ptr.elemSubSigned, Ptr.elemSubOf, BitVec.toInt_eq_toNat_of_lt h]

theorem indexOf_64 {α : Type} (a : Array α) (i : BitVec 64) : indexOf a i = index a i := rfl

theorem vindexOf_64 {α : Type} {k : Nat} (a : Vector α k) (i : BitVec 64) :
    vindexOf a i = vindex a i := rfl

theorem lenOf_64 {α : Type} (a : Array α) : lenOf 64 a = len a := rfl

theorem memsetOf_64 {α : Type} [Enc α] (align : Nat) (p : Ptr) (k : BitVec 64) (v : Option α) :
    memsetOf align p k v = memset align p k v := rfl

theorem memmoveOf_64 (size dstAlign srcAlign : Nat) (dst src : Ptr) (k : BitVec 64) :
    memmoveOf size dstAlign srcAlign dst src k = memmove size dstAlign srcAlign dst src k := rfl

theorem readSliceOf_64 (α : Type) [Enc α] (align : Nat) (s : Slice) :
    readSliceOf α align s.toOf = readSlice α align s := rfl

namespace Wasm32
open scoped Zig.Wasm32

/-- The 4-byte encodings that a 32-bit translation opens are lawful. -/
instance : LawfulEnc Ptr where
  size_encode p := ptrEnc_size_encode .w32 p
  decode_encode p := ptrEnc_roundtrip .w32 p

instance : LawfulEnc (Option Ptr) where
  size_encode v := by cases v <;> simp [Enc.encode, Enc.size, ptrFrags_size]
  decode_encode v := optPtrEnc_roundtrip .w32 v

instance : LawfulEnc ThreadId := threadEnc_lawful .w32

example : Enc.size ThreadId = 4 := rfl
example : Enc.size Ptr = 4 := rfl
example : Enc.size (Option Ptr) = 4 := rfl
example : Enc.size Slice32 = 8 := rfl
example : Enc.size (Option Slice32) = 8 := rfl

end Wasm32

end Zig
