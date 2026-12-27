import ZigLean.Endian
import ZigLean.Mem.NullLemmas
import ZigLean.ReprCast
import ZigLean.PackedLemmas
import ZigLean.PackedRepr
import ZigLean.VecMem

/-!
# Byte order: round trips (T03)

Proof-only (it imports `ZigLean/Mem/Lemmas.lean` through `ZigLean.ReprCast`), so outside
`ZigLean.lean`. For both byte orders (`Zig.ByteOrder`):

* `intEncOf_lawful`, `sliceEncOf_lawful`, `optSliceEncOf_lawful`, `nullableSliceEncAt_lawful`:
  integers of every width, slices, optional and nullable slices read back as stored; `floatEncOf_decode_encode`: so does a float
  that is not a NaN; `intEncExt_lawful`: so does an integer stored with its padding extended;
  each at every alignment cap (`capValid`; `intSizeAt_eight_mul`: a capped size is whole bytes);
* `floatEncOf_nan_int`, `floatEncOf_decode_encode_nan`: a stored NaN's bytes are undefined, so
  an integer or float read of them is `.unspecified` (`docs/architecture-audit/nan-bits.md`);
* `Vec.packedEncOf_lawful`: a vector reads back as stored, whenever its lanes' bits do;
* `readBits_arrange_writeField_same`/`_disjoint`: a bit-pointer store at either order reads back
  through a bit-pointer load, and leaves a disjoint field unchanged;
* `PackedU.leBytes_leBytes`, `PackedU.leBytes_intBytesOf`, `PackedU.bitsAt_intBytesOf`: a
  packed union's ops at `.big` are the little-endian ones conjugated by an involution, and a
  union made from bits has those bits at both orders;
* `intBytesOf_big`: the big-endian value bytes are the little-endian ones reversed, and
  `intEncOf_big_u32`/`intEncOf_little_u32` give the concrete bytes of `0x01020304`.

The `.little` instances are the existing little-endian definitions by `rfl`
(`intEncOf_little`, …, `ZigLean/Endian.lean`), so their existing proofs apply unchanged.
-/

namespace Zig

/-- The value bytes of `v` at order `o` read back at order `o`. -/
theorem intOfBytesOf_padTo (o : ByteOrder) {n : Nat} (v : BitVec n) (size : Nat) :
    intOfBytesOf o n (padTo size (intBytesOf o v)) false = pure v := by
  have hb := intBytes_size v
  cases o with
  | little => exact intOfBytes_of_extract v (by simp [intBytesOf, padTo, ← hb])
  | big =>
    show intOfBytes n ((padTo size (intBytes v).reverse).extract 0 ((n + 7) / 8)).reverse false = _
    have : (padTo size (intBytes v).reverse).extract 0 ((n + 7) / 8) = (intBytes v).reverse := by
      simp [padTo, Array.extract_append, hb]
    rw [this, Array.reverse_reverse]
    exact intOfBytes_intBytes v

/-- The value bytes fit the ABI size under every alignment cap. -/
theorem intBytes_le_intSizeAt (c : Option Nat) (n : Nat) : (n + 7) / 8 ≤ intSizeAt c n :=
  le_alignUp _ _

/-- Integers of every width read back as stored, at both orders and every alignment cap. -/
theorem intEncOf_lawful (o : ByteOrder) (n : Nat) (c : Option Nat := none) :
    @LawfulEnc (BitVec n) (intEncOf o n c) := by
  letI := intEncOf o n c
  refine ⟨fun v => ?_, fun v => intOfBytesOf_padTo o v _⟩
  show (padTo (intSizeAt c n) (intBytesOf o v)).size = intSizeAt c n
  simp [padTo, intBytesOf, intBytes_size]
  have := intBytes_le_intSizeAt c n
  omega

/-- The instance `Zig.BigEndian` opens for integers is lawful (`fsym`'s store rules ask for it). -/
instance {n : Nat} : @LawfulEnc (BitVec n) (intEncOf .big n) := intEncOf_lawful .big n

/-- An integer with padding bits stored and loaded as Zig 0.17.1 does (`intEncExt`) reads back as
stored, at both orders, both signednesses and every alignment cap. -/
theorem intEncExt_decode_encode (o : ByteOrder) (signed : Bool) {n : Nat} (v : BitVec n)
    (c : Option Nat := none) :
    (intEncExt o signed n c).decode ((intEncExt o signed n c).encode v) = pure v := by
  have hle : n ≤ 8 * intSizeAt c n := by
    have := intBytes_le_intSizeAt c n; omega
  have hv : (intExtend signed (8 * intSizeAt c n) v).setWidth n = v := by
    cases signed
    · simp [intExtend, BitVec.setWidth_setWidth_of_le _ hle]
    · apply BitVec.eq_of_getElem_eq
      intro i hi
      simp only [intExtend, if_true, BitVec.getElem_setWidth]
      rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_signExtend]
      simp [hi, Nat.lt_of_lt_of_le hi hle]
  have hd := (intEncOf_lawful o (8 * intSizeAt c n) c).decode_encode
    (intExtend signed (8 * intSizeAt c n) v)
  show (do
      let x ← (intEncOf o (8 * intSizeAt c n) c).decode
        ((intEncOf o (8 * intSizeAt c n) c).encode (intExtend signed (8 * intSizeAt c n) v))
      if intExtend signed (8 * intSizeAt c n) (x.setWidth n) = x then pure (x.setWidth n)
      else throw .unspecified : Result (BitVec n)) = pure v
  rw [hd]
  simp [hv]

/-- An integer's ABI size is that of the integer that fills it. -/
theorem intSize_eight_mul_intSize (n : Nat) : intSize (8 * intSize n) = intSize n := by
  have h : ∀ k, intSize (8 * k) = alignUp k (intAlign (8 * k)) := fun k => by
    unfold intSize; congr 1; omega
  rw [h]
  generalize hk : intSize n = k
  have hk' : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 0 ∨ 16 ∣ k := by
    subst hk
    unfold intSize intAlign alignUp
    simp only []
    repeat' split
    all_goals omega
  unfold intAlign alignUp
  simp only []
  repeat' split
  all_goals omega

/-- The same under a target's alignment cap (`capValid`: a power of two up to 16). -/
theorem intSizeAt_eight_mul (c : Option Nat) (hc : capValid c = true) (n : Nat) :
    intSizeAt c (8 * intSizeAt c n) = intSizeAt c n := by
  rcases c with _ | c
  · exact intSize_eight_mul_intSize n
  have h : ∀ k, intSizeAt (some c) (8 * k) = alignUp k (Nat.min (intAlign (8 * k)) c) := fun k => by
    unfold intSizeAt intAlignAt capAlign; congr 1; omega
  rw [h]
  generalize hk : intSizeAt (some c) n = k
  simp only [capValid, Bool.or_eq_true, beq_iff_eq] at hc
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16 ∨ c ∣ k ∨ 16 ∣ k := by
    subst hk
    unfold intSizeAt intAlignAt capAlign intAlign alignUp
    simp only [Nat.min_def]
    rcases hc with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> repeat' split
    all_goals omega
  unfold intAlign alignUp
  simp only [Nat.min_def]
  rcases hc with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> repeat' split
  all_goals omega

/-- `intEncExt` is lawful: its image is the whole ABI integer, and reads back as stored. -/
theorem intEncExt_lawful (o : ByteOrder) (signed : Bool) (n : Nat) (c : Option Nat := none)
    (hc : capValid c = true := by decide) :
    @LawfulEnc (BitVec n) (intEncExt o signed n c) := by
  letI := intEncExt o signed n c
  refine ⟨fun v => ?_, fun v => intEncExt_decode_encode o signed v c⟩
  show ((intEncOf o (8 * intSizeAt c n) c).encode _).size = intSizeAt c n
  rw [(intEncOf_lawful o (8 * intSizeAt c n) c).size_encode]
  exact intSizeAt_eight_mul c hc n

-- An instance, as `lawfulEnc_bitVec` is (`ZigLean/ReprCast.lean`): an integer with padding bits
-- that the translation stores extended (`letI := Zig.intEncExt …` at its loads and stores, Zig
-- 0.17.1) meets `fsym`'s side conditions (`LawfulEnc.size_encode`/`decode_encode`) as one
-- without padding does, with no per-width instance. The instance is the one at no alignment cap,
-- the encoding the translation emits where the target has none: instance resolution cannot
-- discharge `capValid c = true`, so a capped encoding names `intEncExt_lawful … (some k)`.
instance intEncExt_lawfulEnc (o : ByteOrder) (signed : Bool) (n : Nat) :
    @LawfulEnc (BitVec n) (intEncExt o signed n) := intEncExt_lawful o signed n

/-- A `bool` stored as Zig up to 0.16.0 stores it (`boolEncLoose`, bit 0 defined) reads back. -/
theorem boolEncLoose_lawful : @LawfulEnc Bool boolEncLoose := by
  letI := boolEncLoose
  exact ⟨fun _ => rfl, fun v => by cases v <;> rfl⟩

instance boolEncLoose_lawfulEnc : @LawfulEnc Bool boolEncLoose := boolEncLoose_lawful

/-- The byte of a `bool` stored up to 0.16.0 is no integer: bits 1 to 7 are unspecified. -/
theorem boolEncLoose_byte_unspecified (b : Bool) :
    (inferInstance : Enc (BitVec 8)).decode (boolEncLoose.encode b) = throw .unspecified := by
  cases b <;> rfl

/-- A load up to 0.16.0 reads a `bool` only from the byte a `bool` store wrote (`.mask 1`,
`store i1`) and from the byte `.int 0`/`.int 1` (premise TRU-07): a byte with a bit above bit 0
set or not defined (`.part 1` of a bit-pointer store over `undefined`) gives no `bool`. -/
theorem boolEncLoose_decode_eq_pure {bs : Array Byte} {b : Bool}
    (h : boolEncLoose.decode bs = pure b) :
    bs[0]? = some (.int (if b then 1 else 0)) ∨ bs[0]? = some (.mask 1 (if b then 1 else 0)) := by
  have h' := congrArg ExceptT.run h
  rw [boolEncLoose] at h'
  dsimp only at h'
  generalize bs[0]? = o at h' ⊢
  rcases o with _ | ⟨_ | x | _ | _ | _ | _ | ⟨d, x⟩⟩ <;>
    simp only [ExceptT.run_pure, ExceptT.run_throw] at h' <;>
    (repeat' split at h') <;> simp_all

/-- No partial write makes the byte a `bool` store up to 0.16.0 writes: every byte with defined
and undefined bits is `Byte.ofDefBits` (`maskedBytes`, `Byte.writeBits`), which writes `.part 1`
for bit 0 alone, never `.mask 1`. So `boolEncLoose_decode_eq_pure`'s `.mask 1` byte comes only
from a `bool` store. -/
theorem Byte.ofDefBits_ne_mask_one (d x y : BitVec 8) : Byte.ofDefBits d x ≠ .mask 1 y := by
  unfold Byte.ofDefBits
  split
  · nofun
  split
  · nofun
  split
  · nofun
  · rename_i hfind
    intro he
    injection he with hd
    subst hd
    exact absurd hfind (by decide)

/-- A padding bit that is not the extension of the value is `.unspecified` (`trunc nuw`/`trunc nsw`
poison): the bytes of the `u16` `0x0200` are no `i10` (native 0.17.1 ReleaseSafe reads 512, no
`i10` at all), and those of the `u32` `0x01000005` no `u24`. -/
theorem intEncExt_i10_zero_padding :
    ((intEncExt .little true 10).decode (Enc.encode (0x0200 : BitVec 16))).run =
      some (.error .unspecified) := by
  decide +kernel

theorem intEncExt_u24_set_padding :
    ((intEncExt .little false 24).decode (Enc.encode (0x01000005 : BitVec 32))).run =
      some (.error .unspecified) := by
  decide +kernel

/-- The plain (≤0.16) decoder accepts both: up to 0.16.0 a load ignores the padding
(`loadTruncate`), so these are the native values there. -/
theorem intEncOf_i10_zero_padding :
    (Enc.decode (Enc.encode (0x0200 : BitVec 16)) : Result (BitVec 10)).run = some (.ok 0x200) := by
  decide +kernel

/-- A float's encoding has the size of the format's integer, at both orders and every alignment
cap. -/
theorem floatEncOf_size_encode (o : ByteOrder) (fmt : FloatFmt) (v : Float fmt)
    (c : Option Nat := none) : ((floatEncOf o fmt c).encode v).size = intSizeAt c fmt.width := by
  have := intBytes_le_intSizeAt c fmt.width
  show (padTo _ _).size = _
  simp [padTo, maskedBytes]
  omega

/-- A float that is not a NaN reads back as stored (its bits), at both orders and every alignment
cap. -/
theorem floatEncOf_decode_encode (o : ByteOrder) (fmt : FloatFmt) {v : Float fmt}
    (h : v.isNaN = false) (c : Option Nat := none) :
    (floatEncOf o fmt c).decode ((floatEncOf o fmt c).encode v) = pure v := by
  show (do pure (⟨← intOfBytesOf o fmt.width
    (padTo (intSizeAt c fmt.width) (o.arrange (maskedBytes v.bits v.detMask))) false⟩ :
      Float fmt)) = pure v
  rw [Float.maskedBytes_of_not_isNaN h, ← intBytesOf, intOfBytesOf_padTo]
  rfl

/-- A NaN's bytes are undefined, value and padding (`Float.detMask`): the model's canonical NaN
stands for every NaN, and native code stores a target-specific one. -/
theorem floatEncOf_encode_nan (o : ByteOrder) (fmt : FloatFmt) {v : Float fmt}
    (h : v.isNaN = true) (c : Option Nat := none) :
    (floatEncOf o fmt c).encode v = Array.replicate (intSizeAt c fmt.width) .undef := by
  have := intBytes_le_intSizeAt c fmt.width
  show padTo _ (o.arrange (maskedBytes v.bits v.detMask)) = _
  rw [Float.maskedBytes_of_isNaN h]
  cases o <;> simp [padTo, Nat.add_sub_cancel' this]

/-- An integer read of bytes that are all undefined is `.unspecified`, at both orders. -/
theorem intOfBytesOf_replicate_undef (o : ByteOrder) {n s : Nat} (trunc : Bool) (hn : 0 < n)
    (hs : (n + 7) / 8 ≤ s) :
    intOfBytesOf o n (Array.replicate s .undef) trunc = throw .unspecified := by
  have h0 : 0 < (n + 7) / 8 := by omega
  have hr : ∀ k, 0 < k → (Array.replicate k Byte.undef)[0]? = some .undef := fun k hk => by
    simp [hk]
  cases o with
  | little => exact intOfBytes_undef trunc h0 (hr s (by omega))
  | big =>
    show intOfBytes n ((Array.replicate s Byte.undef).extract 0 ((n + 7) / 8)).reverse trunc = _
    rw [show ((Array.replicate s Byte.undef).extract 0 ((n + 7) / 8)).reverse =
      Array.replicate ((n + 7) / 8) .undef by simp [Array.extract_replicate]; omega]
    exact intOfBytes_undef trunc h0 (hr _ h0)

/-- **No NaN bits through memory.** Every integer read of a stored NaN's bytes, of any width
that fits them, is `.unspecified`: the model's canonical NaN bits are not derivable (the
counterexample of `docs/architecture-audit/nan-bits.md`). -/
theorem floatEncOf_nan_int (o : ByteOrder) (fmt : FloatFmt) {v : Float fmt} (h : v.isNaN = true)
    {n : Nat} (trunc : Bool) (hn : 0 < n) {c : Option Nat} (hs : (n + 7) / 8 ≤ intSizeAt c fmt.width) :
    intOfBytesOf o n ((floatEncOf o fmt c).encode v) trunc = throw .unspecified := by
  rw [floatEncOf_encode_nan o fmt h c]
  exact intOfBytesOf_replicate_undef o trunc hn hs

/-- A stored NaN read back as a float is `.unspecified` too: the model cannot say which NaN the
bytes hold (an over-approximation; `docs/floats.md` §NaN in memory). -/
theorem floatEncOf_decode_encode_nan (o : ByteOrder) (fmt : FloatFmt) {v : Float fmt}
    (h : v.isNaN = true) (c : Option Nat := none) :
    (floatEncOf o fmt c).decode ((floatEncOf o fmt c).encode v) = throw .unspecified := by
  show (do pure (⟨← intOfBytesOf o fmt.width ((floatEncOf o fmt c).encode v) false⟩ :
    Float fmt)) = _
  rw [floatEncOf_nan_int o fmt h false (by cases fmt <;> decide) (intBytes_le_intSizeAt c _)]
  rfl

/-! ### A float stored as integer words (`ByteOrder.arrangeWords`: Zig 0.17's big-endian `f80`) -/

/-- Arranging into words keeps the byte count. -/
@[simp] theorem ByteOrder.size_arrangeWords (o : ByteOrder) : ∀ (ws : List Nat) (bs : Array Byte),
    (o.arrangeWords ws bs).size = bs.size
  | [], bs => o.size_arrange bs
  | k :: ks, bs => by
    simp only [ByteOrder.arrangeWords, Array.size_append, ByteOrder.size_arrange,
      ByteOrder.size_arrangeWords o ks, Array.size_extract]
    omega

/-- Arranging into the same words twice gives the bytes back: a store's arrangement is undone by
the load's. -/
theorem ByteOrder.arrangeWords_arrangeWords (o : ByteOrder) : ∀ (ws : List Nat) (bs : Array Byte),
    o.arrangeWords ws (o.arrangeWords ws bs) = bs
  | [], bs => o.arrange_arrange bs
  | k :: ks, bs => by
    have hA : (o.arrange (bs.extract 0 k)).size = Min.min k bs.size := by simp
    have hR : (o.arrangeWords ks (bs.extract k bs.size)).size = bs.size - k := by simp
    have h1 : (o.arrange (bs.extract 0 k) ++ o.arrangeWords ks (bs.extract k bs.size)).extract 0 k =
        o.arrange (bs.extract 0 k) := by
      rw [Array.extract_append, hA]
      have : (o.arrangeWords ks (bs.extract k bs.size)).extract (0 - Min.min k bs.size)
          (k - Min.min k bs.size) = #[] := by
        apply Array.eq_empty_of_size_eq_zero
        simp only [Array.size_extract, hR]
        omega
      rw [this, Array.append_empty]
      apply Array.ext <;> simp <;> omega
    have h2 : (o.arrange (bs.extract 0 k) ++ o.arrangeWords ks (bs.extract k bs.size)).extract k
        (o.arrange (bs.extract 0 k) ++ o.arrangeWords ks (bs.extract k bs.size)).size =
        o.arrangeWords ks (bs.extract k bs.size) := by
      rw [Array.extract_append, hA]
      have : (o.arrange (bs.extract 0 k)).extract k
          (o.arrange (bs.extract 0 k) ++ o.arrangeWords ks (bs.extract k bs.size)).size = #[] := by
        apply Array.eq_empty_of_size_eq_zero
        simp only [Array.size_extract, hA]
        omega
      rw [this, Array.empty_append, Array.size_append, hA, hR]
      by_cases hk : k ≤ bs.size
      · rw [Nat.min_eq_left hk, Nat.sub_self,
          show k + (bs.size - k) - k = (o.arrangeWords ks (bs.extract k bs.size)).size by
            rw [hR]; omega]
        simp
      · have h0 : (o.arrangeWords ks (bs.extract k bs.size)).size = 0 := by rw [hR]; omega
        rw [Array.eq_empty_of_size_eq_zero h0]
        simp
    show o.arrangeWords (k :: ks)
      (o.arrange (bs.extract 0 k) ++ o.arrangeWords ks (bs.extract k bs.size)) = bs
    rw [ByteOrder.arrangeWords, h1, h2, o.arrange_arrange, ByteOrder.arrangeWords_arrangeWords o ks]
    by_cases hk : k ≤ bs.size
    · rw [Array.extract_append_extract, Nat.min_eq_left (Nat.zero_le k), Nat.max_eq_right hk]
      simp
    · rw [Array.eq_empty_of_size_eq_zero (show (bs.extract k bs.size).size = 0 by simp; omega),
        Array.append_empty]
      apply Array.ext <;> simp <;> omega

/-- Undefined bytes stay undefined in any words. -/
theorem ByteOrder.arrangeWords_replicate (o : ByteOrder) : ∀ (ws : List Nat) (n : Nat),
    o.arrangeWords ws (Array.replicate n Byte.undef) = Array.replicate n .undef
  | [], n => by cases o <;> simp [ByteOrder.arrange]
  | k :: ks, n => by
    simp only [ByteOrder.arrangeWords, Array.extract_replicate, Array.size_replicate,
      ByteOrder.arrangeWords_replicate o ks]
    cases o <;> simp [ByteOrder.arrange, Array.replicate_append_replicate] <;> congr 1 <;> omega

/-- `floatEncOf_size_encode` at every words layout. -/
theorem floatEncOf_size_encode_words (o : ByteOrder) (fmt : FloatFmt) (v : Float fmt)
    (c : Option Nat) (ws : List Nat) :
    ((floatEncOf o fmt c ws).encode v).size = intSizeAt c fmt.width := by
  have := intBytes_le_intSizeAt c fmt.width
  show (padTo _ (o.arrangeWords ws _)).size = _
  simp [padTo, maskedBytes]
  omega

/-- `floatEncOf_decode_encode` at every words layout: a float that is not a NaN reads back as
stored. -/
theorem floatEncOf_decode_encode_words (o : ByteOrder) (fmt : FloatFmt) {v : Float fmt}
    (h : v.isNaN = false) (c : Option Nat) (ws : List Nat) :
    (floatEncOf o fmt c ws).decode ((floatEncOf o fmt c ws).encode v) = pure v := by
  cases ws with
  | nil => exact floatEncOf_decode_encode o fmt h c
  | cons k ks =>
    have hb := intBytes_size v.bits
    show (do pure (⟨← intOfBytes fmt.width (o.arrangeWords (k :: ks)
      ((padTo (intSizeAt c fmt.width) (o.arrangeWords (k :: ks) (maskedBytes v.bits v.detMask))).extract
        0 ((fmt.width + 7) / 8))) false⟩ : Float fmt)) = pure v
    rw [Float.maskedBytes_of_not_isNaN h]
    have hx : (padTo (intSizeAt c fmt.width) (o.arrangeWords (k :: ks) (intBytes v.bits))).extract
        0 ((fmt.width + 7) / 8) = o.arrangeWords (k :: ks) (intBytes v.bits) := by
      simp [padTo, Array.extract_append, hb]
    rw [hx, ByteOrder.arrangeWords_arrangeWords, intOfBytes_intBytes]
    rfl

/-- `floatEncOf_decode_encode_nan` at every words layout: a stored NaN's bytes are undefined, so
reading it back is `.unspecified`. -/
theorem floatEncOf_decode_encode_nan_words (o : ByteOrder) (fmt : FloatFmt) {v : Float fmt}
    (h : v.isNaN = true) (c : Option Nat) (ws : List Nat) :
    (floatEncOf o fmt c ws).decode ((floatEncOf o fmt c ws).encode v) = throw .unspecified := by
  cases ws with
  | nil => exact floatEncOf_decode_encode_nan o fmt h c
  | cons k ks =>
    have := intBytes_le_intSizeAt c fmt.width
    have hn : 0 < (fmt.width + 7) / 8 := by cases fmt <;> decide
    show (do pure (⟨← intOfBytes fmt.width (o.arrangeWords (k :: ks)
      ((padTo (intSizeAt c fmt.width) (o.arrangeWords (k :: ks) (maskedBytes v.bits v.detMask))).extract
        0 ((fmt.width + 7) / 8))) false⟩ : Float fmt)) = _
    rw [Float.maskedBytes_of_isNaN h, ByteOrder.arrangeWords_replicate]
    have hx : (padTo (intSizeAt c fmt.width) (Array.replicate ((fmt.width + 7) / 8) Byte.undef)).extract
        0 ((fmt.width + 7) / 8) = Array.replicate ((fmt.width + 7) / 8) .undef := by
      simp [padTo, Array.extract_append]
    rw [hx, ByteOrder.arrangeWords_replicate,
      intOfBytes_undef false hn (by simp [hn])]
    rfl

/-- A float load of the bytes of the bits `v` stored at the same order, cap and words is the float with those
bits, a NaN's too: the bytes of a NaN constant (`FCtx.nanConstBytes?`, `Air2Lean/Emit.lean`). -/
theorem floatEncOf_decode_wordsEncOf (o : ByteOrder) (fmt : FloatFmt) (v : BitVec fmt.width)
    (c : Option Nat) (ws : List Nat) :
    (floatEncOf o fmt c ws).decode ((wordsEncOf o fmt.width c ws).encode v) = pure ⟨v⟩ := by
  cases ws with
  | nil =>
    show (do pure (⟨← intOfBytesOf o fmt.width (padTo (intSizeAt c fmt.width) (intBytesOf o v)) false⟩ :
      Float fmt)) = pure ⟨v⟩
    rw [intOfBytesOf_padTo]
    rfl
  | cons k ks =>
    show (do pure (⟨← intOfBytes fmt.width (o.arrangeWords (k :: ks)
      ((padTo (intSizeAt c fmt.width) (o.arrangeWords (k :: ks) (intBytes v))).extract
        0 ((fmt.width + 7) / 8))) false⟩ : Float fmt)) = pure ⟨v⟩
    have hx : (padTo (intSizeAt c fmt.width) (o.arrangeWords (k :: ks) (intBytes v))).extract
        0 ((fmt.width + 7) / 8) = o.arrangeWords (k :: ks) (intBytes v) := by
      simp [padTo, Array.extract_append, intBytes_size v]
    rw [hx, ByteOrder.arrangeWords_arrangeWords, intOfBytes_intBytes]
    rfl

/-- A slice reads back as stored: its pointer, then its length at order `o`. -/
theorem sliceEncOf_lawful (o : ByteOrder) : @LawfulEnc Slice (sliceEncOf o) := by
  letI := sliceEncOf o
  have hl := intEncOf_lawful o 64
  have hps : ∀ p : Ptr, (Enc.encode p).size = 8 := fun p => LawfulEnc.size_encode p
  have hls : ∀ v : BitVec 64, ((intEncOf o 64).encode v).size = 8 := fun v =>
    @LawfulEnc.size_encode _ (intEncOf o 64) hl v
  refine ⟨fun s => ?_, fun s => ?_⟩
  · show (Enc.encode s.ptr ++ (intEncOf o 64).encode s.len).size = 16
    simp [hps, hls]
  · show (do pure (⟨← Enc.decode ((Enc.encode s.ptr ++ (intEncOf o 64).encode s.len).extract 0 8),
      ← (intEncOf o 64).decode ((Enc.encode s.ptr ++ (intEncOf o 64).encode s.len).extract 8 16)⟩ :
        Slice)) = pure s
    have h1 : (Enc.encode s.ptr ++ (intEncOf o 64).encode s.len).extract 0 8 = Enc.encode s.ptr := by
      rw [Array.extract_append, ← hps s.ptr, Array.extract_size]; simp [hps]
    have h2 : (Enc.encode s.ptr ++ (intEncOf o 64).encode s.len).extract 8 16 =
        (intEncOf o 64).encode s.len := by
      rw [Array.extract_append, hps s.ptr,
        show 16 - 8 = ((intEncOf o 64).encode s.len).size by rw [hls]]
      simp only [Nat.sub_self, Array.extract_size]
      have : (Enc.encode s.ptr).extract 8 16 = #[] := by simp [hps]
      rw [this, Array.empty_append]
    rw [h1, h2, LawfulEnc.decode_encode, @LawfulEnc.decode_encode _ (intEncOf o 64) hl]
    rfl

/-- `?[]T` reads back as stored at both orders. -/
theorem optSliceEncOf_lawful (o : ByteOrder) : @LawfulEnc (Option Slice) (optSliceEncOf o) := by
  letI := optSliceEncOf o
  have hl := sliceEncOf_lawful o
  refine ⟨fun v => ?_, fun v => ?_⟩
  · cases v with
    | none => rfl
    | some s => exact @LawfulEnc.size_encode _ (sliceEncOf o) hl s
  · cases v with
    | none => rfl
    | some s =>
      show (if ((sliceEncOf o).encode s).extract 0 8 == Array.replicate 8 (.int 0) then pure none
        else some <$> (sliceEncOf o).decode ((sliceEncOf o).encode s)) = pure (some s)
      have hne : (((sliceEncOf o).encode s).extract 0 8 == Array.replicate 8 (.int 0)) = false := by
        have hn : ((sliceEncOf o).encode s).extract 0 8 ≠ Array.replicate 8 (.int 0) := by
          intro h
          have := congrArg (·[0]?) h
          have hr : Array.finRange 8 = #[0, 1, 2, 3, 4, 5, 6, 7] := by decide
          simp [Enc.encode, hr] at this
        exact beq_false_of_ne hn
      rw [hne, @LawfulEnc.decode_encode _ (sliceEncOf o) hl]
      rfl

/-- A nullable slice reads back as stored at both orders, also one at address zero. -/
theorem nullableSliceEncAt_lawful (o : ByteOrder) : @LawfulEnc Slice (nullableSliceEncAt o) := by
  have hl := intEncOf_lawful o 64
  have hp : ∀ p, (nullablePtrEnc.encode p).size = 8 := nullablePtrEnc_size_encode
  have hn : ∀ v : BitVec 64, ((intEncOf o 64).encode v).size = 8 := fun v =>
    @LawfulEnc.size_encode _ (intEncOf o 64) hl v
  refine @LawfulEnc.mk Slice (nullableSliceEncAt o) (fun s => ?_) (fun s => ?_)
  · show (nullablePtrEnc.encode s.ptr ++ (intEncOf o 64).encode s.len).size = 16
    simp [hp, hn]
  · show (do pure (⟨← nullablePtrEnc.decode ((nullablePtrEnc.encode s.ptr ++ (intEncOf o 64).encode s.len).extract 0 8),
      ← (intEncOf o 64).decode ((nullablePtrEnc.encode s.ptr ++ (intEncOf o 64).encode s.len).extract 8 16)⟩ :
        Slice)) = pure s
    have h1 : (nullablePtrEnc.encode s.ptr ++ (intEncOf o 64).encode s.len).extract 0 8 =
        nullablePtrEnc.encode s.ptr := by
      rw [Array.extract_append, ← hp s.ptr, Array.extract_size]; simp [hp]
    have h2 : (nullablePtrEnc.encode s.ptr ++ (intEncOf o 64).encode s.len).extract 8 16 =
        (intEncOf o 64).encode s.len := by
      rw [Array.extract_append, hp s.ptr,
        show 16 - 8 = ((intEncOf o 64).encode s.len).size by rw [hn]]
      have : (nullablePtrEnc.encode s.ptr).extract 8 16 = #[] := by simp [hp]
      simp only [Nat.sub_self, Array.extract_size]
      rw [this, Array.empty_append]
    rw [h1, h2, nullablePtrEnc_decode_encode, @LawfulEnc.decode_encode _ (intEncOf o 64) hl]
    rfl

/-- At `.big` the length half of a nullable slice is the most significant byte first: a slice of
length 1 has its 1 in the last byte, not in byte 8. -/
theorem nullableSliceEncAt_big_len :
    (nullableSliceEncAt .big).encode ⟨Ptr.null, 1⟩ =
      Array.replicate 15 (.int 0) ++ #[.int 1] := by decide +kernel

-- The integer and slice instances of big-endian generated code (`Zig.BigEndian`) are lawful, as
-- the little-endian ones are by their global instances: a store rule then applies to them.
namespace BigEndian
scoped instance (priority := 20000) {n : Nat} : @LawfulEnc (BitVec n) encBitVec :=
  intEncOf_lawful .big n
scoped instance (priority := 20000) : @LawfulEnc Slice encSlice := sliceEncOf_lawful .big
scoped instance (priority := 20000) : @LawfulEnc (Option Slice) encOptSlice :=
  optSliceEncOf_lawful .big
end BigEndian

/-! ## Vectors -/

/-- A vector reads back as stored at both orders and every alignment cap (which changes only its
alignment), whenever its lanes' bits do. -/
theorem Vec.packedEncOf_lawful (o : ByteOrder) {α : Type} (n w : Nat) (toBits : α → BitVec w)
    (ofBits : BitVec w → α) (h : ∀ x, ofBits (toBits x) = x) (c : Option Nat := none) :
    @LawfulEnc (Vec α n) (Vec.packedEncOf o n w toBits ofBits c) := by
  suffices h0 : @LawfulEnc (Vec α n) (Vec.packedEncOf o n w toBits ofBits) from
    @LawfulEnc.mk _ (Vec.packedEncOf o n w toBits ofBits c) h0.1 h0.2
  cases o with
  | little =>
    rw [Vec.packedEncOf_little]
    exact Vec.packedEnc_lawful n w toBits ofBits h
  | big =>
    letI := Vec.packedEncOf .big n w toBits ofBits
    refine ⟨fun v => ?_, fun v => ?_⟩
    · have := le_ceilPow2 ((n * w + 7) / 8)
      simp [Enc.encode, Enc.size, padTo, intBytesOf, intBytes, packedVecLayout]
      omega
    · have hx := intOfBytesOf_padTo .big (Vec.packBitsOf .big w toBits v) (packedVecLayout n w)
      simp only [Enc.decode, Enc.encode, hx, bind, ExceptT.bind, pure, ExceptT.pure, ExceptT.mk,
        ExceptT.bindCont, Option.bind_some]
      congr
      rcases v with ⟨lanes⟩
      simp only [Vec.unpackBitsOf, Vec.packBitsOf]
      congr 1
      apply Vector.ext
      intro i hi
      simp only [Vector.getElem_reverse, Vector.getElem_ofFn, Vec.packBits_toNat]
      rw [laneOf_packLanes _ _ (by simp; omega)]
      simp only [List.getElem_map, Vector.getElem_toList, Vector.getElem_reverse, h,
        show n - 1 - (n - 1 - i) = i by omega]

instance {w n : Nat} : @LawfulEnc (Vec (BitVec w) n) (Vec.packedEncOf .big n w id id) :=
  Vec.packedEncOf_lawful .big n w id id fun _ => rfl

/-! ## Bit-pointers

A bit-pointer access at order `o` reads or writes the field in the host bytes put in
little-endian order (`o.arrange`), so the little-endian frame lemmas of
`ZigLean/PackedLemmas.lean` hold at both orders. -/

/-- A field store at either order reads back. -/
theorem readBits_arrange_writeField_same (o : ByteOrder) {n : Nat} (bs : Array Byte) (off : Nat)
    (v : BitVec n) (hs : off + n ≤ 8 * bs.size) :
    readBits (o.arrange (o.arrange (writeField (o.arrange bs) off (some v)))) off n = some v := by
  rw [ByteOrder.arrange_arrange]
  exact readBits_writeField_same _ off v (by simpa using hs)

/-- A field store at either order leaves a disjoint field as it was. -/
theorem readBits_arrange_writeField_disjoint (o : ByteOrder) {n n' : Nat} (bs : Array Byte)
    (off off' : Nat) (v : Option (BitVec n)) (h : off' + n' ≤ off ∨ off + n ≤ off') :
    readBits (o.arrange (o.arrange (writeField (o.arrange bs) off v))) off' n' =
      readBits (o.arrange bs) off' n' := by
  rw [ByteOrder.arrange_arrange]
  exact readBits_writeField_disjoint _ off off' v h

/-! ## Packed unions

A packed union at order `o` is the little-endian one with its value bytes put in little-endian
order (`PackedU.leBytes`). That rearrangement is its own inverse, so each op at `.big` is the
little-endian op conjugated by it, and the bits of a union built from bits are those bits at both
orders. -/

/-- `PackedU.leBytes .big` as lists: the first `(w + 7) / 8` bytes reversed, then the rest. -/
theorem PackedU.leBytes_big_toList (w : Nat) (bs : Array Byte) :
    (PackedU.leBytes .big w bs).toList =
      (bs.toList.take ((w + 7) / 8)).reverse ++ bs.toList.drop ((w + 7) / 8) := by
  simp only [PackedU.leBytes, Array.toList_append, Array.toList_reverse, Array.toList_extract,
    List.extract_eq_drop_take, List.drop_zero, Nat.sub_zero]
  congr 1
  apply List.take_of_length_le
  simp

/-- `PackedU.leBytes` is its own inverse. -/
theorem PackedU.leBytes_leBytes (o : ByteOrder) (w : Nat) (bs : Array Byte) :
    PackedU.leBytes o w (PackedU.leBytes o w bs) = bs := by
  cases o with
  | little => rfl
  | big =>
    apply Array.toList_inj.mp
    rw [PackedU.leBytes_big_toList, PackedU.leBytes_big_toList]
    generalize bs.toList = l
    generalize (w + 7) / 8 = k
    by_cases h : k ≤ l.length
    · have hA : ((l.take k).reverse).length = k := by simp; omega
      rw [List.take_left' hA, List.drop_left' hA, List.reverse_reverse, List.take_append_drop]
    · have hd : l.drop k = [] := List.drop_of_length_le (by omega)
      have ht : l.take k = l := List.take_of_length_le (by omega)
      have hr : l.reverse.length ≤ k := by simp; omega
      simp [hd, ht, List.take_of_length_le hr, List.drop_of_length_le hr]

/-- The value bytes of `b` at order `o`, put in little-endian order, are its little-endian bytes. -/
theorem PackedU.leBytes_intBytesOf (o : ByteOrder) {w : Nat} (b : BitVec w) :
    PackedU.leBytes o w (intBytesOf o b) = intBytes b := by
  cases o with
  | little => rfl
  | big =>
    apply Array.toList_inj.mp
    rw [PackedU.leBytes_big_toList]
    have hb : (intBytes b).toList.reverse.length ≤ (w + 7) / 8 := by simp [intBytes_size]
    simp only [intBytesOf, ByteOrder.arrange_big, Array.toList_reverse]
    rw [List.take_of_length_le hb, List.drop_of_length_le hb, List.reverse_reverse, List.append_nil]

/-- The bits of a packed union made from bits (`Zig.Packed.ofBits` of a generated packed union)
are those bits, at both orders: the order changes the bytes, not the value. -/
theorem PackedU.bitsAt_intBytesOf (o : ByteOrder) {w : Nat} (b : BitVec w) :
    PackedU.bitsAt o w (intBytesOf o b) = PackedU.bitsOf w (intBytes b) := by
  simp [PackedU.bitsAt, PackedU.leBytes_intBytesOf]

/-! ## Concrete bytes -/

theorem intBytesOf_big {n : Nat} (v : BitVec n) : intBytesOf .big v = (intBytes v).reverse := rfl

/-- `0x01020304 : u32` is `01 02 03 04` at big endian and `04 03 02 01` at little endian. -/
theorem intEncOf_big_u32 :
    (intEncOf .big 32).encode 0x01020304#32 = #[.int 1, .int 2, .int 3, .int 4] := by decide +kernel

theorem intEncOf_little_u32 :
    (intEncOf .little 32).encode 0x01020304#32 = #[.int 4, .int 3, .int 2, .int 1] := by decide +kernel

/-- A `u12` at big endian: its partly used byte (the high 4 bits) comes first. -/
theorem intEncOf_big_u12 :
    (intEncOf .big 12).encode 0xABC#12 = #[.part 4 0xA#8, .int 0xBC#8] := by decide +kernel

/-- `union_init` of a 16-bit packed union with `0x1234` is `12 34` at big endian, and its field
reads back; a write of `0xABCD` through another 16-bit field replaces both bytes. -/
theorem PackedU.initOf_big_u16 :
    (PackedU.initOf .big 16 2 0x1234#16).toArray = #[.int 0x12, .int 0x34] ∧
    (PackedU.getOf .big 16 (BitVec 16) (PackedU.initOf .big 16 2 0x1234#16)).run =
      some (.ok 0x1234#16) ∧
    (PackedU.setOf .big 16 (PackedU.initOf .big 16 2 0x1234#16) 0xABCD#16).toArray =
      #[.int 0xAB, .int 0xCD] := by
  decide +kernel

/-! ## Vectors of `bool` and lane pointers

A vector's host at order `o` holds the packed integer of its lanes, lane 0 the most significant
at `.big` (`Vec.packBitsOf`); a lane pointer's access (`loadLaneOf`, `storeLaneOf`) reads and writes
the lane at `laneBitOf o n w i`. At `.little` these are `Vec.loadLane_vec`/`Vec.storeLane_vec`;
at `.big` the host put in little-endian order is the little-endian host of the reversed lanes,
whose lane `n - 1 - i` is lane `i`. -/

/-- A `bool` vector reads back as stored at both orders. -/
theorem Vec.boolEncOf_lawful (o : ByteOrder) (n : Nat) :
    @LawfulEnc (Vec Bool n) (Vec.boolEncOf o n) :=
  Vec.packedEncOf_lawful o n 1 boolBit (· == 1#1) fun b => by cases b <;> decide

instance {n : Nat} : @LawfulEnc (Vec Bool n) (Vec.boolEncOf .big n) := Vec.boolEncOf_lawful .big n

private theorem lane_end_rev {n w : Nat} (i : Fin n) : (n - 1 - i) * w + w ≤ n * w :=
  lane_end (⟨n - 1 - i, by omega⟩ : Fin n)

/-- The packed integer of a vector at `.big` is that of its lanes reversed. -/
private theorem packBitsOf_big {α : Type} {n : Nat} (w : Nat) (toBits : α → BitVec w)
    (v : Vec α n) : Vec.packBitsOf .big w toBits v = (⟨v.lanes.reverse⟩ : Vec α n).packBits w toBits :=
  rfl

/-- Lane `i` of a vector is lane `n - 1 - i` of its lanes reversed. -/
private theorem laneOf_packBitsOf_big {α : Type} {n w : Nat} (toBits : α → BitVec w) (v : Vec α n)
    (i : Fin n) :
    BitVec.ofNat w ((Vec.packBitsOf .big w toBits v).toNat >>> ((n - 1 - i) * w)) =
      toBits v.lanes[i] := by
  rw [packBitsOf_big, Vec.packBits_toNat]
  show laneOf w _ (n - 1 - i) = _
  rw [laneOf_packLanes _ _ (by simp; omega)]
  simp only [List.getElem_map, Vector.getElem_toList, Vector.getElem_reverse,
    show n - 1 - (n - 1 - i) = i by omega, Fin.getElem_fin]

/-- A load through the lane pointer `&v[i]` at order `o` reads lane `i` of the vector whose bytes
at that order are at its host. -/
theorem Vec.loadLaneOf_vec (o : ByteOrder) {α : Type} {n w : Nat} [Packed α w] (v : Vec α n)
    (i : Fin n) (hvalid : Packed.valid (α := α) (Packed.toBits v.lanes[i]) = true)
    {m : Mem} {p : Ptr} {a : Nat} {b : BlockId} {blk : Block} {off : Nat}
    (h : m.access p (laneHost n w) a = pure (b, blk, off))
    (hv : blk.bytes.extract off (off + laneHost n w) =
      intBytesOf o (Vec.packBitsOf o w Packed.toBits v))
    (hr : NoRace m b off (laneHost n w) .read) :
    (loadLaneOf o α (laneHost n w) a (laneBitOf o n w i) p).run m =
      pure (Packed.ofBits (Packed.toBits v.lanes[i]), m.readAt blk b off (laneHost n w) .read) := by
  cases o with
  | little => exact Vec.loadLane_vec v i hvalid h hv hr
  | big =>
    have hvalid' : Packed.valid (α := α) (Packed.toBits v.lanes[(i : Nat)]) = true := hvalid
    have hlane := laneOf_packBitsOf_big Packed.toBits v i
    simp only [Fin.getElem_fin] at hlane
    simp only [loadLaneOf, laneBitOf, StateT.run_bind, loadBytes_read h (fun _ => rfl) hr]
    simp [hv, intBytesOf, ByteOrder.arrange, hvalid', laneDefined_intBytes _ (lane_end_rev i),
      hostVal_intBytes, hlane, Packed.ofBits?, pure, ExceptT.pure, ExceptT.mk, bind, ExceptT.bind,
      ExceptT.bindCont, StateT.run, liftM, monadLift, MonadLift.monadLift, StateT.lift]

/-- Writing lane `i` of a vector writes lane `n - 1 - i` of its lanes reversed. -/
private theorem reverse_set {α : Type} {n : Nat} (v : Vec α n) (i : Fin n) (x : α) :
    (⟨(v.set i x).lanes.reverse⟩ : Vec α n) =
      (⟨v.lanes.reverse⟩ : Vec α n).set ⟨n - 1 - i, by omega⟩ x := by
  simp only [Vec.set, Vec.mk.injEq]
  apply Vector.ext
  intro j hj
  simp only [Vector.getElem_reverse, Vector.getElem_set]
  split <;> split <;> first | rfl | omega

/-- A store through the lane pointer `&v[i]` at order `o` writes the host bytes, at that order, of
the vector with lane `i` replaced, and no other byte. -/
theorem Vec.storeLaneOf_vec (o : ByteOrder) {α : Type} {n w : Nat} [Packed α w] (v : Vec α n)
    (i : Fin n) (x : α) {m : Mem} {p : Ptr} {a : Nat} {b : BlockId} {blk : Block} {off : Nat}
    (h : m.access p (laneHost n w) a = pure (b, blk, off))
    (hv : blk.bytes.extract off (off + laneHost n w) =
      intBytesOf o (Vec.packBitsOf o w Packed.toBits v))
    (hK : blk.kind ≠ .constGlobal)
    (hr : NoRace m b off (laneHost n w) .read)
    (hw : NoRace (m.recordAt b off (laneHost n w) .read) b off (laneHost n w) .write)
    (hx : Packed.mask x = BitVec.allOnes w := by rfl) :
    (storeLaneOf o (laneHost n w) a (laneBitOf o n w i) p x).run m =
      pure ((), ((m.recordAt b off (laneHost n w) .read).recordAt b off (laneHost n w) .write).write
        b blk off (intBytesOf o (Vec.packBitsOf o w Packed.toBits (v.set i x)))) := by
  cases o with
  | little => exact Vec.storeLane_vec v i x h hv hK hr hw hx
  | big =>
    let r : Vec α n := ⟨v.lanes.reverse⟩
    let j : Fin n := ⟨n - 1 - i, by omega⟩
    have hbs : ByteOrder.big.arrange ((ByteOrder.big.arrange
        (blk.bytes.extract off (off + laneHost n w))).mapIdx
          (fun k c => c.setLane k ((n - 1 - i) * w) w (Packed.toBits x).toNat)) =
        intBytesOf .big (Vec.packBitsOf .big w Packed.toBits (v.set i x)) := by
      rw [hv]
      simp only [intBytesOf, ByteOrder.arrange, Array.reverse_reverse]
      congr 1
      rw [intBytes_setLane _ _ (lane_end_rev i)]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [packBitsOf_big, packBitsOf_big, reverse_set, BitVec.toNat_ofNat,
        Vec.packBits_set _ r j x]
      exact Nat.mod_eq_of_lt (setBits_lt (BitVec.isLt _) (lane_end_rev i))
    have hsize : (intBytesOf .big (Vec.packBitsOf .big w Packed.toBits (v.set i x))).size =
        laneHost n w := by
      simp [intBytesOf, intBytes]
    have hst := storeBytes_run (m := m.recordAt b off (laneHost n w) .read) (p := p) (a := a)
      (bs := intBytesOf .big (Vec.packBitsOf .big w Packed.toBits (v.set i x))) (kind := .write)
      (by rw [hsize]; exact access_recordAt.trans h) hK (by rwa [hsize])
    rw [hsize] at hst
    rw [storeLaneOf, StateT.run_bind, loadBytes_run h hK hr, pure_bind]
    dsimp only
    simp only [laneBitOf]
    rw [writeLane_of_mask _ _ hx, hbs]
    exact hst

end Zig
