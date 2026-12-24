import ZigLean.EndianLemmas
import ZigLean.PackedLayout
import ZigLean.PackedExt

/-!
# Packed types stored extended: round trips (T03)

Proof-only, as `ZigLean/EndianLemmas.lean`. For every width `n`, both byte orders and every
alignment cap (`ZigLean/PackedExt.lean`):

* `backingEncExt_lawful`: a packed struct's backing integer reads back as stored;
* `Packed.encodeExt_padZero`: a stored value whose top bit is a determined 0 has zero padding, so
  its bit-pointer hosts are readable (`hostPadZero`);
* `readHostExt_encodeExt`: a field of a stored value, read through its bit-pointer host, is that
  field's bits;
* `readHostExt_writeHostExt_same`/`_disjoint`: a bit-pointer store reads back and leaves a disjoint
  field unchanged; `hostPadZero_writeHostExt`: it keeps the padding zero;
  `readHostExt_writeHostExt_dirty`: a store into a host with other padding leaves no readable field;
* `PackedU.leBytes_full`, `PackedU.bits_ofBits_ext`: a packed union's bytes at the stored width are
  all reversed, and a union made from bits has those bits.
-/

namespace Zig

/-! ## Decoding bytes that hold an integer's bits -/

/-- Two byte arrays whose value bytes read alike decode to the same integer. -/
theorem intOfBytes_congr_byteBits {n : Nat} {bs bs' : Array Byte} {t : Bool}
    (hs : (n + 7) / 8 ≤ bs.size) (hs' : (n + 7) / 8 ≤ bs'.size)
    (h : ∀ i (h1 : i < bs.size) (h2 : i < bs'.size), i < (n + 7) / 8 →
      byteBits n i t bs[i] = byteBits n i t bs'[i]) :
    intOfBytes n bs t = intOfBytes n bs' t := by
  let g : Option (BitVec 8) → Result (BitVec n) → Result (BitVec n) := fun x acc => do
    let hi ← acc
    match x with
    | some x => pure (BitVec.ofNat n (x.toNat + 256 * hi.toNat))
    | none => throw .unspecified
  have e : ∀ cs : Array Byte, intOfBytes n cs t =
      (((cs.extract 0 ((n + 7) / 8)).zipIdx.toList).map fun p => byteBits n p.2 t p.1).foldr g
        (pure 0) := fun cs => by
    rw [List.foldr_map, Array.foldr_toList]
    rfl
  rw [e, e]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have hi : i < (n + 7) / 8 := by simp at h1; omega
    simpa using h i (by omega) (by omega) hi

/-- A byte with the integer's bits defined and no bit set above them reads as its value. -/
theorem byteBits_ofDefBits {n i : Nat} {t : Bool} {d x : BitVec 8} (hi : 8 * i < n)
    (hd : ∀ j, j < 8 → j < n - 8 * i → d.getLsbD j = true)
    (hx : x.toNat < 2 ^ (n - 8 * i)) :
    byteBits n i t (Byte.ofDefBits d x) = some x := by
  have hxd : x &&& d = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and]
    by_cases hn : j < n - 8 * i
    · rw [hd j hj hn, Bool.and_true]
    · have : x.getLsbD j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [this]
  unfold Byte.ofDefBits
  split
  · simp only [byteBits]
    rw [ite_eq_right]
    rintro ⟨_, _, h⟩
    omega
  · rename_i hne
    split
    · rename_i h0
      have := hd 0 (by omega) (by omega)
      simp [h0] at this
    · split
      · rename_i m hm
        have hmem := List.mem_of_find?_eq_some hm
        have hdm := List.find?_some hm
        simp only [decide_eq_true_eq] at hdm
        have hm8 : m < 8 := by simp at hmem; omega
        have hle : n - 8 * i ≤ m := by
          rcases Nat.lt_or_ge m (n - 8 * i) with hlt | hge
          · have h1 := hd m hm8 hlt
            rw [← hdm, lowMask8, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one] at h1
            simp at h1
          · exact hge
        simp only [byteBits, hxd]
        rw [ite_eq_left ⟨hm8, hle, .inr hx⟩]
      · simp only [byteBits, hxd]
        rw [ite_eq_left]
        refine ⟨?_, .inr (.inr hx)⟩
        by_cases h8 : n - 8 * i < 8
        · simp only [h8, ite_true]
          apply Nat.eq_of_testBit_eq
          intro j
          rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
          by_cases hj : j < n - 8 * i
          · have : d.toNat.testBit j = true := hd j (by omega) hj
            simp [this, hj]
          · simp [hj]
        · exfalso
          apply hne
          apply BitVec.eq_of_getLsbD_eq
          intro j hj
          rw [hd j hj (by omega), BitVec.getLsbD_allOnes, decide_eq_true hj]

/-- The value bytes fit the ABI integer. -/
theorem le_eight_mul_intSizeAt (c : Option Nat) (n : Nat) : n ≤ 8 * intSizeAt c n := by
  have := intBytes_le_intSizeAt c n
  omega

/-- Every determined value bit is a defined bit of the stored ABI integer. -/
theorem Packed.extMask_getLsbD {n : Nat} (v k : BitVec n) {m j : Nat} (hn : n ≤ m) (hj : j < n) :
    (Packed.extMask v k m).getLsbD j = k.getLsbD j := by
  unfold Packed.extMask
  split
  · rw [BitVec.getLsbD_signExtend]; simp [hj, Nat.lt_of_lt_of_le hj hn]
  · rw [BitVec.getLsbD_setWidth]; simp [Nat.lt_of_lt_of_le hj hn]

@[simp] theorem Packed.encodeExt_size (o : ByteOrder) {α : Type} {n : Nat} [Packed α n] (v : α)
    (c : Option Nat) : (Packed.encodeExt o v c).size = intSizeAt c n := by
  simp [Packed.encodeExt, maskedBytes]
  omega

/-- The stored bytes in little-endian order. -/
theorem Packed.arrange_encodeExt (o : ByteOrder) {α : Type} {n : Nat} [Packed α n] (v : α)
    (c : Option Nat) : o.arrange (Packed.encodeExt o v c) =
      maskedBytes ((Packed.toBits v).setWidth (8 * intSizeAt c n))
        (Packed.extMask (Packed.toBits v) (Packed.mask v) (8 * intSizeAt c n)) :=
  o.arrange_arrange _

/-- Bit `j` of a value's masked bytes: the value's bit where the mask has it. -/
theorem hostBit_maskedBytes {n : Nat} (v k : BitVec n) {j : Nat} (hj : j < n) :
    hostBit (maskedBytes v k) j = if k.getLsbD j then some (v.getLsbD j) else none := by
  have hs : j / 8 < (maskedBytes v k).size := by simp [maskedBytes]; omega
  have hm : j % 8 < 8 := Nat.mod_lt _ (by omega)
  have e : 8 * (j / 8) + j % 8 = j := Nat.div_add_mod j 8
  have hb : ∀ x : BitVec n, (BitVec.ofNat 8 (x.toNat >>> (8 * (j / 8)))).getLsbD (j % 8) =
      x.getLsbD j := fun x => by
    rw [BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, e, decide_eq_true hm, Bool.true_and]
    rfl
  unfold hostBit
  rw [Array.getElem?_eq_getElem hs]
  simp only [maskedBytes, Array.getElem_map, Array.getElem_range, bit_ofDefBits, hb]

/-- **A store writes the padding that a decode needs.** -/
theorem Packed.padOk_encodeExt (o : ByteOrder) {α : Type} {n : Nat} [Packed α n] (v : α)
    (c : Option Nat) : Packed.padOk o n (Packed.encodeExt o v c) = true := by
  have hn := le_eight_mul_intSizeAt c n
  unfold Packed.padOk
  rw [Packed.arrange_encodeExt, Packed.encodeExt_size, Bool.or_eq_true]
  by_cases h : ((Packed.mask v).msb && !(Packed.toBits v).msb) = true
  · right
    rw [List.all_eq_true]
    intro j hj
    have hj : j < 8 * intSizeAt c n := by simpa using hj
    by_cases hjn : j < n
    · simp [hjn]
    · rw [hostBit_maskedBytes _ _ hj, Packed.extMask, ite_eq_left h, BitVec.getLsbD_signExtend,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge _ j (by omega)]
      simp only [Bool.and_eq_true] at h
      simp [hjn, hj, h.1, BitVec.getLsbD_of_ge _ j (Nat.le_of_not_lt hjn)]
  · left
    by_cases h0 : n = 0
    · subst h0
      by_cases hs : 0 < 8 * intSizeAt c 0
      · rw [hostBit_maskedBytes _ _ hs, Packed.extMask, ite_eq_right h, BitVec.getLsbD_setWidth]
        simp
      · rw [show 8 * intSizeAt c 0 = 0 by omega]
        simp [hostBit, maskedBytes]
    · rw [hostBit_maskedBytes _ _ (by omega), Packed.extMask_getLsbD _ _ hn (by omega),
        BitVec.getLsbD_setWidth]
      simp only [BitVec.msb_eq_getLsbD_last] at h
      have h1 : n - 1 < 8 * intSizeAt c n := by omega
      cases hk : (Packed.mask v).getLsbD (n - 1) <;> simp_all

/-- **A stored packed value reads back its bits**, at both orders and every alignment cap, when
they are all determined. -/
theorem Packed.decode_encodeExt (o : ByteOrder) {α : Type} {n : Nat} [Packed α n] (v : α)
    (c : Option Nat) (hk : Packed.mask v = BitVec.allOnes n) :
    (backingEncExt o n c).decode (Packed.encodeExt o v c) = pure (Packed.toBits v) := by
  have hle := intBytes_le_intSizeAt c n
  have hn := le_eight_mul_intSizeAt c n
  show (if Packed.padOk o n ((Packed.encodeExt o v c).extract 0 (intSizeAt c n)) then
    intOfBytes n (o.arrange ((Packed.encodeExt o v c).extract 0 (intSizeAt c n)))
    else throw .unspecified) = _
  rw [show (Packed.encodeExt o v c).extract 0 (intSizeAt c n) = Packed.encodeExt o v c by
      rw [← Packed.encodeExt_size o v c]; simp,
    Packed.padOk_encodeExt, ite_eq_left rfl,
    Packed.arrange_encodeExt, ← intOfBytes_intBytes (Packed.toBits v)]
  refine intOfBytes_congr_byteBits (by simp [maskedBytes]; omega) (by simp [intBytes_size]) ?_
  intro i h1 h2 hi
  have hi8 : 8 * i < n := by omega
  have hv := (Packed.toBits v).isLt
  have hsh : (Packed.toBits v).toNat >>> (8 * i) < 2 ^ (n - 8 * i) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    rwa [show n - 8 * i + 8 * i = n by omega]
  have hw : ((Packed.toBits v).setWidth (8 * intSizeAt c n)).toNat = (Packed.toBits v).toNat := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hn))
  have hx : (BitVec.ofNat 8 ((Packed.toBits v).toNat >>> (8 * i))).toNat < 2 ^ (n - 8 * i) := by
    rw [BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hsh
  have hl : byteBits n i false (intBytes (Packed.toBits v))[i] =
      some (BitVec.ofNat 8 ((Packed.toBits v).toNat >>> (8 * i))) := by
    simp only [intBytes, Array.getElem_map, Array.getElem_range]
    have e : BitVec.ofNat 8 ((Packed.toBits v).toNat >>> (8 * i) % 256) =
        BitVec.ofNat 8 ((Packed.toBits v).toNat >>> (8 * i)) := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [e]
    split
    · rename_i h8
      simp only [byteBits]
      rw [ite_eq_left ⟨h8, Nat.le_refl _, .inr hx⟩]
    · rename_i h8
      simp only [byteBits]
      rw [ite_eq_right (by rintro ⟨_, h, _⟩; exact h8 h)]
  rw [hl]
  simp only [maskedBytes, Array.getElem_map, Array.getElem_range, hw]
  refine byteBits_ofDefBits hi8 (fun j hj hjn => ?_) hx
  rw [BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and]
  have := Packed.extMask_getLsbD (Packed.toBits v) (Packed.mask v) (m := 8 * intSizeAt c n) hn
    (show 8 * i + j < n by omega)
  rw [BitVec.getLsbD] at this
  rw [this, hk, BitVec.getLsbD_allOnes]
  simp; omega

/-- A packed struct's backing integer, stored extended, is lawful: every width, both orders,
every alignment cap. -/
theorem backingEncExt_lawful (o : ByteOrder) (n : Nat) (c : Option Nat := none) :
    @LawfulEnc (BitVec n) (backingEncExt o n c) := by
  letI := backingEncExt o n c
  exact ⟨fun v => Packed.encodeExt_size o v c, fun v => Packed.decode_encodeExt o v c rfl⟩

instance (o : ByteOrder) (n : Nat) (c : Option Nat) : @LawfulEnc (BitVec n) (backingEncExt o n c) :=
  backingEncExt_lawful o n c

/-! ## Bit-pointer hosts -/

theorem hostPadZero_iff {o : ByteOrder} {k : Nat} {bs : Array Byte} :
    hostPadZero o k bs = true ↔
      ∀ i (h : i < (o.arrange bs).size), k ≤ i → (o.arrange bs)[i] = .int 0 := by
  unfold hostPadZero
  rw [beq_iff_eq]
  constructor
  · intro h i hi hk
    have hi' : i < bs.size := by simpa using hi
    have := congrArg (·[i - k]?) h
    simp only [Array.getElem?_extract] at this
    rw [ite_eq_left (by simp; omega), show k + (i - k) = i by omega, Array.getElem?_eq_getElem hi,
      Array.getElem?_replicate, ite_eq_left (by omega)] at this
    exact Option.some.inj this
  · intro h
    apply Array.ext
    · simp
    · intro i h1 h2
      simp only [Array.getElem_extract, Array.getElem_replicate]
      exact h _ _ (by omega)

/-- **The padding of a stored value is zero** when its top bit is a determined 0: its fields are
readable through a bit-pointer host of `(n + 7) / 8` bytes. -/
theorem Packed.encodeExt_padZero (o : ByteOrder) {α : Type} {n : Nat} [Packed α n] (v : α)
    (c : Option Nat) (hk : (Packed.mask v).msb = true) (hv : (Packed.toBits v).msb = false) :
    hostPadZero o ((n + 7) / 8) (Packed.encodeExt o v c) = true := by
  rw [hostPadZero_iff]
  intro i hi hki
  have hi' : i < intSizeAt c n := by simpa using hi
  simp only [Packed.arrange_encodeExt, maskedBytes, Array.getElem_map, Array.getElem_range]
  have hm : BitVec.ofNat 8 ((Packed.extMask (Packed.toBits v) (Packed.mask v)
      (8 * intSizeAt c n)).toNat >>> (8 * i)) = BitVec.allOnes 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, BitVec.getLsbD_allOnes]
    show (_ && (Packed.extMask _ _ _).getLsbD (8 * i + j)) = _
    unfold Packed.extMask
    rw [hk, hv, ite_eq_left (by rfl), BitVec.getLsbD_signExtend]
    simp [hk, hj, show 8 * i + j < 8 * intSizeAt c n by omega, show ¬ 8 * i + j < n by omega]
  have hx : BitVec.ofNat 8 (((Packed.toBits v).setWidth (8 * intSizeAt c n)).toNat >>> (8 * i)) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_ofNat, Nat.testBit_shiftRight]
    show (_ && ((Packed.toBits v).setWidth _).getLsbD (8 * i + j)) = _
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge _ (8 * i + j) (by omega)]
    simp
  rw [hm, hx]
  rfl

/-- **A field of a stored value through its bit-pointer host** is the value's bits there. -/
theorem readHostExt_encodeExt (o : ByteOrder) {α : Type} {n : Nat} [Packed α n] (v : α)
    (c : Option Nat) (h0 : 0 < n) (hk : Packed.mask v = BitVec.allOnes n)
    (hv : (Packed.toBits v).msb = false) {off w : Nat} (hw : off + w ≤ n) :
    readHostExt o ((n + 7) / 8) (Packed.encodeExt o v c) off w =
      some ((Packed.toBits v).extractLsb' off w) := by
  have hz := Packed.encodeExt_padZero o v c (by rw [hk]; simp [BitVec.msb_allOnes, h0]) hv
  have hn := le_eight_mul_intSizeAt c n
  rw [readHostExt, hz, ite_eq_left rfl, Packed.arrange_encodeExt, readBits_eq_some]
  intro j hj
  rw [hostBit_maskedBytes _ _ (by omega), Packed.extMask_getLsbD _ _ hn (by omega), hk,
    BitVec.getLsbD_allOnes, decide_eq_true (by omega : off + j < n), ite_eq_left rfl,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  simp [hj, show off + j < 8 * intSizeAt c n by omega]

/-- A store to a field of the host keeps the padding zero. -/
theorem hostPadZero_writeHostExt {o : ByteOrder} {k : Nat} {bs : Array Byte} {off n : Nat}
    (v : Option (BitVec n)) (hz : hostPadZero o k bs = true) (ho : off + n ≤ 8 * k) :
    hostPadZero o k (writeHostExt o k bs off v) = true := by
  have hz' := hostPadZero_iff.mp hz
  rw [writeHostExt, hz, ite_eq_left rfl, hostPadZero_iff]
  intro i hi hk
  simp only [ByteOrder.arrange_arrange] at hi ⊢
  have hi' : i < (o.arrange bs).size := by simpa using hi
  rw [writeField_byte_of_mask_zero _ _ _ i hi']
  · exact hz' i hi' hk
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [fieldMaskByte_getLsbD]
    simp
    omega

/-- **A bit-pointer store reads back.** -/
theorem readHostExt_writeHostExt_same {o : ByteOrder} {k : Nat} {bs : Array Byte} {off n : Nat}
    (v : BitVec n) (hz : hostPadZero o k bs = true) (ho : off + n ≤ 8 * k) (hs : k ≤ bs.size) :
    readHostExt o k (writeHostExt o k bs off (some v)) off n = some v := by
  rw [readHostExt, hostPadZero_writeHostExt _ hz ho, ite_eq_left rfl, writeHostExt, hz, ite_eq_left rfl]
  exact readBits_arrange_writeField_same o bs off v (by omega)

/-- **A bit-pointer store leaves a disjoint field unchanged.** -/
theorem readHostExt_writeHostExt_disjoint {o : ByteOrder} {k : Nat} {bs : Array Byte}
    {off off' n n' : Nat} (v : Option (BitVec n)) (hz : hostPadZero o k bs = true)
    (ho : off + n ≤ 8 * k) (h : off' + n' ≤ off ∨ off + n ≤ off') :
    readHostExt o k (writeHostExt o k bs off v) off' n' = readHostExt o k bs off' n' := by
  rw [readHostExt, hostPadZero_writeHostExt _ hz ho, ite_eq_left rfl, writeHostExt, hz, ite_eq_left rfl,
    readBits_arrange_writeField_disjoint o bs off off' v h, readHostExt, hz, ite_eq_left rfl]

/-- A store into a host whose padding is not a defined zero leaves no readable field: the native
read-modify-write starts from poison. -/
theorem readHostExt_writeHostExt_dirty {o : ByteOrder} {k : Nat} {bs : Array Byte} {off off' n n' : Nat}
    (v : Option (BitVec n)) (hz : hostPadZero o k bs = false) (hs : k < bs.size) :
    readHostExt o k (writeHostExt o k bs off v) off' n' = none := by
  have hd : hostPadZero o k (writeHostExt o k bs off v) = false := by
    rw [writeHostExt, hz, ite_eq_right (by simp), Bool.eq_false_iff]
    intro h
    have := hostPadZero_iff.mp h k (by simpa using hs) (Nat.le_refl k)
    cases o <;> simp [ByteOrder.arrange] at this
  rw [readHostExt, hd]
  rfl

/-! ## Packed unions -/

/-- At the width of the stored integer every byte of a big-endian packed union is reversed. -/
theorem PackedU.leBytes_full {size : Nat} (bs : Array Byte) (h : bs.size = size) :
    PackedU.leBytes .big (8 * size) bs = bs.reverse := by
  subst h
  simp only [PackedU.leBytes, show (8 * bs.size + 7) / 8 = bs.size by omega, Array.extract_size]
  simp

/-- **A packed union made from bits has those bits**: the generated `ofBits` puts them in the last
bytes of the stored integer, and `toBits` reads them there. -/
theorem PackedU.bits_ofBits_ext {n size : Nat} (b : BitVec n) (hs : (n + 7) / 8 ≤ size) :
    PackedU.bitsOf n (PackedU.leBytes .big (8 * size)
      (Raw.ofArray size (PackedU.leBytes .big (8 * size) (padTo size (intBytes b)))).toArray) = b := by
  have hp : (padTo size (intBytes b)).size = size := by simp [padTo, intBytes_size]; omega
  have hr : ∀ bs : Array Byte, bs.size = size → (Raw.ofArray size bs).toArray = bs := fun bs h => by
    subst h
    apply Array.ext <;> simp [Raw.ofArray, Array.getD]
  rw [hr _ (by rw [PackedU.leBytes_full _ hp]; simpa using hp), PackedU.leBytes_leBytes]
  have e : padTo size (intBytes b) = (Raw.ofArray size (intBytes b)).toArray := by
    apply Array.ext
    · simp [hp]
    · intro i h1 h2
      simp only [padTo, Raw.ofArray, Vector.getElem_toArray, Vector.getElem_ofFn, Array.getD]
      rw [Array.getElem_append]
      split <;> simp
  rw [e]
  exact PackedU.bitsOf_intBytes b hs

/-! ## Concrete bytes (native s390x-linux, Zig 0.17.1) -/

/-- `packed struct(u24)` of `0x2bcdef`: the zero padding byte, then the value bytes. -/
theorem encodeExt_u24 :
    Packed.encodeExt .big 0x2bcdef#24 = #[.int 0, .int 0x2b, .int 0xcd, .int 0xef] := by
  decide +kernel

/-- With the top value bit set the padding depends on the backing integer's signedness, which the
export does not record: undefined (native: `00` for `u24`, `ff` for `i24`). -/
theorem encodeExt_u24_top :
    Packed.encodeExt .big 0xabcdef#24 = #[.undef, .int 0xab, .int 0xcd, .int 0xef] := by
  decide +kernel

/-- A `u17` in 4 bytes: two bytes hold padding only or the top value bit. -/
theorem encodeExt_u17 :
    Packed.encodeExt .big 0x0abcd#17 = #[.int 0, .int 0, .int 0xab, .int 0xcd] ∧
    Packed.encodeExt .big 0x1abcd#17 = #[.undef, .part 1 1, .int 0xab, .int 0xcd] := by
  decide +kernel

/-- A copy of dirty padding is no value: natively an aggregate's copy keeps the `77`, which a
stored `0x2bcdef` never has. With the top value bit set every padding is one a store may leave. -/
theorem padOk_u24 :
    Packed.padOk .big 24 #[.int 0x77, .int 0x2b, .int 0xcd, .int 0xef] = false ∧
    Packed.padOk .big 24 #[.int 0x77, .int 0xab, .int 0xcd, .int 0xef] = true := by
  decide +kernel

end Zig
