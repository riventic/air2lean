import ZigLean.Sep.Fsym.AutoRules
import ZigLean.ByteViews

/-!
# Representation views of typed values (`EncField` beyond a struct's fields)

An access at another element type under a typed cell (`*u32` as `*[4]u8`) reads or writes a part of
the stored value's bytes as a value of its own type. The field rules
(`FTotalTriple.encField_load`/`_store`, `Typed.lean`) take that part's `EncField`, and `fsym` finds
it here: a view marked `@[fsym]` is registered by its two types, and `encFieldOf?` (`Auto.lean`)
takes the first one that fits. Each is proved once for a whole family:

* `EncField.vectorItem`: item `i` of a `[n]T` (every item type and encoding, every length), or a
  view inside that item. `EncField.vectorElem` is the item with its index given.
* `EncField.bits`: `U` at byte `o` of a `T`, for two types stored as an integer without padding
  between its bytes (`BitRep`, `ZigLean/ByteViews.lean`): integers of a whole number of bytes,
  floats and arrays of them, in every combination and at both byte orders. So a `u8` or `u16` of a
  `u32`, a `u32` across four items of a `[8]u8`, a `u64` as its `[2]u32`, the bits of an `f32`.
  `U` starts at bit `8 * o` of `T`'s integer at `.little` and ends `8 * o` bits below its top at
  `.big` (`ByteOrder.bitPos`).

What has no view (`fsym` finds none and the access has no rule): a part that is not inside `T` or
that `T`'s alignment does not give (`b ∣ a`, `b ∣ k` of the field rules); a `U` with padding (a
`u24` in a `u32`: storing it leaves the padding byte undefined); a type with an invalid byte pattern
as `T` or `U` (`bool`, an enum, an error code: a stored part could make the whole invalid, a loaded
part could be no value); pointers, optional pointers, slices and model handles (their bytes are not
data). An integer whose padding holds its extension (`intEncExt`, a `u24` cell from Zig 0.17) has
none either: a new top byte would need new padding.
-/

namespace Zig

namespace BitRep

/-! The representation of each type, as `fsym` writes a view (`normView`). -/

@[fsym_norm] theorem toBits_bitVec {n : Nat} (x : BitVec n) :
    BitRep.toBits (self := bitVec) x = x := rfl

@[fsym_norm] theorem ofBits_bitVec {n : Nat} (x : BitVec n) :
    BitRep.ofBits (self := bitVec) x = x := rfl

@[fsym_norm] theorem toBits_bitVecOf {ord : ByteOrder} {n : Nat} {c : Option Nat} (x : BitVec n) :
    @BitRep.toBits _ (intEncOf ord n c) _ _ bitVecOf x = x := rfl

@[fsym_norm] theorem ofBits_bitVecOf {ord : ByteOrder} {n : Nat} {c : Option Nat} (x : BitVec n) :
    @BitRep.ofBits _ (intEncOf ord n c) _ _ bitVecOf x = x := rfl

@[fsym_norm] theorem toBits_float {fmt : FloatFmt} (x : Float fmt) :
    BitRep.toBits (self := float) x = x.bits := rfl

@[fsym_norm] theorem ofBits_float {fmt : FloatFmt} (x : BitVec fmt.width) :
    BitRep.ofBits (self := float) x = ⟨x⟩ := rfl

@[fsym_norm] theorem toBits_floatOf {ord : ByteOrder} {fmt : FloatFmt} {c : Option Nat}
    (x : Float fmt) : @BitRep.toBits _ (floatEncOf ord fmt c) _ _ floatOf x = x.bits := rfl

@[fsym_norm] theorem ofBits_floatOf {ord : ByteOrder} {fmt : FloatFmt} {c : Option Nat}
    (x : BitVec fmt.width) : @BitRep.ofBits _ (floatEncOf ord fmt c) _ _ floatOf x = ⟨x⟩ := rfl

@[fsym_norm] theorem toBits_vector {α : Type} [Enc α] {ord : ByteOrder} {m k : Nat} [BitRep α ord m]
    (v : Vector α k) : BitRep.toBits (self := vector) v = vectorBits v := rfl

@[fsym_norm] theorem ofBits_vector {α : Type} [Enc α] {ord : ByteOrder} {m k : Nat} [BitRep α ord m]
    (x : BitVec (k * m)) : BitRep.ofBits (self := vector) x =
      (Vector.ofFn fun j : Fin k => ofBits (x.extractLsb' (ord.place k j * m) m) : Vector α k) := rfl

end BitRep

attribute [fsym_norm] ByteOrder.bitPos ByteOrder.place

/-! The numbers of a view's bits, for the equations between them and a specification's. -/

@[fsym_arith] theorem toNat_putBits_arith {n m : Nat} {x : BitVec n} {lo : Nat} {y : BitVec m}
    (h : lo + m ≤ n) : (putBits x lo y).toNat =
      x.toNat / 2 ^ (lo + m) * 2 ^ (lo + m) + y.toNat * 2 ^ lo + x.toNat % 2 ^ lo :=
  toNat_putBits h

attribute [fsym_arith] BitVec.extractLsb'_toNat Nat.shiftRight_eq_div_pow

open Lean Meta Simp in
/-- Appended bits as a number (`toNat_append_mul`), the parts' widths read off the parts: the
width of `x ++ y` itself is any term equal to `m + n`, as a rule the literal (`32` of `24 + 8`, by
its type or Lean's simprocs), of which the lemma's `m + n` finds no parts. -/
simproc ↓ [fsym_arith] toNatAppend (BitVec.toNat _) := fun e => do
  let_expr BitVec.toNat _ z := e | return .continue
  let_expr HAppend.hAppend X Y _ _ x y := z | return .continue
  -- (a caller's abbreviation of a word type too)
  let_expr BitVec _ := ← whnfR X | return .continue
  let_expr BitVec n := ← whnfR Y | return .continue
  let rhs ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[← mkAppM ``BitVec.toNat #[x],
    ← mkAppM ``HPow.hPow #[mkNatLit 2, n]], ← mkAppM ``BitVec.toNat #[y]]
  let pf ← mkAppM ``toNat_append_mul #[x, y]
  let ty ← mkEq e rhs
  unless ← isDefEq (← inferType pf) ty do return .continue
  return .visit { expr := rhs, proof? := some (mkExpectedPropHint pf ty) }

end Zig

namespace Zig

/-- **Item `i` of an array** (`[n]T`, any item type, any encoding of it): its bytes are those of
item `i` (`i * Enc.size α` on), and bytes written there that decode to `x` make the array
`v.set i x`. -/
theorem EncField.vectorElem {α : Type} [Enc α] {n i : Nat} (hi : i < n) :
    EncField (Vector α n) α (i * Enc.size α) (fun v => v[i]) (fun v x => v.set i x) where
  fit := by
    show i * Enc.size α + Enc.size α ≤ n * Enc.size α
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  get_dec _ hd := vector_decode_iff.mp hd i hi
  set_dec {bs cs s v} hs hd hc hv := by
    have hs : bs.size = n * Enc.size α := hs
    have hle : ∀ j, j < n → j * Enc.size α + Enc.size α ≤ bs.size := fun j hj => by
      rw [hs, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    have hfit : i * Enc.size α + cs.size ≤ bs.size := hc ▸ hle i hi
    refine vector_decode_iff.mpr fun j hj => ?_
    by_cases hij : i = j
    · subst hij
      have e := extract_writeBytes bs (i * Enc.size α) cs hfit
      rw [hc] at e
      rw [e, hv, Vector.getElem_set_self]
    · have hd' : i * Enc.size α + cs.size ≤ j * Enc.size α ∨
          j * Enc.size α + Enc.size α ≤ i * Enc.size α := by
        rw [hc]
        rcases Nat.lt_or_gt_of_ne hij with h | h
        · left; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
        · right; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
      rw [extract_writeBytes_disjoint bs _ cs _ _ hfit (hle j hj) hd',
        vector_decode_iff.mp hd j hj, Vector.getElem_set_ne _ _ hij]

/-- **The bytes at `o` of an array inside one item**: the item (`h` by `EncField.refl`) or a view
of the item. -/
@[fsym] theorem EncField.vectorItem {α U : Type} [Enc α] [Enc U] {n o : Nat} {g : α → U}
    {s : α → U → α} (hi : o / Enc.size α < n) (h : EncField α U (o % Enc.size α) g s) :
    EncField (Vector α n) U o (fun v => g v[o / Enc.size α])
      (fun v x => v.set (o / Enc.size α) (s v[o / Enc.size α] x)) := by
  have t := (EncField.vectorElem hi).comp h
  have e : o / Enc.size α * Enc.size α + o % Enc.size α = o := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod o _
  rwa [e] at t

/-- **The bytes at `o` of a value stored as an integer, as another such value** (`BitRep`): the
bits `[bitPos, bitPos + m)` of `T`'s integer are `U`'s. The field's bytes are read as `T` reads
them (`byteBits_whole`), so this holds for every bytes that decode, not only for encodings. -/
@[fsym] theorem EncField.bits {T U : Type} [Enc T] [Enc U] {ord : ByteOrder} {n m o : Nat}
    [RT : BitRep T ord n] [RU : BitRep U ord m] (hT : RT.tight = true) (hU : RU.tight = true)
    (h8 : 8 ∣ n) (hm : 8 * Enc.size U = m) (ho : 8 * o + m ≤ n) :
    EncField T U o (fun t => BitRep.ofBits ((BitRep.toBits t).extractLsb' (ord.bitPos n m o) m))
      (fun t u => BitRep.ofBits (putBits (BitRep.toBits t) (ord.bitPos n m o) (BitRep.toBits u))) := by
  subst hm
  obtain ⟨N, rfl⟩ := h8
  have hN : N ≤ Enc.size T := by have := RT.size_le hT; omega
  have hfit : o + Enc.size U ≤ N := by omega
  -- the byte `p` of `T`'s integer where `U`'s lowest byte is
  obtain ⟨p, hp⟩ : ∃ p, ord.bitPos (8 * N) (8 * Enc.size U) o = 8 * p := by
    cases ord with
    | little => exact ⟨o, rfl⟩
    | big => exact ⟨N - Enc.size U - o, by simp only [ByteOrder.bitPos]; omega⟩
  have hpN : p + Enc.size U ≤ N := by
    have := ord.bitPos_add_le (n := 8 * N) (m := 8 * Enc.size U) (o := o) ho
    omega
  have hplace : ∀ i, i < Enc.size U → ord.place N (p + i) = o + ord.place (Enc.size U) i := by
    intro i hi
    cases ord <;> simp only [ByteOrder.bitPos, ByteOrder.place] at hp ⊢ <;> omega
  rw [hp]
  refine ⟨by omega, fun {bs s} hs hd => ?_, fun {bs cs s v} hs hd hc hv => ?_⟩
  · have hd := (intOfBytesOf_iff rfl (by omega)).mp ((RT.decode_iff hT (by omega)).mp hd)
    have hsz : (bs.extract o (o + Enc.size U)).size = Enc.size U := by simp; omega
    refine (RU.decode_iff hU (by omega)).mpr ((intOfBytesOf_iff rfl (by omega)).mpr fun i hi => ?_)
    have hj := ord.place_lt hi
    rw [wholeAt_extract (by omega), ← hplace i hi, hd _ (by omega), RU.toBits_ofBits]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro r hr
    simp only [BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and]
    rw [show 8 * (p + i) + r = 8 * p + (8 * i + r) by omega]
    simp; omega
  · have hd := (intOfBytesOf_iff rfl (by omega)).mp ((RT.decode_iff hT (by omega)).mp hd)
    have hv := (intOfBytesOf_iff rfl (by omega)).mp ((RU.decode_iff hU (by omega)).mp hv)
    have hw : (writeBytes bs o cs).size = bs.size := writeBytes_size _ _ _ (by omega)
    refine (RT.decode_iff hT (by omega)).mpr ((intOfBytesOf_iff rfl (by omega)).mpr fun i hi => ?_)
    rw [wholeAt_writeBytes (by omega), RT.toBits_ofBits, hc]
    -- byte `i` of the integer is one of `U`'s or keeps its value
    by_cases h : p ≤ i ∧ i < p + Enc.size U
    · obtain ⟨j, rfl⟩ : ∃ j, i = p + j := ⟨i - p, by omega⟩
      have hj : j < Enc.size U := by omega
      have := ord.place_lt hj
      rw [hplace j hj, if_pos (by omega), Nat.add_sub_cancel_left, hv j hj]
      congr 1
      apply BitVec.eq_of_getLsbD_eq
      intro r hr
      simp only [BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and]
      rw [getLsbD_putBits (by omega), if_pos (by omega)]
      congr 1; omega
    · have hout : ¬ (o ≤ ord.place N i ∧ ord.place N i < o + Enc.size U) := by
        cases ord <;> simp only [ByteOrder.bitPos, ByteOrder.place] at hp ⊢ <;> omega
      rw [if_neg hout, hd i hi]
      congr 1
      apply BitVec.eq_of_getLsbD_eq
      intro r hr
      simp only [BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and]
      rw [getLsbD_putBits (by omega), if_neg (by omega)]

/-- **A sub-word of an integer** (`*u32` as `*[4]u8`): the `m`-bit integer at byte `o` of an `n`-bit
one, little-endian, for all widths of whole bytes and an `m` without padding (`u8`, `u16`, `u32`, …).
An instance of `EncField.bits`. -/
theorem EncField.bitVec {n m o : Nat} (h8 : 8 ∣ n) (hm : 8 * intSize m = m) (ho : 8 * o + m ≤ n) :
    EncField (BitVec n) (BitVec m) o (fun x => x.extractLsb' (8 * o) m)
      (fun x y => putBits x (8 * o) y) :=
  EncField.bits (T := BitVec n) (U := BitVec m) rfl rfl h8 hm ho

/-- **A sub-word of a stored integer** (`EncField.bitVec`), as a read of its bytes gives it (the
arithmetic normalization of reads, `ZigLean/Sep/Alloc/Region.lean`). -/
@[fsym_arith] theorem decode_extract_encode_bitVec {n m lo hi : Nat} [LawfulEnc (BitVec n)]
    (x : BitVec n) (h8 : 8 ∣ n) (hm : 8 * Enc.size (BitVec m) = m)
    (hhi : hi = lo + Enc.size (BitVec m)) (hfit : 8 * lo + m ≤ n) :
    (Enc.decode ((Enc.encode x).extract lo hi) : Result (BitVec m)) =
      pure (x.extractLsb' (8 * lo) m) := by
  subst hhi
  exact (EncField.bitVec h8 hm hfit).get_dec (LawfulEnc.size_encode x) (LawfulEnc.decode_encode x)

/-- `EncField.bitVec` on a big-endian target: the sub-word at byte `o` ends `8 * o` bits below the
integer's top. -/
theorem EncField.bitVec_big {n m o : Nat} (h8 : 8 ∣ n) (hm : 8 * intSize m = m)
    (ho : 8 * o + m ≤ n) :
    @EncField (BitVec n) (BitVec m) (intEncOf .big n) (intEncOf .big m) o
      (fun x => x.extractLsb' (n - m - 8 * o) m) (fun x y => putBits x (n - m - 8 * o) y) :=
  letI := intEncOf .big n
  letI := intEncOf .big m
  @EncField.bits (BitVec n) (BitVec m) (intEncOf .big n) (intEncOf .big m) .big n m o
    BitRep.bitVecOf BitRep.bitVecOf rfl rfl h8 hm ho

/-- The byte that had no view before `byteBits` read `.part m` only for `m < 8`: `#[.part 8 1]`
decoded as the `u8` 1 but not as the low byte of a `u16`, so no `EncField` held there. It decodes at
neither place now, and the view holds. -/
theorem decode_part_eight : (Enc.decode (#[.part 8 1] : Array Byte) : Result (BitVec 8)) =
    throw .unspecified := rfl

end Zig
