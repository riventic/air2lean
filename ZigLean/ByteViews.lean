import ZigLean.ReprCast
import ZigLean.Endian

/-!
# The bytes of an integer, one by one, at both byte orders

What the views of a value's bytes at another element type rest on
(`ZigLean/Sep/Full/EncViews.lean`): an integer of a whole number of bytes is decoded byte by byte,
each byte the same way wherever it lies (`intOfBytesOf_iff`).

* `Byte.PartLt`: the invariant `0 < m < 8` of `Byte.part m`, with a lemma for every operation that
  makes such a byte (`intBytes`, `Byte.ofDefBits`, `maskedBytes`, `Byte.writeBits`, `writeField`,
  `Byte.setLane`). `byteBits` reads a `.part m` only under it.
* `Byte.whole`, `byteBits_whole`: the value of a byte with all 8 bits defined is what every
  integer that has at least 8 bits left there reads.
* `BitRep α ord w`: the type `α` is stored as the `w`-bit integer `toBits` at the byte order `ord`:
  integers, floats and arrays of such items. Any `w` bits are a value of `α` (`toBits_ofBits`), so
  a type with an invalid byte pattern (`bool`, an enum, an error code) has no instance, and neither
  has one whose bytes are not data (a pointer, a slice, a model handle).
* `putBits`, `joinBits`: an integer with some of its bits replaced; the integer of an array's items.

Proof-only (it imports `ZigLean.Mem.Lemmas` through `ZigLean.ReprCast`), so not part of the
`ZigLean` umbrella.
-/

namespace Zig

/-! ## The invariant of `Byte.part` -/

/-- The invariant of `Byte.part m`: some, not all, of the byte's bits are defined. -/
def Byte.PartLt : Byte → Prop
  | .part m _ => 0 < m ∧ m < 8
  | _ => True

theorem intBytes_partLt {n : Nat} (v : BitVec n) : ∀ b ∈ intBytes v, b.PartLt := by
  intro b hb
  simp only [intBytes, Array.mem_map, Array.mem_range] at hb
  obtain ⟨i, hi, rfl⟩ := hb
  split
  · exact ⟨by omega, by assumption⟩
  · trivial

theorem Byte.ofDefBits_partLt (d x : BitVec 8) : (Byte.ofDefBits d x).PartLt := by
  unfold Byte.ofDefBits
  split
  · trivial
  split
  · trivial
  split
  · next m hm =>
    have := List.mem_of_find?_eq_some hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    exact ⟨by omega, by omega⟩
  · trivial

theorem maskedBytes_partLt {n : Nat} (v m : BitVec n) : ∀ b ∈ maskedBytes v m, b.PartLt := by
  intro b hb
  simp only [maskedBytes, Array.mem_map] at hb
  obtain ⟨i, _, rfl⟩ := hb
  exact Byte.ofDefBits_partLt _ _

theorem Byte.writeBits_partLt {b : Byte} (hb : b.PartLt) (f : BitVec 8) (v : Option (BitVec 8)) :
    (b.writeBits f v).PartLt := by
  unfold Byte.writeBits
  split
  · exact hb
  · cases v <;> exact Byte.ofDefBits_partLt _ _

theorem writeField_partLt {n : Nat} {bs : Array Byte} (h : ∀ b ∈ bs, b.PartLt) (o : Nat)
    (v : Option (BitVec n)) : ∀ b ∈ writeField bs o v, b.PartLt := by
  intro b hb
  simp only [writeField, List.mem_toArray, List.mem_mapIdx] at hb
  obtain ⟨i, hi, rfl⟩ := hb
  exact Byte.writeBits_partLt (h _ (by simp)) _ _

theorem Byte.setLane_partLt {b : Byte} (hb : b.PartLt) (k o w x : Nat) :
    (b.setLane k o w x).PartLt := by
  have hm : b.lowBits.1 ≤ 8 := by cases b <;> simp [Byte.lowBits, Nat.min_le_right]
  have h1 : (laneSpan k o w).2 ≤ 8 := Nat.min_le_left _ _
  unfold Byte.setLane
  generalize laneSpan k o w = r at h1 ⊢
  generalize b.lowBits = q at hm ⊢
  obtain ⟨lo, hi⟩ := r
  obtain ⟨m, old⟩ := q
  dsimp only at hm h1 ⊢
  split
  · exact hb
  · next h =>
    split
    · trivial
    · next h8 =>
      have : Nat.max m hi = Max.max m hi := rfl
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at h
      exact ⟨by omega, by omega⟩

/-! ## Whole bytes -/

/-- The value of a byte with all 8 bits defined. -/
def Byte.whole : Byte → Option (BitVec 8)
  | .int x => some x
  | .mask d x => if d = BitVec.allOnes 8 then some x else none
  | _ => none

private theorem land_255 : ∀ d : BitVec 8, d.toNat &&& 255 = 255 ↔ d = BitVec.allOnes 8 := by
  decide +kernel

/-- **A byte in which the integer has 8 bits or more** reads the same at every position of every
width, with or without truncation. -/
theorem byteBits_whole {n i : Nat} (trunc : Bool) (h : 8 * i + 8 ≤ n) (b : Byte) :
    byteBits n i trunc b = b.whole := by
  have h1 : ¬ n - 8 * i < 8 := by omega
  have h2 : 8 ≤ n - 8 * i := by omega
  cases b with
  | int x => simp [byteBits, Byte.whole, h1]
  | part m x =>
    simp only [byteBits, Byte.whole]
    rw [if_neg (by omega)]
  | mask d x => simp only [byteBits, Byte.whole, h1, if_false, h2, true_or, or_true, and_true, land_255]
  | _ => rfl

/-- The value of byte `i` of `bs` if the byte is there and wholly defined. -/
def wholeAt (bs : Array Byte) (i : Nat) : Option (BitVec 8) := bs[i]?.bind Byte.whole

theorem wholeAt_extract {bs : Array Byte} {a b i : Nat} (h : a + i < b) :
    wholeAt (bs.extract a b) i = wholeAt bs (a + i) := by
  unfold wholeAt
  rw [Array.getElem?_extract]
  by_cases hb : a + i < bs.size
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega), Array.getElem?_eq_none (by omega)]

/-- Byte `i` after a write of `cs` at `o`: a written byte or the old one. -/
theorem wholeAt_writeBytes {bs cs : Array Byte} {o i : Nat} (h : o + cs.size ≤ bs.size) :
    wholeAt (writeBytes bs o cs) i =
      if o ≤ i ∧ i < o + cs.size then wholeAt cs (i - o) else wholeAt bs i := by
  have ho : Min.min o bs.size = o := Nat.min_eq_left (by omega)
  unfold wholeAt
  rw [writeBytes_eq, Array.append_assoc, Array.getElem?_append]
  simp only [Array.size_extract, ho, Nat.sub_zero]
  by_cases h1 : i < o
  · rw [if_pos h1, if_neg (by omega), Array.getElem?_extract, if_pos (by omega), Nat.zero_add]
  · rw [if_neg h1, Array.getElem?_append]
    by_cases h2 : i < o + cs.size
    · rw [if_pos (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), Array.getElem?_extract]
      by_cases h3 : i < bs.size
      · rw [if_pos (by omega)]; congr 2; omega
      · rw [if_neg (by omega), Array.getElem?_eq_none (by omega)]

private theorem pure_inj {α : Type} {a b : α} (h : (pure a : Result α) = pure b) : a = b := by
  have := congrArg (fun r : Result α => r.run) h
  simpa [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] using this

/-- The fold of `intOfBytes` over whole bytes gives `w` exactly when each byte is `w`'s. -/
private theorem fold_iff {n : Nat} (trunc : Bool) : ∀ (l : List Byte) (s : Nat) (w : BitVec n),
    8 * (s + l.length) = n →
    ((l.zipIdx s).foldr (fun (b, i) (acc : Result (BitVec n)) => do
        let hi ← acc
        match byteBits n i trunc b with
        | some x => pure (BitVec.ofNat n (x.toNat + 256 * hi.toNat))
        | none => throw .unspecified) (pure 0) = pure w ↔
      w.toNat < 2 ^ (8 * l.length) ∧
        ∀ i, i < l.length → l[i]?.bind Byte.whole = some (w.extractLsb' (8 * i) 8))
  | [], s, w, _ => by
    simp only [List.zipIdx_nil, List.foldr_nil, List.length_nil, Nat.mul_zero, Nat.pow_zero,
      Nat.not_lt_zero, false_implies, implies_true, and_true]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← pure_inj h]; simp
    · congr 1; exact BitVec.eq_of_toNat_eq (by simp; omega)
  | b :: l, s, w, hn => by
    simp only [List.length_cons] at hn
    have hle : 2 ^ (8 * (l.length + 1)) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    have hp : 2 ^ (8 * (l.length + 1)) = 2 ^ (8 * l.length) * 256 := by
      rw [Nat.mul_add, Nat.pow_add]
    have hsh : ∀ (y i : Nat), y >>> (8 * (i + 1)) = (y / 256) >>> (8 * i) := fun y i => by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    have hb8 := byteBits_whole (n := n) (i := s) trunc (by omega) b
    simp only [List.zipIdx_cons, List.foldr_cons, List.length_cons]
    constructor
    · intro h
      obtain ⟨hi, h1, h2⟩ := result_bind_eq_pure h
      obtain ⟨hb, hx⟩ := (fold_iff trunc l (s + 1) hi (by omega)).mp h1
      simp only [hb8] at h2
      cases hw : b.whole with
      | none => rw [hw] at h2; cases h2
      | some x =>
        rw [hw] at h2
        obtain rfl := pure_inj h2
        have hxl := x.isLt
        have hlt : x.toNat + 256 * hi.toNat < 2 ^ (8 * (l.length + 1)) := by rw [hp]; omega
        have e : (BitVec.ofNat n (x.toNat + 256 * hi.toNat)).toNat = x.toNat + 256 * hi.toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine ⟨by rw [e]; exact hlt, fun i hi' => ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.bind_some, hw]
          congr 1
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.extractLsb'_toNat, e, Nat.mul_zero, Nat.shiftRight_zero]
          omega
        | succ i =>
          simp only [List.getElem?_cons_succ]
          rw [hx i (by omega)]
          congr 1
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.extractLsb'_toNat, e, hsh]
          rw [show (x.toNat + 256 * hi.toNat) / 256 = hi.toNat by omega]
    · rintro ⟨hb, hx⟩
      have h0 := hx 0 (by omega)
      simp only [List.getElem?_cons_zero, Option.bind_some] at h0
      have hiN : (BitVec.ofNat n (w.toNat / 256)).toNat = w.toNat / 256 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) w.isLt)]
      have h1 := (fold_iff trunc l (s + 1) (BitVec.ofNat n (w.toNat / 256)) (by omega)).mpr
        ⟨by rw [hiN]; omega, fun i hi => by
          have := hx (i + 1) (by omega)
          simp only [List.getElem?_cons_succ] at this
          rw [this]
          congr 1
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.extractLsb'_toNat, hiN, hsh]⟩
      rw [h1]
      show (match byteBits n s trunc b with
        | some x => pure (BitVec.ofNat n (x.toNat + 256 * (BitVec.ofNat n (w.toNat / 256)).toNat))
        | none => throw .unspecified : Result (BitVec n)) = _
      rw [hb8, h0]
      show (pure _ : Result (BitVec n)) = pure w
      congr 1
      apply BitVec.eq_of_toNat_eq
      have := w.isLt
      rw [hiN, BitVec.extractLsb'_toNat, Nat.mul_zero, Nat.shiftRight_zero, BitVec.toNat_ofNat]
      rw [show w.toNat % 2 ^ 8 + 256 * (w.toNat / 256) = w.toNat by omega, Nat.mod_eq_of_lt this]

/-- **A little-endian integer of `N` bytes is decoded byte by byte.** -/
theorem intOfBytes_iff {N n : Nat} {bs : Array Byte} {v : BitVec n} {trunc : Bool}
    (hn : 8 * N = n) (hs : N ≤ bs.size) :
    intOfBytes n bs trunc = pure v ↔
      ∀ i, i < N → wholeAt bs i = some (v.extractLsb' (8 * i) 8) := by
  have hN : (n + 7) / 8 = N := by omega
  have hl : (bs.extract 0 N).toList.length = N := by simp; omega
  unfold intOfBytes
  rw [hN, ← Array.foldr_toList, Array.toList_zipIdx]
  refine (fold_iff trunc _ 0 v (by rw [hl]; omega)).trans ?_
  rw [hl]
  refine ⟨fun h i hi => ?_, fun h => ⟨by rw [hn]; exact v.isLt, fun i hi => ?_⟩⟩
  · have := h.2 i hi
    rw [Array.getElem?_toList] at this
    rw [← this, show wholeAt bs i = wholeAt bs (0 + i) by rw [Nat.zero_add],
      ← wholeAt_extract (b := N) (by omega)]
    rfl
  · rw [← h i hi, Array.getElem?_toList, show wholeAt bs i = wholeAt bs (0 + i) by rw [Nat.zero_add],
      ← wholeAt_extract (b := N) (by omega)]
    rfl

/-! ## Byte orders -/

/-- The place of byte `i` (the least significant first) among the `N` bytes of an integer at this
order. Also the place of the item with the bits `[i * m, i * m + m)` among an array's `N` items. -/
def ByteOrder.place : ByteOrder → Nat → Nat → Nat
  | .little, _, i => i
  | .big, N, i => N - 1 - i

theorem ByteOrder.place_lt (ord : ByteOrder) {N i : Nat} (h : i < N) : ord.place N i < N := by
  cases ord <;> simp only [ByteOrder.place] <;> omega

theorem ByteOrder.place_place (ord : ByteOrder) {N i : Nat} (h : i < N) :
    ord.place N (ord.place N i) = i := by
  cases ord <;> simp only [ByteOrder.place]; omega

/-- Byte `i` of the item with the bits from `p * (8 * M)` on, among the bytes of `k` items. -/
theorem ByteOrder.place_mul (ord : ByteOrder) {k M p i : Nat} (hp : p < k) (hi : i < M) :
    ord.place (k * M) (p * M + i) = ord.place k p * M + ord.place M i := by
  cases ord with
  | little => rfl
  | big =>
    obtain ⟨q, rfl⟩ : ∃ q, k = p + 1 + q := ⟨k - (p + 1), by omega⟩
    simp only [ByteOrder.place]
    rw [show p + 1 + q - 1 - p = q by omega, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega

/-- **An integer of `N` bytes at order `ord` is decoded byte by byte.** -/
theorem intOfBytesOf_iff {ord : ByteOrder} {N n : Nat} {bs : Array Byte} {v : BitVec n}
    {trunc : Bool} (hn : 8 * N = n) (hs : N ≤ bs.size) :
    intOfBytesOf ord n bs trunc = pure v ↔
      ∀ i, i < N → wholeAt bs (ord.place N i) = some (v.extractLsb' (8 * i) 8) := by
  cases ord with
  | little => exact intOfBytes_iff hn hs
  | big =>
    have hN : (n + 7) / 8 = N := by omega
    have hsz : (bs.extract 0 N).size = N := by simp; omega
    show intOfBytes n (bs.extract 0 ((n + 7) / 8)).reverse trunc = pure v ↔ _
    rw [hN, intOfBytes_iff hn (by simp; omega)]
    have e : ∀ i, i < N → wholeAt (bs.extract 0 N).reverse i = wholeAt bs (N - 1 - i) := fun i hi => by
      have h := wholeAt_extract (bs := bs) (a := 0) (b := N) (i := N - 1 - i) (by omega)
      rw [Nat.zero_add] at h
      rw [← h]
      unfold wholeAt
      rw [Array.getElem?_reverse (by omega), hsz]
    exact ⟨fun h i hi => (e i hi).symm.trans (h i hi), fun h i hi => (e i hi).trans (h i hi)⟩

/-- The least significant bit of the `m` bits at byte `o` of an `n`-bit integer at this order. -/
def ByteOrder.bitPos : ByteOrder → (n m o : Nat) → Nat
  | .little, _, _, o => 8 * o
  | .big, n, m, o => n - m - 8 * o

theorem ByteOrder.bitPos_add_le (ord : ByteOrder) {n m o : Nat} (h : 8 * o + m ≤ n) :
    ord.bitPos n m o + m ≤ n := by
  cases ord <;> simp only [ByteOrder.bitPos] <;> omega

/-! ## Bits of an integer -/

/-- `x` with its bits `[lo, lo + m)` replaced by `y`. Irreducible: a conversion check that unfolds it
computes a 64-bit value bit by bit; its laws are `getLsbD_putBits` and `toNat_putBits`. -/
@[irreducible] def putBits {n m : Nat} (x : BitVec n) (lo : Nat) (y : BitVec m) : BitVec n :=
  (x.extractLsb' (lo + m) (n - (lo + m)) ++ y ++ x.extractLsb' 0 lo).setWidth n

theorem getLsbD_putBits {n m : Nat} {x : BitVec n} {lo : Nat} {y : BitVec m} (h : lo + m ≤ n)
    (j : Nat) :
    (putBits x lo y).getLsbD j =
      if lo ≤ j ∧ j < lo + m then y.getLsbD (j - lo) else x.getLsbD j := by
  unfold putBits
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases hj : j < n
  · by_cases h1 : j < lo
    · rw [if_pos h1, if_neg (by omega)]; simp [hj, h1]
    · rw [if_neg h1]
      by_cases h2 : j < lo + m
      · rw [if_pos (by omega), if_pos (by omega)]; simp [hj]
      · rw [if_neg (by omega), if_neg (by omega)]
        rw [show lo + m + (j - lo - m) = j by omega]
        simp [hj]; intro; omega
  · rw [if_neg (by omega), BitVec.getLsbD_of_ge x j (by omega)]
    simp only [hj, decide_false, Bool.false_and]
    split
    · omega
    · rfl

/-- Appended bits, as a number. -/
theorem toNat_append_mul {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

/-- The replaced bits, as a number. -/
theorem toNat_putBits {n m : Nat} {x : BitVec n} {lo : Nat} {y : BitVec m} (h : lo + m ≤ n) :
    (putBits x lo y).toNat =
      x.toNat / 2 ^ (lo + m) * 2 ^ (lo + m) + y.toNat * 2 ^ lo + x.toNat % 2 ^ lo := by
  have hx := x.isLt
  have hn : 2 ^ n = 2 ^ (n - (lo + m)) * 2 ^ (lo + m) := by rw [← Nat.pow_add]; congr 1; omega
  have hq : x.toNat / 2 ^ (lo + m) < 2 ^ (n - (lo + m)) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hn]; exact hx
  have hy : y.toNat * 2 ^ lo + x.toNat % 2 ^ lo < 2 ^ (lo + m) := by
    have h1 := Nat.mod_lt x.toNat (Nat.two_pow_pos lo)
    have h2 : (y.toNat + 1) * 2 ^ lo ≤ 2 ^ m * 2 ^ lo := Nat.mul_le_mul_right _ y.isLt
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, Nat.add_comm m lo] at h2
    omega
  have hlt : x.toNat / 2 ^ (lo + m) * 2 ^ (lo + m) + (y.toNat * 2 ^ lo + x.toNat % 2 ^ lo) < 2 ^ n := by
    have : (x.toNat / 2 ^ (lo + m) + 1) * 2 ^ (lo + m) ≤ 2 ^ n := by
      rw [hn]; exact Nat.mul_le_mul_right _ hq
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  unfold putBits
  rw [BitVec.toNat_setWidth, toNat_append_mul, toNat_append_mul,
    BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hq, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add,
    Nat.add_comm m lo, Nat.add_assoc, Nat.mod_eq_of_lt hlt]

/-- The integer whose bits `[p * m, p * m + m)` are `f p`, for `p < k`. -/
def joinBits (m : Nat) : (k : Nat) → (Nat → BitVec m) → BitVec (k * m)
  | 0, _ => 0
  | k + 1, f => (f k ++ joinBits m k f).cast (by rw [Nat.succ_mul, Nat.add_comm])

theorem getLsbD_joinBits {m : Nat} {f : Nat → BitVec m} : ∀ {k p r : Nat}, p < k → r < m →
    (joinBits m k f).getLsbD (p * m + r) = (f p).getLsbD r
  | k + 1, p, r, hp, hr => by
    have h1 : p * m + r < (p + 1) * m := by rw [Nat.succ_mul]; omega
    rw [joinBits, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases h : p < k
    · rw [if_pos (Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ h)), getLsbD_joinBits h hr]
    · obtain rfl : p = k := by omega
      rw [if_neg (by omega), Nat.add_sub_cancel_left]

/-! ## The items of an array -/

/-- A `mapM` into `Result` that succeeds gives each item's value. -/
theorem list_mapM_eq_pure {α β : Type} {f : α → Result β} :
    ∀ {l : List α} {ys : List β}, l.mapM f = pure ys →
      ys.length = l.length ∧ ∀ k (hk : k < l.length) (hk' : k < ys.length), f l[k] = pure ys[k]
  | [], ys, h => by
    rw [List.mapM_nil] at h
    obtain rfl := (pure_inj h).symm
    simp
  | x :: t, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := result_bind_eq_pure h
    obtain ⟨ys', hys', h⟩ := result_bind_eq_pure h
    obtain rfl := pure_inj h
    obtain ⟨hl, hk⟩ := list_mapM_eq_pure hys'
    refine ⟨by simp [hl], fun k h1 h2 => ?_⟩
    cases k with
    | zero => simpa using hy
    | succ k => simpa using hk k (by simpa using h1) (by simpa using h2)

/-- **A `[n]T` decodes item by item**: to `v` exactly when item `i`'s bytes decode to `v[i]`. -/
theorem vector_decode_iff {α : Type} [Enc α] {n : Nat} {bs : Array Byte} {v : Vector α n} :
    (Enc.decode bs : Result (Vector α n)) = pure v ↔
      ∀ i (hi : i < n), (Enc.decode (bs.extract (i * Enc.size α) (i * Enc.size α + Enc.size α)) :
        Result α) = pure v[i] := by
  change ((Array.range n).mapM (fun i =>
      (Enc.decode (bs.extract (i * Enc.size α) ((i + 1) * Enc.size α)) : Result α)) >>= fun xs =>
      if h : xs.size = n then pure ⟨xs, h⟩ else (throw .unspecified : Result (Vector α n))) =
    pure v ↔ _
  constructor
  · intro h i hi
    obtain ⟨xs, hxs, h⟩ := result_bind_eq_pure h
    split at h
    · next hs =>
      obtain rfl := pure_inj h
      rw [Array.mapM_eq_mapM_toList, map_eq_pure_bind] at hxs
      obtain ⟨l, hl, e⟩ := result_bind_eq_pure hxs
      obtain rfl := pure_inj e
      obtain ⟨hlen, hk⟩ := list_mapM_eq_pure hl
      have := hk i (by simpa using hi) (by rw [hlen]; simpa using hi)
      simpa [Nat.succ_mul] using this
    · exact nomatch h
  · intro h
    have hm : (Array.range n).mapM (fun j => (Enc.decode (bs.extract
        (j * Enc.size α) ((j + 1) * Enc.size α)) : Result α)) = pure v.toArray := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have : v.toArray = #[] := by apply Array.ext <;> simp
        rw [this]; exact Array.mapM_empty (m := Result) _
      haveI : Inhabited α := ⟨v[0]⟩
      have hv' : ((List.range n).map fun j => v.toArray[j]!).toArray = v.toArray := by
        apply Array.ext
        · simp
        · intro j h1 _
          have : j < n := by simpa using h1
          simp [this]
      rw [Array.mapM_eq_mapM_toList, list_mapM_pure_of (g := fun j => v.toArray[j]!)]
      · simp only [Array.toList_range, map_pure, hv']
      · intro j hj
        have hj : j < n := by simpa using hj
        rw [Nat.succ_mul, h j hj, getElem!_pos _ _ (by simp [hj])]
        rfl
    rw [hm]
    simp [bind, ExceptT.bind, pure, ExceptT.pure, ExceptT.mk, ExceptT.bindCont]

/-! ## Types stored as an integer -/

/-- **`α` is stored as the `w`-bit integer `toBits`** at the byte order `ord`: its decoding reads
that integer and nothing else, and every integer of the width is a value. `tight` says that no
padding lies between the integer's bytes (an array whose items have padding is not one integer). -/
class BitRep (α : Type) [Enc α] (ord : outParam ByteOrder) (w : outParam Nat) where
  toBits : α → BitVec w
  ofBits : BitVec w → α
  toBits_ofBits : ∀ x, toBits (ofBits x) = x
  tight : Bool
  size_le : tight = true → w ≤ 8 * Enc.size α
  decode_iff : tight = true → ∀ {bs : Array Byte} {v : α}, Enc.size α ≤ bs.size →
    (Enc.decode bs = pure v ↔ intOfBytesOf ord w bs false = pure (toBits v))

namespace BitRep

/-- `uN`/`iN`, little-endian (padding after the value bytes for a width like 24). -/
@[instance_reducible] instance bitVec {n : Nat} : BitRep (BitVec n) .little n where
  toBits x := x
  ofBits x := x
  toBits_ofBits _ := rfl
  tight := true
  size_le _ := by have := intBytes_le_intSize n; show n ≤ 8 * intSize n; omega
  decode_iff _ {_ _} _ := Iff.rfl

/-- `uN`/`iN` at order `ord` and alignment cap `c`. -/
@[instance_reducible] instance bitVecOf {ord : ByteOrder} {n : Nat} {c : Option Nat} :
    @BitRep (BitVec n) (intEncOf ord n c) ord n :=
  letI := intEncOf ord n c
  { toBits := fun x => x
    ofBits := fun x => x
    toBits_ofBits := fun _ => rfl
    tight := true
    size_le := fun _ => by
      have : (n + 7) / 8 ≤ intSizeAt c n := le_alignUp _ _
      show n ≤ 8 * intSizeAt c n; omega
    decode_iff := fun _ {_ _} _ => Iff.rfl }

private theorem float_iff {fmt : FloatFmt} {r : Result (BitVec fmt.width)} {v : Float fmt} :
    (do pure ⟨← r⟩ : Result (Float fmt)) = pure v ↔ r = pure v.bits := by
  constructor
  · intro h
    obtain ⟨x, hx, h⟩ := result_bind_eq_pure h
    obtain rfl := pure_inj h
    exact hx
  · intro h; rw [h]; rfl

/-- A float, little-endian: its bits (the bits of a NaN that an operation made are undefined in
memory, so there is no such value to read: `Float.detMask`). -/
@[instance_reducible] instance float {fmt : FloatFmt} : BitRep (Float fmt) .little fmt.width where
  toBits x := x.bits
  ofBits x := ⟨x⟩
  toBits_ofBits _ := rfl
  tight := true
  size_le _ := by
    have := intBytes_le_intSize fmt.width
    show fmt.width ≤ 8 * intSize fmt.width; omega
  decode_iff _ {_ _} _ := float_iff

/-- A float at order `ord` and alignment cap `c`, stored as one word. -/
@[instance_reducible] instance floatOf {ord : ByteOrder} {fmt : FloatFmt} {c : Option Nat} :
    @BitRep (Float fmt) (floatEncOf ord fmt c) ord fmt.width :=
  letI := floatEncOf ord fmt c
  { toBits := fun x => x.bits
    ofBits := fun x => ⟨x⟩
    toBits_ofBits := fun _ => rfl
    tight := true
    size_le := fun _ => by
      have : (fmt.width + 7) / 8 ≤ intSizeAt c fmt.width := le_alignUp _ _
      show fmt.width ≤ 8 * intSizeAt c fmt.width; omega
    decode_iff := fun _ {_ _} _ => float_iff }

/-- The bits of an array's items as one integer: the item of the lowest bits first at `.little`,
last at `.big`. -/
def vectorBits {α : Type} [Enc α] {ord : ByteOrder} {m k : Nat} [BitRep α ord m] (v : Vector α k) :
    BitVec (k * m) :=
  joinBits m k fun p => (v[ord.place k p]?.map toBits).getD 0

theorem getLsbD_vectorBits {α : Type} [Enc α] {ord : ByteOrder} {m k : Nat} [BitRep α ord m]
    (v : Vector α k) {p r : Nat} (hp : p < k) (hr : r < m) :
    (vectorBits v).getLsbD (p * m + r) =
      (toBits (v[ord.place k p]'(ord.place_lt hp))).getLsbD r := by
  rw [vectorBits, getLsbD_joinBits hp hr, Vector.getElem?_eq_getElem (ord.place_lt hp)]
  rfl

/-- `[k]T` for an item type stored as an integer without padding. -/
@[instance_reducible] instance vector {α : Type} [Enc α] {ord : ByteOrder} {m k : Nat}
    [BitRep α ord m] : BitRep (Vector α k) ord (k * m) where
  toBits v := vectorBits v
  ofBits x := Vector.ofFn fun j : Fin k => ofBits (x.extractLsb' (ord.place k j * m) m)
  toBits_ofBits x := by
    apply BitVec.eq_of_getLsbD_eq
    intro t ht
    have hm : 0 < m := Nat.pos_of_ne_zero fun h => by subst h; simp at ht
    have hp : t / m < k := by rwa [Nat.div_lt_iff_lt_mul hm]
    have hr := Nat.mod_lt t hm
    have e : t / m * m + t % m = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t m
    have h := getLsbD_vectorBits (ord := ord)
      (Vector.ofFn fun j : Fin k => (ofBits (x.extractLsb' (ord.place k j * m) m) : α)) hp hr
    rw [e] at h
    rw [h, Vector.getElem_ofFn, toBits_ofBits, BitVec.getLsbD_extractLsb', ord.place_place hp, e]
    simp [hr]
  tight := tight α && decide (8 * Enc.size α = m)
  size_le h := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    show k * m ≤ 8 * (k * Enc.size α)
    rw [← h.2, Nat.mul_left_comm]; exact Nat.le_refl _
  decode_iff h {bs v} hs := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ht, rfl⟩ := h
    have hs : k * Enc.size α ≤ bs.size := hs
    have hle : ∀ j, j < k → j * Enc.size α + Enc.size α ≤ bs.size := fun j hj => by
      rw [← Nat.succ_mul]; exact Nat.le_trans (Nat.mul_le_mul_right _ hj) hs
    -- an item's bytes, one by one
    have item : ∀ p (hp : p < k), ((Enc.decode (bs.extract (ord.place k p * Enc.size α)
          (ord.place k p * Enc.size α + Enc.size α)) : Result α) =
            pure (v[ord.place k p]'(ord.place_lt hp)) ↔
        ∀ i, i < Enc.size α → wholeAt bs (ord.place (k * Enc.size α) (p * Enc.size α + i)) =
          some ((vectorBits v).extractLsb' (8 * (p * Enc.size α + i)) 8)) := fun p hp => by
      have hj := hle _ (ord.place_lt hp)
      have hsz : (bs.extract (ord.place k p * Enc.size α)
          (ord.place k p * Enc.size α + Enc.size α)).size = Enc.size α := by simp; omega
      rw [decode_iff ht (by omega), intOfBytesOf_iff rfl (by omega)]
      refine forall_congr' fun i => forall_congr' fun hi => ?_
      have hb : (vectorBits v).extractLsb' (8 * (p * Enc.size α + i)) 8 =
          (toBits (v[ord.place k p]'(ord.place_lt hp))).extractLsb' (8 * i) 8 := by
        apply BitVec.eq_of_getLsbD_eq
        intro r hr
        have := getLsbD_vectorBits (ord := ord) v hp (r := 8 * i + r) (by omega)
        rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', ← this]
        congr 2
        rw [Nat.mul_add, Nat.mul_left_comm]; omega
      rw [hb, ord.place_mul hp hi, wholeAt_extract (by have := ord.place_lt hi; omega)]
    rw [vector_decode_iff, intOfBytesOf_iff (N := k * Enc.size α) (by rw [Nat.mul_left_comm]) hs]
    constructor
    · intro h t ht
      have hM : 0 < Enc.size α := by
        rcases Nat.eq_zero_or_pos (Enc.size α) with h0 | h0
        · rw [h0] at ht; simp at ht
        · exact h0
      have hp : t / Enc.size α < k := by rwa [Nat.div_lt_iff_lt_mul hM]
      have e : t / Enc.size α * Enc.size α + t % Enc.size α = t := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod t _
      have := (item _ hp).mp (h _ (ord.place_lt hp)) (t % Enc.size α) (Nat.mod_lt _ hM)
      rwa [e] at this
    · intro h j hj
      have hp := ord.place_lt hj
      have := (item _ hp).mpr fun i hi => h _ (by
        have : (ord.place k j + 1) * Enc.size α ≤ k * Enc.size α := Nat.mul_le_mul_right _ hp
        rw [Nat.succ_mul] at this; omega)
      simpa only [ord.place_place hj] using this

end BitRep

end Zig
