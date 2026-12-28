import ZigLean.BitCast
import ZigLean.Crc

/-!
# Laws of the CRC-32 step (A02)

For every polynomial and every width of the data: the remainder is a shift register that takes the
data lowest bit first (`crc32_eq_foldl`), so a step with two data words is two steps (`crc32_append`),
and one with a little-endian word is one step per byte (`crc32_bytes`); and a step of at most 32 bits is
what a table-driven implementation computes (`crc32_table`, `table_step`). The state after the first `k`
bytes of a message `l` is `bytes poly a (l.take k)`: `crc32_next` moves it over the next word and
`crc32_next_byte` over the next byte.
-/

namespace Zig.Crc

/-- One bit of the shift register: multiplication by `x`, on the reversed state. -/
def step (poly c : BitVec 32) : BitVec 32 :=
  (c >>> 1) ^^^ (if c.getLsbD 0 then poly.reverse else 0)

/-- The bits of `d`, lowest first. -/
def bits {n : Nat} (d : BitVec n) : List Bool := (List.range n).map d.getLsbD

/-- The state after one more data bit. -/
def feed (poly c : BitVec 32) (b : Bool) : BitVec 32 := step poly (c ^^^ (BitVec.ofBool b).setWidth 32)

/-- A bit of the dividend: the state above the data, both reversed. -/
private theorem dividend_bit {n : Nat} (acc : BitVec 32) (d : BitVec n) (i : Nat) :
    ((acc.reverse.setWidth (n + 32) <<< n) ^^^ (d.reverse.setWidth (n + 32) <<< 32)).getLsbD i =
      (decide (n ≤ i ∧ i < n + 32) && acc.getLsbD (n + 31 - i) ^^
        decide (32 ≤ i ∧ i < n + 32) && d.getLsbD (n + 31 - i)) := by
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_reverse, BitVec.getMsbD]
  by_cases h : i < n + 32
  · have hn : i - n < n + 32 := by omega
    have h32 : i - 32 < n + 32 := by omega
    congr 1
    · by_cases h1 : n ≤ i
      · have h2 : i - n < 32 := by omega
        have e : 32 - 1 - (i - n) = n + 31 - i := by omega
        simp [h, h1, h2, hn, e, Nat.not_lt.mpr h1]
      · simp [h1, Nat.not_le.mp h1]
    · by_cases h1 : 32 ≤ i
      · have h2 : i - 32 < n := by omega
        have e : n - 1 - (i - 32) = n + 31 - i := by omega
        simp [h, h1, h2, h32, e, Nat.not_lt.mpr h1]
      · simp [h1, Nat.not_le.mp h1]
  · simp [h]

/-- The first (lowest) data bit goes through the shift register, the others follow. -/
theorem crc32_succ {n : Nat} (poly acc : BitVec 32) (d : BitVec (n + 1)) :
    crc32 poly acc d = crc32 poly (feed poly acc (d.getLsbD 0)) ((d >>> 1).setWidth n) := by
  unfold crc32
  rw [poly32Mod2]
  congr 2
  have hm : ((acc.reverse.setWidth (n + 1 + 32) <<< (n + 1)) ^^^
      (d.reverse.setWidth (n + 1 + 32) <<< 32)).msb = (acc.getLsbD 0 ^^ d.getLsbD 0) := by
    rw [BitVec.msb_eq_getLsbD_last, dividend_bit]
    simp
  rw [hm]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < n + 1 + 32 := by omega
  rw [BitVec.getLsbD_setWidth, dividend_bit]
  have hc : (if (acc.getLsbD 0 ^^ d.getLsbD 0) = true then
        (acc.reverse.setWidth (n + 1 + 32) <<< (n + 1) ^^^ d.reverse.setWidth (n + 1 + 32) <<< 32) ^^^
          poly.setWidth (n + 1 + 32) <<< n
      else acc.reverse.setWidth (n + 1 + 32) <<< (n + 1) ^^^
        d.reverse.setWidth (n + 1 + 32) <<< 32).getLsbD i =
      ((acc.reverse.setWidth (n + 1 + 32) <<< (n + 1) ^^^
        d.reverse.setWidth (n + 1 + 32) <<< 32).getLsbD i ^^
        ((acc.getLsbD 0 ^^ d.getLsbD 0) && decide (n ≤ i) && poly.getLsbD (i - n))) := by
    have hp : i - n < n + 1 + 32 := by omega
    cases acc.getLsbD 0 ^^ d.getLsbD 0
    · simp only [Bool.false_eq_true, ite_false, Bool.false_and, Bool.xor_false]
    · simp only [ite_true, Bool.true_and]
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
      by_cases hn : n ≤ i
      · simp only [hi', hp, hn, Nat.not_lt.mpr hn, decide_true, decide_false, Bool.not_false, Bool.true_and]
      · simp only [hn, Nat.not_le.mp hn, decide_true, decide_false, Bool.not_true, Bool.false_and, Bool.and_false]
  rw [hc, dividend_bit]
  have hb : ∀ k, ((d >>> 1).setWidth n).getLsbD k = (decide (k < n) && d.getLsbD (k + 1)) := by
    intro k; simp [Nat.add_comm]
  have hf : ∀ k, (feed poly acc (d.getLsbD 0)).getLsbD k = (acc.getLsbD (k + 1) ^^
      ((acc.getLsbD 0 ^^ d.getLsbD 0) && decide (k < 32) && poly.getLsbD (31 - k))) := by
    intro k
    simp only [feed, step, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    have h0 : (BitVec.ofBool (d.getLsbD 0)).getLsbD (1 + k) = false := by simp [Nat.add_comm]
    have h1 : (BitVec.ofBool (d.getLsbD 0)).getLsbD 0 = d.getLsbD 0 := by simp
    rw [h0, h1]
    have hr : poly.reverse.getLsbD k = (decide (k < 32) && poly.getLsbD (31 - k)) := by
      rw [BitVec.getLsbD_reverse, BitVec.getMsbD]
    cases acc.getLsbD 0 <;> cases d.getLsbD 0 <;> simp [hr, Nat.add_comm]
  rw [hb, hf]
  have e : n + 31 - i + 1 = n + 1 + 31 - i := by omega
  have hd : (decide (32 ≤ i ∧ i < n + 1 + 32) && d.getLsbD (n + 1 + 31 - i)) =
      (decide (32 ≤ i ∧ i < n + 32) && (decide (n + 31 - i < n) && d.getLsbD (n + 1 + 31 - i))) := by
    by_cases h : 32 ≤ i
    · have : n + 31 - i < n := by omega
      simp [h, hi, hi', this]
    · simp [h]
  rw [e, hd]
  by_cases hn : n ≤ i
  · have ha : (decide (n + 1 ≤ i ∧ i < n + 1 + 32) && acc.getLsbD (n + 1 + 31 - i)) =
        acc.getLsbD (n + 1 + 31 - i) := by
      by_cases h : n + 1 ≤ i
      · simp [h, hi']
      · rw [BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ n + 1 + 31 - i)]; simp
    have h1 : n + 31 - i < 32 := by omega
    have h2 : 31 - (n + 31 - i) = i - n := by omega
    rw [ha, h2]
    simp only [hn, hi, h1, and_self, decide_true, Bool.true_and, Bool.and_true, Bool.xor_assoc]
    rw [Bool.xor_comm (_ && poly.getLsbD (i - n))]
  · have h1 : ¬ n + 1 ≤ i := by omega
    simp [hn, h1, hi]

private theorem bits_succ {n : Nat} (d : BitVec (n + 1)) :
    bits d = d.getLsbD 0 :: bits ((d >>> 1).setWidth n) := by
  simp only [bits, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  simp [this, Nat.add_comm]

/-- The remainder is the shift register run over the data bits. -/
theorem crc32_eq_foldl {n : Nat} (poly acc : BitVec 32) (d : BitVec n) :
    crc32 poly acc d = (bits d).foldl (feed poly) acc := by
  induction n generalizing acc with
  | zero => simp [crc32, poly32Mod2, bits]
  | succ n ih => rw [crc32_succ, ih, bits_succ, List.foldl_cons]

private theorem bits_append {m n : Nat} (hi : BitVec m) (lo : BitVec n) :
    bits (hi ++ lo) = bits lo ++ bits hi := by
  have h : List.range (m + n) = List.range n ++ (List.range m).map (n + ·) := by
    rw [Nat.add_comm, List.range_add]
  simp only [bits, h, List.map_append, List.map_map]
  congr 1 <;> apply List.map_congr_left <;> intro i h <;> have := List.mem_range.mp h
  · simp [BitVec.getLsbD_append, this]
  · simp [BitVec.getLsbD_append]

/-- Data of two parts, the lower first: two steps. -/
theorem crc32_append {m n : Nat} (poly acc : BitVec 32) (hi : BitVec m) (lo : BitVec n) :
    crc32 poly acc (hi ++ lo) = crc32 poly (crc32 poly acc lo) hi := by
  simp only [crc32_eq_foldl, bits_append, List.foldl_append]

/-! ## Tables -/

/-- `n` zero bits. -/
def shift (poly : BitVec 32) : Nat → BitVec 32 → BitVec 32
  | 0, c => c
  | n + 1, c => shift poly n (step poly c)

theorem step_xor (poly a b : BitVec 32) : step poly (a ^^^ b) = step poly a ^^^ step poly b := by
  simp only [step, BitVec.getLsbD_xor, BitVec.ushiftRight_xor_distrib]
  have h (x y p : BitVec 32) : x ^^^ y = x ^^^ p ^^^ (y ^^^ p) := by
    rw [BitVec.xor_assoc, BitVec.xor_comm y, ← BitVec.xor_assoc p, BitVec.xor_self, BitVec.zero_xor]
  cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> simp
  · ac_rfl
  · ac_rfl
  · exact h ..

theorem shift_xor (poly : BitVec 32) (n : Nat) (a b : BitVec 32) :
    shift poly n (a ^^^ b) = shift poly n a ^^^ shift poly n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [shift, step_xor, ih]

/-- Zero bits only move the state down while its low bits are 0. -/
theorem shift_shiftLeft (poly : BitVec 32) (n : Nat) (c : BitVec 32)
    (h : ∀ i < n, c.getLsbD i = false) : shift poly n c = c >>> n := by
  induction n generalizing c with
  | zero => simp [shift]
  | succ n ih =>
    have h0 : step poly c = c >>> 1 := by simp only [step, h 0 (by omega)]; simp
    rw [shift, h0, ih _ fun i hi => by simpa [Nat.add_comm] using h (i + 1) (by omega),
      ← BitVec.shiftRight_add, Nat.add_comm]

/-- Up to 32 data bits go into the state at once. -/
theorem crc32_eq_shift {n : Nat} (hn : n ≤ 32) (poly acc : BitVec 32) (d : BitVec n) :
    crc32 poly acc d = shift poly n (acc ^^^ d.setWidth 32) := by
  induction n generalizing acc with
  | zero => simp [crc32_eq_foldl, bits, shift, BitVec.of_length_zero]
  | succ n ih =>
    rw [crc32_succ, ih (by omega), shift]
    congr 1
    have hb : ∀ k, ((d >>> 1).setWidth n).getLsbD k = (decide (k < n) && d.getLsbD (k + 1)) := by
      intro k; simp [Nat.add_comm]
    have hd : d.setWidth 32 = (BitVec.ofBool (d.getLsbD 0)).setWidth 32 ^^^
        ((d >>> 1).setWidth n).setWidth 32 <<< 1 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rcases i with _ | i
      · simp
      · have h1 : i < 32 := by omega
        have h2 : d.getLsbD (i + 1) = (decide (i < n) && d.getLsbD (i + 1)) := by
          by_cases h : i < n
          · simp [h]
          · rw [BitVec.getLsbD_of_ge d (i + 1) (by omega)]; simp
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hb,
          Nat.add_sub_cancel, hi, h1, decide_true, Bool.true_and]
        rw [← h2]
        simp
    have hs : step poly (((d >>> 1).setWidth n).setWidth 32 <<< 1) = ((d >>> 1).setWidth n).setWidth 32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have h0 : (((d >>> 1).setWidth n).setWidth 32 <<< 1).getLsbD 0 = false := by simp
      simp only [step, h0, Bool.false_eq_true, ite_false, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_setWidth]
      by_cases h : i < n
      · simp [h, hi, show 1 + i < 32 by omega]
      · simp [h]
    rw [hd, ← BitVec.xor_assoc, step_xor _ (acc ^^^ _), hs, feed]

/-- The step of a table-driven implementation: the entry for the low bits of the state and the data,
and the rest of the state moved down. The table has the entry `crc32 poly 0 i` at `i`. -/
theorem crc32_table {n : Nat} (hn : n ≤ 32) (poly acc : BitVec 32) (d : BitVec n) :
    crc32 poly acc d = crc32 poly 0 (acc.setWidth n ^^^ d) ^^^ (acc >>> n) := by
  have ha : acc = (acc.setWidth n).setWidth 32 ^^^ (acc >>> n) <<< n := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h : i < n
    · simp [h, hi]
    · have : n + (i - n) = i := by omega
      simp [h, hi, this]
  have hh : shift poly n ((acc >>> n) <<< n) = acc >>> n := by
    rw [shift_shiftLeft _ _ _ fun i hi => by simp [hi]]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h : n + i < 32
    · simp [h]
    · simp [h, BitVec.getLsbD_of_ge acc (n + i) (by omega)]
  rw [crc32_eq_shift hn, crc32_eq_shift hn, BitVec.setWidth_xor,
    show (0 : BitVec 32) = 0#32 from rfl, BitVec.zero_xor]
  conv => lhs; rw [ha]
  rw [BitVec.xor_assoc, BitVec.xor_comm (_ <<< _), ← BitVec.xor_assoc, shift_xor, hh]

/-! ## Messages -/

private theorem bits_ofLanes {w n : Nat} (v : Vector (BitVec w) n) :
    bits (BitCast.ofLanes v) = v.toList.flatMap bits := by
  induction n with
  | zero =>
    have : v = #v[] := by ext i hi; omega
    simp [this, bits]
  | succ n ih =>
    have hr : List.range ((n + 1) * w) = List.range (n * w) ++ (List.range w).map (n * w + ·) := by
      rw [Nat.succ_mul, List.range_add]
    have hv : v.toList = v.pop.toList ++ [v.back] := by
      rw [← Vector.toList_push, Vector.push_pop_back]
    rw [hv, List.flatMap_append, ← ih, bits, hr, List.map_append, List.map_map, bits]
    congr 1
    · apply List.map_congr_left
      intro i hi
      have hi := List.mem_range.mp hi
      have hw : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
      have hk : i / w < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have e := Nat.div_add_mod i w
      rw [← e, BitCast.getLsbD_ofLanes v _ _ (by omega) (Nat.mod_lt _ hw),
        BitCast.getLsbD_ofLanes v.pop _ _ hk (Nat.mod_lt _ hw), Vector.getElem_pop]
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, bits]
      apply List.map_congr_left
      intro i hi
      have hi := List.mem_range.mp hi
      have h := BitCast.getLsbD_ofLanes v n i (by omega) hi
      show (BitCast.ofLanes v).getLsbD (n * w + i) = _
      rwa [show n * w + i = w * n + i by rw [Nat.mul_comm]]

/-- Data of `n` lanes, the lowest first: `n` steps. (An integer in little-endian memory is the
`ofLanes` of its bytes.) -/
theorem crc32_ofLanes {w n : Nat} (poly acc : BitVec 32) (v : Vector (BitVec w) n) :
    crc32 poly acc (BitCast.ofLanes v) = v.toList.foldl (crc32 poly) acc := by
  rw [crc32_eq_foldl, bits_ofLanes, List.foldl_flatMap]
  congr 1
  funext c d
  exact (crc32_eq_foldl ..).symm

@[simp] theorem bytes_nil (poly acc : BitVec 32) : bytes poly acc [] = acc := rfl

@[simp] theorem bytes_cons (poly acc : BitVec 32) (b : BitVec 8) (l : List (BitVec 8)) :
    bytes poly acc (b :: l) = bytes poly (crc32 poly acc b) l := rfl

theorem bytes_append (poly acc : BitVec 32) (l₁ l₂ : List (BitVec 8)) :
    bytes poly acc (l₁ ++ l₂) = bytes poly (bytes poly acc l₁) l₂ := List.foldl_append

/-- The next `n` bytes of a message. -/
theorem bytes_take_add (poly acc : BitVec 32) (l : List (BitVec 8)) (k n : Nat) :
    bytes poly (bytes poly acc (l.take k)) ((l.drop k).take n) = bytes poly acc (l.take (k + n)) := by
  rw [← bytes_append, ← List.take_add]

/-- One step with a little-endian word is the steps of its bytes. -/
theorem crc32_bytes {n : Nat} (poly acc : BitVec 32) (v : Vector (BitVec 8) n) :
    crc32 poly acc (BitCast.ofLanes v) = bytes poly acc v.toList := crc32_ofLanes ..

/-- **The next word of a message**: `v` is the `n` bytes from `k` on. -/
theorem crc32_next {n k j : Nat} {poly acc a : BitVec 32} {l : List (BitVec 8)}
    {v : Vector (BitVec 8) n} (hv : v.toList = (l.drop k).take n) (ha : acc = bytes poly a (l.take k))
    (hj : j = k + n) : crc32 poly acc (BitCast.ofLanes v) = bytes poly a (l.take j) := by
  rw [crc32_bytes, hv, ha, bytes_take_add, hj]

/-- **The next byte of a message.** -/
theorem crc32_next_byte {k j : Nat} {poly acc a : BitVec 32} {l : List (BitVec 8)} (h : k < l.length)
    (ha : acc = bytes poly a (l.take k)) (hj : j = k + 1) :
    crc32 poly acc l[k] = bytes poly a (l.take j) := by
  rw [hj, List.take_add_one, List.getElem?_eq_getElem h, bytes_append, ← ha]; rfl

/-- The table of a table-driven implementation: the step of every byte from the state 0. -/
def table (poly : BitVec 32) : List (BitVec 32) :=
  (List.range 256).map fun i => crc32 poly 0 (BitVec.ofNat 8 i)

/-- **The step with a byte, by the table**, in the form of a program: the entry for the low byte of the state and the
data byte `b`, and the rest of the state moved down. -/
theorem table_step {poly acc : BitVec 32} {b : BitVec 8} {t : Vector (BitVec 32) 256} (ht : t.toList = table poly) :
    t[(trunc 8 (acc ^^^ BitVec.ofNat 32 b.toNat)).toNat]! ^^^ shr false acc (8 : BitVec 5) = crc32 poly acc b := by
  have hm : (acc.setWidth 8 ^^^ b).toNat < 256 := BitVec.isLt _
  have hi : trunc 8 (acc ^^^ BitVec.ofNat 32 b.toNat) = acc.setWidth 8 ^^^ b := by
    rw [trunc, BitVec.setWidth_xor, BitVec.setWidth_ofNat_of_le (by decide), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [crc32_table (by decide), hi, getElem!_pos t _ hm, ← Vector.getElem_toList (by simpa using hm)]
  simp only [ht, table, List.getElem_map, List.getElem_range, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

/-- `table_step` with the low byte as a mask. -/
theorem table_step_and {poly acc : BitVec 32} {b : BitVec 8} {t : Vector (BitVec 32) 256} (ht : t.toList = table poly) :
    t[((acc ^^^ BitVec.ofNat 32 b.toNat) &&& 255).toNat]! ^^^ shr false acc (8 : BitVec 5) = crc32 poly acc b := by
  rw [← table_step ht, trunc, BitVec.toNat_setWidth, BitVec.toNat_and]
  exact congrArg (fun k => t[k]! ^^^ _) (Nat.and_two_pow_sub_one_eq_mod _ 8)

end Zig.Crc
