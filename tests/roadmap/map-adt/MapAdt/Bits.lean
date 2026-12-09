import MapAdt.Gen
import ZigLean.Sep.Full.AutoAll
import ZigLean.Sep.Full.MapIface

/-!
# `Bits` of `map.zig` meets the map contract (P04)

The second implementation: bit `k` of the word `mask` says whether key `k` is present, for the
keys below 64 and below the length of the value buffer. `bitsAbs mask vals` is the abstract map;
`bits self m` is the representation predicate: the header at `self` (8-aligned, as `get` and
`put` recover it with `@alignCast`), the value buffer, and `m` their abstract map.
-/

namespace MapAdt
open Zig Zig.Full Zig.Full.FAssn Zig.Full.Auto

/-- The abstract map of the mask and the values: the value of a key below 64 whose bit is set. -/
def bitsAbs (mask : BitVec 64) (vals : List (BitVec 32)) (k : BitVec 8) : Option (BitVec 32) :=
  if k.toNat < 64 ∧ mask.getLsbD k.toNat = true then vals[k.toNat]? else none

/-- The `Bits` map at `self` holds `m`. -/
def bits (self : Ptr) (m : BitVec 8 → Option (BitVec 32)) : FAssn :=
  FAssn.ex fun b : BlockId => FAssn.ex fun A : Nat => FAssn.ex fun vb : Ptr =>
    FAssn.ex fun mask : BitVec 64 => FAssn.ex fun cap : BitVec 64 =>
      FAssn.ex fun vals : List (BitVec 32) =>
        ⟪self.block = some b ∧ ((A : Int) + self.off) % 8 = 0 ∧ vals.length = cap.toNat ∧
          m = bitsAbs mask vals⟫ ⋆
        (known b A ⋆
          (up (pts self 8 ({ mask := mask, vals := { ptr := vb, len := cap } } : Bits)) ⋆
            up (arr vb vals)))

/-! The abstract map at the exits of `get` and after the writes of `put`. The shift count is the
key cast to `u6` (`@intCast`), whose value is the key's below 64. -/

theorem toNat_shift {k : BitVec 8} {s : BitVec 6} (h64 : k.toNat < 64)
    (hs : s.toNat = (BitVec.ofInt 6 (Zig.val false k)).toNat) : s.toNat = k.toNat := by
  rw [hs]
  simp only [Zig.val, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt]
  omega

/-- Bit `s` of `mask`, as `get` tests it. -/
theorem bit_test (mask : BitVec 64) (s : Nat) :
    ((mask >>> s) &&& 1#64 = 0#64) ↔ mask.getLsbD s = false := by
  constructor
  · intro h
    have := congrArg (fun x : BitVec 64 => x.getLsbD 0) h
    simpa using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h0 : i = 0
    · subst h0; simp [h]
    · simp [BitVec.getLsbD_one, h0]

/-- Bit `j` of `mask` with bit `s` set, as `put` sets it. -/
theorem getLsbD_or_shl (mask : BitVec 64) (s j : Nat) (hs : s < 64) :
    (mask ||| (1#64 <<< s)).getLsbD j = (mask.getLsbD j || decide (j = s)) := by
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  by_cases hj : j = s
  · subst hj; simp; omega
  · by_cases hl : j < 64
    · simp [hj]; omega
    · simp [hj, BitVec.getLsbD_of_ge mask j (by omega)]
      omega

theorem bitsAbs_of_ge64 {mask : BitVec 64} {vals : List (BitVec 32)} {k : BitVec 8}
    (h : 64 ≤ k.toNat) : bitsAbs mask vals k = none := by
  simp [bitsAbs]; omega

theorem bitsAbs_of_ge {mask : BitVec 64} {vals : List (BitVec 32)} {k : BitVec 8}
    (h : vals.length ≤ k.toNat) : bitsAbs mask vals k = none := by
  simp [bitsAbs, List.getElem?_eq_none h]

theorem bitsAbs_of_clear {mask : BitVec 64} {vals : List (BitVec 32)} {k : BitVec 8} {s : BitVec 6}
    (hc : Zig.shr false mask s &&& 1#64 = 0#64)
    (hs : s.toNat = (BitVec.ofInt 6 (Zig.val false k)).toNat) (h64 : k.toNat < 64) :
    bitsAbs mask vals k = none := by
  simp only [Zig.shr, Bool.false_eq_true, ↓reduceIte] at hc
  rw [toNat_shift h64 hs, bit_test] at hc
  simp [bitsAbs, hc]

/-- The value of a key whose bit is set. The bound of the read is the walk's (a proof about the
read's index `i`), and the key's bound is the test of `get` as the walk states it. -/
theorem bitsAbs_of_set {mask : BitVec 64} {vals : List (BitVec 32)} {k : BitVec 8} {s : BitVec 6}
    {i : Nat} (hc : ¬Zig.shr false mask s &&& 1#64 = 0#64)
    (hs : s.toNat = (BitVec.ofInt 6 (Zig.val false k)).toNat) (hk : ¬Zig.ge false k 64#8 = true)
    (hi : i = k.toNat) (hl : i < vals.length) : some vals[i] = bitsAbs mask vals k := by
  subst hi
  have h64 : k.toNat < 64 := by simp [ge_false] at hk; omega
  simp only [Zig.shr, Bool.false_eq_true, ↓reduceIte] at hc
  rw [toNat_shift h64 hs, bit_test] at hc
  simp [bitsAbs, h64, hc, List.getElem?_eq_getElem hl]

theorem bitsAbs_set {mask : BitVec 64} {vals : List (BitVec 32)} {k : BitVec 8} {s : BitVec 6}
    {i : Nat} (v : BitVec 32) (hs : s.toNat = (BitVec.ofInt 6 (Zig.val false k)).toNat)
    (hi : i = k.toNat) (h64 : k.toNat < 64) (hl : k.toNat < vals.length) :
    bitsAbs (mask ||| Zig.shl 1#64 s) (vals.set i v) = FMap.put (bitsAbs mask vals) k v := by
  subst hi
  rw [Zig.shl, toNat_shift h64 hs]
  funext j
  unfold bitsAbs FMap.put
  rw [getLsbD_or_shl mask k.toNat j.toNat h64]
  by_cases hj : j = k
  · subst hj
    simp [hl, h64]
  · have hn : k.toNat ≠ j.toNat := fun e => hj (BitVec.eq_of_toNat_eq e.symm)
    have hn' : j.toNat ≠ k.toNat := fun e => hn e.symm
    simp [List.getElem?_set_ne hn, hj, hn']

theorem Bits.get_thread (self : Ptr) (k : BitVec 8) (m : BitVec 8 → Option (BitVec 32)) :
    FTTotalTriple (bits self m) (Bits_get self k) (fun r => ⟪r = m k⟫ ⋆ bits self m) := by
  unfold Bits_get
  fsym
  all_goals
    try simp only [ge_false, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
    first
    | exact (bitsAbs_of_ge64 (by omega)).symm
    | exact (bitsAbs_of_ge (by omega)).symm
    | (apply Eq.symm; apply bitsAbs_of_clear <;> first | assumption | omega)
    | (apply bitsAbs_of_set <;> assumption)
theorem Bits.put_thread (self : Ptr) (k : BitVec 8) (v : BitVec 32) (m : BitVec 8 → Option (BitVec 32)) :
    FTTotalTriple (bits self m) (Bits_put self k v)
      (fun r => if r then bits self (FMap.put m k v) else ⟪m k = none⟫ ⋆ bits self m) := by
  unfold Bits_put
  fsym
  all_goals
    try simp only [ge_false, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
    first
    | exact bitsAbs_of_ge64 (by omega)
    | exact bitsAbs_of_ge (by omega)
    | (apply Eq.symm; apply bitsAbs_set v <;> first | assumption | omega)
end MapAdt
