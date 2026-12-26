import ZigLean.Sep.Fsym.AutoRules

/-!
# Rules for the arithmetic and copies of growing slices

Code that grows a buffer of items (`std.ArrayList`'s `ensureTotalCapacityPrecise` and its
`growCapacity`) multiplies an item count by the item size with a checked `*`, grows a capacity
with a saturating `+|`, forms the pointer to item `0` of a buffer that may have no bytes, and
copies no items with `@memcpy` when the old buffer is empty. The checked `*` is the engine's
`Auto.mul_step` (`AutoRules.lean`); three rules for `fsym` here, for every width, item size and
pointer:

* `addSat_false`: the value of an unsigned `+|` (an `fsym_arith` equation).
* `ptrProject_elemOf_zero`: the pointer to item `0` is the pointer itself; formed for any pointer
  (MM-3), so it needs no ownership.
* `memcpyPartOf`: `@memcpy` from owned bytes into a part of other owned bytes.
* `memcpy_zero`: `@memcpy` of no items does nothing, whatever the pointers are.

Proof-only: not reachable from `ZigLean.lean`.
-/

namespace Zig

open FAssn

/-- Unsigned `+|`, as of the values. -/
@[fsym_arith] theorem addSat_false {w : Nat} (a b : BitVec w) :
    (Zig.addSat false a b).toNat = Min.min (a.toNat + b.toNat) (2 ^ w - 1) := by
  unfold Zig.addSat Zig.clamp Zig.val
  simp only [Bool.false_eq_true, ↓reduceIte, Zig.intLo_unsigned, Zig.intHi_unsigned]
  rw [BitVec.toNat_ofInt]
  have ha := a.isLt; have hb := b.isLt
  have h0 : (0 : Nat) < 2 ^ w := Nat.two_pow_pos w
  have e : ((2 : Int) ^ w) = ((2 ^ w : Nat) : Int) := by push_cast; rfl
  rw [e]
  generalize 2 ^ w = N at *
  have hm : Max.max 0 (Min.min ((N : Int) - 1) (↑a.toNat + ↑b.toNat)) =
      ((Min.min (a.toNat + b.toNat) (N - 1) : Nat) : Int) := by omega
  rw [hm, Int.emod_eq_of_lt (by omega) (by omega)]
  simp

/-- **`@memcpy`** of `n` items of `sz` bytes from owned bytes of any kind into a part of separately
owned bytes `bd` at `q`, not of a `const` global (a slice of a local buffer): the model's checks pass
(equal counts; no overlap, by separation; both alignments from the addresses). -/
@[fsym] theorem memcpyPartOf {q d s : Ptr} {A S A' S' : Nat} {K K' : BlockKind} {sz da sa w : Nat}
    {bd bsrc : Array Byte} {n m : BitVec w} (hdb : d.block = q.block) (hdo : q.off ≤ d.off)
    (hm : n.toNat = m.toNat) (hnd : (d.off - q.off).toNat + n.toNat * sz ≤ bd.size)
    (hns : n.toNat * sz ≤ bsrc.size) (hda : (A + d.off.toNat) % da = 0)
    (hsa : (A' + s.off.toNat) % sa = 0) (hK : K ≠ .constGlobal) :
    FTotalTriple (up (bytesAt q A S K bd) ⋆ up (bytesAt s A' S' K' bsrc))
      (Zig.memcpyOf sz da sa d s n m)
      (fun _ => up (bytesAt q A S K
          (writeBytes bd (d.off - q.off).toNat (bsrc.extract 0 (n.toNat * sz)))) ⋆
        up (bytesAt s A' S' K' bsrc)) := by
  obtain rfl : n = m := BitVec.eq_of_toNat_eq hm
  refine FTotalTriple.of_cases fun r hp => ?_
  have hq0 : 0 ≤ q.off := by
    obtain ⟨-, -, -, -, ⟨-, -, h0, -⟩, -⟩ := (sep_up hp).1
    exact h0
  have hov : d.overlaps s (n.toNat * sz) = false := by
    obtain ⟨h₁, h₂, hd, -, ⟨b, hb, h0, hl⟩, ⟨b', hb', h0', hl'⟩⟩ := (sep_up hp).1
    unfold Ptr.overlaps
    rw [Bool.eq_false_iff]
    simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hdb.trans hb, hb',
      Option.some.injEq]
    rintro ⟨⟨⟨hn, rfl⟩, h1⟩, h2⟩
    obtain ⟨x, hx1, hx2⟩ : ∃ x, (d.off.toNat ≤ x ∧ x < d.off.toNat + n.toNat * sz) ∧
        (s.off.toNat ≤ x ∧ x < s.off.toNat + n.toNat * sz) :=
      ⟨Nat.max d.off.toNat s.off.toNat, by simp only [Nat.max_def]; split <;> omega,
        by simp only [Nat.max_def]; split <;> omega⟩
    have e1 := hl (b, x)
    have e2 := hl' (b, x)
    rw [if_pos ⟨rfl, by omega, by omega⟩] at e1
    rw [if_pos ⟨rfl, hx2.1, by omega⟩] at e2
    rcases hd (b, x) with e | e
    · rw [e] at e1; cases e1
    · rw [e] at e2; cases e2
  have ec : Zig.memcpyOf sz da sa d s n n = Zig.memmoveOf sz da sa d s n := by
    unfold Zig.memcpyOf; simp [hov]
  have hd : q.add ((d.off - q.off).toNat : Nat) = d := by
    obtain ⟨db, dof⟩ := d
    obtain ⟨qb, qo⟩ := q
    simp only [Ptr.add, Ptr.mk.injEq] at hdb hdo ⊢
    exact ⟨hdb.symm, by omega⟩
  have t := FTotalTriple.memmoveOf_bytesAt (d := q) (s := s) (k := (d.off - q.off).toNat) (j := 0) (A := A)
    (S := S) (K := K) (A' := A') (S' := S') (K' := K') (bd := bd) (bsrc := bsrc) (sz := sz)
    (da := da) (sa := sa) (n := n) hnd (by omega)
    (by rw [show A + q.off.toNat + (d.off - q.off).toNat = A + d.off.toNat by omega]; exact hda)
    (by rw [Nat.add_zero]; exact hsa) hK
  simp only [hd, Int.natCast_zero, Ptr.add_zero, Nat.zero_add] at t
  exact ⟨_, _, ec ▸ t, hp, fun _ _ h => h⟩

/-- `@memcpy` of no items, the counts `usize`s of any width (`memcpyOf`): nothing. -/
@[fsym] theorem memcpyOf_zero {P : FAssn} {sz da sa w : Nat} {d s : Ptr} {n m : BitVec w}
    (hn : n.toNat = 0) (hm : m.toNat = 0) :
    FTotalTriple P (Zig.memcpyOf sz da sa d s n m) (fun _ => P) := by
  have e : Zig.memcpyOf sz da sa d s n m = pure () := by
    have : n = m := BitVec.eq_of_toNat_eq (by omega)
    subst this
    simp [Zig.memcpyOf, Zig.memmoveOf, Ptr.overlaps, hn]
  rw [e]; exact FTotalTriple.ret (Q := fun _ => P) ()

/-- `memcpyOf_zero` at 64 bits (`Zig.memcpy`). -/
@[fsym] theorem memcpy_zero {P : FAssn} {sz da sa : Nat} {d s : Ptr} {n m : BitVec 64}
    (hn : n.toNat = 0) (hm : m.toNat = 0) : FTotalTriple P (Zig.memcpy sz da sa d s n m) (fun _ => P) :=
  memcpyOf_zero hn hm

/-- The pointer to item `0`, the index a `usize` of any width: the pointer itself (formed for
any pointer, MM-3). -/
@[fsym] theorem ptrProject_elemOf_zero {P : FAssn} {p : Ptr} {s w : Nat} {i : BitVec w}
    (hi : i.toNat = 0) : FTotalTriple P (ptrProject p (·.elemOf s i)) (fun q => ⟪q = p⟫ ⋆ P) := by
  have e : (fun x : Ptr => x.elemOf s i) = fun x => x := by
    funext x; simp [Ptr.elemOf, hi, Ptr.add]
  rw [e]
  exact FTotalTriple.of_read fun m _ _ _ _ _ => ptrProject_id p m

/-- `ptrProject_elemOf_zero` at 64 bits (`Ptr.elem`). Not `@[fsym]`: the any-width rule matches a
64-bit item pointer (`AutoRules`, the pointer rules). -/
theorem ptrProject_elem_zero {P : FAssn} {p : Ptr} {s : Nat} {i : BitVec 64} (hi : i.toNat = 0) :
    FTotalTriple P (ptrProject p (·.elem s i)) (fun q => ⟪q = p⟫ ⋆ P) :=
  ptrProject_elemOf_zero hi

end Zig
