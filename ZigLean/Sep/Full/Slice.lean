import ZigLean.Sep.Full.AutoRules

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
* `memcpy_zero`: `@memcpy` of no items does nothing, whatever the pointers are.

Proof-only: not reachable from `ZigLean.lean`.
-/

namespace Zig.Full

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

end Zig.Full
