import Fill.Gen
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Inv.Offer

/-!
# The contracts of the calls that fill.zig's loops make (P09, the fill family)

Each contract owns the part of the buffer that the call is given and returns it with new items: the first `r` are
the ones it stored, with `r` its result, and the others are as they were. It is what `air2lean-invgen` reads the
loops' invariants from (`--contract`). The relation `Drew` between the source before and after, the items before and
after and the result composes: calls that stored `i` items, then one that stores more after them. These laws are pure
lemmas (`@[fsym]`), the only facts about the calls that the loops' walks need.
-/

namespace Fill

open Zig Zig.FAssn

/-- The `n` numbers below `v`, from the greatest on. -/
def down (v n : Nat) : List Nat := (List.range n).map (v - 1 - ·)

theorem down_length (v n : Nat) : (down v n).length = n := by simp [down]

theorem down_add (v i n : Nat) : down v (i + n) = down v i ++ down (v - i) n := by
  simp only [down, List.range_add, List.map_append, List.map_map, List.append_cancel_left_eq]
  exact List.map_congr_left fun k _ => by simp; omega

/-- A source at `v` stored `n` numbers at the start of the items `xs`, which are `ys` then, and is at `v'`. -/
structure Drew {w : Nat} (v v' : BitVec w) (xs ys : List (BitVec w)) (n : BitVec 64) : Prop where
  le : n.toNat ≤ xs.length
  left : v.toNat = v'.toNat + n.toNat
  new : ys.take n.toNat = (down v.toNat n.toNat).map (BitVec.ofNat w)
  old : ys.drop n.toNat = xs.drop n.toNat

/-- A call with room for `k` items that stored none found the source empty. -/
def Dry {w : Nat} (v' : BitVec w) (n : BitVec 64) (k : Nat) : Prop := 0 < n.toNat ∨ k = 0 ∨ v'.toNat = 0

@[fsym_arith] theorem dry_iff {w : Nat} {v' : BitVec w} {n : BitVec 64} {k : Nat} :
    Dry v' n k ↔ (0 < n.toNat ∨ k = 0 ∨ v'.toNat = 0) := .rfl

namespace Drew

variable {w : Nat} {v v₁ v₂ : BitVec w} {xs ys zs : List (BitVec w)} {i n j : BitVec 64}

@[fsym] theorem start (h : j.toNat = 0) : Drew v v xs xs j := ⟨by omega, by omega, by simp [h, down], rfl⟩

@[fsym] theorem next (h₁ : Drew v v₁ xs ys i) (h₂ : Drew v₁ v₂ (ys.drop i.toNat) zs n) (hj : j.toNat = i.toNat + n.toNat) :
    Drew v v₂ xs (ys.take i.toNat ++ zs) j := by
  obtain ⟨hi, l₁, n₁, o₁⟩ := h₁
  obtain ⟨hn, l₂, n₂, o₂⟩ := h₂
  rw [o₁] at hn o₂
  rw [List.length_drop] at hn
  have hd : (ys.take i.toNat).length = i.toNat := by rw [n₁]; simp [down_length]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [hj, List.take_append, List.take_of_length_le (by omega), hd, Nat.add_sub_cancel_left, n₁, n₂, down_add, List.map_append,
      show v.toNat - i.toNat = v₁.toNat by omega]
  · rw [hj, ← List.drop_drop, List.drop_left' hd, o₂, List.drop_drop]

/-- One number. -/
@[fsym] theorem one (hv : v.toNat ≠ 0) (hx : 0 < xs.length) (h : v₁.toNat = v.toNat - 1) (hn : n.toNat = 1) :
    Drew v v₁ xs (xs.set 0 v₁) n := by
  cases xs with
  | nil => simp at hx
  | cons x xs => exact ⟨by simp [hn], by omega, by simp [hn, down, ← h], by simp [hn]⟩

end Drew

/-- `draw` stores the next number, if there is one and room for it. -/
theorem draw_spec (p : Ptr) (s : Slice) (v : BitVec 32) (xs : List (BitVec 32)) (hs : s.len.toNat = xs.length) :
    FTotalTriple (up (pts p 4 v) ⋆ up (arr s.ptr xs)) (draw p s)
      (fun r => FAssn.ex fun v' : BitVec 32 => FAssn.ex fun ys : List (BitVec 32) =>
        ⟪Drew v v' xs ys r ∧ r.toNat ≤ xs.length ∧ ys.length = xs.length ∧ Dry v' r xs.length⟫ ⋆
          up (pts p 4 v') ⋆ up (arr s.ptr ys)) := by
  fsym [draw]

/-- What `receive` made of its source and its buffer: `n` numbers stored, or an error, after fewer than the buffer has
room for, of a source that is empty. -/
inductive Received (v v' : BitVec 8) (xs ys : List (BitVec 8)) : Except ErrName (BitVec 64) → Prop
  | ok {n : BitVec 64} (drew : Drew v v' xs ys n) : Received v v' xs ys (.ok n)
  | error {i : BitVec 64} (drew : Drew v v' xs ys i) (dry : v'.toNat = 0) : Received v v' xs ys (.error "Broken")

namespace Received

variable {v v₁ v₂ : BitVec 8} {xs ys zs : List (BitVec 8)} {i n j : BitVec 64} {e : ErrName}

attribute [fsym] ok

@[fsym] theorem start (h : j.toNat = 0) : Received v v xs xs (.ok j) := .ok (.start h)

@[fsym] theorem broken (h : v.toNat = 0) : Received v v xs xs (.error "Broken") := .error (i := 0) (.start rfl) h

@[fsym] theorem next (h₁ : Received v v₁ xs ys (.ok i)) (h₂ : Received v₁ v₂ (ys.drop i.toNat) zs (.ok n))
    (hj : j.toNat = i.toNat + n.toNat) : Received v v₂ xs (ys.take i.toNat ++ zs) (.ok j) := by
  obtain ⟨h₁⟩ := h₁
  obtain ⟨h₂⟩ := h₂
  exact .ok (h₁.next h₂ hj)

@[fsym] theorem fails (hx : xs.length < 2 ^ 64) (h₁ : Received v v₁ xs ys (.ok i))
    (h₂ : Received v₁ v₂ (ys.drop i.toNat) zs (.error e)) : Received v v₂ xs (ys.take i.toNat ++ zs) (.error e) := by
  obtain ⟨h₁⟩ := h₁
  obtain _ | @⟨n, h₂, hd⟩ := h₂
  have := h₁.le
  have := h₂.le
  have := congrArg List.length h₁.old
  simp only [List.length_drop] at *
  exact .error (h₁.next h₂ (j := BitVec.ofNat 64 (i.toNat + n.toNat)) (by simp; omega)) hd

end Received

/-- `receive` stores the next number if there is room for it, or fails at an empty source. -/
theorem receive_spec (p : Ptr) (s : Slice) (v : BitVec 8) (xs : List (BitVec 8)) (hs : s.len.toNat = xs.length) :
    FTotalTriple (up (pts p 1 v) ⋆ up (arr s.ptr xs)) (receive p s)
      (fun r => FAssn.ex fun v' : BitVec 8 => FAssn.ex fun ys : List (BitVec 8) =>
        ⟪Received v v' xs ys r ∧ AtMost r xs.length ∧ SomeOf r xs.length ∧ ys.length = xs.length⟫ ⋆ up (pts p 1 v') ⋆ up (arr s.ptr ys)) := by
  fsym [receive]

/-- `scribble` stores at most as many items as it says; how many the buffer has afterwards is not said. -/
theorem scribble_spec (p : Ptr) (s : Slice) (v : BitVec 32) (xs : List (BitVec 32)) (hs : s.len.toNat = xs.length) :
    FTotalTriple (up (pts p 4 v) ⋆ up (arr s.ptr xs)) (scribble p s)
      (fun r => FAssn.ex fun v' : BitVec 32 => FAssn.ex fun ys : List (BitVec 32) =>
        ⟪r.toNat ≤ xs.length⟫ ⋆ up (pts p 4 v') ⋆ up (arr s.ptr ys)) := by
  fsym [scribble, draw_spec]

end Fill
