import Offer.Gen
import ZigLean.Sep.Fsym.AutoAll

/-!
# The contracts of the calls that offer.zig's loops make (P09, the offer family)

Each contract owns the slice that the call is offered, says of its result what it took, and is what
`air2lean-invgen` reads the loops' invariants from (`--contract`). The relations `Fed` and `Spent`
between the state before, the state after, the offered items and the result compose: a call on a
whole of which `i` items are taken, then one on the rest. These laws are pure lemmas (`@[fsym]`),
the only facts about the calls that the loops' walks need.
-/

namespace Offer

open Zig Zig.FAssn

/-- `feed` took the first `n` items: `v'` is `v` plus their sum. (A structure, not a definition: `fsym`
unfolds a definition of the specification, and the laws below are about the relation.) -/
structure Fed (v v' : BitVec 32) (xs : List (BitVec 32)) (n : BitVec 64) : Prop where
  le : n.toNat ≤ xs.length
  sum : v' = (xs.take n.toNat).foldl (· + ·) v

namespace Fed

variable {v v₁ v₂ : BitVec 32} {xs : List (BitVec 32)} {i n j : BitVec 64}

@[fsym] theorem start (h : j.toNat = 0) : Fed v v xs j := ⟨by omega, by simp [h]⟩

@[fsym] theorem next (h₁ : Fed v v₁ xs i) (h₂ : Fed v₁ v₂ (xs.drop i.toNat) n)
    (hj : j.toNat = i.toNat + n.toNat) : Fed v v₂ xs j := by
  obtain ⟨hi, rfl⟩ := h₁
  obtain ⟨hn, rfl⟩ := h₂
  simp at hn
  exact ⟨by omega, by simp [hj, List.take_add, List.foldl_append]⟩

@[fsym] theorem one (h : n.toNat = 1) (hx : 0 < xs.length) : Fed v (addWrap v xs[0]) xs n := by
  cases xs with
  | nil => simp at hx
  | cons y ys => exact ⟨by simp [h], by simp [h, addWrap]⟩

end Fed

/-- All of the items are added: `v'` is `v` plus their sum. -/
structure FedAll (v v' : BitVec 32) (xs : List (BitVec 32)) : Prop where
  sum : v' = xs.foldl (· + ·) v

@[fsym] theorem FedAll.ok {v v' : BitVec 32} {xs : List (BitVec 32)} {n : BitVec 64} (h : Fed v v' xs n)
    (hn : n.toNat = xs.length) : FedAll v v' xs := ⟨by simpa [hn] using h.sum⟩

/-- What `spend` leaves of the quota `l` for the bytes `xs`: `n` bytes less, or nothing, when the bytes
do not fit. -/
inductive Spent (l l' : BitVec 64) (xs : List UInt8) : Except ErrName (BitVec 64) → Prop
  | ok {n : BitVec 64} (le : n.toNat ≤ xs.length) (left : l.toNat = l'.toNat + n.toNat) : Spent l l' xs (.ok n)
  | error {e : ErrName} (none : l'.toNat = 0) (short : l.toNat ≤ xs.length) : Spent l l' xs (.error e)

namespace Spent

variable {l l₁ l₂ : BitVec 64} {xs : List UInt8} {i n j : BitVec 64} {e : ErrName}

attribute [fsym] ok

@[fsym] theorem start (h : j.toNat = 0) : Spent l l xs (.ok j) := .ok (by omega) (by omega)

@[fsym] theorem stops (h : l.toNat = 0) : Spent l l xs (.error e) := .error h (by omega)

@[fsym] theorem next (h₁ : Spent l l₁ xs (.ok i)) (h₂ : Spent l₁ l₂ (xs.drop i.toNat) (.ok n))
    (hj : j.toNat = i.toNat + n.toNat) : Spent l l₂ xs (.ok j) := by
  obtain ⟨hi, h₁⟩ := h₁
  obtain ⟨hn, h₂⟩ := h₂
  simp at hn
  exact .ok (by omega) (by omega)

@[fsym] theorem fails (h₁ : Spent l l₁ xs (.ok i)) (h₂ : Spent l₁ l₂ (xs.drop i.toNat) (.error e)) :
    Spent l l₂ xs (.error e) := by
  obtain ⟨hi, h₁⟩ := h₁
  obtain _ | ⟨h₀, h₂⟩ := h₂
  simp at h₂
  exact .error h₀ (by omega)

end Spent

/-- What the loops over `spend` leave of the quota: a unit less per byte, or nothing when the bytes do
not fit. -/
structure SpentAll (l l' : BitVec 64) (xs : List UInt8) (r : Bool) : Prop where
  all : r = true → l.toNat = l'.toNat + xs.length
  short : r = false → l'.toNat = 0 ∧ l.toNat ≤ xs.length

@[fsym] theorem SpentAll.ok {l l' : BitVec 64} {xs : List UInt8} {n : BitVec 64}
    (h : Spent l l' xs (.ok n)) (hn : n.toNat = xs.length) : SpentAll l l' xs true := by
  cases h; exact ⟨fun _ => by omega, nofun⟩

@[fsym] theorem SpentAll.failed {l l' : BitVec 64} {xs : List UInt8} {e : ErrName}
    (h : Spent l l' xs (.error e)) : SpentAll l l' xs false := by
  cases h; exact ⟨nofun, fun _ => ⟨‹_›, ‹_›⟩⟩

/-- `feed` takes a prefix of the items. Its callers do not learn how long it is. -/
theorem feed_spec (p : Ptr) (s : Slice) (v : BitVec 32) (xs : List (BitVec 32))
    (hs : s.len.toNat = xs.length) :
    FTotalTriple (up (pts p 4 v) ⋆ up (arr s.ptr xs)) (feed p s)
      (fun r => up (arr s.ptr xs) ⋆ FAssn.ex fun v' : BitVec 32 =>
        ⟪Fed v v' xs r ∧ r.toNat ≤ xs.length⟫ ⋆ up (pts p 4 v')) := by
  fsym [feed]

theorem guess_spec (p : Ptr) (s : Slice) (v : BitVec 32) (xs : List (BitVec 32)) :
    FTotalTriple (up (pts p 4 v) ⋆ up (arr s.ptr xs)) (guess p s)
      (fun r => up (arr s.ptr xs) ⋆ FAssn.ex fun v' : BitVec 32 =>
        ⟪r.toNat = v.toNat⟫ ⋆ up (pts p 4 v')) := by
  fsym [guess]

theorem spend_spec (p : Ptr) (s : Slice) (l : BitVec 64) (A S : Nat) (K : BlockKind) (bytes : List UInt8)
    (hs : s.len.toNat = bytes.length) :
    FTotalTriple (up (pts p 8 l) ⋆ up (bytesAt s.ptr A S K (bytes.map wbyte).toArray)) (spend p s)
      (fun r => up (bytesAt s.ptr A S K (bytes.map wbyte).toArray) ⋆ FAssn.ex fun l' : BitVec 64 =>
        ⟪Spent l l' bytes r ∧ AtMost r bytes.length ∧ SomeOf r bytes.length⟫ ⋆ up (pts p 8 l')) := by
  fsym [spend]

/-- `spendVec` offered one slice, held in a cell. -/
theorem spendVec_spec (p q : Ptr) (s : Slice) (l : BitVec 64) (A S : Nat) (K : BlockKind)
    (bytes : List UInt8) (hs : s.len.toNat = bytes.length) :
    FTotalTriple (up (pts p 8 l) ⋆ up (pts q 8 s) ⋆ up (bytesAt s.ptr A S K (bytes.map wbyte).toArray))
      (spendVec p ⟨q, 1⟩)
      (fun r => up (pts q 8 s) ⋆ up (bytesAt s.ptr A S K (bytes.map wbyte).toArray) ⋆
        FAssn.ex fun l' : BitVec 64 =>
          ⟪Spent l l' bytes r ∧ AtMost r bytes.length ∧ SomeOf r bytes.length⟫ ⋆ up (pts p 8 l')) := by
  fsym [spendVec, spend_spec]

end Offer
