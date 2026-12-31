import Upto.Gen
import ZigLean.Sep.Fsym.AutoAll

/-!
# What `upto.zig`'s functions promise

The input of `air2lean-invgen` for the loops that count (`Upto/Inv.lean`, `--contract`): the contracts of the three
functions that the loops call, and the statements of the functions that run the loops. The laws of the statements'
relations are pure lemmas (`@[fsym]`): no iteration, and one more. `Proof.lean` proves the statements of the first three
functions by the generated invariants.
-/

namespace Upto
open Zig Zig.FAssn

/-! ## The calls -/

/-- A step of the state from `c` to `c'` with the item `x`. (A walk does not see its equation.) -/
@[irreducible] def Next (c x c' : BitVec 32) : Prop := c' = c * 5 + x

@[fsym] theorem Next.mk {c x c' : BitVec 32} (h : c' = c * 5 + x) : Next c x c' := by
  unfold Next; exact h

theorem tick_spec (p : Ptr) (c : BitVec 32) :
    FTotalTriple (up (pts p 4 c)) (tick p) (fun _ => FAssn.ex fun c' => ⟪Next c 1 c'⟫ ⋆ up (pts p 4 c')) := by
  fsym [tick]

/-- A step from `c` to `c'` that hits 0 if `b`. -/
@[irreducible] def Try (c : BitVec 32) (b : Bool) (c' : BitVec 32) : Prop := Next c 1 c' ∧ b = (c' == 0)

@[fsym] theorem Try.mk {c c' : BitVec 32} {b : Bool} (h : Next c 1 c') (hb : b = (c' == 0)) : Try c b c' := by
  unfold Try; exact ⟨h, hb⟩

theorem attempt_spec (p : Ptr) (c : BitVec 32) :
    FTotalTriple (up (pts p 4 c)) (attempt p) (fun b => FAssn.ex fun c' => ⟪Try c b c'⟫ ⋆ up (pts p 4 c')) := by
  fsym [attempt]

/-- The sum at `p` is `c`, and `n` of the `k` places at `q` are taken. -/
@[fsym_atom] def Port (p q : Ptr) (c : BitVec 32) (n k : Nat) : FAssn :=
  up (pts p 4 c) ⋆ FAssn.ex fun w : BitVec 32 => ⟪n + w.toNat = k⟫ ⋆ up (pts q 4 w)

theorem send_spec (p q : Ptr) (x c : BitVec 32) (n k : Nat) :
    FTotalTriple (Port p q c n k) (send p q x) (fun
      | true => FAssn.ex fun c' => ⟪n < k ∧ Next c x c'⟫ ⋆ Port p q c' (n + 1) k
      | false => ⟪n = k⟫ ⋆ Port p q c n k) := by
  unfold Port
  fsym [send]

/-! ## The functions with the loops -/

/-- `n` steps lead from `c` to `c'`. -/
inductive Ran (c : BitVec 32) : Nat → BitVec 32 → Prop
  | none : Ran c 0 c
  | more {n c₁ c₂} : Ran c n c₁ → Next c₁ 1 c₂ → Ran c (n + 1) c₂

@[fsym] theorem Ran.zero {c : BitVec 32} {n : Nat} (hn : n = 0) : Ran c n c := hn ▸ .none

@[fsym] theorem Ran.succ {c c₁ c₂ : BitVec 32} {n m : Nat} (h : Ran c n c₁) (hs : Next c₁ 1 c₂) (hm : m = n + 1) :
    Ran c m c₂ := hm ▸ .more h hs

/-- `pump` does `n` steps. -/
def PumpStmt : Prop :=
  ∀ (p : Ptr) (n c : BitVec 32), FTotalTriple (up (pts p 4 c) ⋆ plain) (pump p n)
    (fun _ => FAssn.ex fun c' => ⟪Ran c n.toNat c'⟫ ⋆ up (pts p 4 c') ⋆ plain)

/-- What `seek` answers: a step hit 0 before the cap, or `cap` steps did not. -/
inductive Sought (c : BitVec 32) : Nat → Bool → BitVec 32 → Prop
  | none : Sought c 0 false c
  | more {n c₁ c₂} : Sought c n false c₁ → Try c₁ false c₂ → Sought c (n + 1) false c₂
  | hit {n cap c₁ c₂} : Sought c n false c₁ → n < cap → Try c₁ true c₂ → Sought c cap true c₂

@[fsym] theorem Sought.zero {c : BitVec 32} {n : Nat} (hn : n = 0) : Sought c n false c := hn ▸ .none

@[fsym] theorem Sought.succ {c c₁ c₂ : BitVec 32} {n m : Nat} {b : Bool} (h : Sought c n false c₁) (ht : Try c₁ b c₂)
    (hb : ¬b = true) (hm : m = n + 1) : Sought c m false c₂ := hm ▸ .more h (Bool.eq_false_iff.2 hb ▸ ht)

@[fsym] theorem Sought.found {c c₁ c₂ : BitVec 32} {n cap : Nat} (h : Sought c n false c₁) (ht : Try c₁ true c₂)
    (hn : n < cap) : Sought c cap true c₂ := .hit h hn ht

/-- `seek` answers whether one of its first `cap` steps hit 0. -/
def SeekStmt : Prop :=
  ∀ (p : Ptr) (cap c : BitVec 32), FTotalTriple (up (pts p 4 c) ⋆ plain) (seek p cap)
    (fun b => FAssn.ex fun c' => ⟪Sought c cap.toNat b c'⟫ ⋆ up (pts p 4 c') ⋆ plain)

/-- The items `ys` lead from `c` to `c'`. -/
inductive Sent (c : BitVec 32) : List (BitVec 32) → BitVec 32 → Prop
  | nil : Sent c [] c
  | snoc {ys y c₁ c₂} : Sent c ys c₁ → Next c₁ y c₂ → Sent c (ys ++ [y]) c₂

@[fsym] theorem Sent.none {c : BitVec 32} {ys : List (BitVec 32)} (h : ys.length = 0) : Sent c ys c :=
  List.length_eq_zero_iff.1 h ▸ .nil

@[fsym] theorem Sent.next {c c₁ c₂ : BitVec 32} {ys : List (BitVec 32)} {i j : Nat} (h : Sent c (ys.take i) c₁)
    (hi : i < ys.length) (hs : Next c₁ ys[i] c₂) (hj : j = i + 1) : Sent c (ys.take j) c₂ := by
  rw [hj, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  exact .snoc h hs

attribute [fsym_arith] List.take_take List.length_take

/-- `sendAll` sends the items that there is room for, and returns their number. -/
def SendAllStmt : Prop :=
  ∀ (p q : Ptr) (items : Slice) (ys : List (BitVec 32)) (c : BitVec 32) (k : Nat), items.len.toNat = ys.length →
    FTotalTriple (Port p q c 0 k ⋆ up (arr items.ptr ys) ⋆ plain) (sendAll p q items) (fun r => FAssn.ex fun c' =>
      ⟪r.toNat = min ys.length k ∧ Sent c (ys.take r.toNat) c'⟫ ⋆ Port p q c' r.toNat k ⋆
        up (arr items.ptr ys) ⋆ plain)

/-! ## The functions outside the family

Not proved. The generator must say why it finds no invariant from each statement. -/

/-- True, but the count starts at 1. -/
def PumpFromStmt : Prop :=
  ∀ (p : Ptr) (n c : BitVec 32), FTotalTriple (up (pts p 4 c) ⋆ plain) (pumpFrom p n)
    (fun _ => FAssn.ex fun c' => ⟪Ran c (n.toNat - 1) c'⟫ ⋆ up (pts p 4 c') ⋆ plain)

/-- True, but the last step is not the loop's. -/
def PumpThenStmt : Prop :=
  ∀ (p : Ptr) (n c : BitVec 32), FTotalTriple (up (pts p 4 c) ⋆ plain) (pumpThen p n)
    (fun _ => FAssn.ex fun c' => ⟪Ran c (n.toNat + 1) c'⟫ ⋆ up (pts p 4 c') ⋆ plain)

/-- True, but it does not say what the state is after some of the iterations. -/
def PumpAnyStmt : Prop :=
  ∀ (p : Ptr) (n c : BitVec 32), FTotalTriple (up (pts p 4 c) ⋆ plain) (pumpAny p n)
    (fun _ => FAssn.ex fun c' : BitVec 32 => up (pts p 4 c') ⋆ plain)

/-- False: the loop does one step less. -/
def PumpMoreStmt : Prop :=
  ∀ (p : Ptr) (n c : BitVec 32), FTotalTriple (up (pts p 4 c) ⋆ plain) (pumpMore p n)
    (fun _ => FAssn.ex fun c' => ⟪Ran c (n.toNat + 1) c'⟫ ⋆ up (pts p 4 c') ⋆ plain)

end Upto
