import ZigLean.Sep.Mem.Arr
import ZigLean.Sep.Fsym.AutoRules

/-!
# The items that a loop offers to a call, part by part (the offer family, P09)

A loop that offers the rest `xs[i..]` of a slice to a call and advances `i` by the number of items
that the call took (`while (i < xs.len) i += try f(xs[i..])`) reads the slice at a moving place. The
call's contract owns only the rest; the loop owns the whole.

`offered R sz p xs` is the whole: the items `xs` at `p`, `sz` bytes each, owned as `R p xs` (bytes
of a block, `up (bytesAt p A S K …)`, or an array, `up (arr p xs)`). It is one atom for `fsym`,
which cuts it where a call needs a part (`offered_bytes_split`, `offered_arr_split`) and joins the
parts at the end of the iteration (`offered_join`). What the cuts need of `R` is the class `Cuts`;
an item type has it by its layout (`ItemLayout`).

`AtMost r k` is the bound that such a contract states of its result `r`: a count of at most `k`
items, or an error.

`air2lean-invgen` states the invariant of the family with these definitions
(`docs/invariant-synthesis.md`).
-/

namespace Zig

open FAssn

/-- The items `xs` at `p`, `sz` bytes each, owned as `R p xs`: a slice that a loop offers in parts. -/
@[fsym_atom] def offered {α : Type} (R : Ptr → List α → FAssn) (_sz : Nat) (p : Ptr) (xs : List α) :
    FAssn := R p xs

/-- The ownership `R` of items of `sz` bytes can be cut at an item and joined again, and a pointer to
an item of it, or one past the last, can be formed. -/
class Cuts {α : Type} (R : Ptr → List α → FAssn) (sz : Nat) : Prop where
  split : ∀ {p : Ptr} {xs : List α} {k : Nat}, k ≤ xs.length →
    EUpd (R p xs) (R p (xs.take k) ⋆ R (p.add (sz * k : Nat)) (xs.drop k))
  join : ∀ {p : Ptr} {xs ys : List α},
    EUpd (R p xs ⋆ R (p.add (sz * xs.length : Nat)) ys) (R p (xs ++ ys))
  proj : ∀ {p : Ptr} {xs : List α} {w : Nat} {i : BitVec w}, i.toNat ≤ xs.length →
    FTotalTriple (R p xs) (Zig.ptrProject p (·.elemOf sz i)) (fun r => ⟪r = p.elemOf sz i⟫ ⋆ R p xs)
  facts : ∀ {p : Ptr} {xs : List α}, Auto.AtomFacts (R p xs) ((∃ b, p.block = some b) ∧ 0 ≤ p.off)

/-- The bytes of a block, each the byte `f x` of an item. -/
instance {α : Type} (A S : Nat) (K : BlockKind) (f : α → Byte) :
    Cuts (fun q ys => up (bytesAt q A S K (ys.map f).toArray)) 1 where
  split {p xs k} hk := EUpd.of_imp fun r h => by
    have := up_sep ⟨bytesAt_split h.1 (k := k) (by simpa using hk), h.2⟩
    simpa [List.map_take, List.map_drop, List.extract_eq_take_drop, List.take_of_length_le] using this
  join {p xs ys} := EUpd.of_imp fun r h => by
    have := (sep_up h : up _ r)
    refine ⟨?_, this.2⟩
    have := bytesAt_append (p := p) (xs := (xs.map f).toArray) (ys := (ys.map f).toArray)
      (by simpa using this.1)
    simpa using this
  facts := Auto.facts_bytes
  proj {p xs w i} hi := FTotalTriple.of_read fun m _ _ hh hp _ => by
    have ⟨_, ⟨⟨_, _, _, _, hp'⟩, _⟩, _, hm⟩ := up_fix (SizeFree.bytesAt_ex (φ := fun _ _ _ => True)
      (fun _ _ _ _ _ _ _ => trivial)) hh ⟨⟨A, S, K, trivial, hp.1⟩, hp.2⟩
    show (ptrProject p (·.add ((1 * i.toNat : Nat) : Int))).run m =
      pure (p.add ((1 * i.toNat : Nat) : Int), m)
    by_cases hz : 1 * i.toNat = 0
    · have he : p.add ((1 * i.toNat : Nat) : Int) = p := by rw [hz]; simp
      rw [he]; exact ptrProject_same (fun x => x.add ((1 * i.toNat : Nat) : Int)) he
    exact bytesAt_ptrProject_run hp' hm (by simpa using hi) (by simp; omega)

/-- The layout of the items of an array: `sz` bytes each, some, and the next item is aligned as the
first. An item type of a program registers it by `⟨rfl, by decide, by decide⟩`. -/
class ItemLayout (T : Type) [Enc T] (sz : outParam Nat) : Prop where
  size : Enc.size T = sz
  pos : 0 < sz
  dvd : Enc.align T ∣ sz

instance : ItemLayout (BitVec 8) 1 := ⟨rfl, by decide, by decide⟩
instance : ItemLayout (BitVec 16) 2 := ⟨rfl, by decide, by decide⟩
instance : ItemLayout (BitVec 32) 4 := ⟨rfl, by decide, by decide⟩
instance : ItemLayout (BitVec 64) 8 := ⟨rfl, by decide, by decide⟩
instance : ItemLayout Slice 16 := ⟨rfl, by decide, by decide⟩

/-- An array of typed items. -/
instance {T : Type} [Enc T] {sz : Nat} [h : ItemLayout T sz] :
    Cuts (fun q (ys : List T) => up (arr q ys)) sz := by
  obtain ⟨rfl, hpos, hdvd⟩ := h
  exact {
    split := fun hk => by simpa using EUpd.arr_split hk hdvd
    join := fun {p xs ys} => by simpa using EUpd.arr_join (p := p) (xs := xs) (ys := ys) hpos
    facts := Auto.facts_arr
    proj := fun hi => FTotalTriple.arr_ptrProjectOf rfl hi }

section Rules

variable {α : Type} {R : Ptr → List α → FAssn} {sz : Nat} {p : Ptr} {xs : List α}

theorem Ptr.elem_eq_add (p : Ptr) (sz : Nat) (i : BitVec 64) :
    p.elem sz i = p.add ((sz * i.toNat : Nat) : Int) := by
  simp [Ptr.elem]

/-- **Cut** at item `i`: the items before it, and the rest at its pointer. -/
theorem offered_split [Cuts R sz] {i : BitVec 64} (hi : i.toNat ≤ xs.length) :
    EUpd (offered R sz p xs) (R p (xs.take i.toNat) ⋆ R (p.elem sz i) (xs.drop i.toNat)) := by
  rw [Ptr.elem_eq_add]; exact Cuts.split (R := R) hi

/-- **Join** the items before `i` and the rest. -/
@[fsym_upd] theorem offered_join [Cuts R sz] {i : BitVec 64} (hi : i.toNat ≤ xs.length) :
    EUpd (R p (xs.take i.toNat) ⋆ R (p.elem sz i) (xs.drop i.toNat)) (offered R sz p xs) := by
  rw [Ptr.elem_eq_add]
  have := Cuts.join (R := R) (sz := sz) (p := p) (xs := xs.take i.toNat) (ys := xs.drop i.toNat)
  simpa [Nat.min_eq_left hi, offered] using this

@[fsym_upd] theorem offered_intro : EUpd (R p xs) (offered R sz p xs) := EUpd.of_imp fun _ h => h

@[fsym_facts] theorem facts_offered [Cuts R sz] :
    Auto.AtomFacts (offered R sz p xs) ((∃ b, p.block = some b) ∧ 0 ≤ p.off) := Cuts.facts (R := R) sz

/-- The pointer to an item of the whole, one past the last included. -/
@[fsym] theorem offered_ptrProjectOf {sz' : Nat} [Cuts R sz] {w : Nat} {i : BitVec w} (hsz : sz' = sz)
    (hi : i.toNat ≤ xs.length) :
    FTotalTriple (offered R sz p xs) (Zig.ptrProject p (·.elemOf sz' i))
      (fun r => ⟪r = p.elemOf sz' i⟫ ⋆ offered R sz p xs) := by
  subst hsz; exact Cuts.proj (R := R) hi

end Rules

/-! ## Views: the whole of bytes and of an array (a view names its atoms' head) -/

section Views

variable {α : Type} {f : α → Byte} {A S : Nat} {K : BlockKind} {p : Ptr} {xs : List α}

@[fsym_view] theorem offered_bytes_split {i : BitVec 64} (hi : i.toNat ≤ xs.length) :
    EUpd (offered (fun q ys => up (bytesAt q A S K (ys.map f).toArray)) 1 p xs)
      (up (bytesAt p A S K ((xs.take i.toNat).map f).toArray) ⋆
        up (bytesAt (p.elem 1 i) A S K ((xs.drop i.toNat).map f).toArray)) :=
  offered_split (R := fun q ys => up (bytesAt q A S K (ys.map f).toArray)) hi

@[fsym_view] theorem offered_bytes :
    EUpd (offered (fun q ys => up (bytesAt q A S K (ys.map f).toArray)) 1 p xs)
      (up (bytesAt p A S K (xs.map f).toArray)) := EUpd.of_imp fun _ h => h

@[fsym_view] theorem offered_of_bytes :
    EUpd (up (bytesAt p A S K (xs.map f).toArray))
      (offered (fun q ys => up (bytesAt q A S K (ys.map f).toArray)) 1 p xs) :=
  EUpd.of_imp fun _ h => h

variable {T : Type} [Enc T] {vs : List T}

@[fsym_view] theorem offered_arr_split {sz : Nat} [Cuts (fun q (ys : List T) => up (arr q ys)) sz]
    {i : BitVec 64} (hi : i.toNat ≤ vs.length) :
    EUpd (offered (fun q (ys : List T) => up (arr q ys)) sz p vs)
      (up (arr p (vs.take i.toNat)) ⋆ up (arr (p.elem sz i) (vs.drop i.toNat))) :=
  offered_split (R := fun q (ys : List T) => up (arr q ys)) hi

@[fsym_view] theorem offered_arr {sz : Nat} :
    EUpd (offered (fun q (ys : List T) => up (arr q ys)) sz p vs) (up (arr p vs)) :=
  EUpd.of_imp fun _ h => h

@[fsym_view] theorem offered_of_arr {sz : Nat} :
    EUpd (up (arr p vs)) (offered (fun q (ys : List T) => up (arr q ys)) sz p vs) :=
  EUpd.of_imp fun _ h => h

end Views

attribute [fsym_arith] List.length_drop

/-! ## The bound of the result -/

/-- The result `r` of a call that was offered `k` items: a count of at most `k`, or an error. -/
def AtMost {E : Type} : Except E (BitVec 64) → Nat → Prop
  | .ok n, k => n.toNat ≤ k
  | .error _, _ => True

@[fsym_arith] theorem atMost_ok {E : Type} {n : BitVec 64} {k : Nat} :
    AtMost (.ok n : Except E _) k ↔ n.toNat ≤ k := .rfl

@[fsym] theorem AtMost.error {E : Type} {e : E} {k : Nat} : AtMost (.error e) k := trivial

end Zig
