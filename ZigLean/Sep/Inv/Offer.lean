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
parts at the end of the iteration (`offered_bytes_join`, `offered_arr_join`). An item type has the rules of
an array by its layout (`ItemLayout`). Another ownership of items has its own cut, join and pointer rule.

`AtMost r k` is the bound that such a contract states of its result `r`: a count of at most `k`
items, or an error. `SomeOf r k` is its progress: a count that is not 0 if there are items, or an error. With it
the loop ends (its measure is the number of items left).

`air2lean-invgen` states the invariant of the family with these definitions
(`docs/invariant-synthesis.md`).
-/

namespace Zig

open FAssn

/-- The items `xs` at `p`, `sz` bytes each, owned as `R p xs`: a slice that a loop offers in parts. -/
@[fsym_atom] def offered {α : Type} (R : Ptr → List α → FAssn) (_sz : Nat) (p : Ptr) (xs : List α) :
    FAssn := R p xs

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

theorem Ptr.elem_eq_add (p : Ptr) (sz : Nat) (i : BitVec 64) :
    p.elem sz i = p.add ((sz * i.toNat : Nat) : Int) := by
  simp [Ptr.elem]

/-! ## A block of bytes, each the byte `f x` of an item -/

section Bytes

variable {α : Type} {f : α → Byte} {A S : Nat} {K : BlockKind} {p : Ptr} {xs : List α} {i : BitVec 64}

/-- **Cut** at item `i`: the items before it, and the rest at its pointer. -/
@[fsym_view] theorem offered_bytes_split (hi : i.toNat ≤ xs.length) :
    EUpd (offered (fun q ys => up (bytesAt q A S K (ys.map f).toArray)) 1 p xs)
      (up (bytesAt p A S K ((xs.take i.toNat).map f).toArray) ⋆
        up (bytesAt (p.elem 1 i) A S K ((xs.drop i.toNat).map f).toArray)) := by
  rw [Ptr.elem_eq_add]
  refine EUpd.of_imp fun r h => ?_
  have := up_sep ⟨bytesAt_split h.1 (k := i.toNat) (by simpa using hi), h.2⟩
  simpa [List.map_take, List.map_drop, List.extract_eq_take_drop, List.take_of_length_le] using this

/-- **Join** of the items before `i` and the rest. -/
@[fsym_upd] theorem offered_bytes_join (hi : i.toNat ≤ xs.length) :
    EUpd (up (bytesAt p A S K ((xs.take i.toNat).map f).toArray) ⋆
        up (bytesAt (p.elem 1 i) A S K ((xs.drop i.toNat).map f).toArray))
      (offered (fun q ys => up (bytesAt q A S K (ys.map f).toArray)) 1 p xs) := by
  rw [Ptr.elem_eq_add]
  refine EUpd.of_imp fun r h => ?_
  have h := (sep_up h : up _ r)
  refine ⟨?_, h.2⟩
  have := bytesAt_append (p := p) (xs := ((xs.take i.toNat).map f).toArray)
    (ys := ((xs.drop i.toNat).map f).toArray) (by simpa [Nat.min_eq_left hi] using h.1)
  simpa [← List.map_append] using this

@[fsym_view] theorem offered_bytes :
    EUpd (offered (fun q ys => up (bytesAt q A S K (ys.map f).toArray)) 1 p xs)
      (up (bytesAt p A S K (xs.map f).toArray)) := EUpd.of_imp fun _ h => h

@[fsym_view, fsym_upd] theorem offered_of_bytes :
    EUpd (up (bytesAt p A S K (xs.map f).toArray))
      (offered (fun q ys => up (bytesAt q A S K (ys.map f).toArray)) 1 p xs) :=
  EUpd.of_imp fun _ h => h

@[fsym_facts] theorem facts_offered_bytes :
    Auto.AtomFacts (offered (fun q ys => up (bytesAt q A S K (ys.map f).toArray)) 1 p xs)
      ((∃ b, p.block = some b) ∧ 0 ≤ p.off) := Auto.facts_bytes

/-- The pointer to an item of the whole, one past the last included. -/
@[fsym] theorem offered_bytes_ptrProjectOf {w : Nat} {i : BitVec w} (hi : i.toNat ≤ xs.length) :
    FTotalTriple (offered (fun q ys => up (bytesAt q A S K (ys.map f).toArray)) 1 p xs)
      (Zig.ptrProject p (·.elemOf 1 i))
      (fun r => ⟪r = p.elemOf 1 i⟫ ⋆ offered (fun q ys => up (bytesAt q A S K (ys.map f).toArray)) 1 p xs) :=
  FTotalTriple.of_read fun m _ _ hh hp _ => by
    have ⟨_, ⟨⟨_, _, _, _, hp'⟩, _⟩, _, hm⟩ := up_fix (SizeFree.bytesAt_ex (φ := fun _ _ _ => True)
      (fun _ _ _ _ _ _ _ => trivial)) hh ⟨⟨A, S, K, trivial, hp.1⟩, hp.2⟩
    show (ptrProject p (·.add ((1 * i.toNat : Nat) : Int))).run m =
      pure (p.add ((1 * i.toNat : Nat) : Int), m)
    by_cases hz : 1 * i.toNat = 0
    · have he : p.add ((1 * i.toNat : Nat) : Int) = p := by rw [hz]; simp
      rw [he]; exact ptrProject_same (fun x => x.add ((1 * i.toNat : Nat) : Int)) he
    exact bytesAt_ptrProject_run hp' hm (by simpa using hi) (by simp; omega)

end Bytes

/-! ## An array of typed items -/

section Arr

variable {T : Type} [Enc T] {sz : Nat} {p : Ptr} {xs : List T} {i : BitVec 64}

/-- **Cut** at item `i`: the items before it, and the rest at its pointer. -/
@[fsym_view] theorem offered_arr_split [h : ItemLayout T sz] (hi : i.toNat ≤ xs.length) :
    EUpd (offered (fun q (ys : List T) => up (arr q ys)) sz p xs)
      (up (arr p (xs.take i.toNat)) ⋆ up (arr (p.elem sz i) (xs.drop i.toNat))) := by
  obtain ⟨rfl, -, hdvd⟩ := h
  rw [Ptr.elem_eq_add]
  simpa [offered] using EUpd.arr_split hi hdvd

/-- **Join** of the items before `i` and the rest. -/
@[fsym_upd] theorem offered_arr_join [h : ItemLayout T sz] (hi : i.toNat ≤ xs.length) :
    EUpd (up (arr p (xs.take i.toNat)) ⋆ up (arr (p.elem sz i) (xs.drop i.toNat)))
      (offered (fun q (ys : List T) => up (arr q ys)) sz p xs) := by
  obtain ⟨rfl, hpos, -⟩ := h
  rw [Ptr.elem_eq_add]
  simpa [Nat.min_eq_left hi, offered] using
    EUpd.arr_join (p := p) (xs := xs.take i.toNat) (ys := xs.drop i.toNat) hpos

@[fsym_view] theorem offered_arr :
    EUpd (offered (fun q (ys : List T) => up (arr q ys)) sz p xs) (up (arr p xs)) :=
  EUpd.of_imp fun _ h => h

@[fsym_view, fsym_upd] theorem offered_of_arr :
    EUpd (up (arr p xs)) (offered (fun q (ys : List T) => up (arr q ys)) sz p xs) :=
  EUpd.of_imp fun _ h => h

@[fsym_facts] theorem facts_offered_arr :
    Auto.AtomFacts (offered (fun q (ys : List T) => up (arr q ys)) sz p xs)
      ((∃ b, p.block = some b) ∧ 0 ≤ p.off) := fun _ ⟨⟨_, _, _, _, _, _, _, hb, _⟩, hr⟩ =>
  Auto.facts_bytes _ ⟨hb, hr⟩

/-- The pointer to an item of the whole, one past the last included. -/
@[fsym] theorem offered_arr_ptrProjectOf [h : ItemLayout T sz] {w : Nat} {i : BitVec w}
    (hi : i.toNat ≤ xs.length) :
    FTotalTriple (offered (fun q (ys : List T) => up (arr q ys)) sz p xs) (Zig.ptrProject p (·.elemOf sz i))
      (fun r => ⟪r = p.elemOf sz i⟫ ⋆ offered (fun q (ys : List T) => up (arr q ys)) sz p xs) :=
  FTotalTriple.arr_ptrProjectOf h.size.symm hi

end Arr

attribute [fsym_arith] List.length_drop

/-! ## The bounds of the result -/

/-- The result `r` of a call that was offered `k` items: a count of at most `k`, or an error. -/
def AtMost {E : Type} : Except E (BitVec 64) → Nat → Prop
  | .ok n, k => n.toNat ≤ k
  | .error _, _ => True

@[fsym_arith] theorem atMost_ok {E : Type} {n : BitVec 64} {k : Nat} :
    AtMost (.ok n : Except E _) k ↔ n.toNat ≤ k := .rfl

@[fsym] theorem AtMost.error {E : Type} {e : E} {k : Nat} : AtMost (.error e) k := trivial

/-- The result `r` of a call that was offered `k` items: a count of one or more if there are any, or an error. -/
def SomeOf {E : Type} : Except E (BitVec 64) → Nat → Prop
  | .ok n, k => Min.min 1 k ≤ n.toNat
  | .error _, _ => True

@[fsym_arith] theorem someOf_ok {E : Type} {n : BitVec 64} {k : Nat} :
    SomeOf (.ok n : Except E _) k ↔ Min.min 1 k ≤ n.toNat := .rfl

@[fsym] theorem SomeOf.error {E : Type} {e : E} {k : Nat} : SomeOf (.error e) k := trivial

end Zig
