import ZigLean.Sep.Full.Arr
import ZigLean.Sep.Full.OwnedBound

/-!
# A content fact about the processed prefix of a region (the prefix family, P09)

A loop that runs an index `i` up over the items of a region and tests the item at `i` (a
sentinel search `while (p[i] != 0) i += 1`, a prefix comparison `while (i < n) { if (a[i] != b[i])
return …; i += 1 }`, a scalar search) keeps a fact about the items below `i`: each satisfies a
test `P` at its index. This module states that fact once, for every item type (any `α`: an
`arr`'s items of any `Enc` type, any width and stride) and every test.

`prefixLen P ws` is the length of the longest prefix of `ws` whose items satisfy `P` at their
index. The fact "the items below `i` satisfy `P`" is then the **arithmetic** fact
`i ≤ prefixLen P ws` (`le_prefixLen_iff`), over an atom that the arithmetic solver reads as an
opaque number (`docs/proof-automation.md`, "The arithmetic solver"). A loop's invariant states it,
its measure is `prefixLen P ws - i` (a search) or `min bound (prefixLen P ws) - i` (a comparison),
and its exit states `i = prefixLen P ws` (the first item that fails `P`) or the bound.

What a walk of such a loop needs is the step: below the prefix's end, the item at `k` satisfies
`P` exactly when the prefix goes on past `k` (`prefixLen_step`). Two conditional rewrites of the
arithmetic solver's normal form state it for every test (`le_prefixLen_of_pass` and
`le_prefixLen_of_fail`, `@[fsym_arith]`, side conditions by its discharger): where the item at `k` is
known to satisfy `P`, `k ≤ prefixLen P ws` is `k < prefixLen P ws`, and where it is known to fail,
`k = prefixLen P ws`. The solver reads the test's outcome off the values of the items, in whatever
form the code computed it: a loaded item compared with a value, or a widened difference of two items
at one index that is not 0 (`memcmp`, `std.mem.eql`: the test `P k x` is "item `k` of the other list
is `x`").

The invariant generator `air2lean-invgen` states the facts of the family
(`docs/invariant-synthesis.md`, "the prefix family"); these lemmas are what the walks that check
them use.
-/

namespace Zig.Full

open FAssn

variable {α : Type}

/-- The length of the longest prefix of `ws` whose items satisfy `P` at their index. -/
def prefixLen (P : Nat → α → Prop) [∀ k x, Decidable (P k x)] : List α → Nat
  | [] => 0
  | x :: xs => if P 0 x then prefixLen (fun k => P (k + 1)) xs + 1 else 0

/-- **The meaning**: the items below `k` satisfy `P` at their index. -/
theorem le_prefixLen_iff {P : Nat → α → Prop} [inst : ∀ k x, Decidable (P k x)] {ws : List α}
    {k : Nat} : k ≤ prefixLen P ws ↔ k ≤ ws.length ∧ ∀ j (h : j < ws.length), j < k → P j ws[j] := by
  induction ws generalizing P inst k with
  | nil =>
    simp only [prefixLen, Nat.le_zero, List.length_nil]
    exact ⟨fun h => ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun h => h.1⟩
  | cons x xs ih =>
    simp only [prefixLen, List.length_cons]
    by_cases hx : P 0 x
    · simp only [hx, ite_true]
      cases k with
      | zero => exact ⟨fun _ => ⟨by omega, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩, fun _ => by omega⟩
      | succ k =>
        rw [Nat.add_le_add_iff_right, ih]
        constructor
        · rintro ⟨hl, h⟩
          refine ⟨by omega, fun j hj hjk => ?_⟩
          cases j with
          | zero => simpa using hx
          | succ j => simpa using h j (by omega) (by omega)
        · rintro ⟨hl, h⟩
          exact ⟨by omega, fun j hj hjk => h (j + 1) (by simp; omega) (by omega)⟩
    · simp only [hx, ite_false, Nat.le_zero]
      constructor
      · rintro rfl; exact ⟨by omega, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
      · rintro ⟨_, h⟩
        cases k with
        | zero => rfl
        | succ k => exact absurd (by simpa using h 0 (by simp) (by omega)) hx

theorem prefixLen_le_length (P : Nat → α → Prop) [∀ k x, Decidable (P k x)] (ws : List α) :
    prefixLen P ws ≤ ws.length :=
  (le_prefixLen_iff.mp (Nat.le_refl _)).1

/-- An item below the prefix's end satisfies `P`. -/
theorem prefixLen_spec {P : Nat → α → Prop} [∀ k x, Decidable (P k x)] {ws : List α} {j : Nat} (h : j < prefixLen P ws) :
    P j (ws[j]'(Nat.lt_of_lt_of_le h (prefixLen_le_length P ws))) :=
  (le_prefixLen_iff.mp (Nat.le_refl _)).2 j _ h

/-- The item at the prefix's end, if there is one, fails `P`. -/
theorem prefixLen_stop {P : Nat → α → Prop} [∀ k x, Decidable (P k x)] {ws : List α} (h : prefixLen P ws < ws.length) :
    ¬ P (prefixLen P ws) ws[prefixLen P ws] := by
  intro hp
  have := (le_prefixLen_iff (k := prefixLen P ws + 1)).mpr ⟨h, fun j hj hjk => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hjk | rfl
    · exact prefixLen_spec hjk
    · exact hp⟩
  omega

/-- The prefix ends inside `ws` exactly when some item fails `P`: for a sentinel search, the
sentinel occurs in `ws`. -/
theorem prefixLen_lt_length_iff {P : Nat → α → Prop} [∀ k x, Decidable (P k x)] {ws : List α} :
    prefixLen P ws < ws.length ↔ ∃ j, ∃ h : j < ws.length, ¬ P j ws[j] := by
  constructor
  · intro h
    exact ⟨_, h, prefixLen_stop h⟩
  · rintro ⟨j, hj, hp⟩
    exact Nat.lt_of_not_le fun hl => hp (((le_prefixLen_iff (k := ws.length)).mp hl).2 j hj hj)

/-- **The step**: below the prefix's end, the item at `k` satisfies `P` exactly when the prefix
goes on past `k`. -/
theorem prefixLen_step {P : Nat → α → Prop} [∀ k x, Decidable (P k x)] {ws : List α} {k : Nat} (hk : k ≤ prefixLen P ws)
    (h : k < ws.length) : P k ws[k] ↔ k < prefixLen P ws := by
  constructor
  · intro hp
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · exact hk
    · exact absurd hp (prefixLen_stop h)
  · exact prefixLen_spec

/-! ## The tests as the walk sees them

The walk of a loop step reads a loaded item `v` as `v = ws[k]` and its test (`v != s`, `v == s`)
as a proposition over `ws[k]` (`not_decide_eq`, `Bool.beq_eq_decide_eq`), or over a value computed
from it (`memcmp`'s difference). These rules rewrite the invariant's fact `k ≤ prefixLen P ws`, not
the test: their side condition is the test's outcome, `P k ws[k]` or its negation, which the
solver's discharger proves from the items' values in whatever form the code computed the test. So
they apply only where the item at `k` was tested: a goal about the next index stays as it is. The
`Decidable` instance is an implicit argument, taken from the fact: the normal form of a test
(`v ≠ 0` as `¬ v.toNat = 0`) keeps the instance of the stated one, not the one that synthesis finds. -/

/-- **The item at `k` passes**: the prefix goes on past `k`. -/
@[fsym_arith] theorem le_prefixLen_of_pass {P : Nat → α → Prop} {inst : ∀ k x, Decidable (P k x)}
    {ws : List α} {k : Nat} (h : k < ws.length) (hp : P k ws[k]) :
    (k ≤ prefixLen P ws) = (k < prefixLen P ws) :=
  propext ⟨fun hk => (prefixLen_step hk h).mp hp, Nat.le_of_lt⟩

/-- **The item at `k` fails**: the prefix ends at `k`. -/
@[fsym_arith] theorem le_prefixLen_of_fail {P : Nat → α → Prop} {inst : ∀ k x, Decidable (P k x)}
    {ws : List α} {k : Nat} (h : k < ws.length) (hp : ¬ P k ws[k]) :
    (k ≤ prefixLen P ws) = (k = prefixLen P ws) :=
  propext ⟨fun hk => Nat.le_antisymm hk (Nat.le_of_not_lt fun hl => hp ((prefixLen_step hk h).mpr hl)),
    Nat.le_of_eq⟩

/-- **Every item passes**: a prefix that reaches the end of the list ends there (the exit at the
bound of a loop over all items). -/
@[fsym_arith] theorem le_prefixLen_of_length_le {P : Nat → α → Prop}
    {inst : ∀ k x, Decidable (P k x)} {ws : List α} {k : Nat} (h : ws.length ≤ k) :
    (k ≤ prefixLen P ws) = (k = prefixLen P ws) :=
  propext ⟨fun hk => Nat.le_antisymm hk (Nat.le_trans (prefixLen_le_length P ws) h), Nat.le_of_eq⟩

/-- **The pair test passes** at an index inside both lists: the common prefix goes on. The side
conditions of the pair rules name the two items (`bs[k] = ws[k]`), not the test `bs[k]? = some ws[k]`:
the discharger does not discharge a rewrite's side condition inside a side condition. -/
@[fsym_arith] theorem le_prefixLen_of_eq {ws bs : List α}
    {inst : ∀ (k : Nat) x, Decidable (bs[k]? = some x)} {k : Nat} (h : k < ws.length)
    (h' : k < bs.length) (hp : bs[k] = ws[k]) :
    (k ≤ prefixLen (fun k v => bs[k]? = some v) ws) =
      (k < prefixLen (fun k v => bs[k]? = some v) ws) :=
  le_prefixLen_of_pass (P := fun k v => bs[k]? = some v) h
    (by rw [List.getElem?_eq_getElem h', hp])

/-- **The pair test fails** at an index inside both lists: the common prefix ends there. -/
@[fsym_arith] theorem le_prefixLen_of_ne {ws bs : List α}
    {inst : ∀ (k : Nat) x, Decidable (bs[k]? = some x)} {k : Nat} (h : k < ws.length)
    (h' : k < bs.length) (hp : bs[k] ≠ ws[k]) :
    (k ≤ prefixLen (fun k v => bs[k]? = some v) ws) =
      (k = prefixLen (fun k v => bs[k]? = some v) ws) :=
  le_prefixLen_of_fail (P := fun k v => bs[k]? = some v) h
    (by rw [List.getElem?_eq_getElem h', Option.some.injEq]; exact hp)

/-- An item by a total index (as a generated exit post names it) inside the list. -/
@[fsym_arith] theorem getD_eq_item {l : List α} {k : Nat} (h : k < l.length) {d : α} :
    l.getD k d = l[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-! ## Owned items fit in the address space -/

/-- **The items of an owned array take at most `2 ^ 63` bytes** (`Holds.owned_length_le`). For
items of non-zero size this bounds the length below `2 ^ 63`, so an index below the length, plus
one, does not wrap a 64-bit `usize`. It says nothing for zero-size items, and it does not bound an
index of a 32-bit `usize` (a walk there needs its own bound). A facts lemma of every array atom:
the walks that use it are the clients of a loop, not one module, so it cannot be `local`. -/
@[fsym_facts] theorem MemFacts.arr_size {T : Type} [Enc T] {p : Ptr} {vs : List T} :
    MemFacts (up (arr p vs)) (Enc.size T * vs.length ≤ 2 ^ 63) := by
  intro m r rF hh hp hs
  obtain ⟨A, S, K, bs, -, hsz, -, hb, -⟩ := hp.1
  obtain ⟨b, hpb, -⟩ := id hb
  obtain ⟨hnd, hown⟩ := ownsList_bytes hpb hb
  have := hh.owned_length_le hs hnd hown
  simp only [locRange, List.length_map, List.length_range] at this
  omega

end Zig.Full
