import ZigLean.Sep.Fsym.AutoAttr

/-!
# What a loop of a labelled `switch` still has to compute (P09)

A loop of a labelled `switch` is a state machine: the selector says what an iteration does. The program's specification
is a function of the state and of the items left, `f k (xs.drop i)`: the tokens still to be counted, whether the rest is
accepted, the number that the rest makes of the value so far. The loop's invariant is that its value has not changed
since the loop's entry.

`Pending f xs r i` says so: `f`, a function of the items left, has the value `r` at the items of `xs` from `i` on. The
state and the values that the iterations move are in `f`. The relation is opaque to the walks, which prove it by the
rules below, one for each way in which an iteration treats the items: it passes one (`Pending.next`), it stays
(`Pending.look`, by what the path knows of the first item left or that there is none), or nothing that the function reads
has changed (`Pending.stay`). Each leaves equations, an unfolding of the specification's function at the state and the
item, which arithmetic decides by the path's tests. At an exit nothing is left to compute: `f` is constant, and a client
reads the relation as an equation (`pending_const`).

A machine that checks its sums needs the value inside an iteration too, for the premise that the sum is no overflow:
`Due f xs r i` is the relation as arithmetic reads it, at the first item left.
-/

namespace Zig

variable {α β : Type} {f g : List α → β} {xs : List α} {r : β} {i j : Nat}

/-- `f` of the items of `xs` from `i` on is `r`. A structure: `fsym` keeps the fact folded. -/
structure Pending (f : List α → β) (xs : List α) (r : β) (i : Nat) : Prop where
  eq : f (xs.drop i) = r

/-- After an inner machine, which has kept what was left at its own entry, `r'`: that is what was left before it. (Tried
last: `r'` is any hypothesis' value.) -/
@[fsym] theorem Pending.after {r' : β} (h : Pending f xs r' i) (hj : j = i) (hr : r' = r)
    (e : g (xs.drop i) = f (xs.drop i)) : Pending g xs r j :=
  ⟨by rw [hj, e, h.eq, hr]⟩

/-- An iteration that changes nothing that the function reads. -/
@[fsym] theorem Pending.stay (h : Pending f xs r i) (hj : j = i) (e : g (xs.drop i) = f (xs.drop i)) :
    Pending g xs r j :=
  ⟨by rw [hj, e, h.eq]⟩

/-- An iteration that passes no item: an equation where none is left, and one at the first item left. (`xs[i]!`: no proof
that there is one is in the equation, whose premises are read before they are proved; arithmetic reads it as `xs[i]`.) -/
@[fsym] theorem Pending.look [Inhabited α] (h : Pending f xs r i) (hj : j = i) (e₀ : xs.length ≤ i → g [] = f [])
    (e : i < xs.length → g (xs[i]! :: xs.drop (i + 1)) = f (xs[i]! :: xs.drop (i + 1))) : Pending g xs r j := by
  refine ⟨?_⟩
  rw [hj, ← h.eq]
  by_cases hi : i < xs.length
  · rw [List.drop_eq_getElem_cons hi, ← getElem!_pos xs i hi]
    exact e hi
  · rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hi)]
    exact e₀ (Nat.le_of_not_lt hi)

/-- An iteration that passes one item. -/
@[fsym] theorem Pending.next [Inhabited α] (h : Pending f xs r i) (hi : i < xs.length) (hj : j = i + 1)
    (e : g (xs.drop (i + 1)) = f (xs[i]! :: xs.drop (i + 1))) : Pending g xs r j :=
  ⟨by rw [getElem!_pos xs i hi, ← List.drop_eq_getElem_cons hi] at e; rw [hj, e, h.eq]⟩

/-- **The entry**: nothing has been computed. -/
@[fsym] theorem Pending.start (hr : r = f (xs.drop i)) : Pending f xs r i := ⟨hr.symm⟩

/-- **The exit**: nothing is left to compute. -/
@[fsym_arith] theorem pending_const {v : β} : Pending (fun _ => v) xs r i = (v = r) :=
  propext ⟨fun h => h.eq, fun h => ⟨h⟩⟩

/-- `Pending f xs r i` at the first item left, if there is one. -/
def Due [Inhabited α] (f : List α → β) (xs : List α) (r : β) (i : Nat) : Prop :=
  i < xs.length → f (xs[i]! :: xs.drop (i + 1)) = r

@[fsym_arith] theorem due_eq [Inhabited α] :
    Due f xs r i = (i < xs.length → f (xs[i]! :: xs.drop (i + 1)) = r) := rfl

@[fsym] theorem Pending.due [Inhabited α] (h : Pending f xs r i) : Due f xs r i := fun hi => by
  rw [getElem!_pos xs i hi, ← List.drop_eq_getElem_cons hi, h.eq]

end Zig
