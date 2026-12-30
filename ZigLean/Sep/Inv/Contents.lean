import ZigLean.Sep.Inv.Sift

/-!
# What a program still computes from the contents of a structure (P09)

A program moves items between its input, a structure that holds them, and its output: it pushes events on a heap and pops
them in order, or it pushes items on a stack. Its specification is a function of the **contents** of the structure, as a
list, with what is left of the input and the values computed so far: `f left … c`. The invariant of a loop that moves
the items is that its value has not changed since the loop's entry.

The items are a function `f : Nat → T` of their index, `itemAt T bs` of a region's bytes or `listAt xs` of a list
(`ZigLean/Sep/Inv/Sift.lean`), and the structure holds the first `n`. `Contents R g f n r` says that `g` has the value `r`
at every list that is the contents by `R`: the items themselves, the last one first (`R` is equality: a **stack**), or
these in any order (`R` is `List.Perm`: a **heap**, which has the order `HeapOrder lt` besides).

The walks keep the relation folded and prove it by the rules below: the empty structure, a step that leaves the contents
alone, a push, a pop of the last item, and a pop of the first item of a heap, which is a least one. Each leaves an
equation between the values of the specification's function before and after the step, at the item that is moved and the
rest of the contents, which arithmetic decides by the client's equations of the function (`@[fsym_arith]`). At an exit the
function is constant, and the relation reads as an equation (`contents_const`).
-/

namespace Zig

variable {T β : Type}

/-! ## Contents -/

/-- The first `n` items of `f`, the last one first. -/
def stackOf (f : Nat → T) : Nat → List T
  | 0 => []
  | n + 1 => f n :: stackOf f n

/-- A structure that holds nothing. -/
@[fsym_arith] theorem stackOf_nil {f : Nat → T} {n : Nat} (h : n = 0) : stackOf f n = [] := by subst h; rfl

/-- When two lists are the same contents. -/
class SameContents (R : List T → List T → Prop) : Prop where
  refl : ∀ c, R c c
  trans : ∀ {a b c}, R a b → R b c → R a c
  cons : ∀ {a c c'}, R c c' → R (a :: c) (a :: c')
  nil : ∀ {c}, R c [] → c = []

instance : SameContents (T := T) Eq := ⟨fun _ => rfl, Eq.trans, congrArg _, id⟩

instance : SameContents (T := T) List.Perm := ⟨.refl, .trans, .cons _, List.Perm.eq_nil⟩

/-- `g` is a function of the contents: it has one value at lists that are the same ones. -/
class Respects (R : List T → List T → Prop) (g : List T → β) : Prop where
  eq : ∀ {c c'}, R c c' → g c = g c'

instance {g : List T → β} : Respects Eq g := ⟨congrArg g⟩

instance {R : List T → List T → Prop} {v : β} : Respects R fun _ => v := ⟨fun _ => rfl⟩

/-- `g` of the first `n` items of `f` is `r`, whichever list the contents are by `R`. A structure: `fsym` keeps the fact
folded. -/
structure Contents (R : List T → List T → Prop) (g : List T → β) (f : Nat → T) (n : Nat) (r : β) : Prop where
  eq : ∀ c, R c (stackOf f n) → g c = r

open Classical in
/-- Whether `x` is `y`, as a number. -/
noncomputable def isValue (y x : β) : Nat := if x = y then 1 else 0

/-- Two values of the specification's function are the same. The rules state it for `fsym` in this form: the values are of
any type, and arithmetic relates the arguments of two calls (`xs` from `i.toNat` on, with `i.toNat = j.toNat + 1` known)
in a number. -/
structure SameValue (x y : β) : Prop where
  eq : x = y

@[fsym] theorem SameValue.of_number {x y : β} (h : isValue y x = isValue y y) : SameValue x y := by
  refine ⟨Classical.byContradiction fun hn => ?_⟩
  rw [isValue, isValue, ite_eq_right hn, ite_eq_left rfl] at h; exact absurd h (by decide)

@[fsym] theorem SameValue.of_eq {x y : β} (h : x = y) : SameValue x y := ⟨h⟩

/-- `a` is a least one: no item of `c` is before it. -/
structure Least (lt : T → T → Bool) (a : T) (c : List T) : Prop where
  le : ∀ b ∈ c, lt b a = false

variable {R : List T → List T → Prop} {g g' : List T → β} {f f' f₁ : Nat → T} {lt : T → T → Bool} {n m i : Nat} {r : β}

theorem stackOf_congr (h : ∀ k, k < n → f k = f' k) : stackOf f n = stackOf f' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stackOf, stackOf, h n (Nat.lt_succ_self n), ih fun k hk => h k (Nat.lt_succ_of_lt hk)]

theorem stackOf_perm_range : (stackOf f n).Perm ((List.range n).map f) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [List.range_succ, List.map_append]
    exact (ih.cons _).trans (List.perm_append_singleton _ _).symm

theorem stackOf_perm (h : ((List.range n).map f).Perm ((List.range n).map f')) : (stackOf f n).Perm (stackOf f' n) :=
  stackOf_perm_range.trans (h.trans stackOf_perm_range.symm)

theorem mem_stackOf {a : T} (h : a ∈ stackOf f n) : ∃ i, i < n ∧ f i = a := by
  simpa using stackOf_perm_range.mem_iff.mp h

/-- The first item taken out, and the last one in its place. -/
theorem stackOf_root (h0 : f₁ 0 = f n) (h : ∀ k, k < n → k ≠ 0 → f₁ k = f k) :
    (stackOf f (n + 1)).Perm (f 0 :: stackOf f₁ n) := by
  refine stackOf_perm_range.trans (List.Perm.trans ?_ (stackOf_perm_range.symm.cons _))
  cases n with
  | zero => exact .refl _
  | succ m =>
    have hf : (List.range (m + 1 + 1)).map f = f 0 :: ((List.range m).map (f ∘ Nat.succ) ++ [f (m + 1)]) := by
      rw [List.range_succ, List.map_append, List.range_succ_eq_map]; simp
    have hg : (List.range (m + 1)).map f₁ = f (m + 1) :: (List.range m).map (f ∘ Nat.succ) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, h0]
      congr 1
      exact List.map_congr_left fun i hi => by
        have := List.mem_range.mp hi
        exact h (i + 1) (by omega) (by omega)
    rw [hf, hg]
    exact .cons _ (List.perm_append_singleton _ _)

/-- **The entry**: the structure is empty. -/
@[fsym] theorem Contents.empty [SameContents R] (hn : n = 0) : Contents R g f n (g []) := by
  subst hn; exact ⟨fun _ h => congrArg g (SameContents.nil h)⟩

/-- A step that leaves the contents alone, and the entry of a loop after another one. -/
@[fsym] theorem Contents.stay [SameContents R] [Respects R g'] (h : Contents R g f n r) (hm : m = n)
    (e : SameValue (g' (stackOf f n)) (g (stackOf f n))) : Contents R g' f m r := by
  subst hm; exact ⟨fun c hc => (Respects.eq hc).trans (e.eq.trans (h.eq _ (SameContents.refl _)))⟩

/-- **The exit**: the value does not depend on the contents. -/
@[fsym_arith] theorem contents_const [SameContents R] {v : β} : Contents R (fun _ => v) f n r = (v = r) :=
  propext ⟨fun h => h.eq _ (SameContents.refl _), fun h => ⟨fun _ _ => h⟩⟩

instance : Respects List.Perm (List.isEmpty (α := T)) := ⟨fun h => by
  rw [Bool.eq_iff_iff]; simp [List.isEmpty_iff, ← List.length_eq_zero_iff, h.length_eq]⟩

/-- An exit whose value says whether the structure is empty. (Arithmetic reads an equation of `Bool`s from its left side:
the program's own test of the length is `decide (n = 0)`.) -/
@[fsym_arith] theorem contents_isEmpty [SameContents R] [Respects R (List.isEmpty (α := T))] {v : Bool} :
    Contents R List.isEmpty f n v = (decide (n = 0) = v) := by
  have e : (stackOf f n).isEmpty = decide (n = 0) := by cases n <;> simp [stackOf]
  exact propext ⟨fun h => e.symm.trans (h.eq _ (SameContents.refl _)),
    fun h => ⟨fun c hc => (Respects.eq (g := List.isEmpty) hc).trans (e.trans h)⟩⟩

theorem Contents.push [SameContents R] [Respects R g'] (h : Contents R g f n r) (hf : ∀ k, k < n → f₁ k = f k)
    (hp : R (stackOf f' (n + 1)) (stackOf f₁ (n + 1))) (e : SameValue (g' (f₁ n :: stackOf f n)) (g (stackOf f n))) :
    Contents R g' f' (n + 1) r := by
  refine ⟨fun c hc => ?_⟩
  rw [Respects.eq (g := g') (SameContents.trans hc hp), stackOf, stackOf_congr hf, e.eq]
  exact h.eq _ (SameContents.refl _)

/-- **A pop of the last item.** -/
@[fsym] theorem Contents.pop [SameContents R] [Respects R g'] (h : Contents R g f m r) (hm : m = n + 1)
    (e : SameValue (g (f n :: stackOf f n)) (g' (stackOf f n))) : Contents R g' f n r := by
  subst hm; exact ⟨fun c hc => (Respects.eq hc).trans (e.eq.symm.trans (h.eq _ (SameContents.refl _)))⟩

theorem Contents.pop_root [WeakOrder lt] [Respects List.Perm g'] (h : Contents List.Perm g f (n + 1) r)
    (ho : HeapOrder lt f (n + 1))
    (hu : SiftedDown lt n f₁ i f') (h0 : f₁ 0 = f n) (hf : ∀ k, k < n → k ≠ 0 → f₁ k = f k)
    (e : Least lt (f 0) (stackOf f' n) → SameValue (g (f 0 :: stackOf f' n)) (g' (stackOf f' n))) :
    Contents List.Perm g' f' n r := by
  refine ⟨fun c hc => ?_⟩
  have hp : (f 0 :: stackOf f' n).Perm (stackOf f (n + 1)) :=
    ((stackOf_perm hu.perm).cons _).trans (stackOf_root h0 hf).symm
  rw [Respects.eq (g := g') hc, ← (e ⟨fun b hb => ?_⟩).eq]
  · exact h.eq _ hp
  · obtain ⟨k, hk, rfl⟩ := mem_stackOf (hp.mem_iff.mp (List.mem_cons_of_mem _ hb))
    exact ho.root_le hk

/-- An exit that has read the last item and leaves it. -/
@[fsym] theorem Contents.peek [SameContents R] [Respects R g'] (h : Contents R g f n r) (hn : 0 < n)
    (e : SameValue (g (f (n - 1) :: stackOf f (n - 1))) (g' (f (n - 1) :: stackOf f (n - 1)))) : Contents R g' f n r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact ⟨fun c hc => (Respects.eq hc).trans (e.eq.symm.trans (h.eq _ (SameContents.refl _)))⟩

/-- The first `n` items of a heap without the first one. -/
def belowRoot (f : Nat → T) (n : Nat) : List T := stackOf (fun k => if k = 0 then f (n - 1) else f k) (n - 1)

/-- An exit that has read the first item of a heap, a least one, and leaves it. -/
@[fsym] theorem Contents.peek_root [Respects List.Perm g'] (h : Contents List.Perm g f n r) (ho : HeapOrder lt f n)
    (_ : WeakOrder lt) (hn : 0 < n)
    (e : Least lt (f 0) (belowRoot f n) → SameValue (g (f 0 :: belowRoot f n)) (g' (f 0 :: belowRoot f n))) :
    Contents List.Perm g' f n r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hp : (stackOf f (m + 1)).Perm (f 0 :: belowRoot f (m + 1)) :=
    stackOf_root (ite_eq_left rfl) fun k _ h0 => ite_eq_right h0
  have hl : Least lt (f 0) (belowRoot f (m + 1)) := ⟨fun b hb => by
    obtain ⟨k, hk, rfl⟩ := mem_stackOf (hp.symm.mem_iff.mp (List.mem_cons_of_mem _ hb))
    exact ho.root_le hk⟩
  exact ⟨fun c hc => (Respects.eq (hc.trans hp)).trans ((e hl).eq.symm.trans (h.eq _ hp.symm))⟩

/-- A rule whose conclusion does not name the comparison asks for its order by a premise. -/
@[fsym_arith] theorem weakOrder_eq [h : WeakOrder lt] : WeakOrder lt = True := eq_true h

/-! ## The items of the input -/

/-- The items of `xs` from `i` on: the input left. Arithmetic takes the first one out where the walk knows that there is one
or that there is none. -/
def listFrom (xs : List T) (i : Nat) : List T := xs.drop i

@[fsym_arith] theorem listFrom_zero {xs : List T} : listFrom xs 0 = xs := rfl

@[fsym_arith] theorem listFrom_cons [Inhabited T] {xs : List T} {i : Nat} (h : i < xs.length) :
    listFrom xs i = xs[i]! :: listFrom xs (i + 1) := by
  rw [getElem!_pos xs i h]; exact List.drop_eq_getElem_cons h

@[fsym_arith] theorem listFrom_nil {xs : List T} {i : Nat} (h : xs.length ≤ i) : listFrom xs i = [] :=
  List.drop_eq_nil_of_le h

/-- How many of the indices below `n` are left from `i` on: the iterations left. Arithmetic counts one down where the
function of the specification does. -/
def leftFrom (n i : Nat) : Nat := n - i

@[fsym_arith] theorem leftFrom_zero {n : Nat} : leftFrom n 0 = n := rfl

@[fsym_arith] theorem leftFrom_pred {n i : Nat} : leftFrom n i - 1 = leftFrom n (i + 1) := Nat.sub_sub _ _ _

@[fsym_arith] theorem leftFrom_pos {n i : Nat} : (0 < leftFrom n i) = (i < n) := propext Nat.sub_pos_iff_lt

@[fsym_arith] theorem leftFrom_eq_zero {n i : Nat} : (leftFrom n i = 0) = (n ≤ i) := propext Nat.sub_eq_zero_iff_le

/-! ## The items that a program stores

A program stores an item whole or field by field. What it has stored is read from the bytes: `storedAt T bs i` is item `i`
of `bs`, `itemAt`, for the rules' premises, where arithmetic evaluates it by the stores; `HasStored T bs i` that there is
one. A struct's item is its fields (`RecordItem`, which every struct that the translator registers has). -/

section Stored

/-- There is a value of `U` at byte `o`. -/
def HasField (U : Type) [Enc U] (bs : Array Byte) (o : Nat) : Prop := ∃ v : U, Enc.decodeAt bs o = pure v

open Classical in
/-- The value of `U` at byte `o`; `d` without one. -/
noncomputable def fieldAt {U : Type} [Enc U] (d : U) (bs : Array Byte) (o : Nat) : U :=
  if h : HasField U bs o then h.choose else d

variable {U V : Type} [Enc U] [Enc V] {bs bs' bs₁ : Array Byte} {o o' lo hi : Nat}

theorem HasField.decode {d : U} (h : HasField U bs o) : Enc.decodeAt bs o = pure (fieldAt d bs o) := by
  rw [fieldAt, dite_eq_left h]; exact h.choose_spec

theorem fieldAt_of_decode {d v : U} (h : Enc.decodeAt bs o = pure v) : fieldAt d bs o = v :=
  Except.ok.inj (Option.some.inj ((HasField.decode ⟨v, h⟩).symm.trans h))

theorem decodeAt_write [LawfulEnc U] {v : U} (ho : o' = o) (hfit : o + Enc.size U ≤ bs.size) :
    Enc.decodeAt (writeBytes bs o (Enc.encode v)) o' = pure v := by
  subst ho
  have e := extract_writeBytes bs o' (Enc.encode v) (by rw [LawfulEnc.size_encode]; exact hfit)
  rw [LawfulEnc.size_encode] at e
  rw [Enc.decodeAt, e]; exact LawfulEnc.decode_encode v

theorem decodeAt_write_other [LawfulEnc V] {v : V} (hfit : o + Enc.size V ≤ bs.size) (hin : o' + Enc.size U ≤ bs.size)
    (h : o + Enc.size V ≤ o' ∨ o' + Enc.size U ≤ o) :
    Enc.decodeAt (α := U) (writeBytes bs o (Enc.encode v)) o' = Enc.decodeAt bs o' := by
  have hv := LawfulEnc.size_encode v
  rw [Enc.decodeAt, Enc.decodeAt, extract_writeBytes_disjoint _ _ _ _ _ (by omega) (by omega) (by omega)]

@[fsym_arith] theorem fieldAt_write [LawfulEnc U] {d v : U} (ho : o' = o) (hfit : o + Enc.size U ≤ bs.size) :
    fieldAt d (writeBytes bs o (Enc.encode v)) o' = v := fieldAt_of_decode (decodeAt_write ho hfit)

@[fsym_arith] theorem hasField_write [LawfulEnc U] {v : U} (ho : o' = o) (hfit : o + Enc.size U ≤ bs.size) :
    HasField U (writeBytes bs o (Enc.encode v)) o' = True := eq_true ⟨v, decodeAt_write ho hfit⟩

@[fsym_arith] theorem fieldAt_write_other [LawfulEnc V] {d : U} {v : V} (hfit : o + Enc.size V ≤ bs.size)
    (hin : o' + Enc.size U ≤ bs.size) (h : o + Enc.size V ≤ o' ∨ o' + Enc.size U ≤ o) :
    fieldAt d (writeBytes bs o (Enc.encode v)) o' = fieldAt d bs o' := by
  have e := decodeAt_write_other (v := v) hfit hin h
  by_cases hb : HasField U bs o'
  · obtain ⟨u, hu⟩ := hb; rw [fieldAt_of_decode hu, fieldAt_of_decode (e.trans hu)]
  · rw [fieldAt, fieldAt, dite_eq_right hb, dite_eq_right fun ⟨u, hu⟩ => hb ⟨u, e.symm.trans hu⟩]

@[fsym_arith] theorem hasField_write_other [LawfulEnc V] {v : V} (hfit : o + Enc.size V ≤ bs.size)
    (hin : o' + Enc.size U ≤ bs.size) (h : o + Enc.size V ≤ o' ∨ o' + Enc.size U ≤ o) :
    HasField U (writeBytes bs o (Enc.encode v)) o' = HasField U bs o' := by
  simp only [HasField, decodeAt_write_other hfit hin h]

/-- The fields `ps` are inside `N` bytes. -/
def Enc.Parts.Fits (N : Nat) : {τ : Type} → Enc.Parts τ → Prop
  | _, .last off enc => off + enc.size ≤ N
  | _, .cons off enc rest => off + enc.size ≤ N ∧ rest.Fits N

/-- There is a value of each field of `ps`, from byte `o` on. -/
def Enc.Parts.Held (bs : Array Byte) (o : Nat) : {τ : Type} → Enc.Parts τ → Prop
  | α, .last off enc => @HasField α enc bs (o + off)
  | _, @Enc.Parts.cons α _ off enc rest => @HasField α enc bs (o + off) ∧ rest.Held bs o

/-- The values of the fields `ps`, from byte `o` on. -/
noncomputable def Enc.Parts.valueAt (bs : Array Byte) (o : Nat) : {τ : Type} → Enc.Parts τ → τ → τ
  | _, .last off enc, d => @fieldAt _ enc d bs (o + off)
  | _, .cons off enc rest, d => (@fieldAt _ enc d.1 bs (o + off), rest.valueAt bs o d.2)

section Equations

variable {α τ : Type} {N off : Nat} {enc : Enc α} {rest : Enc.Parts τ}

@[fsym_arith] theorem Enc.Parts.fits_last : (Enc.Parts.last off enc).Fits N = (off + enc.size ≤ N) := rfl

@[fsym_arith] theorem Enc.Parts.fits_cons :
    (Enc.Parts.cons off enc rest).Fits N = (off + enc.size ≤ N ∧ rest.Fits N) := rfl

@[fsym_arith] theorem Enc.Parts.held_last : (Enc.Parts.last off enc).Held bs o = @HasField α enc bs (o + off) := rfl

@[fsym_arith] theorem Enc.Parts.held_cons :
    (Enc.Parts.cons off enc rest).Held bs o = (@HasField α enc bs (o + off) ∧ rest.Held bs o) := rfl

@[fsym_arith] theorem Enc.Parts.valueAt_last {d : α} :
    (Enc.Parts.last off enc).valueAt bs o d = @fieldAt α enc d bs (o + off) := rfl

@[fsym_arith] theorem Enc.Parts.valueAt_cons {d : α × τ} :
    (Enc.Parts.cons off enc rest).valueAt bs o d = (@fieldAt α enc d.1 bs (o + off), rest.valueAt bs o d.2) := rfl

end Equations

theorem Enc.Parts.Held.reads {N : Nat} : ∀ {τ : Type} {ps : Enc.Parts τ} {d : τ}, ps.Fits N → ps.Held bs o →
    ps.Reads (bs.extract o (o + N)) (ps.valueAt bs o d)
  | _, .last _ _, _, hf, h => .last ((Enc.decodeAt_extract rfl hf).trans (HasField.decode h))
  | _, .cons _ _ _, _, hf, h => .cons ((Enc.decodeAt_extract rfl hf.1).trans (HasField.decode h.1)) (h.2.reads hf.2)

theorem Enc.Parts.held_of_decode {N : Nat} {σ : Type} {v : σ} : ∀ {τ : Type} {ps : Enc.Parts τ} {k : τ → Result σ},
    ps.Fits N → ps.decode (bs.extract o (o + N)) k = pure v → ps.Held bs o := by
  have first {α : Type} {x : Result α} {k : α → Result σ} (h : (x >>= k) = pure v) : ∃ a, x = pure a ∧ k a = pure v := by
    match x, h with
    | some (.ok a), h => exact ⟨a, rfl, h⟩
  intro τ ps
  induction ps with
  | last off enc =>
    intro k hf h
    obtain ⟨a, ha, _⟩ := first h
    exact ⟨a, (Enc.decodeAt_extract rfl hf).symm.trans ha⟩
  | cons off enc rest ih =>
    intro k hf h
    obtain ⟨a, ha, h⟩ := first h
    exact ⟨⟨a, (Enc.decodeAt_extract rfl hf.1).symm.trans ha⟩, ih hf.2 h⟩

/-- `T` is stored as the fields `ps` of `mk`'s arguments. -/
class RecordItem (T : Type) [Enc T] {τ : outParam Type} (ps : outParam (Enc.Parts τ)) (mk : outParam (τ → T)) : Prop where
  decode_eq : ∀ bs, (Enc.decode bs : Result T) = ps.decode bs fun t => pure (mk t)

instance {σ τ : Type} {size align : Nat} {toFields : σ → τ} {ofFields : τ → σ} {ps : Enc.Parts τ} :
    @RecordItem σ (Enc.record size align toFields ofFields ps) τ ps ofFields :=
  @RecordItem.mk σ (Enc.record size align toFields ofFields ps) τ ps ofFields fun _ => rfl

variable [Enc T]

/-- Item `i` of `bs`, evaluated by the stores that wrote it. -/
noncomputable def storedAt (T : Type) [Enc T] [Inhabited T] (bs : Array Byte) (i : Nat) : T := itemAt T bs i

/-- There is an item `i` of `bs`, by the stores that wrote it. -/
def HasStored (T : Type) [Enc T] (bs : Array Byte) (i : Nat) : Prop := HasItem T bs i

@[fsym_arith high] theorem storedAt_write [Inhabited T] [LawfulEnc T] {v : T} (ho : o = Enc.size T * i)
    (hfit : o + Enc.size T ≤ bs.size) : storedAt T (writeBytes bs o (Enc.encode v)) i = v :=
  itemAt_of_decode (decode_itemBytes_write ho hfit)

@[fsym_arith high] theorem hasStored_write [LawfulEnc T] {v : T} (ho : o = Enc.size T * i)
    (hfit : o + Enc.size T ≤ bs.size) : HasStored T (writeBytes bs o (Enc.encode v)) i = True :=
  eq_true (.of_decode (decode_itemBytes_write ho hfit))

theorem RecordItem.decode_item {τ : Type} {ps : Enc.Parts τ} {mk : τ → T} [RecordItem T ps mk] {d : τ}
    (hf : ps.Fits (Enc.size T)) (h : ps.Held bs (Enc.size T * i)) :
    (Enc.decode (itemBytes T bs i) : Result T) = pure (mk (ps.valueAt bs (Enc.size T * i) d)) := by
  rw [RecordItem.decode_eq (ps := ps) (mk := mk)]
  exact (h.reads hf).decode_eq _

/-- There is a struct where there are its fields. -/
@[fsym_arith] theorem hasStored_record {τ : Type} {ps : Enc.Parts τ} {mk : τ → T} [RecordItem T ps mk] [Inhabited τ]
    (hf : ps.Fits (Enc.size T)) : HasStored T bs i = ps.Held bs (Enc.size T * i) := by
  refine propext ⟨fun ⟨v, h⟩ => ?_, fun h => .of_decode (RecordItem.decode_item (d := default) hf h)⟩
  rw [RecordItem.decode_eq (ps := ps) (mk := mk)] at h
  exact Enc.Parts.held_of_decode hf h

open Classical in
@[fsym_arith] theorem storedAt_record [Inhabited T] {τ : Type} {ps : Enc.Parts τ} {mk : τ → T} [RecordItem T ps mk]
    [Inhabited τ] (hf : ps.Fits (Enc.size T)) : storedAt T bs i =
      if ps.Held bs (Enc.size T * i) then mk (ps.valueAt bs (Enc.size T * i) default) else default := by
  split
  · exact itemAt_of_decode (RecordItem.decode_item hf ‹_›)
  · next h => rw [← hasStored_record hf] at h; exact dite_eq_right h

/-- The items of `bs₁` from `lo` on and before `hi` are those of `bs`. -/
structure SameItems (T : Type) [Enc T] (bs bs₁ : Array Byte) (lo hi : Nat) : Prop where
  item : ∀ k, lo ≤ k → k < hi → itemBytes T bs₁ k = itemBytes T bs k

@[fsym_arith] theorem sameItems_refl : SameItems T bs bs lo hi = True := eq_true ⟨fun _ _ _ => rfl⟩

private theorem sameItems_write [LawfulEnc V] {v : V} (hfit : o + Enc.size V ≤ bs₁.size)
    (h : Enc.size T * hi ≤ o ∨ o + Enc.size V ≤ Enc.size T * lo) :
    SameItems T bs (writeBytes bs₁ o (Enc.encode v)) lo hi = SameItems T bs bs₁ lo hi := by
  have hv := LawfulEnc.size_encode v
  have e : ∀ k, lo ≤ k → k < hi → itemBytes T (writeBytes bs₁ o (Enc.encode v)) k = itemBytes T bs₁ k := fun k h1 h2 => by
    have m1 : Enc.size T * lo ≤ Enc.size T * k := Nat.mul_le_mul_left _ h1
    have m2 : Enc.size T * k + Enc.size T ≤ Enc.size T * hi := Nat.mul_succ _ _ ▸ Nat.mul_le_mul_left _ h2
    exact itemBytes_write_out (by omega) (by omega)
  exact propext ⟨fun h => ⟨fun k h1 h2 => (e k h1 h2).symm.trans (h.item k h1 h2)⟩,
    fun h => ⟨fun k h1 h2 => (e k h1 h2).trans (h.item k h1 h2)⟩⟩

@[fsym_arith] theorem sameItems_write_after [LawfulEnc V] {v : V} (hfit : o + Enc.size V ≤ bs₁.size)
    (h : Enc.size T * hi ≤ o) :
    SameItems T bs (writeBytes bs₁ o (Enc.encode v)) lo hi = SameItems T bs bs₁ lo hi := sameItems_write hfit (.inl h)

@[fsym_arith] theorem sameItems_write_before [LawfulEnc V] {v : V} (hfit : o + Enc.size V ≤ bs₁.size)
    (h : o + Enc.size V ≤ Enc.size T * lo) :
    SameItems T bs (writeBytes bs₁ o (Enc.encode v)) lo hi = SameItems T bs bs₁ lo hi := sameItems_write hfit (.inr h)

/-! ### Pushes and pops of a region's items -/

/-- An item stored after the last one. -/
@[fsym] theorem HasItems.push (h : HasItems T bs n) (hm : m = n + 1) (hs : SameItems T bs bs₁ 0 n)
    (hf : HasStored T bs₁ n) : HasItems T bs₁ m := by
  subst hm
  refine ⟨fun k hk => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
  · unfold HasItem; rw [hs.item k (Nat.zero_le _) hk]; exact h.item k hk
  · exact hf

/-- An item stored in the place of the first one. -/
@[fsym] theorem HasItems.root (h : HasItems T bs n) (hm : m ≤ n) (hs : SameItems T bs bs₁ 1 m)
    (hf : HasStored T bs₁ 0) : HasItems T bs₁ m := by
  refine ⟨fun k hk => ?_⟩
  by_cases h0 : k = 0
  · subst h0; exact hf
  · unfold HasItem; rw [hs.item k (by omega) hk]; exact h.item k (by omega)

/-- An item stored after the last one, and then only exchanges. -/
@[fsym] theorem HasItems.push_up (h : HasItems T bs n) (hk : KeepsItems T bs₁ bs') (hm : m = n + 1)
    (hs : SameItems T bs bs₁ 0 n) (hf : HasStored T bs₁ n) : HasItems T bs' m :=
  hk.hasItems (h.push hm hs hf) (Nat.le_refl _)

/-- An item stored in the place of the first one, and then only exchanges. -/
@[fsym] theorem HasItems.pop_root (h : HasItems T bs n) (hk : KeepsItems T bs₁ bs') (hm : m ≤ n)
    (hs : SameItems T bs bs₁ 1 m) (hf : HasStored T bs₁ 0) : HasItems T bs' m :=
  hk.hasItems (h.root hm hs hf) (Nat.le_refl _)

@[fsym] theorem HasItems.at (h : HasItems T bs n) (hi : i < n) : HasItem T bs i := h.item i hi

@[fsym] theorem HasItems.le (h : HasItems T bs n) (hm : m ≤ n) : HasItems T bs m :=
  ⟨fun k hk => h.item k (Nat.lt_of_lt_of_le hk hm)⟩

variable [Inhabited T]

/-- A push that needs no repair. -/
@[fsym] theorem Contents.region_push [SameContents R] [Respects R g'] (h : Contents R g (itemAt T bs) n r)
    (hm : m = n + 1) (hs : SameItems T bs bs₁ 0 n)
    (e : SameValue (g' (storedAt T bs₁ n :: stackOf (itemAt T bs) n)) (g (stackOf (itemAt T bs) n))) :
    Contents R g' (itemAt T bs₁) m r := by
  subst hm; exact h.push (fun k hk => itemAt_congr (hs.item k (Nat.zero_le _) hk)) (SameContents.refl _) e

/-- A push on a heap: the item stored after the last one has gone up. -/
@[fsym] theorem Contents.region_push_up [Respects List.Perm g'] (h : Contents List.Perm g (itemAt T bs) n r)
    (hu : SiftedUp lt (itemAt T bs₁) i (itemAt T bs')) (hi : i = n) (hm : m = n + 1) (hs : SameItems T bs bs₁ 0 n)
    (e : SameValue (g' (storedAt T bs₁ n :: stackOf (itemAt T bs) n)) (g (stackOf (itemAt T bs) n))) :
    Contents List.Perm g' (itemAt T bs') m r := by
  subst hm hi
  exact h.push (fun k hk => itemAt_congr (hs.item k (Nat.zero_le _) hk))
    (stackOf_perm (hu.perm (Nat.lt_succ_self i))) e

@[fsym] theorem HeapOrder.region_push_up [WeakOrder lt] (h : HeapOrder lt (itemAt T bs) n)
    (hu : SiftedUp lt (itemAt T bs₁) i (itemAt T bs')) (hi : i = n) (hm : m = n + 1) (hs : SameItems T bs bs₁ 0 n) :
    HeapOrder lt (itemAt T bs') m := by
  subst hm hi
  exact hu.heap (h.push fun k hk => itemAt_congr (hs.item k (Nat.zero_le _) hk)) (Nat.lt_succ_self i)

/-- A pop from a heap: the first item is taken out, a least one, and the last one stored in its place has gone down. -/
@[fsym] theorem Contents.region_pop_root [Respects List.Perm g'] (h : Contents List.Perm g (itemAt T bs) m r)
    (ho : HeapOrder lt (itemAt T bs) m) (hu : SiftedDown lt n (itemAt T bs₁) i (itemAt T bs')) (_ : WeakOrder lt)
    (hm : m = n + 1) (hs : SameItems T bs bs₁ 1 n) (h0 : storedAt T bs₁ 0 = itemAt T bs n)
    (e : Least lt (itemAt T bs 0) (stackOf (itemAt T bs') n) →
      SameValue (g (itemAt T bs 0 :: stackOf (itemAt T bs') n)) (g' (stackOf (itemAt T bs') n))) :
    Contents List.Perm g' (itemAt T bs') n r := by
  subst hm
  exact h.pop_root ho hu h0 (fun k hk h0 => itemAt_congr (hs.item k (Nat.pos_of_ne_zero h0) hk)) e

@[fsym] theorem HeapOrder.region_pop_root [WeakOrder lt] (h : HeapOrder lt (itemAt T bs) m)
    (hu : SiftedDown lt n (itemAt T bs₁) i (itemAt T bs')) (hi : i = 0) (hm : n ≤ m)
    (hs : SameItems T bs bs₁ 1 n) : HeapOrder lt (itemAt T bs') n := by
  subst hi
  exact hu.heap (h.pop hm fun k hk h0 => itemAt_congr (hs.item k (Nat.pos_of_ne_zero h0) hk))

end Stored

@[fsym] theorem HeapOrder.zero (h : n = 0) : HeapOrder lt f n := ⟨fun _ _ hj => absurd (h ▸ hj) (Nat.not_lt_zero _)⟩

/-- An item taken from the end of a heap leaves a heap. -/
@[fsym] theorem HeapOrder.le (h : HeapOrder lt f n) (hm : m ≤ n) : HeapOrder lt f m :=
  ⟨fun j h0 hj => h.par j h0 (Nat.lt_of_lt_of_le hj hm)⟩

/-! ## Pushes and pops of a list's items -/

section Items

variable [Inhabited T] {xs ys : List T} {v : T}

theorem listAt_set_last (hn : n < xs.length) : listAt (xs.set n v) n = v := by
  simp [listAt, hn]

theorem listAt_set_other {k : Nat} (h : k ≠ n) : listAt (xs.set n v) k = listAt xs k := by
  simp [listAt, List.getElem!_eq_getElem?_getD, Ne.symm h]

/-- A push that needs no repair. -/
@[fsym] theorem Contents.list_push [SameContents R] [Respects R g'] (h : Contents R g (listAt xs) n r) (hm : m = n + 1)
    (hn : n < xs.length) (e : SameValue (g' (v :: stackOf (listAt xs) n)) (g (stackOf (listAt xs) n))) :
    Contents R g' (listAt (xs.set n v)) m r := by
  subst hm
  exact h.push (fun k hk => listAt_set_other (Nat.ne_of_lt hk)) (SameContents.refl _) (by rwa [listAt_set_last hn])

/-- A push on a heap: the item stored after the last one has gone up. -/
@[fsym] theorem Contents.list_push_up [Respects List.Perm g'] (h : Contents List.Perm g (listAt xs) n r)
    (hu : SiftedUp lt (listAt (xs.set n v)) i (listAt ys)) (hi : i = n) (hm : m = n + 1) (hn : n < xs.length)
    (e : SameValue (g' (v :: stackOf (listAt xs) n)) (g (stackOf (listAt xs) n))) :
    Contents List.Perm g' (listAt ys) m r := by
  subst hm hi
  exact h.push (fun k hk => listAt_set_other (Nat.ne_of_lt hk)) (stackOf_perm (hu.perm (Nat.lt_succ_self i)))
    (by rwa [listAt_set_last hn])

@[fsym] theorem HeapOrder.list_push_up [WeakOrder lt] (h : HeapOrder lt (listAt xs) n)
    (hu : SiftedUp lt (listAt (xs.set n v)) i (listAt ys)) (hi : i = n) (hm : m = n + 1) : HeapOrder lt (listAt ys) m := by
  subst hm hi
  exact hu.heap (h.push fun k hk => listAt_set_other (Nat.ne_of_lt hk)) (Nat.lt_succ_self i)

/-- A pop from a heap: the first item is taken out, a least one, and the last one stored in its place has gone down. -/
@[fsym] theorem Contents.list_pop_root [Respects List.Perm g'] (h : Contents List.Perm g (listAt xs) m r)
    (ho : HeapOrder lt (listAt xs) m) (hu : SiftedDown lt n (listAt (xs.set 0 v)) i (listAt ys)) (_ : WeakOrder lt)
    (hm : m = n + 1) (hn : m ≤ xs.length) (hv : v = listAt xs n)
    (e : Least lt (listAt xs 0) (stackOf (listAt ys) n) →
      SameValue (g (listAt xs 0 :: stackOf (listAt ys) n)) (g' (stackOf (listAt ys) n))) :
    Contents List.Perm g' (listAt ys) n r := by
  subst hm hv
  exact h.pop_root ho hu (listAt_set_last (by omega)) (fun k _ h0 => listAt_set_other h0) e

@[fsym] theorem HeapOrder.list_pop_root [WeakOrder lt] (h : HeapOrder lt (listAt xs) m)
    (hu : SiftedDown lt n (listAt (xs.set 0 v)) i (listAt ys)) (hi : i = 0) (hm : n ≤ m) :
    HeapOrder lt (listAt ys) n := by
  subst hi
  exact hu.heap (h.pop hm fun k _ h0 => listAt_set_other h0)

end Items

end Zig
