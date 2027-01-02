import Air2Lean.SemStruct

/-!
# Vectors in certificates

The generated code holds a Zig vector `@Vector(n, T)` in a `Zig.Vec α n` and runs a lane-wise operation
with `Zig.Vec.mapM`, `map2M` or `map3M`; the AIR semantics (`Air2Lean/Sem.lean`, §Vectors) holds the
aggregate of the lanes' values and evaluates the scalar operation at each lane (`evalLanes`). This file
relates the two for every length and every lane type with an encoding:

* `Value.ofVec enc v` is the value of the vector `v`, and `Value.toVec` its inverse;
* `laneStep_map`, `laneStep_map2`, `laneStep_map3`: a lane-wise operation on encoded vectors is the
  generated operation whose function on one lane is the scalar arm.

A certificate (`Air2Lean/Certificate.lean`, `vecFacts`) instantiates them for each of its vector
instructions. Its `simp` set then evaluates the scalar arm under the lane's binder, so an operation that
certifies on scalars certifies on vectors.
-/

namespace Air2Lean.Sem

open Zig (Vec)

/-- The value of a vector whose lanes `enc` encodes. -/
def Value.ofVec {α : Type} {n : Nat} (enc : α → Value) (v : Vec α n) : Value :=
  .ofList (v.lanes.toList.map enc)

/-- The vector of `n` lanes that a value holds; a missing lane is that of `.void`. -/
def Value.toVec {α : Type} (n : Nat) (dec : Value → α) (v : Value) : Vec α n :=
  ⟨Vector.ofFn fun i => dec (((v.items?).getD []).getD i .void)⟩

theorem lanes_ofVec {α : Type} {n : Nat} (enc : α → Value) (v : Vec α n) :
    (Value.ofVec enc v).lanes n = pure (v.lanes.toList.map enc) := by
  simp [Value.lanes, Value.ofVec, Value.items?_ofList]

theorem toVec_ofVec {α : Type} {n : Nat} {enc : α → Value} {dec : Value → α}
    (h : ∀ a, dec (enc a) = a) (v : Vec α n) : (Value.ofVec enc v).toVec n dec = v := by
  cases v with | mk xs =>
  simp only [Value.toVec, Value.ofVec, Value.items?_ofList, Option.getD_some, Vec.mk.injEq]
  ext i hi
  simp [List.getD, h]

/-! ## The scalar arm at every lane -/

/-- A step at each index below the length of `l`, each the step `g` on that item of `l`. -/
theorem mapM_range {α β : Type} (enc : β → Value) (g : α → Zig.Result β) :
    ∀ (l : List α) (F : Nat → Zig.Result Value),
      (∀ k (hk : k < l.length), F k = enc <$> g l[k]) →
      (List.range l.length).mapM F = (fun ws => ws.map enc) <$> l.mapM g
  | [], F, _ => by simp
  | x :: l, F, h => by
    have h0 := h 0 (by simp)
    have ih := mapM_range enc g l (F ∘ Nat.succ) fun k hk => h (k + 1) (by simpa using hk)
    simp only [List.length_cons, List.range_succ_eq_map, List.mapM_cons, List.mapM_map, h0]
    rw [ih]
    simp

/-- `mapM_range` for the lanes of a vector. -/
theorem lanes_mapM {α β : Type} {n : Nat} (enc : β → Value) (g : α → Zig.Result β) (v : Vector α n)
    (F : Nat → Zig.Result Value) (h : ∀ k (hk : k < n), F k = enc <$> g v[k]) :
    (do pure (Value.ofList (← (List.range n).mapM F))) =
      (fun w : Vector β n => Value.ofVec enc ⟨w⟩) <$> v.mapM g := by
  have hl : v.toList.length = n := by simp
  have hm := mapM_range enc g v.toList F fun k hk => by
    rw [h k (by simpa using hk)]; simp
  rw [hl] at hm
  have ht : (fun w : Vector β n => w.toList) <$> v.mapM g = v.toList.mapM g := by
    rw [show (fun w : Vector β n => w.toList) = Array.toList ∘ Vector.toArray from rfl, LawfulFunctor.comp_map,
      Vector.toArray_mapM, Array.toList_mapM]
    rfl
  rw [hm, ← ht]
  simp [Value.ofVec]

variable {f : Func} {env : Env} {id : InstId} {t ta tb tc c ca cb cc : TyId} {n : Nat} {op op' : Op}
  {a b d : Val} {α β γ δ : Type} {ea : α → Value} {eb : β → Value} {ed : γ → Value} {er : δ → Value}

/-- A lane-wise operation (`evalLanes`) on the operands `rs`, whose scalar arm is `k`. -/
def laneStep (n : Nat) (rs : List (Zig.Result (TyId × List Value))) (k : Env → Zig.Result Value) :
    Zig.Result Value := do
  let ops ← rs.mapM fun r => r
  pure (.ofList (← (List.range n).mapM fun i => k (laneEnv ops i)))

/-- A lane-wise operation of the AIR is a `laneStep`. A certificate states it for each of its vector
instructions, whose scalar arm is then a constant that `simp` does not open. -/
theorem evalLanes_step {vs : List Val} (hl : laneOf? op = some (vs, op')) (ht : vecTy? f t = some (n, c)) :
    evalLanes f env ⟨id, t, op⟩ =
      laneStep n (vs.map (laneOperand f env n)) fun e => evalPure f e ⟨id, c, op'⟩ := by
  simp only [evalLanes, hl, ht, laneStep, List.mapM_map]
  rfl

variable {k : Env → Zig.Result Value} {va : Vec α n} {vb : Vec β n} {vd : Vec γ n}

/-- A unary lane-wise operation. `hk`: its scalar arm at one lane gives a value of the lane type. -/
theorem laneStep_map (dr : Value → δ)
    (hk : ∀ x, k (laneEnv [(ca, [ea x])] 0) = (fun w => er (dr w)) <$> k (laneEnv [(ca, [ea x])] 0)) :
    laneStep n [pure (ca, va.lanes.toList.map ea)] k =
      Value.ofVec er <$> va.mapM fun x => dr <$> k (laneEnv [(ca, [ea x])] 0) := by
  simp only [laneStep, List.mapM_cons, List.mapM_nil, pure_bind]
  rw [lanes_mapM er (fun x => dr <$> k (laneEnv [(ca, [ea x])] 0)) va.lanes _ fun i hi => ?_]
  · simp [Vec.mapM]
  · rw [Functor.map_map, ← hk]
    congr 1
    funext j
    match j with
    | 0 => simp [laneEnv, hi]
    | j + 1 => simp [laneEnv]

/-- A binary lane-wise operation. -/
theorem laneStep_map2 (dr : Value → δ)
    (hk : ∀ x y, k (laneEnv [(ca, [ea x]), (cb, [eb y])] 0) =
      (fun w => er (dr w)) <$> k (laneEnv [(ca, [ea x]), (cb, [eb y])] 0)) :
    laneStep n [pure (ca, va.lanes.toList.map ea), pure (cb, vb.lanes.toList.map eb)] k =
      Value.ofVec er <$> Vec.map2M (fun x y => dr <$> k (laneEnv [(ca, [ea x]), (cb, [eb y])] 0)) va vb := by
  simp only [laneStep, List.mapM_cons, List.mapM_nil, pure_bind]
  rw [lanes_mapM er (fun p : α × β => dr <$> k (laneEnv [(ca, [ea p.1]), (cb, [eb p.2])] 0))
    (va.lanes.zip vb.lanes) _ fun i hi => ?_]
  · simp [Vec.map2M]
  · simp only [Vector.getElem_zip]
    rw [Functor.map_map, ← hk]
    congr 1
    funext j
    match j with
    | 0 => simp [laneEnv, hi]
    | 1 => simp [laneEnv, hi]
    | j + 2 => simp [laneEnv]

/-- A ternary lane-wise operation (`@mulAdd`). -/
theorem laneStep_map3 (dr : Value → δ)
    (hk : ∀ x y z, k (laneEnv [(ca, [ea x]), (cb, [eb y]), (cc, [ed z])] 0) =
      (fun w => er (dr w)) <$> k (laneEnv [(ca, [ea x]), (cb, [eb y]), (cc, [ed z])] 0)) :
    laneStep n [pure (ca, va.lanes.toList.map ea), pure (cb, vb.lanes.toList.map eb),
        pure (cc, vd.lanes.toList.map ed)] k =
      Value.ofVec er <$> Vec.map3M (fun x y z =>
        dr <$> k (laneEnv [(ca, [ea x]), (cb, [eb y]), (cc, [ed z])] 0)) va vb vd := by
  simp only [laneStep, List.mapM_cons, List.mapM_nil, pure_bind]
  rw [lanes_mapM er (fun p : (α × β) × γ =>
      dr <$> k (laneEnv [(ca, [ea p.1.1]), (cb, [eb p.1.2]), (cc, [ed p.2])] 0))
    ((va.lanes.zip vb.lanes).zip vd.lanes) _ fun i hi => ?_]
  · simp [Vec.map3M]
  · simp only [Vector.getElem_zip]
    rw [Functor.map_map, ← hk]
    congr 1
    funext j
    match j with
    | 0 => simp [laneEnv, hi]
    | 1 => simp [laneEnv, hi]
    | 2 => simp [laneEnv, hi]
    | j + 3 => simp [laneEnv]

/-! ## Operations without a failure -/

/-- `Zig.Vec.mapM` runs in any monad: a certificate meets it in `Zig.M` too. -/
theorem mapM_pure {M : Type → Type} [Monad M] [LawfulMonad M] (g : α → δ) (va : Vec α n) :
    (va.mapM fun x => (pure (g x) : M δ)) = pure (va.map g) := by
  simp [Vec.mapM, Vec.map]

theorem map2M_pure (g : α → β → δ) (va : Vec α n) (vb : Vec β n) :
    Vec.map2M (fun x y => (pure (g x y) : Zig.Result δ)) va vb = pure (Vec.map2 g va vb) := by
  simp [Vec.map2M, Vec.map2, Vector.map_zip_eq_zipWith]
  rfl

/-! ## The operations that are not lane-wise -/

/-- `@select` on the lanes of its operands. -/
def selectLanes (ps xs ys : List Value) : Zig.Result Value := do
  pure (.ofList (← (ps.zip (xs.zip ys)).mapM fun (q, x, y) => do pure (if ← q.asBool then x else y)))

theorem selectOf_lanes (n : Nat) (p a b : Value) : selectOf n p a b =
    (do selectLanes (← p.lanes n) (← a.lanes n) (← b.lanes n)) := rfl

/-- `@select`: the lanes of each operand are those of a vector, also of a constant given lane by lane. -/
theorem selectLanes_map (p : Vec Bool n) (va vb : Vec α n) :
    selectLanes (p.lanes.toList.map .bool) (va.lanes.toList.map ea) (vb.lanes.toList.map ea) =
      pure (.ofVec ea (Vec.select p va vb)) := by
  unfold selectLanes
  have h : ((p.lanes.toList.map Value.bool).zip ((va.lanes.toList.map ea).zip (vb.lanes.toList.map ea))).mapM
      (fun (q, x, y) => (do pure (if ← q.asBool then x else y) : Zig.Result Value)) =
      pure ((Vec.select p va vb).lanes.toList.map ea) := by
    rw [List.zip_map, List.zip_map, List.mapM_map]
    have he : ((fun (q, x, y) => (do pure (if ← Value.asBool q then x else y) : Zig.Result Value)) ∘
        Prod.map Value.bool (Prod.map ea ea)) = fun s => pure (if s.1 then ea s.2.1 else ea s.2.2) := by
      funext s; rfl
    rw [he, List.mapM_pure]
    congr 1
    apply List.ext_getElem
    · simp
    · intro k h₁ h₂
      simp only [List.getElem_map, List.getElem_zip, Vec.select, Vector.getElem_toList,
        Vector.getElem_mapFinIdx]
      split <;> rfl
  rw [h]; rfl

/-- `@reduce` of lanes on which one step is the function `g` of the generated code. -/
theorem reduceLanes_ofVecM [Inhabited α] {f : Func} {rop : ReduceOp} {g : α → α → Zig.Result α} (hn : 0 < n)
    (hstep : ∀ x y, reduceStep f rop (ea x) (ea y) = ea <$> g x y) (v : Vec α n) :
    reduceLanes f rop (v.lanes.toList.map ea) =
      softF80 f (v.lanes.toList.map ea) (ea <$> Vec.reduceM g v) := by
  obtain ⟨xs, hx⟩ : ∃ xs, v.lanes.toArray = ⟨xs⟩ := ⟨_, rfl⟩
  have hl : xs.length = n := by have := v.lanes.size_toArray; rw [hx] at this; simpa using this
  have ht : v.lanes.toList = xs := by simp [Vector.toList, hx]
  simp only [ht, Vec.reduceM, hx]
  cases xs with
  | nil => simp at hl; omega
  | cons x xs =>
    simp only [List.length_cons] at hl
    have he : (List.extract (x :: xs) 1 n) = xs := by
      subst hl; simp [List.extract]
    simp only [List.map_cons, reduceLanes, List.extract_toArray, he, List.foldlM_toArray]
    simp only [List.getElem!_toArray, List.getElem!_cons_zero]
    congr 1
    clear hl he ht hx
    induction xs generalizing x with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.foldlM_cons, hstep, map_eq_pure_bind, bind_assoc, pure_bind]
      simp only [ih, map_eq_pure_bind]

/-- The soft-float check reads only `f80` values. -/
theorem softF80_none {f : Func} {β : Type} {vs : List Value} (h : ∀ v ∈ vs, v.f80? = none)
    (r : Zig.Result β) : softF80 f vs r = r := by
  unfold softF80
  rw [List.filterMap_eq_nil_iff.2 h]
  split <;> rfl

/-- `reduceLanes_ofVecM` for a step that has a result on every pair of lanes. -/
theorem reduceLanes_pure [Inhabited α] {f : Func} {rop : ReduceOp} {g : α → α → α} (hn : 0 < n)
    (hstep : ∀ x y, reduceStep f rop (ea x) (ea y) = pure (ea (g x y))) (v : Vec α n) :
    reduceLanes f rop (v.lanes.toList.map ea) =
      softF80 f (v.lanes.toList.map ea) (pure (ea (Vec.reduce g v))) := by
  rw [reduceLanes_ofVecM (g := fun x y => pure (g x y)) hn (fun x y => by rw [hstep, map_pure]) v]
  simp only [Vec.reduceM, Array.foldlM_pure, map_pure, Vec.reduce]

/-- `reduceLanes_pure` for lanes that are no `f80`. -/
theorem reduceLanes_ofVec [Inhabited α] {f : Func} {rop : ReduceOp} {g : α → α → α} (hn : 0 < n)
    (hstep : ∀ x y, reduceStep f rop (ea x) (ea y) = pure (ea (g x y))) (v : Vec α n)
    (hf : ∀ x, (ea x).f80? = none := by intro _; rfl) :
    reduceLanes f rop (v.lanes.toList.map ea) = pure (ea (Vec.reduce g v)) := by
  rw [reduceLanes_pure hn hstep v, softF80_none]
  intro w hw
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 hw
  exact hf x

/-- A vector type (`SemStruct.lean`, `Typed`): its values are the encodings of the generated vectors. -/
theorem Typed.vec {m : Nat} {dec : Value → α} (ht : f.types[t]? = some (.vector n c))
    (hl : vecLane f c = true) (hc : Typed f m c ea dec) :
    Typed f (m + 1) t (Value.ofVec ea : Vec α n → Value) (Value.toVec n dec) where
  ok_of {v} h := by
    have hi : v.items? = some ((Value.toVec n dec v).lanes.toList.map ea) := by
      conv => lhs; rw [← h]
      exact Value.items?_ofList _
    generalize hw : Value.toVec n dec v = w at hi
    simp only [valOkIn, ht, hl, Value.hasCount, hi, Option.map_some, List.length_map, Vector.length_toList,
      BEq.rfl, Bool.true_and, Option.getD_some, List.all_eq_true]
    intro x hx
    obtain ⟨i, hn, rfl⟩ := List.getElem_of_mem hx
    refine hc.ok_of ?_
    simp only [List.length_map, Vector.length_toList] at hn
    have hd : (Value.toVec n dec v).lanes[i] = dec ((w.lanes.toList.map ea)[i]'(by simpa)) := by
      simp [Value.toVec, hi, List.getD]
    rw [hw] at hd
    simpa using congrArg ea hd.symm
  inv v h := by
    simp only [valOkIn, ht, Bool.and_eq_true] at h
    obtain ⟨⟨_, hn⟩, hl⟩ := h
    unfold Value.hasCount at hn
    cases hi : v.items? with
    | none => simp [hi] at hn
    | some ws =>
      have hw : ws.length = n := by simpa [hi] using hn
      have hv : v = .ofList ws := ofList_of_items? hi
      subst hw
      rw [hi] at hl
      conv => lhs; rw [hv]
      simp only [Value.ofVec, Value.toVec, hi, Option.getD_some]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i h₁ h₂
        have := hc.inv ws[i] (by simpa using List.all_eq_true.1 hl _ (List.getElem_mem h₁))
        simp [List.getD, ← this]

theorem valOk_ofVec (hn : ∀ x, (ea x).noCell = true) (v : Vec α n) :
    valOk (.vector n c) (Value.ofVec ea v) = true := by
  simp only [valOk, Value.hasCount, Value.ofVec, Value.items?_ofList, Bool.and_eq_true]
  refine ⟨by simp, noCell_ofList fun v hv => ?_⟩
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 hv
  exact hn x

/-! ## The certificates' simp set

An encoding of a lane is a constructor of `Value` with its parameters: `simp` matches it, but not an
encoding that is a variable. So the rules are stated for each kind of lane. -/

namespace Cert

/-- A vector is no pointer (`match_isPtr`). -/
@[air_sem] theorem isPtr_ofVec {α : Type} {n : Nat} (enc : α → Value) (v : Vec α n) :
    (Value.ofVec enc v).isPtr = false := by
  unfold Value.ofVec
  cases v.lanes.toList.map enc <;> rfl

/-- Every item of the aggregate is the encoding of its decoding (`Encodes`, and its reason for a definition). -/
def EncodesItems {α : Type} (enc : α → Value) (dec : Value → α) : Value → Prop
  | .aggCons w t => Encodes enc dec w ∧ EncodesItems enc dec t
  | _ => True

@[air_sem] theorem encodesItems_nil {α : Type} (enc : α → Value) (dec : Value → α) :
    EncodesItems enc dec .aggNil = True := propext ⟨fun _ => trivial, fun _ => trivial⟩

@[air_sem] theorem encodesItems_cons {α : Type} (enc : α → Value) (dec : Value → α) (w t : Value) :
    EncodesItems enc dec (.aggCons w t) = (Encodes enc dec w ∧ EncodesItems enc dec t) := propext ⟨id, id⟩

theorem EncodesItems.map_eq {α : Type} {enc : α → Value} {dec : Value → α} :
    ∀ {ws : List Value}, EncodesItems enc dec (.ofList ws) → ws.map (fun x => enc (dec x)) = ws
  | [], _ => rfl
  | w :: ws, h => by rw [List.map_cons, show enc (dec w) = w from h.1, EncodesItems.map_eq h.2]

/-- The value `w` of `n` lanes is the vector that its lanes decode to (a vector in a constant aggregate, `arrOf_eq`). -/
@[air_sem] theorem ofVec_toVec {α : Type} {n : Nat} {enc : α → Value} {dec : Value → α} {w : Value}
    (hn : w.hasCount n = true) (h : EncodesItems enc dec w) : Value.ofVec enc (w.toVec n dec) = w := by
  unfold Value.hasCount at hn
  cases hi : w.items? with
  | none => simp [hi] at hn
  | some ws =>
    have hw : ws.length = n := by simpa [hi] using hn
    subst hw
    obtain rfl := ofList_of_items? hi
    simp only [Value.ofVec, Value.toVec, Value.items?_ofList, Option.getD_some]
    congr 1
    conv => rhs; rw [← h.map_eq]
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂; simp [List.getD]

/-- The lanes that a constant in an aggregate decodes to, as the generated code lists them (`arrOf_eq` for an array).
`low`: after the inverse laws, for a vector that is no constant. -/
@[air_sem low] theorem toVec_items {α : Type} {n : Nat} {dec : Value → α} {w : Value}
    (hn : ((w.items?.getD []).map dec).toArray.size = n) :
    w.toVec n dec = ⟨⟨((w.items?.getD []).map dec).toArray, hn⟩⟩ := by
  subst hn
  simp only [Value.toVec, Vec.mk.injEq]
  apply Vector.ext
  intro i hi
  simp only [List.size_toArray, List.length_map] at hi
  simp [List.getD, hi]

/-! A predicate of a vector's value, as one of its lanes (as `noCell_ofOpt`). -/

@[air_sem] theorem lanesAll_true {α : Type} {n : Nat} (v : Vec α n) : (v.lanes.toList.all fun _ => true) = true := by simp

/-- The number of parts of a vector's value, as `count_ofArr`. -/
@[air_sem] theorem count_ofVec {α : Type} {n : Nat} (enc : α → Value) (v : Vec α n) :
    (Value.ofVec enc v).items?.map (·.length) = some n := by
  simp only [Value.ofVec, Value.items?_ofList, Option.map_some, List.length_map, Vector.length_toList]

@[air_sem] theorem noCell_ofVec {α : Type} {n : Nat} (enc : α → Value) (v : Vec α n) :
    (Value.ofVec enc v).noCell = v.lanes.toList.all fun a => (enc a).noCell := by
  unfold Value.ofVec
  induction v.lanes.toList with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, Value.ofList, Value.noCell, List.all_cons, ih]

theorem noPtr_ofVec {α : Type} {n : Nat} (enc : α → Value) (v : Vec α n) :
    (Value.ofVec enc v).noPtr = v.lanes.toList.all fun a => (enc a).noPtr := by
  unfold Value.ofVec
  induction v.lanes.toList with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, Value.ofList, Value.noPtr, List.all_cons, ih]

/-- A vector has no arm of its own in `storeAs`. -/
@[air_sem] theorem storeAs_ofVec {α : Type} {n : Nat} {motive : Type} (enc : α → Value) (v : Vec α n)
    (int : ∀ (_ : Bool) (w : Nat), BitVec w → motive) (bool : Bool → motive) (ptr : Zig.Ptr → motive)
    (other : Value → motive) :
    storeAs.match_1 (motive := fun _ => motive) (Value.ofVec enc v) int bool ptr other =
      other (Value.ofVec enc v) := by
  unfold Value.ofVec
  cases v.lanes.toList.map enc <;> rfl

attribute [air_sem] id_map' List.map_cons List.map_nil lanes_ofVec mapM_pure map2M_pure laneOperand laneEnv vecOperand splatOf vecLane
  shuffleLane List.size_toArray List.length_cons List.length_nil Nat.reduceAdd selectOf_lanes selectLanes_map

variable {n : Nat} {c : TyId}

@[air_sem] theorem toVec_int (s : Bool) (w : Nat) (v : Vec (BitVec w) n) :
    (Value.ofVec (.int s w) v).toVec n (Value.toBV w) = v :=
  toVec_ofVec (fun _ => by simp [Value.toBV]) v
@[air_sem] theorem toVec_bool (v : Vec Bool n) : (Value.ofVec .bool v).toVec n Value.toBool = v :=
  toVec_ofVec (fun _ => rfl) v

@[air_sem ↓] theorem valOk_vecInt (s : Bool) (w : Nat) (v : Vec (BitVec w) n) :
    valOk (.vector n c) (Value.ofVec (.int s w) v) = true := valOk_ofVec (fun _ => rfl) v
@[air_sem ↓] theorem valOk_vecBool (v : Vec Bool n) :
    valOk (.vector n c) (Value.ofVec .bool v) = true := valOk_ofVec (fun _ => rfl) v

@[air_sem] theorem splat_int (s : Bool) (w : Nat) (x : BitVec w) :
    Value.ofList (List.replicate n (.int s w x)) = Value.ofVec (.int s w) (Vec.splat x : Vec _ n) := by
  simp [Value.ofVec, Vec.splat]
@[air_sem] theorem splat_bool (x : Bool) :
    Value.ofList (List.replicate n (.bool x)) = Value.ofVec .bool (Vec.splat x : Vec _ n) := by
  simp [Value.ofVec, Vec.splat]

/-! Lane `i` of a vector's values, as the generated `@shuffle` picks it, and a vector given lane by lane. -/

@[air_sem] theorem lane_int (s : Bool) (w : Nat) (v : Vec (BitVec w) n) (i : Nat) (hi : i < n) :
    (v.lanes.toList.map (Value.int s w))[i]? = some (.int s w v.lanes[i]!) := by simp [hi]
@[air_sem] theorem lane_bool (v : Vec Bool n) (i : Nat) (hi : i < n) :
    (v.lanes.toList.map Value.bool)[i]? = some (.bool v.lanes[i]!) := by simp [hi]

@[air_sem] theorem ofVec_mk {α : Type} (ea : α → Value) (xs : List α) (h : xs.toArray.size = n) :
    Value.ofVec ea ⟨⟨xs.toArray, h⟩⟩ = .ofList (xs.map ea) := rfl

/-! `@reduce`. -/

section
variable {f : Func} (s : Bool) (w : Nat) (v : Vec (BitVec w) n) (hn : 0 < n)
include hn
@[air_sem] theorem reduce_and : reduceLanes f .and (v.lanes.toList.map (.int s w)) =
    pure (.int s w (Vec.reduce (fun x y => x &&& y) v)) := reduceLanes_ofVec hn (fun _ _ => by simp [reduceStep]) v
@[air_sem] theorem reduce_or : reduceLanes f .or (v.lanes.toList.map (.int s w)) =
    pure (.int s w (Vec.reduce (fun x y => x ||| y) v)) := reduceLanes_ofVec hn (fun _ _ => by simp [reduceStep]) v
@[air_sem] theorem reduce_xor : reduceLanes f .xor (v.lanes.toList.map (.int s w)) =
    pure (.int s w (Vec.reduce (fun x y => x ^^^ y) v)) := reduceLanes_ofVec hn (fun _ _ => by simp [reduceStep]) v
@[air_sem] theorem reduce_min : reduceLanes f .min (v.lanes.toList.map (.int s w)) =
    pure (.int s w (Vec.reduce (Zig.min s) v)) := reduceLanes_ofVec hn (fun _ _ => by simp [reduceStep]) v
@[air_sem] theorem reduce_max : reduceLanes f .max (v.lanes.toList.map (.int s w)) =
    pure (.int s w (Vec.reduce (Zig.max s) v)) := reduceLanes_ofVec hn (fun _ _ => by simp [reduceStep]) v
@[air_sem] theorem reduce_add : reduceLanes f .add (v.lanes.toList.map (.int s w)) =
    pure (.int s w (Vec.reduce Zig.addWrap v)) := reduceLanes_ofVec hn (fun _ _ => by simp [reduceStep]) v
@[air_sem] theorem reduce_mul : reduceLanes f .mul (v.lanes.toList.map (.int s w)) =
    pure (.int s w (Vec.reduce Zig.mulWrap v)) := reduceLanes_ofVec hn (fun _ _ => by simp [reduceStep]) v
end

section
variable {f : Func} (v : Vec Bool n) (hn : 0 < n)
include hn
@[air_sem] theorem reduce_boolAnd : reduceLanes f .and (v.lanes.toList.map .bool) =
    pure (.bool (Vec.reduce (fun x y => x && y) v)) := reduceLanes_ofVec hn (fun _ _ => rfl) v
@[air_sem] theorem reduce_boolOr : reduceLanes f .or (v.lanes.toList.map .bool) =
    pure (.bool (Vec.reduce (fun x y => x || y) v)) := reduceLanes_ofVec hn (fun _ _ => rfl) v
@[air_sem] theorem reduce_boolXor : reduceLanes f .xor (v.lanes.toList.map .bool) =
    pure (.bool (Vec.reduce (fun x y => x ^^ y) v)) := reduceLanes_ofVec hn (fun _ _ => rfl) v
end

section
variable {f : Func} (fmt : Zig.FloatFmt) (v : Vec (Zig.Float fmt) n) (hn : 0 < n)
include hn
@[air_sem] theorem reduce_floatAdd : reduceLanes f .add (v.lanes.toList.map (.float fmt)) =
    softF80 f (v.lanes.toList.map (.float fmt)) (pure (.float fmt (Vec.reduce Zig.Float.add v))) :=
  reduceLanes_pure hn (fun _ _ => by simp [reduceStep, floatArith, Value.asFloat]) v
/-- A product takes the multiplication of the build, as `floatArith`. -/
@[air_sem] theorem reduce_floatMul : reduceLanes f .mul (v.lanes.toList.map (.float fmt)) =
    softF80 f (v.lanes.toList.map (.float fmt))
      (if floatSeveral f .mul fmt then .float fmt <$> Vec.reduceM Zig.Float.mulRoutes v
      else if floatRt f then pure (.float fmt (Vec.reduce Zig.Float.mulRt v))
      else pure (.float fmt (Vec.reduce Zig.Float.mul v))) := by
  by_cases hs : floatSeveral f .mul fmt = true
  · rw [if_pos hs]
    exact reduceLanes_ofVecM hn (fun _ _ => by simp [reduceStep, Value.asFloat, floatArith, hs]) v
  · rw [if_neg hs]
    by_cases hr : floatRt f = true
    · rw [if_pos hr]
      exact reduceLanes_pure hn (fun _ _ => by simp [reduceStep, Value.asFloat, floatArith, hs, hr]) v
    · rw [if_neg hr]
      exact reduceLanes_pure hn (fun _ _ => by simp [reduceStep, Value.asFloat, floatArith, hs, hr]) v
@[air_sem] theorem reduce_floatMin : reduceLanes f .min (v.lanes.toList.map (.float fmt)) =
    softF80 f (v.lanes.toList.map (.float fmt)) (.float fmt <$> Vec.reduceM Zig.Float.minChk v) :=
  reduceLanes_ofVecM hn (fun _ _ => by simp [reduceStep, floatMinMax, Value.asFloat]) v
@[air_sem] theorem reduce_floatMax : reduceLanes f .max (v.lanes.toList.map (.float fmt)) =
    softF80 f (v.lanes.toList.map (.float fmt)) (.float fmt <$> Vec.reduceM Zig.Float.maxChk v) :=
  reduceLanes_ofVecM hn (fun _ _ => by simp [reduceStep, floatMinMax, Value.asFloat]) v
end

/-- What is done with a checked result is done behind the check. -/
@[air_sem] theorem softF80Chk_map {α β : Type} (g : α → β) (xs : List (Zig.Float .f80)) (r : Zig.Result α) :
    g <$> Zig.Float.softF80Chk xs r = Zig.Float.softF80Chk xs (g <$> r) := by
  unfold Zig.Float.softF80Chk
  split <;> rfl

/-- The lanes that the soft-float check (`softF80`) reads: those of an `f80` vector, and no others. -/
@[air_sem] theorem f80_lanes (l : List (Zig.Float .f80)) : (l.map (Value.float .f80)).filterMap Value.f80? = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [Value.f80?, ih]
theorem f80_lanes_none {fmt : Zig.FloatFmt} (h : ∀ x : Zig.Float fmt, (Value.float fmt x).f80? = none)
    (l : List (Zig.Float fmt)) : (l.map (Value.float fmt)).filterMap Value.f80? = [] :=
  List.filterMap_eq_nil_iff.2 fun w hw => by obtain ⟨x, _, rfl⟩ := List.mem_map.1 hw; exact h x
@[air_sem] theorem f80_lanes_f16 (l : List (Zig.Float .f16)) : (l.map (Value.float .f16)).filterMap Value.f80? = [] := f80_lanes_none (fun _ => rfl) l
@[air_sem] theorem f80_lanes_f32 (l : List (Zig.Float .f32)) : (l.map (Value.float .f32)).filterMap Value.f80? = [] := f80_lanes_none (fun _ => rfl) l
@[air_sem] theorem f80_lanes_f64 (l : List (Zig.Float .f64)) : (l.map (Value.float .f64)).filterMap Value.f80? = [] := f80_lanes_none (fun _ => rfl) l
@[air_sem] theorem f80_lanes_f128 (l : List (Zig.Float .f128)) : (l.map (Value.float .f128)).filterMap Value.f80? = [] := f80_lanes_none (fun _ => rfl) l

end Cert

end Air2Lean.Sem
