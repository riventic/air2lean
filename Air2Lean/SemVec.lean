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

/-- `@select`. -/
theorem selectOf_ofVec (p : Vec Bool n) (va vb : Vec α n) :
    selectOf n (.ofVec .bool p) (.ofVec ea va) (.ofVec ea vb) = pure (.ofVec ea (Vec.select p va vb)) := by
  simp only [selectOf, lanes_ofVec, pure_bind]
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
theorem reduceLanes_ofVec [Inhabited α] {rop : ReduceOp} {g : α → α → α} (hn : 0 < n)
    (hstep : ∀ x y, reduceStep rop (ea x) (ea y) = pure (ea (g x y))) (v : Vec α n) :
    reduceLanes rop (v.lanes.toList.map ea) = pure (ea (Vec.reduce g v)) := by
  obtain ⟨xs, hx⟩ : ∃ xs, v.lanes.toArray = ⟨xs⟩ := ⟨_, rfl⟩
  have hl : xs.length = n := by have := v.lanes.size_toArray; rw [hx] at this; simpa using this
  have ht : v.lanes.toList = xs := by simp [Vector.toList, hx]
  simp only [ht, Vec.reduce, hx]
  cases xs with
  | nil => simp at hl; omega
  | cons x xs =>
    simp only [List.length_cons] at hl
    have he : (List.extract (x :: xs) 1 n) = xs := by
      subst hl; simp [List.extract]
    simp only [List.map_cons, reduceLanes, List.extract_toArray, he, List.foldl_toArray]
    simp only [List.getElem!_toArray, List.getElem!_cons_zero]
    clear hl he ht hx
    induction xs generalizing x with
    | nil => rfl
    | cons y ys ih => simp only [List.map_cons, List.foldlM_cons, hstep, pure_bind, List.foldl_cons, ih]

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

attribute [air_sem] id_map' List.map_cons List.map_nil lanes_ofVec mapM_pure map2M_pure laneOperand laneEnv vecOperand splatOf vecLane
  shuffleLane List.size_toArray List.length_cons List.length_nil Nat.reduceAdd selectOf_ofVec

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
variable (s : Bool) (w : Nat) (v : Vec (BitVec w) n) (hn : 0 < n)
include hn
@[air_sem] theorem reduce_and : reduceLanes .and (v.lanes.toList.map (.int s w)) =
    pure (.int s w (Vec.reduce (fun x y => x &&& y) v)) := reduceLanes_ofVec hn (fun _ _ => by simp [reduceStep]) v
@[air_sem] theorem reduce_or : reduceLanes .or (v.lanes.toList.map (.int s w)) =
    pure (.int s w (Vec.reduce (fun x y => x ||| y) v)) := reduceLanes_ofVec hn (fun _ _ => by simp [reduceStep]) v
@[air_sem] theorem reduce_xor : reduceLanes .xor (v.lanes.toList.map (.int s w)) =
    pure (.int s w (Vec.reduce (fun x y => x ^^^ y) v)) := reduceLanes_ofVec hn (fun _ _ => by simp [reduceStep]) v
@[air_sem] theorem reduce_min : reduceLanes .min (v.lanes.toList.map (.int s w)) =
    pure (.int s w (Vec.reduce (Zig.min s) v)) := reduceLanes_ofVec hn (fun _ _ => by simp [reduceStep]) v
@[air_sem] theorem reduce_max : reduceLanes .max (v.lanes.toList.map (.int s w)) =
    pure (.int s w (Vec.reduce (Zig.max s) v)) := reduceLanes_ofVec hn (fun _ _ => by simp [reduceStep]) v
@[air_sem] theorem reduce_add : reduceLanes .add (v.lanes.toList.map (.int s w)) =
    pure (.int s w (Vec.reduce Zig.addWrap v)) := reduceLanes_ofVec hn (fun _ _ => by simp [reduceStep]) v
@[air_sem] theorem reduce_mul : reduceLanes .mul (v.lanes.toList.map (.int s w)) =
    pure (.int s w (Vec.reduce Zig.mulWrap v)) := reduceLanes_ofVec hn (fun _ _ => by simp [reduceStep]) v
end

section
variable (v : Vec Bool n) (hn : 0 < n)
include hn
@[air_sem] theorem reduce_boolAnd : reduceLanes .and (v.lanes.toList.map .bool) =
    pure (.bool (Vec.reduce (fun x y => x && y) v)) := reduceLanes_ofVec hn (fun _ _ => rfl) v
@[air_sem] theorem reduce_boolOr : reduceLanes .or (v.lanes.toList.map .bool) =
    pure (.bool (Vec.reduce (fun x y => x || y) v)) := reduceLanes_ofVec hn (fun _ _ => rfl) v
@[air_sem] theorem reduce_boolXor : reduceLanes .xor (v.lanes.toList.map .bool) =
    pure (.bool (Vec.reduce (fun x y => x ^^ y) v)) := reduceLanes_ofVec hn (fun _ _ => rfl) v
end

end Cert

end Air2Lean.Sem
