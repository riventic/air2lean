import Air2Lean.SemFloat
import Air2Lean.SemVec
import Air2Lean.SemPackedAtomic

/-!
# Flagged float operations in certificates

The program that a certificate is about has its regions of flagged operations lowered (`Air2Lean/FastMath.lean`): a
value inside a region is an expression, `Zig.FExpr`, on both sides, and the interpreter (`Sem.evalFastBin`,
`Sem.evalFastUn`) calls the operations of `ZigLean/Float/FastOps.lean` that the generated code calls. So each rule here
is that one call mapped through the encoding of the expressions, on scalars and lane by lane, for every format and
number of lanes. An operation that picks a float reads the oracle's words in the same order on both sides.
-/

namespace Air2Lean.Sem

open Zig (FloatFmt FExpr MemM Vec)

/-- The expression of the format `fmt` that a value holds (the leaf zero for any other value). -/
def Value.toExpr (fmt : FloatFmt) : Value → FExpr fmt
  | .expr fmt' e => if h : fmt' = fmt then h ▸ e else default
  | _ => default

namespace Cert

@[air_sem] theorem toExpr_expr (fmt : FloatFmt) (e : FExpr fmt) : (Value.expr fmt e).toExpr fmt = e := by
  simp [Value.toExpr]

theorem asExpr_expr (fmt : FloatFmt) (e : FExpr fmt) : (Value.expr fmt e).asExpr fmt = pure e := by
  simp [Value.asExpr]

/-! ## One lane -/

theorem lift_pure_mem {α : Type} (a : α) : (StateT.lift (pure a : Zig.Result α) : MemM α) = pure a := rfl

section
variable {f : Func} {fmt : FloatFmt} {d : TyId} (e a b : FExpr fmt) (x : Zig.Float fmt)

@[air_sem] theorem fastUn_neg : fastUnLane f fmt .neg d (.expr fmt e) =
    StateT.lift (Value.expr fmt <$> Zig.Float.fastNeg e) := by
  rw [lift_map]; simp only [fastUnLane, asExpr_expr]; rfl
@[air_sem] theorem fastUn_leaf : fastUnLane f fmt .leaf d (.float fmt x) = pure (.expr fmt (.leaf x)) := by
  simp only [fastUnLane, asFloat_float]; rfl
@[air_sem] theorem fastUn_observe : fastUnLane f fmt .observe d (.expr fmt e) =
    Value.float fmt <$> Zig.Float.fastObserve e := by
  simp only [fastUnLane, asExpr_expr]; rfl
@[air_sem] theorem fastUn_toInt (safe : Bool) : fastUnLane f fmt (.toInt safe) d (.expr fmt e) =
    match intTy? f d with
    | some (s, w) => Value.int s w <$> (if safe then Zig.Float.fastToIntSafe s w e else Zig.Float.fastToInt s w e)
    | none => StateT.lift stuck := by
  cases h : intTy? f d <;> simp only [fastUnLane, asExpr_expr, h]
  cases safe <;> rfl

@[air_sem] theorem fastBin_add : fastBinLane fmt (.arith .add) (.expr fmt a) (.expr fmt b) =
    StateT.lift (Value.expr fmt <$> Zig.Float.fastAdd a b) := by
  rw [lift_map]; simp only [fastBinLane, asExpr_expr, fastBin, lift_pure_mem, pure_bind, bind_assoc]
  exact bind_pure_comp (m := MemM) ..
@[air_sem] theorem fastBin_sub : fastBinLane fmt (.arith .sub) (.expr fmt a) (.expr fmt b) =
    StateT.lift (Value.expr fmt <$> Zig.Float.fastSub a b) := by
  rw [lift_map]; simp only [fastBinLane, asExpr_expr, fastBin, lift_pure_mem, pure_bind, bind_assoc]
  exact bind_pure_comp (m := MemM) ..
@[air_sem] theorem fastBin_mul : fastBinLane fmt (.arith .mul) (.expr fmt a) (.expr fmt b) =
    StateT.lift (Value.expr fmt <$> Zig.Float.fastMul a b) := by
  rw [lift_map]; simp only [fastBinLane, asExpr_expr, fastBin, lift_pure_mem, pure_bind, bind_assoc]
  exact bind_pure_comp (m := MemM) ..
@[air_sem] theorem fastBin_quot : fastBinLane fmt (.quot) (.expr fmt a) (.expr fmt b) =
    StateT.lift (Value.expr fmt <$> Zig.Float.fastDiv a b) := by
  rw [lift_map]; simp only [fastBinLane, asExpr_expr, fastBin, lift_pure_mem, pure_bind, bind_assoc]
  exact bind_pure_comp (m := MemM) ..
@[air_sem] theorem fastBin_divTrunc : fastBinLane fmt (.div .divTrunc) (.expr fmt a) (.expr fmt b) =
    Value.expr fmt <$> Zig.Float.fastDivTrunc a b := by
  simp only [fastBinLane, asExpr_expr, fastBin, lift_pure_mem, pure_bind, bind_assoc]
  exact bind_pure_comp (m := MemM) ..
@[air_sem] theorem fastBin_divFloor : fastBinLane fmt (.div .divFloor) (.expr fmt a) (.expr fmt b) =
    Value.expr fmt <$> Zig.Float.fastDivFloor a b := by
  simp only [fastBinLane, asExpr_expr, fastBin, lift_pure_mem, pure_bind, bind_assoc]
  exact bind_pure_comp (m := MemM) ..
@[air_sem] theorem fastBin_divCeil : fastBinLane fmt (.div .divCeil) (.expr fmt a) (.expr fmt b) =
    Value.expr fmt <$> Zig.Float.fastDivCeil a b := by
  simp only [fastBinLane, asExpr_expr, fastBin, lift_pure_mem, pure_bind, bind_assoc]
  exact bind_pure_comp (m := MemM) ..
@[air_sem] theorem fastBin_divExact : fastBinLane fmt (.div .divExact) (.expr fmt a) (.expr fmt b) =
    Value.expr fmt <$> Zig.Float.fastDivExact a b := by
  simp only [fastBinLane, asExpr_expr, fastBin, lift_pure_mem, pure_bind, bind_assoc]
  exact bind_pure_comp (m := MemM) ..
@[air_sem] theorem fastBin_rem : fastBinLane fmt (.div .rem) (.expr fmt a) (.expr fmt b) =
    Value.expr fmt <$> Zig.Float.fastRem a b := by
  simp only [fastBinLane, asExpr_expr, fastBin, lift_pure_mem, pure_bind, bind_assoc]
  exact bind_pure_comp (m := MemM) ..
@[air_sem] theorem fastBin_mod : fastBinLane fmt (.div .mod) (.expr fmt a) (.expr fmt b) =
    Value.expr fmt <$> Zig.Float.fastMod a b := by
  simp only [fastBinLane, asExpr_expr, fastBin, lift_pure_mem, pure_bind, bind_assoc]
  exact bind_pure_comp (m := MemM) ..
@[air_sem] theorem fastBin_lt : fastBinLane fmt (.cmp .lt) (.expr fmt a) (.expr fmt b) =
    Value.bool <$> Zig.Float.fastCmp Zig.Float.lt a b := by
  simp only [fastBinLane, asExpr_expr, fastBin, lift_pure_mem, pure_bind, bind_assoc]
  exact bind_pure_comp (m := MemM) ..
@[air_sem] theorem fastBin_le : fastBinLane fmt (.cmp .le) (.expr fmt a) (.expr fmt b) =
    Value.bool <$> Zig.Float.fastCmp Zig.Float.le a b := by
  simp only [fastBinLane, asExpr_expr, fastBin, lift_pure_mem, pure_bind, bind_assoc]
  exact bind_pure_comp (m := MemM) ..
@[air_sem] theorem fastBin_gt : fastBinLane fmt (.cmp .gt) (.expr fmt a) (.expr fmt b) =
    Value.bool <$> Zig.Float.fastCmp Zig.Float.gt a b := by
  simp only [fastBinLane, asExpr_expr, fastBin, lift_pure_mem, pure_bind, bind_assoc]
  exact bind_pure_comp (m := MemM) ..
@[air_sem] theorem fastBin_ge : fastBinLane fmt (.cmp .ge) (.expr fmt a) (.expr fmt b) =
    Value.bool <$> Zig.Float.fastCmp Zig.Float.ge a b := by
  simp only [fastBinLane, asExpr_expr, fastBin, lift_pure_mem, pure_bind, bind_assoc]
  exact bind_pure_comp (m := MemM) ..
@[air_sem] theorem fastBin_eq : fastBinLane fmt (.cmp .eq) (.expr fmt a) (.expr fmt b) =
    Value.bool <$> Zig.Float.fastCmp Zig.Float.eq a b := by
  simp only [fastBinLane, asExpr_expr, fastBin, lift_pure_mem, pure_bind, bind_assoc]
  exact bind_pure_comp (m := MemM) ..
@[air_sem] theorem fastBin_ne : fastBinLane fmt (.cmp .ne) (.expr fmt a) (.expr fmt b) =
    Value.bool <$> Zig.Float.fastCmp Zig.Float.ne a b := by
  simp only [fastBinLane, asExpr_expr, fastBin, lift_pure_mem, pure_bind, bind_assoc]
  exact bind_pure_comp (m := MemM) ..
end

/-! ## All lanes -/

attribute [air_sem] evalFastUn evalFastBin

/-- `onLanes` on the lanes of its operand: they are those of a vector, also of a constant given lane by lane. -/
def runLanes {σ : Type} (k : σ → MemM Value) (l : List σ) : MemM Value := do pure (.ofList (← l.mapM k))

@[air_sem] theorem onLanes_lanes (n : Nat) (v : Value) (k : Value → MemM Value) :
    onLanes (some n) v k = StateT.lift (v.lanes n) >>= runLanes k := rfl
@[air_sem] theorem onLanes₂_lanes (n : Nat) (v w : Value) (k : Value → Value → MemM Value) : onLanes₂ (some n) v w k =
    (do let xs ← StateT.lift (v.lanes n); let ys ← StateT.lift (w.lanes n); runLanes (fun p => k p.1 p.2) (xs.zip ys)) := rfl
@[air_sem] theorem onLanes_scalar (v : Value) (k : Value → MemM Value) : onLanes none v k = k v := rfl
@[air_sem] theorem onLanes₂_scalar (v w : Value) (k : Value → Value → MemM Value) : onLanes₂ none v w k = k v w := rfl

section
variable {M : Type → Type} [Monad M] [LawfulMonad M] {σ α β γ δ : Type} {n : Nat} {ea : α → Value} {eb : β → Value}
  {er : δ → Value}

/-- A step on the encodings of a list's items is the step on the items. -/
theorem mapM_enc {e : γ → σ} {er : δ → Value} {g : γ → M δ} {k : σ → M Value} (hk : ∀ x, k (e x) = er <$> g x) :
    ∀ l : List γ, (l.map e).mapM k = List.map er <$> l.mapM g
  | [] => by simp
  | x :: l => by simp [hk, mapM_enc hk l]

theorem toList_mapM (g : α → M β) (v : Vector α n) :
    (fun w : Vector β n => w.toList) <$> v.mapM g = v.toList.mapM g := by
  rw [show (fun w : Vector β n => w.toList) = Array.toList ∘ Vector.toArray from rfl, LawfulFunctor.comp_map,
    Vector.toArray_mapM, Array.toList_mapM]
  rfl

/-- The items of a vector, one step each, as the value of the vector of the results. -/
theorem ofList_mapM {e : γ → σ} {g : γ → M δ} {k : σ → M Value} (hk : ∀ x, k (e x) = er <$> g x) (v : Vector γ n) :
    (do pure (Value.ofList (← (v.toList.map e).mapM k))) = Value.ofVec er <$> Vec.mapM g ⟨v⟩ := by
  rw [mapM_enc hk, ← toList_mapM]
  simp [Vec.mapM, Value.ofVec]

end

section
variable {σ α β γ δ : Type} {n : Nat} {ea : α → Value} {eb : β → Value} {er : δ → Value}

theorem lift_bind_mem (x : Zig.Result α) (k : α → Zig.Result β) :
    (StateT.lift (x >>= k) : MemM β) = StateT.lift x >>= fun a => StateT.lift (k a) := by
  funext m
  show (x >>= k >>= fun b => pure (b, m)) = (x >>= fun a => pure (a, m)) >>= fun p => k p.1 >>= fun b => pure (b, p.2)
  rw [bind_assoc, bind_assoc]
  exact bind_congr fun a => (pure_bind (a, m) fun p => k p.1 >>= fun b => pure (b, p.2)).symm

/-- `mapM_enc` for a step without memory: the whole is one. -/
theorem mapM_enc_lift {e : γ → σ} {g : γ → Zig.Result δ} {k : σ → MemM Value}
    (hk : ∀ x, k (e x) = StateT.lift (er <$> g x)) :
    ∀ l : List γ, (l.map e).mapM k = StateT.lift (List.map er <$> l.mapM g)
  | [] => rfl
  | x :: l => by
    rw [List.map_cons, List.mapM_cons, hk, mapM_enc_lift hk l, List.mapM_cons]
    simp only [lift_map, lift_bind_mem, lift_pure_mem, map_bind, bind_map_left, map_pure, List.map_cons]

theorem ofList_lift {e : γ → σ} {g : γ → Zig.Result δ} {k : σ → MemM Value}
    (hk : ∀ x, k (e x) = StateT.lift (er <$> g x)) (v : Vector γ n) :
    (do pure (Value.ofList (← (v.toList.map e).mapM k))) = StateT.lift (Value.ofVec er <$> Vec.mapM g ⟨v⟩) := by
  rw [mapM_enc_lift hk, ← toList_mapM, bind_pure_comp, ← lift_map]
  simp [Vec.mapM, Value.ofVec]

theorem runLanes_vec {g : α → MemM δ} {k : Value → MemM Value} (hk : ∀ x, k (ea x) = er <$> g x) (v : Vec α n) :
    runLanes k (v.lanes.toList.map ea) = Value.ofVec er <$> Vec.mapM g v := ofList_mapM hk v.lanes

theorem runLanes_lift {g : α → Zig.Result δ} {k : Value → MemM Value} (hk : ∀ x, k (ea x) = StateT.lift (er <$> g x))
    (v : Vec α n) : runLanes k (v.lanes.toList.map ea) = StateT.lift (Value.ofVec er <$> Vec.mapM g v) :=
  ofList_lift hk v.lanes

theorem zip_lanes (v : Vec α n) (w : Vec β n) :
    (v.lanes.toList.map ea).zip (w.lanes.toList.map eb) = (v.lanes.zip w.lanes).toList.map (Prod.map ea eb) := by
  rw [List.zip_map, Vector.toList_zip]

theorem runLanes₂_vec {g : α → β → MemM δ} {k : Value → Value → MemM Value} (hk : ∀ x y, k (ea x) (eb y) = er <$> g x y)
    (v : Vec α n) (w : Vec β n) : runLanes (fun p => k p.1 p.2) ((v.lanes.toList.map ea).zip (w.lanes.toList.map eb)) =
      Value.ofVec er <$> Vec.mapM (fun x => g x.1 x.2) (Vec.map2 Prod.mk v w) := by
  rw [zip_lanes]
  exact (ofList_mapM (fun x : α × β => hk x.1 x.2) (v.lanes.zip w.lanes)).trans
    (by rw [Vec.map2, Vector.zip_eq_zipWith])

theorem runLanes₂_lift {g : α → β → Zig.Result δ} {k : Value → Value → MemM Value}
    (hk : ∀ x y, k (ea x) (eb y) = StateT.lift (er <$> g x y)) (v : Vec α n) (w : Vec β n) :
    runLanes (fun p => k p.1 p.2) ((v.lanes.toList.map ea).zip (w.lanes.toList.map eb)) =
      StateT.lift (Value.ofVec er <$> Vec.map2M g v w) := by
  rw [zip_lanes]
  exact ofList_lift (fun x : α × β => hk x.1 x.2) (v.lanes.zip w.lanes)
end

section
variable {f : Func} {fmt : FloatFmt} {d : TyId} {n : Nat} (v w : Vec (FExpr fmt) n)

@[air_sem] theorem fastUn_negs : runLanes (fastUnLane f fmt .neg d) (v.lanes.toList.map (Value.expr fmt)) =
    StateT.lift (Value.ofVec (.expr fmt) <$> Vec.mapM Zig.Float.fastNeg v) := runLanes_lift (fun _ => fastUn_neg _) v
@[air_sem] theorem fastUn_leaves (v : Vec (Zig.Float fmt) n) : runLanes (fastUnLane f fmt .leaf d)
    (v.lanes.toList.map (Value.float fmt)) = pure (.ofVec (.expr fmt) (Vec.map FExpr.leaf v)) := by
  rw [runLanes_lift (g := fun x => pure (FExpr.leaf x)) (er := Value.expr fmt) (fun _ => fastUn_leaf _) v, mapM_pure]; rfl
/-- `fastUn_leaves` for a vector made from an array, whose lanes `simp` writes as the array's items. -/
@[air_sem low] theorem fastUn_leafItems (v : Vector (Zig.Float fmt) n) : runLanes (fastUnLane f fmt .leaf d)
    (v.toList.map (Value.float fmt)) = pure (.ofVec (.expr fmt) (Vec.map FExpr.leaf ⟨v⟩)) := fastUn_leaves ⟨v⟩
@[air_sem] theorem fastUn_observes : runLanes (fastUnLane f fmt .observe d) (v.lanes.toList.map (Value.expr fmt)) =
    Value.ofVec (.float fmt) <$> Vec.mapM Zig.Float.fastObserve v := runLanes_vec (fun _ => fastUn_observe _) v
@[air_sem] theorem fastUn_toInts (safe : Bool) : runLanes (fastUnLane f fmt (.toInt safe) d) (v.lanes.toList.map (Value.expr fmt)) =
    match intTy? f d with
    | some (s, w) => Value.ofVec (.int s w) <$>
        Vec.mapM (if safe then Zig.Float.fastToIntSafe s w else Zig.Float.fastToInt s w) v
    | none => runLanes (fun _ => StateT.lift stuck) (v.lanes.toList.map (Value.expr fmt)) := by
  cases h : intTy? f d with
  | none =>
    unfold runLanes
    rw [mapM_enc (e := Value.expr fmt) (g := fun _ => (StateT.lift stuck : MemM Value)) (er := id)
        (fun e => by rw [fastUn_toInt, h]; simp),
      mapM_enc (e := Value.expr fmt) (g := fun _ => (StateT.lift stuck : MemM Value)) (er := id) (fun e => by simp)]
  | some sw =>
    exact runLanes_vec (g := if safe then Zig.Float.fastToIntSafe sw.1 sw.2 else Zig.Float.fastToInt sw.1 sw.2)
      (fun e => by rw [fastUn_toInt, h]; cases safe <;> rfl) v
@[air_sem] theorem fastBins_add : runLanes (fun p => fastBinLane fmt (.arith .add) p.1 p.2)
      ((v.lanes.toList.map (Value.expr fmt)).zip (w.lanes.toList.map (Value.expr fmt))) =
    StateT.lift (Value.ofVec (.expr fmt) <$> Vec.map2M Zig.Float.fastAdd v w) := runLanes₂_lift (fun _ _ => fastBin_add ..) v w
@[air_sem] theorem fastBins_sub : runLanes (fun p => fastBinLane fmt (.arith .sub) p.1 p.2)
      ((v.lanes.toList.map (Value.expr fmt)).zip (w.lanes.toList.map (Value.expr fmt))) =
    StateT.lift (Value.ofVec (.expr fmt) <$> Vec.map2M Zig.Float.fastSub v w) := runLanes₂_lift (fun _ _ => fastBin_sub ..) v w
@[air_sem] theorem fastBins_mul : runLanes (fun p => fastBinLane fmt (.arith .mul) p.1 p.2)
      ((v.lanes.toList.map (Value.expr fmt)).zip (w.lanes.toList.map (Value.expr fmt))) =
    StateT.lift (Value.ofVec (.expr fmt) <$> Vec.map2M Zig.Float.fastMul v w) := runLanes₂_lift (fun _ _ => fastBin_mul ..) v w
@[air_sem] theorem fastBins_quot : runLanes (fun p => fastBinLane fmt (.quot) p.1 p.2)
      ((v.lanes.toList.map (Value.expr fmt)).zip (w.lanes.toList.map (Value.expr fmt))) =
    StateT.lift (Value.ofVec (.expr fmt) <$> Vec.map2M Zig.Float.fastDiv v w) := runLanes₂_lift (fun _ _ => fastBin_quot ..) v w
@[air_sem] theorem fastBins_divTrunc : runLanes (fun p => fastBinLane fmt (.div .divTrunc) p.1 p.2)
      ((v.lanes.toList.map (Value.expr fmt)).zip (w.lanes.toList.map (Value.expr fmt))) =
    Value.ofVec (.expr fmt) <$> Vec.mapM (fun x => Zig.Float.fastDivTrunc x.1 x.2) (Vec.map2 Prod.mk v w) :=
  runLanes₂_vec (fun _ _ => fastBin_divTrunc ..) v w
@[air_sem] theorem fastBins_divFloor : runLanes (fun p => fastBinLane fmt (.div .divFloor) p.1 p.2)
      ((v.lanes.toList.map (Value.expr fmt)).zip (w.lanes.toList.map (Value.expr fmt))) =
    Value.ofVec (.expr fmt) <$> Vec.mapM (fun x => Zig.Float.fastDivFloor x.1 x.2) (Vec.map2 Prod.mk v w) :=
  runLanes₂_vec (fun _ _ => fastBin_divFloor ..) v w
@[air_sem] theorem fastBins_divCeil : runLanes (fun p => fastBinLane fmt (.div .divCeil) p.1 p.2)
      ((v.lanes.toList.map (Value.expr fmt)).zip (w.lanes.toList.map (Value.expr fmt))) =
    Value.ofVec (.expr fmt) <$> Vec.mapM (fun x => Zig.Float.fastDivCeil x.1 x.2) (Vec.map2 Prod.mk v w) :=
  runLanes₂_vec (fun _ _ => fastBin_divCeil ..) v w
@[air_sem] theorem fastBins_divExact : runLanes (fun p => fastBinLane fmt (.div .divExact) p.1 p.2)
      ((v.lanes.toList.map (Value.expr fmt)).zip (w.lanes.toList.map (Value.expr fmt))) =
    Value.ofVec (.expr fmt) <$> Vec.mapM (fun x => Zig.Float.fastDivExact x.1 x.2) (Vec.map2 Prod.mk v w) :=
  runLanes₂_vec (fun _ _ => fastBin_divExact ..) v w
@[air_sem] theorem fastBins_rem : runLanes (fun p => fastBinLane fmt (.div .rem) p.1 p.2)
      ((v.lanes.toList.map (Value.expr fmt)).zip (w.lanes.toList.map (Value.expr fmt))) =
    Value.ofVec (.expr fmt) <$> Vec.mapM (fun x => Zig.Float.fastRem x.1 x.2) (Vec.map2 Prod.mk v w) :=
  runLanes₂_vec (fun _ _ => fastBin_rem ..) v w
@[air_sem] theorem fastBins_mod : runLanes (fun p => fastBinLane fmt (.div .mod) p.1 p.2)
      ((v.lanes.toList.map (Value.expr fmt)).zip (w.lanes.toList.map (Value.expr fmt))) =
    Value.ofVec (.expr fmt) <$> Vec.mapM (fun x => Zig.Float.fastMod x.1 x.2) (Vec.map2 Prod.mk v w) :=
  runLanes₂_vec (fun _ _ => fastBin_mod ..) v w
@[air_sem] theorem fastBins_lt : runLanes (fun p => fastBinLane fmt (.cmp .lt) p.1 p.2)
      ((v.lanes.toList.map (Value.expr fmt)).zip (w.lanes.toList.map (Value.expr fmt))) =
    Value.ofVec .bool <$> Vec.mapM (fun x => Zig.Float.fastCmp Zig.Float.lt x.1 x.2) (Vec.map2 Prod.mk v w) :=
  runLanes₂_vec (fun _ _ => fastBin_lt ..) v w
@[air_sem] theorem fastBins_le : runLanes (fun p => fastBinLane fmt (.cmp .le) p.1 p.2)
      ((v.lanes.toList.map (Value.expr fmt)).zip (w.lanes.toList.map (Value.expr fmt))) =
    Value.ofVec .bool <$> Vec.mapM (fun x => Zig.Float.fastCmp Zig.Float.le x.1 x.2) (Vec.map2 Prod.mk v w) :=
  runLanes₂_vec (fun _ _ => fastBin_le ..) v w
@[air_sem] theorem fastBins_gt : runLanes (fun p => fastBinLane fmt (.cmp .gt) p.1 p.2)
      ((v.lanes.toList.map (Value.expr fmt)).zip (w.lanes.toList.map (Value.expr fmt))) =
    Value.ofVec .bool <$> Vec.mapM (fun x => Zig.Float.fastCmp Zig.Float.gt x.1 x.2) (Vec.map2 Prod.mk v w) :=
  runLanes₂_vec (fun _ _ => fastBin_gt ..) v w
@[air_sem] theorem fastBins_ge : runLanes (fun p => fastBinLane fmt (.cmp .ge) p.1 p.2)
      ((v.lanes.toList.map (Value.expr fmt)).zip (w.lanes.toList.map (Value.expr fmt))) =
    Value.ofVec .bool <$> Vec.mapM (fun x => Zig.Float.fastCmp Zig.Float.ge x.1 x.2) (Vec.map2 Prod.mk v w) :=
  runLanes₂_vec (fun _ _ => fastBin_ge ..) v w
@[air_sem] theorem fastBins_eq : runLanes (fun p => fastBinLane fmt (.cmp .eq) p.1 p.2)
      ((v.lanes.toList.map (Value.expr fmt)).zip (w.lanes.toList.map (Value.expr fmt))) =
    Value.ofVec .bool <$> Vec.mapM (fun x => Zig.Float.fastCmp Zig.Float.eq x.1 x.2) (Vec.map2 Prod.mk v w) :=
  runLanes₂_vec (fun _ _ => fastBin_eq ..) v w
@[air_sem] theorem fastBins_ne : runLanes (fun p => fastBinLane fmt (.cmp .ne) p.1 p.2)
      ((v.lanes.toList.map (Value.expr fmt)).zip (w.lanes.toList.map (Value.expr fmt))) =
    Value.ofVec .bool <$> Vec.mapM (fun x => Zig.Float.fastCmp Zig.Float.ne x.1 x.2) (Vec.map2 Prod.mk v w) :=
  runLanes₂_vec (fun _ _ => fastBin_ne ..) v w

/-! ## `@reduce` -/

theorem fastReduce_vec (op : ReduceOp) (hn : 0 < n) : fastReduce fmt op n (.ofVec (.expr fmt) v) =
    match fastReduce? op v.lanes[0]! v.lanes.toList.tail with
    | some x => Value.expr fmt <$> x
    | none => StateT.lift stuck := by
  have hm : ∀ l : List (FExpr fmt), ((l.map (Value.expr fmt)).mapM fun w => w.asExpr fmt) = pure l := fun l => by
    induction l with
    | nil => rfl
    | cons e l ih => rw [List.map_cons, List.mapM_cons, asExpr_expr, ih]; rfl
  have h0 : v.lanes.toList = v.lanes[0]! :: v.lanes.toList.tail := by
    have hl : v.lanes.toList.length = n := by simp
    cases h : v.lanes.toList with
    | nil => rw [h] at hl; simp at hl; omega
    | cons e l =>
      have : v.lanes[0]! = v.lanes.toList[0]! := by simp [hn]
      rw [this, h]; rfl
  simp only [fastReduce, lanes_ofVec, pure_bind, hm, lift_pure_mem]
  generalize v.lanes[0]! = e at *
  generalize v.lanes.toList.tail = es at *
  rw [h0]
  cases op <;> rfl

variable (hn : 0 < n)
include hn
@[air_sem] theorem fastReduce_add : fastReduce fmt .add n (.ofVec (.expr fmt) v) =
    StateT.lift (Value.expr fmt <$> Zig.Float.fastReduceAdd v.lanes[0]! v.lanes.toList.tail) := by
  rw [fastReduce_vec v .add hn, lift_map]; rfl
@[air_sem] theorem fastReduce_mul : fastReduce fmt .mul n (.ofVec (.expr fmt) v) =
    StateT.lift (Value.expr fmt <$> Zig.Float.fastReduceMul v.lanes[0]! v.lanes.toList.tail) := by
  rw [fastReduce_vec v .mul hn, lift_map]; rfl
@[air_sem] theorem fastReduce_min : fastReduce fmt .min n (.ofVec (.expr fmt) v) =
    Value.expr fmt <$> Zig.Float.fastReduceMin v.lanes[0]! v.lanes.toList.tail := fastReduce_vec v .min hn
@[air_sem] theorem fastReduce_max : fastReduce fmt .max n (.ofVec (.expr fmt) v) =
    Value.expr fmt <$> Zig.Float.fastReduceMax v.lanes[0]! v.lanes.toList.tail := fastReduce_vec v .max hn
end

@[air_sem] theorem toVec_expr {fmt : FloatFmt} {n : Nat} (v : Vec (FExpr fmt) n) :
    (Value.ofVec (.expr fmt) v).toVec n (Value.toExpr fmt) = v := toVec_ofVec (toExpr_expr fmt) v

@[air_sem ↓] theorem valOk_vecExpr {fmt : FloatFmt} {n : Nat} {c : TyId} (v : Vec (FExpr fmt) n) :
    valOk (.vector n c) (Value.ofVec (.expr fmt) v) = true := valOk_ofVec (fun _ => rfl) v

theorem valOk_expr {k : Nat} {fmt : FloatFmt} {v : Value} (h : valOk (.floatExpr k) v = true)
    (hf : floatFmt? k = some fmt) : v = .expr fmt (v.toExpr fmt) := by
  cases v with
  | expr fmt' e =>
    simp only [valOk, hf, beq_iff_eq, Option.some.injEq] at h
    subst h
    simp [Value.toExpr]
  | _ => simp [valOk] at h

end Cert
end Air2Lean.Sem
