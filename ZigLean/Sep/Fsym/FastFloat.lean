import ZigLean.Float.FastOpsLemmas
import ZigLean.Sep.Alloc.Wrappers
import ZigLean.Sep.Fsym.Lanes

/-!
# Rules of fast-math operations (`ZigLean/Float/FastOps.lean`, F03)

A flagged operation gives its expression and the fact that it `Fits`; that is its only premise. A use
(`Float.fastObserve`) gives **some** permitted result: the walk cannot learn which one, so what it
proves holds for every association, commutation and contraction. A second use of the same value
gives another one. A flagged comparison compares two such results, so a walk that needs its outcome
has to decide it by the envelopes (`gt_of_error`, `lt_of_error`), else it takes both branches.

A rounded quotient, a remainder, a minimum and `@intFromFloat` use their operands: the post names the
floats that they saw. Their premises are facts of the envelopes (a divisor that cannot be zero, an
integer range), so they hold for every permitted result.

A vector operation has the premises and the facts of its lanes (`vecFastAdd`, ..., by `Lanes.lean`).

The rules are about the model. For native code they need the premise MTH-09
(`ZigLean/Float/FastOps.lean`, Premise), which the translator checks and a claim over its output lists.
-/

namespace Zig

open FAssn

variable {fmt : FloatFmt} {P : FAssn}

namespace FTotalTriple

private theorem fastFit_step {e : FExpr fmt} (h : e.Fits) :
    FTotalTriple P (StateT.lift (Float.fastFit e) : MemM (FExpr fmt)) (fun r => ⟪r = e ∧ e.Fits⟫ ⋆ P) := by
  rw [Float.fastFit_ok h]
  exact (FTotalTriple.ret _).pre fun _ hp => sep_lift.mpr ⟨⟨rfl, h⟩, hp⟩

@[fsym] theorem fastAdd {a b : FExpr fmt} (h : (FExpr.add a b).Fits) :
    FTotalTriple P (StateT.lift (Float.fastAdd a b) : MemM (FExpr fmt))
      (fun r => ⟪r = .add a b ∧ (FExpr.add a b).Fits⟫ ⋆ P) := fastFit_step h

@[fsym] theorem fastSub {a b : FExpr fmt} (h : (FExpr.sub a b).Fits) :
    FTotalTriple P (StateT.lift (Float.fastSub a b) : MemM (FExpr fmt))
      (fun r => ⟪r = .sub a b ∧ (FExpr.sub a b).Fits⟫ ⋆ P) := fastFit_step h

@[fsym] theorem fastMul {a b : FExpr fmt} (h : (FExpr.mul a b).Fits) :
    FTotalTriple P (StateT.lift (Float.fastMul a b) : MemM (FExpr fmt))
      (fun r => ⟪r = .mul a b ∧ (FExpr.mul a b).Fits⟫ ⋆ P) := fastFit_step h

@[fsym] theorem fastNeg {a : FExpr fmt} (h : a.Fits) :
    FTotalTriple P (StateT.lift (Float.fastNeg a) : MemM (FExpr fmt))
      (fun r => ⟪r = .neg a ∧ (FExpr.neg a).Fits⟫ ⋆ P) := fastFit_step (e := .neg a) h

@[fsym] theorem fastDiv {a b : FExpr fmt} (h : (FExpr.div a b).Fits) :
    FTotalTriple P (StateT.lift (Float.fastDiv a b) : MemM (FExpr fmt))
      (fun r => ⟪r = .div a b ∧ (FExpr.div a b).Fits⟫ ⋆ P) := fastFit_step h

@[fsym] theorem fastReduceAdd {e : FExpr fmt} {es : List (FExpr fmt)} (h : (es.foldl .add e).Fits) :
    FTotalTriple P (StateT.lift (Float.fastReduceAdd e es) : MemM (FExpr fmt))
      (fun r => ⟪r = es.foldl .add e ∧ (es.foldl .add e).Fits⟫ ⋆ P) := fastFit_step h

@[fsym] theorem fastReduceMul {e : FExpr fmt} {es : List (FExpr fmt)} (h : (es.foldl .mul e).Fits) :
    FTotalTriple P (StateT.lift (Float.fastReduceMul e es) : MemM (FExpr fmt))
      (fun r => ⟪r = es.foldl .mul e ∧ (es.foldl .mul e).Fits⟫ ⋆ P) := fastFit_step h

/-- **A use of a flagged value** sees some permitted result. -/
@[fsym] theorem fastObserve {e : FExpr fmt} (h : e.Fits) :
    FTotalTriple P (Float.fastObserve e) (fun r => ⟪e.Permitted r⟫ ⋆ P) :=
  (returnAddress (P := P)).bind fun _ => (returnAddress (P := P)).bind fun _ =>
    (FTotalTriple.ret _).pre fun _ hp => sep_lift.mpr ⟨FExpr.pick_permitted h _, hp⟩

/-- A weaker fact about the result. -/
private theorem weaken {α : Type} {φ ψ : α → Prop} {c : MemM α} (hc : FTotalTriple P c (fun r => ⟪φ r⟫ ⋆ P))
    (h : ∀ v, φ v → ψ v) : FTotalTriple P c (fun r => ⟪ψ r⟫ ⋆ P) :=
  hc.post fun v _ hr => have ⟨h1, h2⟩ := sep_lift.mp hr; sep_lift.mpr ⟨h v h1, h2⟩

/-- The check that an expression fits, then the rest. -/
private theorem fit {β : Type} {e : FExpr fmt} {f : FExpr fmt → MemM β} {Q : β → FAssn} (h : e.Fits)
    (hf : FTotalTriple P (f e) Q) : FTotalTriple P (liftM (Float.fastFit e) >>= f) Q := by
  rw [Float.fastFit_ok h]
  exact hf

/-- **A flagged comparison** compares some permitted results of its operands, which cannot both be zero. -/
@[fsym] theorem fastCmp {op : Float fmt → Float fmt → Bool} {a b : FExpr fmt} (ha : a.Fits) (hb : b.Fits)
    (h0 : a.err < a.real.abs ∨ b.err < b.real.abs) :
    FTotalTriple P (Float.fastCmp op a b)
      (fun r => ⟪∃ x y, a.Permitted x ∧ b.Permitted y ∧ r = op x y⟫ ⋆ P) := by
  refine fit ha <| fit hb ?_
  rw [ite_eq_right (show ¬a.BothZero b from fun h => h0.elim (Rat.not_lt.mpr h.1) (Rat.not_lt.mpr h.2))]
  exact andThen (fastObserve ha) fun x hx => andThen (fastObserve hb) fun y hy => done ⟨x, y, hx, hy, rfl⟩

/-! ### Rounded quotients -/

private theorem fastDivRound {f : Float fmt → Float fmt} {g : Rat → Int}
    (hf : ∀ {x : Float fmt} {q : Rat}, x.toRat? = some q → (f x).toRat? = some (g q : Rat)) {a b : FExpr fmt}
    (h : (FExpr.div a b).Fits) :
    FTotalTriple P (Float.fastDivRound f a b)
      (fun r => ⟪∃ x, (FExpr.div a b).Permitted x ∧ r = .leaf (f x) ∧ r.Fits⟫ ⋆ P) :=
  fit h <| andThen (fastObserve h) fun x hx => have ⟨_, hq, _⟩ := hx
    done ⟨x, hx, rfl, FExpr.fits_leaf (hf hq)⟩

/-- **A flagged `@divTrunc`** truncates some permitted quotient (`toRat?_trunc`): next to an integer, either
neighbour. -/
@[fsym] theorem fastDivTrunc {a b : FExpr fmt} (h : (FExpr.div a b).Fits) :
    FTotalTriple P (Float.fastDivTrunc a b)
      (fun r => ⟪∃ x, (FExpr.div a b).Permitted x ∧ r = .leaf x.trunc ∧ r.Fits⟫ ⋆ P) :=
  fastDivRound toRat?_trunc h

@[fsym] theorem fastDivFloor {a b : FExpr fmt} (h : (FExpr.div a b).Fits) :
    FTotalTriple P (Float.fastDivFloor a b)
      (fun r => ⟪∃ x, (FExpr.div a b).Permitted x ∧ r = .leaf x.floor ∧ r.Fits⟫ ⋆ P) :=
  fastDivRound toRat?_floor h

@[fsym] theorem fastDivCeil {a b : FExpr fmt} (h : (FExpr.div a b).Fits) :
    FTotalTriple P (Float.fastDivCeil a b)
      (fun r => ⟪∃ x, (FExpr.div a b).Permitted x ∧ r = .leaf x.ceil ∧ r.Fits⟫ ⋆ P) :=
  fastDivRound toRat?_ceil h

/-- **A flagged `@divExact`** is the flagged quotient, not the exact one. -/
@[fsym] theorem fastDivExact {a b : FExpr fmt} (h : (FExpr.div a b).Fits)
    (hq : ∀ x y, a.Permitted x → b.Permitted y → Float.exactQuotient x y (x.div y) = true) :
    FTotalTriple P (Float.fastDivExact a b)
      (fun r => ⟪r = .div a b ∧ (FExpr.div a b).Fits⟫ ⋆ P) := by
  refine fit h <| andThen (fastObserve h.div.1) fun x hx => andThen (fastObserve h.div.2) fun y hy => ?_
  rw [ite_eq_left (hq x y hx hy)]
  exact done ⟨rfl, h⟩

/-! ### Remainders -/

/-- The value of a flagged remainder of `a` by the float `y`: the exact remainder of some permitted dividend,
or, for a power of two, the expression `a - t·y` for some permitted quotient truncated to `t`. -/
def _root_.Zig.FExpr.RemBy (a : FExpr fmt) (y : Float fmt) (r : FExpr fmt) : Prop :=
  (∃ x, a.Permitted x ∧ r = .leaf (x.rem y)) ∨
    y.isPow2 = true ∧ ∃ q, (FExpr.div a (.leaf y)).Permitted q ∧ r = .sub a (.mul (.leaf q.trunc) (.leaf y))

/-- The premise of a divisor `y` that is a power of two: the steps of `a - trunc(a / y)·y` fit. -/
def _root_.Zig.FExpr.RemFits (a : FExpr fmt) (y : Float fmt) : Prop :=
  y.isPow2 = true → (FExpr.div a (.leaf y)).Fits ∧
    ∀ q, (FExpr.div a (.leaf y)).Permitted q → (FExpr.sub a (.mul (.leaf q.trunc) (.leaf y))).Fits

private theorem fastRemBy {a : FExpr fmt} {y : Float fmt} {b : Rat} (ha : a.Fits) (hy : y.toRat? = some b)
    (h0 : b ≠ 0) (h : a.RemFits y) :
    FTotalTriple P (Float.fastRemBy a y) (fun r => ⟪a.RemBy y r ∧ r.Fits⟫ ⋆ P) := by
  have he : y.eq (Float.zero false) = false := by
    obtain ⟨_, _, _, hc, rfl⟩ := exists_finite_of_toRat? hy
    simp [Float.eq, hc, classify_zero, finiteToRat_zero, h0]
  unfold Float.fastRemBy
  rw [he]
  refine (returnAddress (P := P)).bind fun way => ?_
  split
  · next hw =>
    obtain ⟨hd, hs⟩ := h hw.1
    refine fit hd <| andThen (fastObserve hd) fun q hq => ?_
    exact weaken (fastSub (hs q hq)) fun _ ⟨e, hf⟩ => ⟨.inr ⟨hw.1, q, hq, e⟩, e ▸ hf⟩
  · refine andThen (fastObserve ha) fun x hx => ?_
    obtain ⟨p, hp, -⟩ := id hx
    exact done ⟨.inl ⟨x, hx, rfl⟩, FExpr.fits_leaf (toRat?_rem hp hy h0)⟩

/-- **A flagged `@rem`** is a remainder by some permitted divisor (`FExpr.RemBy`), whose envelope must exclude
zero. For a power of two the result may be as large as the divisor: natively `@rem(a / 3.0 - 1.0, 8.0)` is
`8.0` for `a = 51` (E7 of the audit). -/
@[fsym] theorem fastRem {a b : FExpr fmt} (ha : a.Fits) (hb : b.Fits) (h0 : b.err < b.real.abs)
    (h : ∀ y, b.Permitted y → a.RemFits y) :
    FTotalTriple P (Float.fastRem a b) (fun r => ⟪∃ y, b.Permitted y ∧ a.RemBy y r ∧ r.Fits⟫ ⋆ P) := by
  refine fit ha <| fit hb <| andThen (fastObserve hb) fun y hy => ?_
  obtain ⟨q, hq, -⟩ := id hy
  exact weaken (fastRemBy ha hq (hy.ne_zero h0 hq) (h y hy)) fun _ hr => ⟨y, hy, hr⟩

/-- **A flagged `@mod`** (LLVM backend): the remainder, or the remainder of the flagged sum `r + b` where a
use of `a` is negative. The sum and its remainder must fit for every remainder that can get there. -/
@[fsym] theorem fastMod {a b : FExpr fmt} (ha : a.Fits) (hb : b.Fits) (h0 : b.err < b.real.abs)
    (h : ∀ y, b.Permitted y → a.RemFits y)
    (hs : ∀ y r z, b.Permitted y → a.RemBy y r → a.Permitted z → z.lt (Float.zero false) = true →
      (FExpr.add r b).Fits ∧ ∀ y', b.Permitted y' → (FExpr.add r b).RemFits y') :
    FTotalTriple P (Float.fastMod a b)
      (fun s => ⟪s.Fits ∧ ∃ y r z, b.Permitted y ∧ a.RemBy y r ∧ a.Permitted z ∧
        (z.lt (Float.zero false) = false ∧ s = r ∨
          z.lt (Float.zero false) = true ∧ ∃ y', b.Permitted y' ∧ (FExpr.add r b).RemBy y' s)⟫ ⋆ P) := by
  refine andThen (fastRem ha hb h0 h) fun r ⟨y, hy, hr, hf⟩ => andThen (fastObserve ha) fun z hz => ?_
  split
  · next hneg =>
    obtain ⟨h1, h2⟩ := hs y r z hy hr hz hneg
    exact fit h1 <| weaken (fastRem h1 hb h0 h2) fun _ ⟨y', hy', hr', hf'⟩ =>
      ⟨hf', y, r, z, hy, hr, hz, .inr ⟨hneg, y', hy', hr'⟩⟩
  · next hneg => exact done ⟨hf, y, r, z, hy, hr, hz, .inl ⟨by simpa using hneg, rfl⟩⟩

/-! ### Reductions that pick a lane -/

private theorem fastObserveAll : ∀ {es : List (FExpr fmt)}, (∀ e ∈ es, e.Fits) →
    FTotalTriple P (Float.fastObserveAll es)
      (fun xs => ⟪xs.length = es.length ∧ ∀ p ∈ es.zip xs, p.1.Permitted p.2⟫ ⋆ P)
  | [], _ => done ⟨rfl, fun _ h => by cases h⟩
  | e :: es, h => by
    have he := h e (List.mem_cons_self ..)
    unfold Float.fastObserveAll
    refine fit he <| andThen (fastObserve he) fun x hx =>
      andThen (fastObserveAll fun e he => h e (List.mem_cons_of_mem _ he)) fun xs ⟨hl, hxs⟩ => ?_
    refine done ⟨by simp [hl], fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hx
    · exact hxs p hp

/-- Every float of a list that lanes permit is finite. -/
private theorem finite_of_zip : ∀ {es : List (FExpr fmt)} {xs : List (Float fmt)}, xs.length = es.length →
    (∀ p ∈ es.zip xs, p.1.Permitted p.2) → ∀ y ∈ xs, ∃ b, y.toRat? = some b
  | [], [], _, _, _, h => by cases h
  | _ :: _, [], hl, _, _, _ => by cases hl
  | [], _ :: _, hl, _, _, _ => by cases hl
  | e :: es, x :: xs, hl, h, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · obtain ⟨q, hq, -⟩ := h (e, y) (List.mem_cons_self ..)
      exact ⟨q, hq⟩
    · exact finite_of_zip (Nat.succ.inj hl) (fun p hp => h p (List.mem_cons_of_mem _ hp)) y hy

private theorem fastReducePick {op : Float fmt → Float fmt → Float fmt} {R : Rat → Rat → Prop}
    (hop : ∀ {x : Float fmt} {xs : List (Float fmt)}, (∀ y ∈ x :: xs, ∃ b, y.toRat? = some b) →
      ∃ m, (xs.foldl op x).toRat? = some m ∧ ∀ y ∈ x :: xs, ∃ b, y.toRat? = some b ∧ R m b)
    {e : FExpr fmt} {es : List (FExpr fmt)} (h : ∀ e' ∈ e :: es, e'.Fits) :
    FTotalTriple P (Float.fastReducePick op e es)
      (fun r => ⟪∃ x xs, e.Permitted x ∧ xs.length = es.length ∧ (∀ p ∈ es.zip xs, p.1.Permitted p.2) ∧
        r = .leaf (xs.foldl op x) ∧ r.Fits⟫ ⋆ P) := by
  have he := h e (List.mem_cons_self ..)
  refine fit he <| andThen (fastObserve he) fun x hx =>
    andThen (fastObserveAll fun e he => h e (List.mem_cons_of_mem _ he)) fun xs ⟨hl, hxs⟩ => ?_
  obtain ⟨m, hm, -⟩ := hop (x := x) (xs := xs) fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · obtain ⟨q, hq, -⟩ := hx; exact ⟨q, hq⟩
    · exact finite_of_zip hl hxs y hy
  exact done ⟨x, xs, hx, hl, hxs, rfl, FExpr.fits_leaf hm⟩

/-- **A flagged minimum of lanes**: the least of one use of each (`Float.foldl_min_least`). -/
@[fsym] theorem fastReduceMin {e : FExpr fmt} {es : List (FExpr fmt)} (h : ∀ e' ∈ e :: es, e'.Fits) :
    FTotalTriple P (Float.fastReduceMin e es)
      (fun r => ⟪∃ x xs, e.Permitted x ∧ xs.length = es.length ∧ (∀ p ∈ es.zip xs, p.1.Permitted p.2) ∧
        r = .leaf (xs.foldl Float.min x) ∧ r.Fits⟫ ⋆ P) := fastReducePick Float.foldl_min_least h

/-- **A flagged maximum of lanes** (`Float.foldl_max_greatest`). -/
@[fsym] theorem fastReduceMax {e : FExpr fmt} {es : List (FExpr fmt)} (h : ∀ e' ∈ e :: es, e'.Fits) :
    FTotalTriple P (Float.fastReduceMax e es)
      (fun r => ⟪∃ x xs, e.Permitted x ∧ xs.length = es.length ∧ (∀ p ∈ es.zip xs, p.1.Permitted p.2) ∧
        r = .leaf (xs.foldl Float.max x) ∧ r.Fits⟫ ⋆ P) := fastReducePick Float.foldl_max_greatest h

/-! ### `@intFromFloat` -/

private theorem truncated_eq {x : Float fmt} {q : Rat} (h : x.toRat? = some q) : x.truncated = truncRat q := by
  simp [Float.truncated, FExpr.leafVal, h]

/-- The envelope's two ends bound every use after truncation. -/
private theorem truncated_range {e : FExpr fmt} {x : Float fmt} {lo hi : Int} (hx : e.Permitted x)
    (hlo : lo ≤ truncRat (e.real - e.err)) (hhi : truncRat (e.real + e.err) ≤ hi) :
    lo ≤ x.truncated ∧ x.truncated ≤ hi := by
  obtain ⟨q, hq, h1, h2⟩ := hx
  have k1 := truncRat_mono (p := e.real - e.err) (q := q) (by grind)
  have k2 := truncRat_mono (p := q) (q := e.real + e.err) (by grind)
  rw [truncated_eq hq]
  omega

/-- **A flagged `@intFromFloat`** without a check: the range must hold for the whole envelope. -/
@[fsym] theorem fastToInt {s : Bool} {n : Nat} {e : FExpr fmt} (h : e.Fits)
    (hlo : intLo s n ≤ truncRat (e.real - e.err)) (hhi : truncRat (e.real + e.err) ≤ intHi s n) :
    FTotalTriple P (Float.fastToInt s n e)
      (fun r => ⟪∃ x, e.Permitted x ∧ r = BitVec.ofInt n x.truncated⟫ ⋆ P) := by
  refine fit h <| andThen (fastObserve h) fun x hx => ?_
  have hr := truncated_range hx hlo hhi
  obtain ⟨q, hq, -⟩ := id hx
  have e1 : x.toInt s n false = pure (BitVec.ofInt n x.truncated) := by
    rw [truncated_eq hq] at hr ⊢
    rw [toInt_of_toRat hq]
    simp [Int.not_lt.mpr hr.1, Int.not_lt.mpr hr.2]
  rw [e1]
  exact done ⟨x, hx, rfl⟩

/-- **A flagged `@intFromFloat` with its check**: the same, and the limits must be finite in the format. -/
@[fsym] theorem fastToIntSafe {s : Bool} {n : Nat} {e : FExpr fmt} (h : e.Fits)
    (hlim : (n : Int) - (if s then 1 else 0) ≤ fmt.emax)
    (hlo : intLo s n ≤ truncRat (e.real - e.err)) (hhi : truncRat (e.real + e.err) ≤ intHi s n) :
    FTotalTriple P (Float.fastToIntSafe s n e)
      (fun r => ⟪∃ x, e.Permitted x ∧ r = BitVec.ofInt n x.truncated⟫ ⋆ P) := by
  refine fit h ?_
  rw [ite_eq_right (show ¬ (n : Int) - (if s then 1 else 0) > fmt.emax by omega)]
  refine andThen (fastObserve h) fun x hx => andThen (fastObserve h) fun y hy => ?_
  have hx := truncated_range hx hlo hhi
  have hy := truncated_range hy hlo hhi
  rw [ite_eq_right (by omega)]
  exact fastToInt h hlo hhi

/-! ### Vectors

Each rule has the scalar rule's premises at every lane, and its facts at every lane. -/

variable {n : Nat} {a b : Vec (FExpr fmt) n}

/-- The value of an elementwise operation whose lanes fit. -/
private theorem vecPure {β : Type} {c : Result β} {v : β} {φ : Prop} (hc : c = pure v) (h : φ) :
    FTotalTriple P (StateT.lift c : MemM β) (fun r => ⟪r = v ∧ φ⟫ ⋆ P) := by
  rw [hc]
  exact (FTotalTriple.ret _).pre fun _ hp => sep_lift.mpr ⟨⟨rfl, h⟩, hp⟩

@[fsym] theorem vecFastAdd (h : ∀ i (hi : i < n), (FExpr.add a.lanes[i] b.lanes[i]).Fits) :
    FTotalTriple P (StateT.lift (Vec.map2M Float.fastAdd a b) : MemM (Vec (FExpr fmt) n))
      (fun r => ⟪r = Vec.map2 .add a b ∧ ∀ i (hi : i < n), (FExpr.add a.lanes[i] b.lanes[i]).Fits⟫ ⋆ P) :=
  vecPure (Vec.map2M_eq_pure fun i hi => Float.fastFit_ok (h i hi)) h

@[fsym] theorem vecFastSub (h : ∀ i (hi : i < n), (FExpr.sub a.lanes[i] b.lanes[i]).Fits) :
    FTotalTriple P (StateT.lift (Vec.map2M Float.fastSub a b) : MemM (Vec (FExpr fmt) n))
      (fun r => ⟪r = Vec.map2 .sub a b ∧ ∀ i (hi : i < n), (FExpr.sub a.lanes[i] b.lanes[i]).Fits⟫ ⋆ P) :=
  vecPure (Vec.map2M_eq_pure fun i hi => Float.fastFit_ok (h i hi)) h

@[fsym] theorem vecFastMul (h : ∀ i (hi : i < n), (FExpr.mul a.lanes[i] b.lanes[i]).Fits) :
    FTotalTriple P (StateT.lift (Vec.map2M Float.fastMul a b) : MemM (Vec (FExpr fmt) n))
      (fun r => ⟪r = Vec.map2 .mul a b ∧ ∀ i (hi : i < n), (FExpr.mul a.lanes[i] b.lanes[i]).Fits⟫ ⋆ P) :=
  vecPure (Vec.map2M_eq_pure fun i hi => Float.fastFit_ok (h i hi)) h

@[fsym] theorem vecFastDiv (h : ∀ i (hi : i < n), (FExpr.div a.lanes[i] b.lanes[i]).Fits) :
    FTotalTriple P (StateT.lift (Vec.map2M Float.fastDiv a b) : MemM (Vec (FExpr fmt) n))
      (fun r => ⟪r = Vec.map2 .div a b ∧ ∀ i (hi : i < n), (FExpr.div a.lanes[i] b.lanes[i]).Fits⟫ ⋆ P) :=
  vecPure (Vec.map2M_eq_pure fun i hi => Float.fastFit_ok (h i hi)) h

@[fsym] theorem vecFastNeg (h : ∀ i (hi : i < n), a.lanes[i].Fits) :
    FTotalTriple P (StateT.lift (Vec.mapM Float.fastNeg a) : MemM (Vec (FExpr fmt) n))
      (fun r => ⟪r = a.map .neg ∧ ∀ i (hi : i < n), (FExpr.neg a.lanes[i]).Fits⟫ ⋆ P) :=
  vecPure (Vec.mapM_eq_pure fun i hi => Float.fastFit_ok (e := .neg a.lanes[i]) (h i hi)) h

@[fsym] theorem vecFastObserve (h : ∀ i (hi : i < n), a.lanes[i].Fits) :
    FTotalTriple P (Vec.mapM Float.fastObserve a)
      (fun r => ⟪∀ i (hi : i < n), a.lanes[i].Permitted r.lanes[i]⟫ ⋆ P) :=
  vecMapM fun i hi => fastObserve (h i hi)

@[fsym] theorem vecFastCmp {op : Float fmt → Float fmt → Bool} (ha : ∀ i (hi : i < n), a.lanes[i].Fits)
    (hb : ∀ i (hi : i < n), b.lanes[i].Fits)
    (h0 : ∀ i (hi : i < n), a.lanes[i].err < a.lanes[i].real.abs ∨ b.lanes[i].err < b.lanes[i].real.abs) :
    FTotalTriple P (Vec.mapM (fun x => Float.fastCmp op x.1 x.2) (Vec.map2 Prod.mk a b))
      (fun r => ⟪∀ i (hi : i < n), ∃ x y, a.lanes[i].Permitted x ∧ b.lanes[i].Permitted y ∧
        r.lanes[i] = op x y⟫ ⋆ P) :=
  vecMapM₂ fun i hi => fastCmp (ha i hi) (hb i hi) (h0 i hi)

@[fsym] theorem vecFastDivTrunc (h : ∀ i (hi : i < n), (FExpr.div a.lanes[i] b.lanes[i]).Fits) :
    FTotalTriple P (Vec.mapM (fun x => Float.fastDivTrunc x.1 x.2) (Vec.map2 Prod.mk a b))
      (fun r => ⟪∀ i (hi : i < n), ∃ x, (FExpr.div a.lanes[i] b.lanes[i]).Permitted x ∧
        r.lanes[i] = .leaf x.trunc ∧ r.lanes[i].Fits⟫ ⋆ P) :=
  vecMapM₂ fun i hi => fastDivTrunc (h i hi)

@[fsym] theorem vecFastDivFloor (h : ∀ i (hi : i < n), (FExpr.div a.lanes[i] b.lanes[i]).Fits) :
    FTotalTriple P (Vec.mapM (fun x => Float.fastDivFloor x.1 x.2) (Vec.map2 Prod.mk a b))
      (fun r => ⟪∀ i (hi : i < n), ∃ x, (FExpr.div a.lanes[i] b.lanes[i]).Permitted x ∧
        r.lanes[i] = .leaf x.floor ∧ r.lanes[i].Fits⟫ ⋆ P) :=
  vecMapM₂ fun i hi => fastDivFloor (h i hi)

@[fsym] theorem vecFastDivCeil (h : ∀ i (hi : i < n), (FExpr.div a.lanes[i] b.lanes[i]).Fits) :
    FTotalTriple P (Vec.mapM (fun x => Float.fastDivCeil x.1 x.2) (Vec.map2 Prod.mk a b))
      (fun r => ⟪∀ i (hi : i < n), ∃ x, (FExpr.div a.lanes[i] b.lanes[i]).Permitted x ∧
        r.lanes[i] = .leaf x.ceil ∧ r.lanes[i].Fits⟫ ⋆ P) :=
  vecMapM₂ fun i hi => fastDivCeil (h i hi)

@[fsym] theorem vecFastDivExact (h : ∀ i (hi : i < n), (FExpr.div a.lanes[i] b.lanes[i]).Fits)
    (hq : ∀ i (hi : i < n), ∀ x y, a.lanes[i].Permitted x → b.lanes[i].Permitted y →
      Float.exactQuotient x y (x.div y) = true) :
    FTotalTriple P (Vec.mapM (fun x => Float.fastDivExact x.1 x.2) (Vec.map2 Prod.mk a b))
      (fun r => ⟪∀ i (hi : i < n), r.lanes[i] = .div a.lanes[i] b.lanes[i] ∧
        (FExpr.div a.lanes[i] b.lanes[i]).Fits⟫ ⋆ P) :=
  vecMapM₂ fun i hi => fastDivExact (h i hi) (hq i hi)

@[fsym] theorem vecFastRem (ha : ∀ i (hi : i < n), a.lanes[i].Fits) (hb : ∀ i (hi : i < n), b.lanes[i].Fits)
    (h0 : ∀ i (hi : i < n), b.lanes[i].err < b.lanes[i].real.abs)
    (h : ∀ i (hi : i < n), ∀ y, b.lanes[i].Permitted y → a.lanes[i].RemFits y) :
    FTotalTriple P (Vec.mapM (fun x => Float.fastRem x.1 x.2) (Vec.map2 Prod.mk a b))
      (fun r => ⟪∀ i (hi : i < n), ∃ y, b.lanes[i].Permitted y ∧ a.lanes[i].RemBy y r.lanes[i] ∧
        r.lanes[i].Fits⟫ ⋆ P) :=
  vecMapM₂ fun i hi => fastRem (ha i hi) (hb i hi) (h0 i hi) (h i hi)

@[fsym] theorem vecFastMod (ha : ∀ i (hi : i < n), a.lanes[i].Fits) (hb : ∀ i (hi : i < n), b.lanes[i].Fits)
    (h0 : ∀ i (hi : i < n), b.lanes[i].err < b.lanes[i].real.abs)
    (h : ∀ i (hi : i < n), ∀ y, b.lanes[i].Permitted y → a.lanes[i].RemFits y)
    (hs : ∀ i (hi : i < n), ∀ y r z, b.lanes[i].Permitted y → a.lanes[i].RemBy y r → a.lanes[i].Permitted z →
      z.lt (Float.zero false) = true → (FExpr.add r b.lanes[i]).Fits ∧
        ∀ y', b.lanes[i].Permitted y' → (FExpr.add r b.lanes[i]).RemFits y') :
    FTotalTriple P (Vec.mapM (fun x => Float.fastMod x.1 x.2) (Vec.map2 Prod.mk a b))
      (fun s => ⟪∀ i (hi : i < n), s.lanes[i].Fits ∧ ∃ y r z, b.lanes[i].Permitted y ∧ a.lanes[i].RemBy y r ∧
        a.lanes[i].Permitted z ∧ (z.lt (Float.zero false) = false ∧ s.lanes[i] = r ∨
          z.lt (Float.zero false) = true ∧
            ∃ y', b.lanes[i].Permitted y' ∧ (FExpr.add r b.lanes[i]).RemBy y' s.lanes[i])⟫ ⋆ P) :=
  vecMapM₂ fun i hi => fastMod (ha i hi) (hb i hi) (h0 i hi) (h i hi) (hs i hi)

@[fsym] theorem vecFastToInt {s : Bool} {w : Nat} (h : ∀ i (hi : i < n), a.lanes[i].Fits)
    (hlo : ∀ i (hi : i < n), intLo s w ≤ truncRat (a.lanes[i].real - a.lanes[i].err))
    (hhi : ∀ i (hi : i < n), truncRat (a.lanes[i].real + a.lanes[i].err) ≤ intHi s w) :
    FTotalTriple P (Vec.mapM (Float.fastToInt s w) a)
      (fun r => ⟪∀ i (hi : i < n), ∃ x, a.lanes[i].Permitted x ∧
        r.lanes[i] = BitVec.ofInt w x.truncated⟫ ⋆ P) :=
  vecMapM fun i hi => fastToInt (h i hi) (hlo i hi) (hhi i hi)

@[fsym] theorem vecFastToIntSafe {s : Bool} {w : Nat} (h : ∀ i (hi : i < n), a.lanes[i].Fits)
    (hlim : (w : Int) - (if s then 1 else 0) ≤ fmt.emax)
    (hlo : ∀ i (hi : i < n), intLo s w ≤ truncRat (a.lanes[i].real - a.lanes[i].err))
    (hhi : ∀ i (hi : i < n), truncRat (a.lanes[i].real + a.lanes[i].err) ≤ intHi s w) :
    FTotalTriple P (Vec.mapM (Float.fastToIntSafe s w) a)
      (fun r => ⟪∀ i (hi : i < n), ∃ x, a.lanes[i].Permitted x ∧
        r.lanes[i] = BitVec.ofInt w x.truncated⟫ ⋆ P) :=
  vecMapM fun i hi => fastToIntSafe (h i hi) hlim (hlo i hi) (hhi i hi)

end FTotalTriple

/-! ### In a thread

An operation reads the oracle's words, not the record or a byte, so it is local; so are its lanes. -/

namespace ThreadLocal

variable {β : Type} {n : Nat} {a b : FExpr fmt} {u v : Vec (FExpr fmt) n}

private theorem returnAddress_bind {k : BitVec 64 → MemM β} (hk : ∀ v, ThreadLocal P (k v)) :
    ThreadLocal P (Zig.returnAddress >>= k) :=
  bind_of returnAddress (Q := fun _ => P) FTotalTriple.returnAddress.toPartial hk

theorem fastObserve_bind {k : Float fmt → MemM β} (hk : ∀ v, ThreadLocal P (k v)) :
    ThreadLocal P (Float.fastObserve a >>= k) := by
  refine bind_of (bind_of returnAddress FTotalTriple.returnAddress.toPartial fun _ => arbitraryWord_map _)
    (Q := fun _ => P) ?_ hk
  exact ((FTotalTriple.returnAddress (P := P)).bind fun _ => (FTotalTriple.returnAddress (P := P)).bind fun _ =>
    FTotalTriple.ret (Q := fun _ => P) _).toPartial

theorem fastCmp_bind {op : Float fmt → Float fmt → Bool} {k : Bool → MemM β} (hk : ∀ v, ThreadLocal P (k v)) :
    ThreadLocal P (Float.fastCmp op a b >>= k) :=
  bind_bind <| liftR_bind fun _ => bind_bind <| liftR_bind fun _ => ite_bind (throw_bind _ hk) <|
    bind_bind <| fastObserve_bind fun _ => bind_bind <| fastObserve_bind fun _ => of_pure_bind (hk _)

theorem fastDivRound_bind {f : Float fmt → Float fmt} {k : FExpr fmt → MemM β} (hk : ∀ v, ThreadLocal P (k v)) :
    ThreadLocal P (Float.fastDivRound f a b >>= k) :=
  bind_bind <| liftR_bind fun _ => bind_bind <| fastObserve_bind fun _ => of_pure_bind (hk _)

theorem fastDivExact_bind {k : FExpr fmt → MemM β} (hk : ∀ v, ThreadLocal P (k v)) :
    ThreadLocal P (Float.fastDivExact a b >>= k) :=
  bind_bind <| liftR_bind fun _ => bind_bind <| fastObserve_bind fun _ => bind_bind <| fastObserve_bind fun _ =>
    ite_bind (of_pure_bind (hk _)) (throw_bind _ hk)

private theorem fastRemBy_bind {y : Float fmt} {k : FExpr fmt → MemM β} (hk : ∀ v, ThreadLocal P (k v)) :
    ThreadLocal P (Float.fastRemBy a y >>= k) :=
  ite_bind (throw_bind _ hk) <| bind_bind <| returnAddress_bind fun _ => ite_bind
    (bind_bind <| liftR_bind fun _ => bind_bind <| fastObserve_bind fun _ => liftR_bind hk)
    (bind_bind <| fastObserve_bind fun _ => of_pure_bind (hk _))

theorem fastRem_bind {k : FExpr fmt → MemM β} (hk : ∀ v, ThreadLocal P (k v)) :
    ThreadLocal P (Float.fastRem a b >>= k) :=
  bind_bind <| liftR_bind fun _ => bind_bind <| liftR_bind fun _ => bind_bind <| fastObserve_bind fun _ =>
    fastRemBy_bind hk

theorem fastMod_bind {k : FExpr fmt → MemM β} (hk : ∀ v, ThreadLocal P (k v)) :
    ThreadLocal P (Float.fastMod a b >>= k) :=
  bind_bind <| fastRem_bind fun _ => bind_bind <| fastObserve_bind fun _ =>
    ite_bind (bind_bind <| liftR_bind fun _ => fastRem_bind hk) (of_pure_bind (hk _))

private theorem fastObserveAll_bind : ∀ {es : List (FExpr fmt)} {k : List (Float fmt) → MemM β},
    (∀ v, ThreadLocal P (k v)) → ThreadLocal P (Float.fastObserveAll es >>= k)
  | [], _, hk => of_pure_bind (hk _)
  | _ :: _, _, hk => bind_bind <| liftR_bind fun _ => bind_bind <| fastObserve_bind fun _ =>
    bind_bind <| fastObserveAll_bind fun _ => of_pure_bind (hk _)

private theorem fastReducePick {op : Float fmt → Float fmt → Float fmt} {es : List (FExpr fmt)} :
    ThreadLocal P (Float.fastReducePick op a es) :=
  liftR_bind fun _ => fastObserve_bind fun _ => fastObserveAll_bind fun _ => pure _

theorem fastToInt_bind {s : Bool} {w : Nat} {k : BitVec w → MemM β} (hk : ∀ v, ThreadLocal P (k v)) :
    ThreadLocal P (Float.fastToInt s w a >>= k) :=
  bind_bind <| liftR_bind fun _ => bind_bind <| fastObserve_bind fun _ => liftR_bind hk

theorem fastToIntSafe_bind {s : Bool} {w : Nat} {k : BitVec w → MemM β} (hk : ∀ v, ThreadLocal P (k v)) :
    ThreadLocal P (Float.fastToIntSafe s w a >>= k) :=
  bind_bind <| liftR_bind fun _ => ite_bind (throw_bind _ hk) <| bind_bind <| fastObserve_bind fun _ =>
    bind_bind <| fastObserve_bind fun _ => ite_bind (throw_bind _ hk) (fastToInt_bind hk)

theorem fastObserve : ThreadLocal P (Float.fastObserve a) := of_bind (fastObserve_bind fun _ => pure _)
theorem fastCmp {op : Float fmt → Float fmt → Bool} : ThreadLocal P (Float.fastCmp op a b) :=
  of_bind (fastCmp_bind fun _ => pure _)
theorem fastDivTrunc : ThreadLocal P (Float.fastDivTrunc a b) := of_bind (fastDivRound_bind fun _ => pure _)
theorem fastDivFloor : ThreadLocal P (Float.fastDivFloor a b) := of_bind (fastDivRound_bind fun _ => pure _)
theorem fastDivCeil : ThreadLocal P (Float.fastDivCeil a b) := of_bind (fastDivRound_bind fun _ => pure _)
theorem fastDivExact : ThreadLocal P (Float.fastDivExact a b) := of_bind (fastDivExact_bind fun _ => pure _)
theorem fastRem : ThreadLocal P (Float.fastRem a b) := of_bind (fastRem_bind fun _ => pure _)
theorem fastMod : ThreadLocal P (Float.fastMod a b) := of_bind (fastMod_bind fun _ => pure _)
theorem fastReduceMin {es : List (FExpr fmt)} : ThreadLocal P (Float.fastReduceMin a es) := fastReducePick
theorem fastReduceMax {es : List (FExpr fmt)} : ThreadLocal P (Float.fastReduceMax a es) := fastReducePick
theorem fastToInt {s : Bool} {w : Nat} : ThreadLocal P (Float.fastToInt s w a) :=
  of_bind (fastToInt_bind fun _ => pure _)
theorem fastToIntSafe {s : Bool} {w : Nat} : ThreadLocal P (Float.fastToIntSafe s w a) :=
  of_bind (fastToIntSafe_bind fun _ => pure _)

theorem vecFastObserve : ThreadLocal P (Vec.mapM Float.fastObserve v) :=
  of_bind (vecMapM_bind (fun _ => fastObserve_bind) fun _ => pure _)
theorem vecFastCmp {op : Float fmt → Float fmt → Bool} :
    ThreadLocal P (Vec.mapM (fun x => Float.fastCmp op x.1 x.2) (Vec.map2 Prod.mk u v)) :=
  of_bind (vecMapM_bind (fun _ => fastCmp_bind) fun _ => pure _)
theorem vecFastDivTrunc :
    ThreadLocal P (Vec.mapM (fun x => Float.fastDivTrunc x.1 x.2) (Vec.map2 Prod.mk u v)) :=
  of_bind (vecMapM_bind (fun _ => fastDivRound_bind) fun _ => pure _)
theorem vecFastDivFloor :
    ThreadLocal P (Vec.mapM (fun x => Float.fastDivFloor x.1 x.2) (Vec.map2 Prod.mk u v)) :=
  of_bind (vecMapM_bind (fun _ => fastDivRound_bind) fun _ => pure _)
theorem vecFastDivCeil :
    ThreadLocal P (Vec.mapM (fun x => Float.fastDivCeil x.1 x.2) (Vec.map2 Prod.mk u v)) :=
  of_bind (vecMapM_bind (fun _ => fastDivRound_bind) fun _ => pure _)
theorem vecFastDivExact :
    ThreadLocal P (Vec.mapM (fun x => Float.fastDivExact x.1 x.2) (Vec.map2 Prod.mk u v)) :=
  of_bind (vecMapM_bind (fun _ => fastDivExact_bind) fun _ => pure _)
theorem vecFastRem :
    ThreadLocal P (Vec.mapM (fun x => Float.fastRem x.1 x.2) (Vec.map2 Prod.mk u v)) :=
  of_bind (vecMapM_bind (fun _ => fastRem_bind) fun _ => pure _)
theorem vecFastMod :
    ThreadLocal P (Vec.mapM (fun x => Float.fastMod x.1 x.2) (Vec.map2 Prod.mk u v)) :=
  of_bind (vecMapM_bind (fun _ => fastMod_bind) fun _ => pure _)
theorem vecFastToInt {s : Bool} {w : Nat} : ThreadLocal P (Vec.mapM (Float.fastToInt s w) v) :=
  of_bind (vecMapM_bind (fun _ => fastToInt_bind) fun _ => pure _)
theorem vecFastToIntSafe {s : Bool} {w : Nat} : ThreadLocal P (Vec.mapM (Float.fastToIntSafe s w) v) :=
  of_bind (vecMapM_bind (fun _ => fastToIntSafe_bind) fun _ => pure _)

end ThreadLocal

attribute [fsym_provider] ThreadLocal.fastObserve ThreadLocal.fastCmp ThreadLocal.fastDivTrunc
  ThreadLocal.fastDivFloor ThreadLocal.fastDivCeil ThreadLocal.fastDivExact ThreadLocal.fastRem
  ThreadLocal.fastMod ThreadLocal.fastReduceMin ThreadLocal.fastReduceMax ThreadLocal.fastToInt
  ThreadLocal.fastToIntSafe ThreadLocal.vecFastObserve ThreadLocal.vecFastCmp
  ThreadLocal.vecFastDivTrunc ThreadLocal.vecFastDivFloor ThreadLocal.vecFastDivCeil
  ThreadLocal.vecFastDivExact ThreadLocal.vecFastRem ThreadLocal.vecFastMod ThreadLocal.vecFastToInt
  ThreadLocal.vecFastToIntSafe

end Zig
