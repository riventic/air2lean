import ZigLean.Float.FastOps
import ZigLean.Sep.Alloc.Wrappers
import ZigLean.Sep.Fsym.AutoThread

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

The rules are about the model. For native code they need the proposed premise MTH-09, not accepted yet
(`ZigLean/Float/FastOps.lean`, Open premise); the translator emits none of these operations.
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

/-- The end of a sequence of uses. -/
private theorem done {α : Type} {φ : α → Prop} {v : α} (h : φ v) :
    FTotalTriple P (pure v : MemM α) (fun r => ⟪φ r⟫ ⋆ P) :=
  (FTotalTriple.ret (Q := fun r => ⟪φ r⟫ ⋆ P) v).pre fun _ hp => sep_lift.mpr ⟨h, hp⟩

/-- A step with a fact, then the rest. -/
private theorem andThen {α β : Type} {φ : α → Prop} {c : MemM α} {f : α → MemM β} {Q : β → FAssn}
    (hc : FTotalTriple P c (fun r => ⟪φ r⟫ ⋆ P)) (hf : ∀ v, φ v → FTotalTriple P (f v) Q) :
    FTotalTriple P (c >>= f) Q := hc.bind fun v => FTotalTriple.lift (hf v)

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

private theorem fastRemPick {a b : FExpr fmt} (ha : a.Fits) (hb : b.Fits) (h0 : b.err < b.real.abs) :
    FTotalTriple P (Float.fastRemPick a b)
      (fun r => ⟪∃ x y, a.Permitted x ∧ b.Permitted y ∧ r = x.rem y ∧ (FExpr.leaf r).Fits⟫ ⋆ P) := by
  unfold Float.fastRemPick
  refine andThen (fastObserve ha) fun x hx => andThen (fastObserve hb) fun y hy => ?_
  obtain ⟨p, hp, -⟩ := id hx
  obtain ⟨q, hq, -⟩ := id hy
  have hq0 := hy.ne_zero h0 hq
  have he : y.eq (Float.zero false) = false := by
    obtain ⟨_, _, _, hc, rfl⟩ := exists_finite_of_toRat? hq
    simp [Float.eq, hc, classify_zero, finiteToRat_zero, hq0]
  rw [he]
  exact done ⟨x, y, hx, hy, rfl, FExpr.fits_leaf (toRat?_rem hp hq hq0)⟩

/-- **A flagged `@rem`** is the exact remainder of some permitted operands (`toRat?_rem`). The divisor's
envelope must exclude zero. -/
@[fsym] theorem fastRem {a b : FExpr fmt} (ha : a.Fits) (hb : b.Fits) (h0 : b.err < b.real.abs) :
    FTotalTriple P (Float.fastRem a b)
      (fun r => ⟪∃ x y, a.Permitted x ∧ b.Permitted y ∧ r = .leaf (x.rem y) ∧ r.Fits⟫ ⋆ P) :=
  fit ha <| fit hb <| andThen (fastRemPick ha hb h0) fun _ ⟨x, y, hx, hy, hr, hf⟩ =>
    done ⟨x, y, hx, hy, congrArg _ hr, hf⟩

/-- **A flagged `@mod`** (LLVM backend): the remainder, or the remainder of the flagged sum `r + b` where a
use of `a` is negative. The sum must fit for every remainder that can get there. -/
@[fsym] theorem fastMod {a b : FExpr fmt} (ha : a.Fits) (hb : b.Fits) (h0 : b.err < b.real.abs)
    (hs : ∀ x y z, a.Permitted x → b.Permitted y → a.Permitted z → z.lt (Float.zero false) = true →
      (FExpr.add (.leaf (x.rem y)) b).Fits) :
    FTotalTriple P (Float.fastMod a b)
      (fun r => ⟪r.Fits ∧ ∃ x y z, a.Permitted x ∧ b.Permitted y ∧ a.Permitted z ∧
        (z.lt (Float.zero false) = false ∧ r = .leaf (x.rem y) ∨
          z.lt (Float.zero false) = true ∧ ∃ s y', (FExpr.add (.leaf (x.rem y)) b).Permitted s ∧
            b.Permitted y' ∧ r = .leaf (s.rem y'))⟫ ⋆ P) := by
  refine fit ha <| fit hb <| andThen (fastRemPick ha hb h0) fun r ⟨x, y, hx, hy, hr, hf⟩ => andThen (fastObserve ha) fun z hz => ?_
  subst hr
  split
  · next hneg =>
    have h := hs x y z hx hy hz hneg
    exact fit h <| andThen (fastRemPick h hb h0) fun r ⟨s, y', hs, hy', hr, hf⟩ =>
      done ⟨hf, x, y, z, hx, hy, hz, .inr ⟨hneg, s, y', hs, hy', congrArg _ hr⟩⟩
  · next hneg => exact done ⟨hf, x, y, z, hx, hy, hz, .inl ⟨by simpa using hneg, rfl⟩⟩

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

end FTotalTriple

namespace ThreadLocal

/-- **A use of a flagged value** is local: it reads the oracle's words, not the record or a byte. -/
theorem fastObserve {e : FExpr fmt} : ThreadLocal P (Float.fastObserve e) :=
  bind_of returnAddress FTotalTriple.returnAddress.toPartial fun _ => arbitraryWord_map _

/-- A use, then a local step. -/
private theorem use {β : Type} {e : FExpr fmt} {f : Float fmt → MemM β} (hf : ∀ v, ThreadLocal P (f v)) :
    ThreadLocal P (Float.fastObserve e >>= f) := by
  refine bind_of fastObserve (Q := fun _ => P) ?_ hf
  exact ((FTotalTriple.returnAddress (P := P)).bind fun _ => (FTotalTriple.returnAddress (P := P)).bind fun _ =>
    FTotalTriple.ret (Q := fun _ => P) _).toPartial

/-- **A flagged comparison** is local. -/
theorem fastCmp {op : Float fmt → Float fmt → Bool} {a b : FExpr fmt} : ThreadLocal P (Float.fastCmp op a b) :=
  liftR_bind fun _ => liftR_bind fun _ => ite (fun _ => throw _) fun _ => use fun _ => use fun _ => pure _

private theorem fastDivRound {f : Float fmt → Float fmt} {a b : FExpr fmt} :
    ThreadLocal P (Float.fastDivRound f a b) := liftR_bind fun _ => use fun _ => pure _

theorem fastDivTrunc {a b : FExpr fmt} : ThreadLocal P (Float.fastDivTrunc a b) := fastDivRound
theorem fastDivFloor {a b : FExpr fmt} : ThreadLocal P (Float.fastDivFloor a b) := fastDivRound
theorem fastDivCeil {a b : FExpr fmt} : ThreadLocal P (Float.fastDivCeil a b) := fastDivRound

theorem fastDivExact {a b : FExpr fmt} : ThreadLocal P (Float.fastDivExact a b) :=
  liftR_bind fun _ => use fun _ => use fun _ => ite (fun _ => pure _) fun _ => throw _

private theorem fastRemPick {β : Type} {a b : FExpr fmt} {f : Float fmt → MemM β}
    (hf : ∀ v, ThreadLocal P (f v)) : ThreadLocal P (Float.fastRemPick a b >>= f) := by
  unfold Float.fastRemPick
  rw [bind_assoc]
  refine use fun x => ?_
  rw [bind_assoc]
  refine use fun y => ?_
  split
  · exact throw _
  · rw [pure_bind]; exact hf _

theorem fastRem {a b : FExpr fmt} : ThreadLocal P (Float.fastRem a b) :=
  liftR_bind fun _ => liftR_bind fun _ => fastRemPick fun _ => pure _

theorem fastMod {a b : FExpr fmt} : ThreadLocal P (Float.fastMod a b) :=
  liftR_bind fun _ => liftR_bind fun _ => fastRemPick fun _ => use fun _ =>
    ite (fun _ => liftR_bind fun _ => fastRemPick fun _ => pure _) fun _ => pure _

private theorem fastObserveAll {β : Type} : ∀ {es : List (FExpr fmt)} {f : List (Float fmt) → MemM β},
    (∀ v, ThreadLocal P (f v)) → ThreadLocal P (Float.fastObserveAll es >>= f)
  | [], _, hf => by unfold Float.fastObserveAll; rw [pure_bind]; exact hf _
  | e :: es, _, hf => by
    unfold Float.fastObserveAll
    rw [bind_assoc]
    refine liftR_bind fun _ => ?_
    rw [bind_assoc]
    refine use fun _ => ?_
    rw [bind_assoc]
    exact fastObserveAll fun _ => by rw [pure_bind]; exact hf _

private theorem fastReducePick {op : Float fmt → Float fmt → Float fmt} {e : FExpr fmt}
    {es : List (FExpr fmt)} : ThreadLocal P (Float.fastReducePick op e es) :=
  liftR_bind fun _ => use fun _ => fastObserveAll fun _ => pure _

theorem fastReduceMin {e : FExpr fmt} {es : List (FExpr fmt)} : ThreadLocal P (Float.fastReduceMin e es) :=
  fastReducePick
theorem fastReduceMax {e : FExpr fmt} {es : List (FExpr fmt)} : ThreadLocal P (Float.fastReduceMax e es) :=
  fastReducePick

theorem fastToInt {s : Bool} {n : Nat} {e : FExpr fmt} : ThreadLocal P (Float.fastToInt s n e) :=
  liftR_bind fun _ => use fun _ => liftR _

theorem fastToIntSafe {s : Bool} {n : Nat} {e : FExpr fmt} : ThreadLocal P (Float.fastToIntSafe s n e) :=
  liftR_bind fun _ => ite (fun _ => throw _) fun _ => use fun _ => use fun _ =>
    ite (fun _ => throw _) fun _ => fastToInt

end ThreadLocal

attribute [fsym_provider] ThreadLocal.fastObserve ThreadLocal.fastCmp ThreadLocal.fastDivTrunc
  ThreadLocal.fastDivFloor ThreadLocal.fastDivCeil ThreadLocal.fastDivExact ThreadLocal.fastRem
  ThreadLocal.fastMod ThreadLocal.fastReduceMin ThreadLocal.fastReduceMax ThreadLocal.fastToInt
  ThreadLocal.fastToIntSafe

end Zig
