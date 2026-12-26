import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Float.TargetOps

/-!
# Fast-math operations (`ZigLean/Sep/Fsym/FastFloat.lean`, F03)

`dot` is `fn dot(xs: []const T, ys: []const T) T { @setFloatMode(.optimized); var s: T = 0;
for (xs, ys) |x, y| s += x * y; return s; }` in the shape the translator emits: the accumulator is a
local of the loop whose value is the expression so far, and the return is its one use.

* `dot_total`: the result is some permitted result of the loop's expression, for every oracle, so
  for every association, commutation and contraction the compiler may choose, in every format. The
  invariant is the prefix's expression; `fsym` walks the loop.
* `dot_error`: the envelope in numbers, `|r - Σ xᵢ·yᵢ| ≤ ((1 + u)^2n - 1)·Σ |xᵢ·yᵢ|` plus the
  underflow part, for items of magnitude at most `W`.
* `clear_of_gap`: a flagged comparison that the envelopes decide.
* `average_total`, `bucket_total`, `lowest_total`, `snap_total`: a sum of lanes over a quotient, a truncated
  quotient as an index, a minimum of lanes, a remainder.
* Rejected: the strict value of a flagged result, two uses of one value being equal, an operation on an
  operand that may be NaN, a quotient without a premise on its divisor, the truncated strict quotient, a
  conversion in the range of the exact value only, and the strict sum of lanes.
-/

namespace SepAuto.FastFloat

open Zig Zig.FAssn Zig.Auto

variable {fmt : FloatFmt}

/-! ## A dot product -/

structure Locals (fmt : FloatFmt) where
  s : FExpr fmt
  i : BitVec 64
  deriving Inhabited

inductive Exit where
  | ret
  | brk
  | rep

def again : Exit → Bool
  | .rep => true
  | _ => false

def dot.loop (fmt : FloatFmt) (xs ys : Array (Float fmt)) (n : BitVec 64) : MM (Locals fmt) Exit := do
  let i ← pure ((← get).i)
  if Zig.lt false i n then (do
    let x ← Zig.index xs i
    let y ← Zig.index ys i
    let s ← pure ((← get).s)
    let t ← Float.fastMul (.leaf x) (.leaf y)
    let s' ← Float.fastAdd s t
    modify (fun l => { l with s := s' })
    let i' ← Zig.add false i (1 : BitVec 64) (safe := false)
    modify (fun l => { l with i := i' })
    pure .rep)
  else (do
    pure .brk)

/-- The expression of the first `k` iterations. -/
def dotExpr (xs ys : Array (Float fmt)) : Nat → FExpr fmt
  | 0 => .leaf (Float.zero false)
  | k + 1 => .add (dotExpr xs ys k) (.mul (.leaf xs[k]!) (.leaf ys[k]!))

@[fsym_inv] def dot.loop.inv (fmt : FloatFmt) (xs ys : Array (Float fmt)) (_n : BitVec 64)
    (l : Locals fmt) : FAssn :=
  ⟪l.i.toNat ≤ xs.size ∧ l.s = dotExpr xs ys l.i.toNat⟫

@[fsym_inv] def dot.loop.meas (fmt : FloatFmt) (xs : Array (Float fmt)) (l : Locals fmt) : Nat :=
  xs.size - l.i.toNat

@[fsym_inv] def dot.loop.post (fmt : FloatFmt) (xs ys : Array (Float fmt)) (_n : BitVec 64)
    (r : Exit × Locals fmt) : FAssn :=
  ⟪r.1 = .brk ∧ r.2.s = dotExpr xs ys xs.size⟫

def dot (xs ys : Array (Float fmt)) : MemM (Float fmt) := do
  let (e, l) ← (Zig.loop (dot.loop fmt xs ys (Zig.len xs)) again).run
    { s := .leaf (Float.zero false), i := 0 }
  match e with
  | .brk => Float.fastObserve l.s
  | _ => throw .panic

/-- Every prefix fits if the whole sum does. -/
theorem dotExpr_fits {xs ys : Array (Float fmt)} {n k : Nat} (h : (dotExpr xs ys n).Fits) (hk : k ≤ n) :
    (dotExpr xs ys k).Fits := by
  induction n with
  | zero => rwa [Nat.le_zero.mp hk]
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · exact ih (FExpr.Fits.add h).1 (by omega)
    · exact h

/-- The step's expression is the next prefix. -/
theorem dotExpr_succ {xs ys : Array (Float fmt)} {k : Nat} (hx : k < xs.size) (hy : k < ys.size) :
    FExpr.add (dotExpr xs ys k) (.mul (.leaf xs[k]) (.leaf ys[k])) = dotExpr xs ys (k + 1) := by
  simp [dotExpr, hx, hy]

/-- Each operation of the loop fits if the whole sum does. -/
theorem dotExpr_step {xs ys : Array (Float fmt)} (h : (dotExpr xs ys xs.size).Fits) :
    (∀ k (hx : k < xs.size) (hy : k < ys.size),
      (FExpr.add (dotExpr xs ys k) (.mul (.leaf xs[k]) (.leaf ys[k]))).Fits) ∧
    ∀ k (hx : k < xs.size) (hy : k < ys.size), (FExpr.mul (.leaf xs[k]) (.leaf ys[k])).Fits :=
  have hadd k (hx : k < xs.size) (hy : k < ys.size) := dotExpr_succ hx hy ▸ dotExpr_fits h hx
  ⟨hadd, fun k hx hy => (FExpr.Fits.add (hadd k hx hy)).2⟩

/-- **The dot product under every permitted transformation.** -/
theorem dot_total (R : FAssn) (xs ys : Array (Float fmt)) (hs : xs.size < 2 ^ 64)
    (hlen : xs.size = ys.size) (hfit : (dotExpr xs ys xs.size).Fits) :
    FTotalTriple R (dot xs ys) (fun r => ⟪(dotExpr xs ys xs.size).Permitted r⟫ ⋆ R) := by
  obtain ⟨hadd, hmul⟩ := dotExpr_step hfit
  unfold dot
  fsym
  all_goals grind [dotExpr_succ, Zig.lt, Zig.len]

/-- **In a thread**, by the locality of a use. -/
theorem dot_thread (R : FAssn) (xs ys : Array (Float fmt)) (hs : xs.size < 2 ^ 64)
    (hlen : xs.size = ys.size) (hfit : (dotExpr xs ys xs.size).Fits) :
    FTTotalTriple R (dot xs ys) (fun r => ⟪(dotExpr xs ys xs.size).Permitted r⟫ ⋆ R) := by
  obtain ⟨hadd, hmul⟩ := dotExpr_step hfit
  unfold dot
  fsym
  all_goals grind [dotExpr_succ, Zig.lt, Zig.len]

theorem dotExpr_divides (xs ys : Array (Float fmt)) (n : Nat) : (dotExpr xs ys n).divides = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dotExpr, FExpr.divides, ih]

/-- What the envelope of `dotExpr` is made of. -/
theorem dotExpr_sums {xs ys : Array (Float fmt)} {a b : Nat → Rat} {W : Rat} {n : Nat} (hW : 1 ≤ W)
    (hx : ∀ i, i < n → xs[i]!.toRat? = some (a i) ∧ -W ≤ a i ∧ a i ≤ W)
    (hy : ∀ i, i < n → ys[i]!.toRat? = some (b i) ∧ -W ≤ b i ∧ b i ≤ W) :
    (dotExpr xs ys n).finite = true ∧ (dotExpr xs ys n).size = 2 * n ∧
      (dotExpr xs ys n).real = ratSum (fun i => a i * b i) n ∧
      (dotExpr xs ys n).abs = ratSum (fun i => (a i).abs * (b i).abs) n ∧
      (dotExpr xs ys n).abs1 ≤ 1 + n * (W * W) := by
  have hz : (Float.zero false : Float fmt).toRat? = some 0 := by
    simp [Float.toRat?, classify_zero, finiteToRat_zero]
  have fin : ∀ {x : Float fmt} {v : Rat}, x.toRat? = some v → x.isFinite = true := by
    intro x v h
    obtain ⟨_, _, _, h, -⟩ := exists_finite_of_toRat? h
    simp [Zig.Float.isFinite, h]
  have wt : ∀ v : Rat, -W ≤ v → v ≤ W → FExpr.weight v ≤ W ∧ 0 ≤ FExpr.weight v := by
    intro v h1 h2
    have := (FExpr.weight_bounds v).2
    refine ⟨?_, by grind⟩
    unfold FExpr.weight
    rcases Rat.le_total (a := 0) (b := v) with h | h
    · rw [Rat.abs_of_nonneg h]; split <;> assumption
    · rw [Rat.abs_of_nonpos h]; split <;> grind
  induction n with
  | zero =>
    simp only [dotExpr, FExpr.finite, FExpr.size, FExpr.real, FExpr.abs, FExpr.abs1, FExpr.leafVal, hz,
      fin hz, ratSum, Option.getD_some, show FExpr.weight 0 = 1 by decide +kernel]
    exact ⟨by trivial, by trivial, by trivial, by decide +kernel, by grind⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (fun i hi => hx i (by omega)) (fun i hi => hy i (by omega))
    obtain ⟨hxn, x1, x2⟩ := hx n (by omega)
    obtain ⟨hyn, y1, y2⟩ := hy n (by omega)
    obtain ⟨wx, wx0⟩ := wt _ x1 x2
    obtain ⟨wy, wy0⟩ := wt _ y1 y2
    have hp := Rat.mul_le_mul_of_nonneg_right wx wy0
    have hp' := Rat.mul_le_mul_of_nonneg_left wy (show 0 ≤ W by grind)
    simp only [dotExpr, FExpr.finite, FExpr.size, FExpr.real, FExpr.abs, FExpr.abs1, FExpr.leafVal, hxn, hyn,
      Option.getD_some, h1, h2, h3, h4, fin hxn, fin hyn, ratSum]
    refine ⟨by trivial, by omega, by trivial, by trivial, ?_⟩
    push_cast
    grind

/-- **The envelope in numbers.** For `n` pairs of finite items of magnitude at most `W`, every result of
the optimized dot product is within `((1 + u)^2n - 1)·Σ |aᵢ|·|bᵢ|` plus the underflow part of `Σ aᵢ·bᵢ`,
whatever order the compiler adds in and whichever products it fuses. -/
theorem dot_error (R : FAssn) (xs ys : Array (Float fmt)) (hs : xs.size < 2 ^ 64)
    (hlen : xs.size = ys.size) {a b : Nat → Rat} {W : Rat} (hW : 1 ≤ W)
    (hx : ∀ i, i < xs.size → xs[i]!.toRat? = some (a i) ∧ -W ≤ a i ∧ a i ≤ W)
    (hy : ∀ i, i < xs.size → ys[i]!.toRat? = some (b i) ∧ -W ≤ b i ∧ b i ≤ W)
    (hov : ((1 + fmt.unitRoundoff) * (1 + fmt.underflowError)) ^ (2 * xs.size) *
      (1 + xs.size * (W * W)) < fmt.overflowBound) :
    FTotalTriple R (dot xs ys) (fun r => ⟪∃ q, r.toRat? = some q ∧
      (q - ratSum (fun i => a i * b i) xs.size).abs ≤
        ((1 + fmt.unitRoundoff) ^ (2 * xs.size) - 1) * ratSum (fun i => (a i).abs * (b i).abs) xs.size +
        (1 + fmt.unitRoundoff) ^ (2 * xs.size) * ((1 + fmt.underflowError) ^ (2 * xs.size) - 1) *
          (1 + xs.size * (W * W))⟫ ⋆ R) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := dotExpr_sums hW hx hy
  have hu := FloatFmt.unitRoundoff_pos fmt
  have hη := FloatFmt.underflowError_pos fmt
  have hρ : 0 < (1 + fmt.unitRoundoff) * (1 + fmt.underflowError) := Rat.mul_pos (by grind) (by grind)
  have hfit : (dotExpr xs ys xs.size).Fits := by
    refine ⟨h1, .inr ?_, .inl (dotExpr_divides xs ys _)⟩
    have := Rat.mul_le_mul_of_nonneg_left h5 (Rat.le_of_lt (Rat.pow_pos (n := 2 * xs.size) hρ))
    rw [h2]
    grind
  refine (dot_total R xs ys hs hlen hfit).post fun r _ h => ?_
  obtain ⟨⟨q, hq, e1, e2⟩, hR⟩ := sep_lift.mp h
  refine sep_lift.mpr ⟨⟨q, hq, ?_⟩, hR⟩
  have hk : 0 ≤ (1 + fmt.unitRoundoff) ^ (2 * xs.size) * ((1 + fmt.underflowError) ^ (2 * xs.size) - 1) := by
    have g1 := FExpr.one_le_pow (ρ := 1 + fmt.unitRoundoff) (by grind) (2 * xs.size)
    have g2 := FExpr.one_le_pow (ρ := 1 + fmt.underflowError) (by grind) (2 * xs.size)
    exact Rat.mul_nonneg (by grind) (by grind)
  have h6 := Rat.mul_le_mul_of_nonneg_left h5 hk
  rw [FExpr.err_eq, h2, h3, h4] at e1 e2
  rcases Rat.le_total (a := 0) (b := q - ratSum (fun i => a i * b i) xs.size) with h0 | h0
  · rw [Rat.abs_of_nonneg h0]; grind
  · rw [Rat.abs_of_nonpos h0]; grind

/-- aarch64's fused `@mulAdd` (`TargetOps.lean`) is one of the two schedules of a contraction. -/
theorem evaluates_fmaFused {a b c : FExpr fmt} {n m k : Nat} {x y z : Float fmt} (ha : a.Evaluates n x)
    (hb : b.Evaluates m y) (hc : c.Evaluates k z) :
    (FExpr.add (.mul a b) c).Evaluates (Max.max (n + m) k + 2) (x.fmaFused y z) := by
  cases fmt <;> first | exact .fmaExact ha hb hc | exact .fma ha hb hc

/-! ## A flagged comparison -/

/-- `if (x + y > z) 1 else 0`, all flagged. -/
def clear (x y z : Float fmt) : MemM (BitVec 8) := do
  let s ← (StateT.lift (Float.fastAdd (.leaf x) (.leaf y)) : MemM (FExpr fmt))
  if ← Float.fastCmp Float.gt s (.leaf z) then pure 1 else pure 0

/-- The envelopes decide it when the exact sum clears `z` by more than its error bound. -/
theorem clear_of_gap (R : FAssn) (x y z : Float fmt) {w : Rat} (hz : z.toRat? = some w)
    (hfit : (FExpr.add (.leaf x) (.leaf y)).Fits) (hfz : (FExpr.leaf z).Fits)
    (hgap : w + (FExpr.leaf z).err + (FExpr.add (.leaf x) (.leaf y)).err <
      (FExpr.add (.leaf x) (.leaf y)).real) :
    FTotalTriple R (clear x y z) (fun r => ⟪r = 1⟫ ⋆ R) := by
  have hreal : (FExpr.leaf z).real = w := by simp [FExpr.real, FExpr.leafVal, hz]
  have decided : ∀ s t : Float fmt, (FExpr.add (.leaf x) (.leaf y)).Permitted s →
      (FExpr.leaf z).Permitted t → Float.gt s t = true := by
    rintro s t ⟨p, hp, -, h1⟩ ⟨q, hq, h2, -⟩
    rw [hreal] at h2
    exact lt_of_error hp hq h1 (by grind)
  have nonzero := FExpr.nonzero_of_gap (a := .add (.leaf x) (.leaf y)) (b := .leaf z) (by grind)
  unfold clear
  fsym
  exact absurd (decided _ _ ‹_› ‹_›) ‹_›

/-! ## Quotients, reductions and conversions -/

/-- `@reduce(.Add, v) / @as(T, n)`, all flagged. -/
def average (x : Float fmt) (xs : List (Float fmt)) (n : Float fmt) : MemM (Float fmt) := do
  let s ← (StateT.lift (Float.fastReduceAdd (.leaf x) (xs.map .leaf)) : MemM (FExpr fmt))
  let q ← (StateT.lift (Float.fastDiv s (.leaf n)) : MemM (FExpr fmt))
  Float.fastObserve q

/-- **In every order of the lanes, and for a division, a reciprocal or an estimate.** -/
theorem average_total (R : FAssn) (x : Float fmt) (xs : List (Float fmt)) (n : Float fmt)
    (hfit : (FExpr.div ((xs.map .leaf).foldl .add (.leaf x)) (.leaf n)).Fits) :
    FTotalTriple R (average x xs n)
      (fun r => ⟪(FExpr.div ((xs.map .leaf).foldl .add (.leaf x)) (.leaf n)).Permitted r⟫ ⋆ R) := by
  have hs := hfit.div.1
  unfold average
  fsym

theorem average_thread (R : FAssn) (x : Float fmt) (xs : List (Float fmt)) (n : Float fmt)
    (hfit : (FExpr.div ((xs.map .leaf).foldl .add (.leaf x)) (.leaf n)).Fits) :
    FTTotalTriple R (average x xs n)
      (fun r => ⟪(FExpr.div ((xs.map .leaf).foldl .add (.leaf x)) (.leaf n)).Permitted r⟫ ⋆ R) := by
  have hs := hfit.div.1
  unfold average
  fsym

/-- `@intFromFloat(@divTrunc(x, y))` with safety, as a `u8`. -/
def bucket (x y : Float fmt) : MemM (BitVec 8) := do
  let q ← Float.fastDivTrunc (.leaf x) (.leaf y)
  Float.fastToIntSafe false 8 q

/-- The index is the truncation of some permitted quotient. -/
theorem bucket_total (R : FAssn) (x y : Float fmt) (hfmt : 8 ≤ fmt.emax)
    (hfit : (FExpr.div (.leaf x) (.leaf y)).Fits)
    (hr : ∀ q w, (FExpr.div (.leaf x) (.leaf y)).Permitted q → q.toRat? = some w → 0 ≤ w ∧ w < 256) :
    FTotalTriple R (bucket x y) (fun r => ⟪∃ q w, (FExpr.div (.leaf x) (.leaf y)).Permitted q ∧
      q.toRat? = some w ∧ r = BitVec.ofInt 8 (truncRat w)⟫ ⋆ R) := by
  have tr : ∀ v : Int, truncRat (v : Rat) = v := fun v => by unfold truncRat; split <;> simp
  -- What the conversion needs from the truncated quotient, which is a leaf and so exact.
  have value : ∀ q, (FExpr.div (.leaf x) (.leaf y)).Permitted q → ∃ w, q.toRat? = some w ∧
      intLo false 8 ≤ truncRat ((FExpr.leaf q.trunc).real - (FExpr.leaf q.trunc).err) ∧
      truncRat ((FExpr.leaf q.trunc).real + (FExpr.leaf q.trunc).err) ≤ intHi false 8 ∧
      ∀ v, (FExpr.leaf q.trunc).Permitted v → v.truncated = truncRat w := by
    intro q hq
    obtain ⟨w, hw, -⟩ := id hq
    obtain ⟨h0, h1⟩ := hr q w hq hw
    have ht := toRat?_trunc hw
    have hreal : (FExpr.leaf q.trunc).real = (truncRat w : Rat) := by simp [FExpr.real, FExpr.leafVal, ht]
    refine ⟨w, hw, ?_, ?_, fun v hv => ?_⟩
    · have := truncRat_mono h0
      rw [hreal, FExpr.err_leaf, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero, tr]
      rwa [show truncRat 0 = 0 from by decide +kernel] at this
    · rw [hreal, FExpr.err_leaf, Rat.add_zero, tr]
      refine Int.not_lt.mp fun h => ?_
      have := (truncRat_gt_iff (q := w) (n := 255) (by decide)).mp h
      push_cast at this
      grind
    · simp [Float.truncated, FExpr.leafVal, hv.of_leaf ht, tr]
  unfold bucket
  fsym
  all_goals grind

/-- `@reduce(.Min, v)`, flagged. -/
def lowest (x : Float fmt) (xs : List (Float fmt)) : MemM (Float fmt) := do
  let m ← Float.fastReduceMin (.leaf x) (xs.map .leaf)
  Float.fastObserve m

/-- The least lane is a lower bound of every lane. -/
theorem lowest_total (R : FAssn) (x : Float fmt) (xs : List (Float fmt))
    (h : ∀ y ∈ x :: xs, (FExpr.leaf y).Fits) :
    FTotalTriple R (lowest x xs)
      (fun r => ⟪∃ m, r.toRat? = some m ∧ ∀ y ∈ x :: xs, ∃ b, y.toRat? = some b ∧ m ≤ b⟫ ⋆ R) := by
  -- A use of a lane sees its value.
  have lane : ∀ y v : Float fmt, (FExpr.leaf y).Permitted v → (FExpr.leaf y).Fits →
      ∃ b, y.toRat? = some b ∧ v.toRat? = some b := fun y v hv hf => by
    have hfin := hf.1
    obtain ⟨b, hb⟩ : ∃ b, y.toRat? = some b := by
      unfold FExpr.finite Zig.Float.isFinite at hfin
      unfold Zig.Float.toRat?
      split at hfin <;> simp_all
    exact ⟨b, hb, hv.of_leaf hb⟩
  have lanes : ∀ (xs vs : List (Float fmt)), vs.length = (xs.map FExpr.leaf).length →
      (∀ p ∈ (xs.map FExpr.leaf).zip vs, p.1.Permitted p.2) → (∀ y ∈ xs, (FExpr.leaf y).Fits) →
      (∀ v ∈ vs, ∃ b, v.toRat? = some b) ∧ ∀ y ∈ xs, ∃ v ∈ vs, y.toRat? = v.toRat? := by
    intro xs
    induction xs with
    | nil => intro vs hl _ _; cases vs <;> simp_all
    | cons y ys ih =>
      intro vs hl hp hf
      cases vs with
      | nil => simp at hl
      | cons v vs =>
        obtain ⟨b, hy, hv⟩ := lane y v (hp (.leaf y, v) (by simp)) (hf y (by simp))
        obtain ⟨h1, h2⟩ := ih vs (by simpa using hl) (fun p h => hp p (by simp [h])) fun z hz => hf z (by simp [hz])
        refine ⟨fun w hw => ?_, fun z hz => ?_⟩
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact ⟨b, hv⟩
          · exact h1 w hw
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨v, by simp, hy.trans hv.symm⟩
          · obtain ⟨w, hw, e⟩ := h2 z hz
            exact ⟨w, by simp [hw], e⟩
  have key : ∀ v vs r, (FExpr.leaf x).Permitted v → vs.length = (xs.map FExpr.leaf).length →
      (∀ p ∈ (xs.map FExpr.leaf).zip vs, p.1.Permitted p.2) →
      (FExpr.leaf (vs.foldl Float.min v)).Permitted r →
      ∃ m, r.toRat? = some m ∧ ∀ y ∈ x :: xs, ∃ b, y.toRat? = some b ∧ m ≤ b := by
    intro v vs r hv hl hp hr
    obtain ⟨b, hx, hvb⟩ := lane x v hv (h x (by simp))
    obtain ⟨h1, h2⟩ := lanes xs vs hl hp fun y hy => h y (by simp [hy])
    obtain ⟨m, hm, hle⟩ := Float.foldl_min_least (x := v) (xs := vs) (by simpa using ⟨⟨b, hvb⟩, h1⟩)
    refine ⟨m, hr.of_leaf hm, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [hx, ← hvb]; exact hle v (by simp)
    · obtain ⟨w, hw, e⟩ := h2 y hy
      rw [e]; exact hle w (by simp [hw])
  have hall : ∀ e ∈ FExpr.leaf x :: xs.map FExpr.leaf, e.Fits := by simpa using h
  unfold lowest
  fsym
  all_goals grind

/-- `x - @rem(x, y)`, all flagged. -/
def snap (x y : Float fmt) : MemM (Float fmt) := do
  let r ← Float.fastRem (.leaf x) (.leaf y)
  let d ← (StateT.lift (Float.fastSub (.leaf x) r) : MemM (FExpr fmt))
  Float.fastObserve d

/-- The remainder by any divisor, also a power of two; the difference continues its expression. -/
theorem snap_total (R : FAssn) (x y : Float fmt) (hx : (FExpr.leaf x).Fits) (hy : (FExpr.leaf y).Fits)
    (h0 : (FExpr.leaf y).err < (FExpr.leaf y).real.abs)
    (hrem : ∀ b, (FExpr.leaf y).Permitted b → (FExpr.leaf x).RemFits b)
    (hfit : ∀ b r, (FExpr.leaf y).Permitted b → (FExpr.leaf x).RemBy b r → (FExpr.sub (.leaf x) r).Fits) :
    FTotalTriple R (snap x y) (fun s => ⟪∃ b r, (FExpr.leaf y).Permitted b ∧ (FExpr.leaf x).RemBy b r ∧
      (FExpr.sub (.leaf x) r).Permitted s⟫ ⋆ R) := by
  unfold snap
  fsym
  all_goals grind

/-! ## Rejected -/

/-- The strict value of a flagged result: a use sees some permitted float. -/
example (e : FExpr fmt) (_h : e.Fits) : True := by
  fail_if_success
    have : FTotalTriple emp (Float.fastObserve e) (fun r => ⟪r = e.eval⟫) := by fsym
  trivial

/-- Two uses of one flagged value need not agree. -/
example (e : FExpr fmt) (_h : e.Fits) : True := by
  fail_if_success
    have : FTotalTriple emp (do let x ← Float.fastObserve e; let y ← Float.fastObserve e; pure (x, y))
        (fun r => ⟪r.1 = r.2⟫) := by fsym
  trivial

/-- An operand that may be NaN or infinite. -/
example (_x _y : Float fmt) : True := by
  fail_if_success
    have : FTotalTriple emp (StateT.lift (Float.fastAdd (.leaf _x) (.leaf _y)) : MemM (FExpr fmt))
        (fun _ => emp) := by fsym
  trivial

/-- A divisor that may be zero, or lose its value to cancellation: `a` and `b` that fit are not enough. -/
example (a b : FExpr fmt) (_ha : a.Fits) (_hb : b.Fits) (_h0 : b.real ≠ 0) : True := by
  fail_if_success
    have : FTotalTriple emp (StateT.lift (Float.fastDiv a b) : MemM (FExpr fmt)) (fun _ => emp) := by fsym
  trivial

/-- The strict quotient, truncated. -/
example (a b : Float fmt) (_h : (FExpr.div (.leaf a) (.leaf b)).Fits) : True := by
  fail_if_success
    have : FTotalTriple emp (Float.fastDivTrunc (.leaf a) (.leaf b))
        (fun r => ⟪r = .leaf (a.div b).trunc⟫) := by fsym
  trivial

/-- The remainder of one float: false for a power of two. -/
example (a b : Float fmt) (_ha : (FExpr.leaf a).Fits) (_hb : (FExpr.leaf b).Fits)
    (_h0 : (FExpr.leaf b).err < (FExpr.leaf b).real.abs) : True := by
  fail_if_success
    have : FTotalTriple emp (Float.fastRem (.leaf a) (.leaf b)) (fun r => ⟪r = .leaf (a.rem b)⟫) := by fsym
  trivial

/-- `@intFromFloat` in the range of the exact value only. -/
example (e : FExpr fmt) (_h : e.Fits) (_h0 : 0 ≤ e.real) (_h1 : e.real < 256) : True := by
  fail_if_success
    have : FTotalTriple emp (Float.fastToInt false 8 e) (fun _ => emp) := by fsym
  trivial

/-- The strict sum of lanes, from left to right. -/
example (x y z : Float fmt) (_h : ([.leaf y, .leaf z].foldl FExpr.add (.leaf x)).Fits) : True := by
  fail_if_success
    have : FTotalTriple emp (do
          let s ← (StateT.lift (Float.fastReduceAdd (.leaf x) [.leaf y, .leaf z]) : MemM (FExpr fmt))
          Float.fastObserve s)
        (fun r => ⟪r = (x.add y).add z⟫) := by fsym
  trivial

end SepAuto.FastFloat
