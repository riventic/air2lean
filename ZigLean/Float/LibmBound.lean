import ZigLean.Float.LibmContract
import ZigLean.Float.TrigEnclosure

/-!
# The error bound of a transcendental routine

`LibmContract` (`ZigLean/Float/LibmContract.lean`) bounds the error of the exponentials and logarithms
by faithful rounding, and leaves the error of `@sin`, `@cos` and `@tan` open. `LibmBound k op fmt f`
bounds the error of any of the eight operations, by the certificates of `Enclosure.lean` and
`TrigEnclosure.lean`:

* `k = 0` is faithful rounding: the result does not pass a float that a certificate puts on one side of
  the exact value (`LibmContract.bound` derives it for the exponentials and logarithms);
* for a greater `k` the result may pass such floats up to a distance of `k` units (`FloatFmt.slack`).

It is a separate contract because routines differ here (`docs/floats.md` §Error bounds): the native
rows refute `k = 0` for libSystem's `f64` `tan` and every bound for the `f128` functions that compute
in `f64`. Premise MTH-08 does not give it. A client takes `impl.Every op (LibmBound k op fmt)` as a
hypothesis beside `LibmMeets`.

* `LibmOp.Near.error`: the bound as a distance between rational numbers, for a client's error analysis.
* `LibmBound.sin_range`, `LibmBound.cos_range`: a faithful sine or cosine is in `[-1, 1]`, at every
  finite operand.
* `LibmBound.exists`: some routine has `LibmContract` and `LibmBound 0` together, so the hypotheses are
  satisfiable, for every operation and format.
-/

namespace Zig

variable {fmt : FloatFmt}

/-! ## Certificates of the eight operations -/

/-- `b` is certified to be at most the exact value at `q`. -/
def LibmOp.Below : LibmOp → Rat → Rat → Prop
  | .sin, q, b => SinGe q b
  | .cos, q, b => CosGe q b
  | .tan, q, b => TanGe q b
  | op, q, b => op.Ge q b

/-- `b` is certified to be at least the exact value at `q`. -/
def LibmOp.Above : LibmOp → Rat → Rat → Prop
  | .sin, q, b => SinLe q b
  | .cos, q, b => CosLe q b
  | .tan, q, b => TanLe q b
  | op, q, b => op.Le q b

/-- The operations whose error `LibmContract` leaves open. -/
def LibmOp.isTrig : LibmOp → Bool
  | .sin | .cos | .tan => true
  | _ => false

/-- For the other operations the certificates are those of `LibmContract`. -/
theorem LibmOp.below_above_eq {op : LibmOp} (h : op.isTrig = false) :
    op.Below = op.Ge ∧ op.Above = op.Le := by
  cases op <;> first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide)

/-- No two certificates contradict each other. -/
theorem LibmOp.Below.consistent {op : LibmOp} {q a b : Rat} (ha : op.Below q a)
    (hb : op.Above q b) : a ≤ b := by
  cases hop : op.isTrig with
  | true =>
    cases op with
    | sin => exact SinGe.consistent ha hb
    | cos => exact CosGe.consistent ha hb
    | tan => exact TanGe.consistent ha hb
    | exp | exp2 | log | log2 | log10 => exact absurd hop (by decide)
  | false =>
    rw [(op.below_above_eq hop).1] at ha
    rw [(op.below_above_eq hop).2] at hb
    exact ha.consistent hb

theorem LibmOp.Ge.mono {op : LibmOp} {q b c : Rat} (h : op.Ge q b) (hc : c ≤ b) : op.Ge q c := by
  cases op with
  | sin | cos | tan => exact h
  | exp => exact ExpGe.mono h hc
  | exp2 => exact PowGe.mono h hc
  | log => exact ⟨h.1, ExpLe.mono_left h.2 hc⟩
  | log2 | log10 => exact PowLe.mono_left (by decide) h hc

theorem LibmOp.Le.mono {op : LibmOp} {q b c : Rat} (h : op.Le q b) (hc : b ≤ c) : op.Le q c := by
  cases op with
  | sin | cos | tan => exact h
  | exp => exact ExpLe.mono h hc
  | exp2 => exact PowLe.mono h hc
  | log => exact ⟨h.1, ExpGe.mono_left h.2 hc⟩
  | log2 | log10 => exact ⟨h.1, PowGe.mono_left (by decide) h.2 hc⟩

theorem LibmOp.Below.mono {op : LibmOp} {q b c : Rat} (h : op.Below q b) (hc : c ≤ b) :
    op.Below q c := by
  cases op with
  | sin | cos => exact h.imp fun _ _ h => Rat.le_trans hc h
  | tan =>
    refine h.imp fun s z h => ?_
    rcases h with ⟨h0, h⟩ | ⟨h0, h⟩
    · exact .inl ⟨h0, Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt h0)) h⟩
    · have := Rat.mul_nonneg (show 0 ≤ b - c by grind) (show 0 ≤ -z by grind)
      exact .inr ⟨h0, by grind⟩
  | exp => exact LibmOp.Ge.mono (op := .exp) h hc
  | exp2 => exact LibmOp.Ge.mono (op := .exp2) h hc
  | log => exact LibmOp.Ge.mono (op := .log) h hc
  | log2 => exact LibmOp.Ge.mono (op := .log2) h hc
  | log10 => exact LibmOp.Ge.mono (op := .log10) h hc

theorem LibmOp.Above.mono {op : LibmOp} {q b c : Rat} (h : op.Above q b) (hc : b ≤ c) :
    op.Above q c := by
  cases op with
  | sin | cos => exact h.imp fun _ _ h => Rat.le_trans h hc
  | tan =>
    refine h.imp fun s z h => ?_
    rcases h with ⟨h0, h⟩ | ⟨h0, h⟩
    · exact .inl ⟨h0, Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt h0))⟩
    · have := Rat.mul_nonneg (show 0 ≤ c - b by grind) (show 0 ≤ -z by grind)
      exact .inr ⟨h0, by grind⟩
  | exp => exact LibmOp.Le.mono (op := .exp) h hc
  | exp2 => exact LibmOp.Le.mono (op := .exp2) h hc
  | log => exact LibmOp.Le.mono (op := .log) h hc
  | log2 => exact LibmOp.Le.mono (op := .log2) h hc
  | log10 => exact LibmOp.Le.mono (op := .log10) h hc

/-! ## The bound -/

/-- `k` units at a number of magnitude `|c|`. One unit, `2 u |c| + 2 η`, is at least the distance of two
neighbouring floats there, and at most about twice that. -/
def FloatFmt.slack (fmt : FloatFmt) (k : Nat) (c : Rat) : Rat :=
  k * (2 * (fmt.unitRoundoff * c.abs + fmt.underflowError))

@[simp] theorem FloatFmt.slack_zero (fmt : FloatFmt) (c : Rat) : fmt.slack 0 c = 0 := by
  simp [FloatFmt.slack]

theorem FloatFmt.slack_nonneg (fmt : FloatFmt) (k : Nat) (c : Rat) : 0 ≤ fmt.slack k c := by
  have h := Rat.mul_nonneg (Rat.le_of_lt (FloatFmt.unitRoundoff_pos fmt)) (Rat.abs_nonneg (x := c))
  have := FloatFmt.underflowError_pos fmt
  exact Rat.mul_nonneg Rat.natCast_nonneg (by grind)

/-- `r` is within the bound at `x`. -/
structure LibmOp.Near (op : LibmOp) (k : Nat) (x r : Float fmt) : Prop where
  /-- A float at least `k` units below the exact value is below `r`. -/
  ge : ∀ q (b : Float fmt) c d, x.toRat? = some q → b.toRat? = some d → op.Below q c →
    d ≤ c - fmt.slack k c → Float.le b r = true
  /-- A float at least `k` units above the exact value is above `r`. -/
  le : ∀ q (b : Float fmt) c d, x.toRat? = some q → b.toRat? = some d → op.Above q c →
    c + fmt.slack k c ≤ d → Float.le r b = true

/-- **The error bound of a transcendental routine** `f` for `op` in the format `fmt`: every result is
within `k` units of the exact value or the first float beyond them. -/
def LibmBound (k : Nat) (op : LibmOp) (fmt : FloatFmt) (f : Float fmt → Float fmt) : Prop :=
  ∀ x, op.Near k x (f x)

/-- A bound gives every weaker one. -/
theorem LibmBound.mono {k k' : Nat} {op : LibmOp} {f : Float fmt → Float fmt}
    (h : LibmBound k op fmt f) (hk : k ≤ k') : LibmBound k' op fmt f := by
  have hs (c : Rat) : fmt.slack k c ≤ fmt.slack k' c :=
    Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hk) (by
      have := fmt.slack_nonneg 1 c
      simpa [FloatFmt.slack] using this)
  exact fun x => ⟨fun q b c d hq hb hc hd => (h x).ge q b c d hq hb hc (by have := hs c; grind),
    fun q b c d hq hb hc hd => (h x).le q b c d hq hb hc (by have := hs c; grind)⟩

/-- The contract of an exponential or a logarithm has the bound `0`. -/
theorem LibmOp.Accepts.near {op : LibmOp} (hop : op.isTrig = false) {x r : Float fmt}
    (h : op.Accepts x r) : op.Near 0 x r := by
  obtain ⟨hge, hle⟩ := op.below_above_eq hop
  constructor
  · intro q b c d hq hb hc hd
    exact h.ge q b d hq hb (hge ▸ hc.mono (by rw [FloatFmt.slack_zero] at hd; grind))
  · intro q b c d hq hb hc hd
    exact h.le q b d hq hb (hle ▸ hc.mono (by rw [FloatFmt.slack_zero] at hd; grind))

theorem LibmContract.bound {op : LibmOp} (hop : op.isTrig = false) {f : Float fmt → Float fmt}
    (C : LibmContract op fmt f) : LibmBound 0 op fmt f := fun x => (C x).near hop

/-! ## Consequences for a client -/

/-- A finite `r` that is not below any float at most `y` is at least `y` less one unit. -/
private theorem error_of_floats {r : Float fmt} {v y A : Rat} (hr : r.toRat? = some v)
    (hvA : -A ≤ v ∧ v ≤ A) (hyA : y ≤ A) (hov : A < fmt.overflowBound)
    (h : ∀ (b : Float fmt) d, b.toRat? = some d → d ≤ y → Float.le b r = true) :
    y - v ≤ 2 * (fmt.unitRoundoff * A + fmt.underflowError) := by
  apply Rat.not_lt.mp
  intro hlt
  have hu := FloatFmt.unitRoundoff_pos fmt
  have hη := FloatFmt.underflowError_pos fmt
  have huA := Rat.mul_nonneg (Rat.le_of_lt hu) (show 0 ≤ A by grind)
  -- the float next to the middle of `[y - 2 E, y]` is between `v` and `y`
  generalize hE : fmt.unitRoundoff * A + fmt.underflowError = E at *
  obtain ⟨d, hd, h1, h2⟩ := roundRat_error fmt (q := y - E) (A := A) (neg := decide (y - E < 0))
    (fun _ => rfl) (by grind) (by grind) hov
  rw [hE] at h1 h2
  have := h _ d hd (by grind)
  rw [le_of_toRat hd hr] at this
  have := of_decide_eq_true this
  grind

/-- **The error as a distance**: with `A` a bound of the magnitudes, the result is at most `k + 1` units
below a certified lower bound and above a certified upper bound of the exact value. -/
theorem LibmOp.Near.error {op : LibmOp} {k : Nat} {x r : Float fmt} {q v A : Rat}
    (h : op.Near k x r) (hx : x.toRat? = some q) (hr : r.toRat? = some v) (hv : -A ≤ v ∧ v ≤ A)
    (hov : A < fmt.overflowBound) :
    (∀ c, op.Below q c → -A ≤ c → c ≤ A →
      c - v ≤ (k + 1) * (2 * (fmt.unitRoundoff * A + fmt.underflowError))) ∧
    (∀ c, op.Above q c → -A ≤ c → c ≤ A →
      v - c ≤ (k + 1) * (2 * (fmt.unitRoundoff * A + fmt.underflowError))) := by
  have hs (c : Rat) (h1 : -A ≤ c) (h2 : c ≤ A) :
      fmt.slack k c ≤ k * (2 * (fmt.unitRoundoff * A + fmt.underflowError)) := by
    have habs : c.abs ≤ A := by
      rcases Rat.le_total (a := 0) (b := c) with h | h
      · rw [Rat.abs_of_nonneg h]; exact h2
      · rw [Rat.abs_of_nonpos h]; grind
    have := Rat.mul_le_mul_of_nonneg_left habs (Rat.le_of_lt (FloatFmt.unitRoundoff_pos fmt))
    exact Rat.mul_le_mul_of_nonneg_left (by grind) Rat.natCast_nonneg
  have h0 (c : Rat) := fmt.slack_nonneg k c
  constructor
  · intro c hc h1 h2
    have := error_of_floats (y := c - fmt.slack k c) hr hv (by have := h0 c; grind) hov
      fun b d hb hd => h.ge q b c d hx hb hc hd
    have := hs c h1 h2
    grind
  · intro c hc h1 h2
    -- the mirror image, at `-r`
    have := error_of_floats (r := Float.neg r) (v := -v) (y := -(c + fmt.slack k c)) (toRat?_neg hr)
      (by grind) (by have := h0 c; grind) hov fun b d hb hd => by
        have hb' := toRat?_neg hb
        have := h.le q (Float.neg b) c (-d) hx hb' hc (by grind)
        rw [le_of_toRat hr hb'] at this
        rw [le_of_toRat hb (toRat?_neg hr)]
        exact decide_eq_true (by have := of_decide_eq_true this; grind)
    have := hs c h1 h2
    grind

private theorem range_of_near {op : LibmOp} {x r : Float fmt} {q : Rat} (h : op.Near 0 x r)
    (hx : x.toRat? = some q) (h1 : op.Below q (-1)) (h2 : op.Above q 1) :
    ∃ v, r.toRat? = some v ∧ -1 ≤ v ∧ v ≤ 1 := by
  have r1 := representable_intCast (fmt := fmt) (-1) (by decide)
  have r2 := representable_intCast (fmt := fmt) 1 (by decide)
  exact Float.toRat?_of_le_le r1 r2 (h.ge q _ _ _ hx r1 h1 (by rw [FloatFmt.slack_zero]; decide +kernel))
    (h.le q _ _ _ hx r2 h2 (by rw [FloatFmt.slack_zero]; decide +kernel))

/-- A faithful sine is in `[-1, 1]`, at every finite operand. -/
theorem LibmBound.sin_range {f : Float fmt → Float fmt} (B : LibmBound 0 .sin fmt f) {x : Float fmt}
    {q : Rat} (hx : x.toRat? = some q) : ∃ v, (f x).toRat? = some v ∧ -1 ≤ v ∧ v ≤ 1 :=
  range_of_near (B x) hx (SinGe.neg_one q) (SinLe.one q)

/-- A faithful cosine is in `[-1, 1]`, at every finite operand. -/
theorem LibmBound.cos_range {f : Float fmt → Float fmt} (B : LibmBound 0 .cos fmt f) {x : Float fmt}
    {q : Rat} (hx : x.toRat? = some q) : ∃ v, (f x).toRat? = some v ∧ -1 ≤ v ∧ v ≤ 1 :=
  range_of_near (B x) hx (CosGe.neg_one q) (CosLe.one q)

/-! ## The bound and the contract have a common implementation -/

/-- At zero the certificates of `sin`, `cos` and `tan` meet their exact values. -/
private theorem trig_zero {q s c : Rat} {P : Rat → Rat → Prop} (hq : q = 0) (h : TrigCert q P)
    (hs : s = 0) (hc : c = 1) : P s c := by
  subst hq hs hc
  obtain ⟨m, hm, h⟩ := h
  have term : ∀ k, expTerm 0 (k + 1) = 0 := fun k => by simp [expTerm, Rat.div_def]
  have sums : ∀ n, sinSum 0 n = 0 ∧ cosSum 0 (n + 1) = 1 := by
    intro n
    induction n with
    | zero => exact ⟨rfl, by decide +kernel⟩
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · rw [sinSum, ih.1, term, term]; decide +kernel
      · rw [cosSum, ih.2, show 4 * (n + 1) = 4 * n + 3 + 1 from rfl, term, term]; decide +kernel
  refine h 0 1 ⟨⟨0, by decide, by decide, by rw [(sums m).1, term]; decide +kernel⟩, ?_,
    by decide, by decide⟩
  cases m with
  | zero => exact ⟨1, by decide, by decide, by decide +kernel⟩
  | succ m => exact ⟨0, by decide, by decide, by rw [(sums m).2]; grind⟩

/-- Every operand has a result that is acceptable and within the bound `0`. -/
theorem LibmOp.exists_near (op : LibmOp) (x : Float fmt) : ∃ r, op.Accepts x r ∧ op.Near 0 x r := by
  cases hop : op.isTrig with
  | false =>
    obtain ⟨r, hr⟩ := op.exists_accepts x
    exact ⟨r, hr, hr.near hop⟩
  | true =>
  cases hq : x.toRat? with
  | none =>
    obtain ⟨r, hr⟩ := op.exists_accepts x
    exact ⟨r, hr, by constructor <;> simp [hq]⟩
  | some q =>
    -- a float with the value at zero, between the certificates
    obtain ⟨r, v, hr, hz, hge, hle⟩ : ∃ (r : Float fmt) (v : Rat), r.toRat? = some v ∧
        (q = 0 → op.AtZero x r) ∧
        (∀ (b : Float fmt) c, b.toRat? = some c → op.Below q c → Float.le b r = true) ∧
        (∀ (b : Float fmt) c, b.toRat? = some c → op.Above q c → Float.le r b = true) := by
      by_cases h0 : q = 0
      · have h1 := representable_intCast (fmt := fmt) 1 (by decide)
        have cert {P : Rat → Rat → Prop} (h : TrigCert q P) : P q 1 := trig_zero h0 h h0 rfl
        cases op with
        | sin =>
          exact ⟨x, q, hq, fun _ => rfl,
            fun b c hb hc => by rw [le_of_toRat hb hq]; exact decide_eq_true (cert hc),
            fun b c hb hc => by rw [le_of_toRat hq hb]; exact decide_eq_true (cert hc)⟩
        | cos =>
          exact ⟨_, _, h1, fun _ => h1,
            fun b c hb hc => by rw [le_of_toRat hb h1]; exact decide_eq_true (cert hc),
            fun b c hb hc => by rw [le_of_toRat h1 hb]; exact decide_eq_true (cert hc)⟩
        | tan =>
          exact ⟨x, q, hq, fun _ => rfl,
            fun b c hb hc => by
              rw [le_of_toRat hb hq]; exact decide_eq_true (by have := cert hc; grind),
            fun b c hb hc => by
              rw [le_of_toRat hq hb]; exact decide_eq_true (by have := cert hc; grind)⟩
        | exp | exp2 | log | log2 | log10 => exact absurd hop (by decide)
      · obtain ⟨r, v, hr, hge, hle⟩ := Float.exists_between (fmt := fmt) (L := op.Below q)
          (U := op.Above q) fun _ _ => LibmOp.Below.consistent
        exact ⟨r, v, hr, fun h => absurd h h0, hge, hle⟩
    have hn := Float.isNaN_false_of_toRat? hq
    refine ⟨r, ⟨by simp [hn], fun neg h => by simp [Float.toRat?, h] at hq,
      fun h => hz (Option.some.inj (hq.symm.trans h)), ?_, fun _ _ _ => Float.isNaN_false_of_toRat? hr,
      fun _ _ _ => ⟨v, hr⟩, ?_, ?_⟩, ?_, ?_⟩
    · intro _ _ hd; cases op <;> first | exact hd.elim | exact absurd hop (by decide)
    · intro _ _ _ _ _ hc; cases op <;> first | exact hc.elim | exact absurd hop (by decide)
    · intro _ _ _ _ _ hc; cases op <;> first | exact hc.elim | exact absurd hop (by decide)
    · intro q' b c d h hb hc hd
      rw [hq] at h; cases h
      exact hge b d hb (hc.mono (by rw [FloatFmt.slack_zero] at hd; grind))
    · intro q' b c d h hb hc hd
      rw [hq] at h; cases h
      exact hle b d hb (hc.mono (by rw [FloatFmt.slack_zero] at hd; grind))

/-- **Non-vacuity**: for every operation and format some routine has the contract and the least
bound. -/
theorem LibmBound.exists (op : LibmOp) (fmt : FloatFmt) :
    ∃ f, LibmContract op fmt f ∧ LibmBound 0 op fmt f :=
  ⟨fun x => (op.exists_near x).choose, fun x => (op.exists_near x).choose_spec.1,
    fun x => (op.exists_near x).choose_spec.2⟩

end Zig
