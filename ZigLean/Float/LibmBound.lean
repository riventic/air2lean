import ZigLean.Float.LibmContract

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

Some routine has `LibmContract` and `LibmBound 0` together, for every operation and format
(`LibmBound.exists` in `ZigLean/Float/LibmMono.lean`, from a routine that is monotone too), so the
hypotheses are satisfiable.
-/

namespace Zig

variable {fmt : FloatFmt}

/-! ## Certificates of the eight operations -/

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
  | exp => exact ExpGe.mono h hc
  | exp2 => exact PowGe.mono h hc
  | log => exact ⟨h.1, ExpLe.mono_left h.2 hc⟩
  | log2 | log10 => exact PowLe.mono_left (by decide) h hc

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
  | exp => exact ExpLe.mono h hc
  | exp2 => exact PowLe.mono h hc
  | log => exact ⟨h.1, ExpGe.mono_left h.2 hc⟩
  | log2 | log10 => exact ⟨h.1, PowGe.mono_left (by decide) h.2 hc⟩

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

/-- The bound `0`: `r` lies between the floats that are certified on one side of the exact value. -/
theorem LibmOp.Near.zero_iff {op : LibmOp} {x r : Float fmt} : op.Near 0 x r ↔
    ∀ q (b : Float fmt) c, x.toRat? = some q → b.toRat? = some c →
      (op.Below q c → Float.le b r = true) ∧ (op.Above q c → Float.le r b = true) := by
  constructor
  · exact fun h q b c hq hb => ⟨fun hc => h.ge q b c c hq hb hc (by rw [FloatFmt.slack_zero]; grind),
      fun hc => h.le q b c c hq hb hc (by rw [FloatFmt.slack_zero]; grind)⟩
  · refine fun h => ⟨fun q b c d hq hb hc hd => ?_, fun q b c d hq hb hc hd => ?_⟩
    · exact (h q b d hq hb).1 (hc.mono (by rw [FloatFmt.slack_zero] at hd; grind))
    · exact (h q b d hq hb).2 (hc.mono (by rw [FloatFmt.slack_zero] at hd; grind))

/-- The contract of an exponential or a logarithm has the bound `0`. -/
theorem LibmOp.Accepts.near {op : LibmOp} (hop : op.isTrig = false) {x r : Float fmt}
    (h : op.Accepts x r) : op.Near 0 x r := by
  obtain ⟨hge, hle⟩ := op.below_above_eq hop
  exact Near.zero_iff.mpr fun q b c hq hb => ⟨fun hc => h.ge q b c hq hb (hge ▸ hc),
    fun hc => h.le q b c hq hb (hle ▸ hc)⟩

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
  exact Float.toRat?_of_le_le r1 r2 ((LibmOp.Near.zero_iff.mp h q _ _ hx r1).1 h1)
    ((LibmOp.Near.zero_iff.mp h q _ _ hx r2).2 h2)

/-- A faithful sine is in `[-1, 1]`, at every finite operand. -/
theorem LibmBound.sin_range {f : Float fmt → Float fmt} (B : LibmBound 0 .sin fmt f) {x : Float fmt}
    {q : Rat} (hx : x.toRat? = some q) : ∃ v, (f x).toRat? = some v ∧ -1 ≤ v ∧ v ≤ 1 :=
  range_of_near (B x) hx (SinGe.neg_one q) (SinLe.one q)

/-- A faithful cosine is in `[-1, 1]`, at every finite operand. -/
theorem LibmBound.cos_range {f : Float fmt → Float fmt} (B : LibmBound 0 .cos fmt f) {x : Float fmt}
    {q : Rat} (hx : x.toRat? = some q) : ∃ v, (f x).toRat? = some v ∧ -1 ≤ v ∧ v ≤ 1 :=
  range_of_near (B x) hx (CosGe.neg_one q) (CosLe.one q)

end Zig
