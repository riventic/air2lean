import ZigLean.Float.Between
import ZigLean.Float.Enclosure
import ZigLean.Float.Libm
import ZigLean.Float.TrigEnclosure

/-!
# The contract of a transcendental routine

A call of `@sin`, `@cos`, `@tan`, `@exp`, `@exp2`, `@log`, `@log2` or `@log10` gives the result of one
of the implementations that its profile uses, the opaque functions `Float.libm impl op s` (premise
MTH-02). `LibmContract op fmt f` states what a client may assume about such a function `f`, and
`LibmMeets impl op fmt` that every implementation of the profile has the contract. It is an
open contract (`docs/interfaces.md`, `docs/floats.md` §Contract of a transcendental function):

* a client is proved for every implementation with the contract and never learns which one a call
  uses, nor that two calls use the same one;
* a routine whose Zig code is translated (compiler_rt) proves the contract, without a premise;
* a routine of the platform (libSystem, musl) has it only by premise MTH-08
  (`ZigLean/Float/PlatformLibm.lean`).

`LibmOp.Accepts x r` relates one operand to one result: special values, domain, classification,
and faithful rounding (`ge`, `le`): the result does not pass a float that a certificate of
`ZigLean/Float/Enclosure.lean` puts on one side of the exact value. A result with an error below
one unit in the last place is faithful; the converse holds away from the format's limits. It
bounds no finite result of `sin`, `cos` and `tan`: that is a contract of its own (`LibmBound`,
`ZigLean/Float/LibmBound.lean`), which premise MTH-08 does not give.

An infinite result is faithful for all eight operations (`overflow`): an operation overflows only where
no certificate puts the exact value inside the format, and with the sign of the exact value. So the
result is finite where the exact value is certified inside the format (`LibmOp.FiniteAt`,
`LibmOp.Accepts.finite`): at every finite operand for `sin` and `cos`, at every positive one for the
logarithms. A `tan` can overflow: `tan 177.5` is beyond `f16`.
The contract never says that two calls agree, nor that a function is monotone: a routine can have it and give the
results at two operands in the wrong order. That is a contract of its own too (`LibmMono`,
`ZigLean/Float/LibmMono.lean`).

`LibmContract.exists` shows that every contract has an implementation, so an assumption of one is
satisfiable.
-/

namespace Zig

variable {fmt : FloatFmt}

/-! ## The specification of one operation -/

/-- A finite operand outside the domain: the result is a NaN. -/
def LibmOp.DomainError : LibmOp → Rat → Prop
  | .log, q | .log2, q | .log10, q => q < 0
  | _, _ => False

/-- The result at `-inf` (`neg`) and `+inf`. -/
def LibmOp.AtInf : LibmOp → Bool → Float fmt → Prop
  | .sin, _, r | .cos, _, r | .tan, _, r => r.isNaN = true
  | .exp, neg, r | .exp2, neg, r => r = if neg then Float.zero false else Float.inf false
  | .log, neg, r | .log2, neg, r | .log10, neg, r =>
    if neg then r.isNaN = true else r = Float.inf false

/-- The result at a zero `x`, where the certificates do not determine it. -/
def LibmOp.AtZero : LibmOp → Float fmt → Float fmt → Prop
  | .sin, x, r | .tan, x, r => r = x
  | .cos, _, r => r.toRat? = some 1
  | .exp, _, _ | .exp2, _, _ => True
  | .log, _, r | .log2, _, r | .log10, _, r => r = Float.inf true

/-- `b` is certified to be at most the exact value at `q`. -/
def LibmOp.Ge : LibmOp → Rat → Rat → Prop
  | .sin, _, _ | .cos, _, _ | .tan, _, _ => False
  | .exp, q, b => ExpGe q b
  | .exp2, q, b => PowGe 2 q b
  | .log, q, b => 0 < q ∧ ExpLe b q
  | .log2, q, b => PowLe 2 b q
  | .log10, q, b => PowLe 10 b q

/-- `b` is certified to be at least the exact value at `q`. -/
def LibmOp.Le : LibmOp → Rat → Rat → Prop
  | .sin, _, _ | .cos, _, _ | .tan, _, _ => False
  | .exp, q, b => ExpLe q b
  | .exp2, q, b => PowLe 2 q b
  | .log, q, b => 0 < q ∧ ExpGe b q
  | .log2, q, b => 0 < q ∧ PowGe 2 b q
  | .log10, q, b => 0 < q ∧ PowGe 10 b q

/-- No two certificates contradict each other. -/
theorem LibmOp.Ge.consistent {op : LibmOp} {q a b : Rat} (ha : op.Ge q a) (hb : op.Le q b) :
    a ≤ b := by
  cases op with
  | sin | cos | tan => exact ha.elim
  | exp => exact ExpGe.consistent ha hb
  | exp2 => exact PowGe.consistent ha hb
  | log => exact ExpLe.consistent_log ha.2 hb.2
  | log2 | log10 => exact PowLe.consistent_log (by decide) ha hb.2

/-- `b` is certified to be at most the exact value at `q`, for all eight operations. -/
def LibmOp.Below : LibmOp → Rat → Rat → Prop
  | .sin, q, b => SinGe q b
  | .cos, q, b => CosGe q b
  | .tan, q, b => TanGe q b
  | op, q, b => op.Ge q b

/-- `b` is certified to be at least the exact value at `q`, for all eight operations. -/
def LibmOp.Above : LibmOp → Rat → Rat → Prop
  | .sin, q, b => SinLe q b
  | .cos, q, b => CosLe q b
  | .tan, q, b => TanLe q b
  | op, q, b => op.Le q b

/-- `r` is an acceptable result of `op` at `x`. -/
structure LibmOp.Accepts (op : LibmOp) (x r : Float fmt) : Prop where
  /-- A NaN gives a NaN. -/
  nan : x.isNaN = true → r.isNaN = true
  atInf : ∀ neg, x.classify = .inf neg → op.AtInf neg r
  atZero : x.toRat? = some 0 → op.AtZero x r
  domain : ∀ q, x.toRat? = some q → op.DomainError q → r.isNaN = true
  /-- Inside the domain the result is a number (possibly infinite). -/
  defined : ∀ q, x.toRat? = some q → ¬ op.DomainError q → r.isNaN = false
  /-- An overflow: `+inf` only where no finite float is certified to be at least the exact value, `-inf`
  only where none is certified to be at most it. -/
  overflow : ∀ q (b : Float fmt) c, x.toRat? = some q → b.toRat? = some c →
    (op.Above q c → r.classify ≠ .inf false) ∧ (op.Below q c → r.classify ≠ .inf true)
  /-- Faithful rounding from below: a float certified below the exact value is below `r`. -/
  ge : ∀ q (b : Float fmt) c, x.toRat? = some q → b.toRat? = some c → op.Ge q c →
    Float.le b r = true
  /-- Faithful rounding from above. -/
  le : ∀ q (b : Float fmt) c, x.toRat? = some q → b.toRat? = some c → op.Le q c →
    Float.le r b = true

/-- **The contract of a transcendental routine** `f` for `op` in the format `fmt`: every result is
acceptable. -/
def LibmContract (op : LibmOp) (fmt : FloatFmt) (f : Float fmt → Float fmt) : Prop :=
  ∀ x, op.Accepts x (f x)

/-- Every implementation that the calls of `op` use in the profile `impl` has the property `C`. It
does not say that two of them agree. -/
def LibmImpl.Every (impl : LibmImpl) (op : LibmOp) (C : (Float fmt → Float fmt) → Prop) : Prop :=
  ∀ s, impl.Uses s → C (Float.libm impl op s)

/-- The linked routines and the compiler's own results together are everything a build uses. -/
theorem LibmImpl.Every.of {impl : LibmImpl} {op : LibmOp} {C : (Float fmt → Float fmt) → Prop}
    (hl : ∀ k, C (Float.libm impl op (.linked k)))
    (hc : ∀ k, C (Float.libm impl op (.compiler k))) : impl.Every op C
  | .linked k, _ => hl k
  | .compiler k, _ => hc k

/-- A build whose compiler computes no call itself uses the linked routines only. -/
theorem LibmImpl.Every.of_linked {impl : LibmImpl} {op : LibmOp}
    {C : (Float fmt → Float fmt) → Prop} (h : impl.folds = false)
    (hl : ∀ k, C (Float.libm impl op (.linked k))) : impl.Every op C
  | .linked k, _ => hl k
  | .compiler _, hu => absurd (h.symm.trans hu) (by decide)

/-- **What a client assumes**: every implementation that the calls of `op` use in the profile `impl`
has the contract. It does not say that two of them agree. -/
def LibmMeets (impl : LibmImpl) (op : LibmOp) (fmt : FloatFmt) : Prop :=
  impl.Every op (LibmContract op fmt)

/-- `LibmImpl.Every.of` for the contract. -/
theorem LibmMeets.of {impl : LibmImpl} {op : LibmOp}
    (hl : ∀ k, LibmContract op fmt (Float.libm impl op (.linked k)))
    (hc : ∀ k, LibmContract op fmt (Float.libm impl op (.compiler k))) : LibmMeets impl op fmt :=
  LibmImpl.Every.of hl hc

/-- `LibmImpl.Every.of_linked` for the contract. -/
theorem LibmMeets.of_linked {impl : LibmImpl} {op : LibmOp} (h : impl.folds = false)
    (hl : ∀ k, LibmContract op fmt (Float.libm impl op (.linked k))) : LibmMeets impl op fmt :=
  LibmImpl.Every.of_linked h hl

/-! ## Finite results -/

/-- The exact value at `q` is certified inside the format: between two finite floats. -/
def LibmOp.FiniteAt (fmt : FloatFmt) (op : LibmOp) (q : Rat) : Prop :=
  (∃ (b : Float fmt) (c : Rat), b.toRat? = some c ∧ op.Below q c) ∧
    ∃ (b : Float fmt) (c : Rat), b.toRat? = some c ∧ op.Above q c

/-- A certificate exists only inside the domain. -/
theorem LibmOp.Below.domain {op : LibmOp} {q b : Rat} (h : op.Below q b) : ¬ op.DomainError q := by
  cases op with
  | sin | cos | tan | exp | exp2 => exact id
  | log | log2 | log10 => exact Rat.not_lt.mpr (Rat.le_of_lt h.1)

/-- **A result is finite where the exact value is certified inside the format.** -/
theorem LibmOp.Accepts.finite {op : LibmOp} {x r : Float fmt} (h : op.Accepts x r) (q : Rat)
    (hx : x.toRat? = some q) (hq : op.FiniteAt fmt q) : ∃ v, r.toRat? = some v := by
  obtain ⟨⟨a, c, ha, hc⟩, ⟨b, d, hb, hd⟩⟩ := hq
  have hn := h.defined q hx hc.domain
  cases hr : r.classify with
  | nan => rw [(isNaN_iff r).mpr hr] at hn; cases hn
  | inf neg =>
    cases neg with
    | false => exact absurd hr ((h.overflow q b d hx hb).1 hd)
    | true => exact absurd hr ((h.overflow q a c hx ha).2 hc)
  | finite s m e => exact ⟨_, by rw [Float.toRat?, hr]⟩

/-- A sine is finite at every finite operand. -/
theorem LibmOp.FiniteAt.sin (q : Rat) : LibmOp.sin.FiniteAt fmt q :=
  ⟨⟨_, _, representable_intCast (-1) (by decide), SinGe.neg_one q⟩,
    ⟨_, _, representable_intCast 1 (by decide), SinLe.one q⟩⟩

/-- A cosine is finite at every finite operand. -/
theorem LibmOp.FiniteAt.cos (q : Rat) : LibmOp.cos.FiniteAt fmt q :=
  ⟨⟨_, _, representable_intCast (-1) (by decide), CosGe.neg_one q⟩,
    ⟨_, _, representable_intCast 1 (by decide), CosLe.one q⟩⟩

/-- A tangent is finite on `[-1, 1]`, in every format. Elsewhere it needs a certificate at the operand. -/
theorem LibmOp.FiniteAt.tan {q : Rat} (h1 : -1 ≤ q) (h2 : q ≤ 1) : LibmOp.tan.FiniteAt fmt q :=
  ⟨⟨_, _, representable_intCast (-2) (by decide), TanGe.neg_two h1 h2⟩,
    ⟨_, _, representable_intCast 2 (by decide), TanLe.two h1 h2⟩⟩

/-- The exponential of a nonpositive number is finite. -/
theorem LibmOp.FiniteAt.exp {q : Rat} (hq : q ≤ 0) : LibmOp.exp.FiniteAt fmt q :=
  ⟨⟨_, _, representable_intCast 0 (by decide), ExpGe.zero q⟩,
    ⟨_, _, representable_intCast 1 (by decide), ExpLe.one hq⟩⟩

/-- Every positive float is in `[2^-K, 2^K]` for this `K`. -/
private def FloatFmt.logRange (fmt : FloatFmt) : Nat := fmt.emax.toNat + fmt.prec

private theorem logRange_spec {x : Float fmt} {q : Rat} (hx : x.toRat? = some q) (hq : 0 < q) :
    1 ≤ q * 2 ^ fmt.logRange ∧ q ≤ 2 ^ fmt.logRange := by
  obtain ⟨s, m, e, hc, hv⟩ := exists_finite_of_toRat? hx
  obtain ⟨rfl, hm⟩ := finiteToRat_sign_of_pos hv hq
  have he := (classify_finite_range hc).1
  have hup := (Float.toRat?_range hx).2
  have hK : (fmt.logRange : Int) = fmt.emax + fmt.prec := by
    have : 0 ≤ fmt.emax := by cases fmt <;> decide
    simp only [FloatFmt.logRange]; omega
  have hmin : fmt.emin - fmt.fracBits = 2 - (fmt.logRange : Int) := by
    rw [hK]; cases fmt <;> decide
  generalize fmt.logRange = K at *
  have hle {a b : Int} (h : a ≤ b) : (2 : Rat) ^ a ≤ 2 ^ b := (Rat.zpow_le_zpow_iff (by decide)).mpr h
  have hm1 : (1 : Rat) ≤ m := by
    exact_mod_cast (Rat.natCast_le_natCast.mpr (Nat.one_le_iff_ne_zero.mpr hm) : ((1 : Nat) : Rat) ≤ m)
  rw [← Rat.zpow_natCast]
  constructor
  · rw [← hv, finiteToRat_false_eq_zpow, Rat.mul_assoc, ← Rat.zpow_add (by decide)]
    have h1 := hle (a := 0) (b := e + K) (by omega)
    rw [Rat.zpow_zero] at h1
    have := Rat.mul_le_mul_of_nonneg_right hm1 (show (0 : Rat) ≤ 2 ^ (e + (K : Int)) by grind)
    grind
  · exact Rat.le_trans hup (hle (by have : 1 ≤ fmt.prec := Nat.succ_pos _; omega))

/-- `1 ≤ q 2^K` and `q ≤ 2^K` bound each logarithm of `q` by `2 K`. -/
private theorem log_bounds {op : LibmOp} (hop : op = .log ∨ op = .log2 ∨ op = .log10) {q : Rat} {K : Nat}
    (hq : 0 < q) (h1 : 1 ≤ q * 2 ^ K) (h2 : q ≤ 2 ^ K) :
    op.Below q (-(2 * K : Nat) : Int) ∧ op.Above q ((2 * K : Nat) : Int) := by
  have h2K : (2 : Rat) ^ K ≤ 2 ^ (2 * K) := by
    rw [← Rat.zpow_natCast, ← Rat.zpow_natCast]
    exact (Rat.zpow_le_zpow_iff (by decide)).mpr (by omega)
  -- powers of a base `β ≥ 2`
  have pow {β : Rat} (hβ : 2 ≤ β) :
      PowLe β (-(2 * K : Nat) : Int) q ∧ PowGe β ((2 * K : Nat) : Int) q := by
    have hb := Rat.le_trans h2K (Rat.pow_le_pow_left (by decide) hβ (2 * K))
    have hp : 0 < β ^ (2 * K) := Rat.pow_pos (by grind)
    refine ⟨⟨hq, ?_⟩, .inr ?_⟩
    · rw [Rat.num_intCast, Rat.den_intCast, Rat.pow_one, Rat.zpow_neg, Rat.zpow_natCast]
      refine Rat.le_of_mul_le_mul_right ?_ hp
      rw [Rat.inv_mul_cancel _ (by grind)]
      exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left hb (Rat.le_of_lt hq))
    · rw [Rat.num_intCast, Rat.den_intCast, Rat.pow_one, Rat.zpow_natCast]
      exact Rat.le_trans h2 hb
  -- `(1 + 2K / (2K + 1))^(2K + 1) ≥ 2^K`
  have hn : (0 : Rat) < (2 * K + 1 : Nat) := Rat.natCast_pos.mpr (by omega)
  have key : (2 : Rat) ^ K ≤ (1 + ((2 * K : Nat) : Int) / ((2 * K + 1 : Nat) : Rat)) ^ (2 * K + 1) := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · decide +kernel
    have he : (((2 * K : Nat) : Int) : Rat) / ((2 * K + 1 : Nat) : Rat) * ((2 * K + 1 : Nat) : Rat) =
        ((2 * K : Nat) : Int) := Rat.div_mul_cancel (by grind)
    generalize (((2 * K : Nat) : Int) : Rat) / ((2 * K + 1 : Nat) : Rat) = t at *
    have hK1 : (1 : Rat) ≤ K := by exact_mod_cast (Rat.natCast_le_natCast.mpr hK : ((1 : Nat) : Rat) ≤ K)
    have ht : 1 / 2 ≤ t := Rat.le_of_mul_le_mul_right (by rw [he]; push_cast; grind) hn
    have s1 := Rat.pow_le_pow_left (by decide +kernel) (show (3 / 2 : Rat) ≤ 1 + t by grind) (2 * K + 1)
    refine Rat.le_trans ?_ s1
    rw [Rat.pow_succ, Rat.pow_mul']
    have s2 := Rat.pow_le_pow_left (by decide) (show (2 : Rat) ≤ (3 / 2) ^ 2 by decide +kernel) K
    have s3 : (0 : Rat) < 2 ^ K := Rat.pow_pos (by decide)
    grind
  have idx : ((2 * K : Nat) : Int) < ((2 * K + 1 : Nat) : Rat) := by push_cast; grind
  have h0 : (0 : Rat) ≤ ((2 * K : Nat) : Int) := by push_cast; have := Rat.natCast_nonneg (a := K); grind
  rcases hop with rfl | rfl | rfl
  · refine ⟨⟨hq, 2 * K + 1, ⟨by push_cast at *; grind, by push_cast at *; grind⟩, ?_⟩,
      hq, 2 * K + 1, ⟨by grind, idx⟩, Rat.le_trans h2 key⟩
    rw [Rat.intCast_neg, show ∀ a b : Rat, 1 - -a / b = 1 + a / b from fun a b => by
      rw [Rat.div_def, Rat.div_def]; grind]
    exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left key (Rat.le_of_lt hq))
  · exact ⟨(pow (by decide)).1, hq, (pow (by decide)).2⟩
  · exact ⟨(pow (by decide)).1, hq, (pow (by decide)).2⟩

/-- **A logarithm is finite at every positive finite float**, in every format. -/
theorem LibmOp.FiniteAt.log {op : LibmOp} (hop : op = .log ∨ op = .log2 ∨ op = .log10) {x : Float fmt}
    {q : Rat} (hx : x.toRat? = some q) (hq : 0 < q) : op.FiniteAt fmt q :=
  have h := logRange_spec hx hq
  have hb := log_bounds hop hq h.1 h.2
  have hK : 2 * fmt.logRange ≤ 2 ^ fmt.prec := by cases fmt <;> decide
  ⟨⟨_, _, roundRat_intCast_toRat fmt _ (by rw [Int.natAbs_neg]; exact hK), hb.1⟩,
    ⟨_, _, roundRat_intCast_toRat fmt _ (by rw [Int.natAbs_natCast]; exact hK), hb.2⟩⟩

/-! ## Consequences for a client -/

/-- The exponential of a nonpositive number is in `[0, 1]`, in every format. -/
theorem LibmContract.exp_nonpos {f : Float fmt → Float fmt} (C : LibmContract .exp fmt f)
    {x : Float fmt} {q : Rat} (hx : x.toRat? = some q) (hq : q ≤ 0) :
    ∃ v, (f x).toRat? = some v ∧ 0 ≤ v ∧ v ≤ 1 := by
  have h0 := representable_intCast (fmt := fmt) 0 (by decide)
  have h1 := representable_intCast (fmt := fmt) 1 (by decide)
  exact Float.toRat?_of_le_le h0 h1 ((C x).ge q _ _ hx h0 (ExpGe.zero q))
    ((C x).le q _ _ hx h1 (ExpLe.one hq))

/-- The exponential of `-inf` is `+0`. -/
theorem LibmContract.exp_neg_inf {f : Float fmt → Float fmt} (C : LibmContract .exp fmt f)
    {x : Float fmt} (hx : x.classify = .inf true) : f x = Float.zero false := by
  simpa [LibmOp.AtInf] using (C x).atInf true hx

/-! ## Every contract has an implementation -/

private theorem exists_greatest (N : Nat) (v : Nat → Option Rat) (P : Rat → Prop)
    (h : ∃ i, i < N ∧ ∃ c, v i = some c ∧ P c) :
    ∃ i, i < N ∧ ∃ c, v i = some c ∧ P c ∧ ∀ j, j < N → ∀ d, v j = some d → P d → d ≤ c := by
  induction N with
  | zero => obtain ⟨i, hi, _⟩ := h; omega
  | succ N ih =>
    by_cases hlow : ∃ i, i < N ∧ ∃ c, v i = some c ∧ P c
    · obtain ⟨i, hi, c, hc, hP, hmax⟩ := ih hlow
      by_cases hN : ∃ d, v N = some d ∧ P d ∧ c ≤ d
      · obtain ⟨d, hd, hPd, hcd⟩ := hN
        refine ⟨N, by omega, d, hd, hPd, fun j hj e he hPe => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact Rat.le_trans (hmax j hlt e he hPe) hcd
        · rw [hd] at he; cases he; exact Rat.le_refl
      · refine ⟨i, by omega, c, hc, hP, fun j hj e he hPe => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact hmax j hlt e he hPe
        · exact Rat.not_lt.mp fun hlt => hN ⟨e, he, hPe, Rat.le_of_lt hlt⟩
    · obtain ⟨i, hi, c, hc, hP⟩ := h
      have hiN : i = N := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | he
        · exact absurd ⟨i, hlt, c, hc, hP⟩ hlow
        · exact he
      subst hiN
      refine ⟨i, by omega, c, hc, hP, fun j hj e he hPe => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact absurd ⟨j, hlt, e, he, hPe⟩ hlow
      · rw [hc] at he; cases he; exact Rat.le_refl

/-- A nonempty set of float values has a greatest one. -/
private theorem Float.exists_greatest (g : Rat → Rat) (P : Rat → Prop)
    (h : ∃ (x : Float fmt) (c : Rat), x.toRat? = some c ∧ P c) :
    ∃ (r : Float fmt) (v : Rat), r.toRat? = some v ∧ P v ∧
      ∀ (y : Float fmt) d, y.toRat? = some d → P d → g d ≤ g v := by
  obtain ⟨x, c, hx, hP⟩ := h
  let val (i : Nat) : Float fmt := ⟨BitVec.ofNat _ i⟩
  have hval (y : Float fmt) : val y.bits.toNat = y := by simp [val]
  obtain ⟨_, _, _, _, ⟨_, w, hw, hPw, rfl⟩, hmax⟩ := Zig.exists_greatest (2 ^ fmt.width)
    (fun i => ((val i).toRat?).map g)
    (fun c => ∃ i w, (val i).toRat? = some w ∧ P w ∧ c = g w)
    ⟨x.bits.toNat, x.bits.isLt, g c, by simp [hval, hx], x.bits.toNat, c, by rw [hval, hx], hP, rfl⟩
  exact ⟨_, w, hw, hPw, fun y d hd hPd =>
    hmax y.bits.toNat y.bits.isLt (g d) (by simp [hval, hd]) ⟨_, d, by rw [hval, hd], hPd, rfl⟩⟩

/-- `r` is the greatest float with the property `L`, or the least float if none has it. -/
def Float.IsFloor (L : Rat → Prop) (r : Float fmt) : Prop :=
  ∃ v, r.toRat? = some v ∧ (L v ∨ ∀ (b : Float fmt) c, b.toRat? = some c → v ≤ c) ∧
    ∀ (b : Float fmt) c, b.toRat? = some c → L c → c ≤ v

theorem Float.IsFloor.exists (fmt : FloatFmt) (L : Rat → Prop) : ∃ r : Float fmt, r.IsFloor L := by
  by_cases hL : ∃ (x : Float fmt) (c : Rat), x.toRat? = some c ∧ L c
  · obtain ⟨r, v, hr, hv, hmax⟩ := Float.exists_greatest id L hL
    exact ⟨r, v, hr, .inl hv, hmax⟩
  · obtain ⟨r, v, hr, _, hmax⟩ := Float.exists_greatest (fmt := fmt) (- ·) (fun _ => True)
      ⟨_, _, representable_intCast 0 (by decide), trivial⟩
    exact ⟨r, v, hr, .inr fun b c hb => Rat.neg_le_neg_iff.mp (hmax b c hb trivial),
      fun b c hb hc => absurd ⟨b, c, hb, hc⟩ hL⟩

/-- A floor of `L` lies between the floats of `L` and those above all of `L`. -/
theorem Float.IsFloor.between {L U : Rat → Prop} {r : Float fmt} (hr : r.IsFloor L)
    (h : ∀ a b, L a → U b → a ≤ b) :
    (∀ (b : Float fmt) c, b.toRat? = some c → L c → Float.le b r = true) ∧
      (∀ (b : Float fmt) c, b.toRat? = some c → U c → Float.le r b = true) := by
  obtain ⟨v, hr, hv, hmax⟩ := hr
  refine ⟨fun b c hb hc => ?_, fun b c hb hc => ?_⟩
  · rw [le_of_toRat hb hr]; exact decide_eq_true (hmax b c hb hc)
  · rw [le_of_toRat hr hb]; exact decide_eq_true (hv.elim (h v c · hc) fun hv => hv b c hb)

private theorem Float.toRat?_eq_none_of_isNaN {x : Float fmt} (h : x.isNaN = true) :
    x.toRat? = none := by
  simp [Float.toRat?, (isNaN_iff x).mp h]

/-- The operands that `Accepts.ge`/`le` say nothing about: no certificate at zero or below for a
logarithm. -/
private theorem LibmOp.not_ge_le_of_nonpos {op : LibmOp} {q c : Rat}
    (hop : op = .log ∨ op = .log2 ∨ op = .log10) (hq : q ≤ 0) : ¬ op.Ge q c ∧ ¬ op.Le q c := by
  have hn : ¬ 0 < q := Rat.not_lt.mpr hq
  rcases hop with rfl | rfl | rfl <;>
    exact ⟨fun h => hn h.1, fun h => hn h.1⟩

/-- A finite result inside the domain is acceptable if it has the operation's value at zero and lies
between the certificates. -/
theorem LibmOp.Accepts.of_number {op : LibmOp} {x r : Float fmt} {q v : Rat} (hq : x.toRat? = some q)
    (hr : r.toRat? = some v) (hdom : ¬ op.DomainError q) (hz : q = 0 → op.AtZero x r)
    (hge : ∀ (b : Float fmt) c, b.toRat? = some c → op.Ge q c → Float.le b r = true)
    (hle : ∀ (b : Float fmt) c, b.toRat? = some c → op.Le q c → Float.le r b = true) :
    op.Accepts x r where
  nan h := by rw [Float.isNaN_false_of_toRat? hq] at h; cases h
  atInf neg h := by simp [Float.toRat?, h] at hq
  atZero h := hz (Option.some.inj (hq.symm.trans h))
  domain q' h hd := by rw [hq] at h; cases h; exact absurd hd hdom
  defined _ _ _ := Float.isNaN_false_of_toRat? hr
  overflow _ _ _ _ _ := by constructor <;> intro _ h <;> simp [Float.toRat?, h] at hr
  ge q' b c h hb hg := by rw [hq] at h; cases h; exact hge b c hb hg
  le q' b c h hb hl := by rw [hq] at h; cases h; exact hle b c hb hl

/-- Every operand has an acceptable result. -/
theorem LibmOp.exists_accepts (op : LibmOp) (x : Float fmt) : ∃ r, op.Accepts x r := by
  cases hn : x.isNaN with
  | true =>
    have hx := Float.toRat?_eq_none_of_isNaN hn
    have hc := (isNaN_iff x).mp hn
    exact ⟨x, fun _ => hn, by simp [hc], by simp [hx], by simp [hx], by simp [hx],
      by simp [hx], by simp [hx], by simp [hx]⟩
  | false =>
  cases hq : x.toRat? with
  | none =>
    obtain ⟨neg, hc⟩ : ∃ neg, x.classify = .inf neg := by
      cases hc : x.classify with
      | nan => simp [(isNaN_iff x).mpr hc] at hn
      | inf neg => exact ⟨neg, rfl⟩
      | finite s m e => simp [Float.toRat?, hc] at hq
    obtain ⟨r, hr⟩ : ∃ r : Float fmt, op.AtInf neg r := by
      cases op <;> cases neg <;>
        first
          | exact ⟨Float.nan, isNaN_nan⟩
          | exact ⟨Float.zero false, rfl⟩
          | exact ⟨Float.inf false, rfl⟩
    exact ⟨r, by simp [hn], fun neg' h => by rw [hc] at h; cases h; exact hr, by simp [hq],
      by simp [hq], by simp [hq], by simp [hq], by simp [hq], by simp [hq]⟩
  | some q =>
    have hc : ∀ neg, x.classify ≠ .inf neg := by
      intro neg h; simp [Float.toRat?, h] at hq
    by_cases hdom : op.DomainError q
    · -- outside the domain
      obtain ⟨hop, hneg⟩ : (op = .log ∨ op = .log2 ∨ op = .log10) ∧ q < 0 := by
        cases op <;> simp_all [LibmOp.DomainError]
      have hno := fun c => LibmOp.not_ge_le_of_nonpos (c := c) hop (Rat.le_of_lt hneg)
      refine ⟨Float.nan, by simp [hn], fun neg h => absurd h (hc neg), ?_, fun _ _ _ => by simp,
        ?_, ?_, ?_, ?_⟩
      · intro h; rw [hq] at h; cases h; exact absurd hneg Rat.lt_irrefl
      · intro q' h hd; rw [hq] at h; cases h; exact absurd hdom hd
      · intro _ _ _ _ _
        have hnan := (isNaN_iff _).mp (isNaN_nan (fmt := fmt))
        exact ⟨fun _ => by simp [hnan], fun _ => by simp [hnan]⟩
      · intro q' b c h _ hge; rw [hq] at h; cases h; exact absurd hge (hno c).1
      · intro q' b c h _ hle; rw [hq] at h; cases h; exact absurd hle (hno c).2
    by_cases hlogz : (op = .log ∨ op = .log2 ∨ op = .log10) ∧ q = 0
    · -- the pole of a logarithm
      obtain ⟨hop, rfl⟩ := hlogz
      have hno := fun c => LibmOp.not_ge_le_of_nonpos (c := c) hop Rat.le_refl
      refine ⟨Float.inf true, by simp [hn], fun neg h => absurd h (hc neg),
        fun _ => by rcases hop with rfl | rfl | rfl <;> rfl, ?_, fun _ _ _ => by simp, ?_, ?_, ?_⟩
      · intro q' h hd; rw [hq] at h; cases h; exact absurd hd hdom
      · intro q' b c h _; rw [hq] at h; cases h
        exact ⟨fun _ => by cases fmt <;> decide,
          fun hb => absurd (by rcases hop with rfl | rfl | rfl <;> exact hb) (hno c).1⟩
      · intro q' b c h _ hge; rw [hq] at h; cases h; exact absurd hge (hno c).1
      · intro q' b c h _ hle; rw [hq] at h; cases h; exact absurd hle (hno c).2
    -- a number
    by_cases hsc : op = .sin ∨ op = .cos ∨ op = .tan
    · have h1 := representable_intCast (fmt := fmt) 1 (by decide)
      rcases hsc with rfl | rfl | rfl
      · exact ⟨x, .of_number hq hq hdom (fun _ => rfl) (fun _ _ _ h => h.elim) fun _ _ _ h => h.elim⟩
      · exact ⟨_, .of_number hq h1 hdom (fun _ => h1) (fun _ _ _ h => h.elim) fun _ _ _ h => h.elim⟩
      · exact ⟨x, .of_number hq hq hdom (fun _ => rfl) (fun _ _ _ h => h.elim) fun _ _ _ h => h.elim⟩
    · obtain ⟨r, hr⟩ := Float.IsFloor.exists fmt (op.Ge q)
      obtain ⟨hge, hle⟩ := hr.between (U := op.Le q) fun _ _ => LibmOp.Ge.consistent
      obtain ⟨_, hv, _⟩ := hr
      exact ⟨r, .of_number hq hv hdom (fun _ => by cases op <;> simp_all [LibmOp.AtZero]) hge hle⟩

/-- **Non-vacuity**: every contract, for every operation and format, has an implementation. -/
theorem LibmContract.exists (op : LibmOp) (fmt : FloatFmt) : ∃ f, LibmContract op fmt f :=
  ⟨fun x => (op.exists_accepts x).choose, fun x => (op.exists_accepts x).choose_spec⟩

end Zig
