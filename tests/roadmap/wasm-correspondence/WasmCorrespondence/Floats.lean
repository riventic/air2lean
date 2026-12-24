import ZigLean.Float.Faithful
import ZigLean.Float.LibmContract

/-!
# T05: what the float kernels compute, and what two targets may differ in

* `f64_arith`, `f64_sqrt`, `f64_to_i64` are IEEE operations: one function for every target.
* A **NaN result** has no defined sign or payload. The model returns `.unspecified` for its bits
  (`Float.toBits?`); `Allowed r w` is the set of words `w` a target may return, and two allowed words
  are equal or both NaN (`Allowed.agree`). This is the relation's class `tolerated` with 0 ulp.
* `f32_fma` depends on how the target does `@mulAdd` (`FmaRule`): the instruction of aarch64 rounds
  once, compiler_rt's `fmaf` (x86_64 without FMA, wasm32) rounds the exact `f64` product and sum
  first. The rules are different functions (`FmaRule.eval_injective`), so no equality of targets
  holds; what holds is `FmaRule.tolerated`: the two results are equal, or no `f32` value lies strictly
  between them. This is the class `tolerated` with 1 ulp.
* `f64_sin` is one uninterpreted function per target (`Float.libm`, premise MTH-02). Its contract
  (`LibmContract .sin`) fixes the results at NaN, infinities and zeros and that a finite operand
  gives a finite result, and bounds no error (`sin_tolerated`).
-/

namespace WasmCorrespondence

open Zig

/-! ## The allowed set of a float result -/

/-- The words a target may return for the float result `r`: its bits, or any NaN for a NaN. -/
def Allowed {fmt : FloatFmt} (r : Float fmt) (w : BitVec fmt.width) : Prop :=
  if r.isNaN then (Float.ofBits w : Float fmt).isNaN else w = r.bits

/-- Two targets' words for one result are equal or both NaN. -/
theorem Allowed.agree {fmt : FloatFmt} {r : Float fmt} {w w' : BitVec fmt.width} (h : Allowed r w)
    (h' : Allowed r w') :
    w = w' ∨ (Float.ofBits w : Float fmt).isNaN ∧ (Float.ofBits w' : Float fmt).isNaN := by
  unfold Allowed at h h'
  split at h
  · rename_i hr
    rw [if_pos hr] at h'
    exact .inr ⟨h, h'⟩
  · rename_i hr
    rw [if_neg hr] at h'
    exact .inl (h.trans h'.symm)

/-- Where the model returns a word, it is the only allowed one. -/
theorem Allowed.of_toBits {fmt : FloatFmt} {r : Float fmt} {v w : BitVec fmt.width}
    (h : r.toBits? = pure v) (hw : Allowed r w) : w = v := by
  unfold Float.toBits? at h
  unfold Allowed at hw
  split at h
  · cases congrArg ExceptT.run h
  · rename_i hr
    rw [if_neg hr] at hw
    exact hw.trans (Except.ok.inj (Option.some.inj h))

/-! ## The kernels as functions of floats -/

/-- `x * y + x / y - y`, each operation rounded once. -/
def f64Arith (a b : BitVec 64) : Float .f64 :=
  let x : Float .f64 := Float.ofBits a
  let y : Float .f64 := Float.ofBits b
  Float.sub (Float.add (Float.mul x y) (Float.div x y)) y

/-- `@sqrt`, rounded once. -/
def f64Sqrt (a : BitVec 64) : Float .f64 := Float.sqrt (Float.ofBits a)

/-- `@intFromFloat` to `i64` in a safe mode. -/
def f64ToI64 (a : BitVec 64) : Result (BitVec 64) :=
  Float.toInt true 64 true (Float.ofBits a : Float .f64)

/-! ## `@mulAdd` on `f32` -/

/-- How a target computes `@mulAdd` on `f32`. -/
inductive FmaRule where
  /-- The fused instruction: one rounding. -/
  | fused
  /-- compiler_rt's `fmaf` before Zig 0.17.1: the `f64` sum rounded to `f32`. -/
  | routine
  /-- compiler_rt's `fmaf` from Zig 0.17.1: a sum at an `f32` midpoint is corrected first. -/
  | routine017
  deriving DecidableEq

def FmaRule.eval : FmaRule → Float .f32 → Float .f32 → Float .f32 → Float .f32
  | .fused => Float.fma
  | .routine => Float.fmaRt
  | .routine017 => Float.fmaRt017

/-- `f32_fma` under a rule: the operands are the low 32 bits. -/
def f32Fma (rule : FmaRule) (a b c : BitVec 64) : Float .f32 :=
  rule.eval (Float.ofBits (a.setWidth 32)) (Float.ofBits (b.setWidth 32)) (Float.ofBits (c.setWidth 32))

/-- No float of the format lies strictly between `r` and `r'` (as values: the sign of a zero is not
compared). -/
def Adjacent {fmt : FloatFmt} (r r' : Float fmt) : Prop :=
  ∀ (d : Float fmt) v, d.toRat? = some v →
    Float.le r d = true ∧ Float.le r' d = true ∨ Float.le d r = true ∧ Float.le d r' = true

private theorem FmaRule.faithful (rule : FmaRule) {x y z : Float .f32} {a b c : Rat}
    (hx : x.toRat? = some a) (hy : y.toRat? = some b) (hz : z.toRat? = some c) :
    Float.Faithful (a * b + c) (rule.eval x y z) := by
  cases rule with
  | fused => exact fma_faithful (by decide) (by decide) hx hy hz
  | routine => exact fmaRt_faithful_f32 hx hy hz
  | routine017 => exact fmaRt017_faithful_f32 hx hy hz

/-- **On a NaN or infinite operand every rule gives one result.** -/
theorem FmaRule.eval_of_not_finite (rule : FmaRule) {x y z : Float .f32}
    (h : x.toRat? = none ∨ y.toRat? = none ∨ z.toRat? = none) : rule.eval x y z = Float.fma x y z := by
  cases rule with
  | fused => rfl
  | routine => exact (fmaRt_f32_of_not_finite h).1
  | routine017 => exact (fmaRt_f32_of_not_finite h).2

/-- **The tolerance of `@mulAdd` between two targets**: equal results, or neighbours. There is no
bound on the operands. -/
theorem FmaRule.tolerated (rule rule' : FmaRule) (x y z : Float .f32) :
    rule.eval x y z = rule'.eval x y z ∨ Adjacent (rule.eval x y z) (rule'.eval x y z) := by
  cases hx : x.toRat? with
  | none => exact .inl (by rw [rule.eval_of_not_finite (.inl hx), rule'.eval_of_not_finite (.inl hx)])
  | some a =>
    cases hy : y.toRat? with
    | none =>
      exact .inl (by
        rw [rule.eval_of_not_finite (.inr (.inl hy)), rule'.eval_of_not_finite (.inr (.inl hy))])
    | some b =>
      cases hz : z.toRat? with
      | none =>
        exact .inl (by
          rw [rule.eval_of_not_finite (.inr (.inr hz)), rule'.eval_of_not_finite (.inr (.inr hz))])
      | some c =>
        exact .inr fun d v hd => (rule.faithful hx hy hz).adjacent (rule'.faithful hx hy hz) hd

/-- **Two operand triples tell the rules apart**: the first `routine` from the other two, the second
`fused` from the other two. They are the `cases` of `f32_fma` in `relation.json`, and the recorded
builds return these words. -/
theorem FmaRule.eval_witnesses (rule : FmaRule) :
    (f32Fma rule 0x3f800001 0x3f7fffff 0x28000001).toBits? =
        pure (if rule = .routine then 0x3f800000 else 0x3f800001) ∧
      (f32Fma rule 0x1a000001 0x19fffffe 0x00400001).toBits? =
        pure (if rule = .fused then 0x00400001 else 0x00400002) := by
  have number : ∀ {r : Float .f32} {w : BitVec 32}, r.bits = w →
      (Float.ofBits w : Float .f32).isNaN = false → r.toBits? = pure w := by
    rintro ⟨_⟩ _ rfl hn
    exact if_neg (by rw [show Float.isNaN _ = false from hn]; decide)
  cases rule <;> exact ⟨number (by decide +kernel) (by decide), number (by decide +kernel) (by decide)⟩

/-- **The rules are different functions.** -/
theorem FmaRule.eval_injective {rule rule' : FmaRule}
    (h : ∀ a b c, (f32Fma rule a b c).toBits? = (f32Fma rule' a b c).toBits?) : rule = rule' := by
  have h1 := h 0x3f800001 0x3f7fffff 0x28000001
  have h2 := h 0x1a000001 0x19fffffe 0x00400001
  rw [rule.eval_witnesses.1, rule'.eval_witnesses.1] at h1
  rw [rule.eval_witnesses.2, rule'.eval_witnesses.2] at h2
  replace h1 := Except.ok.inj (Option.some.inj h1)
  replace h2 := Except.ok.inj (Option.some.inj h2)
  revert h1 h2
  cases rule <;> cases rule' <;> decide

/-! ## `@sin` -/

/-- **What two targets' `@sin` share** when each routine meets `LibmContract .sin`: a NaN or infinite
operand gives a NaN on both, a zero gives itself on both, and any other operand gives a finite result
on both. Neither the contract nor the model bounds the distance of two finite results; the ulp of
`relation.json` is an observation. -/
theorem sin_tolerated {f f' : Float .f64 → Float .f64} (C : LibmContract .sin .f64 f)
    (C' : LibmContract .sin .f64 f') (x : Float .f64) :
    (x.toRat? = none → (f x).isNaN = true ∧ (f' x).isNaN = true) ∧
      (x.toRat? = some 0 → f x = x ∧ f' x = x) ∧
      ∀ q, x.toRat? = some q → (∃ v, (f x).toRat? = some v) ∧ ∃ v, (f' x).toRat? = some v := by
  refine ⟨fun h => ?_, fun h => ⟨(C x).atZero h, (C' x).atZero h⟩,
    fun q h => ⟨(C x).finite q h trivial, (C' x).finite q h trivial⟩⟩
  cases hc : x.classify with
  | nan =>
    have hn : x.isNaN = true := by simp only [Float.isNaN, hc]
    exact ⟨(C x).nan hn, (C' x).nan hn⟩
  | inf neg => exact ⟨(C x).atInf neg hc, (C' x).atInf neg hc⟩
  | finite s m e => simp [Float.toRat?, hc] at h

end WasmCorrespondence
