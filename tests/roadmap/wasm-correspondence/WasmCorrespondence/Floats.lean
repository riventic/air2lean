import ZigLean.Float.Faithful
import ZigLean.Float.LibmCall
import ZigLean.Float.LibmContract

/-!
# T05: what the float kernels compute, and what two targets may differ in

* `f64_arith`, `f64_sqrt`, `f64_to_i64` are IEEE operations: one function for every target.
* A **NaN result** has no defined sign or payload. The model returns `.unspecified` for its bits
  (`Zig.Float.toBits?`); `Allowed r w` is the set of words `w` a target may return, and two allowed words
  are equal or both NaN (`Allowed.agree`). This is the relation's class `tolerated` with 0 ulp.
* `f32_fma` depends on how the target does `@mulAdd` (`FmaRule`): the instruction of aarch64 rounds
  once, compiler_rt's `fmaf` (x86_64 without FMA, wasm32) rounds the exact `f64` product and sum
  first. Where the target calls `fmaf`, LLVM may instead fold the call, which rounds once
  (`FmaRule.routes`), and the program does not tell which. So the translation has a value exactly where
  all routes give the same (`FloatKernels.Meets.f32_fma_value_iff`), and two targets that both have a
  value have one value (`FloatKernels.Meets.f32_fma_agree`). For all operands and all routes, two
  results are equal, or no `f32` value lies strictly between them (`FmaRule.routes_tolerated`). This is
  the class `tolerated` with 1 ulp.
* `f64_sin` is a call of an uninterpreted function (`Zig.Float.libmCall`, premise MTH-02): one per target
  and implementation that its build may use, picked by a word of the oracle. The contract of all of them
  (`LibmMeets`, `LibmContract .sin` for each) fixes the results at NaN, infinities and zeros and that a finite operand
  gives a finite result, and bounds no error (`sin_tolerated`).
-/

namespace WasmCorrespondence

open Zig

/-! ## The allowed set of a float result -/

/-- The words a target may return for the float result `r`: its bits, or any NaN for a NaN. -/
def Allowed {fmt : FloatFmt} (r : Float fmt) (w : BitVec fmt.width) : Prop :=
  if r.isNaN then (Zig.Float.ofBits w : Float fmt).isNaN = true else w = r.bits

/-- Two targets' words for one result are equal or both NaN. -/
theorem Allowed.agree {fmt : FloatFmt} {r : Float fmt} {w w' : BitVec fmt.width} (h : Allowed r w)
    (h' : Allowed r w') :
    w = w' ∨ (Zig.Float.ofBits w : Float fmt).isNaN ∧ (Zig.Float.ofBits w' : Float fmt).isNaN := by
  unfold Allowed at h h'
  split at h
  · rename_i hr
    rw [ite_eq_left hr] at h'
    exact .inr ⟨h, h'⟩
  · rename_i hr
    rw [ite_eq_right hr] at h'
    exact .inl (h.trans h'.symm)

/-- Where the model returns a word, it is the only allowed one. -/
theorem Allowed.of_toBits {fmt : FloatFmt} {r : Float fmt} {v w : BitVec fmt.width}
    (h : r.toBits? = pure v) (hw : Allowed r w) : w = v := by
  unfold Zig.Float.toBits? at h
  unfold Allowed at hw
  split at h
  · cases congrArg ExceptT.run h
  · rename_i hr
    rw [ite_eq_right hr] at hw
    exact hw.trans (Except.ok.inj (Option.some.inj h))

/-! ## The kernels as functions of floats -/

/-- `x * y + x / y - y`, each operation rounded once. -/
def f64Arith (a b : BitVec 64) : Float .f64 :=
  let x : Float .f64 := Zig.Float.ofBits a
  let y : Float .f64 := Zig.Float.ofBits b
  Zig.Float.sub (Zig.Float.add (Zig.Float.mul x y) (Zig.Float.div x y)) y

/-- `@sqrt`, rounded once. -/
def f64Sqrt (a : BitVec 64) : Float .f64 := Zig.Float.sqrt (Zig.Float.ofBits a)

/-- `@intFromFloat` to `i64` in a safe mode. -/
def f64ToI64 (a : BitVec 64) : Result (BitVec 64) :=
  Zig.Float.toInt true 64 true (Zig.Float.ofBits a : Float .f64)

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
  | .fused => Zig.Float.fma
  | .routine => Zig.Float.fmaRt
  | .routine017 => Zig.Float.fmaRt017

/-- The translations' names for the rules on `f32`: the guard excludes `f80` encodings only, and the
`…Fused` routines of an aarch64 translation use the instruction. -/
theorem fma_rules (x y z : Float .f32) :
    Zig.Float.fmaRtChk x y z = pure (Zig.Float.fmaRt x y z) ∧
      Zig.Float.fmaRt017Chk x y z = pure (Zig.Float.fmaRt017 x y z) ∧
      Zig.Float.fmaRtFused x y z = Zig.Float.fma x y z ∧
      Zig.Float.fmaRt017Fused x y z = Zig.Float.fma x y z :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The routine or instruction by which the translation of a target with this rule computes the first
route of a `@mulAdd` on `f32`. -/
def FmaRule.call : FmaRule → Float .f32 → Float .f32 → Float .f32 → Result (Float .f32)
  | .fused => fun x y z => pure (Zig.Float.fmaRtFused x y z)
  | .routine => Zig.Float.fmaRtChk
  | .routine017 => Zig.Float.fmaRt017Chk

/-- What a build may compute for a `@mulAdd` on `f32`: with the instruction, the one rounding; with
`fmaf`, its result in either order of the factors, or the one rounding where LLVM folds the call. -/
def FmaRule.routes (rule : FmaRule) (x y z : Float .f32) : List (Float .f32) :=
  match rule with
  | .fused => [FmaRule.fused.eval x y z]
  | _ => [rule.eval x y z, rule.eval y x z, FmaRule.fused.eval x y z]

/-- `f32_fma` under a rule: the operands are the low 32 bits. For `fmaf` it is the routine's result,
one of the routes. -/
def f32Fma (rule : FmaRule) (a b c : BitVec 64) : Float .f32 :=
  rule.eval (Zig.Float.ofBits (a.setWidth 32)) (Zig.Float.ofBits (b.setWidth 32)) (Zig.Float.ofBits (c.setWidth 32))

/-- The routes of `f32_fma` on its operands' low 32 bits. -/
def f32FmaRoutes (rule : FmaRule) (a b c : BitVec 64) : List (Float .f32) :=
  rule.routes (Zig.Float.ofBits (a.setWidth 32)) (Zig.Float.ofBits (b.setWidth 32)) (Zig.Float.ofBits (c.setWidth 32))

/-- **All routes agree exactly where the rule's own result is the single rounding**, and their value is
that one. -/
theorem FmaRule.routes_eq_iff (rule : FmaRule) (x y z r : Float .f32) :
    (∀ r' ∈ rule.routes x y z, r' = r) ↔
      rule.eval x y z = FmaRule.fused.eval x y z ∧ FmaRule.fused.eval x y z = r := by
  have comm : rule.eval y x z = rule.eval x y z ∨ rule = .fused := by
    cases rule with
    | fused => exact .inr rfl
    | routine => exact .inl (fmaRt_f32_comm y x z).1
    | routine017 => exact .inl (fmaRt_f32_comm y x z).2
  cases rule <;> simp_all [FmaRule.routes] <;>
    exact ⟨fun h => ⟨h.1.trans h.2.symm, h.2⟩, fun h => ⟨h.1.trans h.2, h.2⟩⟩

/-- No float of the format lies strictly between `r` and `r'` (as values: the sign of a zero is not
compared). -/
def Adjacent {fmt : FloatFmt} (r r' : Float fmt) : Prop :=
  ∀ (d : Float fmt) v, d.toRat? = some v →
    Zig.Float.le r d = true ∧ Zig.Float.le r' d = true ∨ Zig.Float.le d r = true ∧ Zig.Float.le d r' = true

private theorem FmaRule.faithful (rule : FmaRule) {x y z : Float .f32} {a b c : Rat}
    (hx : x.toRat? = some a) (hy : y.toRat? = some b) (hz : z.toRat? = some c) :
    Zig.Float.Faithful (a * b + c) (rule.eval x y z) := by
  cases rule with
  | fused => exact fma_faithful (by decide) (by decide) hx hy hz
  | routine => exact fmaRt_faithful_f32 hx hy hz
  | routine017 => exact fmaRt017_faithful_f32 hx hy hz

/-- **On a NaN or infinite operand every rule gives one result.** -/
theorem FmaRule.eval_of_not_finite (rule : FmaRule) {x y z : Float .f32}
    (h : x.toRat? = none ∨ y.toRat? = none ∨ z.toRat? = none) : rule.eval x y z = Zig.Float.fma x y z := by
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

/-- **The tolerance covers every route of every rule**: whatever way each of two builds computes a
`@mulAdd` on `f32`, the results are equal or neighbours. -/
theorem FmaRule.routes_tolerated {rule rule' : FmaRule} {x y z r r' : Float .f32}
    (h : r ∈ rule.routes x y z) (h' : r' ∈ rule'.routes x y z) : r = r' ∨ Adjacent r r' := by
  have some_rule {rule : FmaRule} {r} (h : r ∈ rule.routes x y z) : ∃ rule' : FmaRule, r = rule'.eval x y z := by
    cases rule with
    | fused => exact ⟨.fused, by simpa [FmaRule.routes] using h⟩
    | routine =>
      simp only [FmaRule.routes, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h
      · exact ⟨.routine, h⟩
      · exact ⟨.routine, h.trans (fmaRt_f32_comm y x z).1⟩
      · exact ⟨.fused, h⟩
    | routine017 =>
      simp only [FmaRule.routes, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h
      · exact ⟨.routine017, h⟩
      · exact ⟨.routine017, h.trans (fmaRt_f32_comm y x z).2⟩
      · exact ⟨.fused, h⟩
  obtain ⟨s, rfl⟩ := some_rule h
  obtain ⟨s', rfl⟩ := some_rule h'
  exact s.tolerated s' x y z

/-- **Two operand triples tell the rules apart**: the first `routine` from the other two, the second
`fused` from the other two. They are the `cases` of `f32_fma` in `relation.json`, and the recorded
builds return these words. -/
theorem FmaRule.eval_witnesses (rule : FmaRule) :
    (f32Fma rule 0x3f800001 0x3f7fffff 0x28000001).toBits? =
        pure (if rule = .routine then 0x3f800000 else 0x3f800001) ∧
      (f32Fma rule 0x1a000001 0x19fffffe 0x00400001).toBits? =
        pure (if rule = .fused then 0x00400001 else 0x00400002) := by
  have number : ∀ {r : Float .f32} {w : BitVec 32}, r.bits = w →
      (Zig.Float.ofBits w : Float .f32).isNaN = false → r.toBits? = pure w := by
    rintro ⟨_⟩ _ rfl hn
    exact ite_eq_right (by rw [Bool.not_eq_true]; exact hn)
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
    fun q h => ⟨(C x).finite q h (.sin q), (C' x).finite q h (.sin q)⟩⟩
  cases hc : x.classify with
  | nan =>
    have hn : x.isNaN = true := by simp only [Zig.Float.isNaN, hc]
    exact ⟨(C x).nan hn, (C' x).nan hn⟩
  | inf neg => exact ⟨(C x).atInf neg hc, (C' x).atInf neg hc⟩
  | finite s m e => simp [Zig.Float.toRat?, hc] at h

/-! ## The contract -/

/-- What of a target profile the float kernels' results depend on. -/
structure FloatProfile where
  fma : FmaRule
  libm : LibmImpl

/-- The translations of the float kernels of `kernels.zig` for one target profile. -/
structure FloatKernels where
  f64_arith : BitVec 64 → BitVec 64 → Result (BitVec 64)
  f64_sqrt : BitVec 64 → Result (BitVec 64)
  f64_to_i64 : BitVec 64 → Result (BitVec 64)
  f32_fma : BitVec 64 → BitVec 64 → BitVec 64 → Result (BitVec 64)
  f64_sin : BitVec 64 → MemM (BitVec 64)

/-- The bits of an `f32` result in a `u64`; a NaN's are `.unspecified`. -/
def f32Word (r : Float .f32) : Result (BitVec 64) := (BitVec.setWidth 64) <$> r.toBits?

/-- The contract's `f32_fma` under a rule: the word of the single rounding where the rule's own result
is the same float, `.unspecified` elsewhere. For `.fused` it is the word for all operands. -/
def f32FmaWord (rule : FmaRule) (a b c : BitVec 64) : Result (BitVec 64) :=
  if f32Fma rule a b c = f32Fma .fused a b c then f32Word (f32Fma .fused a b c) else throw .unspecified

/-- With the instruction there is one route: the word for all operands. -/
theorem f32FmaWord_fused (a b c : BitVec 64) : f32FmaWord .fused a b c = f32Word (f32Fma .fused a b c) :=
  ite_eq_left rfl

/-- A `@mulAdd` on `f32` as the translation of a target with this rule computes it. -/
def FmaRule.compute : FmaRule → Float .f32 → Float .f32 → Float .f32 → Result (Float .f32)
  | .fused => FmaRule.fused.call
  | rule => Zig.Float.fmaRoutes rule.call []

/-- The contract's word is that of the translation's `@mulAdd` (`fmaRoutes_f32`). -/
theorem f32FmaWord_eq (rule : FmaRule) (a b c : BitVec 64) :
    f32FmaWord rule a b c = (rule.compute (Zig.Float.ofBits (a.setWidth 32))
      (Zig.Float.ofBits (b.setWidth 32)) (Zig.Float.ofBits (c.setWidth 32)) >>= f32Word) := by
  cases rule with
  | fused => exact f32FmaWord_fused a b c
  | routine =>
    simp only [FmaRule.compute, FmaRule.call]
    rw [(fmaRoutes_f32 _ _ _).1]; unfold f32FmaWord f32Fma FmaRule.eval; split <;> rfl
  | routine017 =>
    simp only [FmaRule.compute, FmaRule.call]
    rw [(fmaRoutes_f32 _ _ _).2]; unfold f32FmaWord f32Fma FmaRule.eval; split <;> rfl

/-- **The routine itself has a result for all operands**: what the call of `fmaf` returns (or the
instruction gives) is the word of the rule's float. It is a statement about the routine, not about a
compiled `@mulAdd`, which need not call it. -/
theorem fmaf_routine_word (rule : FmaRule) (a b c : BitVec 64) :
    (rule.call (Zig.Float.ofBits (a.setWidth 32)) (Zig.Float.ofBits (b.setWidth 32))
      (Zig.Float.ofBits (c.setWidth 32)) >>= f32Word) = f32Word (f32Fma rule a b c) := by
  cases rule <;> rfl

/-- One call of `@sin` in the profile `impl`, and the bits of its result; a NaN's are `.unspecified`. -/
def sinCall (impl : LibmImpl) (a : BitVec 64) : MemM (BitVec 64) := do
  let r ← Zig.Float.libmCall impl .sin (Zig.Float.ofBits a : Float .f64)
  r.toBits?

/-- The contract of `f64_sin` for a target with the profile `impl`. -/
def SinMeets (impl : LibmImpl) (f : BitVec 64 → MemM (BitVec 64)) : Prop :=
  ∀ a, f a = sinCall impl a

/-- The memory after a call that reads one word of the oracle (`Zig.Float.libmCall_run`). -/
def afterCall (m : Mem) : Mem := { m with arbitraryNext := m.arbitraryNext + 1 }

/-- The contract of a translation for the float profile `p`: only `f32_fma` and `f64_sin` mention
it. -/
structure FloatKernels.Meets (k : FloatKernels) (p : FloatProfile) : Prop where
  arith : ∀ a b, k.f64_arith a b = (f64Arith a b).toBits?
  sqrt : ∀ a, k.f64_sqrt a = (f64Sqrt a).toBits?
  to_i64 : ∀ a, k.f64_to_i64 a = f64ToI64 a
  fma : ∀ a b c, k.f32_fma a b c = f32FmaWord p.fma a b c
  sin : SinMeets p.libm k.f64_sin

/-! ## What two translations share -/

/-- **The IEEE kernels do not depend on the target**: translations that meet the contract, for any two
profiles, are the same functions on them. A NaN result is `.unspecified` in both, so the words that
two targets return agree up to a NaN's bits (`Allowed.agree`). -/
theorem FloatKernels.Meets.ieee_agree {k k' : FloatKernels} {p p' : FloatProfile} (h : k.Meets p)
    (h' : k'.Meets p') :
    k.f64_arith = k'.f64_arith ∧ k.f64_sqrt = k'.f64_sqrt ∧ k.f64_to_i64 = k'.f64_to_i64 := by
  refine ⟨?_, ?_, ?_⟩
  · funext a b; rw [h.arith, h'.arith]
  · funext a; rw [h.sqrt, h'.sqrt]
  · funext a; rw [h.to_i64, h'.to_i64]

/-- **When a translation has a value of `f32_fma`, and which**: exactly when all routes of its target and
version agree on the operands, on a float that is not a NaN; the value is that float's word. -/
theorem FloatKernels.Meets.f32_fma_value_iff {k : FloatKernels} {p : FloatProfile} (h : k.Meets p)
    (a b c w : BitVec 64) :
    k.f32_fma a b c = pure w ↔ ∃ r, (∀ r' ∈ f32FmaRoutes p.fma a b c, r' = r) ∧ f32Word r = pure w := by
  simp only [f32FmaRoutes, FmaRule.routes_eq_iff]
  rw [h.fma]
  unfold f32FmaWord
  split
  · rename_i e
    exact ⟨fun hw => ⟨_, ⟨e, rfl⟩, hw⟩, fun ⟨_, ⟨_, hr⟩, hw⟩ => by
      subst hr; exact hw⟩
  · rename_i e
    refine ⟨fun hw => ?_, fun ⟨_, ⟨e', _⟩, _⟩ => absurd e' e⟩
    cases congrArg ExceptT.run hw

/-- **`@mulAdd` on `f32` between two targets**: where both translations have a value, it is one value.
What two builds may return where one of them has none is `FmaRule.routes_tolerated`. -/
theorem FloatKernels.Meets.f32_fma_agree {k k' : FloatKernels} {p p' : FloatProfile}
    (h : k.Meets p) (h' : k'.Meets p') {a b c w w' : BitVec 64} (hw : k.f32_fma a b c = pure w)
    (hw' : k'.f32_fma a b c = pure w') : w = w' := by
  rw [h.fma, f32FmaWord] at hw
  rw [h'.fma, f32FmaWord] at hw'
  split at hw
  · split at hw'
    · exact Except.ok.inj (Option.some.inj (hw.symm.trans hw'))
    · cases congrArg ExceptT.run hw'
  · cases congrArg ExceptT.run hw

/-- **The two operand triples on a translation**: no value where the routine's word
(`FmaRule.eval_witnesses`) is not the word of the single rounding, `0x3f800001` and `0x00400001`. -/
theorem FloatKernels.Meets.f32_fma_witnesses {k : FloatKernels} {p : FloatProfile} (h : k.Meets p) :
    k.f32_fma 0x3f800001 0x3f7fffff 0x28000001 =
        (if p.fma = .routine then throw .unspecified else pure 0x3f800001) ∧
      k.f32_fma 0x1a000001 0x19fffffe 0x00400001 =
        (if p.fma = .fused then pure 0x00400001 else throw .unspecified) := by
  obtain ⟨h1, h2⟩ := p.fma.eval_witnesses
  obtain ⟨f1, f2⟩ := FmaRule.fused.eval_witnesses
  have ne {r r' : Float .f32} {w w' : BitVec 32} (hr : r.toBits? = pure w) (hr' : r'.toBits? = pure w')
      (hw : w ≠ w') : r ≠ r' := by
    rintro rfl; exact hw (Except.ok.inj (Option.some.inj (hr.symm.trans hr')))
  rw [h.fma, h.fma, f32FmaWord, f32FmaWord]
  cases hp : p.fma <;> rw [hp] at h1 h2 <;> refine ⟨?_, ?_⟩
  · rw [ite_eq_left rfl, f32Word, f1]; rfl
  · rw [ite_eq_left rfl, f32Word, f2]; rfl
  · rw [ite_eq_right (ne h1 f1 (by decide))]; rfl
  · rw [ite_eq_right (ne h2 f2 (by decide))]; rfl
  · rw [ite_eq_left (by decide +kernel), f32Word, f1]; rfl
  · rw [ite_eq_right (ne h2 f2 (by decide))]; rfl

/-- A NaN or infinite operand leaves no tolerance. -/
theorem FloatKernels.Meets.f32_fma_agree_of_not_finite {k k' : FloatKernels} {p p' : FloatProfile}
    (h : k.Meets p) (h' : k'.Meets p') (a b c : BitVec 64)
    (hn : (Zig.Float.ofBits (a.setWidth 32) : Float .f32).toRat? = none ∨
      (Zig.Float.ofBits (b.setWidth 32) : Float .f32).toRat? = none ∨
      (Zig.Float.ofBits (c.setWidth 32) : Float .f32).toRat? = none) :
    k.f32_fma a b c = k'.f32_fma a b c := by
  have e (rule : FmaRule) : f32Fma rule a b c = f32Fma .fused a b c := FmaRule.eval_of_not_finite _ hn
  rw [h.fma, h'.fma, f32FmaWord, f32FmaWord, ite_eq_left (e _), ite_eq_left (e _)]

/-- **Two targets have one `f32_fma` exactly when they do `@mulAdd` the same way**: the values and the
operands without a value are the same. -/
theorem FloatKernels.Meets.f32_fma_eq_iff {k k' : FloatKernels} {p p' : FloatProfile} (h : k.Meets p)
    (h' : k'.Meets p') : k.f32_fma = k'.f32_fma ↔ p.fma = p'.fma := by
  refine ⟨fun e => ?_, fun e => funext fun a => funext fun b => funext fun c => by rw [h.fma, h'.fma, e]⟩
  obtain ⟨h1, h2⟩ := h.f32_fma_witnesses
  obtain ⟨h1', h2'⟩ := h'.f32_fma_witnesses
  rw [e] at h1 h2
  replace h1 := congrArg ExceptT.run (h1.symm.trans h1')
  replace h2 := congrArg ExceptT.run (h2.symm.trans h2')
  revert h1 h2
  cases p.fma <;> cases p'.fma <;> intro h1 h2 <;> first | rfl | (cases h1; done) | (cases h2; done)

/-- One call of `@sin` gives the word of the result of an implementation that the profile uses, whatever
the oracle's words are. -/
theorem sinCall_run (impl : LibmImpl) (a : BitVec 64) (m : Mem) :
    ∃ s, impl.Uses s ∧ (sinCall impl a).run m =
      (·, afterCall m) <$> (Zig.Float.libm impl .sin s (Zig.Float.ofBits a : Float .f64)).toBits? := by
  refine ⟨_, impl.uses_pick (m.arbitrary.getD m.arbitraryNext 0), ?_⟩
  change StateT.run (liftM (Zig.Float.toBits? (Zig.Float.libm impl .sin
    (impl.pick (m.arbitrary.getD m.arbitraryNext 0)) (Zig.Float.ofBits a : Float .f64))) : MemM (BitVec 64))
    (afterCall m) = _
  generalize Zig.Float.toBits? _ = w
  rcases w with _ | _ | _ <;> rfl

/-- **`@sin` between two targets** when every implementation that each of them uses (a linked routine
or the compiler's own result) meets the contract, for any two memories and so any oracle: the word of
a zero is itself on both, a NaN or infinite operand gives an unspecified NaN on both, and any other
operand gives the word of a finite float on each, with no bound on their distance (`sin_tolerated`).
The call changes nothing but the oracle's position. -/
theorem SinMeets.tolerated {f f' : BitVec 64 → MemM (BitVec 64)} {i i' : LibmImpl}
    (h : SinMeets i f) (h' : SinMeets i' f') (C : LibmMeets i .sin .f64) (C' : LibmMeets i' .sin .f64)
    (a : BitVec 64) (m m' : Mem) :
    let x : Float .f64 := Zig.Float.ofBits a
    (x.toRat? = none → (f a).run m = throw .unspecified ∧ (f' a).run m' = throw .unspecified) ∧
      (x.toRat? = some 0 → (f a).run m = pure (a, afterCall m) ∧ (f' a).run m' = pure (a, afterCall m')) ∧
      ∀ q, x.toRat? = some q → ∃ r r' : Float .f64, (f a).run m = pure (r.bits, afterCall m) ∧
        (f' a).run m' = pure (r'.bits, afterCall m') ∧ (∃ v, r.toRat? = some v) ∧ ∃ v, r'.toRat? = some v := by
  have number : ∀ {r : Float .f64} {v}, r.toRat? = some v → r.toBits? = pure r.bits := by
    intro r v hv
    unfold Zig.Float.toRat? at hv
    unfold Zig.Float.toBits? Zig.Float.isNaN
    cases hc : r.classify <;> simp_all
  have nan : ∀ {r : Float .f64}, r.isNaN = true → r.toBits? = throw .unspecified := by
    intro r hr; rw [Zig.Float.toBits?, ite_eq_left hr]
  obtain ⟨s, hs, e⟩ := sinCall_run i a m
  obtain ⟨s', hs', e'⟩ := sinCall_run i' a m'
  obtain ⟨t1, t2, t3⟩ := sin_tolerated (C s hs) (C' s' hs') (Zig.Float.ofBits a)
  rw [h a, h' a, e, e']
  refine ⟨fun hx => ?_, fun hx => ?_, fun q hq => ?_⟩
  · rw [nan (t1 hx).1, nan (t1 hx).2]; exact ⟨rfl, rfl⟩
  · rw [(t2 hx).1, (t2 hx).2, number hx]; exact ⟨rfl, rfl⟩
  · obtain ⟨⟨v, hv⟩, v', hv'⟩ := t3 q hq
    refine ⟨_, _, ?_, ?_, ⟨v, hv⟩, v', hv'⟩
    · rw [number hv]; rfl
    · rw [number hv']; rfl

end WasmCorrespondence
