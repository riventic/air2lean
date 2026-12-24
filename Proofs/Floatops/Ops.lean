import ZigLean
import ZigLean.Float.RoutesLemmas
import ZigLean.Witness

/-!
# The float ops of `examples/floatops/floatops.zig`, for every translation

`floatops` is a test bench: `opN` dispatches on `sel` to one float op, and the diff test checks
each op against the compiled Zig bit for bit. The theorems are stated here once, over the code
of the bench (`Code`) for a target's float rules (`FloatTarget`) and a Zig version's
compiler-rt helpers (`F128Rt`, `FmaRt`), with no translation named. A translation proves that
its functions have that code (`Proofs/Floatops/Proofs.lean` for the public translation,
`Proofs/Floatops/ProofsCases.lean` for each golden case) and gets every theorem.

- `Code.op16_spec` … `Code.op64_spec`: every `sel` picks its op (`opSpec`). `/`, `@divTrunc` and
  `@divFloor` are `Float.div` on every version and target for `f16`..`f64`. Multiplication and
  remainder use the compiler-rt helpers selected by this example; `@mulAdd` is the target's,
  with the version's `fma.zig` (`FloatTarget.fmaRt`). `Code.op16_other` …: a `sel` of 26 or
  more returns `a` unchanged.
- `f80` differs by target (`docs/floats.md` §Targets): `Code.op80_spec` (x86_64, the x87) is
  `opSpec`, and excludes a pseudo-denormal numerator because f80 floor/ceil changed in 0.16.0 and
  f80 trunc in 0.17.0 (`docs/floats.md` groups H and I); `Code.op80_spec_aarch64` (both aarch64
  targets, soft float) is `opSpec80A64`.
- `Code.op128_spec_full`: every `sel` of `op128` is `opSpec128`, whose division family and
  `@sqrt` use the profile's helpers (`ZigLean/Float/CompilerRt.lean`,
  `ZigLean/Float/RoundTrip.lean`); `Code.op128_eq_opSpec_of_special`: a NaN, infinite or zero
  operand gives `opSpec`, the IEEE result.
- `Code.cmp64_nan`: with a NaN operand only `!=` is true (IEEE 754: NaN is unordered).
-/

namespace Floatops

/-- The bitmask of `cmp64`: bit 0 `<`, bit 1 `<=`, bit 2 `==`, bit 3 `!=`, bit 4 `>=`, bit 5 `>`. -/
def cmpMask {fmt : Zig.FloatFmt} (a b : Zig.Float fmt) : BitVec 8 :=
  (if Zig.Float.lt a b then 1 else 0) ||| (if Zig.Float.le a b then 2 else 0) |||
  (if Zig.Float.eq a b then 4 else 0) ||| (if Zig.Float.ne a b then 8 else 0) |||
  (if Zig.Float.ge a b then 16 else 0) ||| (if Zig.Float.gt a b then 32 else 0)

theorem classify_of_isNaN {fmt : Zig.FloatFmt} {x : Zig.Float fmt} (h : x.isNaN = true) :
    x.classify = .nan := by
  unfold Zig.Float.isNaN at h; split at h <;> simp_all

/-- `<` with a NaN operand is false. -/
theorem lt_nan {fmt : Zig.FloatFmt} {a b : Zig.Float fmt} (h : a.isNaN ∨ b.isNaN) :
    Zig.Float.lt a b = false := by
  unfold Zig.Float.lt
  rcases h with h | h <;> rw [classify_of_isNaN h] <;>
    rcases a.classify with _ | _ | _ <;> rcases b.classify with _ | _ | _ <;> rfl

/-- `==` with a NaN operand is false, also NaN == NaN. -/
theorem eq_nan {fmt : Zig.FloatFmt} {a b : Zig.Float fmt} (h : a.isNaN ∨ b.isNaN) :
    Zig.Float.eq a b = false := by
  unfold Zig.Float.eq
  rcases h with h | h <;> rw [classify_of_isNaN h] <;>
    rcases a.classify with _ | _ | _ <;> rcases b.classify with _ | _ | _ <;> rfl

theorem cmpMask_nan {fmt : Zig.FloatFmt} (a b : Zig.Float fmt) (h : a.isNaN ∨ b.isNaN) :
    cmpMask a b = 8 := by
  have h' : b.isNaN ∨ a.isNaN := h.symm
  simp only [cmpMask, Zig.Float.le, Zig.Float.ne, Zig.Float.ge, Zig.Float.gt, lt_nan h,
    lt_nan h', eq_nan h, eq_nan h']
  rfl

/-- A `sel` of 26 or more is not one of the 26 op selectors. -/
theorem sel_ne {sel : BitVec 8} (h : 26 ≤ sel.toNat) (k : BitVec 8) (hk : k.toNat < 26) :
    (sel == k) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]; intro he; subst he; omega

/-! ### Targets and profiles -/

/-- The float rules of a translation's target (`docs/floats.md` §Targets, the translator's
`Dialect.floatRules`). A legacy profile is x86_64. `aarch64` is aarch64-macos (baseline
`apple_m1`, with `fullfp16`); `aarch64Generic` is aarch64-linux (baseline `generic`, without). -/
inductive FloatTarget where
  | x86_64
  | aarch64
  | aarch64Generic
  deriving DecidableEq, Repr

/-- The `fma.zig` of a translation (`docs/floats.md` §Per-version differences): `v017` is Zig
0.17.1's, which fixed three cases of the earlier source (`Zig.Float.fmaRt017`); `legacy` is the
source of Zig 0.14.1 to 0.16.0 (`Zig.Float.fmaRt`). -/
inductive FmaRt where
  | legacy
  | v017
  deriving DecidableEq, Repr

/-! Where the build has several routes to a result (`docs/floats.md` §Routes), the op is the
`…Routes` function: the value on which every route agrees, else `.unspecified`. Which ops those are
is the translator's table (`Air2Lean.Dialect.severalRoutes`, `mulAddRoutes?`). -/

/-- `@mulAdd` in `compiler-rt` mode on a target, with the translation's `fma.zig`. x86_64 calls
compiler_rt for every format (group B); the `f128` call is the only route. aarch64 has a fused
instruction for `f16`/`f32`/`f64` and calls compiler_rt for `f80`/`f128`
(`Zig.Float.fmaRtFused`/`fmaRt017Fused`); on aarch64-linux `f128` is `long double`, which has
routes. Without `fullfp16` (and on x86_64) an `f16` `@mulAdd` is done in a wider format and
rounded back: up to 0.16.0 in `f32`, from 0.17.1 in `f64` on the extended operands (the translator's
`F16MulAdd.viaF64`). The version of the `fma.zig` stands for that of the compiler. -/
def FloatTarget.fmaRt {fmt : Zig.FloatFmt} : FloatTarget → FmaRt →
    Zig.Float fmt → Zig.Float fmt → Zig.Float fmt → Zig.Result (Zig.Float fmt)
  | .x86_64, .legacy, a, b, c => match fmt with
    | .f128 => Zig.Float.fmaRtChk a b c
    | .f16 => Zig.Float.fmaRoutes Zig.Float.fmaRtChk [Zig.Float.fmaChk] a b c
    | _ => Zig.Float.fmaRoutes Zig.Float.fmaRtChk [] a b c
  | .x86_64, .v017, a, b, c => match fmt with
    | .f128 => Zig.Float.fmaRt017Chk a b c
    | .f16 => Zig.Float.fmaRoutes (Zig.Float.viaF64 Zig.Float.fmaRt017Chk)
        [Zig.Float.viaF64 Zig.Float.fmaChk] a b c
    | _ => Zig.Float.fmaRoutes Zig.Float.fmaRt017Chk [] a b c
  | .aarch64, .legacy, a, b, c => pure (Zig.Float.fmaRtFused a b c)
  | .aarch64, .v017, a, b, c => pure (Zig.Float.fmaRt017Fused a b c)
  | .aarch64Generic, .legacy, a, b, c => match fmt with
    | .f16 => Zig.Float.fmaRoutes Zig.Float.fmaChk [] a b c
    | .f128 => Zig.Float.fmaRoutes Zig.Float.fmaRtChk [] a b c
    | _ => pure (Zig.Float.fmaRtFused a b c)
  | .aarch64Generic, .v017, a, b, c => match fmt with
    | .f16 => Zig.Float.fmaRoutes (Zig.Float.viaF64 Zig.Float.fmaChk) [] a b c
    | .f128 => Zig.Float.fmaRoutes Zig.Float.fmaRt017Chk [] a b c
    | _ => pure (Zig.Float.fmaRt017Fused a b c)

/-- `f128` `*` and `/` have several routes: where Zig emits LLVM's operation, on aarch64-linux
(`f128` is its `long double`) and from 0.17.1 on x86_64-linux. -/
def FloatTarget.routes128 : FloatTarget → FmaRt → Bool
  | .aarch64Generic, _ | .x86_64, .v017 => true
  | .x86_64, .legacy | .aarch64, _ => false

/-- `*`: compiler_rt's helper on `f128`, IEEE elsewhere (`Zig.Float.mulRt`). -/
def FloatTarget.mul {fmt : Zig.FloatFmt} (t : FloatTarget) (fr : FmaRt) (a b : Zig.Float fmt) :
    Zig.Result (Zig.Float fmt) :=
  match fmt with
  | .f128 => if t.routes128 fr then Zig.Float.mulRoutes a b else pure (Zig.Float.mulRt a b)
  | _ => pure (Zig.Float.mulRt a b)

/-- `@rem`: on x86_64 `f80` LLVM's `fmodl`, which has several routes. -/
def FloatTarget.rem {fmt : Zig.FloatFmt} : FloatTarget → Zig.Float fmt → Zig.Float fmt →
    Zig.Result (Zig.Float fmt)
  | .x86_64, a, b => match fmt with
    | .f80 => Zig.Float.remRoutes a b
    | _ => Zig.Float.remRtChk a b
  | .aarch64, a, b | .aarch64Generic, a, b => Zig.Float.remRtChk a b

/-- `@mod`, on the remainder of `FloatTarget.rem`. -/
def FloatTarget.mod {fmt : Zig.FloatFmt} : FloatTarget → Zig.Float fmt → Zig.Float fmt →
    Zig.Result (Zig.Float fmt)
  | .x86_64, a, b => match fmt with
    | .f80 => Zig.Float.modRoutes a b
    | _ => Zig.Float.modRtChk a b
  | .aarch64, a, b | .aarch64Generic, a, b => Zig.Float.modRtChk a b

/-- The compiler-rt helper profile of a translation (`docs/floats.md` §Per-version
differences): `legacy` is Zig 0.14.1 and 0.15.2, `v016` is Zig 0.16.0 and later. -/
inductive F128Rt where
  | legacy
  | v016
  deriving DecidableEq, Repr

/-- `f128` `/` of a profile. `legacy`: IEEE `Float.div` with a nonzero subnormal quotient
flushed to a signed zero (`Zig.Float.divRt_eq_div_of_not_subnormal`,
`Zig.Float.divRt_of_subnormal`). `v016`: IEEE `Float.div` for a NaN, infinite or zero operand
(`Zig.Float.divRt016_eq_div_of_special`) and for operands whose binary exponents differ by at
least −16381 (`Zig.Float.divRt016_eq_div_of_exp`); else the port of `divtf3.zig`'s subnormal
path. -/
def F128Rt.div : F128Rt → Zig.F128 → Zig.F128 → Zig.F128
  | .legacy => Zig.Float.divRt
  | .v016 => Zig.Float.divRt016

/-- `f128` `@sqrt` of a profile. `legacy`: the `f64` root, extended back
(`Zig.Float.sqrtF128ViaF64`; IEEE `Float.sqrt` for a NaN, infinite or zero operand:
`Zig.sqrtF128ViaF64_eq_sqrt_of_special`). `v016`: IEEE `Float.sqrt`. -/
def F128Rt.sqrt : F128Rt → Zig.F128 → Zig.F128
  | .legacy => Zig.Float.sqrtF128ViaF64
  | .v016 => Zig.Float.sqrt

/-- `f128` `/` on a target, and with `round` the `@div…` built on it: the profile's helper, or
where the division has several routes the value on which they agree. -/
def FloatTarget.div128 (t : FloatTarget) (rt : F128Rt) (fr : FmaRt) (round : Zig.F128 → Zig.F128)
    (a b : Zig.F128) : Zig.Result Zig.F128 :=
  if t.routes128 fr then Zig.Float.divRoutes rt.div round a b else pure (round (rt.div a b))

/-- aarch64 `f80` `@sqrt` of a profile: `legacy`'s soft-float `__sqrtx` rounds through `f64`
(`Zig.Float.sqrtF80ViaF64`); `v016`'s is correctly rounded. -/
def F128Rt.sqrt80 : F128Rt → Zig.F80 → Zig.F80
  | .legacy => Zig.Float.sqrtF80ViaF64
  | .v016 => Zig.Float.sqrt

/-! ### Every selector -/

/-- The op that `sel` picks on a target, in the model (`docs/floats.md` §Semantics). `/`,
`@divTrunc` and `@divFloor` are `Float.div` then `trunc`/`floor`: on `f16`..`f64` that is the
model of every Zig version and target, on `f80` of x86_64 (aarch64: `opSpec80A64`). The
targets differ in `@mulAdd` (`FloatTarget.fmaRt`), which also depends on the `fma.zig` of the Zig
version (`FmaRt`), and in the ops with several routes: `f128` `*` (`FloatTarget.mul`) and `f80`
`@rem` and `@mod`.

The functions are memory functions, because a transcendental call (`sel` 18 to 25) reads a word of the
oracle that picks its routine (`Zig.Float.libmCall`). An equation with `opSpec` says that both sides
make the same calls, never that two calls agree. -/
def opSpec {fmt : Zig.FloatFmt} (t : FloatTarget) (L : Zig.LibmImpl) (fr : FmaRt) (sel : BitVec 8)
    (a b c : Zig.Float fmt) : Zig.MemM (Zig.Float fmt) :=
  match sel.toNat with
  | 0 => pure (Zig.Float.add a b)
  | 1 => pure (Zig.Float.sub a b)
  | 2 => t.mul fr a b
  | 3 => pure (Zig.Float.div a b)
  | 4 => t.fmaRt fr a b c
  | 5 => pure (Zig.Float.trunc (Zig.Float.div a b))
  | 6 => pure (Zig.Float.floor (Zig.Float.div a b))
  | 7 => t.rem a b
  | 8 => t.mod a b
  | 9 => pure (Zig.Float.sqrt a)
  | 10 => Zig.Float.floorChk a
  | 11 => Zig.Float.ceilChk a
  | 12 => Zig.Float.truncChk a
  | 13 => Zig.Float.roundChk a
  | 14 => pure (Zig.Float.abs a)
  | 15 => pure (Zig.Float.neg a)
  | 16 => Zig.Float.minChk a b
  | 17 => Zig.Float.maxChk a b
  -- The profile's own transcendental calls (`L`, the translation's `libmImpl`; MTH-02).
  | 18 => Zig.Float.libmCall L .sin a
  | 19 => Zig.Float.libmCall L .cos a
  | 20 => Zig.Float.libmCall L .tan a
  | 21 => Zig.Float.libmCall L .exp a
  | 22 => Zig.Float.libmCall L .exp2 a
  | 23 => Zig.Float.libmCall L .log a
  | 24 => Zig.Float.libmCall L .log2 a
  | 25 => Zig.Float.libmCall L .log10 a
  | _ => pure a

theorem opSpec_other {fmt : Zig.FloatFmt} (t : FloatTarget) (L : Zig.LibmImpl) (fr : FmaRt)
    {sel : BitVec 8} (h : 26 ≤ sel.toNat) (a b c : Zig.Float fmt) :
    opSpec t L fr sel a b c = pure a := by
  unfold opSpec
  split <;> first | omega | rfl

nonvacuity_witness opSpec_other :=
  ⟨.f32, .x86_64, default, .v017, 26, by decide, Zig.Float.ofBits 0, Zig.Float.ofBits 0, Zig.Float.ofBits 0, trivial⟩

/-- A `sel` below 26 is `BitVec.ofNat 8 n` for an `n` below 26. -/
theorem sel_lt {sel : BitVec 8} (h : ¬26 ≤ sel.toNat) :
    ∃ n, n < 26 ∧ sel = BitVec.ofNat 8 n :=
  ⟨sel.toNat, by omega, by simp⟩

/-- The `f80` operands that `op80`'s selector reads on aarch64: every op except the sign-bit ops
(`@abs`, `-x`) and an unlisted `sel` calls a soft-float routine on them. -/
def f80Reads (sel : BitVec 8) (a b c : Zig.F80) : List Zig.F80 :=
  match sel.toNat with
  | 4 => [a, b, c]
  | 0 | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 16 | 17 => [a, b]
  | 14 | 15 => []
  | n => if n < 26 then [a] else []

/-- aarch64 `f80` (soft float, `docs/floats.md` §Targets): `opSpec` after
`Zig.Float.softF80Chk` of the operands the selector reads, except that `/`, `@divTrunc` and
`@divFloor` use `__divxf3` (`Zig.Float.divXf3`) and, before 0.16.0, `@sqrt` rounds through
`f64` (`F128Rt.sqrt80`). -/
def opSpec80A64 (L : Zig.LibmImpl) (rt : F128Rt) (fr : FmaRt) (sel : BitVec 8) (a b c : Zig.F80) :
    Zig.MemM Zig.F80 := do
  Zig.Float.softF80Chk (f80Reads sel a b c) (pure ())
  match sel.toNat with
  | 3 => pure (Zig.Float.divXf3 a b)
  | 5 => pure (Zig.Float.divTruncXf3 a b)
  | 6 => pure (Zig.Float.divFloorXf3 a b)
  | 9 => pure (rt.sqrt80 a)
  | _ => opSpec .aarch64 L fr sel a b c

theorem opSpec80A64_other (L : Zig.LibmImpl) (rt : F128Rt) (fr : FmaRt) {sel : BitVec 8}
    (h : 26 ≤ sel.toNat) (a b c : Zig.F80) : opSpec80A64 L rt fr sel a b c = pure a := by
  have hr : f80Reads sel a b c = [] := by
    unfold f80Reads
    split
    all_goals first | omega | rfl | exact if_neg (by omega)
  unfold opSpec80A64
  simp only [hr, Zig.Float.softF80Chk, List.any_nil, Bool.false_eq_true, ite_false]
  split <;> first | omega | exact opSpec_other _ _ _ h a b c

/-- The check before an op is the check around it (`opSpec80A64` checks first, because a transcendental
call is no `Zig.Result`; the translator wraps every other op). -/
theorem softF80Chk_bind (xs : List Zig.F80) (r : Zig.Result Zig.F80) :
    (do Zig.Float.softF80Chk xs (pure ()); r : Zig.MemM Zig.F80) = Zig.Float.softF80Chk xs r := by
  unfold Zig.Float.softF80Chk
  split <;> rfl

theorem softF80Chk_bind_pure (xs : List Zig.F80) (x : Zig.F80) :
    (do Zig.Float.softF80Chk xs (pure ()); pure x : Zig.MemM Zig.F80) =
      Zig.Float.softF80Chk xs (pure x) :=
  softF80Chk_bind xs (pure x)

/-- `softF80Chk` excludes a pseudo-denormal, so the legacy floor/ceil wrappers agree with the
current ones under it. -/
theorem softF80Chk_floorRtLegacy (a : Zig.F80) :
    (Zig.Float.softF80Chk [a] (Zig.Float.floorRtLegacyChk a) : Zig.Result Zig.F80) =
      Zig.Float.softF80Chk [a] (Zig.Float.floorChk a) := by
  unfold Zig.Float.softF80Chk
  cases h : a.isPseudoDenormalF80
  · rw [Zig.Float.floorRtLegacyChk_eq a h]
  · simp [Zig.Float.isNoncanonicalF80, h]

theorem softF80Chk_ceilRtLegacy (a : Zig.F80) :
    (Zig.Float.softF80Chk [a] (Zig.Float.ceilRtLegacyChk a) : Zig.Result Zig.F80) =
      Zig.Float.softF80Chk [a] (Zig.Float.ceilChk a) := by
  unfold Zig.Float.softF80Chk
  cases h : a.isPseudoDenormalF80
  · rw [Zig.Float.ceilRtLegacyChk_eq a h]
  · simp [Zig.Float.isNoncanonicalF80, h]

/-- The same for 0.17.1's f80 `@trunc` (`truncRt017Chk`, group I). -/
theorem softF80Chk_truncRt017 (a : Zig.F80) :
    (Zig.Float.softF80Chk [a] (Zig.Float.truncRt017Chk a) : Zig.Result Zig.F80) =
      Zig.Float.softF80Chk [a] (Zig.Float.truncChk a) := by
  unfold Zig.Float.softF80Chk
  cases h : a.isPseudoDenormalF80
  · rw [Zig.Float.truncRt017Chk_eq a h]
  · simp [Zig.Float.isNoncanonicalF80, h]

/-- The `f128` op that `sel` picks for a target and profile: `opSpec`, except the division
family and `@sqrt` (`sel` 3, 5, 6, 9), which use the profile's helpers. -/
def opSpec128 (t : FloatTarget) (L : Zig.LibmImpl) (rt : F128Rt) (fr : FmaRt) (sel : BitVec 8)
    (a b c : Zig.F128) : Zig.MemM Zig.F128 :=
  match sel.toNat with
  | 3 => t.div128 rt fr id a b
  | 5 => t.div128 rt fr Zig.Float.trunc a b
  | 6 => t.div128 rt fr Zig.Float.floor a b
  | 9 => pure (rt.sqrt a)
  | _ => opSpec t L fr sel a b c

theorem opSpec128_of_ne (t : FloatTarget) (L : Zig.LibmImpl) (rt : F128Rt) (fr : FmaRt)
    {sel : BitVec 8} (hs : sel ≠ 3 ∧ sel ≠ 5 ∧ sel ≠ 6 ∧ sel ≠ 9) (a b c : Zig.F128) :
    opSpec128 t L rt fr sel a b c = opSpec t L fr sel a b c := by
  have hne : ∀ k : BitVec 8, sel ≠ k → sel.toNat ≠ k.toNat := fun k hk h =>
    hk (BitVec.eq_of_toNat_eq h)
  have h3 := hne 3 hs.1
  have h5 := hne 5 hs.2.1
  have h6 := hne 6 hs.2.2.1
  have h9 := hne 9 hs.2.2.2
  unfold opSpec128
  split <;> simp_all

theorem opSpec128_other (t : FloatTarget) (L : Zig.LibmImpl) (rt : F128Rt) (fr : FmaRt)
    {sel : BitVec 8} (h : 26 ≤ sel.toNat) (a b c : Zig.F128) :
    opSpec128 t L rt fr sel a b c = pure a := by
  unfold opSpec128
  split <;> first | omega | exact opSpec_other _ _ _ h a b c

/-- A selector is outside the division family and `@sqrt`, or one of them. -/
theorem sel_cases128 (sel : BitVec 8) :
    (sel ≠ 3 ∧ sel ≠ 5 ∧ sel ≠ 6 ∧ sel ≠ 9) ∨ sel = 3 ∨ sel = 5 ∨ sel = 6 ∨ sel = 9 := by
  by_cases h3 : sel = 3
  · exact .inr (.inl h3)
  by_cases h5 : sel = 5
  · exact .inr (.inr (.inl h5))
  by_cases h6 : sel = 6
  · exact .inr (.inr (.inr (.inl h6)))
  by_cases h9 : sel = 9
  · exact .inr (.inr (.inr (.inr h9)))
  exact .inl ⟨h3, h5, h6, h9⟩

/-- `@divExact` on `f64`: the quotient rounded and truncated (`docs/floats.md` §Semantics).
An inexact quotient is illegal behaviour (`.illegal`, `docs/illegal-behavior.md`) unless it is
NaN: ReleaseSafe's safety check catches only that one, and panics. -/
def divExactSpec (a b : Zig.F64) : Zig.Result Zig.F64 :=
  let q := Zig.Float.div a b
  if q.isNaN || Zig.Float.exactQuotient a b q then
    let t := Zig.Float.trunc q
    if Zig.Float.eq t (Zig.Float.floor t) then pure t else throw .panic
  else throw .illegal

/-! ### The code of the bench -/

/-- A selector of 26 or more returns `a` unchanged. -/
def Others {fmt : Zig.FloatFmt}
    (op : BitVec 8 → Zig.Float fmt → Zig.Float fmt → Zig.Float fmt → Zig.MemM (Zig.Float fmt)) :
    Prop :=
  ∀ sel : BitVec 8, 26 ≤ sel.toNat → ∀ a b c, op sel a b c = pure a

/-- Each of the 26 selectors computes `spec`. -/
def Sels {fmt : Zig.FloatFmt}
    (spec op : BitVec 8 → Zig.Float fmt → Zig.Float fmt → Zig.Float fmt → Zig.MemM (Zig.Float fmt)) :
    Prop :=
  ∀ n, n < 26 → ∀ a b c, op (BitVec.ofNat 8 n) a b c = spec (BitVec.ofNat 8 n) a b c

theorem eq_of_sels {fmt : Zig.FloatFmt}
    {spec op : BitVec 8 → Zig.Float fmt → Zig.Float fmt → Zig.Float fmt → Zig.MemM (Zig.Float fmt)}
    (hspec : Others spec) (ho : Others op) (hs : Sels spec op) (sel : BitVec 8)
    (a b c : Zig.Float fmt) : op sel a b c = spec sel a b c := by
  by_cases h : 26 ≤ sel.toNat
  · rw [ho sel h, hspec sel h]
  · obtain ⟨n, hn, rfl⟩ := sel_lt h
    exact hs n hn a b c

/-- `op80`'s selectors on the translation's target: the x87 (`opSpec`, for a numerator that is
not pseudo-denormal) on x86_64, soft float (`opSpec80A64`) on aarch64. -/
def Sels80 (t : FloatTarget) (L : Zig.LibmImpl) (rt : F128Rt) (fr : FmaRt)
    (op80 : BitVec 8 → Zig.F80 → Zig.F80 → Zig.F80 → Zig.MemM Zig.F80) : Prop :=
  (t = .x86_64 → ∀ n, n < 26 → ∀ a b c, a.isPseudoDenormalF80 = false →
    op80 (BitVec.ofNat 8 n) a b c = opSpec .x86_64 L fr (BitVec.ofNat 8 n) a b c) ∧
  (t ≠ .x86_64 → Sels (opSpec80A64 L rt fr) op80)

/-- The code of the bench in one translation, on target `t` with libm `L` and the compiler-rt
helpers `rt`, `fr` of its Zig version: the equations of its seven functions. -/
structure Code (t : FloatTarget) (L : Zig.LibmImpl) (rt : F128Rt) (fr : FmaRt)
    (op16 : BitVec 8 → Zig.F16 → Zig.F16 → Zig.F16 → Zig.MemM Zig.F16)
    (op32 : BitVec 8 → Zig.F32 → Zig.F32 → Zig.F32 → Zig.MemM Zig.F32)
    (op64 : BitVec 8 → Zig.F64 → Zig.F64 → Zig.F64 → Zig.MemM Zig.F64)
    (op80 : BitVec 8 → Zig.F80 → Zig.F80 → Zig.F80 → Zig.MemM Zig.F80)
    (op128 : BitVec 8 → Zig.F128 → Zig.F128 → Zig.F128 → Zig.MemM Zig.F128)
    (cmp64 : Zig.F64 → Zig.F64 → Zig.Result (BitVec 8))
    (divExact64 : Zig.F64 → Zig.F64 → Zig.Result Zig.F64) : Prop where
  others16 : Others op16
  sels16 : Sels (opSpec t L fr) op16
  others32 : Others op32
  sels32 : Sels (opSpec t L fr) op32
  others64 : Others op64
  sels64 : Sels (opSpec t L fr) op64
  others80 : Others op80
  sels80 : Sels80 t L rt fr op80
  others128 : Others op128
  sels128 : Sels (opSpec128 t L rt fr) op128
  cmp64_eq : ∀ a b, cmp64 a b = pure (cmpMask a b)
  divExact64_eq : ∀ a b, divExact64 a b = divExactSpec a b

namespace Code

variable {t : FloatTarget} {L : Zig.LibmImpl} {rt : F128Rt} {fr : FmaRt}
  {op16 : BitVec 8 → Zig.F16 → Zig.F16 → Zig.F16 → Zig.MemM Zig.F16}
  {op32 : BitVec 8 → Zig.F32 → Zig.F32 → Zig.F32 → Zig.MemM Zig.F32}
  {op64 : BitVec 8 → Zig.F64 → Zig.F64 → Zig.F64 → Zig.MemM Zig.F64}
  {op80 : BitVec 8 → Zig.F80 → Zig.F80 → Zig.F80 → Zig.MemM Zig.F80}
  {op128 : BitVec 8 → Zig.F128 → Zig.F128 → Zig.F128 → Zig.MemM Zig.F128}
  {cmp64 : Zig.F64 → Zig.F64 → Zig.Result (BitVec 8)}
  {divExact64 : Zig.F64 → Zig.F64 → Zig.Result Zig.F64}
  (hc : Code t L rt fr op16 op32 op64 op80 op128 cmp64 divExact64)
include hc

theorem op16_spec (sel : BitVec 8) (a b c : Zig.F16) : op16 sel a b c = opSpec t L fr sel a b c :=
  eq_of_sels (fun _ h => opSpec_other t L fr h) hc.others16 hc.sels16 sel a b c

theorem op32_spec (sel : BitVec 8) (a b c : Zig.F32) : op32 sel a b c = opSpec t L fr sel a b c :=
  eq_of_sels (fun _ h => opSpec_other t L fr h) hc.others32 hc.sels32 sel a b c

theorem op64_spec (sel : BitVec 8) (a b c : Zig.F64) : op64 sel a b c = opSpec t L fr sel a b c :=
  eq_of_sels (fun _ h => opSpec_other t L fr h) hc.others64 hc.sels64 sel a b c

/-- x86_64 `f80` (the x87): every selector is `opSpec`. Legacy f80 floor/ceil extend to f128,
which misreads a pseudo-denormal's value; with that noncanonical encoding excluded, every
selector has the same spec across versions. -/
theorem op80_spec (ht : t = .x86_64) (sel : BitVec 8) (a b c : Zig.F80)
    (ha : a.isPseudoDenormalF80 = false) : op80 sel a b c = opSpec .x86_64 L fr sel a b c := by
  by_cases h : 26 ≤ sel.toNat
  · rw [hc.others80 sel h, opSpec_other .x86_64 L fr h]
  · obtain ⟨n, hn, rfl⟩ := sel_lt h
    exact hc.sels80.1 ht n hn a b c ha

/-- aarch64 `f80` (macOS and Linux: `f80` takes no `fullfp16` instruction): every selector is
`opSpec80A64` of the translation's version profile. -/
theorem op80_spec_aarch64 (ht : t ≠ .x86_64) (sel : BitVec 8) (a b c : Zig.F80) :
    op80 sel a b c = opSpec80A64 L rt fr sel a b c :=
  eq_of_sels (fun _ h => opSpec80A64_other L rt fr h) hc.others80 (hc.sels80.2 ht) sel a b c

/-- `f128`, every selector: `op128` is `opSpec128` of the translation's target and profile. -/
theorem op128_spec_full (sel : BitVec 8) (a b c : Zig.F128) :
    op128 sel a b c = opSpec128 t L rt fr sel a b c :=
  eq_of_sels (fun _ h => opSpec128_other t L rt fr h) hc.others128 hc.sels128 sel a b c

/-- `f128`: every `sel` outside the division family and `@sqrt` (`sel` 3, 5, 6, 9) is `opSpec`
of the translation's target. -/
theorem op128_spec (sel : BitVec 8) (hs : sel ≠ 3 ∧ sel ≠ 5 ∧ sel ≠ 6 ∧ sel ≠ 9)
    (a b c : Zig.F128) : op128 sel a b c = opSpec t L fr sel a b c := by
  rw [hc.op128_spec_full, opSpec128_of_ne _ _ _ _ hs]

/-- `f128` on every Zig version and target: with a NaN, infinite or zero `a` (no finite class
with a nonzero mantissa) every selector is `opSpec`, i.e. IEEE division and `@sqrt`; with such
a `b` every selector except `@sqrt` is. The two division profiles and the legacy `@sqrt` differ
from IEEE only on finite nonzero operands. -/
theorem op128_eq_opSpec_of_special (sel : BitVec 8) (a b c : Zig.F128)
    (h : (∀ s m e, a.classify = .finite s m e → m = 0) ∨
      ((∀ s m e, b.classify = .finite s m e → m = 0) ∧ sel ≠ 9)) :
    op128 sel a b c = opSpec t L fr sel a b c := by
  have hdiv : rt.div a b = Zig.Float.div a b := by
    have h' := h.imp_right And.left
    cases rt
    · exact Zig.Float.divRt_eq_div_of_special h'
    · exact Zig.Float.divRt016_eq_div_of_special h'
  have hround (round : Zig.F128 → Zig.F128)
      (hr : ∀ x y, Zig.Float.Allowed x y → Zig.Float.Allowed (round x) (round y)) :
      t.div128 rt fr round a b = pure (round (Zig.Float.div a b)) := by
    unfold FloatTarget.div128
    split
    · exact Zig.Float.divRoutes_of_special hdiv hr (h.imp_right And.left)
    · rw [hdiv]
  rw [hc.op128_spec_full]
  rcases sel_cases128 sel with hs | rfl | rfl | rfl | rfl
  · exact opSpec128_of_ne _ _ _ _ hs a b c
  · exact congrArg (liftM (n := Zig.MemM)) (hround id fun _ _ => id)
  · exact congrArg (liftM (n := Zig.MemM))
      (hround Zig.Float.trunc fun _ _ hxy => by rw [Zig.Float.trunc_congr hxy.classify_eq]; exact .refl _)
  · exact congrArg (liftM (n := Zig.MemM))
      (hround Zig.Float.floor fun _ _ hxy => by rw [Zig.Float.floor_congr hxy.classify_eq]; exact .refl _)
  · have ha := h.resolve_right (fun hb => hb.2 rfl)
    show pure _ = pure _
    cases rt
    · exact congrArg pure (Zig.sqrtF128ViaF64_eq_sqrt_of_special ha)
    · rfl

theorem cmp64_nan (a b : Zig.F64) (h : a.isNaN ∨ b.isNaN) : cmp64 a b = pure 8 := by
  rw [hc.cmp64_eq, cmpMask_nan a b h]

end Code

end Floatops
