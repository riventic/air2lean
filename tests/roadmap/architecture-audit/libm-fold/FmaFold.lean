import ZigLean
import ZigLean.Float.RoutesLemmas
/-! Regression of counterexamples 2 and 3 of docs/architecture-audit/2026-12-08-libm-fold.md (fixed).

`fmaNan` and `fmaNanRt` are the translation of tests/roadmap/transcendental-probe/fma_fold.zig (Zig
0.16.0 patched export, `-OReleaseSafe -fno-error-tracing -target x86_64-linux -mcpu=baseline`,
`--float-semantics compiler-rt`), up to `end of the translation` as the translator writes it. The
native binary returns `false` for `fmaNan`, where LLVM folds the `@mulAdd` to `2^1023`, and `true` for
the same operands at run time, where compiler_rt's `fma` returns NaN.

Before the fix the model had the helper's value alone, and `fmaNan_true` proved the `true` that the
native binary does not return. Now the call has a value only where every route gives the same one
(`Zig.Float.agree`). This file must elaborate: the model has no value for these operands, and where
it has one, it is the folded result too (`fmaRoutes_folded`). -/

namespace FmaFold

structure fmaNanLocals where
  v : Zig.F64
  deriving Inhabited

inductive fmaNanExit where
  | ret (v : Bool)

def fmaNan  : Zig.Result (Bool) := do
  let e ← ((do
    let _i1 ← modify (fun s => { s with v := (Zig.Float.ofBits (4598175219545276416 : BitVec 64) : Zig.F64) })
    let i2 ← pure ((← get).v)
    let i3 ← pure ((← get).v)
    let i4 ← Zig.Float.fmaRoutes Zig.Float.fmaRtChk [] i2 i3 (Zig.Float.ofBits (9214364837600034816 : BitVec 64) : Zig.F64)
    let i5 ← pure (Zig.Float.ne i4 i4)
    pure (.ret i5)) : Zig.M fmaNanLocals fmaNanExit).run' (default : fmaNanLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] fmaNan

structure fmaNanRtLocals where
  deriving Inhabited

inductive fmaNanRtExit where
  | ret (v : Bool)

def fmaNanRt (p0 : Zig.F64) : Zig.Result (Bool) := do
  let e ← ((do
    let i1 ← Zig.Float.fmaRoutes Zig.Float.fmaRtChk [] p0 p0 (Zig.Float.ofBits (9214364837600034816 : BitVec 64) : Zig.F64)
    let i2 ← pure (Zig.Float.ne i1 i1)
    pure (.ret i2)) : Zig.M fmaNanRtLocals fmaNanRtExit).run' (default : fmaNanRtLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] fmaNanRt

/-! end of the translation -/

end FmaFold

namespace Zig.FmaFold

open _root_.FmaFold

theorem fmaNan_unspecified : fmaNan.run = some (.error .unspecified) := by decide +kernel

theorem fmaNanRt_unspecified :
    (fmaNanRt (Float.ofBits 0x3fd0000000000000#64)).run = some (.error .unspecified) := by
  decide +kernel

/-- **The old theorem is false.** -/
theorem fmaNan_true_refuted : fmaNan.run ≠ some (.ok true) := by
  rw [fmaNan_unspecified]; simp

/-- **A value of the model is the folded result** up to the bits of a NaN, whatever the first route `rt` is. -/
theorem fmaRoutes_folded {fmt : FloatFmt} {rt : Float fmt → Float fmt → Float fmt → Result (Float fmt)}
    {others} {a b c v : Float fmt} (h : Float.fmaRoutes rt others a b c = pure v) :
    Float.Allowed v (Float.fmaExact a b c) := by
  obtain ⟨w, hw, hv⟩ := (Float.agree_ok h).2 (pure (Float.fmaExact a b c)) (by simp)
  cases hw
  exact hv

/-- Counterexample 3: an `f16` `@mulAdd` through `f32`, `4b5c`, against the folded `4b5b`. -/
theorem f16_unspecified :
    (Float.fmaRoutes Float.fmaChk [] (Float.ofBits 0xc290#16 : F16) (Float.ofBits 0xc47c#16)
      (Float.ofBits 0x0ffe#16)).run = some (.error .unspecified) := by
  decide +kernel

end Zig.FmaFold
