import ZigLean
/-! Counterexample 2 of docs/architecture-audit/2026-12-08-libm-fold.md (open).

`fma_fold_fmaNan` is the translation of `fmaNan` in tests/roadmap/transcendental-probe/fma_fold.zig
(Zig 0.16.0 patched export, `-OReleaseSafe -fno-error-tracing -target x86_64-linux
-mcpu=baseline`, `--float-semantics compiler-rt`). The model returns `true`: `Float.fmaRt`
reproduces compiler_rt's NaN for fma(0.25, 0.25, 2^1023). The native -OReleaseSafe binary
returns `false`: LLVM folds `llvm.fma.f64` exactly to 2^1023. A fix makes this file fail to
elaborate. -/

namespace FmaFold

structure fma_fold_fmaNanLocals where
  v : Zig.F64
  deriving Inhabited

inductive fma_fold_fmaNanExit where
  | ret (v : Bool)

def fma_fold_fmaNan : Zig.Result (Bool) := do
  let e ← ((do
    modify (fun s => { s with v := (Zig.Float.ofBits (4598175219545276416 : BitVec 64) : Zig.F64) })
    let i2 ← pure ((← get).v)
    let i3 ← pure ((← get).v)
    let i4 ← Zig.Float.fmaRtChk i2 i3 (Zig.Float.ofBits (9214364837600034816 : BitVec 64) : Zig.F64)
    let i5 ← pure (Zig.Float.ne i4 i4)
    pure (.ret i5)) : Zig.M fma_fold_fmaNanLocals fma_fold_fmaNanExit).run' (default : fma_fold_fmaNanLocals)
  match e with
  | .ret v => pure v

theorem fmaNan_true : fma_fold_fmaNan.run = some (.ok true) := by decide +kernel

end FmaFold
