import ZigLean
/-! Counterexample of docs/architecture-audit/2026-12-17-libm-one-function-all-targets.md (open).

`X64.f64_sin` and `A64.f64_sin` are the translations of `f64_sin` in
tests/roadmap/wasm-correspondence/kernels.zig (`@bitCast(@sin(@as(f64, @bitCast(a))))`) by Zig
0.17.1, `-OReleaseSafe`, for x86_64-linux (baseline) and aarch64-macos (`apple_m1`): copies of
`WasmCorrespondence/V0_17_1/{X64,A64}/Gen.lean` (their `f64of` and `f64_sin`), unchanged but for
the namespace. Both are `toBits? (Zig.Float.libm .sin x)` with the one opaque `Zig.Float.libm`
of every profile, so the kernel proves that the two targets compute the same function.

The committed native records (`tests/roadmap/wasm-correspondence/records/0.17.1/`) differ: at
`a = 0xfc40f4899a909988` x86_64-linux (compiler_rt's `sin`) returns `0x3fe55a78a9552ffc` and
aarch64-macos (libSystem's `sin`) `0x3fe55a78a9552ffd`. A fix makes this file fail to
elaborate. -/

namespace LibmTargets

namespace X64

structure f64ofLocals where
  deriving Inhabited

inductive f64ofExit where
  | ret (v : Zig.F64)

def f64of (p0 : BitVec 64) : Zig.Result (Zig.F64) := do
  let e ← ((do
    let i1 ← pure ((Zig.Float.ofBits p0) : Zig.F64)
    pure (.ret i1)) : Zig.M f64ofLocals f64ofExit).run' (default : f64ofLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] f64of

structure f64_sinLocals where
  deriving Inhabited

inductive f64_sinExit where
  | ret (v : BitVec 64)

def f64_sin (p0 : BitVec 64) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.call (f64of p0)
    let i2 ← pure (Zig.Float.libm .sin i1)
    let i3 ← Zig.Float.toBits? i2
    pure (.ret i3)) : Zig.M f64_sinLocals f64_sinExit).run' (default : f64_sinLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] f64_sin

end X64

namespace A64

structure f64ofLocals where
  deriving Inhabited

inductive f64ofExit where
  | ret (v : Zig.F64)

def f64of (p0 : BitVec 64) : Zig.Result (Zig.F64) := do
  let e ← ((do
    let i1 ← pure ((Zig.Float.ofBits p0) : Zig.F64)
    pure (.ret i1)) : Zig.M f64ofLocals f64ofExit).run' (default : f64ofLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] f64of

structure f64_sinLocals where
  deriving Inhabited

inductive f64_sinExit where
  | ret (v : BitVec 64)

def f64_sin (p0 : BitVec 64) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.call (f64of p0)
    let i2 ← pure (Zig.Float.libm .sin i1)
    let i3 ← Zig.Float.toBits? i2
    pure (.ret i3)) : Zig.M f64_sinLocals f64_sinExit).run' (default : f64_sinLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] f64_sin

end A64

/-- The model: x86_64-linux and aarch64-macos compute the same `@sin`, on every operand. -/
theorem f64_sin_same (a : BitVec 64) : X64.f64_sin a = A64.f64_sin a := by
  simp [X64.f64_sin, A64.f64_sin, X64.f64of, A64.f64of, zig_run, Zig.call]

/-- So the model excludes the recorded pair: the two targets cannot return different words. -/
theorem f64_sin_not_recorded :
    ¬ (X64.f64_sin 0xfc40f4899a909988 = pure 0x3fe55a78a9552ffc ∧
      A64.f64_sin 0xfc40f4899a909988 = pure 0x3fe55a78a9552ffd) := by
  rintro ⟨h1, h2⟩
  rw [f64_sin_same, h2] at h1
  exact absurd (Except.ok.inj (Option.some.inj h1)) (by decide)

end LibmTargets
