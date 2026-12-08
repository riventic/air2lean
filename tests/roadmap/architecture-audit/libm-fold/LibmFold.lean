import ZigLean
/-! Counterexample 1 of docs/architecture-audit/2026-12-08-libm-fold.md (open).

`libm_fold_same` is the translation of `same` in tests/roadmap/transcendental-probe/libm_fold.zig
(Zig 0.17.1 patched export, `-OReleaseSafe -fno-error-tracing -target x86_64-linux
-mcpu=baseline`, default `ieee` mode). The model never returns `false` for the operand
`0x3e2ecae1`, because both `@log` calls are the one function `Zig.Float.libm .log`. The native
-OReleaseSafe binary returns `false`: LLVM folds the second call with the compiler host's
`(float)log((double)c)` (`0xbfe249a3`), the first calls `logf` (`0xbfe249a4`). A fix makes this
file fail to elaborate. -/

namespace LibmFold

structure libm_fold_sameLocals where
  v : Zig.F32
  deriving Inhabited

inductive libm_fold_sameExit where
  | ret (v : Bool)

def libm_fold_same (p0 : Zig.F32) : Zig.Result (Bool) := do
  let e ← ((do
    modify (fun s => { s with v := (Zig.Float.ofBits (1043253985 : BitVec 32) : Zig.F32) })
    let i3 ← pure (Zig.Float.libm .log p0)
    let i4 ← Zig.Float.toBits? i3
    let i5 ← pure ((← get).v)
    let i6 ← pure (Zig.Float.libm .log i5)
    let i7 ← Zig.Float.toBits? i6
    let i8 ← pure (i4 == i7)
    pure (.ret i8)) : Zig.M libm_fold_sameLocals libm_fold_sameExit).run' (default : libm_fold_sameLocals)
  match e with
  | .ret v => pure v

/-- `true`, or `.unspecified` when the result is a NaN (its bits are not defined). -/
theorem same_result :
    (libm_fold_same (Zig.Float.ofBits (1043253985 : BitVec 32))).run = some (.ok true) ∨
    (libm_fold_same (Zig.Float.ofBits (1043253985 : BitVec 32))).run =
      some (.error .unspecified) := by
  simp [libm_fold_same, Zig.Float.toBits?]
  split <;> simp <;> rfl

/-- The native result is excluded. -/
theorem same_never_false :
    (libm_fold_same (Zig.Float.ofBits (1043253985 : BitVec 32))).run ≠ some (.ok false) := by
  rcases same_result with h | h <;> rw [h] <;> simp

end LibmFold
