# Self-hosted x86_64 backend: `.Max`/`.Min` on a packed struct with a signed backing integer

Status: fixed (fail closed: rejected). Scope: `stage2_x86_64`, whose ReleaseSafe AIR is translated
without an opt-in at 0.15.2, 0.16.0 and 0.17.1. Found by comparing the interpreter's atomic arms
(V01, stage 6) with the emitter's.

Sema restricts `@atomicRmw` on an enum and a `bool` to `.Xchg`, but takes every op on a packed
struct. The emitter gives such an op the typed form `Zig.atomicRmwAs`, which orders `.Max` and
`.Min` unsigned. LLVM does the same: `airAtomicRmw` asks `Type.isSignedInt`, which is false for a
struct. The self-hosted backend's `atomicOp` takes the order from the backing integer
(`Type.isAbiInt`, `Type.intInfo`), so there a `packed struct(i8)` compares signed.

Reproducer: `badPackedMax` and `badPackedMin` of
`tests/roadmap/build-modes/reproducers/stage2-padding.zig`; the operand is `1`, the cell `-1`. Run
as x86_64-linux binaries under Rosetta; Debug and ReleaseSafe agree at every version.

| `packed struct(i8)` cell `-1` | Model and LLVM | stage2_x86_64, 0.14.1 to 0.17.1 |
|---|---|---|
| `.Max` with `1` | `-1` (bits `0xff`) | `1` |
| `.Min` with `1` | `1` | `-1` |

The translator accepted both on the qualified `stage2_x86_64` profile and gave them LLVM's result.
The AIR export does not record a packed struct's backing integer type, so an unsigned backing
integer, for which the two backends agree, cannot be told from a signed one.
`CheckCtx.checkPackedMinMax` therefore rejects `.Max` and `.Min` on every packed struct where the
backend is not LLVM. The other RMW ops do not depend on the signedness and stay, as do `.Max` and
`.Min` on integers, whose signedness the type table has.
