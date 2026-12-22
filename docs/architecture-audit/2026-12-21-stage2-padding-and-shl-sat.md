# Self-hosted x86_64 backend: unmasked padding bits and `<<|`

Status: fixed (fail closed: rejected). Scope: `stage2_x86_64`, whose ReleaseSafe AIR is translated
without an opt-in at 0.15.2, 0.16.0 and 0.17.1. The LLVM backend is right on every input below, at
0.14.1, 0.15.2, 0.16.0 and 0.17.1.

The translator accepted three constructs on a `stage2_x86_64` profile and gave them the language's
result, which the binary does not compute. Reproducer:
`tests/roadmap/build-modes/reproducers/stage2-padding.zig`, run natively on x86_64-linux; Debug and
ReleaseSafe agree.

| Input | Model and LLVM | 0.14.1 | 0.15.2 | 0.16.0, 0.17.1 |
|---|---|---|---|---|
| `@as(i64, 1) <<\| 32` (comptime amount) | `0x100000000` | not compiled | `0x7fffffffffffffff` | `0x7fffffffffffffff` |
| `u24` cell `0xffffff`, `@atomicRmw(.Add, 1)`, then `@atomicLoad` | `0` | `0x1000000` | `0x1000000` | `0x1000000` |
| `@atomicLoad` of an `enum(u24)` over the bytes `0x01000005` | `5` | `0x1000005` | `0x1000005` | `0x1000005` |
| `u24` field of a packed union, through a pointer (union `undefined`, every field stored, copied) | `5` | `0xaa000005` | `0xaa000005` | `0xaa000005` |
| the same field of the union as a value | `5` | `5` | `5` | `0xaa000005` |
| `@bitCast` of that union to `u24` | `5` | `5` | `5` | `0xaa000005` |

## `<<|`

`src/codegen/x86_64/CodeGen.zig` (0.15.2: `src/arch/x86_64`) has the same `.shl_sat` lowering at
0.15.2, 0.16.0 and 0.17.1. When the code generator tracks the amount as an immediate, it decides
the overflow by a `lea` of the operand and a shifted maximum and an unsigned compare. Natively
`maxInt(i33) <<| 1` is `0x1fffffffe` (not saturated), `@as(i34, 1) <<| 2` is `maxInt(i34)` and the
`i64` above saturates in range. `i64` has no padding bits, so width and padding do not bound the
fault, and which operands are tracked as immediates is a property of the code generator that the
AIR does not show. Probes of unsigned types, of runtime amounts (`i8`, `u8`, `i24`, `u24`, `i33`,
`u33`, `i64`, `u64`) and of a vector agree with the model, but no rule in the source separates them
from the faulty ones. `Dialect.shlSatLowered` is therefore false for the backend and
`CheckCtx.checkShlSat` rejects every `<<|` on it: every type, amount and version (0.14.1 does not
compile most of them).

## Atomics

`airAtomicLoad` and `atomicOp` move the whole ABI cell and do not truncate the result. `.Add`,
`.Sub` and `.Nand` leave a carry, a borrow or ones above the value bits, and the next load or RMW
returns them. `checkPaddedAtomic` rejected only `cmpxchg`, `.Max` and `.Min` on such a cell. It now
also rejects, where the backend does not mask (`Dialect.masksPadding`), `@atomicLoad` and every
`@atomicRmw` on a cell whose integer representation has padding bits. The rule is on the cell's type,
so a load is rejected without seeing the RMW that made the cell dirty (`badLoad`, `badRmw`).
`@atomicStore` stays: the model leaves its padding undefined, and a plain load after it has no
value. A `bool` cell stays: a load of a byte other than 0 or 1 has no value in the model.

## Packed unions

A field of a packed union is read by a reinterpretation of the whole cell: through a pointer at
every version, and also as a value and by `@bitCast` from 0.16.0. If the padding is dirty, the
`u24` is larger than any `u24`. Whether it is dirty depends on the value's history, which one
instruction does not show, so `CheckCtx.checkPaddedUnion` rejects every instruction that yields or
takes a value of a packed union with padding bits, or a pointer to a field of one. The rule holds at
every version, not only from 0.16.0: at 0.15.2 (and 0.14.1) a value read is right, but the read of
the same field through a pointer returns `0xaa000005` natively, where the model of 0.15.2 gave `5`.
Zig 0.14.1 and
0.15.2 allow a field narrower than the union; its padding counts too (`paddedPackedUnion`).
Packed structs are not affected from 0.15.2: `==`, `@bitCast`, field reads and a use inside another
packed struct mask the value. (0.14.1 compares the padding; that backend and version stay behind
`--allow-unqualified-build-mode`.)

## Backends

`masksPadding` holds for LLVM (and a legacy profile, the LLVM reference model) only. The C, wasm and
unrecorded backends are rejected with a message that says that their lowering is not stated.

## Effect on what is committed

Checked over the 128 committed AIR directories that are `stage2_x86_64` exports or x86_64 goldens of
the examples (the goldens relabelled to `stage2_x86_64`), per function. Outside the fixture of this
document the rules reject the functions `nibArg`, `nibSigned` and `setNib` of the example `layout`,
which the stage2 run records already leave out, and the rejection fixture `stage2-air/<version>`
(`setNib`). So no golden, run record, theorem or claim about this backend has one of the
constructs. `test_padding_and_shl_sat_rejected`
(`tests/roadmap/build-modes/stage2_rules.py`) checks the rejection of each function on its own at all
four versions, and that the same AIR is accepted under `stage2_llvm`.
