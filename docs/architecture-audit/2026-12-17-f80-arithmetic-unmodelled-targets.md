# Soundness finding: `f80` arithmetic on wasm32 was translated with the x87 rules

Class: SOUNDNESS. Status: fixed by one target property, `Target.f80 : F80Lowering`, read per
profile by `Dialect.f80Arith` (`Air2Lean/Air/Dialect.lean`), and one check, `checkF80Arith`
(`Air2Lean/Check.lean`), which replaces the big-endian-only rejection. No committed claim was
affected: no committed wasm32 translation contains `f80` arithmetic, and no committed x86_64
export has the CPU feature `soft_float`. Found by the T05 lane (native/WASM correspondence) while
establishing wasm32's float lowering for the float kernels; the x86_64 `soft_float` case was found
by the PR's review.

## Finding

A target row of `Target.qualified` without float rules of its own (`FloatRules.reference`: s390x,
mips64, wasm32) keeps the x86_64 reference rules, whose `f80` is the x87: a noncanonical encoding
(unnormal, pseudo-infinity, pseudo-NaN) reads as a NaN (`Float.classify`), and every operation is
correctly rounded. On every target whose C `long double` is not `f80`, Zig lowers `f80`
arithmetic to compiler_rt's soft float (`__addxf3`, `__ltxf2`, `__divxf3`, …), which reads an
unnormal as the number its bits spell and whose `__divxf3` is not correctly rounded
(`docs/floats.md` §Targets, the aarch64 row; premise MTH-04 states that lowering for aarch64
only). The checker rejected `f80` arithmetic only inside `checkBigEndian`, so on wasm32 (little
endian) every `f80` op was translated with the x87 rules: a specified result that the native
program does not compute.

## Counterexamples

Source: `tests/roadmap/pointer-width/f80_ops.zig` (`lt`, `div`; the same functions in
`export fn` form were run natively).

| Function | Operands | Native wasm32 (16 builds) | Model (before the fix) |
|---|---|---|---|
| `lt(a, b)`: `f80` of mantissa word `a`, `b`, exponent `0x3fff`, `<` | `1`, `1 << 63` (an unnormal against 1.0) | `1` | `0` (the unnormal is a NaN) |
| `div(a, b)`: low word of `f80(a, 0x7ffe) / f80(b, 0x3fff)` | `maxInt(u64)`, `1 << 63` (`0x7ffeffffffffffffffff / 1.0`) | `0xfffffffffffffffe` | `0xffffffffffffffff` |

- Native: stock Zig 0.14.1, 0.15.2, 0.16.0 and 0.17.1, `-ODebug` and `-OReleaseSafe`,
  `-target wasm32-freestanding` and `wasm32-wasi` (`-mexec-model=reactor`), `build-exe
  -fno-entry -rdynamic`, run under Node (WASI preview1 for wasi): all 16 builds give `1` and
  `…fffe`.
- Model: the 0.17.1 ReleaseSafe wasm32-freestanding export translated by the translator before
  the fix, in both `--float-semantics` modes, evaluated with `lake env lean` (`#eval`): `0` and
  `…ffff` (`Zig.Float.lt` of a NaN-classified unnormal; `Zig.Float.div`/`divRt016`).
- After the fix both exports are rejected on both wasm32 targets at every version
  (`tests/roadmap/pointer-width/test_cli.py` `check_f80`), and translated on x86_64-linux.

### x86_64 with the CPU feature `soft_float`

The same holds on x86_64-linux itself when the profile's CPU has `soft_float`: Zig's LLVM backend
uses the x87 for `f80` only without it (`backendSupportsF80`), and otherwise calls compiler_rt.
`f80_ops.zig` built with `zig build-obj -OReleaseSafe -target x86_64-linux
-mcpu=x86_64+soft_float` calls `__ltxf2` and `__divxf3` at 0.14.1, 0.15.2, 0.16.0 and 0.17.1
(`llvm-objdump -d -r`), where `-mcpu=x86_64` has `fucomp` and `fdivrp`; the self-hosted backend
(`-ODebug`, 0.15.2 to 0.17.1) uses the x87 with or without `soft_float`. The translator admitted
such a profile (its target row is x86_64-linux) with the x87 rules, a lowering the program does
not use. No native value is recorded: a whole program does not build with `soft_float` at
ReleaseSafe (0.16.0: LLVM "Do not know how to soften the result of this operator"; 0.14.1, 0.15.2:
the compiler traps), and the object linked into a baseline program mixes two `f80` calling
conventions with the baseline compiler_rt (`lt` 1, or 0 at 0.16.0, `div` 0: neither the x87's nor
wasm32's result). So the rule is fail-closed: a profile whose CPU lacks `x87` or has `soft_float` is
not the x87 the rules state. The real exports (`f80_ops/x86_64-linux-soft_float`,
`-mcpu=baseline+soft_float`) are now rejected.

## Fix

Each row of `Target.qualified` states how it computes `f80` arithmetic (`Target.f80`, default
`.unmodelled`), and `Dialect.f80Arith` reads it for the profile: `.x87` (the reference rules) is
admitted on a CPU with `x87` and without `soft_float`, `.softFloat` (aarch64's soft float,
MTH-04) always, `.unmodelled` never. A legacy profile (no architecture) is the x86_64 reference;
a profile of an architecture without a row is rejected anyway, and its diagnostics stay closed.
No list of target names in the checker. Under it, each row:

| Target | `f80` arithmetic |
|---|---|
| x86_64-linux | admitted (x87, reference rules), unless the CPU lacks `x87` or has `soft_float` (new; conservative for the self-hosted backend) |
| aarch64-macos, aarch64-linux | admitted (soft float, MTH-04) |
| s390x-linux, mips64-linux | rejected (as before, now by the same property) |
| wasm32-freestanding, wasm32-wasi | rejected (new) |
| any later row | rejected unless it states its `f80` lowering |

`checkF80Arith` rejects, where the property fails, every instruction with an `f80` operand
among the float op families (arithmetic, division, `@min`/`@max`, comparisons, rounding,
`@sqrt`, the libm builtins, conversions from `f80`, `@intFromFloat`, `@reduce`, `@mulAdd`) and
every instruction with an `f80` (or `f80`-vector) result that does more than move the value or flip
its sign bit (fail closed: an op not named is rejected). It admits, on every target:

- moves: argument, load, store, item and field reads, optional and error payloads, call,
  block, `select`, `try`: the value bytes are copied, which compiler_rt does not touch;
- `@bitCast`, `-x`, `@abs`: sign-bit operations, the same on every lowering;
- the widening `@floatCast` from `f16`/`f32`/`f64` (new: the big-endian check rejected it, so it
  is now admitted on s390x and mips64 too): it is exact on every lowering (`__extendhfxf2`,
  `__extendsfxf2`, `__extenddfxf2`; the x87 load), and a finite or infinite result is the
  canonical encoding the model gives (a subnormal operand is normal in `f80`). A NaN result's
  payload and quiet bit differ between lowerings (compiler_rt keeps a signaling NaN signaling),
  which the model does not state: it leaves a NaN's bits unspecified (`Float.toBits?`,
  `Zig.floatEncOf`'s mask). `f80_ops.widen` (`f64` to `f80`) is translated on every target, and
  `vectors_f80.zig` (an `@floatCast` of an `f64` into an `f80` lane) stays admitted on wasm32 at
  0.16.0 and 0.15.2. The narrowing `@floatCast` from `f128` (`__trunctfxf2`, `f80_ops.narrow`) is
  rejected.

An `f80` in memory on wasm32 is admitted where the compiler lays it out as the model does: a
`u80`'s 10 value bytes, little endian, then 6 padding bytes the model leaves undefined, size 16,
alignment 16 (Zig 0.16.0 and 0.15.2). Zig 0.17.1 and 0.14.1 align it to 8, and the layout
comparison rejects it ("the memory model gives … size 16 and alignment 16, the compiler 16 and
8"; an over-rejection, since `Target.floatAlign8` lists no wasm32 version). `big-endian/f80.zig`
(stores, loads, array items, struct fields, optionals, its value bytes) is exported for both
wasm32 targets at all four versions (`pointer-width/exports.json`, `f80_memory`), translated where
admitted, and its `test` passes natively under Node's WASI at every version in Debug and
ReleaseSafe (`zig test -target wasm32-wasi --test-no-exec`, run with `node:wasi`).

## The other float formats on wasm32 are not affected

wasm32's `f32`/`f64` `+ - * /`, `@sqrt`, `@floor`, conversions between them and from integers are
native WebAssembly instructions, which the specification defines as the IEEE 754 operations
rounded to nearest (a NaN result's sign and payload are nondeterministic; the model leaves every
NaN result's bits unspecified, `Float.toBits?`). `f16`, `f128`, `@mulAdd`, `@round`, `@rem`,
`@min`/`@max` and the libm builtins are compiler_rt routines linked into the module (no host
import on wasm32-freestanding; only WASI system calls on wasm32-wasi), the same source as on
x86_64-linux. Probe: a corpus of 20 000 operand triples per op and format (random and edge-case
exponents) for `+ - * /`, `@sqrt`, `@mulAdd`, `@floor`, `@round`, `@rem`, `<` and the integer
conversion, on `f16`, `f32`, `f64` and `f128`, digested with every NaN folded to one value:

- wasm32-freestanding and wasm32-wasi equal x86_64-linux (LLVM, run under Rosetta) on every op
  and format at 0.14.1, 0.15.2 and 0.16.0 (Debug and ReleaseSafe) and at 0.17.1 ReleaseSafe; at
  0.17.1 Debug the x86_64-linux build uses the self-hosted backend, whose `f16` `@mulAdd` is
  `__fmah` (the model's `Dialect.f16MulAdd` rule for it), the only difference.
- They equal aarch64-macos on every op and format except `@mulAdd` at 0.14.1–0.16.0, where
  aarch64 has its fused instruction (MTH-04) and wasm32 compiler_rt's routine (the reference
  rule); at 0.17.1 compiler_rt's `fmaf`/`fma` round once and all three agree.

So `f16`, `f32`, `f64` and `f128` on wasm32 follow the reference rules the model applies to them,
and no second finding.

## Regression checks

- `tests/roadmap/pointer-width/test_cli.py` `check_f80` (run by `check.sh`): the real exports
  above (`lt`, `div`, `narrow` rejected; `negBits`, `widen` translated), and every float op family
  made of `f80_ops.negBits`' `-x` (the big-endian check's generator, `f80_op_variants`), rejected
  on both wasm32 targets and on x86_64 `+soft_float` at every version.
- Designated mutants (`tests/roadmap/pointer-width/f80_mutants.py`, Q02): an unmodelled target
  admitting `f80` arithmetic, x86_64 admitting it whatever its CPU features, the check run on
  big-endian targets only (the finding back), and every `@floatCast` to `f80` taken as a
  widening; each built as a translator and killed by a missed rejection in `check_f80`.
