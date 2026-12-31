# Illegal behaviour inventory

This page lists every illegal behaviour (IB) in the Zig 0.16.0 language reference
(§Illegal Behavior and the builtin pages that name one) and the safety checks in
`src/Sema.zig`. For each one it gives what a ReleaseSafe build does and what the model does.

**Rule.** Every op's model checks its own illegal-behaviour precondition. It throws `.illegal`
whether or not a Sema safety check comes before it. A Sema check is ordinary AIR: a
`cond_br` to a panic-handler call, which the model translates like any other branch. With
safety on, the check panics first, so ReleaseSafe outcomes do not change (except `@shrExact`,
rows 13 and 14, whose checks come after the op). Without the check
(`@setRuntimeSafety(false)`, ReleaseFast, ReleaseSmall, or IB that Sema never checks), the
op's own check gives `.illegal`. The model never returns a value for an input with IB. A
proof that a function never throws is then also a proof that the translated AIR has no IB on those
inputs. That AIR is the ReleaseSafe build's: a ReleaseFast or ReleaseSmall build can have other
type layouts and other comptime branches, so the proof says nothing about it
([build-modes.md](build-modes.md#why-releasefast-and-releasesmall-are-not-qualified)).

**Checked AIR forms.** Some AIR ops carry Sema's check inside themselves instead of before them:
`add_safe`, `sub_safe`, `mul_safe`, `intcast_safe` (0.17.1 `int_cast_safe`) and 0.17.1's
`bit_cast_safe`. Their model throws the handler's panic constructor; the plain form of the same op
(`add`, `intcast`, `bit_cast`) throws `.illegal`, so the outcome follows from which form the AIR
holds (`Zig.Error.ifSafe`; `Mode.checked`/`.unchecked`, `Op.intCast safe`, `Op.bitcast safe`).
Every other op has no checked form: its Sema check is ordinary AIR before it, and the op throws
`.illegal` (soundness audit 2026-10-14, S3). One check comes *after* its op, `@shrExact`'s, and
optimized builds delete it; its op throws `.illegal` in both forms (S3b, row 13).

The outcomes are `Zig.Error` constructors ([outcome-taxonomy.md](outcome-taxonomy.md)):

- `panic ctor`: a Sema check that fires (`.overflow`, `.outOfBounds`, `.divByZero`,
  `.unreachable`, `.panic`), from the handler table in `Air2Lean/Air/Op.lean`
  (`panicErrorFor?`).
- `.illegal`: IB that no check catches (outcome `illegal_behavior`).
- `.unspecified`: Zig leaves the result open. This is not IB.
- *rejected*: the translator refuses the function.

"Safe AIR" is the analyzed AIR of a ReleaseSafe build, which is what the translator reads.
"Unsafe AIR" is the same op with no check before it: code under `@setRuntimeSafety(false)`,
or IB that Sema does not check. Rows marked **fixed** changed on this branch.

## Safety-checked IB

| # | Illegal behaviour | ReleaseSafe check (handler) | Model, safe AIR | Model, unsafe AIR |
| --- | --- | --- | --- | --- |
| 1 | Reaching `unreachable` | `reachedUnreachable` | `.unreachable` | bare `unreach`: `.illegal` (**fixed**, was `.unreachable`) |
| 2 | Index out of bounds: array, slice | `outOfBounds` | `.outOfBounds` | pure `Zig.index`/`Zig.vindex`: `.illegal` (**fixed**, was `.outOfBounds`). Memory `slice_elem_val`, `slice_elem_ptr`, and `ptr_elem_val`/`ptr_elem_ptr` of an array or vector pointer: `Zig.checkIndex` of the item count (the sentinel item of `[:s]T`, `*[n:s]T` included), `.illegal` (**fixed**, was a value when the item lay inside the block; forming `&s[len]` or `&a[n]` was a pointer) |
| 3 | Index out of bounds: many-item pointer | none (no length) | `Mem.access`: `.illegal` outside the allocation | same |
| 4 | Slice start greater than end | `startGreaterThanEnd` | `.outOfBounds` | the plain length `sub` overflows: `.illegal` (**fixed**, was `.overflow`) |
| 5 | Slice end past the length | `outOfBounds` | `.outOfBounds` | `Zig.checkSliceEnd` on `slice(ptr_add(base, start), len)`, where `base` is a slice's `slice_ptr` or an array pointer: `.illegal` (**fixed**, was a slice past the operand). An array pointer cast to a many-item pointer of other items (`@as([*]u8, @ptrCast(p))` of `*[4]u32`) counts the whole items that fit in the array's bytes (16; **fixed**, was the array's 4, `.illegal` for a legal slicing: [audit](architecture-audit/slice-cast-count.md)). A many-item pointer has no length, so its slicing has no bound to break. A slicing with a comptime-known length (`s[a..][0..N]`) is a pointer cast to `*[N]T` with no `slice` instruction; with runtime safety off the patched Sema emits its `end <= len` check as `if (!ok) unreachable` (`unchecked_ib` `slice_end`), `.illegal` (**fixed** 2026-12-17, was a value; [audit](architecture-audit/2026-12-17-parent-union-memmove-len.md) §4), and a cast to an array pointer in an export without the fact is rejected (`Check.checkUncheckedIbFacts`) |
| 6 | Cast negative to unsigned / cast truncates data (`@intCast`) | `integerOutOfBounds`, in the op (`intcast_safe`, 0.17.1 `int_cast_safe`) | `Zig.intCast`: `.overflow` | plain `intcast`: `Zig.intCast … (safe := false)`, `.illegal` (**fixed**, was `.overflow`) |
| 7 | Integer overflow (`+ - *`, negation, `/`, `@divTrunc`, `@divFloor`, 0.17.1 `@divCeil` of `minInt / -1`) | `integerOverflow`: in the op for `+ - *` (`add_safe`, `sub_safe`, `mul_safe`), a `cond_br` before the op for the divisions | `+ - *`: `.overflow`; divisions: the handler's `.overflow` | plain `add`/`sub`/`mul`: `Zig.add … (safe := false)`, `.illegal`; `div_trunc`/`div_floor`/`div_ceil`: `.illegal` (**fixed**, was `.overflow`) |
| 8 | Division by zero (integers) | `divideByZero`, a `cond_br` before the op | the handler's `.divByZero` | `Zig.divTrunc`/`divFloor`/`divCeil`: `.illegal` (**fixed**, was `.divByZero`) |
| 9 | Remainder division by zero (integers) | `divideByZero`, a `cond_br` before the op | the handler's `.divByZero` | `Zig.rem`/`Zig.mod`: `.illegal` (**fixed**, was `.divByZero`) |
| 10 | Exact division remainder (integers) | `exactDivisionRemainder` (Sema emits `div_trunc` and `rem`) | `.panic` | `div_exact`: `Zig.divExact`, `.illegal` for a remainder, a zero divisor and `minInt / -1` (**fixed**, was `.panic`/`.divByZero`/`.overflow`) |
| 11 | Exact division remainder (floats) | `exactDivisionRemainder`, catches a NaN quotient only | NaN: `.panic`. Any other inexact quotient: `Zig.Float.divExactTrunc`, `.illegal` (**fixed**, was the truncated quotient) | `div_exact`: `Zig.Float.divExactChk`, `.illegal`, NaN included (**fixed**, was the quotient) |
| 12 | Exact left shift overflow (`@shlExact`) | `shlOverflow` (Sema emits `shl_with_overflow`) | `.overflow` | `shl_exact`: `Zig.shlExact`, `.illegal` (**fixed**, was `.overflow`) |
| 13 | Exact right shift overflow (`@shrExact`) | `shrOverflow`, *after* the `shr_exact`. The op is LLVM `lshr exact`/`ashr exact`, so the check branches on poison, and ReleaseSafe deletes it and returns a value ([upstream draft](upstream/shr-exact-check-poison.md)) | `Zig.shrExact`: `.illegal` (**fixed**, was `.overflow`; over-approximates a Debug build, which panics) | `Zig.shrExact`: `.illegal` (**fixed**, was `.overflow`) |
| 14 | Shift amount ≥ bit width (`<<`, `>>`, `@shlExact`, `@shrExact`), width not a power of two | `shiftRhsTooBig` | `.overflow` (the safety handler, L02; a shift that this check of its own count guards is total, since Sema emits `>>` before the check: `FCtx.shiftCountGuarded`, decided per shift, so a shift in a `@setRuntimeSafety(false)` scope stays `.illegal` next to a checked one, **fixed** 2026-11-26, `tests/roadmap/illegal-behavior/shiftguard.zig`; a vector shift is never guarded: each lane checks its own amount, which for `>>` over-approximates the panic of the check that follows it; a signed or wider-than-`Log2Int` amount, hand-made AIR only, is rejected by the checker, **fixed** 2026-12-04, `shift_cli.py`). `@shrExact`: `.illegal` (the op comes before the check; over-approximates the panic) | `Zig.shlChk`/`Zig.shrChk`/`Zig.shlExact`/`Zig.shrExact`: `.illegal` (**fixed**, was `0` or the shifted bits) |
| 15 | Attempt to unwrap null | `unwrapNull` | `.panic` | `Zig.optPayload`, `Zig.optPtrUnwrap`: `.illegal` (**fixed**, was `.panic`). Slicing a null C pointer to a comptime-known length (`c[0..N]`, a cast to `*[N]T`): with runtime safety off the patched Sema emits the null check as `if (!ok) unreachable` (`unchecked_ib` `slice_nonnull`), `.illegal` (**fixed** 2026-12-17) |
| 16 | Attempt to unwrap error | `unwrapError` | `.panic` | `Zig.unwrapPayload`, `Zig.unwrapErr`: `.illegal` (**fixed**, was `.panic`) |
| 17 | Invalid error code (`@errorFromInt`) | `cmp_lte_errors_len` | `.panic` against the export's error table (`errorTable.size`) | `Zig.errorFromIntIn`: `.illegal` (**fixed**, was *rejected*). Both need the error table (docs/air-json.md §Error table, docs/profiles.md); an export without it is *rejected* (probe `errorFromIntNoTable`) |
| 18 | Invalid enum cast (`@enumFromInt`, 0.17.1 `@bitCast` to an enum) | `invalidEnumValue`, in the op (`intcast_safe`, 0.17.1 `int_cast_safe`, `bit_cast_safe`) | `Zig.enumOf`: `.panic` | plain `intcast`/`bit_cast`: `Zig.enumOf … (safe := false)`, `.illegal` (**fixed**, was `.panic`) |
| 19 | Invalid error set cast (`@errorCast`) | `error_set_has_value` | *rejected* (exporter) | error set: `Zig.errorIn`, `.illegal` (**fixed**, was the error). Error union: *rejected* with or without safety (the checker refuses a `bitcast` between error unions of different sets; probes `errorCastUnionSafe`, `errorCastUnionUnsafe`) |
| 20 | Incorrect pointer alignment (`@alignCast`, `@ptrFromInt`) | `incorrectAlignment` | `.panic` | `Zig.checkAlign`, `Zig.checkAddr`: `.illegal` (**fixed**, was the pointer). Every cast between pointer types to a stricter alignment checks its operand's address, also one that unwraps, wraps or converts null (`?*T` → `*U`, `*T` → `?*U`, `?*T` → `?*U`, `[*c]T` → `*U`, …; null passes): **fixed** 2026-11-26, before that only `*T` → `*U`, `[*c]T` → `[*c]U` and slices had the check, and the other shapes returned the misaligned pointer (`tests/roadmap/illegal-behavior/aligncast.zig`). A cast to a pointer to a function checks the explicit `align(N)`, else the function alignment of the target (`fnAlign?`: x86_64 and wasm32 1, aarch64 4, mips64 8, s390x 2): **fixed** 2026-12-31, before that a misaligned address gave the pointer (`tests/roadmap/illegal-behavior/fnalign.zig`); a profile without a known one (legacy) rejects the cast. On mips64 native Zig masks the ISA bit out of its own test (`functionPointerMask`), so the model's `.illegal` at an address 8k + 1 is an over-approximation |
| 21 | Wrong union field access (tagged, bare) | `inactiveUnionField`, a `cond_br` on the (safety) tag before the access | the handler's `.panic` | `U.get_f`: `.illegal` (**fixed**, was `.panic`) |
| 22 | Out-of-bounds float to integer (`@intFromFloat`, and `@floor`/`@ceil`/`@trunc`/`@round` to an integer) | `integerPartOutOfBounds`, false for a NaN | `.overflow`; NaN: `.illegal` (**fixed**, was `.unspecified`) | `int_from_float`: `.illegal` (**fixed**, was `.unspecified`) |
| 23 | Pointer cast invalid null (`@ptrFromInt(0)`, `?*T` or `[*c]T` to `*T`) | `castToNull` | `.panic` | `@ptrFromInt`: `Zig.checkAddr`, `.illegal` (**fixed**, was an address-zero pointer). Optional and C pointers: `Zig.optPtrUnwrap`, `Zig.ptrRequireNonNull`, `.illegal` (**fixed**, was `.panic`) |
| 24 | Sentinel mismatch (sentinel slicing) | `sentinelMismatch` | `.panic` | 8-bit integer sentinel on 0.16.0 and later (the export records its value): `Zig.checkSentinelByte`, and the sentinel item must lie in the operand, `.illegal` (**fixed**, was a value). Any other sentinel without Sema's check: *rejected* (**fixed**). A slicing with a comptime-known length (`p[0..N :s]`, a cast to `*[N:s]T`): with runtime safety off the patched Sema emits the sentinel comparison as `if (!ok) unreachable` (`unchecked_ib` `slice_sentinel`), `.illegal` (**fixed** 2026-12-17) |
| 25 | `@memcpy` and `@memmove` (0.15.2 and later) arguments of unequal length | `copyLenMismatch` | `.panic` | `Zig.memcpy`: `.illegal` (**fixed**, was `Zig.memmove` with the destination's count). `@memmove`: `Zig.checkCopyLen` of the two counts before `Zig.memmove`, `.illegal` (**fixed** 2026-12-17, was a copy of the destination's count; [audit](architecture-audit/2026-12-17-parent-union-memmove-len.md)). Both counts come from the AIR's operands (a slice source is passed as its `slice_ptr`: its slice's length), `tests/roadmap/illegal-behavior/copylen.zig`, `movelen.zig`. One comptime-known length with runtime safety off: Sema casts the slice to `*[N]T` and the AIR holds no other length; the patched Sema (`zig-patch/<version>/hook.patch`, every supported version) emits the safe build's comparison as `if (!ok) unreachable`, and the export lists `copy_len` in `unchecked_ib` (as row 27); the bare `unreach` is `.illegal` (**fixed**, `copyToArray`, `copyFromArray`, `moveToArray`, `moveFromArray`; the legal `s[0..N]` copies). A function with a `memcpy` or `memmove` in an export without that fact is rejected (`Check.checkUncheckedIbFacts`) |
| 26 | `@memcpy` arguments alias | `memcpyAlias` | `.panic` | `Zig.memcpy`: `.illegal` (**fixed**, was `Zig.memmove`) |
| 27 | `for` over operands of unequal length | `forLenMismatch` | `.panic` | Sema compares the lengths only with safety on; without it the AIR need not hold any operand length but the loop's own (a range `0..n` has no instruction). The patched Sema (`zig-patch/<version>/hook.patch`, every supported version) emits the same comparison as `if (!ok) unreachable`, and the export lists `for_len` in `unchecked_ib`; the bare `unreach` is `.illegal` (**fixed**, slices, ranges and arrays). A function with a loop in an export without that fact is rejected (`Check.checkUncheckedIbFacts`) |
| 28 | `@tagName` of an unnamed non-exhaustive enum value | `invalidEnumValue` (via `is_named_enum_value`) | `.panic` | `E.tagName`: `.illegal` (**fixed**, was `.panic`) |
| 29 | Switch on a corrupt value | `corruptSwitch` | `.panic` | every model enum value is named; no corrupt value exists |
| 30 | A `noreturn` function returns | `noreturnReturned` | *rejected* (handler outside the table) | — |
| 31 | `@ptrCast` of a slice whose length does not divide | `sliceCastLenRemainder` | *rejected* | — |

### Safety checks

A safety check is translated as the code it is: a branch whose false side throws the handler's
error. Three rules also translate the checked operation differently because the check covers
it, and all three ask one recognizer for the check (`Inst.safetyCheck?`,
`Air2Lean/Air/Op.lean`): a block whose only instruction is a `cond_br` on the condition, and
whose false branch does nothing but call a default panic handler, marked `noreturn`, and end
in `unreach` (debug instructions do not count). This is the shape of these three checks on
every supported version; each rule then examines only the condition.

| Rule | Condition | With the check | Without it |
| --- | --- | --- | --- |
| Shift count (row 14, `FCtx.shiftCountGuarded`) | `count < width`, the check before the shift or right after it | the shift is total | the shift checks its count, `.illegal` |
| Float `@divExact` (row 11, `markExactDivs`) | `r == floor(r)` of a `div_trunc` `r` (through `reduce(And)` for a vector) | `Zig.Float.divExactTrunc`: an inexact quotient is `.illegal` | a check that compares integers (an integer `@divExact`: `rem == 0`) is all of its translation. Anything else is *rejected* (`CheckCtx.checkExactDivisionCall`): a call of `exactDivisionRemainder` that is not a check's, and a check that compares floats in another way, so no float `@divExact` is translated as an ordinary `div_trunc` |
| Sentinel slicing (row 24, `sentinelCheckedSlices`) | `item == sentinel` of an item of the slice | no `Zig.checkSentinelByte` of the model's own; a sentinel without an exported value is accepted | the model's own check, or *rejected* without an exported value |

`tests/roadmap/illegal-behavior/SafetyCheck.lean` checks the shape and each shape near it (a
handler not marked `noreturn`, another instruction in the block or in the false branch, a
branch without its own block, another callee) for the three rules, and the kinds of an
`exactDivisionRemainder` check (float, integer, and float comparisons that are rejected).

## IB that ReleaseSafe does not check

| # | Illegal behaviour | Model |
| --- | --- | --- |
| 32 | Inexact float `@divExact` with a non-NaN quotient (row 11) | `.illegal` (**fixed**) |
| 33 | `@intFromFloat` of a NaN (row 22) | `.illegal` (**fixed**) |
| 34 | `@shlWithOverflow` count ≥ bit width (width not a power of two) | `Zig.shlWithOverflow`: `.illegal` |
| 35 | `@rem`/`@mod` of `minInt` by `-1` | `Zig.rem`/`Zig.mod`: `.illegal` |
| 36 | `@ptrCast` between a vector and another pointee (langref §Vectors: no defined byte layout) | *rejected* (**fixed**, was a value read with array layout) |
| 37 | Access to a freed or dead block (use after free, stack pointer after return), out of bounds or misaligned; double free; write to a `const` global | `Mem.access` and the allocator: `.illegal` |
| 38 | Loading an invalid `bool`, enum tag or packed-struct field pattern | `Enc` decode and `Packed.ofBits?`: `.illegal` |
| 39 | Data race | the race check of `ZigLean/Mem/Basic.lean`: `.illegal` |
| 40 | `@fieldParentPtr` of a pointer that is not to that field (parent without a defined layout: an `auto` struct, an `auto` union, bare or tagged, a tuple) | local places: the checker requires the proven field. Memory: `Zig.checkParent`, the parent must be a live, aligned object of its size in the field pointer's block, `.illegal` (**fixed**, was a value; for an `auto` union **fixed** 2026-12-17, `parentUnchecked`, [audit](architecture-audit/2026-12-17-parent-union-memmove-len.md), `tests/roadmap/illegal-behavior/parents.zig`; a tuple parent is checked the same way, `tupleparent.zig`, `TupleCases.lean`). `extern` parents and a packed union: defined arithmetic, a value; a packed struct: *rejected* |
| 41 | Inline assembly with undeclared clobbers | premises [ASM-01](premises.md#asm-01), [ASM-02](premises.md#asm-02) |
| 42 | Branch on, or arithmetic with, `undefined` | `undefined` constant operands are *rejected* (a call argument only where a reached function may read it). A load of undefined bytes throws `.unspecified`, earlier than the IB |
| 43 | A `noalias` parameter's memory also accessed through another pointer during the call, one access a write ([below](#noalias-parameters)) | `Zig.naMark`: `.illegal` (**fixed**, was the value of the call). A function whose roots the translator cannot tell: *rejected* |

## noalias parameters

**Rule.** The language reference has no text for `noalias` ("TODO add documentation for
noalias" in 0.15.2, 0.16.0 and 0.17.1, 0.14.1 likewise). Sema records it as a bit of the
function type (`noalias_bits`: the first 32 parameters; "non-pointer parameter declared
noalias" for any other type), and the LLVM backend lowers each set bit to LLVM's `noalias`
argument attribute: on a pointer parameter, and on the pointer of a slice parameter
(`src/codegen/llvm.zig` `addByValParamAttrs` and the `.slice` lowering; the call-site attributes
in `src/codegen/llvm/FuncGen.zig`), in 0.14.1 to 0.17.1 alike. So the rule is LLVM's: during the
execution of the call, memory accessed through a pointer *based on* the parameter is not also
accessed through a pointer not based on it, if either access writes. Violating it is undefined
behaviour; no Zig safety check exists. A parameter of an `inline fn` has no attribute (Sema
inlines the body), so only a called function's own parameters count. `@memcpy`'s `noalias` is a
separate rule (row 26).

**Model.** The exporter writes each function's `noalias` parameter indices (`docs/air-json.md`).
For a function that has some and uses memory, `Air2Lean/Noalias.lean` computes the *root* of
every access: the parameter the pointer is based on (LLVM's rules: a derived pointer is based
on its base, `@ptrFromInt` on the pointers of its integer), or none. The generated function
opens a scope (`Zig.naEnter`) and follows each instruction that can touch memory with the mark
of its roots (`Zig.naMark`, `ZigLean/Mem/Noalias.lean`). The mark checks that instruction's
accesses at once against the scope's log and logs them: an access that overlaps a logged one
with another root, one of the two a write, throws `.illegal`. Every function that such a
function may call marks its own accesses the same way (root none), so a conflict inside a
callee is found there too. No later failure (an overflow, a safety panic, a callee's error) can
take the place of the violation. One instruction is the unit: a load whose read conflicts and
whose bytes are undefined throws `.unspecified` from its own decode before its mark (the
conflicting write must then have stored `undefined`), and a model function that records an
access and then fails in the same call keeps its failure.

**Rejected.** The translator rejects (fail closed) a function with `noalias` parameters in which
a value based on one reaches memory or another function (a store, an atomic or `memset`
operand, a call or asm argument, a copy out of a local that holds one): a pointer read back or
the callee's accesses could then be based on the parameter unseen. It also rejects an access
whose pointer may be based on more than one of a parameter and another pointer
(`if (c) p else q`), and a concurrent (`Zig.ConcM`) function with `noalias` parameters. A
function with `noalias` parameters that uses no memory needs no scope: it writes nothing.

`tests/roadmap/noalias/check.sh`: a `memcpy`-like copy (compiler_rt's `memcpySmall`) within one
buffer is `.illegal` for overlapping ranges and returns the value for disjoint ones;
`swap(&x, &x)` is `.illegal`, two `noalias` reads of one pointer are legal, a `noalias` write and
a read through a plain parameter of the same `u32` are `.illegal`, also when an unchecked
overflow or a callee's safety panic follows the conflict; a function that passes its `noalias`
pointer on is rejected.

## Not illegal behaviour

| Operation | Why | Model |
| --- | --- | --- |
| Float division, `@divTrunc`, `@divFloor`, `@rem`, `@mod` by zero | langref §Operators: division by zero is IB for floats only in `FloatMode.optimized`; Sema's `addDivByZeroSafety` skips strict floats | IEEE result (±inf, NaN) |
| `@truncate`, wrapping and saturating ops, `<<|` with any count | defined | value |
| `extern`/`packed` union field reads | reinterpretation is defined | `Zig.Raw.get`/`Zig.PackedU.get` |
| `@bitCast` of a NaN to an integer, `@min`/`@max` of `+0` and `-0` (every format) | result left open | `.unspecified` |
| `@setFloatMode(.optimized)` | fast-math changes values; a NaN or infinite operand or result is poison | some permitted float at each use, `.illegal` where a NaN, an infinity or a compare of two possible zeros can occur (premise MTH-09, [research/F03.md](research/F03.md)); *rejected* where a region is not closed |

## Gaps

`@setRuntimeSafety(false)` blocks inside a ReleaseSafe build produce the unchecked shapes,
so the rows above model each op's own check instead of relying on a Sema check. No case is open.
The last one, a `for` loop with runtime safety off whose later operand is a range or an array,
needs a fact the AIR did not carry; the patched Sema now exports it (row 27), as it does the
copy length of a `@memcpy`/`@memmove` with one comptime-known length (row 25) and the checks of
a slicing with a comptime-known length (rows 5, 24, 15). AIR from a compiler without that patch
(no `unchecked_ib`) is accepted only for functions without loops, copies and casts to an array
pointer.

## Evidence

- `tests/roadmap/illegal-behavior/check.sh`: the fixture sources `ib.zig` and `probe.zig`
  (each former gap as a `@setRuntimeSafety(false)` function),
  their retained 0.16.0 AIR (`air/`, `probe-air/`), the translation, `Cases.lean` on the
  generated functions, and `Runtime.lean` on the runtime ops. `forlen.zig` and its AIR from every
  supported version (`for-air/<version>/`) show the `for` length check (row 27) in each, and a
  copy without `unchecked_ib` is rejected. Every AIR directory is declared in the fixture's
  `exports.json` and pinned by its `exports.lock.json` (`scripts/fixture-exports.py`).
- Native: `native.zig` prints what a ReleaseSafe and a ReleaseFast build return for each input
  class (`native/*.txt`; [build-modes.md](build-modes.md)). The differential harness (`scripts/diff.sh`) counts every
  `.illegal` row as an `illegal` exclusion in every mode, so it compares none of them:
  `tests/diff/floatops/unspecified.txt` pins `divExact64`: 123 of its 300 inputs are
  `.illegal`, 23 are the NaN panic. On float `@divExact` a ReleaseFast or ReleaseSmall build can
  differ from ReleaseSafe only where the quotient is not a whole number, and each such input is
  `.illegal` ([build-modes](build-modes.md)).
- `tests/roadmap/architecture-audit/trust-chain/check.py unchecked-memcpy --require-fixed`.
- `tests/roadmap/noalias/check.sh` (row 43).
