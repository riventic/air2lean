# Floats

The model of `f16`, `f32`, `f64`, `f80` and `f128` (`ZigLean/Float/`) and the target it follows.

## Reference target

Zig leaves some float results to the target. The model follows **Zig 0.16.0, 0.15.2 and 0.14.1, LLVM backend, `-OReleaseSafe`, x86_64-linux, `-mcpu=baseline`**, the CI target; §Per-version differences lists what differs between the versions. A translation whose profile targets aarch64-macos follows that target instead where the two differ (§Targets). `scripts/floatprobe.sh` (CI step "Float target probe") runs `tests/floatprobe/probe.zig` there and compares its output with `tests/floatprobe/expected.txt`, where `tests/floatprobe/expected.<version>.txt` replaces the lines that differ for that version. A difference means that the target or the Zig version changed a case the model depends on. On a host that is not x86_64-linux, `scripts/diff.sh` counts a disagreement of two returned values of a function in `tests/diff/<ex>/host.txt` as `host`, not as a failure, only if every differing float satisfies a kind listed for that function (`nan_payload`, `zero_sign`, `libm_ulp`; `scripts/diff-report.py` checks each against the actual bits, [outcome-accounting.md](outcome-accounting.md)). Any other difference is a mismatch, also off the reference target.

On aarch64-macos the diff test runs that host's translation (`scripts/check.sh` translates the AIR it exports there; the committed `tests/golden/<version>/<ex>/Gen-darwin.lean` is its golden), so it checks the aarch64 rules of §Targets. Its exclusion pins are `tests/diff/<ex>/unspecified.Darwin-arm64.txt`, which replaces `unspecified.txt` on that host.

## Semantics

Every rounding op computes the exact result as a `Rat` and rounds it once to the format (round to nearest, ties to even; overflow → ±inf; subnormals). Exceptions are listed per op.

| Zig | AIR | Model |
|---|---|---|
| `+ - * /` | `add sub mul div_float` | rounded exact result; IEEE 754 rules for inf, NaN and signed zero. `/` on `f128`: §`--float-semantics` group A; `*` on `f128` in compiler-rt mode: group F |
| `@mulAdd` | `mul_add` (args `[lhs, rhs, addend]`) | rounded once. f16: rounded to f32, then to f16 (up to Zig 0.16.0; from 0.17.1 to f64, then to f16: §Targets). f80: rounded to f128, then to f80. `compiler-rt` mode: §`--float-semantics` group B. f80 invalid encoding: §`--float-semantics` group C |
| `@divTrunc`, `@divFloor` | `div_trunc`, `div_floor` | `trunc(a / b)`, `floor(a / b)`: the division rounds first. `f128`: §`--float-semantics` group A |
| `@divExact` | with safety: `div_trunc`, `floor`, `cmp_eq`, panic `exactDivisionRemainder`; without: `div_exact` | the truncated quotient, or `/` for `div_exact`. A quotient that is not a whole number `q` with `q * b == a` is illegal behaviour: `.illegal` (`Zig.Float.divExactTrunc`, `Zig.Float.divExactChk`). The safety check catches only a NaN quotient, which stays its panic ([illegal-behavior.md](illegal-behavior.md) row 11). `f128`: §`--float-semantics` group A |
| `@rem` | `rem` | `a − b·trunc(a / b)`, exact (`frem`); the sign of a zero result is the sign of `a`; when the nonzero remainder equals `a`, its original representation is retained. f80 invalid encoding: group C; compiler-rt pseudo-denormal comparison: group G |
| `@mod` | `mod` | `a < 0 ? rem(rem(a, b) + b, b) : rem(a, b)` (the LLVM lowering, `Float.mod`). The self-hosted x86_64 backend (every version): `r = rem(a, b)`, plus `b` once (rounded) when `r`'s sign bit differs from `b`'s and `r` is not a zero (`Float.modAddOnce`, `Dialect.floatModLowering?`; native rows: `tests/roadmap/build-modes/float_mod.expected`). Any other backend: rejected. f80 invalid encoding: group C; compiler-rt remainder follows group G |
| `@sqrt` | `sqrt` | correctly rounded. Before 0.16.0, f128: §Per-version differences |
| `@floor @ceil @trunc` | `floor ceil trunc_float` | exact. f80 invalid encoding: group C; before 0.16.0, f80 floor/ceil in compiler-rt mode: group H |
| `@round` | `round` | nearest integer, ties away from zero. f80 invalid encoding: §`--float-semantics` group C |
| `@abs`, `-x` | `abs`, `neg` | clear or flip the sign bit (also of a NaN) |
| `@min`, `@max` | `min`, `max` | one quiet NaN operand: the other operand. Two NaNs: NaN. A signaling NaN and a number: group I. +0 and −0: see below |
| `< <= == != >= >` | `cmp_*` | IEEE: NaN is unordered, `−0 == +0` |
| `@floatCast` | `fptrunc`, `fpext` | rounded / exact; value/class-changing casts: group C; f80→f16 in `compiler-rt` mode: group E |
| `@floatFromInt` | `float_from_int` | rounded (also `u128`/`i128`) |
| `@intFromFloat` | `int_from_float_safe` (0.15.2) | truncate. `x <= floor(min − 1)` or `x >= ceil(max + 1)`: panic `integerPartOutOfBounds` (`.overflow`). NaN: `.illegal` (illegal behaviour that the check does not catch) |
| `@intFromFloat` | `int_from_float` (0.14.1, or no safety) | truncate; out of range or NaN: `.illegal` |
| `@bitCast` | `bitcast` | the bits; float → int of a NaN: `.unspecified` |
| `@sin @cos @tan @exp @exp2 @log @log2 @log10` | same names | opaque (§Transcendental functions) |

### `--float-semantics ieee | compiler-rt`

The reference target uses compiler_rt software routines for f128 arithmetic and for `@mulAdd` on every format. These can differ from the IEEE-correct result described above. The following divergences are opt-in together per translated example:

- **Group A — `f128` division** (`__divtf3`; this paragraph: before Zig 0.16.0; 0.16.0: §Per-version differences): flushes a subnormal quotient to a signed zero instead of rounding it into the subnormal range. Its own source comment states the exact halfway case cannot occur, so every other case — normal range, overflow to infinity, exact zero — is already bit-identical to round-to-nearest-even.
- **Group B — `@mulAdd` on every format**: x86-64 baseline has no FMA instruction, so every format calls compiler_rt. f32 `fmaf` and f16 `__fmah` (`fmaf` on the f32 extensions): the exact product in f64, plus `z` rounded to f64, then rounded to f32 — two roundings, so the result can be one ulp from a single rounding (e.g. f32 `fma(0x3f800001, 0x3f7fffff, 0x28000001)` = `0x3f800000`, not `0x3f800001`). f64 `fma`, f128 `fmaq`, f80 `__fmax` (`fmaq` then rounded to f80): Dekker's algorithm, which gives NaN or an ulp off for some finite inputs. It returns NaN when `z`'s exponent exceeds that of `x·y` by more than the exponent range, because the rescaled `z` overflows to infinity: f64 `fma(0.25, 0.25, 2^1023)` (`0x3fd0000000000000`, `0x3fd0000000000000`, `0x7fe0000000000000`) is NaN instead of `2^1023`, and so is f128 `fmaq(0.25, 0.25, 2^16383)`. Zig 0.16.0 binaries give these NaNs natively (x86_64-linux baseline for f64; x86_64-linux, aarch64-linux and aarch64-macos for f128), and `Float.fmaRt` reproduces them.
- **Group E — f80→f16 `@floatCast`**: `__truncxfhf2` clears the explicit integer bit before its subnormal conversion and uses a wrapping-u64 sticky-bit expression. For example, f80 `2^-15` converts to f16 `+0`, while correctly-rounded conversion gives `0x0200`. `Float.convRt` ports that helper; IEEE mode keeps correctly-rounded conversion. The relevant helper algorithm is the same in 0.14.1, 0.15.2 and 0.16.0.
- **Group F — f128 multiplication**: `__multf3` uses `wideMultiply(u128)`, whose limb sum omits a carry from the low half into the high half. For example, squaring `0x401dffffffffffffffffffffffffffff` returns `0x403cfffffffffffffffffffffffffffd`; correctly-rounded multiplication returns `0x403cfffffffffffffffffffffffffffe`. `Float.mulRt` ports both helpers; `Float.mul` remains correctly rounded. The f128 multiplications inside `Float.fmaRt` use the same port, including f80 FMA's intermediate f128 computation. These helper algorithms are the same in 0.14.1, 0.15.2 and 0.16.0.
- **Group G — f80 remainder of a pseudo-denormal**: `__fmodx` first compares the signless raw representations and returns the original numerator when its representation is smaller. This retains a pseudo-denormal's bits, and can also return it when its numerical magnitude is greater than the divisor's. `Float.remRt` follows that early return; `Float.modRt` uses it for both remainder steps. IEEE mode uses numerical remainder.
- **Group H — f80 floor/ceil before 0.16.0**: the helpers extend to f128 before rounding. That extension discards a pseudo-denormal's explicit integer bit, so the zero-fraction pseudo-denormal becomes signed zero. A positive such operand's ceiling is therefore +0, while its IEEE ceiling is 1; a negative one's floor is −0, while its IEEE floor is −1. `Float.floorRtLegacyChk`/`Float.ceilRtLegacyChk` model this path. In 0.16.0 the helpers operate on f80 directly and retain the IEEE value.
- **Group I — f80 trunc of a zero-extension pseudo-denormal in 0.17.0**: `trunc_f80` is still `@floatCast(trunc_f128(x))`. For `±0x0000_8000000000000000` the f128 extension is a signed zero, `trunc_f128` returns it, and LLVM 22 may fold `fptrunc (fpext x)` back to the original operand. Whether it does depends on the build mode and the target: stock 0.17.1 returns the pseudo-denormal unchanged in Debug, ReleaseSafe and ReleaseFast on x86_64-linux (Debug and ReleaseSafe on x86_64-macos) and the signed zero in ReleaseSmall (ReleaseFast and ReleaseSmall on x86_64-macos); 0.16.0 returns the signed zero in every mode ([build-modes.md](build-modes.md), [2026-11-25-build-modes-0171.md](architecture-audit/2026-11-25-build-modes-0171.md); a 200,000-encoding scan finds no other change). Zig defines no value for the encoding, so `Float.truncRt017Chk` makes it `.unspecified` in compiler-rt mode for 0.17.1, as group C does for the other non-canonical encodings; IEEE mode returns the mathematical truncation.

`ieee` (default; what a proof assumes) returns the model's mathematical result for groups A, B and E–I. `compiler-rt` uses the target helper ports (`ZigLean/Float/CompilerRt.lean`) — needed by code that must match the reference target exactly, e.g. a differential test. Opt in per example via `examples/<ex>/translate.args` (`docs/generated-code.md`); a proof about an example that opts in states the target helper's behavior. Every numerical theorem is labeled `ieee`, `compiler-rt@<versions>` or `abstract-spec` in `assurance/float-semantics.json`. The audit checks each label against the theorem's dependencies, and no label claims binary correspondence (`docs/float-semantics.md`). `opSpec` in `Proofs/Floatops/Proofs.lean` uses compiler-rt multiplication and remainder; its `op80_spec` additionally excludes a pseudo-denormal numerator so the floor/ceil specification holds across all three versions. `op128_spec_full` covers every `f128` selector: `opSpec128` takes the division and `@sqrt` helpers of the translation's profile (§Per-version differences).

Three more divergences hold in **both modes, always** — the possible results disagree on *which* value is correct, not just on rounding, so the model throws `.unspecified` instead of picking one:

- **Group C — result-class changes and f80 invalid encodings** (§f80 below): compiler_rt's software `@floor`/`@ceil`/`@trunc`/`@round`/`@rem`/`@mod`/`@mulAdd` read an unnormal/pseudo-infinity/pseudo-NaN operand's raw bits directly and diverge from x87 hardware on them. `@mulAdd` also checks a pseudo-denormal operand: its f128 extension ignores the explicit integer bit, changing its value — `Float.isPseudoDenormalF80` (`ZigLean/Float/Ops.lean`), checked by `fmaChk`/`fmaRtChk` and the cast wrappers below. Pseudo-denormal floor/ceil and remainder differences are modeled by groups G/H in compiler-rt mode. Trunc/round underflow these tiny values to the same signed zero and need no extra guard, except 0.17.1's trunc of a zero-extension pseudo-denormal (group I).
- **Group D — `@min`/`@max` of `+0` and `−0`**, every format (§+0 and −0 below): the sign of the zero is target- and version-dependent.
- **Group I — `@min`/`@max` (and `@reduce(.Min)`/`.Max`) of a signaling NaN and a non-NaN**, every format and target (`Float.snanVaries`): Zig says that a NaN operand loses, but the lowering (`llvm.minnum`/`maxnum`, LLVM 21 LangRef) returns a quiet NaN for a signaling one, and LLVM may also treat a signaling NaN as quiet. aarch64 `fminnm` returns the NaN; x86_64's `minss` sequence and compiler_rt's `fmin` return the other operand. Both results are permitted (`Float.MinAllowed`). A signaling NaN is a NaN encoding whose quiet bit (the top fraction bit) is clear; for f80 only one with the integer bit set (`Float.isSignalingNaN`).

Group C also covers three direct `@floatCast` cases through `Float.convChk` and
`Float.convRtChk`, in both modes. f80→f128 rejects invalid encodings and pseudo-denormals:
`__extendxftf2` can read them as a different value or class (the zero-fraction
pseudo-denormal becomes zero). f80→f16 rejects invalid encodings: `__truncxfhf2` can
read an unnormal as a finite value or a pseudo-infinity as infinity. Pseudo-denormals
underflow to the same signed zero in both f16 conversion modes and need no guard.
f128→f80 rejects NaNs whose entire payload is in the low
49 fraction bits: `__trunctfxf2` discards those bits without setting a quiet bit and
returns infinity. Other NaN conversions retain the usual unspecified sign/payload rule.

### +0 and −0 in `@min` / `@max`

`@min` and `@max` of `+0` and `−0`, in either order, are `.unspecified` (group D) in every format, on every target and in both modes (`Float.minChk`, `Float.maxChk`). Zig lowers them to `llvm.minnum`/`llvm.maxnum`, whose LangRef leaves the sign of a zero result open, and the targets do differ: x86_64 `f32`/`f64` use SSE `minss`/`maxss` sequences, whose result depends on the operand order (confirmed on the reference target); aarch64 `fminnm`/`fmaxnm` order `−0 < +0`; the compiler_rt `fmin`/`fmax` that `f16`/`f80`/`f128` call order the zeros from Zig 0.15.2 on, but Zig 0.14.1's `generic_fmax` returns its first operand unless it is less than the second, so 0.14.1 gives `@max(−0, +0) = −0` and `@min(−0, +0) = +0` (stock 0.14.1 on aarch64-linux, `tests/roadmap/build-modes/reproducers/aarch64-linux-float-targets.md`). A proof covers both zeros through `Float.MinAllowed`/`Float.MaxAllowed`; `Float.min`/`Float.max` keep a zero only as a total-function default.

### NaN

An op that makes a NaN gives a negative quiet NaN on x86 for f16…f80 and a positive one for f128 (probe: `0/0`). Zig does not define the sign or the payload. The model returns one canonical quiet NaN, so:

- A proof states a NaN result only as `isNaN r`, never as `r = nan`.
- `@bitCast` of a NaN to an integer throws `.unspecified`.
- The diff test prints every NaN as `"nan"`.

### NaN in memory

A NaN's bits are never observable in the model, through any path (`docs/architecture-audit/nan-bits.md`). One mechanism serves them all: `Float.detMask` (`ZigLean/Mem/Enc.lean`) gives a float's determined bits, all of them or none for a NaN, and the encodings write only those bits (`maskedBytes`, the defined-bit masks of `Byte`):

| Path | A NaN's bits |
|---|---|
| a store, then a load as an integer (`*u32` of an `f32`), an `extern union`, `@memcpy` of the bytes, a byte local | undefined bytes (`Enc (Float fmt)`, both byte orders: `floatEncOf`): the integer load is `.unspecified` |
| `@bitCast` up to 0.16 of an array, `extern struct` or vector with a float (`Zig.reprCast`) | the same bytes: `.unspecified` |
| a vector in memory (`@Vector(n, fW)`) | the NaN lane's bits are undefined (`Vec` float encoding, `Vec.floatEncOf`) |
| a store through a pointer to a lane, a store of a lane at a runtime index | the lane's bits are undefined (`Zig.writeLane`), as after a store of the whole vector |
| a packed struct or union field, a bit-pointer store, a 0.17 logical `@bitCast` | `Zig.Packed.mask` (`= Float.detMask`): undefined bits, `.unspecified` |
| a scalar `@bitCast` | `Float.toBits?`: `.unspecified` |
| `==`, `!=` of a packed struct (or a packed union, 0.16+) with a float field, a `switch` on one (0.16+) | the backing integers are compared (`Zig.Packed.eq?`): `.unspecified` ([2026-12-08-packed-eq-nan.md](architecture-audit/2026-12-08-packed-eq-nan.md)) |

`ZigLean/EndianLemmas.lean` states it in general: `floatEncOf_nan_int` (every integer read of a stored NaN's bytes is `.unspecified`, at both orders) and `floatEncOf_decode_encode_nan`; a float that is not a NaN still reads back exactly (`floatEncOf_decode_encode`, `Vec.float_decode_encode`).

A stored NaN read back *as a float* is `.unspecified` too. Native code reads a NaN there, so this is an over-approximation: the bytes do not say which NaN they hold, and undefined bytes may as well be an infinity. A proof about a program that stores a NaN and reads it back fails closed.

Bits that are determined stay exact. A NaN **constant** (`std.math.nan(f32)`, `@bitCast(@as(u32, 0x7fa00001))`) has the bits that the compiler stores: a store of a constant (to memory or a byte local), a `@memset` of a scalar NaN constant, and a global initializer write its exact bytes (`Air2Lean/Memory.lean`'s `nanConstParts`, `Emit.lean`'s `FCtx.nanConstBytes?`), as the value itself or at its offset in an array, a non-`packed` struct or a tuple. An `f80` that the target stores as integer words (big endian from Zig 0.17) has those bytes in its words (`Zig.wordsEncOf`): a load gives the constant (`floatEncOf_decode_wordsEncOf`). Elsewhere (in an optional, union, vector or packed struct, in an aggregate `@memset` item, or once the constant is a runtime value that is stored again) its bits are undefined: never a wrong value. Bytes copied as bytes (`@memcpy`, a byte local, a struct copy of raw bytes) keep whatever they hold. The model does not give operations target-exact NaN payloads. Zig leaves them open, and proofs cover every payload through `Float.Allowed` (§Allowed results, F04).

`tests/roadmap/nan-bits/` checks every path on Zig 0.14.1, 0.15.2, 0.16.0 and 0.17.1 against x86_64-linux and aarch64-linux natively.

### Allowed results

`ZigLean/Float/Allowed.lean` states which results the target may give in place of the model's, so a proof can cover all of them instead of the model's one choice:

| Relation | The target may return |
|---|---|
| `Float.Allowed x r` (`x` = the model's result) | `x` not NaN: exactly `x`, bit for bit (incl. the sign of a zero and an f80 pseudo-denormal's encoding). `x` NaN: any NaN — sign, payload and, for f80, encoding (incl. unnormals and pseudo-NaNs) unconstrained |
| `Float.MinAllowed a b r`, `Float.MaxAllowed a b r` | group D (`Float.zeroSignVaries a b`: `+0` and `−0`): `+0` or `−0`. Group I (`Float.snanVaries a b`): the non-NaN operand or any NaN. Otherwise `Float.Allowed` of `Float.min a b` / `Float.max a b` |

`Float.AllowedSpec c P`: `c` succeeds and `P r` holds for every `r` with `Float.Allowed x r`, where `x` is the model's result. Proof tools:

- Soundness: the model's result is allowed (`Float.Allowed.refl`, `Float.min_allowed`, `Float.max_allowed`, also in the group D case), and so is every value `Float.minChk`/`Float.maxChk` return (`Float.minChk_allowed`).
- Payload independence: allowed results classify alike (`Float.Allowed.classify_eq`), so `isNaN`, `toRat?`, the comparisons, `Float.add`/`mul`/`div`, `Float.sqrt` and the unguarded `Float.conv` give the same result on every one of them (`Float.Allowed.lt_eq`, `add_eq`, …). The group C guards read bits, not just the class: `Float.convChk` f128→f80 throws for a NaN whose payload lies in the low 49 bits, and the f80 `Chk` guards throw for an unnormal or pseudo-NaN. So a guarded op on an allowed NaN may be `.unspecified` where the model's canonical NaN is not. Group D: every allowed `@min`/`@max` result `== +0` (`Float.MinAllowed.eq_zero`).
- Errors are not variation: `@intFromFloat` has the same outcome on every allowed operand (`Float.toInt_allowed`). Out of range or ±inf with the safety check stays `.overflow` (illegal behavior), and a NaN of any payload stays `.illegal`.

Clients: `isNan_allowed`, `isNan_zero_div_zero`, `clamp_allowed` (`Proofs/Floats`); `toByte_allowed_overflow`, `toByte_allowed_nan` (`Proofs/Floatconv`). Generated code still calls the deterministic model and the `Chk` guards; the relation is for proofs only.

### f80

`f80` has an explicit integer bit. Encodings that IEEE formats do not have:

| Encoding | Exponent | Integer bit | Model |
|---|---|---|---|
| unnormal | 1 … 0x7ffe | 0 | NaN |
| pseudo-infinity, pseudo-NaN | 0x7fff | 0 | NaN |
| pseudo-denormal | 0 | 1 | the value `1.f × 2^(1 − 16383)` |

This table is x86_64's (the x87). On aarch64 every op that reads an f80 operand of any of these three encodings is `.unspecified` (§Targets). On x86_64, the first two rows are group C for `@floor`/`@ceil`/`@trunc`/`@round`/`@rem`/`@mod`/`@mulAdd` and direct casts to f16 or f128 (`.unspecified`, both modes, always; §`--float-semantics` above). The third row (pseudo-denormal) is group C for `@mulAdd` and for a direct cast to f128;
the model otherwise decodes its value as shown above.

## Targets

The x86_64-linux profile requires SSE and SSE2. Without them the x87 can round an
intermediate result twice, changing the last bit of an IEEE product. See the
[worked example](architecture-audit/unprobed-cpu-feature-sets.md#x86_64-f64-arithmetic-on-the-x87-a-wrong-value).

The translator accepts the x86_64-linux, aarch64-macos and aarch64-linux profiles (`Air2Lean/Air/Profile.lean`); a legacy profile is x86_64. Each target's row in `Target.qualified` (`Air2Lean/Air/Dialect.lean`) names its float rules (`FloatRules`); where the targets lower a float op differently, the emitter picks the rule of the profile's target (`FCtx.aarch64Floats`, `FCtx.mulAddExpr` in `Air2Lean/Emit.lean`), in both `--float-semantics` modes, so the generated code states that target's rule. One rule also reads the profile's CPU features and Zig version: an `f16` `@mulAdd` (`Dialect.f16MulAdd`, last row). The native differential test runs at the target's baseline CPU (`-mcpu=baseline`): aarch64-macos `apple_m1`, aarch64-linux `generic`. The targets differ only here (Zig 0.16.0 `src/codegen/llvm.zig`: `backendSupportsF80`; `src/codegen/llvm/FuncGen.zig`: `intrinsicsAllowed`):

| Op | x86_64-linux | aarch64-macos and aarch64-linux |
|---|---|---|
| every `f80` op except `-x`, `@abs`, `@bitCast` | x87 instructions (§f80: an invalid encoding reads as a NaN) | compiler_rt soft-float routines (`__addxf3`, `__ltxf2`, `__truncxfdf2`, …), which read an operand's raw bits. An unnormal, pseudo-infinity, pseudo-NaN or pseudo-denormal operand is `.unspecified` (`Zig.Float.softF80Chk`; Zig defines no value for these encodings) |
| `f80` `/`, `@divTrunc`, `@divFloor`, `@divExact`, `compiler-rt` mode | `Float.div` (x87 `fdiv`) | `__divxf3`, ported bit for bit (`Zig.Float.divXf3`): not correctly rounded (`0x7ffeffffffffffffffff / 1.0` = `0x7ffefffffffffffffffe`), and a quotient below the normal range, also one that rounds up to the smallest normal, is a signed zero. Equal to compiled Zig on 40,000 random and 232 edge-case divisions. `ieee` mode: `Float.div` |
| `f80` `@sqrt`, before 0.16.0 | `Float.sqrt` (x87 `fsqrt`) | `__sqrtx` is `sqrtq` of the `f128` extension, which rounds through `f64`: `Zig.Float.sqrtF80ViaF64` |
| `@mulAdd` on `f32`, `f64` | no FMA instruction: compiler_rt (group B), `Float.fmaRtChk`; `ieee` mode `Float.fmaChk` | the fused `fmadd` instruction: one rounding to the format, `Float.fmaFused` in both modes (`compiler-rt` mode `Float.fmaRtFused`, which keeps compiler_rt for `f80`/`f128`) |
| `@mulAdd` on `f16`, up to Zig 0.16.0 | LLVM widens it to `f32`: `fmaf` on the extensions, rounded to `f16` (`Float.fmaChk`/`Float.fmaRtChk` on `f16`) | with `fullfp16` (the aarch64-macos baseline) the `f16` `fmadd`: `Float.fmaFused` on `f16`. Without it (the aarch64-linux baseline) an `f32` `fmadd` rounded to `f16` (`fcvt`, `fmadd s`, `fcvt`): the `f16` rule of `Float.fmaChk`/`Float.fmaRtChk` |
| `@mulAdd` on `f16`, Zig 0.17.1 | LLVM widens it to `f64`: `fma` on the extensions, rounded to `f16` (`Float.conv .f16 <$> Float.fmaChk …`, `compiler-rt` mode `Float.fmaRt017Chk`). The self-hosted backend calls `__fmah` (the `f32` rule) | with `fullfp16` as before. Without it, in the optimized modes, an `f64` `fmadd` rounded to `f16` (`fcvt`, `fmadd d`, `fcvt`): `Float.conv .f16 (Float.fmaFused …)` on the `f64` extensions. In Debug the `f32` or the `f64` route, which differs between functions of one program |

The `f16` rule is `Dialect.f16MulAdd` (`Air2Lean/Air/Dialect.lean`): the profile's `fullfp16` feature, its Zig version (`ZigVersion.f16MulAddThroughF64`), its backend, its build mode (`Dialect.f16MulAddPerFunction`) and its target's `Target.f16MulAdd017`. The build mode matters in one case: Zig 0.17.1 on aarch64 without `fullfp16`. In a Debug build LLVM selects instructions with GlobalISel, which widens the `f16` to `f32`, and gives every function that GlobalISel cannot select to SelectionDAG, which widens it to `f64`; the optimized modes use SelectionDAG alone. The profile does not tell which function gets which route, so the model has no value where they differ. A build mode that the profile does not name counts as Debug here. The Debug and ReleaseSafe assembly of the other cases takes one route in both modes: x86_64-linux and both aarch64 targets at every version, and s390x, mips64 and wasm32 at 0.17.1. At 0.17.1 s390x has an `f64` multiply-add instruction (`wfmadb`: fused), wasm32 multiplies and adds in `f64` (`Float.mul`, then `Float.add`; the product of two `f16` values is exact in `f64`), and mips64 still calls `__fmah`. An aarch64 profile without `fp_armv8` is rejected (`Target.requiredFeatures`): its float operations are soft-float calls. Native evidence: the `fma` and `cpu` rows of [aarch64-abi.md](aarch64-abi.md#muladd-and-other-cpus) for both aarch64 targets and all four versions, with and without `fullfp16`; the Debug and ReleaseSafe rows of `tests/roadmap/mul-add-lowering/f16_debug.zig` on aarch64-linux; `tests/diff/floatops` on x86_64-linux and both aarch64 hosts. The s390x, wasm32 and mips64 rules are read from the compilers' assembly and are not run natively here.

The table is each target's own CPU and the LLVM backend. The translation of a `@mulAdd` on `f16`, `f32` or `f64` states one lowering (`Dialect.mulAddModel` in `Air2Lean/Check.lean`: the instruction on aarch64, compiler_rt's routine elsewhere, an `f16` as `Dialect.f16MulAdd` says), and the checker admits the op only when the profile's backend and CPU compute it that way (`Dialect.mulAddLowering?`, `CheckCtx.checkMulAdd`; fail closed). Outside the subset are therefore:

- `f32`/`f64` on an x86_64 CPU with `fma` or `fma4` (`vfmadd…`, also on the self-hosted backend) and on s390x (`maebr`/`madbr`): an instruction where the model states the routine. Native witness (`tests/roadmap/mul-add-lowering`, x86_64-linux, stock Zig 0.14.1–0.16.0): `f32` `@mulAdd(0x3f800001, 0x3f7fffff, 0x28000001)` is `0x3f800000` at `-mcpu=baseline` (`fmaf`'s double rounding, the `compiler-rt` model) and `0x3f800001` at `-mcpu=haswell`; 0.17.1's `fmaf` returns `0x3f800001` at both.
- `f16` on an x86_64 CPU with `avx512fp16` (`vfmadd…sh`: one rounding to `f16`), and from 0.17.1 on one with `fma` (the `f64` multiply-add is the instruction, the model's is the `fma` routine). Up to 0.16.0 an `f16` goes through `f32` with or without `fma`, the model's `f16` rule, and stays admitted.
- Every width on backends other than LLVM and the self-hosted x86_64 backend. Their lowering is unrecorded across all supported versions. A legacy profile is the reference target with the LLVM backend.

The rule compares lowerings, not results, and does not depend on `--float-semantics`: in `ieee` mode the instruction and the routine of one width are the same function in the model (`Float.fma`), so rejecting them there is a conservative over-approximation. `f80` and `f128` are compiler_rt's routines on every target and CPU.

The targets without float rules of their own (s390x, mips64, wasm32: `FloatRules.reference`) take the reference rules for `f16`, `f32`, `f64` and `f128`, which their lowering follows (wasm32: native IEEE instructions and the same compiler_rt routines, checked against x86_64-linux natively for 0.14.1–0.17.1, [audit](architecture-audit/2026-12-17-f80-arithmetic-unmodelled-targets.md)), but not for `f80`: where C's `long double` is not `f80`, `f80` arithmetic is compiler_rt's soft float, which no rule states. `f80` arithmetic is admitted only where the target row states its lowering (`Target.f80`, read by `Dialect.f80Arith`: x86_64's x87 on a CPU with `x87` and without `soft_float`, under which LLVM calls compiler_rt too; aarch64's soft float under MTH-04) and rejected everywhere else (`checkF80Arith`); `@bitCast`, `-x`, `@abs` and the exact widening `@floatCast` from a narrower float are admitted on every target, and an `f80` in memory wherever the layout comparison admits it.

Everything else is the same on the three targets: `f128` is compiler_rt on all of them (`long double` is 64-bit on aarch64-macos; on aarch64-linux it is `f128`, so LLVM lowers `f128` `@sqrt`, `@mulAdd`, `@floor`, … to the `long double` libcalls `sqrtl`, `fmal`, `floorl`, which compiler_rt defines as its `f128` routines; a program linked with libc gets glibc's instead. The checker rejects these `f128` ops (`@sqrt`, `@mulAdd`, `@floor`/`@ceil`/`@trunc`/`@round`, `@min`/`@max`, and the division family other than `/`) on every target whose `c_longdouble` is `f128` (aarch64-linux, s390x, wasm32; `CheckCtx.checkLongDoubleCall`) unless `--assume-no-libc` states that the program links no libc. The generated header records that opt-in (`"admission": "no-libc"`); Linux uses `examples/floatops/translate.args` with this admission. Darwin links libc and uses `translate-darwin.args` in its place, retaining compiler-rt semantics without the admission. An export recording `link_libc = true` contradicts the opt-in and is rejected. An absent or false field still requires explicit admission for these operations), `f16` `+ - * / @sqrt` round correctly on both (x86_64 through `f32`), and groups D and I apply to all of them. The diff test's harness tests a float for NaN with `v != v`; on aarch64 an `f80` `!=` is `__nexf2`, which reads an unnormal or pseudo-denormal as a number, so `tests/diff/Diff.lean` renders those by their bits there (`renderedNaN`).

A proof about a translation states the target when the rule differs. `Proofs/Floatops/Ops.lean` states the floatops theorems once, for every target and profile: `Code t L rt fr …` says that the selector functions `op16` … `op128` compute `opSpec t L fr` (`@mulAdd`: `FloatTarget.fmaRt`), `opSpec80A64` or `opSpec128 … rt fr` for every selector, and `Code.opN_spec` derives the `opN_spec` statements from it, with one `f80` theorem per `f80` lowering (`op80_spec` with premise `t = .x86_64`, `op80_spec_aarch64` with `t ≠ .x86_64`, both aarch64 targets). Each translation proves `Code` for its own target and profiles: `Proofs/Floatops/Proofs.lean` for the public one (`floatopsTarget := .x86_64`), and one namespace per golden case in `Proofs/Floatops/ProofsCases.lean` (`Floatops.CaseContracts.V<version>.H_<hex of the host>`, darwin `.aarch64`, linux `.x86_64`, linux-aarch64 `.aarch64Generic`), whose instance blocks `scripts/gen-integrity.py write-instances` copies from the public module. Every float-semantics label lists the targets it holds for (`docs/float-semantics.md`).

## Routes

A build has more than one way to compute some operations: compiler_rt's helper, the exact result
(LLVM folds an operation on known operands), or another helper (LLVM rewrites the operation). One
program can take two of them for one operation on the same operands, and the profile does not say
which. The model then has a value only where every route gives the same one, and `.unspecified`
elsewhere (`Zig.Float.agree`; two NaNs count as the same). This closes counterexamples 2 and 3 of the
[folding audit](architecture-audit/2026-12-08-libm-fold.md).

The routes matter only where the model's helper is not the IEEE operation:

| Operation | Routes beside the helper | Model function | Mode |
|---|---|---|---|
| `f128` `*` | exact; exchanged operands | `Float.mulRoutes` | `compiler-rt` |
| `f128` `/` and `@div…`; `f80` too where it is soft float | exact; `*` by an exact reciprocal | `Float.divRoutes`, `Float.divExactRoutes` | `compiler-rt` |
| `f80` `@rem`, `@mod` | exact, for each remainder | `Float.remRoutes`, `Float.modRoutes` | `compiler-rt` |
| `f80` `@floor`, `@ceil` before 0.16.0 | exact | `Float.agree` | `compiler-rt` |
| `f80` and `f128` to `f16` | exact; for an `f128` that is a widened `f80`, the conversion of that `f80` | `Float.convRoutes` | `compiler-rt` |
| `f128` `@sqrt` before 0.16.0, `f80` too where it is soft float | exact | `Float.agree` | both |
| `@mulAdd` on `f32`, `f64`, `f128` | exact; exchanged factors | `Float.fmaRoutes` | `compiler-rt` |
| `@mulAdd` on `f80` (through `f128`) and on `f16` (through `f32` or `f64`) | exact; exchanged factors; each lowering of the build | `Float.fmaRoutes` | both |

So in a build with several routes `ieee` mode too has no value for an `f80` `@mulAdd`, or for an `f16`
one up to 0.16.0, where rounding twice differs from rounding once. Native example on x86_64-linux, every version:
`@mulAdd(f80, x, x, 0x1p-200)` with `x = 1 + 0x1p-32` is `0x3fff8000000100000000` at run time and
`0x3fff8000000100000001` folded. Debug builds have routes too: before 0.17.1
`@mulAdd(f64, 0x1p-4, 1.0, 0x1p1023)` is `0x1p1023` in Debug (LLVM adds) and NaN from the helper.

**One route.** Zig emits the helper call itself for a format that it takes the target not to support, and
LLVM neither folds nor rewrites such a call. `HelperRow.all` (`Air2Lean/Air/FloatRoutes.lean`) lists
these: a target, a set of versions, a backend, formats and operations. There the model is the helper
alone (`Dialect.helperOnly`). The table fails closed: an operation, format, target, version or
backend without a row may differ, also in a legacy profile. A row needs the helper call in the
generated code of all four build modes and of every operand pattern: run-time and known
operands, literals on either side, powers of two, a chain of conversions. That record is
`tests/roadmap/float-routes/record.txt`; `Routes.lean` checks it against the table in both
directions. `HelperRow.source` says what else a row rests on: `.native`, the native differential test of
`examples/floatops`, or `.assembly`, the generated code alone (aarch64-linux, s390x, mips64, wasm32 and
the self-hosted x86_64 backend).

**Lemmas** (`ZigLean/Float/RoutesLemmas.lean`): `Float.agree_ok` (a value of the model is the value
of every route, up to the bits of a NaN), `Float.agree_eq` (the converse, for a proof that the routes
agree on its operands) and `Float.fmaRt_negZero` (why `@mulAdd(x, y, -0.0)`, which LLVM makes a
multiplication, needs no route).

## Per-version differences

The model is one set of defs. Where a Zig version gives a different result, the emitter picks the def for the version that wrote the AIR (`FCtx.zigVersion` in `Air2Lean/Emit.lean`), so the generated code states that version's rule. The translations differ only on these lines (`tests/golden/<version>/<ex>/Gen.lean`).

| Op | 0.14.1, 0.15.2 | 0.16.0 | Source |
|---|---|---|---|
| f128 `@sqrt` | `fpext(sqrt(fptrunc x to f64))`: `Zig.Float.sqrtF128ViaF64` | correctly rounded: `Zig.Float.sqrt` | compiler_rt `sqrtq` (`sqrt.zig`, a musl port since 0.16.0) |
| f80 `@floor`/`@ceil`, `compiler-rt` mode | f128 extension reads a zero-fraction pseudo-denormal as zero: `Float.floorRtLegacyChk`/`Float.ceilRtLegacyChk` | direct f80 rounding: `Float.floorChk`/`Float.ceilChk` | compiler_rt `floor.zig`/`ceil.zig`, replaced by `floor_ceil.zig` in 0.16.0 |
| f128 `/`, `@divExact`, `@divTrunc`, `@divFloor`, `compiler-rt` mode | subnormal quotient flushed to ±0 (group A): `Zig.Float.divRt` … | subnormal quotient rounded from a 113-bit quotient that can be one unit low, and a deep underflow wraps its shift amount (the unchecked `@intCast` to `u7`): `Zig.Float.divRt016` …, a bit-exact port, equal to 0.16.0 on 80,000 random quotients and 3,145,632 edge cases (every divisor exponent) | compiler_rt `__divtf3` (`divtf3.zig`) |

Zig 0.17.1 fixed compiler_rt's `fma.zig` (group B, `compiler-rt` mode), and the emitter calls
`Zig.Float.fmaRt017Chk`/`fmaRt017Fused` for a 0.17.1 translation, `fmaRtChk`/`fmaRtFused` for an
earlier one. Three things changed. First, `fma`/`fmaq` return `z` when its exponent exceeds the
product's by more than the precision, so the NaN of group B is gone: for example,
`fmaq(min subnormal, 1, 1.5)` is `1.5`. Second, a zero high part of `x·y + z` returns the
product's low part, scaled. Third, the subnormal adjustment condition of `add_and_denorm` is
negated. In addition, `fmaf` corrects the double rounding at the `f32` midpoint of a normal result; a
subnormal result is still rounded twice
([upstream draft](upstream/compiler-rt-fmaf-subnormal-double-rounding.md)). The first
change goes one step too far: when `z` is a power of two and the product, of the other sign, is just
below the bound, the nearest result is the float next to `z`. `fma(1.5, 1.5, -2^55)` is `-2^55`
instead of `-(2^55 - 4)` (`f128`: `-2^115`), natively and in `Float.fmaRt017`
([upstream draft](upstream/compiler-rt-fma-power-of-two-addend.md)). The diff test
(`floatops`) found the f80/f128 cases on aarch64-macos: 27 inputs that 0.17.0's source gave as
NaN and 0.17.1 rounds correctly. Each floatops case states its profile (`fmaProfile`: `v017` for
0.17.1, `legacy` before; `Proofs/Floatops/ProofsCases.lean`).

The probe checks the `sqrt` rows on the reference target (`tests/floatprobe/expected.0.16.0.txt`); the diff test (`floatops`, `compiler-rt` mode) checks the division rows.

What each row computes in the model. Each "Equal to IEEE" and "Elsewhere" cell that names a theorem is proved; the other cells are the helper's own definition:

| Helper | Versions | Equal to IEEE (`Float.div`/`Float.sqrt`) | Elsewhere |
|---|---|---|---|
| `Float.divRt` (f128) | 0.14.1, 0.15.2 | unless the IEEE quotient is a nonzero subnormal (`Float.divRt_eq_div_of_not_subnormal`), so always for a NaN, infinite or zero operand (`Float.divRt_eq_div_of_special`) | the signed zero of its sign (`Float.divRt_of_subnormal`) |
| `Float.divRt016` (f128) | 0.16.0 | for a NaN, infinite or zero operand (`Float.divRt016_eq_div_of_special`) and when the operands' binary exponents `log2 m + e` differ by at least −16381, which holds whenever `\|a / b\| ≥ 2^-16381` (`Float.divRt016_eq_div_of_exp`) | the port of `divtf3.zig`'s subnormal path; its rounding reads the truncated reciprocal quotient, so no closed IEEE form is stated |
| `Float.sqrtF128ViaF64` | 0.14.1, 0.15.2 | for a NaN, infinite or zero operand (`sqrtF128ViaF64_eq_sqrt_of_special`) | `fpext(sqrt(fptrunc x))`, its definition: two roundings, and the `f64` range |
| `Float.sqrt` (f128) | 0.16.0 | everywhere (it is IEEE) | — |

`op128_spec_full` (`Proofs/Floatops/Proofs.lean`, and per case in `ProofsCases.lean`) states that the translation of each version calls these helpers for `/`, `@divTrunc`, `@divFloor` and `@sqrt` on `f128` (`op128Profile`: `legacy` or `v016`), and `op128_eq_opSpec_of_special` that every version gives `opSpec` for a NaN, infinite or zero operand: the IEEE result for `/`, `@divTrunc`, `@divFloor` and `@sqrt`, and `opSpec`'s compiler-rt or libm helper for the other selectors. The theorems are about the model's ports; that the ports match compiler_rt is the evidence of the probe and the diff test above.

## Transcendental functions

Zig gives no accuracy guarantee for `@sin` and the other transcendental functions.
The model declares each one as an `opaque` function per format, profile key and implementation
(`Zig.Float.libm libmImpl op s`). A proof cannot compute it, and it learns about it only what a contract
that it takes as a hypothesis says (below).

**Every call picks its implementation.** One program can compute `@log(x)` in several ways: by a linked
routine, by another linked routine (`__sincosf_stret` for a `@sin` beside a `@cos`), or in the
compiler, which folds a call on a known operand with its host's libm
([2026-12-08-libm-fold.md](architecture-audit/2026-12-08-libm-fold.md)). So a call is an action
(`Zig.Float.libmCall`) that reads the next word of the oracle `Mem.arbitrary`, as `@returnAddress()`
does, and the word picks the implementation `s` (`ZigLean/Float/LibmCall.lean`):

| `s : LibmBy` | Computed by | Profiles that use it (`LibmImpl.Uses`) |
|---|---|---|
| `.linked k` | a routine linked into the program; `.linked 0` is the one that the operation names | all |
| `.compiler k` | the compiler: a folded constant or a rewritten call | `libmImpl.folds` (`Dialect.libmFolds`): all but Debug builds with LLVM and Zig's own x86_64 and wasm backends |

Two calls on one operand can therefore give two results, and one call has one value at all its uses. A
function with such a call is a memory function, and so are its callers. The rule for `fsym`
(`FTotalTriple.libmCall`) gives the result as `Float.libm impl op s x` for some `s` that the profile
uses. `mem0` of the module takes the oracle as an explicit parameter
([generated-code.md](generated-code.md)); with the empty oracle every call is `.linked 0`, which is
how the differential test runs.

The translator keys the routine by Zig version, target triple, ABI, CPU, features,
build mode, backend, libc linkage and link mode. Distinct keys have unrelated functions.
For instance, on macOS a 0.15.2 executable calls libSystem's routine and a 0.16.0 one
compiler_rt's. Older AIR without linkage facts must be re-exported for these calls.
The translator rejects dynamic linkage for these operations because no export field
authenticates the loaded library. Static linkage in the profile describes the artifact
being compiled. It does not certify the runtime of a program that later links that
object, including the version of libSystem loaded on macOS.
See the [libm audit](architecture-audit/2026-12-17-libm-one-function-all-targets.md).

The operations that compiler_rt computes by a helper are not calls of this kind: their results are
known, so the model compares them (§Routes).

The differential test runs the real functions: `tests/diff/libm/` builds a static library that calls the compiler_rt functions (`sin`, `sinf`, `__sinh`, `__sinx`, `sinq`, …) by their Zig names, and the Lean side calls it through `@[extern]`. A plain `@sin` in that library would be a call to the symbol `sin`, which the linker of the Lean executable can bind to the system libm. On x86_64-linux the harness links no libc, so its `@sin` is compiler_rt's too. compiler_rt computes f80 and f128 transcendental functions in f64.

### Contract of a transcendental function

`ZigLean/Float/LibmContract.lean` states what a client may assume about a routine, as an open
contract ([interfaces.md](interfaces.md)): `LibmContract op fmt f`. A proof takes
`LibmMeets libmImpl .exp .f64` as a hypothesis (every implementation that the profile uses has the
contract) and never learns which one a call gets. `LibmOp.Accepts x r` relates one operand to one result:

| Part | Content |
|---|---|
| Special values | a NaN gives a NaN; the C Annex F results at `±inf` and `±0` |
| Domain | a logarithm of a negative number is a NaN; inside the domain the result is a number |
| Classification | an operation overflows only where no certificate puts the exact value inside the format, and with the sign of the exact value |
| Error | the exponentials and logarithms are faithfully rounded: the result does not pass a float that a certificate puts on one side of the exact value |

The certificates (`ZigLean/Float/Enclosure.lean`) are rational: `(1 + q/n)^n ≤ e^q ≤ (1 − q/n)^(−n)` for
`n > |q|`, and integer powers of 2 and 10. `LibmOp.Ge.consistent` proves that no two contradict
each other, and `LibmContract.exists` that every contract has an implementation, so the hypothesis is
satisfiable. The contract bounds no finite result of `@sin`, `@cos` and `@tan` (that is a contract of its own,
§Error bounds), and it never says that a function is monotone (§Monotonicity) or that two calls agree.
`tests/roadmap/libm-contract` proves a stable logistic function against it, for `f32` and `f64` at every version.

**Where a result is finite.** `LibmOp.Accepts.finite`: at every operand whose exact value is certified between
two finite floats (`LibmOp.FiniteAt`). The library proves that for `@sin` and `@cos` at every finite operand, for
the logarithms at every positive one, for `@exp` at `q ≤ 0` and for `@tan` on `[-1, 1]`, in every format. A tangent
outside `[-1, 1]` needs a certificate at its operand, because `tan 177.5 = -66350.7…` is past the least `f16`,
-65504. There every version returns `-inf`, which the contract accepts (`LibmClient.tan_f16_overflow`). It
refutes a `+inf` there and any overflow at 1 (`tan_f16_overflow_sign`, `tan_one_overflow`).

**Which routine a program calls.** compiler_rt exports the names of all eight operations in every
format, and Zig links it into every executable. Without libc its routine serves every call. With
libc, the linker decides for `f32` and `f64`:

| Executable linked by Zig, `f32`/`f64` | 0.14.1 | 0.15.2 | 0.16.0 | 0.17.1 |
|---|---|---|---|---|
| Linux without libc | compiler_rt | compiler_rt | compiler_rt | compiler_rt |
| Linux with glibc | compiler_rt | compiler_rt | compiler_rt | compiler_rt |
| Linux with musl | musl | musl; `@sin`, `@cos`, `@tan`: compiler_rt | compiler_rt | compiler_rt |
| macOS, Debug | libSystem | libSystem | compiler_rt | compiler_rt |

The rows with libc were measured on Debug builds, the only LLVM builds that premise MTH-08 admits. An optimized
aarch64-macos build links libSystem's `sinf` and `exp2f` at 0.16.0 and 0.17.1 too (`nm -m`), and `@sin` next
to `@cos` can call a third routine ([research/F02.md](research/F02.md#more-than-two-implementations)).
Its `@log` on `f64` is libSystem's `log` in all four versions (`nm -m`: `_log` from libSystem). The model
claims no routine: the key of `Float.libm` separates the profiles. The differential test does need
results, and it takes them from the version's compiler_rt on every host. At 0.14.1 compiler_rt's `log` is wrong on a subnormal
`f64` (`log(0x1p-1074)` is `0xc0875427f6acad6f`, exact `0xc0874385446d71c3`), so the `floatops` run of
0.14.1 on macOS has four mismatches (inputs 6903, 6905, 6989 and 6991 of `op64`), and none on x86_64-linux.

`tests/roadmap/libm-contract/native.json` records it: a program that runs compiler_rt's routines
gives bit for bit the results of the program without libc. An object file or library that another
linker puts into a program can bind the platform's routine at every version; no export field
records that.

**Who proves the contract.**

- compiler_rt's routines are Zig code, so their translation can prove it. Nothing does yet: the
  translated code cannot be bound to a program's call (register X01, two build profiles), so the
  hypothesis stays open and has no premise. The native rows refute it for some routines (§Error bounds): the `f64`
  `@log2` and `@log10` of every version at subnormal operands, the `f64` `@log` of 0.14.1 and 0.15.2 there, the `f32`
  `@exp2` of 0.14.1 where the result is subnormal, and the `f80` and `f128` exponentials and logarithms before
  0.17.1, which compute in `f64`.
- The platform's routines have it only by premise [MTH-08](premises.md#mth-08), which
  `--assume-platform-libm` admits per profile and records in the header (`"admission":
  "platform-libm"`, `"platform_libm": "musl"`). The translator rejects the flag for a program without
  libc, for a version and platform where compiler_rt's routine wins in the table above (0.15.2 with
  musl included, because it mixes the two), for an architecture without native rows (they cover
  aarch64-macos, aarch64-linux and x86_64-linux), for a build whose compiler may compute a call itself (`Dialect.libmFolds`) and
  for a program without transcendental calls. `scripts/premises.py` rejects a theorem that assumes
  `PlatformLibm` over any other translation. The premise is about every linked routine (`.linked k`),
  and `LibmMeets.of_linked` turns it into a client's hypothesis, because an admitted build does not
  fold.
- The compiler's results (`.compiler k`) have no premise. A client of an optimized build keeps the
  hypothesis open for them.

`tests/roadmap/libm-contract/native.py` checks the rows of `native.zig` against the contract with its
own multi-precision reference and a declared bound per operation (one unit; `@tan` three). `bounds.py` (§Error bounds)
has more operands: every `f16`, and in the other formats those near the ends of the ranges, the exact results and the steps
of a routine's table.

### Error bounds

Faithful rounding fails for some native tangents, so the error is a contract with a strength:
`LibmBound k op fmt f` (`ZigLean/Float/LibmBound.lean`), for any of the eight operations. A float that a
certificate puts at least `k` units (`FloatFmt.slack`; one unit is `2^(1-p) * |c|` plus the
least subnormal: one to two units in the last place of a normal value) past the exact value is not passed by
the result. `k = 0` is faithful rounding, which `LibmContract` already has for the exponentials and
logarithms (`LibmContract.bound`), and a greater `k` is weaker (`LibmBound.mono`).

The certificates of `sin`, `cos` and `tan` (`ZigLean/Float/TrigEnclosure.lean`) are rational too: `(sin q, cos q)`
lies in the box between two successive Taylor sums from the term on at which they alternate with
decreasing size. A certificate is a box with the claimed property at each of its points. Two boxes at one
operand always share a point (`TrigCert.common`), so no two certificates contradict each other.

| Theorem | Content |
|---|---|
| `LibmBound.exists` | some routine has `LibmContract op fmt` and `LibmBound 0 op fmt` together, for every operation and format (from `LibmMono.exists`) |
| `LibmOp.Near.error` | the bound as a distance: at most `(k + 1) * 2(u * A + η)` from each certified value, `A` a bound of the magnitudes |
| `LibmBound.sin_range`, `LibmBound.cos_range` | a faithful sine or cosine is in `[-1, 1]` |

A client takes `libmImpl.Every .sin (LibmBound 0 .sin .f64)` as a hypothesis beside `LibmMeets`. No premise gives it:
MTH-08 states no error of these three functions.

**A client.** `tests/roadmap/libm-contract/hann.zig` computes the factor of a Hann window, `0.5 * (1 - @cos(2π * (i / n)))`
for `u32` operands. `LibmClient/Hann.lean` proves for every faithful `@cos` and `n ≠ 0` that the result is in `[0, 1]`,
so the window never amplifies a sample, and that it is within `3 (u + η)` of `(1 - cos q) / 2` for the computed angle
`q`. For `i ≤ n` with `n` exact in the format, `q` is within `16 (u + η)` of `τ i / n`, `τ` the float nearest to `2π`.
`fsym` proves `hann32` and `hann64` from it at 0.14.1 to 0.17.1, if every `@cos` that the build uses has
`LibmBound 0`. That is a hypothesis of the theorems. The native rows below support it.

**What the native routines meet.** `bounds.py` runs `bounds.zig` and gives the least `k` that no row refutes
(`bounds.json`). It judges each result by exact arithmetic. All eight operations are run at every `f16`, and `@sin`,
`@cos` and `@tan` at every `f32`. The rest is a sample: for the three the operands nearest to a multiple of `π/2`
and huge ones, for the others the operands named above. A sample can refute a bound and prove none. `–`
means that no `k` up to 8 holds, or that a result breaks the contract in another way (a number where a NaN is due): do not
assume a bound there. For an exponential or a logarithm, 0 means that no result breaks any clause of
`LibmContract`. A line of a table holds for Debug and ReleaseSafe unless it names one.

| Bounds of `@sin` `@cos` `@tan` | `f16` | `f32` | `f64` | `f80` | `f128` |
|---|---|---|---|---|---|
| 0.17.1, 0.16.0: aarch64-linux with gnu, aarch64-linux with musl, aarch64-linux without libc (ReleaseSafe), aarch64-macos, x86_64-linux with gnu, x86_64-linux with musl, x86_64-linux without libc (ReleaseSafe); 0.15.2, 0.14.1: aarch64-linux with gnu, aarch64-linux without libc (ReleaseSafe), x86_64-linux with gnu, x86_64-linux without libc (ReleaseSafe) | 0 0 0 | 0 0 0 | 0 0 0 | – – – | – – – |
| 0.15.2, 0.14.1: aarch64-linux with musl | 0 0 0 | 0 0 0 | 0 0 0 | – – – | 1 1 – |
| 0.15.2, 0.14.1: aarch64-macos | 0 0 0 | 0 0 0 | 0 0 2 | – – – | – – – |
| 0.15.2, 0.14.1: x86_64-linux with musl | 0 0 0 | 0 0 0 | 0 0 0 | 0 0 – | – – – |

| Bounds of `@exp` `@exp2` `@log` `@log2` `@log10` | `f16` | `f32` | `f64` | `f80` | `f128` |
|---|---|---|---|---|---|
| 0.17.1: aarch64-linux with gnu, aarch64-linux without libc (ReleaseSafe), aarch64-macos, x86_64-linux with gnu, x86_64-linux without libc (ReleaseSafe) | 0 0 0 0 0 | 0 0 0 0 0 | 0 0 0 – – | 0 0 0 0 0 | 0 0 0 0 0 |
| 0.17.1: aarch64-linux with musl | 0 0 0 0 0 | 0 0 0 0 0 | 0 0 0 – – | 0 0 0 0 0 | – – – – – |
| 0.17.1: x86_64-linux with musl | 0 0 0 0 0 | 0 0 0 0 0 | 0 0 0 – – | 1 0 0 0 1 | 0 0 0 0 0 |
| 0.16.0: aarch64-linux with gnu, aarch64-linux with musl, aarch64-linux without libc (ReleaseSafe), aarch64-macos, x86_64-linux with gnu, x86_64-linux without libc (ReleaseSafe) | 0 0 0 0 0 | 0 0 0 0 0 | 0 0 0 – – | – – – – – | – – – – – |
| 0.16.0: x86_64-linux with musl | 0 0 0 0 0 | 0 0 0 0 0 | 0 0 0 – – | 1 0 0 0 1 | – – – – – |
| 0.15.2: aarch64-linux with gnu, aarch64-linux without libc (ReleaseSafe), x86_64-linux with gnu, x86_64-linux without libc (ReleaseSafe) | 0 0 0 0 0 | 0 0 0 0 0 | 0 0 – – – | – – – – – | – – – – – |
| 0.15.2, 0.14.1: aarch64-linux with musl, aarch64-macos | 0 0 0 0 0 | 0 0 0 0 0 | 0 0 0 0 0 | – – – – – | – – – – – |
| 0.15.2, 0.14.1: x86_64-linux with musl | 0 0 0 0 0 | 0 0 0 0 0 | 0 0 0 0 0 | 1 0 0 0 1 | – – – – – |
| 0.14.1: aarch64-linux with gnu, aarch64-linux without libc (ReleaseSafe), x86_64-linux with gnu, x86_64-linux without libc (ReleaseSafe) | 0 0 0 0 0 | 0 – 0 0 0 | 0 0 – – – | – – – – – | – – – – – |

- **Joined routine.** LLVM can compute a `@sin` beside a `@cos` by one call (`__sincosf_stret`,
  `__sincos_stret` on macOS). The rows run both forms. The joined results differ from the separate
  ones in optimized aarch64-macos builds of every version, and meet the same bounds.
- **libSystem's `f64` `tan`** (macOS at 0.14.1 and 0.15.2) is up to 3.15 units in the last place off:
  `LibmBound 2`, not 1 (`LibmClient.tan_f64_libSystem`).
- **`f80` and `f128`.** 0.14.1 and 0.15.2 compute in `f64`: a NaN past its range, and inside it a result with 53
  correct bits (`LibmClient.sin_f128_via_f64`). 0.16.0 and 0.17.1 have code for the format, but reduce large operands in `f64`
  ([upstream draft](upstream/compiler-rt-extended-trig-reduction.md)). Only musl's `sinl` and
  `cosl`, linked at 0.14.1 and 0.15.2, meet a bound: 0 for the `f80` of x86_64-linux, 1 for the `f128` of
  aarch64-linux.
- **Exponentials and logarithms in `f16` and `f32`**: no row refutes them, but for the `f32` `@exp2` of 0.14.1's
  compiler_rt, which is 0 where the result is subnormal (`LibmClient.exp2_f32_subnormal`). The `f16` rows are all
  operands, the `f32` ones a sample.
- **`f64` `@log2` and `@log10`** of compiler_rt are up to `10^-6` off, about 5 million units, at subnormal operands in all
  four versions: they mix the high word of the scaled operand with the low word of the unscaled one
  ([upstream draft](upstream/compiler-rt-log-f64-subnormal.md), `LibmClient.log2_f64_subnormal`, `log10_f64_subnormal`). `@log`
  has the error at 0.14.1 and 0.15.2 (`log_f64_subnormal`), at 0.14.1 with a wrong exponent too
  (`log_f64_subnormal_exponent`). The routines that premise MTH-08 covers have none of these errors.
- **`f80` and `f128` exponentials and logarithms** of compiler_rt compute in `f64` up to 0.16.0: `inf` from `e^710` on
  (`LibmClient.exp_via_f64`), and `-inf` instead of a NaN at the least negative operand (`log_f80_via_f64`,
  `log_f128_via_f64`). No row refutes those of 0.17.1. musl's `f128` ones on aarch64 have such errors at every version, 0.17.1
  included (its `@exp2` gives 0 for the subnormal `2^-16446`, `exp2_f128_musl`), and its `f80` `@exp` and `@log10` on x86_64
  are one float off the faithful ones at some operands (`exp_f80_musl`).
- **`f16` `@tan` overflows** at two operands, `±177.5`, with the sign of the exact value, which
  `LibmContract` accepts. All builds give the same result at every finite operand (one digest), and on aarch64-macos
  the results at all 65536 encodings meet the contract's conditions (`native.judge`, all four versions).
- Not run: wasm32, Windows, and an optimized build with other CPU features than the baseline.

`tests/roadmap/libm-contract/LibmClient/Refute.lean` proves the refutations by the kernel from the one recorded
result, so a false contract stays refutable: `@exp` on `f128` computed in `f64` breaks `LibmContract` and
every bound up to `2^100`. An error of one unit in an exponential needs an estimate `(1 + q/n)^n` with a huge `n`; the
kernel bounds it by squarings that round down. For the logarithms to a base there is no such certificate, so the one
unit of musl's `f80` `@log10` is refuted by `bounds.py` alone.

### Monotonicity

`LibmMono op fmt f` (`ZigLean/Float/LibmMono.lean`) says that `f` keeps the order of two finite operands `p ≤ q`
where the exact function is monotone on `[p, q]`: `f` gives results in the same order where it rises
(`LibmOp.Rises`) and in the reverse order where it falls (`LibmOp.Falls`).

- `@exp` and `@exp2` rise everywhere, the logarithms from 0 on.
- `@sin` and `@cos` are monotone where the sign of the derivative is certified at each rational of `[p, q]`.
- `@tan` rises where the cosine is certified to have one sign on all of `[p, q]`. "Not zero at each operand" is not
  enough: `π/2` is not rational, so that holds across a pole too, where no routine is monotone.

It is a third contract. A routine can have `LibmContract` and `LibmBound 0` without it
(`LibmClient.faithful_not_mono`): between two neighbouring floats a faithful routine may take either.

| Theorem | Content |
|---|---|
| `LibmBound.le_of_separated` | two faithful routines, the same or not, already order the results at two operands if a float is certified between the exact values (`LibmOp.Separated`) |
| `LibmBound.mono_iff` | so under `LibmBound 0` the contract is the claim about the pairs without such a float |
| `LibmMono.exists` | some routine has `LibmContract`, `LibmBound 0` and `LibmMono` together, for every operation and format |
| `LibmMono.le_of_le` | with `LibmContract`, a monotone exponential or logarithm orders the results at all operands, infinities included |
| `LibmOp.Rises.sin`, `LibmOp.Rises.tan` | both rise on `[-3/2, 3/2]` |
| `LibmOp.Rises.cos`, `LibmOp.Falls.cos` | the cosine rises on `[-3, 0]` and falls on `[0, 3]` |

The proofs use no real numbers: `ZigLean/Float/TrigMono.lean` compares the limits of the partial sums. `LibmMono.exists`
takes the greatest float at most the exact value.

**What a client can take from it.** The contract orders the results of one routine. Two calls of a program can use
two routines (premise MTH-02), so a client that compares two results takes `LibmBound 0` and
`LibmBound.le_of_separated`, not `LibmMono`. No premise gives `LibmMono`, and none is proposed: a premise about
each routine would not order two calls, and one about each pair of routines would say, at equal operands, that the
routines agree. On aarch64-macos libSystem's `sinf` and its joined `__sincosf_stret` do not (§Error bounds).

**What the native routines meet.** `mono.py` runs `mono.zig`, which compares the results at neighbouring floats
(`mono.json`). For `f16` and `f32` these are all pairs of neighbours on an interval where the operation is
monotone (above `2^25` two `f32` are more than `π` apart, so there is none), and the order is transitive, so no
violation means that the routine of the build has the contract (at an operand in no such pair it asks only for a
number, which `bounds.json` has). For `f64`, `f80` and `f128` they are windows of consecutive floats at the hardest
reductions, the turning points, the steps of a routine's table and at random: a sample, which can refute the
contract and prove none. A row holds for Debug and ReleaseSafe unless it names one.

| Operations with a violation | `f16` | `f32` | `f64` | `f80` | `f128` |
|---|---|---|---|---|---|
| 0.17.1, 0.16.0: aarch64-linux with gnu, aarch64-linux with musl, aarch64-linux without libc (ReleaseSafe), aarch64-macos, x86_64-linux with gnu, x86_64-linux without libc (ReleaseSafe) | none | none | none | `cos` | `cos` |
| 0.17.1, 0.16.0: x86_64-linux with musl | none | none | none | `cos`, `exp` | `cos` |
| 0.15.2, 0.14.1: aarch64-linux with gnu, aarch64-linux with musl, aarch64-linux without libc (ReleaseSafe), aarch64-macos, x86_64-linux with gnu, x86_64-linux without libc (ReleaseSafe) | none | none | none | `sin`, `cos`, `tan` | none |
| 0.15.2, 0.14.1: x86_64-linux with musl | none | none | none | `tan`, `exp` | none |

- **`f16` and `f32`**: every routine of every build run is monotone, the joined ones included.
- **`f128` `@cos`** of compiler_rt (0.16.0, 0.17.1) is `1 + 2^-112` between `2^-113` and `2^-112`, so it is neither
  monotone nor faithful (`LibmClient.cos_f128_not_mono`, `LibmClient.cos_f128_above_one`;
  [upstream draft](upstream/compiler-rt-cos-f128-above-one.md)).
- **`f80` `@cos`** of the same versions gives 1 at `-2^-64` and the float below 1 at the next operand. Both are
  neighbours of the exact value, so no bound refutes them (`LibmClient.cos_f80_not_mono`).
- **`f80` `@exp`** of musl on x86_64 falls between neighbours, at 150 pairs of the sample
  (`LibmClient.exp_f80_musl_not_mono`).
- **`f80` at 0.14.1 and 0.15.2** is computed in `f64`: `@sin`, `@cos` and `@tan` see an operand rounded across a turning point
  or a pole. The `f128` ones compute in `f64` too, but the sample has no violation.
- Not run: wasm32, Windows, and an optimized build with other CPU features than the baseline.

## Numerical bounds

`ZigLean/Float/Error.lean` (and `ErrorRt.lean` for the compiler-rt ports) states error and range bounds
on the model's exact `Rat` values (`Float.toRat?`). With `u = 2^-prec`, `η = 2^(emin − prec)` and the overflow bound `2^emax`
(`FloatFmt.unitRoundoff`, `underflowError`, `overflowBound`; f64: `2^-53`, `2^-1075`, `2^1023`):

| Theorem | Statement |
|---|---|
| `roundRat_error` | `|q| ≤ A < 2^emax`: rounding `q` gives a finite `r` with `|r − q| ≤ u·A + η` |
| `add_error`, `sub_error`, `mul_error`, `div_error` | finite operands (divisor `b ≠ 0`), exact result of magnitude `≤ A < 2^emax`: the result is finite and within `u·A + η` |
| `fma_error` | `@mulAdd` on `f32`/`f64`/`f128` (one rounding): finite operands, `|a·b + c| ≤ A < 2^emax`: finite and within `u·A + η` |
| `fma_error_f16`, `fma_error_f80` | `@mulAdd` on `f16`/`f80`, rounded through `f32`/`f128`: the two rounding errors add, the second relative to `A' = A + u_mid·A + η_mid`. Generated code calls `Float.fmaChk`, which is `pure (Float.fma …)` except on an `f80` invalid encoding or pseudo-denormal (group C: `.unspecified`) |
| `sqrt_error` | finite `a ≥ 0`, any `A ≥ 0` with `a ≤ A²`: finite `r ≥ 0` with `s − r ≤ u·A + η` for `s ≥ 0, s² ≤ a` and `r − s ≤ u·A + η` for `s ≥ 0, a ≤ s²` (`|r − √a| ≤ u·A + η` without irrationals); no overflow condition. About `Float.sqrt`: for `f128` before 0.16.0 the generated code calls `Float.sqrtF128ViaF64` instead (§Per-version differences), which this lemma does not cover |
| `conv_error`, `conv_toRat_of_wider` | `@floatCast` of a value `|a| ≤ A < 2^emax` (target constants) is within `u·A + η`; to a format with at least the precision and range it is exact |
| `mul_abs_le`, `mul_sub_mul_le` | `|a·b| ≤ A·B`; a perturbed product `|a·b − a'·b'| ≤ A·δb + δa·B'` (propagates an earlier rounding error through `*`) |
| `sumLeft_error` | the left fold `((init + t 0) + t 1) + …` (`Float.sumLeft`) with caller-supplied per-step magnitude and error bounds: every partial sum is finite and the result is within the error bound of the exact sum |
| `sumLeft_error_uniform` | closed form for a zero start and terms `|t k| ≤ T`: with `c = T + η`, `ρ = 1 + u`, finite when `n·c·ρⁿ < 2^emax`, magnitude `≤ n·c·ρⁿ`, error `≤ n·(u·n·c·ρⁿ + η)` |
| `sumLeft_isNaN` | one NaN term makes the fold NaN |
| `sub_isNaN_*`, `div_isNaN_*`, `fma_isNaN`, `sqrt_isNaN`, `sqrt_isNaN_of_neg` | NaN propagates through `-`, `/`, `@mulAdd` and `@sqrt`; `@sqrt` of a negative nonzero value is NaN |
| `lt_of_error`, `gt_of_error` | a comparison against a computed value equals the exact comparison when the exact value clears the threshold by more than the error bound |

The rounding-only lemmas (`roundRat_error`, `roundRat_isSome`) are labeled `abstract-spec`, the
lemmas about the operations and comparisons `ieee` (`assurance/float-semantics.json`). The `+`,
`-`, `*`, `/`, `@sqrt` and `@floatCast` lemmas hold for every format, `f80` included: the model
rounds x87 results once to the 64-bit significand, so `f80` uses `u = 2^-64`, `η = 2^-16446`
and `2^16383`. The overflow
bound is conservative: magnitudes below `(2 − 2^-prec)·2^emax` also stay finite. The fold
lemmas follow the evaluation order step by step and never reassociate a float sum. A
precondition that fails can give infinity (overflow) or NaN (`inf − inf`); the theorems do not
hold without it.

### `compiler-rt` mode

With `--float-semantics compiler-rt` (§`--float-semantics`), these operations call the ported
helpers in `ZigLean/Float/CompilerRt.lean`:

| Operation | Helper | Bound |
|---|---|---|
| `@mulAdd` on `f32` (`fmaf`) | `f64` product, `f64` sum, rounded to `f32` | `fmaRt_error_f32` (`compiler-rt@0.14.1,0.15.2,0.16.0`): three roundings, the `f64` errors relative to `|a·b| ≤ B` and `|a·b + c| ≤ A`. Without bounds on the operands, and for 0.17.1 too: the result is a faithful rounding (`fmaRt_faithful_f32`, `fmaRt017_faithful_f32`: no float lies strictly between it and the exact `a·b + c`), so it is `Float.fma`'s or its neighbour |
| `/` on `f128` before 0.16.0 (`__divtf3`, group A) | correctly rounded, a nonzero subnormal quotient flushed to `±0` | `divRt_error_f128` (`compiler-rt@0.14.1,0.15.2`): `div_error`'s bound plus `2^emin` |
| `@mulAdd` on `f16` (`__fmah`) | `fmaf` on the `f32` extensions, then rounded to `f16` | not stated: it would compose `conv_toRat_of_wider`, `fmaRt_error_f32` and `conv_error` |
| `@mulAdd` on `f64`, `f80`, `f128` (`fma`, `__fmax`, `fmaq`) | Dekker's algorithm (`fmaCore`) | out of scope: the real helper, and the port, give NaN for some finite inputs (group B: e.g. f64 `fma(0.25, 0.25, 2^1023)`) and can be an ulp off. A bound needs a precondition that excludes these inputs and a proof of the port itself |
| `*` on `f128` (`__multf3`, group F) | `wideMultiply` without the low-to-high carry | out of scope: the real helper drops the carry, and the port reproduces this. The result can differ from the correctly-rounded product (by one ulp in the example of group F, which Zig 0.16.0 binaries give natively on x86_64-linux, aarch64-linux and aarch64-macos). A bound needs a proof of the port's limb arithmetic |
| `/` on `f128` in 0.16.0 (`divRt016`) | subnormal quotient from a 113-bit quotient that can be one unit low, and a wrapping shift on deep underflow | out of scope: the subnormal path is bit arithmetic without a value-level characterization; the normal range equals `Float.div`, but the port does not expose that split as a lemma |
| f80→f16 `@floatCast` (`__truncxfhf2`, group E) | clears the explicit integer bit before the subnormal conversion | out of scope: the documented counterexample (`2^-15` → `+0`) breaks `conv_error`'s bound |
| `@rem`/`@mod` on `f80` (group G), `@floor`/`@ceil` on `f80` before 0.16.0 (group H) | exact operations with a different pseudo-denormal reading | no rounding error to bound |

In `ieee` mode (the default) all of these operations use the correctly-rounded model and the
lemmas above apply.

### Applications

`Proofs/Floats/Dot.lean` applies them to the translated `dot` (`examples/floats`): for `n`
elements of magnitude at most `B` and `n·c·ρⁿ < 2^1023` (`c = B²(1 + u) + 2η`), `dot_error`
proves that the result is finite, has magnitude at most `n·c·ρⁿ` and is within
`n·(u·n·c·ρⁿ + η) + n·(u·B² + η)` of the exact dot product. `dot_isNaN` proves that a NaN
element gives a NaN result, and `dot_pos_of_gap` proves that the result compares above `+0`
when the exact value exceeds the error bound.

`Proofs/Floats/Fitness.lean` proves the fitness calculation `fitness` (`examples/floats`): from
`+0`, in loop order, `s += w * x - penalty * (d * d)` with `d = x - target`. For `n` elements
with `|xᵢ|, |target| ≤ B`, `|wᵢ| ≤ W`, `|penalty| ≤ P` and the overflow preconditions
`2B < 2^1023`, `D² < 2^1023` and `n·(T + η)·ρⁿ < 2^1023`, `fitness_error` proves that the result
is finite, of magnitude at most `n·(T + η)·ρⁿ` and within `n·(u·n·(T + η)·ρⁿ + η) + n·E` of the
exact `∑ (wᵢ·xᵢ − penalty·(xᵢ − target)²)`. `D`, `T` and `E` are explicit per-term bounds
(`fitD`, `fitTermBound`, `fitTermErr`) that follow the five roundings of a term, including
the propagation of `d`'s error through the square. `fitness_isNaN` proves that a NaN element,
target or penalty gives a NaN result, `fitness_panic` that slices of different lengths panic,
and `fitness_gt_of_gap` that the result compares above a threshold when the exact fitness
exceeds it by more than the error bound.
