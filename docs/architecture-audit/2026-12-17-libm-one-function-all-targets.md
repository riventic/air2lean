# Soundness finding: one opaque libm for every target proves a false cross-target equality

Class: SOUNDNESS. Status: fixed across targets and versions by option 1 (`Zig.LibmImpl`,
`BuildProfile.libmKey`; MTH-02 restated, maintainer decision 2026-12-17);
`libm-targets/check.sh --require-fixed` holds. The [linkage follow-up](#libc-and-build-mode)
separates libc and build modes and rejects unidentifiable dynamic calls.
Found by the T05 lane (native/WASM correspondence) while
stating the float kernels' contract once for every target.

## Finding

The transcendental builtins `@sin @cos @tan @exp @exp2 @log @log2 @log10` translate to
`pure (Zig.Float.libm op x)` (`Air2Lean/Emit.lean`, `.libm`), and `Zig.Float.libm`
(`ZigLean/Float/Libm.lean`) is **one** `opaque` constant for every profile. Premise MTH-02
states it is "an opaque, uninterpreted function". So the translations of one source for two
targets unfold to the same term, and the kernel proves that the two targets compute the same
function.

They do not. The symbol that implements `@sin` is the target's: compiler_rt's port of musl
without libc (x86_64-linux, aarch64-linux, wasm32), libSystem's libm on macOS for `f32`/`f64`
(docs/research/F02.md, "Who provides the symbol"). Even the compiler_rt code is not one
function for every target. The committed T05 records show both.

This is a different finding from [2026-12-08-libm-fold.md](2026-12-08-libm-fold.md). That one is
about one binary computing two functions, through LLVM's constant folding. This one holds in
Debug as well, and it holds with no folding: two binaries of one source, for two targets,
compute two functions. The model identifies them.

## Counterexample

Source: `tests/roadmap/wasm-correspondence/kernels.zig`,
`export fn f64_sin(a: u64) u64 { return @bitCast(@sin(f64of(a))); }`, built `-OReleaseSafe` by
the stock compilers. The committed records `tests/roadmap/wasm-correspondence/records/<V>/` were
observed by `scripts/wasm-correspondence.py record`.

| Zig | operand | x86_64-linux | aarch64-macos | wasm32-freestanding |
|---|---|---|---|---|
| 0.17.1 | `0xfc40f4899a909988` | `0x3fe55a78a9552ffc` | `0x3fe55a78a9552ffd` | `0x3fe55a78a9552ffc` |
| 0.17.1 | `0x500bf15651245feb` | `0x3fe83da9bacc027f` | `0x3fe83da9bacc027e` | `0x3fe83da9bacc027f` |
| 0.14.1 | `0xfc40f4899a909988` | `0x3fe55a78a9552ffd` | (not built) | `0x3fe55a78a9552ffc` |
| 0.14.1 | `0xe3787aa457e8ec4f` | `0x3fc2cd6d28183298` | (not built) | `0x3fc2cd6d28183299` |

0.17.1 and 0.16.0 differ on 4 of the recorded non-NaN `f64_sin` operands between aarch64-macos
and each other target. 0.14.1 differs on 4 between x86_64-linux and wasm32. Both 0.14.1 targets
link compiler_rt's `sin`, so the key of a function is not only "which library". One target also
differs across versions: x86_64-linux 0.14.1 and 0.17.1 differ on 4 operands (first and third
rows), so the key includes the Zig version.

Model: `tests/roadmap/architecture-audit/libm-targets/LibmTargets.lean` holds the 0.17.1
x86_64-linux and aarch64-macos translations (copies of
`WasmCorrespondence/V0_17_1/{X64,A64}/Gen.lean`, `f64of` and `f64_sin`, namespace only) and the
kernel checks

```lean
theorem f64_sin_same (a : BitVec 64) : X64.f64_sin a = A64.f64_sin a := by
  simp [X64.f64_sin, A64.f64_sin, X64.f64of, A64.f64of, zig_run, Zig.call]

theorem f64_sin_not_recorded :
    ¬ (X64.f64_sin 0xfc40f4899a909988 = pure 0x3fe55a78a9552ffc ∧
      A64.f64_sin 0xfc40f4899a909988 = pure 0x3fe55a78a9552ffd)
```

So the model excludes the recorded pair of native results. The file imports only `ZigLean`, and
its only premise token is MTH-02's `libm`.

## Reach

- **Stated in the tree today: none found.** No committed theorem equates a libm result of two
  profiles:
  - The T05 contract (`WasmCorrespondence/Contracts.lean`, `exact_agree`) covers no float
    kernel, and `relation.json` has no claim on a float kernel. The float kernels are related
    only by the checker's tolerance (`ulp`), which is evidence, not a theorem.
  - `Proofs/Floatops` is one target per build (`floatopsTarget`). Its `opSpec t` is
    parameterized by the target, but arms 18–25 (`Float.libm op a`) do not depend on `t`.
  - `PointerWidth` has no float statement.
  - The F02 lane's planned `LibmContract` sits on top of the unchanged opaque
    (docs/research/F02.md).
- **Derivable today:** any two such per-target statements combine into the false equality by
  `rfl`/`simp`. This includes `Proofs/Floatops`'s `op64_spec` on an x86_64 build and on an
  aarch64 build at selector 18, and the T05 contract once it has a float field. A theorem that
  lists both targets' claims (T05's "contract stated once" shape) would state it.
- **Across versions:** the same identification holds between Zig versions of one target, because
  the constant is not versioned either. docs/research/F02.md records that 0.14.1 and 0.15.2
  compute `f80`/`f128` transcendentals through `f64` (`@exp(@as(f128, 1000))` is `inf` on 0.15.2,
  probe `f128_via_f64.zig`), while 0.16.0 has real `f128` `exp` code. For `f64` the T05 records
  show it directly: x86_64-linux 0.14.1 and 0.17.1 differ on 4 `f64_sin` operands (table above).

### Other shared float functions

`Zig.Float.libm` is the only `opaque` in `ZigLean/Float` (`grep -n opaque ZigLean/Float`). Every
other float operation is a defined function, and where targets differ the translator already
selects per profile:

- `@mulAdd`: `fmaChk` (x86_64 libcall) vs `fmaFused` (aarch64), from `Dialect.floatRules`, MTH-04.
- `@sqrt`: `f80`/`f128` through `f64` before 0.16.0 (`sqrtF80ViaF64`, `sqrtF128ViaF64`).
- `f80`: soft float on aarch64; compiler-rt mode by version (MTH-03).

The rest (`+ - * /`, `@sqrt` of `f32`/`f64`) is correctly rounded IEEE on every target. A NaN
result's bits are `.unspecified` (`toBits?`), so no cross-target equality of NaN bits is
derivable. T05's records agree: among the float kernels, apart from `f64_sin`, the only non-NaN
differences between targets are `f64_to_i64` on out-of-range operands (`@intFromFloat` of a NaN
or of `2^63`, which ReleaseSafe does not detect on some targets; the model says `.illegal`).
The integer kernels that depend on the pointer width differ by design and are modelled per
width. Within one profile, the
folding finding (2026-12-08-libm-fold) applies to the compiler-rt helpers as well.

## Options (maintainer decision)

1. **Index the opaque by the profile** (recommended). `Zig.Float.libm` takes a key that the
   translator writes from the module's profile header:
   - the target triple, the CPU and the Zig version, as a `Zig.LibmImpl` value;
   - each generated module names its own: `Zig.Float.libm (impl := …) .sin x`;
   - MTH-02 becomes: "for each profile, `Zig.Float.libm impl` is some function". That is
     strictly fewer assumptions. A cross-profile equality is no longer derivable, and every
     per-target theorem keeps its statement with that target's key in it.
   - Cost: the emitter (`.libm`), `ZigLean/Float/Libm.lean`, the goldens of every float
     fixture, and `Proofs/Floatops`'s `opSpec` (arms 18–25 take the build's key).
   - Within one profile the folding finding still needs its own fix: its option 1, a per-call
     result relation, would take the key as its implementation set. The key is that end state's
     index, so the emitted `libmImpl` declaration and the call sites keep their shape; the
     folding fix changes only what `Zig.Float.libm` is.
   - The key is conservative: it includes the CPU and its features, which may select different
     code (FMA, vector paths) in the same library. Two profiles that in fact share a routine
     then have unrelated functions, which is sound and only forgoes an equality.
2. **Keep one function; forbid cross-profile equalities by a checker** (a claim or theorem that
   names two profiles' libm results fails). The false fact stays provable in the logic and is
   only hidden. It also fails open for a statement that never names `libm`: `f64_sin_same` above
   names only the generated functions.
3. **Make every transcendental result `.unspecified`.** Sound, but it removes every libm
   statement F02 plans.

Recommendation: option 1. It is the general mechanism (the model distinguishes what the targets
distinguish), it changes no per-target statement, and it composes with the folding finding's
option 1.

## MTH-02 text

- Old (docs/premises.md): "`Zig.Float.libm` is an opaque, uninterpreted function. No accuracy
  theorem exists. `implemented_by`/extern linkage supplies executable behavior only, and theorems
  can state results only in terms of the opaque."
- New (option 1): "`Zig.Float.libm impl` is, for each profile key `impl` (target triple, CPU,
  Zig version; written by the translator from the profile header), an opaque, uninterpreted
  function. Functions of different keys are unrelated: no theorem relates the transcendental
  results of two profiles. No accuracy theorem exists. `implemented_by`/extern linkage supplies
  executable behaviour only (the differential test's compiler_rt archive for every key), and
  theorems state results only in terms of the opaque."

## Libc and build mode

Found by the review of the fix (PR #1152). The key covers the Zig version, target triple, ABI, CPU
and features. It does not cover two facts that also select the routine:

- **libc linkage.** The export profile records no `link_libc` fact (`Air2Lean/Check.lean`,
  `checkLongDoubleCall`, says the same for `f128`). Counterexample: one source with
  `export fn f(x: f64) f64 { return @sin(x); }`, exported for x86_64-linux-gnu once with `-lc`
  and once without. The first binary calls glibc's `sin`, the second compiler_rt's. The two
  profiles are equal, so both translations name one `libmImpl`, and MTH-02 asserts that both
  binaries compute one function. macOS always links libSystem, so it is not affected.
- **Build mode.** A ReleaseSafe build folds a call on a constant with the compile host's libm and
  a Debug build does not ([2026-12-08-libm-fold.md](2026-12-08-libm-fold.md)); the two builds of
  one target share a key.

Option B (maintainer decision 2026-12-17) separates builds by libc linkage and build mode.
The key also includes backend and static or dynamic linkage. A transcendental call needs
both linkage facts. The checker rejects mixed profiles even if the first function has no
such call and omits the linkage fields. `tests/roadmap/profiles/test_cli.py` compares the
emitted keys and checks these rejections.

This separation cannot distinguish the host's constant folding from runtime execution
within one binary. A dynamic library can also change after a binary was built. For
example, an update can replace the routine behind the same `sin` symbol even though
the binary and AIR are identical. The translator rejects dynamic linkage for all
eight operations. A static object model carries no claim about what library the final
executable loads. On Darwin, `link_mode = static` on an object does not identify
libSystem. Native agreement would need independent evidence of the final binding.

## Check

`tests/roadmap/architecture-audit/libm-targets/check.sh`: `LibmTargets.lean` elaborates while
the finding is open (`vulnerable`). A fix re-takes the copies from the fixed translation; the two
`f64_sin` then name different keys, and the check reports `fixed` only when `f64_sin_same` is
the file's one error (any other failure exits 2). `f64_sin_same_of_impl` proves the same equality from
`X64.libmImpl = A64.libmImpl`, so nothing but the key separates the two.
