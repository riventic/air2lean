# Target and build profiles

The current runtime models a little-endian ABI with 64-bit pointers, or 32-bit pointers
for wasm32 ([generated-code.md](generated-code.md#pointer-width)), and a big-endian ABI with
64-bit pointers for the qualified s390x-linux and mips64-linux profiles ([§Byte order](#byte-order-big-endian)). Profile metadata
makes the source assumptions visible; it does not prove correspondence with a
shipping executable. Existing type, pointer, layout, and unsupported-instruction
checks still apply. Schema 12 retains the existing Linux x86_64 reference and macOS aarch64
model workflows, admits aarch64-linux-gnu (Zig 0.14.1 to 0.16.0, [§aarch64](#aarch64-abi-profiles-t04)),
and admits wasm32-freestanding and wasm32-wasi with the 32-bit pointer
model and s390x-linux and mips64-linux with the big-endian model. These are
accepted model ABI scopes with per-type layout checks, not hardware or binary
qualification claims.

New exporter output uses **schema 12**. The function's owning module supplies its
target, CPU/features, optimization mode and error-tracing setting. The compiler
configuration supplies the backend, and the compiler supplies its Zig version and
error-set width. The dump is analyzed AIR, before backend code generation.
`float_mode: "per-instruction"` means strict/optimized operation tags carry the
float choice; optimized tags are translated under premise MTH-09
([research/F03.md](research/F03.md)). It does not claim
that the entire source function used one float mode.

Every schema-12 function has a mandatory `profile` object:

| Field | Accepted value or meaning |
| --- | --- |
| `name` | The model profile of the byte order: `"abi64-le-v1"` for a little-endian target (also a 32-bit one), `"abi64-be-v1"` for a big-endian one; the exporter writes it and a name that differs from `endian`'s is rejected |
| `target_triple` | Zig's `arch-os-abi` triple; currently restricted to `x86_64-linux-<abi>`, `aarch64-macos-<abi>`, `aarch64-linux-gnu` (Zig 0.14.1, 0.15.2 and 0.16.0 only), `s390x-linux-<abi>`, `mips64-linux-<abi>`, `wasm32-freestanding-<abi>` and `wasm32-wasi-<abi>` (OS and ABI version suffixes are retained) |
| `pointer_bits` | `64` for x86_64/aarch64/s390x/mips64, `32` for wasm32; any other width, or a width that differs from the triple's, is rejected |
| `endian` | The triple's byte order: `"little"` for x86_64/aarch64/wasm32, `"big"` for s390x/mips64; any other value or a mismatch is rejected |
| `abi` | Target ABI tag; must equal the triple's ABI component before a version suffix |
| `zig_version` | Must equal the file's top-level `zig_version`; normal supported-version checks still apply |
| `backend` | Actual configured compiler backend, such as `stage2_llvm`; recorded for provenance |
| `cpu` | Resolved CPU model name |
| `features` | Enabled CPU feature names, emitted in sorted order; empty/duplicate names are rejected |
| `build_mode` | `Debug`, `ReleaseSafe`, `ReleaseFast`, or `ReleaseSmall`; recording a mode does not qualify it ([build-modes.md](build-modes.md)) |
| `float_mode` | `"per-instruction"` |
| `error_set_bits` | `1`–`32` (the error integer that `--error-limit` selects); `0` and wider values are rejected. Every error-set layout must match it. Widths 1–32 are compared with native observations: [§Error-code width](#error-code-width---error-limit) |
| `error_layout` | `"type-table"`; each exported type's ABI size/alignment remains checked against the model |
| `error_tracing` | Boolean from the owning module |
| `link_libc` | Boolean: the compilation links libc (`-lc`), which decides whether a libm call or soft-float routine binds to libc or compiler_rt. Additive: an export from an exporter before it omits the field (the parsed profile holds `none`), and every rule that needs the fact rejects such an export. Not part of the generated header |
| `link_mode` | `static` or `dynamic` for the exported artifact. Like `link_libc`, this field participates in program consistency checks and exact model bindings. Both are required for transcendental calls. Dynamic linkage lacks runtime identity and is rejected for those calls. A static object's model key does not identify a subsequently linked library. |
| `export_stage` | `"analyzed-air"`; a shipping-binary correspondence claim is rejected |

Unknown profile fields are rejected. A schema-12 file with absent, null, malformed
or contradictory required metadata fails before emission. A supplied top-level
`target_endian` must equal `profile.endian`; outside a schema-12 profile it must be little endian. Supported schemas are explicitly
**1–12**; schema 0 and future schemas fail closed. Schema 1–11 cannot carry a
schema-12 profile object.

Old schema 1–11 exports select **`legacy-abi64-le`**. This is the existing reference
model assumption, not recovered target/build information. Target triple, ABI,
backend, CPU, build mode, float mode and export stage are reported as `unverified`;
error tracing is reported as `null`. The model still assumes 64-bit pointers,
little-endian bytes and 16-bit error codes. Explicit big-endian metadata is
rejected even for legacy exports. Because nothing checks the target, legacy AIR is
denied by default: the translator (and `--diagnostics-json`) accepts it only with an
explicit `--profile legacy-abi64-le`. No committed golden or fixture export is schema 11; the path
serves `tests/roadmap/profiles/legacy.json` and the schema-11 AIR that test suites build in memory,
and `scripts/project.py` passes the flag for a legacy manifest profile.

Schema-12 profiles are admitted only for a qualified build mode and backend
([build-modes.md](build-modes.md): `ReleaseSafe` with `stage2_llvm`; `ReleaseSafe` with
`stage2_x86_64` at Zig 0.15.2, 0.16.0 and 0.17.1 on x86_64-linux-gnu at `-mcpu=baseline`,
`BuildProfile.qualifiedBuilds`). Other profiles need
`--allow-unqualified-build-mode`, which the generated header records as
`"admission": "unqualified-build-mode"`. The opt-in admits only a backend that Zig names
(`Target.zigBackends`); every backend-specific lowering is a selector of `Dialect` that matches
on the backend (`Dialect.backendKind`), and an operation whose selector has no lowering for the
profile's backend is rejected, never given the LLVM meaning
([2026-12-17-backend-optin-llvm-semantics.md](architecture-audit/2026-12-17-backend-optin-llvm-semantics.md)).

One translation must use identical profiles, including schema, Zig version,
CPU/features (including their array order), build mode and error tracing. Legacy
and schema-12 files cannot be mixed. A mismatch or any checked-program failure
leaves an existing output file untouched. This policy complements structural,
reference, layout, global and call checks; profile agreement alone establishes
none of those invariants.

The optional flag asserts the expected input profile:

```sh
air2lean AIR_DIR -o Gen.lean --namespace My.Program --profile abi64-le-v1
```

`--profile abi64-be-v1` selects the big-endian model profile; little-endian and big-endian
inputs cannot be mixed in one translation.

`--float-semantics ieee|compiler-rt` selects the numerical model as before, with
`ieee` the default. The output records the selected choice explicitly. `ieee`
concerns the project's IEEE operation model; `compiler-rt` concerns the modeled
version-specific compiler-rt operations described in [floats.md](floats.md).
Neither choice qualifies a backend, CPU, optimization setting or shipping binary.
Abstract numerical specifications must identify their additional contracts.

The CLI writes a one-line JSON record before the generated Lean source:

```text
-- air2lean-profile: {"profile":{...},"float_semantics":"ieee","correspondence":"model"}
```

The normalized report profile includes `schema`, which belongs at the top level
of raw AIR, rather than inside the exporter's raw `profile` object. This marker
lets proof/report tooling retain the target assumptions with the generated model.
A theorem about generated functions concerns the semantics named in this marker;
changing the profile or float selection requires regenerating and checking its
proofs. Historical committed outputs lacking a marker should be classified as
legacy/unverified, rather than treated as schema-12 evidence.

## Error-code width (`--error-limit`)

Zig 0.16 stores an error as `u<errorSetBits>`, where `Zcu.errorSetBits` is
`log2(limit) + 1` for `--error-limit limit` and `0` for `--error-limit 0`. The default
limit is `maxInt(u16) - 1`, giving 16 bits. The size and alignment are the target's integer
rules (`intByteSize`/`intAlignment`): 1, 2 or 4 bytes for 1–8, 9–16 and 17–32 bits on
the modelled x86_64 and aarch64 targets. The exporter records the width as
`error_set_bits`. A compilation that names more errors than the limit fails to compile.

The error model is parameterized by this width (`ZigLean/Mem/ErrWidth.lean`). Stored errors
keep their symbolic name in each code byte (`Byte.errFrag`), never a compiler ordinal. The
translator reads the width from the profile. Each error set, optional error set and error union
layout must equal the width's code layout and union rule. A declared domain with more
names than the width's `2^bits - 1` nonzero codes is rejected. At 16 bits the generated
source keeps the original 2-byte operations, so existing translations are byte-identical.
Other widths emit the `…W bits` operations. `ZigLean/Mem/ErrWidthLemmas.lean` proves that
the 16-bit instances are the original definitions (`errorEncW_sixteen`,
`errorUnionWithW_sixteen`, `errOfBytesW_sixteen`, …).

`ZigLean/Mem/ErrWidthLemmas.lean` is proof-only and is not part of the `ZigLean` umbrella.
For every width from 1 to 32 bits it proves the following:

* `E`, `?E`, `FiniteErrorW` and finite `E!T` values read back after a store
  (`errorEncW_store_load`, `optionalErrorEncW_store_load`, `errorUnionEncW_store_load`).
  Foreign names and the zero code never reload as a member.
* A stored code defines its `ceil(bits / 8)` value bytes (`errValueSize`). The fourth byte of a
  4-byte code of 17–24 bits is padding: it is undefined, as natively, and a load does not read it
  (`errBytesW_padding`, `errOfBytesW_extract_value`).
* Error-union wrap/unwrap is lawful (`errorUnionWithW_lawful`). The code slice read by
  pointer-form `try`/`is_err_ptr` is the code of the stored value (`errorUnionWithW_code`).
* `@errorFromInt (@intFromError e) = e` and its converse hold for any compilation numbering
  that fits the width (`ErrorTable`). The integer code also survives a `u<bits>`
  store/load (`intFromErrorW_store_load`), and `@errorCast` round trips through a superset.
* Out-of-range codes raise an explicit error: code 0 or an unused code is a panic, and a value
  that does not fit a narrower width is an `@intCast` overflow, never a truncated code
  (`errorCodeOfNat_out_of_range`). A numbering larger than the width is rejected
  (`ErrorTable.check_capacity`). `errorLimitBits` is the least width that holds the limit.

Integer/error casts (`@intFromError`, `@errorFromInt` and its `errors_len` check) translate
over the compilation's numbering, which the patched compiler writes after analysis
(`error-table.air2lean`, [air-json.md §Error table](air-json.md#error-table)): `errorTable` in
the generated source, `Zig.intFromErrorIn`/`Zig.errorFromIntIn` (`ZigLean/Mem/ErrWidth.lean`;
`intFromErrorIn_spec`, `errorFromIntIn_valid` in `ErrWidthLemmas`). Without it they are
rejected, never guessed. The unchecked `error_from_int` of an invalid code is illegal behaviour;
a safe build checks the code first (code 0 or above the error count: the `invalid error code`
panic). With the numbering, `@errorName` finds a name by the error's code, as the compiler's
name table does. `@errorName` is rejected for Zig 0.14.1, whose name-table lookup reads out of
bounds for a code of at least `2^(bits-1)`
([upstream note](upstream/zig-0.14.1-error-name-sign-extension.md)), unless the numbering shows
every code below that bit. `tests/roadmap/lang-long-tail` (`error_ints`, `error_ints_w8`)
exports the compilation of its native probe at 16 and 8 bits: codes, names and the round trip
equal the native program on 0.14.1–0.17.1 (8 bits: 0.15.2–0.17.1; 0.14.1 is rejected there,
its codes reach the sign bit), with proofs for every code and every numbered error.

| Configuration | `error_set_bits` | Status |
| --- | --- | --- |
| Default `--error-limit` (65534) | 16 | Qualified. Native/model observations come from the finite error-storage gate ([error-storage](../tests/roadmap/error-storage/README.md)), plus the width proofs and the hand-written fixtures |
| `--error-limit` 1–255, 256–65535 (non-default), 65536–2³²−1 | 1–8, 9–16, 17–32 | Accepted by the translator, the project workflow (`scripts/project.py`) and the ABI probe (`scripts/abi-probe.py`: the `anyerror` and `anyerror!u8` layouts at 8 and 32 bits, observed natively on x86_64-linux-gnu and aarch64-macos-none with 0.16.0 and 0.17.1). The width proofs cover them, and hand-written fixtures at 8, 10 and 17 bits are translated, elaborated and executed. Compiler exports at 2, 8, 10, 17 and 32 bits from 0.14.1–0.17.1 are executed; `error_ints_w8` compares an 8-bit compilation with its native program. Stock-compiler observations on aarch64-macos match the model at 1–32 bits for 0.15.2–0.17.1, and at 4–32 bits for 0.14.1, where narrower widths cannot be observed ([error-width](../tests/roadmap/error-width/README.md)). 0.17.1's LLVM backend writes a `?E` (and an `E!void`) code sign-extended into its padding bits where the width does not fill its integer (2–7, 9–15, 17–31 bits), while it zero-extends an `E` and loads it with `trunc nuw`, so an `E` read from a stored `?E` can be poison: the translator rejects a `?E` or `E!void` in memory at those widths for 0.17.1 with the LLVM backend (`checkErrIntStorage`; [enc-exactness audit](architecture-audit/enc-exactness.md), BUG-3). With a backend other than LLVM, error types are accepted only at 9–16 bits: the self-hosted backends write constant errors as 2 bytes at every width (`checkErrorWidth`; [audit](architecture-audit/2026-12-24-stage2-error-width.md)) |
| `--error-limit 0` | 0 | Rejected (no error storage) |

The project workflow (`scripts/project.py`), golden receipts (`scripts/normalize-generated.py`)
and ABI probes (`scripts/abi-probe.py`, contracts `tests/roadmap/abi-probes/*-bits8.json` and
`*-bits32.json`) accept every width from 1 to 32 bits.

## Regression checks

After building `air2lean` under the project's serialized compiler guard, run:

```sh
python3 tests/roadmap/profiles/test_cli.py .lake/build/bin/air2lean
lake env lean tests/roadmap/profiles/Profiles.lean
```

The Python driver only invokes the built translator: positive current/legacy
fixtures, mandatory fields, invalid widths/endian/schema/stage, explicit profile
selection, mixed files and preservation of existing output on every rejection.
The Lean driver checks parser/profile selection directly. Exporter builds and
live-export fixture checks must also cover each supported Zig version; this file
does not turn metadata capture into a semantic-preservation theorem.

## Golden comparisons and check receipts

`scripts/check.sh` first translates the actual complete AIR program, so profile,
layout and program checks run before metadata is ignored for comparison. It binds
the generated first-line profile record to every actual AIR file's metadata and
SHA-256 hash. Only that receipt permits the known schema-12/profile to schema-11
comparison transition; older schemas, malformed metadata and observable nested
AIR data remain checked.

Generated comparisons omit only a valid first-line JSON profile marker: committed
translations are canonical bodies, since the record names host kernel and libc
versions. The real header stays in the retained `<example>.Gen.lean` below, and in
the check tree that builds a translation differing from the committed module
([generated-code.md](generated-code.md#check-trees)); the script never writes a
tracked file. In CI, any staged, working-tree or untracked change under `Proofs/` or
`tests/golden/` fails before the export. Version/OS generated goldens still require
the exact generated body to match their selected snapshot.

Each example records its profile, selected float semantics, input hashes, full
generated-source hash and body hash in
`.lake/check-reports/<zig-version>/<example>.json`, alongside the actual
`<example>.Gen.lean`. `AIR2LEAN_CHECK_REPORT_DIR` changes this destination.
`AIR2LEAN_OUT_DIR` additionally copies these receipts and generated artifacts under
`check-reports/<zig-version>/`, separately from the reusable AIR directories.
These are provenance receipts, not semantic-preservation or binary-equivalence
certificates.

Fake-tool integration regressions run without a Zig or Lean compiler:

```sh
python3 tests/roadmap/profiles/test_golden_pipeline.py
bash scripts/review-checks.sh
```

AIR comparison now processes each directory as one batch. The batch loads helpers
and the receipt once, rejects duplicate receipt filenames, and indexes input
hashes by their original filenames. Every actual file still passes its raw-hash
and profile checks before any overlay is replaced. Later golden directories
replace all earlier variants of the same normalized basename. Generic-instance
collisions retain the SHA-1 first-12-digit suffix of the exact pretty JSON plus
its final newline. The existing single-file `normalize-air.py INPUT.json` command
is unchanged; `--output-dir DIRECTORY` selects the batch overlay operation.


## Bounded Linux native ABI observations

`scripts/abi-probe.py` builds and executes the stock Zig 0.16.0 LLVM probe under
`tests/roadmap/abi-probes/`. Its four profile inputs select baseline x86_64-linux-gnu
or aarch64-linux-gnu, each in ReleaseSafe or ReleaseFast. Run on the selected Linux
CPU, or under an explicitly recorded execution emulator; foreign compilation alone
cannot produce a report. The runtime rejects discrepancies in target, endian,
pointer width, backend, CPU/features, mode, error-set width and tracing. Per-mode status:
[build-modes.md](build-modes.md).

Two more profile inputs select baseline `aarch64-macos-none` (CPU `apple_m1`) in
ReleaseSafe and ReleaseFast. They execute only on a Darwin host; the CI `macos` job
observes both ([target-matrix.md](target-matrix.md); per-mode status:
[build-modes.md](build-modes.md)). A macOS report stays outside the
paired Linux `compare` relation.

Contracts for other Zig versions are under `tests/roadmap/abi-probes/<zig>/`: 0.14.1
x86_64-linux-gnu and 0.15.2 aarch64-macos-none, in both modes. They are the Q05 target probes
of those declared paths. Each differs from its 0.16.0 counterpart only in `zig_version`
and, for 0.15.2 on macOS, in the LLVM feature names (`zcm` against 0.16.0's
`zcm_fpr64`/`zcm_gpr64`). The probe prints its compiler's version, so a contract matches only
that version. `compare` pairs only reports of the same Zig version. The probe writes its output
with `std.fmt.bufPrint` and `compat.write`, which lets the same source build on 0.14.1, 0.15.2
and 0.16.0.

```sh
python3 scripts/abi-probe.py observe --zig /absolute/path/to/stock/zig \
  --profile tests/roadmap/abi-probes/x86_64-linux-gnu-ReleaseSafe.json \
  --output x86-safe.json
# On the aarch64 Linux execution environment, run the matching aarch64 profile.
python3 scripts/abi-probe.py compare x86-safe.json arm-safe.json
python3 -B tests/roadmap/abi-probes/test_probe.py
```

The explicit bounded contract records u9/u24/u40/u128 ABI size/alignment, pointer
size/alignment, a packed u32 backing layout, a four-lane u32 vector, bit-packed
`@Vector(4, u9)`, `@Vector(3, u24)`, `@Vector(2, u40)` and `@Vector(5, bool)`, and
offsets in an extern record. Volatile-backed native operations observe u24 wrapping,
packed bit encoding, vector addition, the memory images of a u9 vector before and
after a lane store and of a u24 vector, and a pointer load. Only these listed layouts,
offsets and integer outputs form the exact paired observation relation. Each run
binds probe/compat source bytes, the stock compiler executable, generated binary,
command and source profile. No expected native report is committed: actual outputs
must be collected by the serialized Linux validation workflow.

Imported reports are evidence inputs, not execution attestations. The comparison
checks current source hashes and all expected observations; synthetic Python test
records are strictly parser/contract tests. A successful pair does not prove a
compiler preservation theorem, ABI completeness, synchronization, float ABI or
WASM correspondence. f80/f128 operations and numerical tolerances remain outside
this fragment, and the existing float probe remains a separate reference gate.
ReleaseFast is a separate observation profile, not inferred from ReleaseSafe
([build-modes.md](build-modes.md)).

This tool does not change the translator's accepted target profiles. The native probe
records a bounded candidate for T04/T05/T06.

## aarch64 ABI profiles (T04)

`scripts/aarch64-abi.py` qualifies aarch64-linux-gnu and aarch64-macos-none separately
([aarch64-abi.md](aarch64-abi.md)). Each profile is probed natively for:

- unusual integer widths;
- f80/f128 layout and results, including NaN and subnormal edges;
- `c_longdouble`;
- L09 vector layouts;
- atomic widths, alignment and results, the 128-bit atomic limit, every `@atomicRmw`
  operation, the accepted orderings, `bool`/enum/pointer/float cells, and threaded litmus tests;
- the kernel's futex calls (`FUTEX_WAIT`/`FUTEX_WAKE` on Linux, `__ulock_*` on macOS): return
  codes, the order of the checks, wake limits and key domains, each checked against the outcomes
  of the OS rows by `tests/roadmap/aarch64-abi/Futex.lean` ([aarch64-abi.md](aarch64-abi.md#futex)).

The output must equal that profile's versioned expected file
(`tests/roadmap/aarch64-abi/expected/<zig>/`, Zig 0.17.1, 0.16.0, 0.15.2 and 0.14.1). A wrong host or an unrecorded Zig version
is `excluded`, which exits non-zero and never counts as a match. `tests/roadmap/aarch64-abi/Model.lean`
kernel-checks each profile's layout table against the model and compares the file's float
and atomic results with it. Six declared divergences (eight before Zig 0.16.0, two result and two or three layout rows in 0.17.0: [aarch64-abi.md](aarch64-abi.md#zig-0171)) are reported and
not counted as matches: soft-float f80 unnormal and pseudo-denormal handling, padding-sensitive
`u24`/`u40` cmpxchg, signed `Max` of a negative `i24`/`i40` cell, and (before 0.16.0)
f64-precision `@sqrt` of f80 and f128.

The translator accepts both profiles (`Target.qualified`, `Air2Lean/Air/Dialect.lean`), each with
its own row: pointer width, byte order, `c_longdouble` (aarch64-linux `f128`, aarch64-macos
`f64`; `c_char` is unsigned on aarch64-linux and signed elsewhere, which the AIR's integer
types carry with no profile field: `tests/roadmap/pointer-width/c_char.zig`), float rules (premise MTH-04, [floats.md](floats.md#targets)) and the widest atomic (128
bits). Both fail closed outside the probes: a Zig version without an expected file is a profile
error (`Target.aarch64Probed`), and so are, on aarch64-linux, an ABI other than `gnu`, and on
both a CPU without `fp_armv8` (soft float; `Target.requiredFeatures`). An `f16` `@mulAdd`
follows the profile's `fullfp16` feature, Zig version and build mode (`Dialect.f16MulAdd`,
[aarch64-abi.md](aarch64-abi.md#muladd-and-other-cpus)). The declared divergences are outside the
translation: a noncanonical `f80` operand is `.unspecified` (`softF80Chk`), the pre-0.16.0 `@sqrt`
is the `f64`-precision helper, and `cmpxchg` and `.Max`/`.Min` on a padded width are rejected
(`PADDED_ATOMIC`). A 16-byte `cmpxchg` on a CPU with `outline_atomics` and without `lse` is
rejected (`OUTLINE_ATOMIC`): compiler_rt's `__aarch64_cas16_*` can return a torn pair when the
comparison fails ([aarch64-abi.md](aarch64-abi.md#lowering-of-atomics)). Neither baseline CPU
has `outline_atomics`. A `seq_cst` 16-byte `@atomicLoad` on a CPU with `lse2` (aarch64-macos's
baseline `apple_m1`) is rejected (`SEQ_CST_LOWERING`): it is `ldp; dmb ish`, which is not RCsc.

## Byte order (big endian)

T03 parameterizes the byte order (`Zig.ByteOrder`, `ZigLean/Endian.lean`). A big-endian `uN`
stores the little-endian value bytes in reverse order: most significant byte first, so the
partly used byte of a `uN` with `N % 8 ≠ 0` comes first. Padding up to the ABI size follows the
value bytes at both orders up to Zig 0.16; from 0.17 an integer is stored as its extended ABI
integer, so at big endian the padding comes first (`Zig.intEncExt`; packed types below). Floats,
enums, a slice's length, a packed struct's backing integer, a packed union's backing integer (every
field at its low bits) and a vector's packed lanes are stored as such integers. A vector in memory
is the `n * w`-bit integer of its lanes with lane 0 the most significant
(`Zig.Vec.packedEncOf .big`, `Vec.boolEncOf`): for whole-byte lanes lane 0's bytes come first,
for others (`u9`, `u12`, `bool`) the integer's partly used byte comes first, as the native probe
printed for Zig 0.14.1 to 0.17.1 on s390x and mips64 (all eight identical). A lane pointer
`&v[i]` is a bit-pointer into that integer at bit `(n - 1 - i) * w` (`Zig.laneBitOf`,
`Zig.loadLaneOf`/`storeLaneOf .big`). A `Byte` holds a defined low prefix, so a lane written into
an undefined vector above undefined bits of a byte is lost and the vector reads `.unspecified`
(never a wrong value): an undefined vector filled lane 0 first, as Zig writes a runtime
initializer `.{ a, b }` of non-byte-aligned lanes, is `.unspecified` at big endian (and the last
lane first at little endian). The undetermined bits of a packed value (a
float field's NaN) are undefined bits of the backing integer at its order (`Zig.Packed.encodeOf`).
A packed union at `.big` is the little-endian one with its value bytes reversed
(`Zig.PackedU.leBytes`, `getOf`/`setOf`/`initOf`/`bitsAt`/`maskAt`, `ZigLean/PackedRepr.lean`). A bit-pointer
reads and writes its host integer at the profile's order, with the exporter's bit offset counted
from the least significant bit. Pointer and error-code bytes are symbolic and the same at both
orders. A `@tagName`/`@errorName` result is a slice into a static name block whose bytes are the
same at both orders; stored, its length is a `usize` at the profile's order. No 32-bit
big-endian target is qualified: a profile declaring one (`pointer_bits` 32 on s390x, or a
`mips`/`powerpc` triple) is rejected before translation (`big-endian/test_cli.py`). Each `.little`
definition is the existing model by `rfl`, so little-endian translations and proofs are unchanged; `ZigLean/EndianLemmas.lean` (proof-only) proves the round trips at both
orders.

A big-endian profile is accepted for `s390x-linux-<abi>` and `mips64-linux-<abi>` (MIPS64 n64,
`mips64r2` baseline) with 64-bit pointers and the `stage2_llvm` backend (its bit-pointer host is the `(bits + 7) / 8`-byte integer). Generated code
opens `Zig.BigEndian` and uses `Zig.loadBitsOf .big`/`storeBitsOf .big`/`storeUndefBitsOf .big`
for bit-pointers ([generated-code.md](generated-code.md#byte-order)). Exported sizes and
alignments are still checked against the model, which takes the target's alignment caps
(§Alignment caps below). Outside the qualified big-endian subset, the translator rejects (fails
closed):

| Rejected on a big-endian profile | Reason |
| --- | --- |
| An atomic RMW or `cmpxchg` on a representation of more than 8 bits that does not fill its ABI integer (`u12`, `u24`), and any atomic op on such an enum or packed struct | Natively an op on the whole ABI integer (a `u24` cell is a `u32`), whose result can carry into the padding. Only the load and store of an integer are modelled on the ABI integer (`atomicCell?`) |
| External model bindings | No big-endian qualification of their contracts |
| A `packed union` with a field narrower than the union (Zig 0.14.1 and 0.15.2 allow one; from 0.16 every field has the union's width) | No big-endian evidence for a narrower field |
| A vector of `f80` lanes | No big-endian lane evidence (lanes at a 16-byte stride, the vector aligned to 32 up to 0.16 and to 8 from 0.17, natively) |
| A vector field of a packed struct or union (Zig 0.14.1 and 0.15.2) | Natively lane 0 is the field's high bits, the model's `Zig.Packed` puts it lowest, and 0.15.2 loses the lanes ([architecture-audit/big-endian-packed-vector-field.md](architecture-audit/big-endian-packed-vector-field.md)) |
| An `f80` op other than `@bitCast`, `-x`, `@abs` and a widening `@floatCast` (arithmetic, comparison, narrowing conversion, `@sqrt`, …) | compiler_rt soft float there (`__addxf3`, `__ltxf2`, …), which reads a noncanonical encoding where the reference rules model the x87; premise MTH-04 states that lowering for aarch64 only. Not a big-endian rule: every target whose row states no `f80` lowering rejects it (`Target.f80`, `Dialect.f80Arith`; wasm32 too; [floats.md](floats.md#targets)) |
| `error_set_bits` other than 16 | No big-endian error-width evidence |
| Inline assembly | Unqualified |
| Byte pointers into packed structs (`@fieldParentPtr` to a packed struct is rejected at both orders: [upstream draft](upstream/field-parent-ptr-packed.md)) | The model's byte offset is the little-endian one. No supported Zig version makes one on a big-endian target (0.14.1 to 0.16.0 `Type.packedStructFieldPtrInfo` only for a little-endian one, 0.17.1 never), so this guard rejects no real export |

A packed struct or union whose backing integer has whole padding bytes (`packed struct(u24)` in 4
bytes) is stored value bytes first up to Zig 0.16. From 0.17 it is the extended ABI integer
(`Dialect.packedExt`, `ZigLean/PackedExt.lean`): the padding comes first, zeros where the top value
bit is a determined 0 and undefined where it is not, because the export does not record whether the
backing integer is signed. A load needs that padding, else it is `.unspecified`, and a bit-pointer
reaches its host through the whole ABI integer. The measured images are in
[architecture-audit/big-endian-packed-padding.md](architecture-audit/big-endian-packed-padding.md),
the cases in `padded_packed.zig` (`BigEndian.PaddedPacked.<version>.Proofs`).

Integer atomics are admitted at both orders. The atomic messages of
`ZigLean/Mem/Thread.lean` are the location's memory bytes, read as a little-endian integer, so
`ZigLean/Conc/Endian.lean` conjugates each op by `byteSwap` at `.big`: a load swaps the value, a
store and the `cmpxchg` operands are swapped first, and an RMW applies its op to the swapped old
value (`atomicRmwFnAt`). Generated code calls the `…COf .big` ops; each `…COf .little` op is the
existing one by `rfl`. Pointer atomics keep their symbolic bytes. The std allocator and thread
models read no integer from memory, so they are admitted too. Of the OS rows, the Linux futex
rows take the target's ABI (`Zig.Os.Linux.Abi`, premises OSF-01/OSF-02, maintainer decision of
2026-12-21 on [#1295](https://github.com/riventic/air2lean/pull/1295#issuecomment-7918201403)):
the kernel compares the 32-bit word by value, read in the target's byte order, so WAIT compares
the word's message with `order.swapBits val`, and it reads a `timespec` at that order; MIPS
numbers `ETIMEDOUT` 145 (`errnos := .mips`); and s390x's `access_ok` admits a high address, so
the rows refuse one there (`kernelHigh := false`) where x86_64, aarch64 and mips64 return
`-EFAULT`. WAKE reads no memory. The translator writes the ABI for each big-endian target
(`Dialect.linuxAbiArg?`; x86_64 and aarch64 keep the default). So `Thread.Futex.wait` and
`timedWait` (0.14.1, 0.15.2), translated down to `futex_4arg`/`futex_wait`, translate on s390x
and mips64 (`test_cli.py`, `concurrency.sh`). The other OS rows are models of little-endian
targets (a clock writes its `timespec` as little-endian stores), so a call of one of them on a
big-endian target is rejected (`checkOsCall`: "has no OS model for a big-endian target").

The translation is admitted; a concurrency theorem about it is not. s390x-linux and mips64-linux
have no memory-model qualification (premise [ORD-06](premises.md#ord-06), `memory_model.unqualified`
in `assurance/premises.json`), so `scripts/premises.py` fails a theorem and `scripts/claims.py`
rejects a goal that carries ORD-06 over a big-endian translation
([architecture-audit/memory-model-target-binding.md](architecture-audit/memory-model-target-binding.md)).
The evidence below is about the byte order of the atomic model, not the hardware's memory
ordering.

Evidence: `tests/roadmap/big-endian` exports one source with the patched Zig 0.17.1, 0.16.0,
0.15.2 and 0.14.1 for s390x-linux, mips64-linux and x86_64-linux (the AIR of one version differs
only in the profile), keeps the translations, proves byte-level facts of the s390x and x86_64 ones
of every version (written for 0.17.1 and for 0.16.0, whose memory-reinterpreting `@bitCast` the
older versions share), and compares the model of each with the native program of that version run on
s390x-linux-musl (under qemu emulation), mips64-linux-muslabi64 (qemu) and x86_64-linux-musl. On
0.17.1 the `@bitCast`s to and from bytes give the same bytes on both byte orders (logical bit
order, [bitcast-semantics.md](bitcast-semantics.md)); memory views keep the target's order.
`packed_bits.zig` (packed unions, packed structs with a float or packed-union field), exported by
the same versions for the same targets, has kernel-evaluated facts on each translation
(`BigEndian.PackedBits.<version>.Proofs`) and an endian-aware native test on each target;
so has `vector_lanes.zig` (vectors of `u9`, `i9`, `u12`, `u4`, `u1`, `u24`, `bool` and `u16` lanes
stored whole and accessed through lane pointers, `BigEndian.VectorLanes.<version>.Proofs`); so has `agg_bytes.zig` (the
bytes of a `?u32`, a `?u64`, a `union(enum)`, an auto-layout struct and an optional of it, read
through a pointer cast, stored field by field and as whole values copied by value, and an
optional, a union and the struct loaded whole from stored bytes: `BigEndian.AggBytes.<version>.Proofs`;
a payload's bytes take the profile's order at the exported offsets (each field of the struct
`{ a: u8, b: u32, c: u16 }` at its raw offset: `b` at 0, `c` at 4, `a` at 6), a flag byte is its
own integer; a `u1` tag's byte is the tag from Zig 0.17, which stores it extended, and
`.unspecified` in the model up to 0.16, whose padding bits are undefined (natively it reads the
tag: an over-approximation), each stated in that version's `BigEndian.AggBytes.<version>.Expected`); so has `wide_align.zig` (§Alignment caps), exported by all four versions.
An error union's bytes are rejected on every profile (its error code is symbolic storage:
`reject.zig` `errorUnionByte`).

### Alignment caps

A target may align a type below the reference model's natural alignment. The model takes that
cap as the second parameter of the one encoding (`Zig.capAlign`, `Zig.intAlignAt`,
`Zig.intSizeAt`, `ZigLean/Endian.lean`; `none` is the reference model by `rfl`): `Zig.intEncOf o n
c`, `Zig.intEncExt o s n c`, `Zig.floatEncOf o fmt c`, `Zig.Vec.packedEncOf … c` and
`Zig.Packed.encodeOf o v c`. An integer's ABI size is its byte count rounded up to the capped
alignment, so the cap moves the size of an integer wider than 128 bits too. The caps are facts of
the target row and the Zig version (`Target.intAlign8`, `longDoubleAlign`, `floatAlign8`,
`vecAlign8`, `Air2Lean/Air/Dialect.lean`); `normalize` records each type's in `Layout.alignCap`,
the layout check (`modelLayout`) computes the model's size and alignment under it and compares
them with the exporter's (a mismatch is rejected), and the generated code binds the capped
encoding where the cap changes it (`emitStorageEnc`). The native layouts, printed by every
supported version:

| Target | Integers above 64 bits (packed backing integers, enum tags) | `f128`, `c_longdouble` | `f80` | Vectors of 16 bytes or more |
| --- | --- | --- | --- | --- |
| x86_64-linux | 16 | 16 | 16 | their size (LLVM backend) |
| aarch64-linux | 16 | 16 | 8 from Zig 0.17 (16 up to 0.16) | their size |
| aarch64-macos | 16 | `f128` 8 from Zig 0.17 (16 up to 0.16); `c_longdouble` is `f64` | 8 from Zig 0.17 (16 up to 0.16) | their size |
| s390x-linux | 8 (`u136`: 24 bytes; x86_64: 32) | 8 | rejected at big endian | 8 from Zig 0.17 (the size up to 0.16; Zig's rule, whatever the `-mcpu`) |
| mips64-linux | 8 at Zig 0.14.1, 16 from 0.15 | 16 | rejected at big endian | their size |

The aarch64 float caps are checked by `tests/roadmap/aarch64-abi` (`Model.lean`'s per-version
tables under `Dialect.floatAlignCap`, the whole images of `image.zig`, and `test_float_align.py`
on real exports; [aarch64-abi.md](aarch64-abi.md#zig-0171)).

`wide_align.zig` (a `u128`'s, an `i128`'s, a `u136`'s and an `f128`'s bytes in memory, a
`c_longdouble` through memory, an `auto` struct and an `extern` struct whose field offset the cap
moves, an array of `u136`, `?u128`, `E!u128`, a tagged union of `u136`, a packed struct backed by
`u136`, an `enum(u128)`, 16- and 32-byte vectors and a vector field) is exported by Zig 0.17.1,
0.16.0, 0.15.2 and 0.14.1 for s390x, mips64 and x86_64; its translations are kernel-evaluated on
each (`BigEndian.WideAlign.<version>.Proofs`) and its native test passes with each stock compiler
on each target. The checker's padding and lane-stride rules take the same capped size (`Check.lean`'s
`fillsAbiSize`, the size `modelLayout` gives the type): whether an integer has padding bits
(`storesPaddedInt`, the padded-atomic rule), whether a 16-byte atomic cell calls the outline
helper, and whether a vector's lanes are byte-strided (`byteStridedLane`). Where integers align
to 8 a `u192` fills its 24 bytes, so a Zig ≤0.16 `@bitCast` between `[2]u192` and
`@Vector(2, u192)` reinterprets memory there (`wide_align.zig` `u192Lanes`, exported where
`@sizeOf(u192)` is 24: s390x, mips64 at 0.14.1); where it takes 32 the two have different bit
sizes.
`f80.zig` does for `f80` in memory what `wide_align.zig` does for the caps: where `long double` is not `f80`,
Zig up to 0.16 stores it as a `u80` (10 value bytes at the target's order, aligned as integers:
8 on s390x and on mips64 at 0.14.1, else 16), and 0.17 as the 64-bit mantissa word then the 16-bit
sign and exponent word, each at the target's order, aligned to 8 on both (`Target.floatAlign8`,
`Dialect.f80Words`, `Zig.floatEncOf`'s words; stock-compiler probes in Debug and ReleaseSafe).
Its byte facts are kernel-evaluated per version against that version's expected bytes
(`BigEndian.F80.<version>.Expected`, written per version; the proofs are one statement), and the
model's lines of `f80_native.zig` equal the native output on each target and version
(`observed/f80-<version>-<arch>-linux.txt`). Zig 0.17 writes the 6 padding bytes as zeros; the
model leaves them undefined, an over-approximation (a read of them is `.unspecified`).
`concurrency.sh` does the same for atomics, threads and the
allocator model, exported with Zig 0.17.1, 0.15.2 and 0.14.1, and for the futex cases
(`Thread.Futex.wait` and `timedWait`, 0.15.2 and 0.14.1) on every target, under 24 scheduler
oracles per case. These
are bounded observations for those targets, backend and mode; they are not a binary
correspondence claim.
