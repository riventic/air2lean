# air2lean Zig patch

Adds an AIR-JSON exporter to the Zig compiler: one `<fqn>.json` per function,
schema in `docs/air-json.md`, for the Lean 4 translator to read.

## What it does
- `air-json/json.zig` → `src/Air/json.zig`: walks AIR, writes one JSON file per
  function. One source for every supported version: its `Compat` section holds
  the version differences (comptime branches on `builtin.zig_version`).
- `<version>/hook.patch`: the one-line call in `src/Zcu/PerThread.zig`, after the
  function body is analysed, and one `src/Sema.zig` change: with runtime safety off, `zirForLen`
  still compares the `for` operand lengths, `zirMemcpy` the two lengths of a
  `@memcpy`/`@memmove`, and `analyzeSlice` a comptime-length slicing's end, sentinel and C
  pointer, and each lowers a failure to `if (!ok) unreachable` (`air2leanUncheckedIb`), since
  that illegal behaviour otherwise leaves no trace in the AIR. The exporter then writes
  `"unchecked_ib": ["for_len", "copy_len", "slice_end", "slice_sentinel", "slice_nonnull"]`
  (`docs/air-json.md`). This is the
  only change to what the compiler analyses: a backend may take the `unreachable` as an assumption,
  which the illegal behaviour already permits. The only per-version file of the exporter.
- `<version>/TAGS.md`: that version's AIR differences from the other versions.

After analysis the exporter writes two tables beside the function files, each only when the
compilation needs it: `error-table.air2lean` (the error numbering, for a compilation that
converts between errors and integers) and, on Zig 0.17.1, `export-table.air2lean` (every
linker symbol the compilation defines, for a compilation that defines one with `@export`: its
name, linkage and exporting function). The translator binds an extern call to a symbol that
`@export` defines through the second (`docs/air-json.md` §Export table).

New dumps include `target_endian` (`little` or `big`) in schema 11. The translator rejects
explicitly non-little-endian dumps; older dumps without this optional field assume little
endian. Memory layout checks also enforce the model's 64-bit ABI.

A pointer to one vector lane (`&v[i]`) exports `vector_index`; its `host_size` is then the
vector length. Zig 0.17.0 makes every such pointer a lane pointer (earlier versions only for
lanes that are not whole power-of-two bytes), so a reader must not take it as a bit-pointer.

Zig 0.16.0 and 0.17.1 byte sentinel pointer types (an 8-bit integer item, `u8` or `i8`/`c_char`)
additionally export `sentinel_byte` as decimal text (the two's-complement byte), read
from the exact comptime sentinel in the result pointer type. `allocSentinel(u8, n, s)`
requires this field; sentinel presence alone cannot supply the stored byte. Initial
source/native qualification is restricted to Zig 0.16.0 (0.17.1 exports the field but is not
qualified yet). Existing 0.14.1/0.15.2 exports retain their prior sentinel-presence metadata.

Every version's array types with an integer, float, `bool`, enum, error-set or `null` sentinel
(`[N:s]T`) export `sentinel_value`, the constant `s` as a `Ref`: the item after the `N` items,
which `aggregate_init` and an array `splat` do not pass. A pointer sentinel has none.

## Env vars
- `ZIG_AIR_JSON_DIR` — output directory. Unset disables the exporter.
- `ZIG_AIR_JSON_FILTER=<prefix>` — dump only functions whose fqn starts with it.

## Recommended flags
`-OReleaseSafe -fno-error-tracing -fno-emit-bin` — keeps safety checks in AIR,
drops error-return-trace noise, skips linking a binary.

## Build
    ./build.sh <version> [prefix]

Downloads the pinned tarball (sha256-checked), copies `air-json/json.zig` in,
applies `<version>/hook.patch`, builds with
`-Denable-llvm=false -Ddebug-extensions=true`, installs `lib/` into the prefix
(no `-Dno-lib`) so the built `zig` needs no `--zig-lib-dir`. Needs a host `zig`
of the same version on `PATH`: `Compat` selects its branch by that version. `AIR2LEAN_OPTIMIZE` / `AIR2LEAN_CACHE` override
the optimize mode and download cache dir.
Concurrent builds download into separate temporary files and publish only verified tarballs.
An invalid existing cache entry is reported with its path; remove it before retrying.

### With or without LLVM

| | Default | `AIR2LEAN_LLVM=1` |
|---|---|---|
| What the compiler can do | write AIR only (`build-obj -fno-emit-bin`) | everything a stock zig can do, plus AIR |
| Lock | yes: `lock.sh` puts a wrapper in `bin/zig` that refuses every other command; the compiler is `bin/zig-unlocked` | no |
| Needs | a host `zig` | also cmake, and LLVM, Clang and LLD of the version in `versions.toml` (`llvm`: 19 for 0.14.1, 20 for 0.15.2, 21 for 0.16.0, 22 for 0.17.1) |
| Build | `zig build` | `cmake` configures only (writes `build/config.h`), then `zig build -Denable-llvm -Dconfig_h=…` |

`AIR2LEAN_LLVM_PREFIX` gives the LLVM, Clang and LLD install prefixes (`;`-separated); the default is Homebrew's `llvm@<N>` and `lld@<N>`. CI uses the default: the checks only write AIR.

The bootstrap defaults to stripped `Debug` and one build job (`-j1`) to reduce peak memory.
It also sets `-Dno-langref=true` on all supported versions, omitting the generated
`doc/langref.html` and its example-compilation dependencies from installation. The compiler
and its standard library are still installed; `-Dno-lib` is not used. `-j1` alone does not
prevent documentation tools from launching child compilers.
Set `AIR2LEAN_OPTIMIZE=ReleaseFast` for a faster compiler when bootstrap memory allows it.
The exporter flags and LLVM selection stay the same in either mode.
Zig's `build.zig` declares a memory ceiling for compiling the compiler (0.15.2: 7.8 GB, 0.16.0:
8 GB). The build refuses to start that step on a machine with less memory. On such a machine,
set `AIR2LEAN_ZIG_MAXRSS=<bytes>` to pass `--maxrss`, as the CI `macos` job does on its 7 GiB runner.

Builds install into an adjacent temporary directory and apply the AIR-only lock before
publishing the prefix. A failed build leaves the previous compiler available. Writers to the
same prefix fail promptly while another build owns its lock; different prefixes share the
verified download cache. On successful replacement, the script reports and retains the old
installation as `.PREFIX.air2lean-previous.*`, so any extra files remain recoverable.
An interrupted publication restores the previous prefix if the replacement was not installed.

Why the lock: without LLVM, the compiler makes native code with Zig's own backends. On aarch64-macos that backend crashes at once (SIGBUS), also for a hello world, and each crash made macOS's crash reporter use tens of GB of memory. Build and run programs (for example `tests/diff/gen_inputs.zig`) with a stock `zig`.

The lock rejects response-file arguments (`@file`) and every explicit `-femit-bin` override.
For allowed compilation commands it inserts `-fno-emit-bin` immediately after the command,
where Zig parses it as an option even when another flag-looking argument is an option value.

## Porting to a new Zig version
See PLAN.md §Zig version support.

## `versions.toml`: CI-only sections
Besides one `["<version>"]` table per supported Zig version, `versions.toml` has two
CI-only tables, `[ci.host-zig."<version>"]` and `[ci.elan]`: URL + sha256 for the tools `.github/workflows/ci.yml`
downloads to build and run the checks (host zig to bootstrap `build.sh`, elan to install Lean).
`toml-get.sh <table-header> <key>` is the one reader for this file (`build.sh` and `ci.yml`
call it). It matches a table by its exact header line, so a dotted CI header never matches a
bare `["<version>"]` table.
