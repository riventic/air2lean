# `noreturn` in memory (blocker B1)

`std.Io.Threaded.Thread` has the field `futex_waiter: ?noreturn` on every target without the
parking futex (`Io/Threaded.zig`, 0.16.0 and 0.17.1), and every function that touches a `Thread`
was rejected ("noreturn has no values and no storage"): `Syscall.start`/`finish`/`checkCancel`,
`Thread.checkCancel`, `cancelAwaitable`, `signalCanceledSyscall`, `futexWaitInner`
([thread-io-translation.md](../../../docs/thread-io-translation.md) B1).

## The layout Zig gives it

`layout_probe.zig` prints `@sizeOf`/`@alignOf`/`@offsetOf`; `observed.txt` has its output for
0.14.1, 0.15.2, 0.16.0 and 0.17.1 on x86_64-linux (a `linux/amd64` container under Rosetta),
aarch64-linux (a `linux/arm64` container), aarch64-macos (the host; 0.14.1 cross-built) and
wasm32-wasi (Node's WASI), each with `-OReleaseSafe`:

| type | size, alignment | versions, targets |
|---|---|---|
| `?noreturn` | 0, 1 | all |
| `??noreturn` | 1, 1 (a flag byte) | all |
| `[3]?noreturn`, `[0]?noreturn` | 0, 1 | all |
| `?[3]?noreturn` | 1, 1 | all |
| `struct { a: u32, w: ?noreturn, b: u8 }` | 8, 4; `w` and `b` at 4 | all |
| `struct { w: ?noreturn }`; its optional | 0, 1; 1, 1 | all |
| `struct { a: u16, w: [3]?noreturn, b: u16 }` | 4, 2; `w` at 4 (the end) | all |
| `struct { a: u32, r: anyerror!noreturn }` | 8, 4; `r` (the error code) at 4 | all |
| `anyerror!noreturn`; its optional | 2, 2; 4, 2 | 0.16.0, 0.17.1 (0.14.1 and 0.15.2 crash on the bare `@alignOf`) |
| `union(enum) { a: u32, n: noreturn }` | 8, 4 (tag kept); 4, 4 (no tag) | 0.14.1, 0.15.2; 0.16.0, 0.17.1 |
| `struct { a: u32, w: noreturn }`: its optional | 0, 4 | 0.16.0, 0.17.1 (earlier: no `noreturn` field) |

The only other difference is an undefined padding byte of the 0.15.2 aarch64-macos run. Zig
rejects `*noreturn`, `[N]noreturn` and a `?noreturn` field of an `extern` or `packed` struct in
every version, and a `noreturn` struct field before 0.16.0 (from 0.16.0 the struct has no values).

## The model

`noreturn` is the Lean type `Empty`: `Zig.Enc Empty` has no bytes and decodes `.illegal`;
`Zig.Enc (Option Empty)` has no bytes, not even a flag, and is always null; both are
`LawfulEnc` (`ZigLean/Mem/Enc.lean`, `Lemmas.lean`). `modelLayout` (`Air2Lean/Check.lean`) lays
`noreturn` out as zero bytes at alignment 1 inside a container, so `E!noreturn` is its error code
and `[N]?noreturn` has no bytes. The exporter's layout of each type is compared as for any other
type. What cannot happen is rejected or `.illegal`:

* an access of a `noreturn` value through a `*noreturn` is rejected (`checkMemTy`);
* an `optional_payload` of a `?noreturn` or an `unwrap_errunion_payload` of an `E!noreturn` is
  `unreach` (`unreachNoreturnPayloads`, `Air2Lean/Air/Op.lean`), `.illegal`: its operand never
  holds a payload. Zig 0.14.1 leaves one at the end of a dead branch (`capture.zig`);
* `is_null_ptr` on a `*?noreturn` reads its zero bytes (always null) and `optional_payload_ptr_set`
  is the pointer itself, as natively: no flag byte, which would be the next field's;
* `.?` of a `?noreturn` is Sema's `unwrapNull` panic (0.15.2 on; 0.14.1 rejects it at compile time).

A struct with a `noreturn` field (0.16.0 on) has no exporter layout and stays rejected, as does a
tagged union with one inhabited variant on 0.16.0 and later, which Zig stores without a tag
(`tests/roadmap/noreturn-variants`).

## What `Io.Threaded` still needs

The S6E probe (`Io.Threaded`'s futex slots; 2026-12-21) exports `futexWait`, `futexWake`,
`Thread.*` and `Syscall.start`/`finish`/`checkCancel` with Zig 0.16.0 and 0.17.1. Before B1 every
one of them was rejected on x86_64-linux for `noreturn` in memory. Now none of them has a
diagnostic of its own. What remains is further down the call graph:

* the `Io` handle: `Threaded.io` and `Io.Clock.now` take fields of `std.Io`, a hand-model handle
  (E03's R1). `futexWait` needs it for its timeout, and so do the probe's callers;
* the syscall layer: `os.linux.gettid`, `getpid` and `tgkill` reach
  `os.linux.x86_64.syscall0`/`syscall3`, which are to be cut at OS rows
  (thread-io-translation.md B2);
* on aarch64-macos: `pthread_kill` is an unbound extern (B3). `c.pthread_t`, an opaque type (B4),
  is a value since `tests/roadmap/opaque-pointers` covers the C handles that std declares.

## Tests

* The layout example's differential test (`examples/layout`: `waiterInit`, `waiterCopy`,
  `nestSet`, `failedSet`; `scripts/check.sh` with `AIR2LEAN_EXAMPLES=layout`) runs the translation
  against the native program, with goldens for every version.
* `check.sh`: `Laws.lean` (the encodings) and `test_cli.py`: every export of `exports.json`
  translates, and the mutants above are translated or rejected as stated.
* Zig 0.15.2's Sema crashes on `capture.zig`
  ([upstream draft](../../../docs/upstream/noreturn-error-union-capture.md)); it has no 0.15.2
  export.

```sh
lake build ZigLean air2lean
bash tests/roadmap/noreturn-memory/check.sh
python3 scripts/fixture-exports.py export noreturn-memory   # refresh air/, air-capture/
```

The native probe (stock compilers; `scripts/rosetta.sh` for the Rosetta link flags):

```sh
zig build-exe layout_probe.zig -OReleaseSafe -target <target> -femit-bin=probe && ./probe
```
