# Global initialization and external initial state (L12)

No absent initial value is replaced by a default. The translator either represents a missing
initial value explicitly or rejects it with a stable diagnostic:

| Global | Translation |
|---|---|
| `var`/`const` with a resolved value | its encoding in `mem0` (unchanged) |
| wholly `undefined` (`var x: T = undefined`) | `Zig.Enc.size T` undefined bytes; a load before the first store throws `.unspecified` |
| with `undefined` parts, in any kind of value and at any depth | its encoding with undefined bytes (or bits, for a lane or a `packed` field) at those parts; a part whose place the export does not give is rejected, `GLOBAL_FAILURE`: "an `undefined` part of its initial value has no known place in memory" |
| holding a pointer into a global that holds errors | the pointer, like any other |
| no `init`, not `extern` (Sema had not resolved it) | rejected: "the AIR file has no initial value" (`STRUCTURE_FAILURE` in `--diagnostics-json`) |
| `extern`, pointer-free and error-free | a field of `ExternInit`; `mem0 (ext : ExternInit)` encodes `ext.<field>` |
| `extern` holding a pointer, union, function or error storage; `extern` with an `init`; unnamed `extern` | rejected, `GLOBAL_FAILURE` |
| `threadlocal` | per-thread instances (`docs/generated-code.md` §Thread-local storage, `tests/roadmap/thread-locals`); `extern threadlocal` rejected, `GLOBAL_FAILURE` |

`ExternInit` lists the `extern` globals in block order, which is also `mem0`'s initialization
order (`Mem.ofGlobals` adds the blocks in order, so addresses do not depend on external
values). A proof about program start quantifies over `ext`; its assumptions about external
storage are hypotheses on `ext`. Programs without an `extern` global keep `mem0 : Zig.Mem` and
byte-identical output.

`air/0.16.0` is the patched 0.16.0 compiler's export (`exports.json`) of `global_init.zig`:

```zig
extern var counter: u32;
extern const limit: u32;
var scratch: u32 = undefined;
export fn bump() u32 { counter += 1; return counter; }
export fn readLimit() u32 { return limit; }
export fn readScratch() u32 { return scratch; }
export fn setScratch(v: u32) u32 { scratch = v; return scratch; }
```

`GlobalInit/Gen.lean` is its retained translation. `GlobalInit/Proofs.lean` proves, for every
`ext`: the block layout and order of `mem0 ext`, that program start owns `counter` with value
`ext.counter`, that `bump` from program start returns `ext.counter + 1` under the explicit
hypothesis `ext.counter.toNat + 1 < 2 ^ 32`, that `readLimit` returns `ext.limit`, and that
`readScratch` from program start throws `.unspecified`. `bump` is a total full-state triple
(`FTotalTriple`, proved by `fsym`) about the counter alone; the run from program start is that
triple framed by the other globals (`ZigLean/Sep/Core/Init.lean`: `globals_pts`,
`FTotalTriple.run_init`). `test_cli.py` checks the retained translation byte for byte and the
rejections above through the CLI and `--diagnostics-json`. `check.sh` also compiles the strength
log `tests/roadmap/strength-log/GlobalInit.lean`.

```sh
lake build air2lean ZigLean.Sep.Fsym.Auto ZigLean.Sep.Core.Init ZigLean.Sep.Core.Strength
bash tests/roadmap/global-init/check.sh
```

Scope: the model's contract is that external storage holds a valid encoding of the field type
before the program starts. External writes during the run, symbol interposition, dynamic linking,
TLS and the source/native correspondence of `extern` storage are not modelled.

## Undefined parts, and pointers into globals that hold errors

`parts.zig` has globals of every kind of value with an `undefined` part, and stores of such
constants; `tls.zig` has thread-local ones (Zig 0.15.2 and later: 0.14.1 exports the address of a
thread-local as a constant, which is rejected); `escape.zig` stores, passes, returns, erases and
recovers pointers into globals that hold errors. `air-<stem>/<version>/<target>` are their
compiler exports, for x86_64-linux and, for `parts.zig`, also s390x-linux (big endian) and
wasm32-freestanding (32-bit pointers).

`Rows.lean` evaluates each root from `mem0` and `expected-<stem>.txt` has the results. A root with
the prefix `u` reads an `undefined` part or the number of an error: `.unspecified`, except that Zig
0.16 and later export a `packed` constant as its backing integer, with 0 for an `undefined` field.
Every other root has a native result, which `check.sh --native` compares. The model refuses some of
those (`.unspecified`), as for memory that is not a global: the AIR loads the whole value around the
part (a switch on a tagged union, `if` on an error union), or a lane shares its byte with an
`undefined` one. The `*Bytes` roots read such a part alone.

`Interp.lean` compares the AIR interpreter's memory at program start (`Sem.withGlobals`,
[AIR semantics](../../../docs/air-semantics.md)) with `mem0`, block by block, and runs each root in both.
A difference fails the check. `interp.txt` lists what the interpreter leaves out: the globals without bytes
(at a 32-bit or big-endian target 24 of the 26 of `parts.zig`, whose types have no memory encoding there yet) and
the roots that are stuck.

`mutants.py` changes the start bytes: an `undefined` part that is 0, one at a wrong place, a wrong
byte order of the undefined bits, an error's code as a number.

`threaded.zig` is an ordinary program with a global `std.Io.Threaded` and `const io = threaded.io()`
(0.16.0 and 0.17.1). It translates and elaborates with `--io-model translated`. The model of `std.Io`
(`--io-model std`) has no value for a constant `Io`, so the translator rejects the program there
and names the option.
