# `undefined` constant operands

No `undefined` part of a constant operand is replaced by a default (`0`, `false`). Before this
check, a partly `undefined` constant (a struct, array, optional, error-union or union constant
with an `undefined` part) was emitted with those parts as typed defaults, so a later read saw
`0` instead of `.unspecified`. Now:

| Operand | Translation |
|---|---|
| `store` of a wholly `undefined` value to memory | `Zig.storeUndef T align p` (unchanged) |
| `store` of a constant with `undefined` parts, in any kind of value and at any depth (`undefParts`) | one `Zig.storeBytes p align` of the value's encoding with each `undefined` part's bytes undefined (`Zig.writeBytes … off (Array.replicate len .undef)`), or its bits for a lane or a `packed` field (`Zig.writeField`) |
| the same store to a local | the local becomes a stack block (`escapingAllocs`), then as above |
| `memset` of a wholly `undefined` item | `Zig.memset … none` (unchanged) |
| a store of a partly `undefined` value whose type has no layout in the export; a store to a packed field; a partly `undefined` `memset` item | rejected, `CONSTANT_FAILURE`, `unsupported_semantics` |
| `undefined` (wholly or partly) as a call argument that no function the call can reach reads (§Call arguments) | `Zig.undefArg` |
| `undefined` (wholly or partly) as a return or block result, a part of an optional, error union, union or aggregate, or an argument that a translated function reads, where every use of the value takes bytes | the value is carried as its bytes, `Zig.Bytes T` ([undef-values](../undef-values/README.md)) |
| the same argument where the call can run code that is not translated, or a function needs the whole value | rejected, `CONSTANT_FAILURE`, `unsupported_semantics`, naming the reader |
| `undefined` (wholly or partly) as any other operand: a result or a part of a value that some use needs whole, arithmetic, `select`, atomic operand, pointer operand; an `undefined` `shuffle` lane | rejected, `CONSTANT_FAILURE`, `unsupported_semantics` |

`air/0.16.0` is the patched 0.16.0 compiler's export (`exports.json`) of `undef_operands.zig`:
the roots `localA`, `localB` (a local that receives `.{ .a = 1, .b = undefined }`), `storePair`
(the same value stored through a pointer), `recLen` and `recMid` (a global `Rec` that receives
`.{ .len = 2, .buf = .{ 1, undefined, 3 } }`). The stored values are comptime-known constants: a
literal written at the store is split by the compiler into one store per field, and these are one
`store` of a partly `undefined` constant.

`UndefOperands/Gen.lean` is its retained translation. `UndefOperands/Proofs.lean` proves from
`mem0` that `localA` returns 1 and `recLen` returns 2 (the defined parts), and that `localB` and
`recMid` throw `.unspecified` (the `undefined` field and nested array item). `test_cli.py`
checks the retained translation byte for byte and each rejection above through the CLI and
`--diagnostics-json`.

## Call arguments

`undefined` has no value: LLVM gives each use of an `undef` operand another one, so neither a
default nor one arbitrary value stands for it. An argument that no function reads needs none. A
parameter is read if its function uses it in any instruction except debug information, unless the
use is to pass it on, unchanged, to a call all of whose targets leave that parameter unread (the
least such set, `readParams` in `Air2Lean/Memory.lean`). An indirect call has every function of
its type whose address the program takes as a target. A call that can also run code that is not
translated (an extern or modelled function, the environment of an open interface) is rejected.

`args.zig` has one root per value kind (integers, float, `bool`, enum, struct, packed struct,
optional, error set and union, tagged union, array, vector, slice, pointers), one for each way to
pass the argument on, and the `reads*` roots, whose callee may read the argument: it is carried as bytes, or
rejected. `air-args/` is its export for every
Zig version. `test_args.py` checks what is accepted and rejected, `EvalArgs.lean` evaluates the `arg*`
roots to the native results in `expected-args.txt` (Debug and ReleaseSafe agree), `EvalReads.lean` the carried
`reads*` roots to `expected-reads.txt` (what reads the argument is `.unspecified`), and
`ptrBit` shows that the address of an `undefined` pointer is `.unspecified`.

## Observing an `undefined` pointer

An `undefined` pointer may be copied, cast, offset and stored
(`undefCarry`). An operation whose result depends on its address or on whether it is null is
`.unspecified`: native code goes on with some value. An access through it is `.illegal`
([audit](../../../docs/architecture-audit/2026-12-24-undefined-pointer-observation.md)).
`observe.zig` has one pair of roots per operation: `undef*` passes `undefined`, `real*` a real
pointer (the control). `EvalObserve.lean` evaluates both for three oracle words against
`expected-observe.txt`; `test_args.py` checks that no
null test of a `?*T` is a test of the `Option`. `Observe.lean` proves that no protocol of a concurrent
proof drops such a run. Two mutants give the former answers and are rejected. `check.sh --native` compares the defined lines.

The last two pairs read an item of a local array with undefined items: `undefArrayItem` an undefined
one, `realArrayItem` a defined one, and `*ItemOfItem` with an index that is such an item. Zig 0.14.1 and
0.15.2 load the whole array before the index is checked; the translation carries it as bytes and decodes
only the item (`itemLoads`, [audit](../../../docs/architecture-audit/2026-12-24-narrowed-reads.md)).

## The words that `undefined` pointers read

Each `undefined` pointer of an operand reads one word of the oracle (`Zig.undefPtr`), in operand order.
`words.zig` has one root per operand position (call arguments, also inside a struct, array or union, results,
block results, the items of an indexed constant array), and roots whose pointers read no word: an argument that is
carried as bytes or that no function reads, and a stored constant. `air-words/` and `air-words-wasm32/` are its
exports at both pointer widths. `EvalWords.lean` prints which word each pointer of the result is and how many
were read; `expected-words.txt` also checks the AIR interpreter ([docs/air-semantics.md](../../../docs/air-semantics.md),
Conformance), as `expected-observe.txt` does.

## Native results

Where the native results of an `undef*` root differ (Debug / ReleaseSafe, 2026-12-24):

| Root | x86_64-linux-musl | aarch64-macos (0.16.0, 0.17.1) |
|---|---|---|
| `undefIsSet` | `false` / `true` (0.14.1) | `false` / `true` |
| `undefEqual`, `undefOptEqual` | `false` / `true` (all four) | `false` / `true` |
| `undefFieldBit` | `false` / `true` (all four) | `false` / `true` |
| `undefBelow` | `true` / `false` (0.14.1) | agree |
| `undefExchange` | `true` / `false` (0.14.1–0.16.0) | `true` / `false` |

Every program goes on after the operation and exits with 0.

```sh
lake build air2lean ZigLean
bash tests/roadmap/undef-operands/check.sh
AIR2LEAN_ZIG_NATIVE=<stock zig> bash tests/roadmap/undef-operands/check.sh --native  # Docker
```

Scope: the `undefined` parts of global initializers and the stores of every kind of value are in `tests/roadmap/global-init` (L12). A wholly `undefined`
store to a local is `tests/roadmap/undef-locals` (byte locals, dead stores).
