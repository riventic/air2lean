# Canon's `sinkPastChecks` against `Sem`: two boundaries

Class: SOUNDNESS of the certificate chain (V02), found while proving the preservation theorem of
the Canon rewrite that moves a pointer formation past safety checks (`Air2Lean/SemSink.lean`).
Status: finding 1 is a limit of the statement, proved up to `≼`; finding 2 is fixed in the
rewrite (it no longer moves a formation past a call; no translation changed). Severity: latent
(see "Reachability").

Both are kernel-checked in `tests/roadmap/air-semantics/CanonSink.lean`, for every program, on one
memory. They are statements about the formal AIR semantics `Sem` (`Air2Lean/Sem.lean`). Neither
is a native miscompilation: the translator's output for the canonical function is what the
compiler's code does.

## 1. No refinement in `⊑` (the function before is `.illegal`)

```
%3 = ptr_add(%0, %1)                  // [*]u8, start %1
%4 = cmp_lte(%1, %2)                  // start <= len
%5 = block { cond_br(%4) { br(%5) } else { unreach } }
ret(%3)
```

With `%0` one byte before its block, `%1 = 5` and `%2 = 3`: the function before the rewrite is
`.illegal` at `%3` (`Zig.ptrProject`: the base is outside its block), and the function after it,
with `%3` after `%5`, panics at the check (`CanonSink.sink_before`, `sink_after`,
`sink_not_refined`). So the rewrite is no equality and no refinement in `⊑`.

State: proved up to `≼`. `Sink.execFunc_sink` says, for every function, every set of
instructions, argument list, memory and oracle, that the function before is stuck, `.illegal`, or
has the outcome of the function after (`CanonSink.sink_ub` is the instance). Whether `≼` is
enough to take a rewrite off the `trusted-Canon` line is the open decision of
[canon-drop-rewrites.md](canon-drop-rewrites.md); until then `sinkPastChecks` stays trusted.

## 2. Past a call: not `≼` for every oracle

```
%2 = ptr_add(%0, %1)
%3 = call g()
%5 = block { cond_br(%4) { br(%5) } else { unreach } }
ret(%2)
```

`Raw.sinkBody` moved a formation to just before its first use if at least one safety check lay
between (`between.any (checkCond? ·)`). It did not ask what else lay between, so here it moved
`%2` past the call. `Sem` forms a pointer on the memory at that point: `Zig.ptrProject` is a
value only if the base and the result are in bounds of the base's block (`Mem.inBounds`). An
oracle is any memory step. With the oracle `CanonSink.wipe`, whose call leaves a memory without
blocks, `%0` the start of a block and `%1 = 1`: the function before returns the pointer, and the
function after is `.illegal` at `%2` (`CanonSink.call_before`, `call_after`, `call_not_ub`). The
function after has illegal behaviour that the function before does not have, so no relation of
this family holds.

Options:

1. The rewrite moves a formation only past instructions that leave the memory alone (the
   theorem's `Sink.passable`). This changes the rewrite, so it needs
   `scripts/gen-integrity.py check` to show that no golden changes.
2. The theorem restricts the oracle to steps that keep every block and its size (what a Zig
   function does: `Zig.free` keeps a dead block's bounds, and `Mem.inBounds` does not read
   liveness). This is a new contract on oracles, like `Oracle.CellFree`, and `run`/`runOn` have to
   keep it; `store` and `load` then pass too.

State: option 1 is taken (fail closed). `Raw.sinkBody` moves a formation towards its first use
only past `Raw.sinkPassable` instructions (debug information, safety checks, and the raw tags of
`Sem.quiet`: comparisons, integer, boolean, optional and error-union operations, other
formations) and stops before the first other one; it moves nothing if no check is among those it
passes. The list is an allow-list: besides a call, a `load`, a store, an `alloc` and every other
block, the formation also stops at a value-only instruction that is not on it (a pointer
`bitcast`, `slice_len`, `slice_ptr`, a shift, an overflow-flag operation, a float operation).
Where the rewrite does not fire, the model is `.illegal` at a formation where the native program
panics at the check: a conservative over-approximation.

No translation changed. `scripts/gen-integrity.py check` retranslates every committed generated
module (322 cases, all versions) with the restricted rewrite, and none changes; that check does
not see this rewrite (it also passes with the rewrite disabled), so every committed AIR directory
(515) was translated with the translator before the change, with the restricted one and with the
rewrite disabled: before and restricted agree on all of them (324 translate, 191 are rejected
with the same message), and the disabled one differs on the four
`tests/roadmap/null-pointers/air/<version>` directories, the only ones where the rewrite fires
(their fixture, `tests/roadmap/null-pointers/check.sh`, runs the translated model). In the corpus
only checks and their comparisons lie between a formation and its use. Option 2 is a new premise on call oracles,
which is a maintainer decision; it was not needed, and it stays the way to let a formation pass
a `load`, a store or a call if a translation ever needs that.

`Raw.sinkPassable` reads raw tags and `Sink.passable` reads decoded operations, and no theorem
relates the two: the native binding `CanonCertificate.sinkBound` compares the rewrite's output
with `Sink.sinkFunc` and rejects every move that the theorem does not cover (controls in
`CanonSink.lean`: a call, a store, a load, an `alloc`, a loop; and on the rewrite itself: it
keeps a formation before a call, a `load` and a store, and stops it at a call after the checks).
One difference remains and is rejected by the binding: the rewrite's check (`Raw.checkCond?`)
admits any `else` body that ends in `unreach` or `trap` and has no `br`, and the theorem's
(`Sem.checkBody`) one that starts with `unreach`, `trap` or a call of a panic handler.

## Reachability

1: Sema emits the formation before the checks that guard it, and in safe modes a native run with
a failing check panics before the pointer is used. LLVM's `getelementptr inbounds` out of its
allocation is poison, illegal only when used, so the native program before the rewrite panics
too: the difference is only that `Sem` makes the formation `.illegal` at once.

2: Sema emits a formation directly before its checks, so in the corpus the instructions between
are the checks and their comparisons. A model in which a call removes a block or shrinks it is
not a Zig function's (`Zig.free` keeps the bounds); the oracle of the counterexample is not one a
program's `run` produces. The finding was that the theorem's statement, for every oracle, did not
hold for the rewrite's full condition.
