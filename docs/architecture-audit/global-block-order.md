# Soundness finding: an unnamed constant could take another constant's block

Class: SOUNDNESS (the emitter's `mem0`, `Emit.collectGlobals`, and the AIR interpreter's initial
memory, `Sem.withGlobals`, V01). Status: fixed (branch `claude/v01-globals`, PR #1124). Severity:
latent (see "Reach").

## Finding

The program's block table (`assignGlobalBlocks`, `Air2Lean/Program.lean`, before that
`Emit.collectGlobals`) gives the unnamed constants of a function their blocks from the last one
to the first. Two constants share a block when their keys are equal. The emitter's key is the
Lean term of the bytes, and the interpreter's key is the bytes it encodes itself. The key of a
constant that holds a pointer depends on the block of the constant it points into. A constant
that the walk had not reached yet still had the placeholder block `0`, so a constant pointing to
an earlier one (a backward pointer) got a key, and with it emitted bytes, for a pointer to block 0.

Counterexample: one function, no named globals, and the unnamed constants (all used, in export
order) `X: u8 = 1`, `N: *const u8 = &X`, `D: *const u8 = &Z`, `Z: u8 = 2`. The walk:

1. `Z` gets block 0.
2. `D`'s key is "a pointer to block 0" (`Z`), so `D` gets block 1.
3. `N`'s key is also "a pointer to block 0", because `X` has no block yet. It equals `D`'s key,
   so `N` shares block 1.
4. `X` gets block 2.

A load through `N` reads 2 in the generated model and in the interpreter; native code reads 1.
In the interpreter, the check that compared a block's key with its final bytes covered only the
constant that defines the block, not the ones that joined it. The emitter had no such check, and
wrote the key's bytes as the block's bytes.

## Fix

`Func.constOrder` (`Air2Lean/Memory.lean`) places each unnamed constant after the unnamed
constants its initial value points into: a post-order from the last constant to the first. So
every key sees the final blocks of its targets. When every pointer between constants points
forward, the order is the old one (from the last to the first), so the corpus's block numbering
and emitted code do not change. A cycle of pointers between unnamed constants cannot be ordered:
`Check` rejects it, and `withGlobals` does too (`GlobalBlocks.cyclic`).

Regressions:

- `tests/roadmap/air-semantics/SemArms.lean`:
  - `global.lit.back` is the counterexample above and reads 1.
  - `global.lit.order` is a literal that points to an earlier one; it was stuck before and now runs.
  - `global.lit.cycle` is stuck (fail closed).
- `tests/roadmap/air-semantics/mutations.py`: `global-cycle-accepted`.

## Reach

No AIR file in the repository (11247 JSON files under `tests/`, every version and example) has a
pointer from one unnamed constant to another, in either direction. Neither the corpus nor any
certificate could reach the mismatch. It needs a constant that the exporter records after the
constant it points into, for example a string literal used directly before a slice of string
literals that contains it.

## The same change: alignment in the interpreter's key

The interpreter also keyed unnamed constants by bytes alone. So `[4]u8{1, 2, 3, 4}` and
`u32 0x04030201` could share one block at the first constant's alignment, and a `u32` load from
it could be misaligned (`.illegal` where native code loads). The emitter's terms name the type,
so the emitter kept them apart. The interpreter's key is now the type's alignment and the bytes
(`global.lit.align`, mutant `global-lit-key-align-ignored`). Constants of different types with
the same alignment and bytes can still share a block in the interpreter but not in the emitter.
Then later blocks have other numbers on the two sides, and a comparison of addresses shows it as
a disagreement. That is not a silent difference.
