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
- `tests/roadmap/air-semantics/start_mutations.py`: `global-cycle-accepted`.

## Reach

No AIR file in the repository (11247 JSON files under `tests/`, every version and example) has a
pointer from one unnamed constant to another, in either direction. Neither the corpus nor any
certificate could reach the mismatch. It needs a constant that the exporter records after the
constant it points into, for example a string literal used directly before a slice of string
literals that contains it.

## The same change: alignment in the interpreter's key

The interpreter also keyed unnamed constants by bytes alone, and that was its own bug (it was
never on `main`). Counterexample: the unnamed constants `[4]u8{1, 2, 3, 4}` (alignment 1) and
`u32 0x04030201` (alignment 4) have the same four bytes. They shared one block at the alignment
of the constant placed first, the `[4]u8`. Under a placement that puts that block at an address
that is not a multiple of 4, a `u32` load through a pointer to the second constant was
`.illegal` in the interpreter, while native code loads `0x04030201`.

The emitter does not share them. Its key is the term of the block (`FCtx.globalBytes`:
`Zig.Enc.encode (v : T)` through `storageExpr`), and that term names the Lean type `T` of the
global: a `Vector (BitVec 8) 4` for the array and a `BitVec 32` for the integer. So the two
constants get two blocks, each at its own type's alignment, and there is no second finding on
the emitter's side. The emitter shares a block only between constants whose terms are equal,
and those have the same Lean type. Zig types that the emitter writes as the same Lean type
(`u32` and `i32`, `[4]u8` and `[4]i8`) have the same ABI alignment. The interpreter's key was then made the type's alignment and the bytes
(`global.lit.align`). Constants of different types with
the same alignment and bytes can still share a block in the interpreter but not in the emitter.
Then later blocks have other numbers on the two sides, and a comparison of addresses shows it as
a disagreement. That is not a silent difference.

Correction (2027-01-01): a shared block is itself a claim, that the two addresses are equal, and it is false for some
builds, as was the claim of two blocks. Both sides now have one key, the Zig type and the value (`Func.constKey?`),
and two constants may overlap. See [the address of a constant](2027-01-01-constant-addresses.md).
