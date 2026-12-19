# A shift-amount check in one scope makes every shift of that count total (2026-11-26)

Class: SOUNDNESS. Status: **fixed** (option 2 below; see "Fix"). Lane `checker-queue`; found
while reading `Air2Lean/Emit.lean` for the pointer-alignment rule of PR #914, confirmed with the
translator of main `1847099ab` (plus PR #910, which leaves `Emit.lean` alone) on Zig 0.17.1,
0.16.0 and 0.14.1 (x86_64-linux, ReleaseSafe). "The fact" and "Counterexample" describe the
translator before the fix.

## Fix

`FCtx.shiftCountGuarded` is decided per shift instruction. Sema's check is a block whose only
instruction branches on `count < width` and whose false branch only calls `shiftRhsTooBig`. It
guards a shift in two places of the shift's own instruction list, the two shapes Sema emits on
0.14.1–0.17.1:

- the check block comes before the shift (`<<`): the shift runs only when the check passed;
- the shift comes first and the check block is the next instruction, with only the comparison
  of this amount between (`>>`): the out-of-range result is unused when the handler runs.

Every other shift is `Zig.shlChk`/`Zig.shrChk`. A check in another scope, on another branch, of
another amount, or later with other instructions between does not count. No committed
translation changes (`scripts/gen-integrity.py check`). `tests/roadmap/illegal-behavior/
shiftguard.zig` holds the counterexample below and its variants, exported by every supported
version; `ShiftCases.lean` runs each translation.

## The amount's type (2026-12-04)

Class: SOUNDNESS; inputs 1 and 2 for hand-made AIR only (Sema types the amount of every shift
but `<<|` as the unsigned `Log2Int` of the operand), input 3 for Zig 0.14.1 source. Status:
**fixed**. Review
finding of PR #923; confirmed with the translator of main `c464e6a58`.

The checker had a rule for `shl_with_overflow` but none for `shl`, `shr`, `shl_exact`,
`shr_exact` and `shl_sat`, so a shift amount of any integer type reached the emitter, which
reads the amount as a natural number (`BitVec.toNat`) and assumes the `Log2Int` type twice:

1. **A signed amount passes the guard.** `safe` of `shiftguard.zig` (`(x << c) >> c`, `x: u24`,
   both shifts with Sema's check) with the amount type `u5` replaced by `i6` was accepted:

   ```lean
   def safe (p0 : BitVec 24) (p1 : BitVec 6) : Zig.Result (BitVec 24) := do
       let i2 ← pure (Zig.lt true p1 (24 : BitVec 6))
         let i8 ← pure (Zig.shl p0 p1)
   ```

   `safe x (-1)` passes the signed comparison `-1 < 24`, and `Zig.shl x (-1)` shifts by 63: a
   value in the model, LLVM poison natively.
2. **A wider amount of a power-of-two width needs no guard at all.** `unsafeOnly` (`x << c`,
   no check) as a `u32` by a `u8` was accepted as `pure (Zig.shl p0 p1)`, because "the
   `Log2Int` count of a power-of-two width is always in range": `unsafeOnly x 40` is a value in
   the model, poison natively.

3. **`<<|` by a signed amount, Zig 0.14.1 source.** Zig 0.14.1 compiles
   `fn f(x: i8, c: i8) i8 { return x <<| c; }` to `shl_sat(i8, i8)` (0.15.2 and later reject
   it: "shift by signed type"). It was accepted as `pure (Zig.shlSat true p0 p1)`, which reads
   `c = -1` as a shift by 255 and saturates. Whatever the native program does with a negative
   amount, it is not a shift by 255; this one is not hand-made.

Fix: one checker rule for every shift, shared with `shl_with_overflow`
(`CheckCtx.checkShiftCount`): the amount is an integer with the operand's lane count whose bits
read as a natural number are the amount, and the result has the operand's type. For every
shift but `<<|` that is the unsigned `Log2Int` type. For `<<|`, which is defined for every
amount, it is an unsigned type of any width, or a constant that is not negative (0.14.1 gives a
comptime-known amount the operand's type: `x <<| 3` of an `i32` is `shl_sat(i32, i32)`). The
three inputs are rejected ("shift count must be an unsigned integer or integer vector", "shift
count must have the unsigned Log2Int width and preserve vector length", "a signed `<<|` count
that is not a constant (Zig 0.14.1) is outside the subset"). No committed translation changes
(`scripts/gen-integrity.py check`). `tests/roadmap/illegal-behavior/shift_cli.py` holds the
inputs and a late check (an instruction between `>>` and the check of its amount: the shift
is then `Zig.shrChk`) for every supported version; `satConst` and `satWide` of `shiftguard.zig`
are `<<|` by a constant and by a wider amount, exported by every version.

Not changed: for a width that is not a power of two, Zig 0.14.1 emits its shift-amount check
for `<<|` as well, so `u24 <<| 24` panics there and is `.overflow` in the model, as the AIR
says; with a comptime-known amount that check compares two `comptime_int` constants, which the
translator rejects ("constant of unsupported type comptime_int").

A vector shift is never guarded: the rule matches a scalar comparison only, so each lane checks
its own amount (`Zig.shlChk`/`Zig.shrChk` in `Zig.Vec.map2M`). For `<<` Sema's check of all
lanes comes first and gives `.overflow`; for `>>` it follows the shift, so an amount out of
range is `.illegal` in the model where the native program panics, a conservative
over-approximation (`vecShl`, `vecShr`, `vecUnsafe` in `shiftguard.zig`).

## The fact

A shift of an integer whose width is not a power of two is illegal behaviour when the amount
reaches the width (`docs/illegal-behavior.md` row 14). The translation is `Zig.shlChk`/`shrChk`
(`.illegal` for such an amount) unless Sema's safety check guards the amount; then it is the
total `Zig.shl`/`Zig.shr`, since Sema may emit the shift before its check.

`FCtx.shiftCountGuarded` (`Air2Lean/Emit.lean`) decides "guarded" for the whole function: the
function calls the `shiftRhsTooBig` handler somewhere, and some instruction compares this amount
`< width`. It does not ask whether that check is on the path of this shift.

## Counterexample

```zig
pub fn mixed(x: u24, c: u5, flag: bool) u24 {
    if (flag) {
        @setRuntimeSafety(false);
        return x << c;
    }
    return x << c;
}
```

Accepted by main in both allocator models. The translation (0.17.1; the same lines on 0.16.0 and
0.14.1):

```lean
      if p2 then (do
        let i5 ← pure (Zig.shl p0 p1)
        …
      else (do
        …                              -- `c < 24`, else `shiftRhsTooBig`
        let i14 ← pure (Zig.shl p0 p1)
```

`mixed x 24 true` is illegal behaviour natively (the first shift has no check; LLVM's `shl` by
the width or more is poison), and a value in the model. With the safe shift removed the same
function translates to `Zig.shlChk p0 p1`, as it must: the second, unrelated shift is what
makes the first one total.

The same holds for `>>`, and for two shifts of one amount whenever the checked one is not on
every path to the unchecked one.

## Options

1. **Always the checked op for a width that is not a power of two.** Sound without any analysis.
   Where Sema emits the shift before its check, the model then says `.illegal` for an amount the
   native program answers with a panic: a conservative over-approximation (CLAUDE.md, "Fail
   closed"), to be documented in row 14. Every committed translation with such a shift changes,
   and a proof that such a function panics becomes a proof that it is illegal or needs the
   amount bound as a precondition.
2. **Tie the check to the shift.** "Guarded" only when the comparison and the shift are in the
   same straight-line body and nothing between them leaves it, with the handler call in the
   comparison's false branch. Keeps today's translations of safe code; needs the exact shapes
   Sema emits per version (check before the shift in the 0.14.1–0.17.1 exports above; the code
   comment says it may also follow).
3. **An exporter fact**, as for `for_len` (`unchecked_ib`): the patched compiler records which
   shifts Sema checked. Exact, but a schema change and a re-export of every fixture.

Not decided here. Option 1 is the one rule without a heuristic; option 2 keeps the goldens.

## Related

PR #914 (pointer casts to a stricter alignment in a `@setRuntimeSafety(false)` scope) is the
same family: a qualified ReleaseSafe build still has scopes without Sema's checks, so a rule
that relies on "Sema checked it" must find that check on the path, or check itself.
