# Soundness finding: the AIR interpreter stored a padded integer with the wrong dictionary

Class: SOUNDNESS (the interpreter `Air2Lean/Sem.lean`, V01, disagreed with the generated model).
Status: fixed (branch `claude/v01-padded-int`). Severity: latent (see "Reach").

## Finding

`Sem.loadAs` and `Sem.storeAs` read and wrote every integer `uN`/`iN` with ZigLean's plain
dictionary `Enc (BitVec w)`, at every dialect. The generated code does not: for an integer with
padding bits (`u7`, `u24`, `i40`: `w ≠ 8 * Zig.intSize w`) the emitter selects the dictionary by
the dialect (`Emit.lean`'s `intExtEnc`, `Dialect.intPadding`):

| `Dialect.intPadding` | Backend | Dictionary of the generated code |
|---|---|---|
| `extended` | LLVM from Zig 0.17.0, the self-hosted x86_64 backend | `Zig.intEncExt`: the whole ABI integer, zero- or sign-extended; a load needs the padding to be that extension |
| `loose` | LLVM up to Zig 0.16.0 | the plain `Enc (BitVec w)`: a store leaves the padding unspecified, a load ignores it |
| `unknown` | any other backend, a legacy profile | none: `Check.lean` rejects such an integer in memory |

So at an `extended` dialect the interpreter and the model gave one program two meanings, and at
an `unknown` one the interpreter gave a meaning where the translator rejects.

Counterexample: `fn f(x: u7) u8 { var l = x; return @as(*u8, @ptrCast(&l)).*; }` with `x = 127`,
Zig 0.17.1 with the LLVM backend.

- Interpreter before the fix: `.unspecified` (the padding bit of the stored byte is undefined).
- Generated model (`Zig.store` at `Zig.intEncExt .little false 7`, then `Zig.load (BitVec 8)`):
  the value 127. Native Zig 0.17.1 returns 127 too (aarch64-macos, Debug and ReleaseSafe): LLVM
  stores the zero-extended byte. (Native Zig 0.16.0 also prints 127; the `loose` rule's
  `.unspecified` there is the model's conservative reading of a padding bit LLVM does not promise.)

The loads differed too. The byte 255 read as an `i7`: the model reads -1 (the byte is the
sign-extended value), the interpreter gave `.unspecified` (a set bit above the value bits). The
byte 127 read as an `i7`: the model gives `.unspecified` (the padding is not the extension), the
interpreter gave -1. The byte 255 read as a `u7` is `.unspecified` under both dictionaries.

## Fix

`Sem.intEnc f s w : Option (Zig.Enc (BitVec w))` is the dictionary of the integer type at the
function's dialect, by the emitter's rule: ZigLean's instance for an integer without padding
bits, `Zig.intEncExt` at `extended`, the plain instance at `loose`, none at `unknown`. The integer
arms of `loadAs` and `storeAs` (a value and `undefined`) go through it (`loadInt`, `storeInt`,
`storeUndefInt`); without a dictionary the access is stuck (fail closed). `Sem.memReason` reports
that case, so the conformance classifier does not run such a function. An integer without padding
bits is unchanged at every dialect: the committed certificates (`Proofs/*/AirCert.lean`) rebuild
unchanged; `air_sem` computes the test (`Zig.intSize`, `Zig.intAlign`, `Zig.alignUp` and the
arithmetic of a literal width).

Regressions:

- `tests/roadmap/air-semantics/PaddedInt.lean` (kernel-checked, `decide +kernel`, run by
  `test_lean.py`): `model_extended`, `interpreter_extended` (127 on both sides),
  `interpreter_loose` (`.unspecified`), `interpreter_unknown` (stuck).
- `tests/roadmap/air-semantics/SemArms.lean`, `mem.int.padded.*`: a store and a load at each of
  the three rules, a signed integer in both directions, a store of `undefined`.
- `tests/roadmap/air-semantics/mutations.py`, `int-padding-*`: each rule replaced by another one,
  the signedness of the extension flipped, each access through the plain dictionary.

## Reach

No certificate and no conformance pin is affected. No certified function and no function that
the conformance run executes (docs/air-semantics.md §Conformance: 33 of 181 at Zig 0.17.1, 34 at
0.16.0) loads or stores an integer with padding bits through a pointer, and the run has no
disagreement before or after. A padded integer in a register local never met the dictionary (a
cell holds the value). The mismatch was reachable only by a function outside both sets, where a
future certificate would have failed to check rather than prove something false: the certificate
states that the generated code refines the interpreter, and the two differed.

## Open, the same class

The interpreter's memory dictionaries are the little-endian ones with 64-bit pointers at every
dialect. The generated code of a big-endian target (`s390x`) or of a 32-bit one uses other
dictionaries (`Zig.intEncOf .big`, `ZigLean/Endian.lean`; 4-byte pointers). No such function is
certified or run by the conformance check (the corpus targets are little-endian and 64-bit), and
`intEnc` extends at `.little` only. The fix of the same shape (the dictionary by the dialect, or
stuck) is the next step for these two dialect parameters.
