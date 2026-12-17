# Soundness candidates: `@fieldParentPtr` to a union, `@memmove` of unequal lengths

Class: SOUNDNESS candidates (the model gives a value for an input with illegal behaviour, against
the rule of [illegal-behavior.md](../illegal-behavior.md): "The model never returns a value for an
input with IB"). Status: open, not fixed; found by lane v01-small2 (2026-12-17) while reviewing
PR #1089 (`Sem` arms for the same operations), on main `71fadb4b8`. `Sem` stays stuck on the first
and mirrors the model on the second, so neither the interpreter nor a certificate (both
operations are outside `Certificate.instReason`) hides or contradicts the model here.

## 1. `@fieldParentPtr` to an `auto` union (or tuple): no parent check

Zig (langref, `@fieldParentPtr`): if the field pointer does not point to that field of an
instance of the result type, and the result type has an ill-defined layout, the behaviour is
unchecked illegal behaviour. [illegal-behavior.md](../illegal-behavior.md) row 40 models it with
`Zig.checkParent` for a parent "without a defined layout".

- `Air2Lean/Check.lean` admits a memory `@fieldParentPtr` whose parent is a union or a tuple:
  `CheckCtx.fieldKnown` is `idx < fs.size` for a union and needs the offset for a tuple; only a
  packed struct is rejected (`checkPackedLayout`).
- `Air2Lean/Emit.lean`, arm `.fieldParentPtr`: `Zig.checkParent` is emitted only for
  `.struct _ "auto" _`; every other parent (`| _ => q`) gets the projection alone.

Failure scenario (ReleaseSafe, the qualified profile; Sema has no check for this IB):

```zig
const U = union { a: u32, b: u64 };
noinline fn parent(p: *u32) *U { return @fieldParentPtr("a", p); }
export fn f() usize { var x: u32 = 1; return @intFromPtr(parent(&x)); }
```

`parent(&x)` with `x` a lone 4-byte object is illegal behaviour (`x` is not the field `a` of a
`U`, whose layout is not defined). The model's `parent` is `Zig.ptrProject p (·.add 0)`, that is
`pure p`, so `f` returns a value; with `checkParent` (`U` is 16 bytes in a safe build: payload and
safety tag) it would be `.illegal`. A no-throw proof of `f` would claim no IB. Fix direction (one
rule, no special case): emit the check for every parent without a defined layout (`auto` struct,
`auto` union, tuple), as `Sem.checkParentOf` would after the same extension. Pending: the
translated probe as the kernel-checked counterexample (a host run).

## 2. `@memmove` with two lengths that differ: no count check

Zig (langref, `@memmove`): "if two lengths are provided, they must be equal". Sema's check
(`copyLenMismatch`) precedes the op in a safe build; without it (`@setRuntimeSafety(false)`,
which illegal-behavior.md's rule covers) the op itself must throw. Row 25 fixed this for
`@memcpy` (`Zig.memcpy` takes the source's count `m` and throws `.illegal` on `n ≠ m`), but the
`memcpy move` arm of `Emit.lean` emits `Zig.memmove size dAlign sAlign dst src n` with the
destination's count only.

Failure scenario: `fn mv(d: []u8, s: []u8) void { @setRuntimeSafety(false); @memmove(d, s); }`
with `d.len = 2`, `s.len = 1` inside one 4-byte buffer: illegal behaviour, the model copies two
bytes and returns. Fix direction: pass the source's count to `@memmove` as to `@memcpy` (a count
check before `Zig.memmove`), and the same in `Sem` (`itemsOperand`'s count of the source). The
build-mode premise excludes `@setRuntimeSafety(false)` code, so this one does not reach a
ReleaseSafe claim; the rule of illegal-behavior.md is what it breaks.
