# Soundness finding: `@fieldParentPtr` to a packed struct (L08)

Class: SOUNDNESS (the model gave a definite result where the native binary of the qualified
profile does something else). Status: fixed by rejection (`CheckCtx.checkPackedLayout`,
`Air2Lean/Check.lean`); regression `tests/roadmap/packed-casts/reject_parentptr.zig`. Upstream
draft: [field-parent-ptr-packed.md](../upstream/field-parent-ptr-packed.md). Found by lane
l08-packed (2026-12-08).

## Finding

The model followed the language. A bit-pointer to a packed struct's field holds its host's
address, which is the parent's address, so `@fieldParentPtr` returned the operand's address. A
byte pointer gave the address minus the field's byte offset. Both are what Zig specifies, and
both translated on 0.14.1 and 0.17.1. (0.15.2 and 0.16.0 exports stopped at a compiler
assertion, upstream draft §2.) The qualified profile (ReleaseSafe, LLVM) computes another
address on every supported version, so a load through the result segfaults.

## Counterexample (Zig 0.17.1, x86_64-linux, ReleaseSafe)

```zig
pub const P = packed struct(u32) { a: u4, b: u8, c: u4, d: u16 };
var g: P = .{ .a = 1, .b = 2, .c = 3, .d = 4 };
noinline fn pa(p: @TypeOf(&g.a)) *P { return @fieldParentPtr("a", p); }
// pa(&g.a) == &g in the model; natively &g - 15, so pa(&g.a).a reads another object.
```

`pb(&g.b)` (bit offset 4) is `0xffffffff…`, and a load through it segfaults. On 0.14.1 the same
holds for byte pointers (`&h.a : *align(4) u8`, `&h.b : *u8` of `packed struct(u32) { a: u8, b:
u8, c: u16 }`). The upstream draft has the full table.

## Fix

The checker rejects `@fieldParentPtr` whose result points to a packed struct, at every byte
order and from every field pointer form. The emitter's bit-pointer branch and `checkBigEndian`'s
byte-pointer clause are removed: this rejection covers both. No committed fixture or golden used
the construct.
