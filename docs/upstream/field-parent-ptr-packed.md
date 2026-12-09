# Draft upstream bug: `@fieldParentPtr` to a packed struct (Zig 0.14.1, 0.15.2, 0.16.0, 0.17.1)

Status: draft, not filed (the maintainer decides). Target: ziglang/zig, the LLVM lowering of
`field_parent_ptr` when the parent is a packed struct, and an assertion that Debug builds of
the 0.15.2 and 0.16.0 compilers reach on it. The translator's mitigation is in
`Air2Lean/Check.lean` (`CheckCtx.checkPackedLayout`): `@fieldParentPtr` to a packed struct is
rejected, from a bit-pointer and from a byte pointer alike. Regression:
`tests/roadmap/packed-casts/reject_parentptr.zig` (`reject/expected.txt`).

## 1. Wrong parent address (LLVM backend, every version)

```zig
const std = @import("std");
pub const P = packed struct(u32) { a: u4, b: u8, c: u4, d: u16 };
pub const Q = packed struct(u32) { a: u8, b: u8, c: u16 };
var g: P = .{ .a = 1, .b = 2, .c = 3, .d = 4 };
var h: Q = .{ .a = 1, .b = 2, .c = 3 };
noinline fn pa(p: @TypeOf(&g.a)) *P { return @fieldParentPtr("a", p); }
noinline fn pb(p: @TypeOf(&g.b)) *P { return @fieldParentPtr("b", p); }
noinline fn qa(p: @TypeOf(&h.a)) *Q { return @fieldParentPtr("a", p); }
noinline fn qb(p: @TypeOf(&h.b)) *align(1) Q { return @alignCast(@fieldParentPtr("b", p)); }
pub fn main() void {
    std.debug.print("g={*} pa={*}\n", .{ &g, pa(&g.a) });
    std.debug.print("h={*} qa={*}\n", .{ &h, qa(&h.a) });
    std.debug.print("qb={*}\n", .{ qb(&h.b) });
    std.debug.print("pb={*}\n", .{ pb(&g.b) });
}
```

Expected: every result is the address of `g` or `h`. Observed (stock compilers,
`-OReleaseSafe -target x86_64-linux-musl`, run in Docker `linux/amd64`):

| Zig | field pointer types (`&g.a`, `&g.b`, `&h.a`, `&h.b`) | `pa` | `qa` | `qb` | `pb` |
|---|---|---|---|---|---|
| 0.14.1 | `*align(4:0:4) u4`, `*align(4:4:4) u8`, `*align(4) u8`, `*u8` | `g − 3` | `h − 3` | `0xffffffff…` | `0xffffffff…` |
| 0.15.2 | the same | `g − 16` | `h − 16` | `0xffffffff…` | `0xffffffff…` |
| 0.16.0 | `*align(4:0:4) u4`, `*align(4:4:4) u8`, `*align(4:0:4) u8`, `*align(4:8:4) u8` | `g − 16` | `h − 16` | `0xffffffff…` | `0xffffffff…` |
| 0.17.1 | the same | `g − 15` | `h − 15` | `0xffffffff…` | `0xffffffff…` |

A load through such a result segfaults. A field at bit offset 16 of the 0.17.1 struct
(`*align(4:16:4) u16`) gave the right address. The self-hosted x86_64 backend (0.15.2, 0.16.0
and 0.17.1 Debug) prints the right addresses; 0.14.1 Debug (LLVM) fails like ReleaseSafe. So the
fault is in the LLVM lowering of `field_parent_ptr` when the parent is packed, at least for
fields that are not at a byte offset the pointer type's host covers.

## 2. Assertion in Debug-built compilers (0.15.2, 0.16.0)

A Debug build of the 0.15.2 or 0.16.0 compiler (without LLVM, `-fno-emit-bin`) stops on the
same functions with `panic: reached unreachable code` while "Generating function
'parent.parentOf'". Release tarballs compile these assertions out and go on to the miscompile
above. 0.14.1 and 0.17.1 Debug builds do not stop. Reproducer:

```zig
pub const P32 = packed struct(u32) { a: u8, b: u24 };
pub fn parentOf(p: *align(4:8:4) u24) *P32 {
    return @fieldParentPtr("b", p);
}
comptime { _ = &parentOf; }
```

`zig build-obj -fno-emit-bin -OReleaseSafe -target x86_64-linux -mcpu=baseline parent.zig`.
Evidence: air2lean's patched compilers (`zig-patch/`, Debug builds; the only other changes are an
AIR export hook that returns at once without `ZIG_AIR_JSON_DIR` and a Sema change to `for`
length checks) abort with the environment variable unset. The stack trace is not available
(stack tracing is off in these builds), so the assertion's location is open.
