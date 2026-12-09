//! Rejected (L08): `@fieldParentPtr` to a packed struct. The LLVM backend computes another
//! address than the struct's on Zig 0.14.1, 0.15.2, 0.16.0 and 0.17.1, from a bit-pointer and
//! from a byte pointer (docs/upstream/field-parent-ptr-packed.md). Exported for 0.14.1 and
//! 0.17.1; the patched 0.15.2 and 0.16.0 compilers (Debug builds) stop at an assertion on it.
pub const P = packed struct(u32) { a: u4, b: u8, c: u4, d: u16 };
pub const Q = packed struct(u32) { a: u8, b: u8, c: u16 };

/// A bit-pointer at bit 4 (every version).
pub fn parentOfBits(p: *align(4:4:4) u8) *P {
    return @fieldParentPtr("b", p);
}

/// A byte-aligned field: a byte pointer up to 0.15.2, a bit-pointer from 0.16.0. A runtime
/// operand: of `&q.a` itself Sema folds the parent to `&q`.
var q: Q = .{ .a = 1, .b = 2, .c = 3 };
pub fn parentOfByte(p: @TypeOf(&q.a)) *Q {
    return @fieldParentPtr("a", p);
}

comptime {
    _ = &parentOfBits;
    _ = &parentOfByte;
}
