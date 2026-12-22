//! Packed unions whose fields have padding bits (docs/architecture-audit/enc-exactness.md, BUG-4).
//! From Zig 0.17.1 a store through a field pointer writes the field's whole ABI integer, sign- or
//! zero-extended by the field's own type, and a load through one is poison unless the padding is
//! that extension. A field written with one signedness has no value when it is read with the other
//! one: x86_64 Debug code returns the padding (`0xffffffff` for a `u24`), other code may drop it.
//! Up to 0.16.0 LLVM ignores the padding. `native.zig` prints each case.
const std = @import("std");

const U7 = packed union { x: u7, i: i7 };
const U8 = packed union { x: u8, i: i8 };
const U24 = packed union { x: u24, i: i24 };
const U32 = packed union { x: u32, i: i32 };
const U33 = packed union { x: u33, i: i33 };
const E24 = enum(u24) { a = 5, _ };
const UE = packed union { e: E24, i: i24 };
const UB = packed union { b: bool, i: i1 };

var g24: U24 = undefined;

pub noinline fn signedThenUnsigned7(i: i7) u32 {
    var u: U7 = undefined;
    u.i = i;
    return u.x;
}

/// No padding: a value at every version.
pub noinline fn signedThenUnsigned8(i: i8) u32 {
    var u: U8 = undefined;
    u.i = i;
    return u.x;
}

pub noinline fn signedThenUnsigned24(i: i24) u32 {
    var u: U24 = undefined;
    u.i = i;
    return u.x;
}

pub noinline fn unsignedThenSigned24(x: u24) i32 {
    var u: U24 = undefined;
    u.x = x;
    return u.i;
}

/// No padding: a value at every version.
pub noinline fn signedThenUnsigned32(i: i32) u32 {
    var u: U32 = undefined;
    u.i = i;
    return u.x;
}

pub noinline fn signedThenUnsigned33(i: i33) u64 {
    var u: U33 = undefined;
    u.i = i;
    return u.x;
}

/// The union built from its field, not written into `undefined` memory.
pub noinline fn initThenUnsigned24(i: i24) u32 {
    const u: U24 = .{ .i = i };
    return u.x;
}

/// The same field written and read: a value at every version.
pub noinline fn sameField24(i: i24) i32 {
    var u: U24 = undefined;
    u.i = i;
    return u.i;
}

/// The whole union read as a value: Zig truncates it, so a value at every version.
pub noinline fn wholeCast24(i: i24) u32 {
    var u: U24 = undefined;
    u.i = i;
    return @as(u24, @bitCast(u));
}

pub noinline fn globalSignedThenUnsigned24(i: i24) u32 {
    g24.i = i;
    return g24.x;
}

fn write24(p: *U24, i: i24) void {
    p.i = i;
}

pub noinline fn pointerSignedThenUnsigned24(i: i24) u32 {
    var u: U24 = undefined;
    write24(&u, i);
    return u.x;
}

pub noinline fn signedThenEnum(i: i24) u32 {
    var u: UE = undefined;
    u.i = i;
    return @intFromEnum(u.e);
}

comptime {
    _ = &signedThenUnsigned7;
    _ = &signedThenUnsigned8;
    _ = &signedThenUnsigned24;
    _ = &unsignedThenSigned24;
    _ = &signedThenUnsigned32;
    _ = &signedThenUnsigned33;
    _ = &initThenUnsigned24;
    _ = &sameField24;
    _ = &wholeCast24;
    _ = &globalSignedThenUnsigned24;
    _ = &pointerSignedThenUnsigned24;
    _ = &signedThenEnum;
}
