//! A write into one field of an `extern` or `packed` union keeps the bytes of the union that the
//! write does not cover, even where they are not a value of the written field's type
//! (docs/architecture-audit/2026-12-17-union-field-write-default.md). Every function compiles on
//! Zig 0.14.1, 0.15.2, 0.16.0 and 0.17.1 (`README.md`).

/// An `extern struct` with a `bool`: a byte other than 0 or 1 at `flag` is not a value of it.
pub const W = extern struct { lo: u32, flag: bool, rest: [3]u8 };
pub const U = extern union { q: u64, w: W };

/// `u.w.lo = v` over `x`: the bytes 4 to 7 of `x` stay, `flag` (byte 4) or not a `bool`.
pub fn externByte(x: u64, v: u32) u64 {
    var u: U = .{ .q = x };
    u.w.lo = v;
    return u.q;
}

/// The same write through a pointer to the field.
pub fn externPtrField(x: u64, v: u32) u64 {
    var u: U = .{ .q = x };
    const w = &u.w;
    w.lo = v;
    return u.q;
}

/// A write two levels down, `u.w.inner.x`, behind a `bool` that is not one.
pub const N = extern union {
    q: u64,
    w: extern struct { flag: bool, pad: [3]u8, inner: extern union { x: u32, y: i32 } },
};

pub fn externNested(x: u64, v: u32) u64 {
    var u: N = .{ .q = x };
    u.w.inner.x = v;
    return u.q;
}

/// A field after padding: the padding bytes 1 to 3 keep their values.
pub const Q = extern union { q: u64, w: extern struct { a: u8, b: u32 } };

pub fn externPadding(x: u64, v: u8) u64 {
    var u: Q = .{ .q = x };
    u.w.a = v;
    return u.q;
}

/// The finding's counterexample: `hi` is the upper half of the address of `x`, so the result is 0.
pub const P = extern union { p: *const u8, w: extern struct { lo: u32, hi: u32 } };

pub fn externPointer(v: u32) u32 {
    var x: u8 = 1;
    var u: P = .{ .p = &x };
    u.w.lo = v;
    return u.w.hi ^ @as(u32, @truncate(@intFromPtr(&x) >> 32));
}

/// The union as a field of a struct local, written through both.
pub const S = extern struct { tag: u8, u: U };

pub fn inStruct(x: u64, v: u32) u64 {
    var s: S = .{ .tag = 1, .u = .{ .q = x } };
    s.u.w.lo = v;
    return s.u.q;
}

/// A copy of a union read through a pointer, written in part and stored back (`v.w.lo = …`).
pub fn copyBack(p: *U, v: u32) void {
    var c = p.*;
    c.w.lo = v;
    p.* = c;
}

pub fn viaCopy(x: u64, v: u32) u64 {
    var u: U = .{ .q = x };
    copyBack(&u, v);
    return u.q;
}

/// A packed union whose packed-struct field has an exhaustive enum: the bits `5` are not one.
pub const E = enum(u8) { a, b };
pub const PS = packed struct { lo: u8, e: E };
pub const PU = packed union { b: u16, s: PS };

/// The write to `s.lo` keeps the high byte `x` of `b`.
pub fn packedByte(x: u16, v: u8) u16 {
    var u: PU = .{ .b = x };
    u.s.lo = v;
    return u.b;
}

/// A packed struct field at a bit offset that is not a byte boundary.
pub const PS2 = packed struct { a: u3, e: enum(u5) { a, b }, c: u8 };
pub const PU2 = packed union { b: u16, s: PS2 };

pub fn packedBits(x: u16, v: u8) u16 {
    var u: PU2 = .{ .b = x };
    u.s.c = v;
    return u.b;
}

/// The payload and error code occupy distinct halves of this storage.
/// Both fields have the alignment of the payload, so recovery needs no extra alignment.
pub const ErrorView = extern union { s: extern struct { a: u32, b: u32 }, words: [2]u32 };

fn writePayload(ptr: *anyopaque, v: u32) void {
    const u: *ErrorView = @ptrCast(@alignCast(ptr));
    var c = u.*;
    c.s.a = v;
    u.* = c;
}

pub fn errorKept(v: u32) u8 {
    var e: anyerror!u32 = error.Busy;
    writePayload(@ptrCast(&e), v);
    _ = e catch |err| return if (err == error.Busy) 1 else 2;
    return 0;
}

comptime {
    _ = &errorKept;
    _ = &externByte;
    _ = &externPtrField;
    _ = &externNested;
    _ = &externPadding;
    _ = &externPointer;
    _ = &inStruct;
    _ = &viaCopy;
    _ = &packedByte;
    _ = &packedBits;
}
