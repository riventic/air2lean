//! Tuples and structs with comptime fields, and Sema's in-memory coercions of values that hold
//! errors (L07, docs/aggregate-casts.md §Tuples in memory, §In-memory coercions). Every function
//! compiles on Zig 0.14.1, 0.15.2, 0.16.0 and 0.17.1 (`README.md`).

/// 4 bytes: the `u8` at 0, the `u16` at 2. The comptime field has no storage.
pub const C = struct { u8, comptime u32 = 5, u16 };
/// No padding after a runtime field: the self-hosted backends of 0.14.1 and 0.15.2 misplace such a
/// constant's fields (docs/upstream/stage2-comptime-tuple-constant.md).
pub const D = struct { u16, comptime u32 = 5, u16 };
/// An `auto` struct with a comptime field: 4 bytes, `b` at 0 and `a` at 2.
pub const Cfg = struct { a: u8, comptime k: u32 = 7, b: u16 };
/// A field of a type with one value after a comptime field, and a tuple of comptime fields only.
pub const Mixed = struct { comptime u64 = 1 << 40, void, struct { comptime u8 = 3 }, u16 };

var gc: C = .{ 0, 5, 0 };
var gcfg: Cfg = .{ .a = 0, .b = 0 };
var gm: Mixed = .{ 1 << 40, {}, .{3}, 9 };
var ga: [2]D = .{ .{ 1, 5, 2 }, .{ 3, 5, 4 } };
var go: ?C = null;

pub fn comptimeTuple(a: u8, b: u16) u32 {
    gc = .{ a, 5, b };
    const t = gc;
    return t[0] + t[1] + t[2];
}

/// Byte `i` of a stored tuple's image (not a padding byte: 0, 2, 3).
pub fn comptimeByteAt(a: u8, b: u16, i: usize) u8 {
    gc = .{ a, 5, b };
    const bytes: *const [4]u8 = @ptrCast(&gc);
    return bytes[i];
}

/// The pointers are parameters: Sema folds a field pointer into a global.
noinline fn bumpItem(t: *C) void {
    const p = &t[2];
    p.* +%= 5;
}

/// The runtime field after the comptime one, by field pointer.
pub fn comptimeFieldPtr(b: u16) u16 {
    gc = .{ 1, 5, b };
    bumpItem(&gc);
    return gc[2];
}

noinline fn bumpField(s: *Cfg) void {
    const p = &s.b;
    p.* +%= 1;
}

pub fn comptimeStruct(a: u8, b: u16) u32 {
    gcfg = .{ .a = a, .b = b };
    bumpField(&gcfg);
    const v = gcfg;
    return v.a + v.k + v.b;
}

noinline fn parent(p: *u16) *Cfg {
    return @fieldParentPtr("b", p);
}

/// `@fieldParentPtr` over the runtime field after the comptime one.
pub fn comptimeParent(a: u8, b: u16) u32 {
    gcfg = .{ .a = a, .b = b };
    const s = parent(&gcfg.b);
    return s.a + s.b;
}

pub fn comptimeMixed(x: u16) u64 {
    gm[3] +%= x;
    return gm[0] + gm[2][0] + gm[3];
}

/// Array items, and the constant items of `ga`.
pub fn comptimeArray(i: usize, b: u16) u32 {
    ga[0][2] = b;
    return ga[i][0] + ga[i][1] + ga[i][2];
}

pub fn comptimeOptional(a: u8, b: u16) u32 {
    go = .{ a, 5, b };
    if (go) |t| return t[0] + t[1] + t[2];
    return 0;
}

noinline fn sum(args: anytype) u32 {
    const p = &args;
    return p[0] + p[1] + p[2];
}

/// The type of a literal with comptime-known items: `struct { comptime comptime_int = 5, u32,
/// comptime comptime_int = 6 }`.
pub fn literal(x: u32) u32 {
    return sum(.{ 5, x, 6 });
}

pub const Small = error{ Odd, Big };
pub const Large = error{ Big, Other, Odd };
/// The shape of `std.Io.Operation.Result`'s payloads: an optional error and a count.
pub const Counted = struct { ?Small, usize };

var gx: u32 = 0;
var ge: ?Small = null;
var gt: Counted = .{ null, 0 };

noinline fn check(x: u32) Small!u32 {
    if (x & 1 == 1) return error.Odd;
    if (x > 100) return error.Big;
    return x + 1;
}

/// `E1!T` into `E2!T`.
noinline fn widen(x: u32) Large!u32 {
    return check(x);
}

pub fn coerceUnion(x: u32) u32 {
    gx = x;
    return widen(gx) catch |e| switch (e) {
        error.Odd => 1000,
        error.Big => 2000,
        error.Other => 3000,
    };
}

noinline fn first(x: u32) ?Small {
    return if (x & 1 == 1) error.Odd else null;
}

/// `?E1` into `?E2`.
pub fn coerceOptional(x: u32) u32 {
    ge = first(x);
    const e: ?Large = ge;
    return if (e) |v| (if (v == error.Odd) 1 else 2) else 0;
}

const Buf = struct { bytes: [4]u8, len: usize };

noinline fn window(b: *Buf, n: usize) Small![]u8 {
    if (n > b.len) return error.Big;
    return b.bytes[0..n];
}

/// `E1![]u8` into `E2![]const u8`: the error set and the payload both change.
noinline fn view(b: *Buf, n: usize) Large![]const u8 {
    return window(b, n);
}

pub fn coercePayload(n: usize) usize {
    var b: Buf = .{ .bytes = .{ 1, 2, 3, 4 }, .len = 4 };
    const s = view(&b, n) catch return 99;
    return s.len;
}

/// A tuple with an optional error into one with more errors.
pub fn coerceTuple(x: u32) usize {
    gt = .{ first(x), x };
    const t: struct { ?Large, usize } = gt;
    return if (t[0]) |_| 100 + t[1] else t[1];
}

comptime {
    _ = &comptimeTuple;
    _ = &comptimeByteAt;
    _ = &comptimeFieldPtr;
    _ = &comptimeStruct;
    _ = &comptimeParent;
    _ = &comptimeMixed;
    _ = &comptimeArray;
    _ = &comptimeOptional;
    _ = &literal;
    _ = &coerceUnion;
    _ = &coerceOptional;
    _ = &coercePayload;
    _ = &coerceTuple;
}
