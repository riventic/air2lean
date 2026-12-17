//! Tuples in memory (L07, docs/aggregate-casts.md §Tuples in memory): stored, loaded, addressed
//! by field, passed by pointer, and held by a struct, an array, an optional and a tagged union.
//! A tuple keeps its fields in declaration order (unlike an `auto` struct), which `byteAt` reads
//! back. Every function compiles on Zig 0.14.1, 0.15.2, 0.16.0 and 0.17.1 (`README.md`).

/// 12 bytes: offsets 0, 4, 8 (the `auto` struct of the same fields is 8 bytes at 4, 0, 5).
pub const T3 = struct { u8, u32, u8 };
pub const P = struct { u16, u64 };
pub const Nested = struct { u8, struct { u16, u64 } };
/// A zero-bit field (a comptime field before Zig 0.16).
pub const Zb = struct { u8, void, u16 };
pub const Holder = struct { tag: u8, pair: struct { u16, u32 } };
pub const U = union(enum) { none, pair: struct { ?u16, u64 } };
/// The shape of `std.Io.Operation.Result`'s payloads: an optional error and a count.
pub const R = struct { ?error{ A, B }, usize };
pub const S = struct { u8, []const u8 };

var g3: T3 = .{ 0, 0, 0 };
var gn: Nested = .{ 0, .{ 0, 0 } };
var gz: Zb = .{ 0, {}, 0 };
var gh: Holder = .{ .tag = 0, .pair = .{ 0, 0 } };
var ga: [3]P = .{ .{ 0, 0 }, .{ 0, 0 }, .{ 0, 0 } };
var go: ?P = null;
var gu: U = .none;
var ge: R = .{ null, 0 };
var gs: S = .{ 0, "" };
const word = [_]u8{ 0x10, 0x20, 0x30, 0x40 };

/// A whole tuple stored and loaded.
pub fn storeLoad(a: u8, b: u32, c: u8) u32 {
    g3 = .{ a, b, c };
    const t = g3;
    return t[1] +% t[0] +% t[2];
}

/// Byte `i` of a stored tuple's image (not a padding byte: 0, 4-8).
pub fn byteAt(a: u8, b: u32, c: u8, i: usize) u8 {
    g3 = .{ a, b, c };
    const bytes: *const [12]u8 = @ptrCast(&g3);
    return bytes[i];
}

/// A field pointer into a stored tuple.
pub fn fieldPtr(b: u32) u32 {
    g3 = .{ 1, b, 2 };
    const p = &g3[1];
    p.* +%= 5;
    return g3[1];
}

fn sumPtr(t: *const P) u64 {
    return t[0] + t[1];
}

/// A tuple passed by pointer.
pub fn byPointer(a: u16, b: u64) u64 {
    var t: P = .{ a, b };
    const q: *volatile P = &t;
    return sumPtr(@volatileCast(q));
}

/// A tuple field of a tuple, addressed through a field pointer.
pub fn nested(a: u8, b: u16, c: u64) u64 {
    gn = .{ a, .{ b, c } };
    const q = &gn[1];
    return gn[0] + q[0] + q[1];
}

/// A zero-bit field between two fields with storage.
pub fn zeroBit(a: u8, b: u16) u16 {
    gz = .{ a, {}, b };
    return gz[0] + gz[2];
}

/// A tuple field of a struct.
pub fn inStruct(a: u16, b: u32) u32 {
    gh = .{ .tag = 7, .pair = .{ a, b } };
    return gh.pair[1] -% gh.pair[0] +% gh.tag;
}

/// Tuples as array items.
pub fn inArray(a: u16, b: u64) u64 {
    ga[0] = .{ a, b };
    ga[1] = .{ a +% 1, b +% 1 };
    ga[2] = .{ a +% 2, b +% 2 };
    return ga[2][0] + ga[1][1];
}

/// A tuple as an optional payload.
pub fn optional(a: u16, b: u64) u64 {
    go = .{ a, b };
    if (go) |t| return t[1] -% t[0];
    return 0;
}

/// A tuple as a tagged union's payload, with an optional field.
pub fn unionPayload(a: u16, b: u64) u64 {
    gu = .{ .pair = .{ a, b } };
    switch (gu) {
        .pair => |t| return (t[0] orelse 0) + t[1],
        .none => return 0,
    }
}

/// An optional error and a count, as std's I/O results are.
pub fn errPair(fail: bool, n: usize) usize {
    ge = .{ if (fail) error.B else null, n };
    return if (ge[0]) |_| 0 else ge[1];
}

/// A slice field.
pub fn sliceField(i: usize) u8 {
    gs = .{ 1, &word };
    return gs[1][i] +% gs[0];
}

comptime {
    _ = &storeLoad;
    _ = &byteAt;
    _ = &fieldPtr;
    _ = &byPointer;
    _ = &nested;
    _ = &zeroBit;
    _ = &inStruct;
    _ = &inArray;
    _ = &optional;
    _ = &unionPayload;
    _ = &errPair;
    _ = &sliceField;
}
