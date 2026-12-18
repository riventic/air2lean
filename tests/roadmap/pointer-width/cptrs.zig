//! T02: C and `allowzero` pointers as values at both pointer widths. Each pointer is made from an
//! address (`@ptrFromInt`) or from a local, used as a value (compared, offset, converted to and
//! from an optional, dereferenced) and stored in memory (struct fields, array items, a local whose
//! bytes are zeroed, a nullable slice); each function returns what
//! native code and the model must agree on: address zero is a value (`null` for a C pointer),
//! offsets scale by the item size and the addresses are `usize`s of the target's width.
//! `cptrs_native.zig` prints each case; `PointerWidth/CPtrs/*/*/Lines.lean` prints the model's.

/// A C pointer from an address: address zero is `null`.
pub fn cIsNull(a: usize) bool {
    const p: [*c]const u8 = @ptrFromInt(a);
    return p == null;
}

/// A C pointer to a 4-aligned type from an address: zero is `null`; a misaligned address is
/// illegal behaviour (ReleaseSafe panics).
pub fn cWordIsNull(a: usize) bool {
    const p: [*c]const u32 = @ptrFromInt(a);
    return p == null;
}

/// A C pointer into a local array offset by `n` items (at most 4): the distance is `2n` bytes,
/// and the item is read through it. (Arithmetic on a pointer made from an address is outside the
/// model: it is `.illegal`, as no object is there.)
pub fn cAddDiff(n: usize) usize {
    var a: [5]u16 = .{ 10, 11, 12, 13, 14 };
    const p: [*c]u16 = &a;
    const q = p + n;
    return (@intFromPtr(q) - @intFromPtr(p)) * 100 + q[0];
}

/// A C pointer at the end of a local array moved back `n` items of 4 bytes (at most 4).
pub fn cSubDiff(n: usize) usize {
    var a: [4]u32 = .{ 20, 21, 22, 23 };
    const p: [*c]u32 = &a;
    const end = p + 4;
    const q = end - n;
    return (@intFromPtr(end) - @intFromPtr(q)) * 100 + (if (n == 0) 0 else q[0]);
}

/// Two C pointers compared: 1 if equal, 2 if `a`'s is lower, 4 if `b` is null (bits).
pub fn cCompare(a: usize, b: usize) u8 {
    const p: [*c]const u8 = @ptrFromInt(a);
    const q: [*c]const u8 = @ptrFromInt(b);
    var r: u8 = 0;
    if (p == q) r |= 1;
    if (p < q) r |= 2;
    if (q == null) r |= 4;
    return r;
}

/// An `allowzero` single pointer from an address: zero is a value, and its address is zero.
pub fn azAddr(a: usize) usize {
    const p: *allowzero const u32 = @ptrFromInt(a);
    return @intFromPtr(p);
}

/// An `allowzero` many pointer into a local array offset by `i` bytes and read.
pub fn azManyItem(i: usize) u8 {
    var a: [3]u8 = .{ 7, 8, 9 };
    const p: [*]allowzero u8 = &a;
    return (p + i)[0];
}

/// A C pointer to an optional many pointer: address zero is `null` (`maxInt(usize)` here).
pub fn cToOptional(a: usize) usize {
    const p: [*c]const u8 = @ptrFromInt(a);
    const o: ?[*]const u8 = p;
    return if (o) |q| @intFromPtr(q) else ~@as(usize, 0);
}

/// An optional pointer to a C pointer: `null` is address zero.
pub fn cFromOptional(some: bool, a: usize) usize {
    const o: ?*const u8 = if (some) @ptrFromInt(a) else null;
    const p: [*c]const u8 = o;
    return @intFromPtr(p);
}

/// An optional pointer's address: `null` is zero.
pub fn optAddr(some: bool, a: usize) usize {
    const o: ?*const u16 = if (some) @ptrFromInt(a) else null;
    return @intFromPtr(o);
}

/// A C pointer to a local, dereferenced and indexed (read and written through).
pub fn cDeref(x: u32) u32 {
    var v: [3]u32 = .{ x, x +% 1, x +% 2 };
    const p: [*c]u32 = &v;
    p[1] +%= 10;
    p.* = p[2] ^ p[1];
    return v[0] +% v[1];
}

/// A C pointer to a local converted to a single pointer (non-null: no panic) and read.
pub fn cUnwrap(x: u16) u16 {
    var v: u16 = x;
    const p: [*c]u16 = &v;
    const q: *u16 = p;
    return q.* +% 1;
}

// In memory: C and `allowzero` pointers stored in struct fields, array items and locals, and read
// back. A pointer occupies the target's pointer width; `null` (address zero) is that many zero
// bytes, and zero bytes from any source read back as `null`.

/// A C pointer and a `u32` in an extern struct (8 bytes on wasm32, 16 on x86_64) in memory (a
/// byte view reads `n`'s low byte after the pointer): stored, `n` updated, both read back.
/// 1000 * size + 100 * (null) + 10 * (byte of n) + n.
const CBox = extern struct { p: [*c]const u8, n: u32 };

pub fn cStored(a: usize) usize {
    var b: CBox = .{ .p = @ptrFromInt(a), .n = 7 };
    b.n += 1;
    const bytes: *const [@sizeOf(CBox)]u8 = @ptrCast(&b);
    return @sizeOf(CBox) * 1000 + @as(usize, @intFromBool(b.p == null)) * 100 +
        @as(usize, bytes[@offsetOf(CBox, "n")]) * 10 + b.n;
}

/// An array of two C pointers into a local array, the second stored from the first offset by
/// `i` items (at most 2) and dereferenced; the first's null test. 100 * (non-null) + item.
pub fn cArrayDeref(i: usize) u16 {
    var a: [3]u16 = .{ 5, 6, 7 };
    var ps: [2][*c]u16 = .{ &a, null };
    ps[1] = ps[0] + i;
    return @as(u16, @intFromBool(ps[0] != null)) * 100 + ps[1][0];
}

/// A C pointer local whose bytes are set to zero through a byte view: it reads back as `null`.
pub fn cZeroedIsNull() bool {
    var p: [*c]u8 = undefined;
    const bytes: *[@sizeOf([*c]u8)]u8 = @ptrCast(&p);
    @memset(bytes, 0);
    return p == null;
}

/// An `allowzero` single pointer in an extern struct after a byte (8 bytes on wasm32, 16 on
/// x86_64): its address read back, plus the size and the byte.
const AzBox = extern struct { tag: u8, p: *allowzero const u32 };

pub fn azStored(a: usize) usize {
    var b: AzBox = .{ .tag = 1, .p = @ptrFromInt(a) };
    b.tag += 1;
    const bytes: *const [@sizeOf(AzBox)]u8 = @ptrCast(&b);
    return @intFromPtr(b.p) +% @sizeOf(AzBox) * 10 +% b.tag +% @as(usize, bytes[0]) * 100;
}

/// A slice of an `allowzero` many pointer from an address, stored in a local in memory and read
/// back: its address, plus 1000 * its length, plus 100 * the length's low byte read through a
/// byte view at the pointer width's offset (`n` at most 9).
pub fn azSliceStored(a: usize, n: usize) usize {
    const p: [*]allowzero const u8 = @ptrFromInt(a);
    var s: []allowzero const u8 = p[0..n];
    s = s[0 .. n / 2];
    const bytes: *const [@sizeOf([]allowzero const u8)]u8 = @ptrCast(&s);
    return @intFromPtr(s.ptr) +% s.len * 1000 +% @as(usize, bytes[@sizeOf(usize)]) * 100;
}

comptime {
    _ = &cStored;
    _ = &cArrayDeref;
    _ = &cZeroedIsNull;
    _ = &azStored;
    _ = &azSliceStored;
    _ = &cIsNull;
    _ = &cWordIsNull;
    _ = &cAddDiff;
    _ = &cSubDiff;
    _ = &cCompare;
    _ = &azAddr;
    _ = &azManyItem;
    _ = &cToOptional;
    _ = &cFromOptional;
    _ = &optAddr;
    _ = &cDeref;
    _ = &cUnwrap;
}
