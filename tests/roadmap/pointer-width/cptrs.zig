//! T02: C and `allowzero` pointers as values at both pointer widths. Each pointer is made from an
//! address (`@ptrFromInt`) or from a local, used as a value (compared, offset, converted to and
//! from an optional, dereferenced), and never stored in memory itself; each function returns what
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

comptime {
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
