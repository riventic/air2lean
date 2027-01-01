//! Shifts of integers whose width is not a power of two, with and without Sema's check of the count
//! (`Air2Lean/SemShift.lean`), and the tag of an `extern` or `packed` union, which an old AIR sets.
//! `shift_certificates.py` elaborates the certificates.

/// Sema's check is before the shift.
pub fn left(x: u24, c: u5) u24 {
    return x << c;
}
pub fn leftSigned(x: i40, c: u6) i40 {
    return x << c;
}
/// Two widths, each with its own check.
pub fn leftTwice(x: u24, y: u40, c: u5, d: u6) u40 {
    const a = x << c;
    return (y << d) ^ a;
}
/// One of two paths is checked.
pub fn mixed(x: u24, c: u5, flag: bool) u24 {
    if (flag) {
        @setRuntimeSafety(false);
        return x << c;
    }
    return x << c;
}
/// The check of `c` says nothing of `d`.
pub fn otherCount(x: u24, c: u5, d: u5) u24 {
    const y = x << c;
    {
        @setRuntimeSafety(false);
        return y << d;
    }
}
/// No check: both sides check the count themselves.
pub fn leftUnsafe(x: u24, c: u5) u24 {
    @setRuntimeSafety(false);
    return x << c;
}
pub fn rightUnsafe(x: i24, c: u5) i24 {
    @setRuntimeSafety(false);
    return x >> c;
}
/// In memory, and in a loop.
pub fn leftStored(p: *u24, c: u5) void {
    p.* = p.* << c;
}
pub fn leftLoop(x: u24, n: u5) u24 {
    var r = x;
    var i: u5 = 0;
    while (i < n) : (i += 1) r ^= x << i;
    return r;
}
/// With calls: the proof that the generated function ends only where the semantics does has the check too.
pub fn leftCalled(x: u24, c: u5) u24 {
    return left(x, 1) << c;
}
pub fn leftDown(x: u24, c: u5) u24 {
    if (c == 0) return x;
    return leftDown(x, c - 1) << c;
}
pub fn leftLoopCalls(x: u24, n: u5) u24 {
    var r = x;
    var i: u5 = 0;
    while (i < n) : (i += 1) r ^= left(x, i) << i;
    return r;
}
/// With a slice, and with an atomic operation.
pub fn leftItems(xs: []const u32, c: u5) u24 {
    var r: u24 = 0;
    for (xs) |x| r ^= @as(u24, @truncate(x)) << c;
    return r;
}
pub fn xorItems(xs: []const u24) u24 {
    var r: u24 = 0;
    for (xs) |x| r ^= x;
    return r;
}
pub fn leftAtomic(p: *u32, x: u24, c: u5) u24 {
    @atomicStore(u32, p, 1, .release);
    return x << c;
}
/// Lane by lane. (The lanes of the constant in Sema's check have no certificate yet.)
pub fn leftLanes(x: @Vector(2, u24), c: @Vector(2, u5)) @Vector(2, u24) {
    @setRuntimeSafety(false);
    return x << c;
}
pub fn rightLanes(x: @Vector(2, i24), c: @Vector(2, u5)) @Vector(2, i24) {
    @setRuntimeSafety(false);
    return x >> c;
}

const Word = extern union { whole: u32, half: u16 };
const Bits = packed union { whole: u32, signed: i32 };
pub fn setExtern(p: *Word, v: u16) void {
    p.* = .{ .half = v };
}
pub fn setWhole(p: *Word, v: u32) void {
    p.* = .{ .whole = v };
}
pub fn setPacked(p: *Bits, v: i32) void {
    p.* = .{ .signed = v };
}

// Outside.
/// The check is after the shift: a count out of range is illegal in the semantics and a panic in the generated code.
pub fn right(x: u24, c: u5) u24 {
    return x >> c;
}

comptime {
    _ = &left;
    _ = &leftSigned;
    _ = &leftTwice;
    _ = &mixed;
    _ = &otherCount;
    _ = &leftUnsafe;
    _ = &rightUnsafe;
    _ = &leftStored;
    _ = &leftLoop;
    _ = &leftCalled;
    _ = &leftDown;
    _ = &leftLoopCalls;
    _ = &leftItems;
    _ = &xorItems;
    _ = &leftAtomic;
    _ = &leftLanes;
    _ = &rightLanes;
    _ = &setExtern;
    _ = &setWhole;
    _ = &setPacked;
    _ = &right;
}
