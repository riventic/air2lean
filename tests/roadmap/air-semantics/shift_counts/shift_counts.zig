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
    _ = &leftLanes;
    _ = &rightLanes;
    _ = &setExtern;
    _ = &setWhole;
    _ = &setPacked;
    _ = &right;
}
