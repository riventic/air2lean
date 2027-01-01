//! `==` and `!=` of packed structs (`Sem.packedEq`, `Air2Lean/CertPackedEq.lean`): the structure's own equality where
//! every bit is determined, else `Zig.Packed.eq?`. `test_lean.py`'s `check_compares` elaborates the certificates.
//! `compares016.zig` has the `switch` on one, which Zig has from 0.16 on.

const Kind = enum(u3) { low, mid, high };
const Mode = enum(u2) { off, on, _ };

const In = packed struct(u6) { kind: Kind, mode: Mode, flag: bool };
const P = packed struct(u24) { low: i7, in: In, rest: u11 };
/// With bits that a NaN leaves undetermined.
const R = packed struct(u24) { low: u8, ratio: f16 };
const Choice = packed struct(u16) { rest: u8, last: packed union { count: u8, delta: i8 } };

pub fn same(a: P, b: P) bool {
    return a == b;
}
pub fn differ(a: P, b: P) bool {
    return a != b;
}
pub fn sameRatio(a: R, b: R) bool {
    return a == b;
}
pub fn differRatio(a: R, b: R) bool {
    return a != b;
}
/// A constant operand.
pub fn isStart(a: P) bool {
    return a == P{ .low = -1, .in = .{ .kind = .mid, .mode = .on, .flag = true }, .rest = 5 };
}
pub fn isHalf(a: R) bool {
    return a == R{ .low = 1, .ratio = 0.5 };
}
/// Through memory, and as a condition.
pub fn advance(p: *P, from: P, to: P) bool {
    if (p.* != from) return false;
    p.* = to;
    return true;
}
pub fn advanceRatio(p: *R, from: R, to: R) bool {
    if (p.* != from) return false;
    p.* = to;
    return true;
}

/// A packed struct with a packed union, whose bits can be undefined.
pub fn sameChoice(a: Choice, b: Choice) bool {
    return a == b;
}

comptime {
    _ = &same;
    _ = &differ;
    _ = &sameRatio;
    _ = &differRatio;
    _ = &isStart;
    _ = &isHalf;
    _ = &advance;
    _ = &advanceRatio;
    _ = &sameChoice;
}
