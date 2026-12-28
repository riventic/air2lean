//! Accesses through pointers whose type names bits (`Sem.place?`): one function per certificate rule
//! (`Air2Lean/CertPlace.lean`) and kind of type, and packed structs as values and in memory
//! (`Air2Lean/CertPacked.lean`). The backing integers have 24 bits in 4 bytes, so Zig 0.17
//! accesses the host with its padding at big endian (`Zig.loadBitsExt`). Exported at both byte orders and
//! both pointer widths (exports.json); `test_lean.py`'s `check_places` elaborates the certificates.

const Kind = enum(u3) { low, mid, high };
const Mode = enum(u2) { off, on, _ };

const P = packed struct(u24) { flag: bool, kind: Kind, mode: Mode, count: u5, delta: i6, rest: u7 };
const F = packed struct(u24) { low: u4, ratio: f16, high: u4 };
const Inner = packed struct(u13) { c: u4, d: u9 };
const Outer = packed struct(u24) { x: u3, in: Inner, y: u8 };
const first: P = .{ .flag = true, .kind = .mid, .mode = .on, .count = 9, .delta = -3, .rest = 65 };
const second: P = .{ .flag = false, .kind = .high, .mode = @enumFromInt(3), .count = 1, .delta = 2, .rest = 0 };
const Choice = packed struct(u24) { rest: u16, last: packed union { count: u8, delta: i8 } };

/// A bit-pointer as a value in memory.
const CountPtr = blk: {
    var p: P = undefined;
    break :blk @TypeOf(&p.count);
};

pub fn getFlag(p: *const P) bool {
    return p.flag;
}
pub fn getKind(p: *const P) Kind {
    return p.kind;
}
pub fn getMode(p: *const P) Mode {
    return p.mode;
}
pub fn getCount(p: *const P) u5 {
    return p.count;
}
pub fn getDelta(p: *const P) i6 {
    return p.delta;
}
pub fn getRatio(p: *const F) f16 {
    return p.ratio;
}

pub fn setFlag(p: *P, v: bool) void {
    p.flag = v;
}
pub fn setKind(p: *P, v: Kind) void {
    p.kind = v;
}
pub fn setHigh(p: *P) void {
    p.kind = .high;
}
pub fn setMode(p: *P, v: Mode) void {
    p.mode = v;
}
pub fn setCount(p: *P, v: u5) void {
    p.count = v;
}
/// A NaN has no determined bits.
pub fn setRatio(p: *F, v: f16) void {
    p.ratio = v;
}
pub fn forgetCount(p: *P) void {
    p.count = undefined;
}

/// From one bit-pointer to another.
pub fn setInner(p: *Outer, v: u9) void {
    const q = &p.in;
    q.d = v;
}
/// Through a bit-pointer that memory holds.
pub fn heldCount(q: *const CountPtr) u5 {
    return q.*.*;
}

pub fn getLane(p: *const @Vector(5, u3)) u3 {
    const q = &p[1];
    return q.*;
}
pub fn setLane(p: *@Vector(5, u3), v: u3) void {
    p[1] = v;
}
pub fn setBoolLane(p: *@Vector(5, bool), v: bool) void {
    p[3] = v;
}
/// A NaN leaves the lane undefined (`Zig.writeLane`).
pub fn setFloatLane(p: *@Vector(4, f32), v: f32) void {
    p[2] = v;
}

/// A packed struct in a packed struct: its bits, and its backing integer in memory.
pub fn moveInner(p: *Outer, q: *const Outer) void {
    p.in = q.in;
}
pub fn wholeInner(p: *const Outer) Inner {
    return p.in;
}
pub fn getOuter(p: *const Outer) Outer {
    return p.*;
}
/// Bits that are no value of the enum: illegal behaviour.
pub fn getParts(p: *const P) P {
    return p.*;
}
pub fn setParts(p: *P, v: P) void {
    p.* = v;
}
/// The bytes of a NaN are not determined.
pub fn setRatios(p: *F, v: F) void {
    p.* = v;
}
/// Constants that are written as their backing integers.
pub fn firstParts(p: *P) P {
    p.* = first;
    return second;
}
/// A packed struct as an argument and as the result of a call.
pub fn copyParts(p: *P, q: *const P) void {
    setParts(p, getParts(q));
}

/// Not certified: a packed struct with a packed union.
pub fn getChoice(p: *const Choice) Choice {
    return p.*;
}

comptime {
    _ = &getFlag;
    _ = &getKind;
    _ = &getMode;
    _ = &getCount;
    _ = &getDelta;
    _ = &getRatio;
    _ = &setFlag;
    _ = &setKind;
    _ = &setHigh;
    _ = &setMode;
    _ = &setCount;
    _ = &setRatio;
    _ = &forgetCount;
    _ = &setInner;
    _ = &heldCount;
    _ = &getLane;
    _ = &setLane;
    _ = &setBoolLane;
    _ = &setFloatLane;
    _ = &moveInner;
    _ = &wholeInner;
    _ = &getOuter;
    _ = &getParts;
    _ = &setParts;
    _ = &setRatios;
    _ = &firstParts;
    _ = &copyParts;
    _ = &getChoice;
}
