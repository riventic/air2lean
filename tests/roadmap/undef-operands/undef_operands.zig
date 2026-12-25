//! Source of `air/0.16.0` (README.md; exports.json).
const Pair = struct { a: u32, b: u32 };
const Rec = struct { len: u8, buf: [3]u16 };
var rec: Rec = .{ .len = 0, .buf = .{ 0, 0, 0 } };
// Comptime-known values, so that each store is one store of a partly `undefined` constant (a
// literal at the store is split into one store per field).
const pair: Pair = .{ .a = 1, .b = undefined };
const rec_value: Rec = .{ .len = 2, .buf = .{ 1, undefined, 3 } };

pub fn localA() u32 {
    var s: Pair = pair;
    _ = &s;
    return s.a;
}
pub fn localB() u32 {
    var s: Pair = pair;
    _ = &s;
    return s.b;
}
pub fn storePair(p: *Pair) void {
    p.* = pair;
}
pub fn recLen() u8 {
    rec = rec_value;
    return rec.len;
}
pub fn recMid() u16 {
    rec = rec_value;
    return rec.buf[1];
}

comptime {
    _ = &localA;
    _ = &localB;
    _ = &storePair;
    _ = &recLen;
    _ = &recMid;
}
