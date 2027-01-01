//! Locals that are values, no memory blocks (`Sem.regAlloc`, docs/air-semantics.md §Locals): a written local that is
//! read through a const pointer, a `packed` struct that is set and read field by field, and a slice whose length is
//! read in place; and locals whose address something else sees, which stay blocks. Exported at both byte orders and both
//! pointer widths (exports.json); `local_certificates.py` checks the certificates.

const Half = extern struct { hi: u16, lo: u16 };
const Pair = struct { a: u32, half: Half };
const Kind = enum(u3) { low, mid, high, _ };
const Head = packed struct(u32) { on: bool, kind: Kind, count: u12, delta: i16 };
const Body = packed struct(u64) { tag: u5, head: Head, rest: u27 };
/// Three bytes, which a big-endian target of Zig 0.17 accesses as four (`extHostSize?`).
const Odd = packed struct(u24) { low: u4, mid: u9, high: u11 };

// (a) A written local, read through a const pointer. `p.*.a`, not `p.a`: from Zig 0.16 `p.a` reads `p` itself from a
// read-only copy, and storing the local's address there makes the local a block (docs/air-semantics.md §Locals).
pub fn constWhole(x: u32, y: u32) u32 {
    var v = x;
    v +%= y;
    const p: *const u32 = &v;
    return p.*;
}
pub fn constField(x: u32, y: u16) u32 {
    var v: Pair = .{ .a = x, .half = .{ .hi = y, .lo = 1 } };
    v.half.lo = y;
    const p: *const Pair = &v;
    return p.*.a +% p.*.half.lo;
}
/// The const pointer is one to a field.
pub fn constPart(x: u16, y: u16) u16 {
    var v: Pair = .{ .a = 1, .half = .{ .hi = x, .lo = y } };
    v.a = x;
    const p: *const Half = &v.half;
    return p.*.hi +% p.*.lo;
}
pub fn constOptional(x: u32, set: bool) u32 {
    var v: ?u32 = null;
    if (set) v = x;
    const p: *const ?u32 = &v;
    return p.* orelse 7;
}
/// A const pointer, and a write through the local after it.
pub fn constThenWrite(x: u32, y: u32) u32 {
    var v = x;
    const p: *const u32 = &v;
    const before = p.*;
    v = y;
    return before ^ p.*;
}

// (b) A `packed` struct, field by field.
pub fn packedSet(x: u32, n: u12) u32 {
    var h: Head = @bitCast(x);
    h.count = n;
    h.on = false;
    return @bitCast(h);
}
pub fn packedGet(h0: Head, d: i16) i16 {
    var h = h0;
    h.delta = d;
    return if (h.on) h.delta else h0.delta;
}
pub fn packedKind(h0: Head, k: Kind) Kind {
    var h = h0;
    h.kind = k;
    return h.kind;
}
pub fn packedNested(x: u64, n: u12, r: u27) u64 {
    var b: Body = @bitCast(x);
    b.head.count = n;
    b.rest = r;
    return @bitCast(b);
}
/// Field by field, then whole through a const pointer.
pub fn packedConst(n: u12, d: i16) u32 {
    var h: Head = .{ .on = true, .kind = .mid, .count = n, .delta = 0 };
    h.delta = d;
    const p: *const Head = &h;
    return @bitCast(p.*);
}
pub fn packedOdd(x: u24, m: u9) u24 {
    var o: Odd = @bitCast(x);
    o.mid = m;
    return @bitCast(o);
}

// (c) A slice whose length is read in place.
pub fn lenChosen(a: []const u8, b: []const u8, second: bool) usize {
    var s = a;
    if (second) s = b;
    return s.len;
}
pub fn lenConst(a: []const u32, b: []const u32, second: bool) usize {
    var s = a;
    if (second) s = b;
    const p: *const []const u32 = &s;
    return p.*.len;
}
pub fn lenCase(n: u8, second: bool) usize {
    const bytes: []const u8 = "abcdefgh";
    return lenChosen(bytes[0..n], bytes[0..3], second);
}

// Locals whose address is observable: blocks.
noinline fn sum(p: *const Pair) u32 {
    return p.a +% p.half.hi;
}
pub fn constPassed(x: u32) u32 {
    var v: Pair = .{ .a = x, .half = .{ .hi = 2, .lo = 3 } };
    v.half.hi = 4;
    return sum(&v);
}
pub fn constAddress(x: u32, y: u32) bool {
    var v = x;
    v +%= y;
    const p: *const u32 = &v;
    return @intFromPtr(p) % 4 == 0 and p.* == x;
}
pub fn constCompared(x: u32, q: *const u32) bool {
    var v = x;
    v +%= 1;
    const p: *const u32 = &v;
    return p == q;
}
/// The const pointer is cast back, and written through.
pub fn constWritten(x: u32, y: u32) u32 {
    var v = x;
    v +%= y;
    const p: *const u32 = &v;
    @constCast(p).* = 9;
    return v;
}
pub fn constOther(x: u32, y: u32) u8 {
    var v = x;
    v +%= y;
    const p: *const [4]u8 = @ptrCast(&v);
    return p[1];
}
noinline fn bump(p: *align(4:4:4) u12) void {
    p.* +%= 1;
}
pub fn packedPassed(h0: Head) u32 {
    var h = h0;
    h.on = true;
    bump(&h.count);
    return @bitCast(h);
}
pub fn lenWritten(a: []const u8, n: usize) usize {
    var s = a;
    s.len = n;
    return s.len;
}
pub fn itemsTaken(a: []const u8, b: []const u8, second: bool) bool {
    var s = a;
    if (second) s = b;
    const p: *const [*]const u8 = &s.ptr;
    return p.* == a.ptr;
}

comptime {
    _ = &constWhole;
    _ = &constField;
    _ = &constPart;
    _ = &constOptional;
    _ = &constThenWrite;
    _ = &packedSet;
    _ = &packedGet;
    _ = &packedKind;
    _ = &packedNested;
    _ = &packedConst;
    _ = &packedOdd;
    _ = &lenChosen;
    _ = &lenConst;
    _ = &lenCase;
    _ = &constPassed;
    _ = &constAddress;
    _ = &constCompared;
    _ = &constWritten;
    _ = &constOther;
    _ = &packedPassed;
    _ = &lenWritten;
    _ = &itemsTaken;
}
