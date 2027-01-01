//! Functions of slices whose items are stored with a dictionary of their own (`ViewParam.dict`): integers of a width
//! that is no storage width, `bool`, and arrays, optionals, error unions, tuples, structs, enums and unions of them.
//! `slice_certificates.py` elaborates the certificates.

pub noinline fn xorItems(xs: []const u24) u24 {
    var r: u24 = 0;
    for (xs) |x| r ^= x;
    return r;
}
pub noinline fn xorSigned(xs: []const i24) i24 {
    var r: i24 = 0;
    for (xs) |x| r ^= x;
    return r;
}
pub noinline fn xorNarrow(xs: []const i5) i5 {
    var r: i5 = 0;
    for (xs) |x| r ^= x;
    return r;
}
pub noinline fn xorWide(xs: []const u65) u65 {
    var r: u65 = 0;
    for (xs) |x| r ^= x;
    return r;
}
pub noinline fn xorWideSigned(xs: []const i100) i100 {
    var r: i100 = 0;
    for (xs) |x| r ^= x;
    return r;
}
/// A storage width, whose dictionary is the registered one where the target has no alignment cap.
pub noinline fn xorFull(xs: []const u128) u128 {
    var r: u128 = 0;
    for (xs) |x| r ^= x;
    return r;
}
/// No loop.
pub noinline fn first(xs: []const u24) u24 {
    if (xs.len == 0) return 0;
    return xs[0];
}
pub noinline fn lastWide(xs: []const i65) i65 {
    if (xs.len == 0) return -1;
    return xs[xs.len - 1];
}
/// Two slices.
pub noinline fn pick(xs: []const u24, ys: []const i40, i: usize) i40 {
    if (i < ys.len and i < xs.len) return ys[i] ^ xs[i];
    return 0;
}
/// Calls of a function of slices, without and with a loop.
pub noinline fn both(xs: []const u24) u24 {
    return xorItems(xs) ^ first(xs);
}
pub noinline fn often(xs: []const i24, n: u8) i24 {
    var r: i24 = 0;
    var i: u8 = 0;
    while (i < n) : (i += 1) r ^= xorSigned(xs);
    return r;
}
/// Recursion.
pub noinline fn search(xs: []const u24, x: u24, i: usize) usize {
    if (i >= xs.len) return i;
    if (xs[i] == x) return i;
    return search(xs, x, i + 1);
}
pub noinline fn even(xs: []const i65, i: usize) bool {
    if (i >= xs.len) return true;
    return xs[i] >= 0 and odd(xs, i + 1);
}
pub noinline fn odd(xs: []const i65, i: usize) bool {
    if (i >= xs.len) return false;
    return xs[i] < 0 or even(xs, i + 1);
}
/// Callers in memory: each reads the slice whole.
pub fn storeXor(p: *u24, xs: []const u24) void {
    p.* = xorItems(xs);
}
pub fn storeSigned(p: *i24, xs: []const i24) void {
    p.* = xorSigned(xs);
}
pub fn storeWide(p: *u65, xs: []const u65) void {
    p.* = xorWide(xs);
}
pub fn storeFull(p: *u128, xs: []const u128) void {
    p.* = xorFull(xs);
}
pub fn storeSearch(p: *usize, xs: []const u24) void {
    p.* = search(xs, 7, 0);
}

pub noinline fn allTrue(xs: []const bool) bool {
    for (xs) |x| if (!x) return false;
    return true;
}
pub fn storeAll(p: *bool, xs: []const bool) void {
    p.* = allTrue(xs);
}

const Small = enum(u3) { a, b, c };
const Odd = enum(i11) { low = -5, high = 900, _ };
pub noinline fn hasB(xs: []const Small) bool {
    for (xs) |x| if (x == .b) return true;
    return false;
}
pub noinline fn oddAt(xs: []const Odd, i: usize) i11 {
    if (i >= xs.len) return 0;
    return @intFromEnum(xs[i]);
}
pub fn storeHasB(p: *bool, xs: []const Small) void {
    p.* = hasB(xs);
}

const Pair = struct { a: u24, b: i7 };
pub noinline fn pairAt(xs: []const Pair, i: usize) u24 {
    if (i >= xs.len) return 0;
    return xs[i].a;
}
pub fn storePair(p: *u24, xs: []const Pair) void {
    p.* = pairAt(xs, 1);
}
const Bits = packed struct(u13) { a: u5, b: i8 };
pub noinline fn bitsAt(xs: []const Bits, i: usize) u5 {
    if (i >= xs.len) return 0;
    return xs[i].a;
}
pub noinline fn rowAt(xs: []const [3]u24, i: usize) u24 {
    if (i >= xs.len) return 0;
    return xs[i][2];
}
pub fn storeRow(p: *u24, xs: []const [3]u24) void {
    p.* = rowAt(xs, 1);
}
pub noinline fn orZero(xs: []const ?u24, i: usize) u24 {
    if (i >= xs.len) return 0;
    return xs[i] orelse 0;
}
pub fn storeOr(p: *u24, xs: []const ?u24) void {
    p.* = orZero(xs, 1);
}
pub noinline fn orNone(xs: []const ?u32, i: usize) u32 {
    if (i >= xs.len) return 0;
    return xs[i] orelse 0;
}
pub noinline fn caught(xs: []const (anyerror!i40), i: usize) i40 {
    if (i >= xs.len) return 0;
    return xs[i] catch 1;
}
const Mixed = struct { u24, i7 };
pub noinline fn mixedAt(xs: []const Mixed, i: usize) i7 {
    if (i >= xs.len) return 0;
    return xs[i][1];
}
const Either = union(enum) { wide: u24, narrow: i7 };
pub noinline fn eitherAt(xs: []const Either, i: usize) u24 {
    if (i >= xs.len) return 0;
    return switch (xs[i]) {
        .wide => |w| w,
        .narrow => 1,
    };
}
pub noinline fn floatAt(xs: []const f64, i: usize) f64 {
    if (i >= xs.len) return 0;
    return xs[i];
}
pub noinline fn lanesAt(xs: []const @Vector(2, u24), i: usize) u24 {
    if (i >= xs.len) return 0;
    return xs[i][1];
}

/// Arguments that are enums: a variable, a constant, beside a slice, and in a recursion.
pub noinline fn smallTag(x: Small) u3 {
    return @intFromEnum(x);
}
pub noinline fn oddTag(x: Odd) i11 {
    return @intFromEnum(x);
}
const Mode = enum(u8) { off, on };
pub noinline fn modeTag(x: Mode, n: u8) u8 {
    return @intFromEnum(x) ^ n;
}
pub fn storeTags(p: *u3, x: Small) void {
    p.* = smallTag(x) ^ smallTag(.b);
}
pub fn storeOddTags(p: *i11, x: Odd) void {
    p.* = oddTag(x) ^ oddTag(.low) ^ oddTag(@enumFromInt(3));
}
pub fn storeMode(p: *u8, x: Mode) void {
    p.* = modeTag(x, 1) ^ modeTag(.on, 2);
}
pub noinline fn countOf(xs: []const Small, x: Small) usize {
    var n: usize = 0;
    for (xs) |y| n +%= @intFromBool(x == y);
    return n;
}
pub fn storeCount(p: *usize, xs: []const Small) void {
    p.* = countOf(xs, .c);
}
pub noinline fn cycle(x: Small, n: u8) Small {
    if (n == 0) return x;
    return cycle(if (x == .a) .c else .a, n - 1);
}

/// The payload of an error union behind a pointer.
pub fn setPayload(p: *error{Lost}!u24) void {
    if (p.*) |*x| x.* = 1 else |_| {}
}

/// A vector in an optional and in an error union.
pub noinline fn vectorOr(p: *const ?@Vector(3, u24)) @Vector(3, u24) {
    return p.* orelse .{ 1, 2, 3 };
}
pub noinline fn vectorCaught(p: *const error{Lost}!@Vector(3, i7)) @Vector(3, i7) {
    return p.* catch .{ 1, -2, 3 };
}

comptime {
    _ = &both;
    _ = &often;
    _ = &pick;
    _ = &lastWide;
    _ = &xorNarrow;
    _ = &xorWideSigned;
    _ = &even;
    _ = &storeXor;
    _ = &storeSigned;
    _ = &storeWide;
    _ = &storeFull;
    _ = &storeSearch;
    _ = &storeAll;
    _ = &oddAt;
    _ = &storeHasB;
    _ = &storePair;
    _ = &bitsAt;
    _ = &storeRow;
    _ = &storeOr;
    _ = &orNone;
    _ = &caught;
    _ = &mixedAt;
    _ = &eitherAt;
    _ = &floatAt;
    _ = &lanesAt;
    _ = &storeTags;
    _ = &storeOddTags;
    _ = &storeMode;
    _ = &storeCount;
    _ = &cycle;
    _ = &setPayload;
    _ = &vectorOr;
    _ = &vectorCaught;
}
