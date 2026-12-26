//! Arrays, bulk memory operations and slicings in certificates (V02, docs/air-semantics.md §Arrays).
//! `tests/roadmap/air-semantics/test_lean.py` checks which of them have a certificate and that the
//! certificate checks.

pub const Color = enum(u8) { red, green = 4, blue };
pub const Point = struct { x: i32, y: i32 };
pub const Grid = struct { cells: [3][2]u16, id: u8 };
pub const Side = union(enum) { left: u32, right: u32 };

/// An array argument, returned.
pub fn same(a: [4]u32) [4]u32 {
    return a;
}
/// An item, for several kinds of items.
pub fn item(a: [5]u7, i: usize) u7 {
    return a[i];
}
pub fn colorAt(a: [3]Color, i: usize) Color {
    return a[i];
}
pub fn pointAt(a: [2]Point, i: usize) Point {
    return a[i];
}
pub fn ratioAt(a: [3]f64, i: usize) f64 {
    return a[i];
}
pub fn cellAt(g: Grid, i: usize, j: usize) u16 {
    return g.cells[i][j];
}
/// Array constants: of integers, enums and structs, and with a sentinel.
pub fn prime(i: usize) u32 {
    const t = [_]u32{ 2, 3, 5, 7, 11, 13 };
    return t[i];
}
pub fn paint(i: usize) Color {
    const t = [_]Color{ .blue, .red, .green };
    return t[i];
}
/// An array of the arguments, with and without a sentinel, as the argument of a call.
pub fn third(a: [3]i16, i: usize) i16 {
    return a[i];
}
pub fn oneOf(a: i16, b: i16, i: usize) i16 {
    return third(.{ a, b, -1 }, i);
}
pub fn codeZ(a: [2:9]u8, i: usize) u8 {
    return a[i];
}
pub fn oneOfZ(a: u8, b: u8, i: usize) u8 {
    return codeZ(.{ a, b }, i);
}
/// The same as a result, which is written through a pointer to it.
pub fn pack(a: i16, b: i16) [3]i16 {
    return .{ a, b, -1 };
}
pub fn packZ(a: u8, b: u8) [2:0]u8 {
    return .{ a, b };
}
/// Arrays in memory.
pub fn get(p: *const [4]u16) [4]u16 {
    return p.*;
}
pub fn put(p: *[2]Point, a: [2]Point) void {
    p.* = a;
}
pub fn setItem(p: *[8]f32, i: usize, x: f32) void {
    p[i] = x;
}
/// `@memset` of items of several types.
pub fn clearAll(s: []u64) void {
    @memset(s, 0);
}
pub fn paintAll(s: []Color, c: Color) void {
    @memset(s, c);
}
pub fn redAll(s: []Color) void {
    @memset(s, .red);
}
pub fn halfAll(s: []f32) void {
    @memset(s, 0.5);
}
pub fn placeAll(s: []Point, p: Point) void {
    @memset(s, p);
}
pub fn forget(s: []i32) void {
    @memset(s, undefined);
}
pub fn clearArray(p: *[6]u8) void {
    @memset(p, 7);
}
/// Copies: of slices, and from a many-item pointer.
pub fn copyAll(a: []Point, b: []const Point) void {
    @memcpy(a, b);
}
pub fn copyMany(a: []u16, b: [*]const u16) void {
    @memcpy(a, b);
}
/// Slicings: of a slice, of an array, to the end, to a sentinel, of a many-item pointer.
pub fn middle(s: []const u32, a: usize, b: usize) []const u32 {
    return s[a..b];
}
pub fn tail(s: []const Point, a: usize) []const Point {
    return s[a..];
}
pub fn head(s: []u8, n: usize) []u8 {
    return s[0..n];
}
pub fn window(p: *const [9]u16, a: usize, b: usize) []const u16 {
    return p[a..b];
}
pub fn upTo(s: []const u8, n: usize) [:0]const u8 {
    return s[0..n :0];
}
pub fn tailZ(s: [:0]const u8, a: usize) [:0]const u8 {
    return s[a.. :0];
}
pub fn many(p: [*]const u64, a: usize, b: usize) []const u64 {
    return p[a..b];
}
/// A slicing of a slicing.
pub fn inner(s: []const u16, a: usize, b: usize) []const u16 {
    return s[a..][0..b];
}
/// Slice parameters of a function without memory.
pub fn total(s: []const f64) f64 {
    var t: f64 = 0;
    for (s) |x| t += x;
    return t;
}
pub fn reds(s: []const Color) u32 {
    var n: u32 = 0;
    for (s) |c| {
        if (c == .red) n +%= 1;
    }
    return n;
}
pub fn diagonal(s: []const [2]u32) u32 {
    var n: u32 = 0;
    for (s) |r| n +%= r[0] ^ r[1];
    return n;
}
pub fn reach(s: []const Point) i32 {
    var n: i32 = 0;
    for (s) |p| n +%= p.x -% p.y;
    return n;
}
pub fn sides(s: []const Side) u32 {
    var n: u32 = 0;
    for (s) |x| n +%= switch (x) {
        .left => |v| v,
        .right => 1,
    };
    return n;
}
/// An array of optional pointers.
pub fn handles(a: [2]?*const fn () void, i: usize) bool {
    return a[i] == null;
}
/// Without runtime safety: the code has no check of the bounds, so an illegal slicing is one only in the
/// generated code. The counts of a copy are still compared, with an unreachable branch.
pub fn trusting(s: []const u32, a: usize, b: usize) []const u32 {
    @setRuntimeSafety(false);
    return s[a..b];
}
pub fn trustingCopy(a: []u8, b: []const u8) void {
    @setRuntimeSafety(false);
    @memcpy(a, b);
}

comptime {
    _ = &same;
    _ = &item;
    _ = &colorAt;
    _ = &pointAt;
    _ = &ratioAt;
    _ = &cellAt;
    _ = &prime;
    _ = &paint;
    _ = &third;
    _ = &oneOf;
    _ = &codeZ;
    _ = &oneOfZ;
    _ = &pack;
    _ = &packZ;
    _ = &get;
    _ = &put;
    _ = &setItem;
    _ = &clearAll;
    _ = &paintAll;
    _ = &redAll;
    _ = &halfAll;
    _ = &placeAll;
    _ = &forget;
    _ = &clearArray;
    _ = &copyAll;
    _ = &copyMany;
    _ = &middle;
    _ = &tail;
    _ = &head;
    _ = &window;
    _ = &upTo;
    _ = &tailZ;
    _ = &many;
    _ = &inner;
    _ = &total;
    _ = &reds;
    _ = &diagonal;
    _ = &reach;
    _ = &sides;
    _ = &handles;
    _ = &trusting;
    _ = &trustingCopy;
}
