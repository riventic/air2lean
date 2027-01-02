//! Slices of a target with 32-bit pointers in certificates (docs/air-semantics.md §Pointer width): the length of a
//! slice is a `u32` in the generated code (`Zig.Slice32`) and 64 bits wide in the interpreter (`Sem.wideSlice`).

/// The counts of both slices are known only at run time: Sema compares them, and `Zig.memcpyOf` does too.
pub fn copy(dst: []u32, src: []const u32) void {
    @memcpy(dst, src);
}

/// One count is that of an array.
pub fn copyArray(dst: []u16, src: *const [4]u16) void {
    @memcpy(dst, src);
}

/// Two arrays: no count is checked.
pub fn copyArrays(dst: *[4]u16, src: *const [4]u16) void {
    @memcpy(dst, src);
}

/// The count of a part of a slice.
pub fn copyPart(dst: []u8, src: []const u8, n: usize) void {
    @memcpy(dst[0..n], src[0..n]);
}

pub fn clear(s: []u16) void {
    @memset(s, 0);
}

pub fn middle(s: []u32, lo: usize, hi: usize) []u32 {
    return s[lo..hi];
}

pub fn tail(s: []const u16, lo: usize) []const u16 {
    return s[lo..];
}

pub fn ofArray(p: *[6]u16) []u16 {
    return p;
}

pub fn item(s: *const []u32, i: usize) u32 {
    return s.*[i];
}

pub fn put(p: *[]u32, s: []u32) void {
    p.* = s;
}

pub const Part = struct { items: []u8, used: usize };

/// A slice in a struct in memory, and in one as a value.
pub fn grow(p: *Part, n: usize) Part {
    var part = p.*;
    part.used = n;
    p.* = part;
    return part;
}

pub fn orElse(s: ?[]u8, other: []u8) []u8 {
    return s orelse other;
}

pub fn maybe(p: *?[]u8, s: []u8) bool {
    const had = p.* != null;
    p.* = s;
    return had;
}

/// A function without memory: the items of the slice are an `Array` of the generated code.
pub fn sum(s: []const u32) u32 {
    var total: u32 = 0;
    for (s) |x| total +%= x;
    return total;
}

pub fn lastOr(s: []const u32, other: u32) u32 {
    return if (s.len == 0) other else s[s.len - 1];
}

/// The caller reads the items for `sum`.
pub fn store(p: *u32, s: []const u32) void {
    p.* = sum(s);
}

/// The same with a part of a slice.
pub fn storePart(p: *u32, s: []const u32, n: usize) void {
    p.* = sum(s[0..n]);
}

comptime {
    for (.{
        &copy,   &copyArray, &copyArrays, &copyPart, &clear, &middle, &tail, &ofArray, &item, &put, &grow,
        &orElse, &maybe,     &sum,        &lastOr,   &store, &storePart,
    }) |f| _ = f;
}
