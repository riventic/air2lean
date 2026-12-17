//! `@memmove` (Zig 0.15.2 and later) with runtime safety off, for every shape of operand
//! lengths (`move-air/<version>/`; docs/illegal-behavior.md row 25): as `copylen.zig`, unequal
//! lengths are illegal behaviour; overlapping ranges are not.

/// Both lengths at runtime: the source is passed as its `slice_ptr`.
pub fn moveSlices(d: []u8, s: []const u8) void {
    @setRuntimeSafety(false);
    @memmove(d, s);
}

/// The destination's length is comptime-known: the source becomes `*const [2]u8`.
pub fn moveToArray(d: *[2]u8, s: []const u8) void {
    @setRuntimeSafety(false);
    @memmove(d, s);
}

/// The source's length is comptime-known: the destination becomes `*[2]u8`.
pub fn moveFromArray(d: []u8, s: *const [2]u8) void {
    @setRuntimeSafety(false);
    @memmove(d, s);
}

/// A many-item destination: its length is the source's, nothing to disagree.
pub fn moveToMany(d: [*]u8, s: []const u8) void {
    @setRuntimeSafety(false);
    @memmove(d, s);
}

comptime {
    _ = &moveSlices;
    _ = &moveToArray;
    _ = &moveFromArray;
    _ = &moveToMany;
}
