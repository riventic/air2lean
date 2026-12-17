//! `@memmove` (Zig 0.15.2 and later) with runtime safety off (`move-air/<version>/`;
//! docs/illegal-behavior.md row 25): as `copylen.zig`, unequal lengths are illegal behaviour;
//! overlapping ranges are not. One comptime-known length: `arraylen.zig`.

/// Both lengths at runtime: the source is passed as its `slice_ptr`.
pub fn moveSlices(d: []u8, s: []const u8) void {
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
    _ = &moveToMany;
}
