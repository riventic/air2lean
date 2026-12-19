//! `@memcpy` with runtime safety off, exported by every supported Zig version
//! (`copylen-air/<version>/`; docs/illegal-behavior.md row 25). Unequal lengths are illegal
//! behaviour. Sema compares them only with safety on (`copyLenMismatch`; `memcpyLenMismatch` in
//! 0.14.1); the patched Sema (zig-patch) also with it off, as `if (!ok) unreachable`, and the
//! export lists `copy_len` in `unchecked_ib`. With one comptime-known length the AIR holds no
//! other length (`upgradeToArrayPtr` casts the slice to `*[2]u8`), so that comparison is the
//! only trace of the slice's length.

/// Both lengths at runtime: the source is passed as its `slice_ptr`.
pub fn copySlices(d: []u8, s: []const u8) void {
    @setRuntimeSafety(false);
    @memcpy(d, s);
}

/// The destination's length is comptime-known: the source becomes `*const [2]u8`.
pub fn copyToArray(d: *[2]u8, s: []const u8) void {
    @setRuntimeSafety(false);
    @memcpy(d, s);
}

/// The source's length is comptime-known: the destination becomes `*[2]u8`.
pub fn copyFromArray(d: []u8, s: *const [2]u8) void {
    @setRuntimeSafety(false);
    @memcpy(d, s);
}

/// `copyToArray`'s shape with runtime safety on: Sema's own check panics.
pub fn copyToArraySafe(d: *[2]u8, s: []const u8) void {
    @memcpy(d, s);
}

/// Both lengths comptime-known: `s[0..2]` is a `*const [2]u8`, nothing to compare. Legal for any
/// `s` of two items or more.
pub fn copyPrefix(d: *[2]u8, s: []const u8) void {
    @setRuntimeSafety(false);
    @memcpy(d, s[0..2]);
}

/// A many-item destination: its length is the source's, nothing to disagree.
pub fn copyToMany(d: [*]u8, s: []const u8) void {
    @setRuntimeSafety(false);
    @memcpy(d, s);
}

comptime {
    _ = &copySlices;
    _ = &copyToArray;
    _ = &copyFromArray;
    _ = &copyToArraySafe;
    _ = &copyPrefix;
    _ = &copyToMany;
}
