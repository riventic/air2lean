//! `@memcpy` with runtime safety off, exported by every supported Zig version
//! (`copylen-air/<version>/`; docs/illegal-behavior.md row 25). Sema writes no length comparison
//! here, so the model must check that the two lengths are equal: unequal lengths are illegal
//! behaviour. With one comptime-known length and safety off the checker rejects the copy
//! (`arraylen.zig`); `copyToArraySafe` is that shape with Sema's check.

/// Both lengths at runtime: the source is passed as its `slice_ptr`.
pub fn copySlices(d: []u8, s: []const u8) void {
    @setRuntimeSafety(false);
    @memcpy(d, s);
}

/// The destination's length is comptime-known, runtime safety on: Sema checks `s.len == 2`
/// (`copyLenMismatch`; `memcpyLenMismatch` in 0.14.1) before it makes the source a
/// `*const [2]u8`. With safety off the copy is rejected (`arraylen.zig`).
pub fn copyToArraySafe(d: *[2]u8, s: []const u8) void {
    @memcpy(d, s);
}

/// A many-item destination: its length is the source's, nothing to disagree.
pub fn copyToMany(d: [*]u8, s: []const u8) void {
    @setRuntimeSafety(false);
    @memcpy(d, s);
}

comptime {
    _ = &copySlices;
    _ = &copyToArraySafe;
    _ = &copyToMany;
}
