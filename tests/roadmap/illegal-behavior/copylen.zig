//! `@memcpy` with runtime safety off, for every shape of operand lengths, exported by every
//! supported Zig version (`copylen-air/<version>/`; docs/illegal-behavior.md row 25). Sema
//! writes no length comparison here, so the model must check that the two lengths are equal:
//! unequal lengths are illegal behaviour. When one length is comptime-known Sema turns the
//! other operand into an array pointer of that length (`upgradeToArrayPtr`), so the AIR's
//! operands agree and the runtime length is only the operand's own `slice_len`.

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

/// A many-item destination: its length is the source's, nothing to disagree.
pub fn copyToMany(d: [*]u8, s: []const u8) void {
    @setRuntimeSafety(false);
    @memcpy(d, s);
}

comptime {
    _ = &copySlices;
    _ = &copyToArray;
    _ = &copyFromArray;
    _ = &copyToMany;
}
