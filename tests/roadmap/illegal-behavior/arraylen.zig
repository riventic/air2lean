//! `@memcpy`/`@memmove` with exactly one comptime-known length (`arraylen-air/`, Zig 0.17.1;
//! docs/illegal-behavior.md row 25, audit 2026-12-17 candidate 3). Sema turns the other operand,
//! a slice, into an array pointer of that length (`upgradeToArrayPtr`); with runtime safety off
//! it writes no length comparison, so the AIR holds no other length and the checker rejects the
//! export (`Check.checkCopyLenFact`, the negative test of `check.sh`). The safe copies
//! (`copyToArraySafe` in `copylen.zig`) keep Sema's `copyLenMismatch` check and translate.
//! `copyparent_native.zig` runs the unsafe ones natively: they return.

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

/// As `copyToArray`, with `@memmove`.
pub fn moveToArray(d: *[2]u8, s: []const u8) void {
    @setRuntimeSafety(false);
    @memmove(d, s);
}

/// As `copyFromArray`, with `@memmove`.
pub fn moveFromArray(d: []u8, s: *const [2]u8) void {
    @setRuntimeSafety(false);
    @memmove(d, s);
}

comptime {
    _ = &copyToArray;
    _ = &copyFromArray;
    _ = &moveToArray;
    _ = &moveFromArray;
}
