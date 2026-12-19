//! Slicing with a comptime-known length and runtime safety off, exported by every supported Zig
//! version (`slicelen-air/<version>/`; docs/illegal-behavior.md rows 5, 24 and 15; audit
//! 2026-12-17 §4). Sema makes `x[a..][0..2]` a pointer cast to `*[2]T` with no `slice`
//! instruction and checks its end, its sentinel and a C pointer's null only with safety on; the
//! patched Sema (zig-patch) also with it off, as `if (!ok) unreachable`, and the export lists
//! `slice_end`, `slice_sentinel` and `slice_nonnull` in `unchecked_ib`.

/// The end check (`slice_end`): `s` must have two items.
pub fn readPrefix(s: []const u8) u8 {
    @setRuntimeSafety(false);
    const a: *const [2]u8 = s[0..2];
    return a[1];
}

/// The end check of an array operand at a runtime start: `i + 2 <= 4`.
pub fn readArrayPrefix(a: *const [4]u8, i: usize) u8 {
    @setRuntimeSafety(false);
    const b: *const [2]u8 = a[i..][0..2];
    return b[1];
}

/// The sentinel check (`slice_sentinel`): item 2 must be 0. A many-item pointer has no length.
pub fn readSentinel(p: [*]const u8) u8 {
    @setRuntimeSafety(false);
    const a: *const [2:0]u8 = p[0..2 :0];
    return a[1];
}

/// The null check (`slice_nonnull`): a C pointer has no length either.
pub fn readCPrefix(c: [*c]const u8) u8 {
    @setRuntimeSafety(false);
    const a: *const [2]u8 = c[0..2];
    return a[1];
}

/// Isolate the slice check from the independent null dereference in readCPrefix.
pub fn cPrefixPtr(c: [*c]const u8) *const [2]u8 {
    @setRuntimeSafety(false);
    return c[0..2];
}

comptime {
    _ = &cPrefixPtr;
    _ = &readPrefix;
    _ = &readArrayPrefix;
    _ = &readSentinel;
    _ = &readCPrefix;
}
