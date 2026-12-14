// NaN sentinels, which the translator rejects (`NAN_SENTINEL`, docs/diagnostics.md): a NaN never
// equals itself. Natively `allocSentinel(f32, n, nan)` panics with "sentinel mismatch" in a safe
// build on every supported version (its `ptr[0..n :nan]` check compares the stored NaN with the
// sentinel); `test_cli.py` checks the rejection of both functions on every version.
const std = @import("std");

/// A slice sentinel: the `sentinelMismatch` check of `allocSentinel`'s `ptr[0..n :nan]`.
pub fn allocNan(a: std.mem.Allocator, n: usize) ![:std.math.nan(f32)]f32 {
    return a.allocSentinel(f32, n, std.math.nan(f32));
}

/// An array sentinel (the array type's exported `sentinel_value`).
pub fn arrayNan(x: f64) f64 {
    var a: [2:std.math.nan(f64)]f64 = .{ x, x };
    _ = &a;
    return a[1];
}

comptime {
    _ = &allocNan;
    _ = &arrayNan;
}
