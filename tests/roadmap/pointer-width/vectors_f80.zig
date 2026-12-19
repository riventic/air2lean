//! T02: an `f80` vector in memory on wasm32. Zig 0.16.0, 0.15.2 and 0.14.1 lay out
//! `@Vector(2, f80)` bit-packed (32 bytes, alignment 32), the 64-bit model's layout; Zig 0.17.1
//! gives it alignment 8 and the lanes at a 16-byte stride (`vector-layouts/wasm32-wasi-0.17.1.txt`,
//! as on aarch64: `docs/aarch64-abi.md` §Zig 0.17.1), so its translation is rejected there
//! (`test_cli.py`).

/// Two `f80` lanes stored: the low half of lane 0's significand.
pub fn f80Lanes(x: f64) u64 {
    var v: [1]@Vector(2, f80) = .{.{ 1.0, @floatCast(x) }};
    _ = &v;
    const lanes: [2]f80 = v[0];
    return @truncate(@as(u80, @bitCast(lanes[0])));
}

comptime {
    _ = &f80Lanes;
}
