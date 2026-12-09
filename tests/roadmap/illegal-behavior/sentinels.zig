//! Arrays with a sentinel (`[n:s]T`) made at runtime, one function per item kind whose sentinel
//! the exporter writes (`sentinel_value`, docs/air-json.md): Sema passes the `n` items to
//! `aggregate_init` (or one to `splat`) without the sentinel, which is item `n` in memory. Each
//! function reads item `i` through memory, `i == n` included; `SentinelCases.lean` runs every
//! version's translation on the rows of `sentinels_native.zig` (`native/sentinels.txt`).

pub const Color = enum(u8) { red = 1, green = 2, blue = 200 };

pub fn int32(a: i32, i: usize) i32 {
    const items = [_:7]i32{ a, a };
    return items[i];
}

pub fn byte(a: u8, i: usize) u8 {
    const items = [_:0]u8{ a, a, a };
    return items[i];
}

pub fn signedByte(a: i8, i: usize) i8 {
    const items = [_:-1]i8{a};
    return items[i];
}

pub fn wide(a: u48, i: usize) u48 {
    const items = [_:0xFFFF_0000_0001]u48{ a, a };
    return items[i];
}

pub fn float64(a: f64, i: usize) f64 {
    const items = [_:1.5]f64{ a, a };
    return items[i];
}

pub fn float32(a: f32, i: usize) f32 {
    const items = [_:-0.25]f32{a};
    return items[i];
}

pub fn boolean(a: bool, i: usize) bool {
    const items = [_:true]bool{ a, a };
    return items[i];
}

pub fn color(a: Color, i: usize) Color {
    const items = [_:Color.blue]Color{a};
    return items[i];
}

/// `@splat` to an array: Zig 0.17 has a `splat` of the array type, older versions an
/// `aggregate_init` of the copies.
pub fn splat(a: i16, i: usize) i16 {
    const items: [3:-2]i16 = @splat(a);
    return items[i];
}

comptime {
    _ = &int32;
    _ = &byte;
    _ = &signedByte;
    _ = &wide;
    _ = &float64;
    _ = &float32;
    _ = &boolean;
    _ = &color;
    _ = &splat;
}
