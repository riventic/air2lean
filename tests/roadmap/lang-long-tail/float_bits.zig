//! Float `@bitCast`s whose results meet the other domain's operators, for every float width
//! (`f16`, `f32`, `f64`, `f80`, `f128`): a float's bits (`Zig.Float.toBits?`, typed
//! `BitVec fmt.width`) under the integer operators `^`, `&`, `|`, `+%`, shifts and comparisons
//! against an integer of literal width, and an integer's bits as a float (`Zig.Float.ofBits`)
//! under the float operators `+`, `-`, `*`, `/` and `<`. `probe_float_bits.zig` prints the
//! native results, `ModelFloatBits.lean` the model's.

/// The operations of float type `F` and its bits' type `U`.
fn Bits(comptime F: type, comptime U: type) type {
    if (@bitSizeOf(F) != @bitSizeOf(U)) @compileError("U is F's bits");
    return struct {
        /// The bits of `f` under integer operators (a NaN's bits are `.unspecified`).
        fn intOps(x: U, f: F) U {
            const b: U = @bitCast(f);
            var r = x ^ b;
            r +%= b & (x >> 1);
            r ^= (x << 3) | b;
            r +%= (b >> 5) ^ (b << 7);
            r ^= @as(U, @intFromBool(b < x)) | @as(U, @intFromBool(b == x)) << 1 |
                @as(U, @intFromBool(x >= b)) << 2;
            return r;
        }

        /// Two integers' bits as floats under float operators.
        fn floatOps(x: U, y: U) F {
            const f: F = @bitCast(x);
            const g: F = @bitCast(y);
            return (f + g) * f - g / (f - g);
        }

        /// Two integers' bits as floats under a float comparison.
        fn floatLess(x: U, y: U) bool {
            const f: F = @bitCast(x);
            const g: F = @bitCast(y);
            return f < g;
        }
    };
}

pub fn intOpsF16(x: u16, f: f16) u16 {
    return Bits(f16, u16).intOps(x, f);
}
pub fn intOpsF32(x: u32, f: f32) u32 {
    return Bits(f32, u32).intOps(x, f);
}
pub fn intOpsF64(x: u64, f: f64) u64 {
    return Bits(f64, u64).intOps(x, f);
}
pub fn intOpsF80(x: u80, f: f80) u80 {
    return Bits(f80, u80).intOps(x, f);
}
pub fn intOpsF128(x: u128, f: f128) u128 {
    return Bits(f128, u128).intOps(x, f);
}

pub fn floatOpsF16(x: u16, y: u16) f16 {
    return Bits(f16, u16).floatOps(x, y);
}
pub fn floatOpsF32(x: u32, y: u32) f32 {
    return Bits(f32, u32).floatOps(x, y);
}
pub fn floatOpsF64(x: u64, y: u64) f64 {
    return Bits(f64, u64).floatOps(x, y);
}
pub fn floatOpsF80(x: u80, y: u80) f80 {
    return Bits(f80, u80).floatOps(x, y);
}
pub fn floatOpsF128(x: u128, y: u128) f128 {
    return Bits(f128, u128).floatOps(x, y);
}

pub fn floatLessF16(x: u16, y: u16) bool {
    return Bits(f16, u16).floatLess(x, y);
}
pub fn floatLessF32(x: u32, y: u32) bool {
    return Bits(f32, u32).floatLess(x, y);
}
pub fn floatLessF64(x: u64, y: u64) bool {
    return Bits(f64, u64).floatLess(x, y);
}
pub fn floatLessF80(x: u80, y: u80) bool {
    return Bits(f80, u80).floatLess(x, y);
}
pub fn floatLessF128(x: u128, y: u128) bool {
    return Bits(f128, u128).floatLess(x, y);
}

comptime {
    for (.{
        &intOpsF16,    &intOpsF32,    &intOpsF64,    &intOpsF80,    &intOpsF128,
        &floatOpsF16,  &floatOpsF32,  &floatOpsF64,  &floatOpsF80,  &floatOpsF128,
        &floatLessF16, &floatLessF32, &floatLessF64, &floatLessF80, &floatLessF128,
    }) |f| _ = f;
}
