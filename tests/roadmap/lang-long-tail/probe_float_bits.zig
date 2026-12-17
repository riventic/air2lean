//! Native probe of `float_bits.zig` (stock Zig 0.14.1-0.17.1, x86_64-linux).
//! `ModelFloatBits.lean` prints the same lines from the translation. Zig leaves a NaN's bits
//! open: the bits of a NaN operand (`intOps`) print as `unspecified`, which is what the model
//! says for them, and a NaN result (`floatOps`) prints as `nan`, never its bits.
const std = @import("std");
const fb = @import("float_bits.zig");

fn rt(comptime T: type, x: T) T {
    var s = x;
    const p: *volatile T = &s;
    return p.*;
}

/// The operands of one width: signed zeros, ordinary values, the subnormal and normal
/// extremes, infinities and NaNs.
fn values(comptime F: type) [12]F {
    const m = std.math;
    return .{ 0.0, -0.0, 1.0, -2.5, 1.0 / 3.0, m.floatTrueMin(F), m.floatMin(F), m.floatMax(F),
        -m.floatMax(F), m.inf(F), -m.inf(F), m.nan(F) };
}

fn probe(comptime F: type, comptime U: type, comptime name: []const u8, comptime intOps: anytype,
    comptime floatOps: anytype, comptime floatLess: anytype) void {
    const xs = [_]U{ 0, ~@as(U, 0), @truncate(0x9e3779b97f4a7c15_f39cc0605cedc835) };
    const vs = values(F);
    for (vs) |f| {
        const fbits: U = @bitCast(f);
        for (xs) |x| {
            if (std.math.isNan(f)) {
                std.debug.print("intOps{s} {x} {x} unspecified\n", .{ name, x, fbits });
            } else {
                std.debug.print("intOps{s} {x} {x} {x}\n", .{ name, x, fbits, intOps(rt(U, x), rt(F, f)) });
            }
        }
    }
    for (vs) |f| {
        for (vs) |g| {
            const x: U = @bitCast(f);
            const y: U = @bitCast(g);
            const r = floatOps(rt(U, x), rt(U, y));
            if (std.math.isNan(r)) {
                std.debug.print("floatOps{s} {x} {x} nan\n", .{ name, x, y });
            } else {
                std.debug.print("floatOps{s} {x} {x} {x}\n", .{ name, x, y, @as(U, @bitCast(r)) });
            }
            std.debug.print("floatLess{s} {x} {x} {d}\n", .{ name, x, y, @intFromBool(floatLess(rt(U, x), rt(U, y))) });
        }
    }
}

pub fn main() void {
    probe(f16, u16, "F16", fb.intOpsF16, fb.floatOpsF16, fb.floatLessF16);
    probe(f32, u32, "F32", fb.intOpsF32, fb.floatOpsF32, fb.floatLessF32);
    probe(f64, u64, "F64", fb.intOpsF64, fb.floatOpsF64, fb.floatLessF64);
    probe(f80, u80, "F80", fb.intOpsF80, fb.floatOpsF80, fb.floatLessF80);
    probe(f128, u128, "F128", fb.intOpsF128, fb.floatOpsF128, fb.floatLessF128);
}
