//! Native rows for the contract of a transcendental routine (native.py checks them): prints
//! `op format operand-bits result-bits` for every op at special, boundary and seeded operands.
//! The operand is read through a volatile pointer, so no compiler evaluates the call.
const std = @import("std");

const Op = enum { sin, cos, tan, exp, exp2, log, log2, log10 };

fn apply(comptime op: Op, x: anytype) @TypeOf(x) {
    return switch (op) {
        .sin => @sin(x),
        .cos => @cos(x),
        .tan => @tan(x),
        .exp => @exp(x),
        .exp2 => @exp2(x),
        .log => @log(x),
        .log2 => @log2(x),
        .log10 => @log10(x),
    };
}

fn Encoding(comptime F: type) type {
    return switch (F) {
        f32 => u32,
        f64 => u64,
        f128 => u128,
        else => unreachable,
    };
}

fn row(comptime F: type, value: F) void {
    const Bits = Encoding(F);
    var slot = value;
    const operand: *volatile F = &slot;
    inline for (comptime std.enums.values(Op)) |op| {
        const x = operand.*;
        const r = apply(op, x);
        std.debug.print("{s} {s} {x} {x}\n", .{
            @tagName(op), @typeName(F), @as(Bits, @bitCast(x)), @as(Bits, @bitCast(r)),
        });
    }
}

/// Operands near which an exponential leaves the format, and the poles and exact values.
fn edges(comptime F: type) []const F {
    const max_exp: F = @floatFromInt(std.math.floatExponentMax(F) + 1);
    const min_exp: F = @floatFromInt(std.math.floatExponentMin(F) - std.math.floatMantissaBits(F));
    const ln2: F = 0.693147180559945309417232121458176568;
    return &.{ 0.0, 1.0, 2.0, 0.5, 10.0, 100.0, 1000.0, max_exp, min_exp, max_exp * ln2, min_exp * ln2, 1.5707963267948966, 3.141592653589793 };
}

fn rows(comptime F: type) void {
    const Bits = Encoding(F);
    row(F, std.math.nan(F));
    row(F, std.math.inf(F));
    row(F, std.math.floatMax(F));
    row(F, std.math.floatMin(F));
    for (comptime edges(F)) |edge| {
        for ([_]F{ edge, -edge }) |x| {
            const bits: Bits = @bitCast(x);
            // The neighbours, wrapping at a zero into the other end of the encodings.
            for ([_]Bits{ bits -% 2, bits -% 1, bits, bits +% 1, bits +% 2 }) |b| row(F, @bitCast(b));
        }
    }
    row(F, -std.math.inf(F));
    var prng = std.Random.DefaultPrng.init(0xf02);
    const random = prng.random();
    for (0..400) |_| {
        row(F, @bitCast(random.int(Bits)));
        for ([_]F{ 1.0, 20.0, 800.0 }) |scale| {
            const unit: F = @floatCast(random.float(f64));
            row(F, (2.0 * unit - 1.0) * scale);
        }
        // Near one, where a logarithm is small.
        row(F, 1.0 + (@as(F, @floatCast(random.float(f64))) - 0.5) / 64.0);
    }
}

pub fn main() void {
    rows(f32);
    rows(f64);
    rows(f128);
}
