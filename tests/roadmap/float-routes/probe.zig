//! One function per float operation, format and operand pattern, for the assembly probe `probe.py`:
//! does the build call the compiler_rt helper in every pattern in which LLVM is known to compute
//! the operation another way? The exported names are `p_<op>_<bits>__<pattern>`.
//!
//! Patterns: `run` (operands from memory), `known` (every operand a variable with a known value,
//! which an optimizer sees through), `lit_*` and `var_*` (one operand a literal, or a variable with
//! a known value, the others from memory), `narrow_*` (the operands widened from a narrower format
//! and the result narrowed back), `via_f80` (an `f128` operand that is a widened `f80`).

const Op = enum { mul, div, rem, mulAdd, sqrt, floor, ceil, trunc, conv16 };

fn Float(comptime bits: u16) type {
    return switch (bits) {
        16 => f16,
        32 => f32,
        64 => f64,
        80 => f80,
        128 => f128,
        else => unreachable,
    };
}

fn Result(comptime op: Op, comptime F: type) type {
    return if (op == .conv16) f16 else F;
}

inline fn apply(comptime op: Op, comptime F: type, x: F, y: F, z: F) Result(op, F) {
    return switch (op) {
        .mul => x * y,
        .div => x / y,
        .rem => @rem(x, y),
        .mulAdd => @mulAdd(F, x, y, z),
        .sqrt => @sqrt(x),
        .floor => @floor(x),
        .ceil => @ceil(x),
        .trunc => @trunc(x),
        .conv16 => @floatCast(x),
    };
}

/// The number of operands.
fn arity(comptime op: Op) usize {
    return switch (op) {
        .mul, .div, .rem => 2,
        .mulAdd => 3,
        .sqrt, .floor, .ceil, .trunc, .conv16 => 1,
    };
}

fn name(comptime op: Op, comptime bits: u16, comptime pattern: []const u8) [:0]const u8 {
    return "p_" ++ @tagName(op) ++ "_" ++ switch (bits) {
        16 => "16",
        32 => "32",
        64 => "64",
        80 => "80",
        128 => "128",
        else => unreachable,
    } ++ "__" ++ pattern;
}

fn Run(comptime op: Op, comptime F: type) type {
    return struct {
        fn f(p: *const [3]F, r: *Result(op, F)) callconv(.c) void {
            r.* = apply(op, F, p[0], p[1], p[2]);
        }
    };
}

fn Known(comptime op: Op, comptime F: type) type {
    return struct {
        fn f(r: *Result(op, F)) callconv(.c) void {
            var x: F = 1.5;
            _ = &x;
            var y: F = 3.25;
            _ = &y;
            var z: F = 0.125;
            _ = &z;
            r.* = apply(op, F, x, y, z);
        }
    };
}

/// Operand `at` is the literal `c`.
fn Lit(comptime op: Op, comptime F: type, comptime at: usize, comptime c: F) type {
    return struct {
        fn f(p: *const [3]F, r: *Result(op, F)) callconv(.c) void {
            r.* = apply(op, F, if (at == 0) c else p[0], if (at == 1) c else p[1], if (at == 2) c else p[2]);
        }
    };
}

/// Operand `at` is a variable with the value `c`.
fn Var(comptime op: Op, comptime F: type, comptime at: usize, comptime c: F) type {
    return struct {
        fn f(p: *const [3]F, r: *Result(op, F)) callconv(.c) void {
            var v: F = c;
            _ = &v;
            r.* = apply(op, F, if (at == 0) v else p[0], if (at == 1) v else p[1], if (at == 2) v else p[2]);
        }
    };
}

fn Narrow(comptime op: Op, comptime F: type, comptime N: type) type {
    return struct {
        fn f(p: *const [3]N, r: *N) callconv(.c) void {
            r.* = @floatCast(apply(op, F, p[0], p[1], p[2]));
        }
    };
}

/// `f80` widened to `f128`, then narrowed to `f16`.
fn viaF80(p: *const [3]f80, r: *f16) callconv(.c) void {
    const wide: f128 = p[0];
    r.* = @floatCast(wide);
}

comptime {
    @setEvalBranchQuota(100_000);
    for (.{ .mul, .div, .rem, .mulAdd, .sqrt, .floor, .ceil, .trunc, .conv16 }) |tag| {
        const op: Op = tag;
        for (.{ 16, 32, 64, 80, 128 }) |bits| {
            // The other operations of the narrow formats are instructions, or exact.
            if (bits < 80 and op != .mulAdd) continue;
            const F = Float(bits);
            @export(&Run(op, F).f, .{ .name = name(op, bits, "run") });
            @export(&Known(op, F).f, .{ .name = name(op, bits, "known") });
            if (op == .conv16) {
                if (bits == 128) @export(&viaF80, .{ .name = name(op, bits, "via_f80") });
                continue;
            }
            if (bits > 64) @export(&Narrow(op, F, f64).f, .{ .name = name(op, bits, "narrow_f64") });
            if (bits > 80) @export(&Narrow(op, F, f80).f, .{ .name = name(op, bits, "narrow_f80") });
            if (arity(op) == 1) continue;
            for (0..arity(op)) |at| {
                const pos = switch (at) {
                    0 => "x",
                    1 => "y",
                    else => "z",
                };
                // Not the literals that Zig itself folds (`x * 1`): those leave no operation in AIR.
                for (.{ .{ 2.0, "2" }, .{ 8.0, "8" }, .{ 3.0, "3" }, .{ -0.5, "neg_half" } }) |c|
                    @export(&Lit(op, F, at, c[0]).f, .{ .name = name(op, bits, "lit_" ++ pos ++ "_" ++ c[1]) });
                for (.{ .{ 1.0, "1" }, .{ -1.0, "neg_1" }, .{ 0.0, "0" }, .{ -0.0, "neg_0" } }) |c|
                    @export(&Var(op, F, at, c[0]).f, .{ .name = name(op, bits, "var_" ++ pos ++ "_" ++ c[1]) });
                if (op == .mulAdd and at == 2)
                    @export(&Lit(op, F, at, -0.0).f, .{ .name = name(op, bits, "lit_z_neg_0") });
            }
        }
    }
}
