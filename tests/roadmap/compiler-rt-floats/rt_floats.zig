//! Q02: the float operations that compiler_rt computes in software on `x86_64-linux
//! -mcpu=baseline`, on the operands of cases.txt. Prints each case line with its result appended
//! (hex bits; `nan` for a NaN, whose bits Zig leaves open). The operands are parsed at run time,
//! so no operation is folded. rt_floats.py builds and runs this and renders RtFloats.lean.
const std = @import("std");

const cases = @embedFile("cases.txt");

fn Bits(comptime T: type) type {
    return switch (T) {
        f16 => u16,
        f32 => u32,
        f64 => u64,
        f80 => u80,
        f128 => u128,
        else => unreachable,
    };
}

noinline fn unary(comptime T: type, op: []const u8, a: T) T {
    if (std.mem.eql(u8, op, "sqrt")) return @sqrt(a);
    if (std.mem.eql(u8, op, "floor")) return @floor(a);
    if (std.mem.eql(u8, op, "ceil")) return @ceil(a);
    @panic("unknown unary operation");
}

noinline fn binary(comptime T: type, op: []const u8, a: T, b: T) T {
    if (std.mem.eql(u8, op, "mul")) return a * b;
    if (std.mem.eql(u8, op, "div")) return a / b;
    if (std.mem.eql(u8, op, "rem")) return @rem(a, b);
    @panic("unknown binary operation");
}

noinline fn mulAdd(comptime T: type, a: T, b: T, c: T) T {
    return @mulAdd(T, a, b, c);
}

noinline fn narrow(a: f80) f16 {
    return @floatCast(a);
}

fn show(comptime T: type, line: []const u8, r: T) void {
    if (std.math.isNan(r)) {
        std.debug.print("{s} nan\n", .{line});
    } else {
        std.debug.print("{s} {x}\n", .{ line, @as(Bits(T), @bitCast(r)) });
    }
}

fn run(comptime T: type, line: []const u8, op: []const u8, words: anytype) !void {
    var args: [3]T = undefined;
    var n: usize = 0;
    while (words.next()) |word| : (n += 1) {
        args[n] = @bitCast(try std.fmt.parseInt(Bits(T), word, 16));
    }
    if (std.mem.eql(u8, op, "narrow")) {
        if (T != f80) @panic("narrow takes an f80");
        return show(f16, line, narrow(if (T == f80) args[0] else unreachable));
    }
    show(T, line, switch (n) {
        1 => unary(T, op, args[0]),
        2 => binary(T, op, args[0], args[1]),
        3 => mulAdd(T, args[0], args[1], args[2]),
        else => @panic("no operands"),
    });
}

pub fn main() !void {
    var lines = std.mem.tokenizeScalar(u8, cases, '\n');
    while (lines.next()) |line| {
        var words = std.mem.tokenizeScalar(u8, line, ' ');
        const op = words.next().?;
        const fmt = words.next().?;
        inline for (.{ f16, f32, f64, f80, f128 }) |T| {
            if (std.mem.eql(u8, fmt, @typeName(T))) try run(T, line, op, &words);
        }
    }
}
