//! Native results for the monotonicity of the eight transcendental operations (`LibmMono`; mono.py
//! judges them). Every pair is two neighbouring floats on an interval where the exact function is
//! monotone, so passing all pairs of an interval orders every two operands in it.
//!
//! * `f16` and `f32`: every such pair. For `@sin`, `@cos` and `@tan` they end at 2^25: two neighbours above it
//!   are 4 apart, with a turning point between them.
//! * `f64`, `f80` and `f128`: the windows of consecutive floats of windows.txt, which mono.py writes with the
//!   quadrant of their operands.
//!
//! One line for each format and operation: `mono format op pairs digest violations x y f(x) f(y)`, with the
//! violation at the least operand. The digest identifies the results. Every operand is read at run
//! time, so no compiler evaluates a call.
const std = @import("std");
const bounds = @import("bounds.zig");
const Encoding = bounds.Encoding;

const Op = enum { sin, cos, tan, @"sin+", @"cos+", exp, exp2, log, log2, log10 };
const threads = 16;

fn apply(comptime F: type, comptime op: Op, x: F) F {
    return switch (op) {
        .sin => @sin(x),
        .cos => @cos(x),
        .tan => @tan(x),
        .@"sin+" => bounds.both(F, x)[0],
        .@"cos+" => bounds.both(F, x)[1],
        .exp => @exp(x),
        .exp2 => @exp2(x),
        .log => @log(x),
        .log2 => @log2(x),
        .log10 => @log10(x),
    };
}

/// The float with the magnitude `ordinal`: the encodings in the order of the values, for `f80` without the
/// explicit integer bit.
fn magnitude(comptime F: type, ordinal: Encoding(F)) F {
    if (F != f80) return @bitCast(ordinal);
    const exponent = ordinal >> 63;
    const integer: u80 = if (exponent != 0) 1 << 63 else 0;
    return @bitCast(exponent << 64 | integer | (ordinal & ((1 << 63) - 1)));
}

fn Verdict(comptime F: type) type {
    const Bits = Encoding(F);
    return struct {
        const Self = @This();
        pairs: u64 = 0,
        digest: u64 = 0,
        violations: u64 = 0,
        least: Bits = std.math.maxInt(Bits),
        row: [4]Bits = .{ 0, 0, 0, 0 },

        fn word(bits: Bits) u64 {
            if (@bitSizeOf(Bits) <= 64) return bits;
            return @as(u64, @truncate(bits)) ^ @as(u64, @truncate(bits >> 64)) *% 0xc4ceb9fe1a85ec53;
        }

        /// The results `fx`, `fy` at `x <= y`, whose exact values rise or fall. `at` orders the pairs.
        fn pair(self: *Self, at: Bits, x: F, y: F, fx: F, fy: F, rises: bool) void {
            self.pairs += 1;
            const bits: [4]Bits = .{ @bitCast(x), @bitCast(y), @bitCast(fx), @bitCast(fy) };
            const hash = (word(bits[0]) *% 0xd6e8feb86659fd93 +% word(bits[2])) *% 0x9e3779b97f4a7c15 ^ word(bits[3]);
            self.digest +%= hash *% 0xff51afd7ed558ccd ^ hash >> 29;
            if (if (rises) fx <= fy else fy <= fx) return;
            self.violations += 1;
            if (at < self.least) {
                self.least = at;
                self.row = bits;
            }
        }

        fn join(self: *Self, other: Self) void {
            self.pairs += other.pairs;
            self.digest +%= other.digest;
            self.violations += other.violations;
            if (other.least < self.least) {
                self.least = other.least;
                self.row = other.row;
            }
        }

        fn print(self: Self, op: Op) void {
            std.debug.print("mono {s} {s} {d} {x} {d} {x} {x} {x} {x}\n", .{
                @typeName(F), @tagName(op),     self.pairs,  self.digest, self.violations,
                self.row[0],  self.row[1], self.row[2], self.row[3],
            });
        }
    };
}

/// `floor (x / (pi / 2))` for an `f32` below 2^25. The first 29 bits of `2 / pi` give an exact product, so the
/// error is below 2^-51, and no such operand from 1 on is closer than 2^-29 to a multiple of `pi / 2`.
fn quarters(x: f64) u32 {
    const high = 0x1.45f306dp-1;
    const low = 0x1.9391054a7f09dp-30;
    const whole: u32 = @intFromFloat(x * high);
    const rest = x * high - @as(f64, @floatFromInt(whole)) + x * low;
    return if (rest >= 1) whole + 1 else whole;
}

/// The interval of a magnitude between two turning points of `op` (for `tan`, two poles). It rises on the
/// even ones, `cos` on the odd ones.
fn interval(comptime op: Op, x: f64) u32 {
    return switch (op) {
        .sin, .tan, .@"sin+" => (quarters(x) + 1) / 2,
        .cos, .@"cos+" => quarters(x) / 2,
        else => 0,
    };
}

/// The pairs from `x` to its neighbour `y` of greater magnitude, and from `-y` to `-x`.
fn sweepPart(comptime F: type, comptime op: Op, first: u32, out: *Verdict(F)) void {
    const Bits = Encoding(F);
    const infinity: u32 = @as(Bits, @bitCast(std.math.inf(F)));
    const block: u32 = @max(1, infinity / 4096);
    const logarithm = op == .log or op == .log2 or op == .log10;
    const periodic = op == .sin or op == .cos or op == .tan or op == .@"sin+" or op == .@"cos+";
    var verdict: Verdict(F) = .{};
    var start = first * block;
    while (start < infinity) : (start += threads * block) {
        var slot: u32 = start;
        const operand: *volatile u32 = &slot;
        const last = @min(start + block, infinity - 1);
        var x: F = @bitCast(@as(Bits, @intCast(operand.*)));
        var up = apply(F, op, x);
        var down = apply(F, op, -x);
        const limit: f64 = 1 << 25;
        if (periodic and x >= limit) break;
        var part = interval(op, x);
        while (operand.* < last) {
            const at: Bits = @intCast(operand.*);
            operand.* += 1;
            const y: F = @bitCast(@as(Bits, @intCast(operand.*)));
            if (periodic and y > limit) break;
            const up_next = apply(F, op, y);
            const part_next = interval(op, y);
            // The derivative of `cos` is odd, that of the others is even.
            const cosine = op == .cos or op == .@"cos+";
            const rises = op == .tan or (part % 2 == 1) == cosine;
            if (part == part_next) verdict.pair(at, x, y, up, up_next, rises);
            if (!logarithm) {
                const down_next = apply(F, op, -y);
                if (part == part_next) verdict.pair(at, -y, -x, down_next, down, rises != cosine);
                down = down_next;
            }
            x = y;
            up = up_next;
            part = part_next;
        }
        if (start == 0) {
            // The two zeros are one operand: neither result may be above the other.
            var zero: F = 0;
            const read: *volatile F = &zero;
            const plus = read.*;
            verdict.pair(0, -plus, plus, apply(F, op, -plus), apply(F, op, plus), true);
            verdict.pair(0, plus, -plus, apply(F, op, plus), apply(F, op, -plus), true);
        }
    }
    out.* = verdict;
}

/// `format family start count quadrant sign`: `count` pairs from the magnitude with the ordinal `start` on,
/// in the `quadrant` of the unit circle (0 to 3) that the magnitudes are in.
fn windowPart(comptime F: type, comptime op: Op, lines: []const []const u8, first: u32, out: *Verdict(F)) void {
    const Bits = Encoding(F);
    var verdict: Verdict(F) = .{};
    const family = switch (op) {
        .sin, .cos, .tan, .@"sin+", .@"cos+" => "trig",
        .log, .log2, .log10 => "log",
        else => @tagName(op),
    };
    var index: usize = first;
    while (index < lines.len) : (index += threads) {
        var words = std.mem.tokenizeScalar(u8, lines[index], ' ');
        if (!std.mem.eql(u8, words.next().?, @typeName(F))) continue;
        if (!std.mem.eql(u8, words.next().?, family)) continue;
        var slot = std.fmt.parseInt(Bits, words.next().?, 16) catch unreachable;
        const count = std.fmt.parseInt(u32, words.next().?, 10) catch unreachable;
        const quadrant = std.fmt.parseInt(u2, words.next().?, 10) catch unreachable;
        const negative = words.next().?[0] == '-';
        const operand: *volatile Bits = &slot;
        const rises = switch (op) {
            .sin, .@"sin+" => quadrant == 0 or quadrant == 3,
            .cos, .@"cos+" => if (negative) quadrant < 2 else quadrant >= 2,
            else => true,
        };
        var x = magnitude(F, operand.*);
        if (negative) x = -x;
        var fx = apply(F, op, x);
        for (0..count) |_| {
            const at = operand.*;
            operand.* += 1;
            var y = magnitude(F, operand.*);
            if (negative) y = -y;
            const fy = apply(F, op, y);
            if (negative) verdict.pair(at, y, x, fy, fx, rises) else verdict.pair(at, x, y, fx, fy, rises);
            x = y;
            fx = fy;
        }
    }
    out.* = verdict;
}

fn run(comptime F: type, comptime op: Op, lines: []const []const u8) !void {
    var handles: [threads]std.Thread = undefined;
    var parts: [threads]Verdict(F) = undefined;
    for (&handles, &parts, 0..) |*handle, *out, i| {
        const first: u32 = @intCast(i);
        handle.* = if (F == f16 or F == f32)
            try std.Thread.spawn(.{}, sweepPart, .{ F, op, first, out })
        else
            try std.Thread.spawn(.{}, windowPart, .{ F, op, lines, first, out });
    }
    var all: Verdict(F) = .{};
    for (&handles, &parts) |*handle, *one| {
        handle.join();
        all.join(one.*);
    }
    all.print(op);
}

pub fn main() !void {
    const file = @embedFile("windows.txt");
    var buffer: [1 << 17][]const u8 = undefined;
    var count: usize = 0;
    var tokens = std.mem.tokenizeScalar(u8, file, '\n');
    while (tokens.next()) |line| : (count += 1) buffer[count] = line;
    inline for (.{ f16, f32, f64, f80, f128 }) |F| {
        inline for (comptime std.enums.values(Op)) |op| try run(F, op, buffer[0..count]);
    }
}
