//! Native results for the error bound of the eight transcendental operations (`LibmBound`; bounds.py judges
//! them). The program does what the lines of operands.txt say, which bounds.py writes:
//!
//! * `sweep`: `@sin`, `@cos` and `@tan` at every finite `f16` and `f32`, compared with the `f64` result, whose own
//!   error (a few units of `f64`, which the `f64` rows check) is below `2^-26` units of `f32`. Prints
//!   `sweep format op rows digest worst-operand worst-result`. The digest identifies the routine: two programs
//!   with one digest computed the same result at every operand.
//! * `family format operand`: the operations of a family (`trig`, `exp` or `log`) at one operand. Prints
//!   `row format op operand result` for each.
//!
//! `sin+` and `cos+` are a `@sin` beside a `@cos` of one operand, which an optimized build can join into
//! one call. Every operand is read at run time, so no compiler evaluates a call.
const std = @import("std");

const Op = enum { sin, cos, tan, @"sin+", @"cos+", exp, exp2, log, log2, log10 };
/// The operations of a family.
const families = .{
    .trig = .{ Op.sin, Op.cos, Op.tan, Op.@"sin+", Op.@"cos+" },
    .exp = .{ Op.exp, Op.exp2 },
    .log = .{ Op.log, Op.log2, Op.log10 },
};
const threads = 16;

pub noinline fn both(comptime F: type, x: F) [2]F {
    return .{ @sin(x), @cos(x) };
}

fn apply(comptime F: type, comptime op: Op, x: F) F {
    return switch (op) {
        .sin => @sin(x),
        .cos => @cos(x),
        .tan => @tan(x),
        .@"sin+" => both(F, x)[0],
        .@"cos+" => both(F, x)[1],
        .exp => @exp(x),
        .exp2 => @exp2(x),
        .log => @log(x),
        .log2 => @log2(x),
        .log10 => @log10(x),
    };
}

pub fn Encoding(comptime F: type) type {
    return switch (F) {
        f16 => u16,
        f32 => u32,
        f64 => u64,
        f80 => u80,
        f128 => u128,
        else => unreachable,
    };
}

const Sweep = struct {
    rows: u64 = 0,
    digest: u64 = 0,
    passed: f64 = -std.math.inf(f64),
    operand: u32 = 0,
    result: u32 = 0,

    fn better(self: *Sweep, distance: f64, operand: u32, result: u32) void {
        if (distance > self.passed) {
            self.passed = distance;
            self.operand = operand;
            self.result = result;
        }
    }
};

/// How far the float before `r` is past `exact`, in units: the bound `k` holds at `r` if it is below `k`.
fn passed(comptime F: type, r: F, exact: f64) f64 {
    if (std.math.isNan(r)) return std.math.inf(f64);
    const wide: f64 = r;
    const bits: Encoding(F) = @bitCast(r);
    const up = exact > wide;
    // The neighbour of `r` towards the exact value; that of an infinity is the greatest float.
    const before: F = if (r == 0) (if (up) std.math.floatTrueMin(F) else -std.math.floatTrueMin(F)) else @bitCast(if (up == (r > 0)) bits + 1 else bits - 1);
    const unit = @abs(exact) * std.math.floatEps(F) + @as(f64, std.math.floatTrueMin(F));
    const distance = if (up) exact - @as(f64, before) else @as(f64, before) - exact;
    return distance / unit;
}

fn part(comptime F: type, comptime op: Op, first: u64, out: *Sweep) void {
    const Bits = Encoding(F);
    var sweep: Sweep = .{};
    var next: u64 = first;
    const operand: *volatile u64 = &next;
    while (operand.* < 1 << @bitSizeOf(F)) : (operand.* += threads) {
        const bits: Bits = @intCast(operand.*);
        const x: F = @bitCast(bits);
        if (!std.math.isFinite(x)) continue;
        const r = apply(F, op, x);
        const exact: f64 = switch (op) {
            .sin, .@"sin+" => @sin(@as(f64, x)),
            .cos, .@"cos+" => @cos(@as(f64, x)),
            .tan => @tan(@as(f64, x)),
            else => comptime unreachable, // judged in `row` lines alone
        };
        const result: Bits = @bitCast(r);
        sweep.rows += 1;
        sweep.digest +%= (@as(u64, result) +% (@as(u64, bits) << 32) +% 1) *% 0x9e3779b97f4a7c15 ^ @as(u64, bits) *% 0xd6e8feb86659fd93;
        sweep.better(passed(F, r, exact), bits, result);
    }
    out.* = sweep;
}

fn sweepAll(comptime F: type, comptime op: Op) !void {
    var handles: [threads]std.Thread = undefined;
    var parts: [threads]Sweep = undefined;
    for (&handles, &parts, 0..) |*handle, *out, i| handle.* = try std.Thread.spawn(.{}, part, .{ F, op, @as(u64, i), out });
    var all: Sweep = .{};
    for (&handles, &parts) |*handle, *one| {
        handle.join();
        all.rows += one.rows;
        all.digest +%= one.digest;
        all.better(one.passed, one.operand, one.result);
    }
    std.debug.print("sweep {s} {s} {d} {x} {x} {x}\n", .{ @typeName(F), @tagName(op), all.rows, all.digest, all.operand, all.result });
}

fn row(comptime F: type, comptime ops: anytype, text: []const u8) !void {
    const Bits = Encoding(F);
    var bits = try std.fmt.parseInt(Bits, text, 16);
    const operand: *volatile Bits = &bits;
    inline for (ops) |op| {
        const x: F = @bitCast(operand.*);
        std.debug.print("row {s} {s} {x} {x}\n", .{ @typeName(F), @tagName(op), operand.*, @as(Bits, @bitCast(apply(F, op, x))) });
    }
}

pub fn main() !void {
    var lines = std.mem.tokenizeScalar(u8, @embedFile("operands.txt"), '\n');
    while (lines.next()) |line| {
        if (std.mem.eql(u8, line, "sweep")) {
            inline for (.{ f16, f32 }) |F| {
                inline for (families.trig) |op| try sweepAll(F, op);
            }
        }
        inline for (.{ "trig", "exp", "log" }) |family| {
            inline for (.{ f16, f32, f64, f80, f128 }) |F| {
                const start = family ++ " " ++ @typeName(F) ++ " ";
                if (std.mem.startsWith(u8, line, start)) try row(F, @field(families, family), line[start.len..]);
            }
        }
    }
}
