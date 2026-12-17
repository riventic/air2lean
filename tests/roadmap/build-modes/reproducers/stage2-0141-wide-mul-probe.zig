//! Probe for docs/architecture-audit/2026-12-17-stage2-0141-u128-mul-overflow.md:
//! `@mulWithOverflow` and `*%` on wide integers (65..128 bits), both signednesses (`*|` above 64
//! bits does not compile on Zig 0.14.1's self-hosted x86_64 backend). Operands come through
//! volatile loads, so nothing folds at comptime. It prints one line per case to stderr; compare
//! the outputs of `zig run -OReleaseSafe -fllvm -mcpu=baseline` and `-fno-llvm` on x86_64-linux
//! (Zig 0.14.1 and 0.15.2: `std.meta.Int`).
const std = @import("std");

fn Probe(comptime T: type) type {
    return struct {
        noinline fn ov(a: T, b: T) struct { T, u1 } {
            const r = @mulWithOverflow(a, b);
            return .{ r[0], r[1] };
        }
        noinline fn wrap(a: T, b: T) T {
            return a *% b;
        }
    };
}

fn run(comptime T: type) void {
    const bits = @typeInfo(T).int.bits;
    const signed = @typeInfo(T).int.signedness == .signed;
    const W = std.meta.Int(.unsigned, bits);
    const P = Probe(T);
    // Operand patterns: powers of two, all-ones runs, mixed words.
    var vals: [64]W = undefined;
    var n: usize = 0;
    var k: u16 = 0;
    while (k < bits) : (k += 7) {
        vals[n] = @as(W, 1) << @intCast(k);
        n += 1;
        vals[n] = (@as(W, 1) << @intCast(k)) -% 1;
        n += 1;
    }
    vals[n] = 3;
    n += 1;
    vals[n] = @truncate(@as(u128, 0x9e3779b97f4a7c15_f39cc0605cedc834));
    n += 1;
    vals[n] = ~@as(W, 0);
    n += 1;
    var va: W = undefined;
    var vb: W = undefined;
    const pa: *volatile W = &va;
    const pb: *volatile W = &vb;
    for (vals[0..n]) |x| for (vals[0..n]) |y| {
        pa.* = x;
        pb.* = y;
        const a: T = @bitCast(pa.*);
        const b: T = @bitCast(pb.*);
        const r = P.ov(a, b);
        const w = P.wrap(a, b);
        std.debug.print("{s}{d} {x} {x} ov={x},{d} wrap={x}\n", .{
            if (signed) "i" else "u", bits,
            @as(W, @bitCast(a)),      @as(W, @bitCast(b)),
            @as(W, @bitCast(r[0])),   r[1],
            @as(W, @bitCast(w)),
        });
    };
}

pub fn main() void {
    inline for (.{ 65, 72, 96, 100, 127, 128 }) |bits| {
        run(std.meta.Int(.unsigned, bits));
        run(std.meta.Int(.signed, bits));
    }
}
