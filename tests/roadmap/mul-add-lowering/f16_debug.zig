//! Native witness for `Dialect.f16MulAddPerFunction`: an aarch64 CPU without `fullfp16` computes an
//! `f16` `@mulAdd` through `f32` or `f64`. A Zig 0.17.1 Debug build does both in one program:
//! `plain` through `f32` (LLVM's GlobalISel), `besideShlSat` through `f64` (GlobalISel does not
//! select its `<<|`, so SelectionDAG compiles the whole function). `f16_native.sh` runs it.
const std = @import("std");

noinline fn plain(a: f16, b: f16, c: f16) f16 {
    return @mulAdd(f16, a, b, c);
}

noinline fn besideShlSat(a: f16, b: f16, c: f16, other: *u32) f16 {
    other.* = other.* <<| 5;
    return @mulAdd(f16, a, b, c);
}

/// The `f16` rows of docs/aarch64-abi.md §`@mulAdd`: the two computations differ on each.
var inputs = [_][3]u16{
    .{ 0xc290, 0xc47c, 0x0ffe },
    .{ 0xbf80, 0x74e8, 0x154e },
    .{ 0xee40, 0xb848, 0x0643 },
    .{ 0x3e00, 0x3c01, 0x8001 },
};

/// A volatile load: the operand is not a constant to the optimizer, which would fold the call.
noinline fn load(p: *volatile u16) f16 {
    return @bitCast(p.*);
}

pub fn main() void {
    var other: u32 = 1;
    for (&inputs) |*in| {
        const a = load(&in[0]);
        const b = load(&in[1]);
        const c = load(&in[2]);
        std.debug.print("{x:0>4} {x:0>4} {x:0>4} {x:0>4} {x:0>4}\n", .{
            in[0],                              in[1],                                             in[2],
            @as(u16, @bitCast(plain(a, b, c))), @as(u16, @bitCast(besideShlSat(a, b, c, &other))),
        });
    }
}
