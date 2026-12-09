//! Native probe of `ptr_values.zig` (stock Zig 0.14.1-0.17.1). Each line is
//! `<function> [<input>] <result>`; `ModelPtrValues.lean` prints the same lines from the
//! translation. Only address facts and values are printed, never a raw address.
const std = @import("std");
const pv = @import("ptr_values.zig");

fn print(comptime fmt: []const u8, args: anytype) void {
    std.debug.print(fmt, args);
}

pub fn main() void {
    const inputs = [_]u32{ 0, 1, 7, 0xffffffff };
    print("selfEqual {}\n", .{pv.selfEqual()});
    print("distinctLocals {}\n", .{pv.distinctLocals()});
    print("fieldDistance {d}\n", .{pv.fieldDistance()});
    for (inputs) |x| print("callItemDistance {d} {d}\n", .{ x, pv.callItemDistance(x) });
    for (inputs) |x| print("unionRoundTrip {d} {d}\n", .{ x, pv.unionRoundTrip(x) });
    for (inputs) |x| print("unionIntOnly {d} {d}\n", .{ x, pv.unionIntOnly(x) });
}
