//! L07 native probe of `opt_pointers.zig` (stock Zig 0.14.1-0.17.1): runs the exported functions
//! themselves and prints one line `<case> <value>` per case on stderr. `OptModel.lean` prints the
//! model's lines for the same cases; `check.sh --native` compares them. The panicking cases are
//! `opt_panic.zig`, one process each.
const std = @import("std");
const op = @import("opt_pointers.zig");

// `noinline` and runtime operands: the conversions run as compiled, not folded.
noinline fn id(comptime T: type, v: T) T {
    return v;
}

pub fn main() void {
    var x: u32 = 7;
    std.debug.print("opt_null_addr {d}\n", .{op.optAddr(id(?*u32, null))});
    std.debug.print("opt_from_zero_null {}\n", .{op.optFromAddr(id(usize, 0)) == null});
    std.debug.print("opt_from_addr {d}\n", .{op.optAddr(op.optFromAddr(id(usize, 0x1000)))});
    std.debug.print("opt_unwrap_same {}\n", .{@intFromPtr(op.optUnwrap(id(?*u32, &x))) == @intFromPtr(&x)});
    std.debug.print("opt_wrap_addr_same {}\n", .{op.optAddr(op.ptrWrap(&x)) == @intFromPtr(&x)});
    const p8: ?*u8 = @ptrCast(id(?*u32, &x));
    std.debug.print("opt_align_unwrap_same {}\n", .{@intFromPtr(op.optAlignUnwrap(p8)) == @intFromPtr(&x)});
}
