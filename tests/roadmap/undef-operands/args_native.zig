//! The native results of args.zig's defined roots: `NAME X RESULT` (expected-args.txt).
const std = @import("std");
const args = @import("args.zig");

pub fn main() void {
    const roots = .{
        "argInt",      "argSigned",   "argWide",       "argFloat",  "argBool",
        "argEnum",     "argStruct",   "argPartial",    "argPacked", "argOptional",
        "argErrorSet", "argErrorUnion", "argUnion",    "argArray",  "argVector",
        "argSlice",    "argPointer",  "argOptPointer", "argPassed", "argAround",
        "argIndirect", "argIndirectPtr",
    };
    _ = args;
    inline for (roots) |name| {
        const f = @extern(*const fn (u32) callconv(.c) u32, .{ .name = name });
        for ([_]u32{ 0, 5, 4294967294 }) |x| std.debug.print("{s} {d} {d}\n", .{ name, x, f(x) });
    }
}
