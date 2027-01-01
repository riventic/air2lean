//! The native results of the roots of constants.zig, in source order: `NAME RESULT`.
const std = @import("std");
const roots = @import("roots");
pub fn main() void {
    // The names themselves since Zig 0.17.
    inline for (comptime std.meta.declarations(roots)) |decl| {
        const name = if (@TypeOf(decl) == [:0]const u8) decl else decl.name;
        std.debug.print("{s} {d}\n", .{ name, @field(roots, name)() });
    }
}
