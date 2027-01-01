//! The native results of the roots of constants.zig, in source order, and of `unions`: `NAME RESULT`.
const std = @import("std");
const roots = @import("roots");
const U = extern union { a: u32, b: u32 };

noinline fn same(p: *const anyopaque, q: *const anyopaque) u32 {
    return @intFromBool(p == q);
}
/// One Zig type and equal bytes, but two values, which Zig 0.14 keeps as two objects: why a constant's key has its
/// value and not its bytes. Native only: the translator refuses an `extern` union constant from Zig 0.15 on.
fn unions() u32 {
    const a: U = .{ .a = 74 };
    const b: U = .{ .b = 74 };
    return same(&a, &b);
}

pub fn main() void {
    // The names themselves since Zig 0.17.
    inline for (comptime std.meta.declarations(roots)) |decl| {
        const name = if (@TypeOf(decl) == [:0]const u8) decl else decl.name;
        std.debug.print("{s} {d}\n", .{ name, @field(roots, name)() });
    }
    std.debug.print("unions {d}\n", .{unions()});
}
