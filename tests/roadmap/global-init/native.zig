//! The native results of the roots of parts.zig, tls.zig or escape.zig (the module `roots`), in
//! source order: `NAME RESULT` (expected-*.txt). A `u` root reads an `undefined` part or the
//! number of an error: its native value is no evidence, so it does not run.
const std = @import("std");
const roots = @import("roots");
pub fn main() void {
    // The names themselves since Zig 0.17.
    inline for (comptime std.meta.declarations(roots)) |decl| {
        const name = if (@TypeOf(decl) == [:0]const u8) decl else decl.name;
        if (name[0] == 'u') continue;
        std.debug.print("{s} {d}\n", .{ name, @field(roots, name)() });
    }
}
