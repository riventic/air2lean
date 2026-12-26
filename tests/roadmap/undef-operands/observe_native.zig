//! The native results of observe.zig: `NAME RESULT`, the lines of `real*` and `undefCarry` as in
//! expected-observe.txt; the other `undef*` lines may differ between two builds.
const std = @import("std");
const observe = @import("observe.zig");

pub fn main() void {
    _ = observe;
    const names = .{
        "IsSet", "IsNull",   "Unwraps", "SliceSet",   "SetInMemory", "CIsNull",  "Equal",
        "OptEqual", "Below", "AddressBit", "FieldBit", "ItemSet",     "Exchange", "Carry",
        "ArrayItem", "ItemOfItem",
    };
    inline for (names) |name| {
        inline for (.{ "undef", "real" }) |kind| {
            const f = @extern(*const fn () callconv(.c) bool, .{ .name = kind ++ name });
            std.debug.print("{s}{s} {}\n", .{ kind, name, f() });
        }
    }
}
