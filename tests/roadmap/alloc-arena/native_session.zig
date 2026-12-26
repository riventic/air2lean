//! The sessions of `session.zig`, natively: over the arena and over the fixed buffer itself, with too little
//! memory for one or both requests and with enough (`Session/Eval.lean` runs the translation on the same
//! requests). The replies for these capacities do not depend on the buffer's alignment. The wrong clients are
//! not run: natively a read after the reset is a fault.
const std = @import("std");
const session = @import("session.zig");

pub fn main() void {
    for ([_]usize{ 0, 32, 64, 100, 120, 5000 }) |cap| {
        std.debug.print("session {d}: {x} {x}\n", .{ cap, session.arena_session(7, cap), session.arena_session_fixed(7, cap) });
    }
    std.debug.print("close {d}\n", .{session.arena_close(3, true)});
}
