//! Native reference for Fnptr.lean and FnptrText.lean: the defined cases of `fnptr.zig`. The cases
//! marked illegal there are not run. `ops_case` runs natively; the model rejects it (Fnptr.lean).
const std = @import("std");
const p = @import("fnptr.zig");

pub fn main() void {
    std.debug.print("apply_case {d} {d}\n", .{ p.apply_case(0), p.apply_case(1) });
    std.debug.print("other_case {d} {d}\n", .{ p.other_case(0), p.other_case(1) });
    std.debug.print("at_case {d} {d}\n", .{ p.at_case(0), p.at_case(4) });
    std.debug.print("text_case {d}\n", .{p.text_case(0)});
    std.debug.print("pick_case {d} {d}\n", .{ p.pick_case(0), p.pick_case(7) });
    std.debug.print("nest_case {d}\n", .{p.nest_case(0)});
    std.debug.print("get_case {d}\n", .{p.get_case(0)});
    std.debug.print("same_case {d} {d} {d} {d}\n", .{ p.same_case(0), p.same_case(1), p.same_case(2), p.same_case(3) });
    std.debug.print("ops_case {d}\n", .{p.ops_case()});
}
