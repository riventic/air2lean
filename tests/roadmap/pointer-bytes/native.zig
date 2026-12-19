// The native control of the audit note's counterexamples: `probe(&0)` and `probeAlign(&0x1001)`
// read a `*u8` at address 0 and a `*u32` at an odd address from integer bytes. Both are illegal
// behaviour, so the result depends on the build mode (expected/native.txt); the model says
// `.illegal` (expected/<version>.txt). `punned` is the model's over-approximation: `true` in
// every mode natively, `.illegal` in the model.
const std = @import("std");
const pb = @import("ptrbytes.zig");

pub fn main() void {
    var zero: usize = 0;
    var odd: usize = 0x1001;
    var target: u32 = 7;
    _ = .{ &zero, &odd };
    std.debug.print("probe {}\n", .{pb.probe(&zero)});
    std.debug.print("probeAlign {}\n", .{pb.probeAlign(&odd)});
    std.debug.print("punned {}\n", .{pb.punned(&target)});
}
