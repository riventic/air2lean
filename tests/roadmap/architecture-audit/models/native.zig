//! Native side of the allocator probes: the real std allocators, stock Zig 0.16.0.
const std = @import("std");
const probe = @import("alloc_probe.zig");

fn show(name: []const u8, result: anytype) void {
    if (result) |v| {
        std.debug.print("{s}={d}\n", .{ name, v });
    } else |e| {
        std.debug.print("{s}=error.{s}\n", .{ name, @errorName(e) });
    }
}

pub fn main() void {
    show("aliasFixedBuffer", probe.aliasFixedBuffer());
    show("aliasPage", probe.aliasPage());
    show("remapFixedBuffer", probe.remapFixedBuffer());
    show("remapPage", probe.remapPage());
    show("remapArena", probe.remapArena());
}
