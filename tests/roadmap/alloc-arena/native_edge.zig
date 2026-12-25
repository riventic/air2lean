//! The patched arena (`upstream/arena-fix.patch`) over a node: the requests of `2^64 - 2^k` and one byte less at
//! alignment `2^k`, for every `k`. No memory can serve them, so each gives `null` (`ArenaSpecFixed/Bound.lean`
//! runs the translation on the same requests).
const std = @import("std");
const ArenaAllocator = @import("heap_ArenaAllocator.zig");

var buffer: [256]u8 = undefined;

pub fn main() void {
    var nulls: usize = 0;
    for (0..64) |k| {
        for (0..2) |less| {
            var fba = std.heap.FixedBufferAllocator.init(&buffer);
            var arena = ArenaAllocator.init(fba.allocator());
            const a = arena.allocator();
            if (a.rawAlloc(8, .@"1", 0) == null) @panic("the arena got no node");
            const alignment: std.mem.Alignment = @enumFromInt(k);
            const n = (0 -% alignment.toByteUnits()) - less;
            if (a.rawAlloc(n, alignment, 0) == null) nulls += 1;
        }
    }
    std.debug.print("edge null {d} of 128\n", .{nulls});
}
