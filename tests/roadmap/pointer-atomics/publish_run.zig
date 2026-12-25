//! M01 / C09: `publish.zig`'s `publishRead` over std's `FixedBufferAllocator`, whole and translated: a
//! closed program whose runs show that the contract's premises can be met, and in which the mutants'
//! failing schedules are run (`Publish/`).
const std = @import("std");
const publishRead = @import("publish.zig").publishRead;

/// `publishRead` with `room` bytes of memory for the allocator: 8 hold an aligned word at any
/// address of the buffer, 3 hold none (nothing is published).
pub fn publishRun(room: u8) u32 {
    var buffer: [8]u8 = undefined;
    var fba = std.heap.FixedBufferAllocator.init(buffer[0..room]);
    return publishRead(fba.allocator());
}

comptime {
    _ = &publishRun;
}
