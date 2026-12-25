//! T03 / M01: `heap_word.zig`'s `heapWord` over std's `FixedBufferAllocator`, the whole program
//! translated for each target (`--allocator-model translated`): the model that is compared with the
//! native run holds no hand-written allocator. `heap_word_run_native.zig` prints each case;
//! `BigEndian/HeapWordRun/<V>/Diff.lean` prints the model's lines.
const std = @import("std");
const heapWord = @import("heap_word.zig").heapWord;

/// `heapWord` with `room` bytes of memory for the allocator: 8 hold an aligned word at every
/// address of the buffer, 3 hold none (`error.OutOfMemory`).
pub fn heapWordRun(x: u32, room: u8) !u32 {
    var buffer: [8]u8 = undefined;
    var fba = std.heap.FixedBufferAllocator.init(buffer[0..room]);
    return heapWord(fba.allocator(), x);
}

comptime {
    _ = &heapWordRun;
}

test "heap word in a fixed buffer" {
    const big = @import("builtin").cpu.arch.endian() == .big;
    try std.testing.expectEqual(@as(u32, if (big) 0x0A00_000D else 0x0D00_000A), try heapWordRun(0x0A0B_0C0D, 8));
    try std.testing.expectError(error.OutOfMemory, heapWordRun(1, 3));
}
