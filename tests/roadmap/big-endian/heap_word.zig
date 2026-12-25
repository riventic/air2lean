//! T03 / M01: a word from the caller's `std.mem.Allocator` at both byte orders, written atomically
//! and read back through its bytes. The allocator is an open interface of the translation
//! (`--allocator-model translated` with the registry of `mem.Allocator`), so
//! `BigEndian/HeapWord/<V>/Proofs.lean` proves the function for every allocator that meets the
//! contract; `heap_word_run.zig` runs it over std's `FixedBufferAllocator`. The endian-aware test
//! runs natively on s390x, mips64 and x86_64 (`check.sh --native`).
const std = @import("std");

/// The first byte of the heap word that holds `x` on top, its last byte at the bottom.
pub fn heapWord(a: std.mem.Allocator, x: u32) !u32 {
    const p = try a.create(u32);
    defer a.destroy(p);
    @atomicStore(u32, p, x, .seq_cst);
    const b: *const [4]u8 = @ptrCast(p);
    return @as(u32, b[0]) << 24 | @as(u32, b[3]);
}

comptime {
    _ = &heapWord;
}

test "heap word" {
    const big = @import("builtin").cpu.arch.endian() == .big;
    const want: u32 = if (big) 0x0A00_000D else 0x0D00_000A;
    // `testing.allocator` also fails the test if the word is not given back.
    for ([_]std.mem.Allocator{ std.testing.allocator, std.heap.page_allocator }) |a|
        try std.testing.expectEqual(want, try heapWord(a, 0x0A0B_0C0D));
    try std.testing.expectError(error.OutOfMemory, heapWord(std.testing.failing_allocator, 1));
}
