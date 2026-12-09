const std = @import("std");

/// 4096 bytes whose type is 16-aligned, so that the padding before the arena's first node (its
/// `Node` is word-aligned) does not depend on where the buffer is placed: the child's `end_index`
/// below is the same in every placement, natively and in the model. (A declared `align(16)` would
/// not do: the AIR export does not record it, docs/fuzzing.md.)
var buffer: [256]u128 = undefined;

// M02: growth through `remap` (`how` 0) and `realloc` (1) of a block of a `std.heap.ArenaAllocator`
// over a `FixedBufferAllocator` child, observed as one word with `fba.zig`'s `fba_grow` bits:
//   bit 0  the call returned a block          bit 1  at another address (the block moved)
//   bit 2  the kept bytes are the old ones    bit 3  the block's last byte is writable
//   bit 4  the block behind it kept its bytes (`behind`)
//   bits 8 and up: the child's `end_index` afterwards (the arena's nodes use it up)
// A failed call gives bit 2 (and 4) alone: the old block is still live, with its bytes and length.

fn pattern(i: usize) u8 {
    return @truncate(i *% 31 +% 7);
}

fn kept(s: []const u8) bool {
    for (s, 0..) |b, i| {
        if (b != pattern(i)) return false;
    }
    return true;
}

/// A block of `n` bytes (holding `pattern`) grows or shrinks to `m > 0` bytes. With `behind`, an
/// 8-byte block is allocated after it, so it is not the arena's last allocation.
pub export fn arena_grow(n: usize, m: usize, how: u8, behind: bool) u64 {
    var fba = std.heap.FixedBufferAllocator.init(std.mem.asBytes(&buffer));
    var arena = std.heap.ArenaAllocator.init(fba.allocator());
    defer arena.deinit();
    const a = arena.allocator();
    const s = a.alloc(u8, n) catch return 32;
    for (s, 0..) |*b, i| b.* = pattern(i);
    const t: []u8 = if (behind) a.alloc(u8, 8) catch return 32 else &.{};
    @memset(t, 0x5A);
    const got: ?[]u8 = if (how == 0) a.remap(s, m) else a.realloc(s, m) catch null;
    var r: u64 = 0;
    if (got) |g| {
        r |= 1;
        if (@intFromPtr(g.ptr) != @intFromPtr(s.ptr)) r |= 2;
        if (kept(g[0..@min(n, m)])) r |= 4;
        g[m - 1] = 0xA5;
        if (g[m - 1] == 0xA5) r |= 8;
    } else if (kept(s)) r |= 4;
    var same = behind;
    for (t) |b| {
        if (b != 0x5A) same = false;
    }
    if (same) r |= 16;
    return r | @as(u64, fba.end_index) << 8;
}
