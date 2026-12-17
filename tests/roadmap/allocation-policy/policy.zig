const std = @import("std");

/// M03 at the OS level: `count` (at most six) requests of `s0`, `s1`, ... bytes to
/// `std.heap.page_allocator`, in order. Each success writes its first and last byte and is freed
/// at once, or, with `hold`, after the last request (so that its pages count against a budget).
/// Bit `i` of the result is set when request `i` succeeded. The page allocator maps each nonzero
/// request with one `mmap` of its page-rounded length, so the failure decision of attempt `i` is
/// the OS's: the model's `Mem.mapDenied`, natively the kernel's (`native.zig` makes it the same
/// policy's).
pub export fn policy_run(hold: bool, count: usize, s0: usize, s1: usize, s2: usize, s3: usize,
    s4: usize, s5: usize) u64 {
    const a = std.heap.page_allocator;
    const sizes = [6]usize{ s0, s1, s2, s3, s4, s5 };
    var held = [6]?[]u8{ null, null, null, null, null, null };
    var bits: u64 = 0;
    for (sizes[0..@min(count, 6)], 0..) |n, i| {
        const s = a.alloc(u8, n) catch continue;
        if (n != 0) {
            s[0] = 1;
            s[n - 1] = 1;
        }
        bits |= @as(u64, 1) << @intCast(i);
        if (hold) held[i] = s else a.free(s);
    }
    for (held) |h| {
        if (h) |s| a.free(s);
    }
    return bits;
}
