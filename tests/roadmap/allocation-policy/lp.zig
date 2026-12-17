const std = @import("std");
const lists = @import("lists");

/// M03: the allocating functions of `examples/lists` over `std.heap.page_allocator`, each one
/// run from inputs made from `n` and `seed` and every result freed. A failed call gives
/// `maxInt(u64)` (every one of them returns `error.OutOfMemory` only).
const fail = std.math.maxInt(u64);
const a = std.heap.page_allocator;

fn word(seed: u64, i: usize) u32 {
    return @truncate((seed *% 2654435761) +% i *% 40503);
}

pub export fn lp_sum_range(n: usize) u64 {
    return lists.sumRange(a, n) catch fail;
}

pub export fn lp_list_sum(n: usize, seed: u64) u64 {
    var xs: [32]u32 = undefined;
    const k = @min(n, xs.len);
    for (xs[0..k], 0..) |*x, i| x.* = word(seed, i);
    return lists.listSum(a, xs[0..k]) catch fail;
}

pub export fn lp_evens(n: usize, seed: u64) u64 {
    var xs: [32]u32 = undefined;
    const k = @min(n, xs.len);
    for (xs[0..k], 0..) |*x, i| x.* = word(seed, i);
    const e = lists.evens(a, xs[0..k]) catch return fail;
    defer a.free(e);
    var s: u64 = e.len;
    for (e) |x| s = s *% 31 +% x;
    return s;
}

pub export fn lp_dupe(n: usize, seed: u64) u64 {
    var xs: [64]u8 = undefined;
    const k = @min(n, xs.len);
    for (xs[0..k], 0..) |*x, i| x.* = @truncate(word(seed, i));
    const d = lists.dupe(a, xs[0..k]) catch return fail;
    defer a.free(d);
    var s: u64 = d.len;
    for (d) |x| s = s *% 31 +% x;
    return s;
}

pub export fn lp_dupe_z_len(n: usize, seed: u64) u64 {
    var xs: [64]u8 = undefined;
    const k = @min(n, xs.len);
    for (xs[0..k], 0..) |*x, i| x.* = @truncate(word(seed, i));
    return lists.dupeZLen(a, xs[0..k]) catch fail;
}
