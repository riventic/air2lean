//! X01: the signed item offset of a C pointer (docs/null-pointers.md §Item offsets of C pointers),
//! in the shapes that `zig translate-c` writes: a signed count `d` is the index
//! `@bitCast(@as(isize, d))`, so `q[-1]` is item 2^N - 1 of `q` as a `usize`. One set of roots per
//! pointee size (1, 2, 4, 8, 12 and 16 bytes), exported by every Zig version for a 64-bit and a
//! 32-bit target. `k` is the place of `q` in an eight-item array and `d` the signed count.
//! `signed_native.zig` prints the cases that stay in the array; `Eval.lean` has them and those that
//! leave it.

/// A 12-byte pointee, whose size is not a power of two.
const Triple = extern struct { a: u32, b: u32, c: u32 };

inline fn item(comptime T: type, comptime i: u32) T {
    return if (T == Triple) .{ .a = i, .b = 0xdead, .c = 0xbeef } else i;
}

inline fn key(comptime T: type, v: T) u32 {
    return if (T == Triple) v.a else @truncate(@as(u128, v));
}

inline fn items(comptime T: type) [8]T {
    return .{ item(T, 0), item(T, 1), item(T, 2), item(T, 3), item(T, 4), item(T, 5), item(T, 6), item(T, 7) };
}

/// `q[d]`, read.
inline fn read(comptime T: type, k: usize, d: isize) u32 {
    var buf = items(T);
    const p: [*c]T = &buf;
    const q = p + k;
    return key(T, q[@bitCast(d)]);
}

/// `q[d] = 99`: the place in the array that the store wrote.
inline fn write(comptime T: type, k: usize, d: isize) u32 {
    var buf = items(T);
    const p: [*c]T = &buf;
    const q = p + k;
    q[@bitCast(d)] = item(T, 99);
    inline for (0..8) |i| {
        if (key(T, buf[i]) == 99) return i;
    }
    return 8;
}

/// `r = q + d`, `s = r - d`: the place of `r` (`r - p`, C's pointer difference), 16 if `s == q`,
/// 32 if `r < q`, 64 if `r > q`.
inline fn step(comptime T: type, k: usize, d: isize) u32 {
    var buf = items(T);
    const p: [*c]T = &buf;
    const q = p + k;
    const r = q + @as(usize, @bitCast(d));
    const s = r - @as(usize, @bitCast(d));
    const diff = @divExact(@as(isize, @bitCast(@intFromPtr(r) -% @intFromPtr(p))), @sizeOf(T));
    return @as(u32, @intCast(diff)) + @as(u32, 16) * @intFromBool(s == q) +
        @as(u32, 32) * @intFromBool(r < q) + @as(u32, 64) * @intFromBool(r > q);
}

/// Constant counts: `q[-1]` and `(q - -1)[0]`.
inline fn fixed(comptime T: type, k: usize) u32 {
    var buf = items(T);
    const p: [*c]T = &buf;
    const q = p + k;
    const next = q - @as(usize, @bitCast(@as(isize, -1)));
    return key(T, q[@as(usize, @bitCast(@as(isize, -1)))]) + 16 * key(T, next[0]);
}

pub fn read8(k: usize, d: isize) u32 {
    return read(u8, k, d);
}
pub fn read16(k: usize, d: isize) u32 {
    return read(u16, k, d);
}
pub fn read32(k: usize, d: isize) u32 {
    return read(u32, k, d);
}
pub fn read64(k: usize, d: isize) u32 {
    return read(u64, k, d);
}
pub fn read96(k: usize, d: isize) u32 {
    return read(Triple, k, d);
}
pub fn read128(k: usize, d: isize) u32 {
    return read(u128, k, d);
}

pub fn write8(k: usize, d: isize) u32 {
    return write(u8, k, d);
}
pub fn write16(k: usize, d: isize) u32 {
    return write(u16, k, d);
}
pub fn write32(k: usize, d: isize) u32 {
    return write(u32, k, d);
}
pub fn write64(k: usize, d: isize) u32 {
    return write(u64, k, d);
}
pub fn write96(k: usize, d: isize) u32 {
    return write(Triple, k, d);
}
pub fn write128(k: usize, d: isize) u32 {
    return write(u128, k, d);
}

pub fn step8(k: usize, d: isize) u32 {
    return step(u8, k, d);
}
pub fn step16(k: usize, d: isize) u32 {
    return step(u16, k, d);
}
pub fn step32(k: usize, d: isize) u32 {
    return step(u32, k, d);
}
pub fn step64(k: usize, d: isize) u32 {
    return step(u64, k, d);
}
pub fn step96(k: usize, d: isize) u32 {
    return step(Triple, k, d);
}
pub fn step128(k: usize, d: isize) u32 {
    return step(u128, k, d);
}

pub fn fixed8(k: usize) u32 {
    return fixed(u8, k);
}
pub fn fixed32(k: usize) u32 {
    return fixed(u32, k);
}
pub fn fixed96(k: usize) u32 {
    return fixed(Triple, k);
}

/// The boundary of the rule: the index of a many-item pointer `[*]T` is unsigned.
pub fn many32(k: usize, i: usize) u32 {
    var buf = items(u32);
    const q = @as([*]u32, &buf) + k;
    return q[i];
}

comptime {
    for (.{
        &read8,  &read16,  &read32,  &read64,  &read96,  &read128,
        &write8, &write16, &write32, &write64, &write96, &write128,
        &step8,  &step16,  &step32,  &step64,  &step96,  &step128,
        &fixed8, &fixed32, &fixed96, &many32,
    }) |f| _ = f;
}
