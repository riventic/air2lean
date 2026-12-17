//! L09 negative test: a vector of `u9` lanes in memory with the C backend. Each lane is a C
//! `uint16_t` holding an integer with padding bits, whose stores and loads this backend's model
//! does not state (`Dialect.intPadding` is unknown for it): `strided.sh` requires the translator
//! to reject it.

pub export fn u9Image(a: u16, b: u16, c: u16) u64 {
    const x: @Vector(3, u9) = [3]u9{ @truncate(a), @truncate(b), @truncate(c) };
    var v: [1]@Vector(3, u9) = .{x};
    const bytes: *const [6]u8 = @ptrCast(&v);
    var r: u64 = 0;
    inline for (0..6) |k| r |= @as(u64, bytes[k]) << (8 * k);
    return r;
}
