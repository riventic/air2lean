//! T02: `c_char` under each C ABI. It is an unsigned byte on aarch64-linux (AAPCS64) and a signed
//! one on x86_64-linux and wasm32; the AIR names no C type, so the translation of each target's
//! export has that target's integer. Each function returns what native code and the model must
//! agree on: widening to `c_int`, the range, shifts, comparisons and wrapping and checked
//! arithmetic. `c_char_native.zig` prints each case; `PointerWidth/CChar/*/*/Lines.lean` prints
//! the model's.
const std = @import("std");

/// A byte read as a `c_char` and widened to `c_int`: 255 is -1 when `c_char` is signed.
pub fn fromByte(b: u8) c_int {
    const c: c_char = @bitCast(b);
    return c;
}

/// `maxInt(c_char)` and `minInt(c_char)` as `c_int`s, as `max * 1000 + min`.
pub fn range() c_int {
    return @as(c_int, std.math.maxInt(c_char)) * 1000 + std.math.minInt(c_char);
}

/// Shift right by one: arithmetic when signed, logical when unsigned.
pub fn shr(b: u8) u8 {
    const c: c_char = @bitCast(b);
    return @bitCast(c >> 1);
}

/// Ordering of two bytes as `c_char`s.
pub fn less(a: u8, b: u8) bool {
    const x: c_char = @bitCast(a);
    const y: c_char = @bitCast(b);
    return x < y;
}

/// Wrapping increment.
pub fn wrapSucc(b: u8) u8 {
    const c: c_char = @bitCast(b);
    return @bitCast(c +% 1);
}

/// Checked increment: overflows at `maxInt(c_char)` only.
pub fn succ(b: u8) u8 {
    const c: c_char = @bitCast(b);
    return @bitCast(c + 1);
}

/// The checked increment of `maxInt(c_char)`: illegal behaviour on every target (ReleaseSafe
/// panics; `c_char_overflow.zig`).
pub fn succMax() c_char {
    var c: c_char = std.math.maxInt(c_char);
    _ = &c;
    return c + 1;
}

/// A C string's bytes compared as `c_char`s, as C's `strcmp` sign on these ABIs: the sign of the
/// first difference.
pub fn cmpFirst(a: u8, b: u8) c_int {
    const x: c_int = @as(c_char, @bitCast(a));
    const y: c_int = @as(c_char, @bitCast(b));
    return std.math.sign(x - y);
}

comptime {
    _ = &fromByte;
    _ = &range;
    _ = &shr;
    _ = &less;
    _ = &wrapSucc;
    _ = &succ;
    _ = &succMax;
    _ = &cmpFirst;
}
