//! L09 runtime-index lane stores at the element stride, translated (Zig 0.15.2 only: 0.14.1's
//! self-hosted x86_64 backend does not implement `vector_store_elem`, and 0.16.0 rejects a
//! runtime vector index). `v[i] = x` stores `x` in lane `i`'s cell, `@sizeOf(T)` bytes at byte
//! `i * @sizeOf(T)`, or at bit `i` of a `bool` vector (`Zig.storeCellAt`, `Zig.storeLaneAt`); an
//! index past the lanes is the `outOfBounds` panic. `strided_runtime_main.zig` prints the results
//! natively; `StridedRuntimeChecks.lean` checks them on the translation.

/// Bytes `bytes[0..n]` as a little-endian integer.
fn word(comptime n: usize, bytes: *const [n]u8) u64 {
    var r: u64 = 0;
    inline for (0..n) |k| r |= @as(u64, bytes[k]) << (8 * k);
    return r;
}

/// Four `u9` lanes: lane `i` set to `x`; bytes 0..7.
pub export fn u9At(i: usize, x: u16) u64 {
    var v: [1]@Vector(4, u9) = undefined;
    v[0] = .{ 0x101, 0x102, 0x103, 0x104 };
    v[0][i] = @truncate(x);
    const bytes: *const [16]u8 = @ptrCast(&v);
    return word(8, bytes[0..8]);
}

/// Three `i24` lanes (sign-extended to 32 bits): lane `i` set to `x`; bytes 4..11.
pub export fn i24At(i: usize, x: i32) u64 {
    var v: [1]@Vector(3, i24) = undefined;
    v[0] = .{ -1, 2, -3 };
    v[0][i] = @truncate(x);
    const bytes: *const [16]u8 = @ptrCast(&v);
    return word(8, bytes[4..12]);
}

/// Two `f80` lanes at a 16-byte stride: lane `i` set to `x`; the significands of both lanes
/// combined.
pub export fn f80At(i: usize, x: f64) u64 {
    var v: [1]@Vector(2, f80) = undefined;
    v[0] = .{ 2.0, -4.0 };
    v[0][i] = @floatCast(x);
    const bytes: *const [32]u8 = @ptrCast(&v);
    return word(8, bytes[0..8]) ^ word(8, bytes[16..24]) >> 1;
}

/// Twelve `bool` lanes (two bytes): lane `i` set to `x`; byte 0 and lanes 8..11 (the bits of
/// byte 1 past the lanes are undefined: no byte read).
pub export fn boolAt(i: usize, x: bool) u64 {
    var v: [1]@Vector(12, bool) = undefined;
    v[0] = .{ true, false, true, false, true, false, true, false, true, false, true, false };
    v[0][i] = x;
    const bytes: *const [2]u8 = @ptrCast(&v);
    var r = word(1, bytes[0..1]);
    inline for (8..12) |k| r |= @as(u64, @intFromBool(v[0][k])) << k;
    return r;
}
