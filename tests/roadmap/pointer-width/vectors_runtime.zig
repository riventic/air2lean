//! T02: a runtime-index lane store (`v[i] = x`, `vector_store_elem`) at both pointer widths: the
//! index is a `usize`, 32 bits on wasm32. Zig 0.15.2 and 0.14.1 only: 0.16.0 and 0.17.1 reject a
//! runtime index into a vector of these lanes ("vector index not comptime known").
//! `vectors_runtime_native.zig` prints each case; `PointerWidth/VectorsRuntime/*/*/Lines.lean`
//! prints the model's lines.

/// A `u9` lane `i` stored at a runtime index: bytes 0..2 of the image (byte 3 holds padding).
pub fn u9At(i: usize, x: u16) u32 {
    var v: [1]@Vector(3, u9) = .{@splat(0x101)};
    v[0][i] = @truncate(x);
    const bytes: *const [@sizeOf(@Vector(3, u9))]u8 = @ptrCast(&v);
    return @as(u32, bytes[0]) | @as(u32, bytes[1]) << 8 | @as(u32, bytes[2]) << 16;
}

/// A `bool` lane `i` set at a runtime index.
pub fn boolAt(i: usize) u8 {
    var v: [1]@Vector(8, bool) = .{@splat(false)};
    v[0][i] = true;
    const bytes: *const [1]u8 = @ptrCast(&v);
    return bytes[0];
}

comptime {
    _ = &u9At;
    _ = &boolAt;
}
