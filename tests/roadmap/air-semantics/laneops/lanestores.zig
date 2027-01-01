//! Stores to a lane at a runtime index (`vector_store_elem`), which Zig has up to 0.15.2 (docs/air-semantics.md, V02).

pub fn setU9(v: *@Vector(4, u9), i: usize, x: u9) void {
    v[i] = x;
}

pub fn setBool(v: *@Vector(5, bool), i: usize, x: bool) void {
    v[i] = x;
}

/// Lanes of whole bytes; a NaN's bits stay undefined.
pub fn setFloat(v: *@Vector(3, f32), i: usize, x: f32) void {
    v[i] = x;
}

/// A constant, with Sema's check of the index before it.
pub fn clear(v: *@Vector(4, i24), i: usize) void {
    v[i] = -2;
}

comptime {
    _ = &setU9;
    _ = &setBool;
    _ = &setFloat;
    _ = &clear;
}
