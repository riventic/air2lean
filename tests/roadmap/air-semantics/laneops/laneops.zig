//! Vector operations with a constant operand, and `@reduce` of floats (docs/air-semantics.md, V02).

pub fn negate(v: @Vector(4, i32)) @Vector(4, i32) {
    return -v;
}

/// Sema's checks compare each operand with a constant vector.
pub fn quotient(a: @Vector(4, i32), b: @Vector(4, i32)) @Vector(4, i32) {
    return @divTrunc(a, b);
}

pub fn addOdd(v: @Vector(3, u16)) @Vector(3, u16) {
    return v +% @Vector(3, u16){ 1, 3, 5 };
}

pub fn scaled(v: @Vector(2, f32)) @Vector(2, f32) {
    return v * @Vector(2, f32){ 0.5, -2.0 };
}

pub fn choose(p: @Vector(2, bool), v: @Vector(2, u8)) @Vector(2, u8) {
    return @select(u8, p, v, @Vector(2, u8){ 7, 9 });
}

pub fn interleaved(v: @Vector(2, u8)) @Vector(4, u8) {
    return @shuffle(u8, v, @Vector(2, u8){ 7, 9 }, @Vector(4, i32){ 0, -1, 1, -2 });
}

pub fn sum32(v: @Vector(4, f32)) f32 {
    return @reduce(.Add, v);
}

pub fn product64(v: @Vector(2, f64)) f64 {
    return @reduce(.Mul, v);
}

pub fn least16(v: @Vector(3, f16)) f16 {
    return @reduce(.Min, v);
}

/// Not `f128`: Zig 0.16.0's x86_64 backend crashes on its `@reduce(.Max)`.
pub fn greatest64(v: @Vector(2, f64)) f64 {
    return @reduce(.Max, v);
}

/// On aarch64 compiler_rt reads the lanes, which must be canonical.
pub fn sum80(v: @Vector(2, f80)) f80 {
    return @reduce(.Add, v);
}

pub fn product80(v: @Vector(2, f80)) f80 {
    return @reduce(.Mul, v);
}

comptime {
    _ = &negate;
    _ = &quotient;
    _ = &addOdd;
    _ = &scaled;
    _ = &choose;
    _ = &interleaved;
    _ = &sum32;
    _ = &product64;
    _ = &least16;
    _ = &greatest64;
    _ = &sum80;
    _ = &product80;
}
