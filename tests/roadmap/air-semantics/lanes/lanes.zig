//! Vectors of float lanes, and vectors made of their lanes (`Air2Lean/SemVecLane.lean`).
//! `type_certificates.py` elaborates the certificates.

const F = @Vector(4, f32);
const D = @Vector(2, f64);

pub fn param(v: F) f32 {
    return v[1];
}

pub fn result(x: f64) D {
    return @splat(x);
}

pub fn add(a: F, b: F) F {
    return a + b;
}

pub fn scaled(a: D, x: f64) D {
    return a * @as(D, @splat(x)) - a;
}

pub fn less(a: F, b: F) @Vector(4, bool) {
    return a < b;
}

pub fn select(p: @Vector(4, bool), a: F, b: F) F {
    return @select(f32, p, a, b);
}

pub fn shuffled(a: F, b: F) F {
    return @shuffle(f32, a, b, @Vector(4, i32){ 0, -1, 2, -3 });
}

/// The same as an operand.
pub fn shuffledAdd(a: F, b: F) F {
    return @shuffle(f32, a, b, @Vector(4, i32){ 3, -4, 1, 0 }) + a;
}

/// A vector made of the items of an array.
pub fn made(xs: [4]f32) F {
    const v: F = xs;
    return v + v;
}

/// The same of integers.
pub fn madeInts(xs: [3]u16, k: u16) @Vector(3, u16) {
    const v: @Vector(3, u16) = xs;
    return v +% @as(@Vector(3, u16), @splat(k));
}

/// Read by lane and cast back to an array.
pub fn castBack(x: u32, y: u32) u32 {
    var a = [2]u32{ x, y };
    _ = &a;
    const v: @Vector(2, u32) = a;
    const b: [2]u32 = v;
    return v[1] -% b[0];
}

pub fn load(p: *const F) F {
    return p.*;
}

pub fn store(p: *D, v: D) void {
    p.* = v;
}

/// No certificate: a reduction of floats.
pub fn reduced(v: F) f32 {
    return @reduce(.Add, v);
}

comptime {
    _ = &param;
    _ = &result;
    _ = &add;
    _ = &scaled;
    _ = &less;
    _ = &select;
    _ = &shuffled;
    _ = &shuffledAdd;
    _ = &made;
    _ = &madeInts;
    _ = &castBack;
    _ = &load;
    _ = &store;
    _ = &reduced;
}
