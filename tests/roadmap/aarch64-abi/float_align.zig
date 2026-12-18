//! T04: the aarch64 float alignment caps. Zig 0.17.1 (LLVM 22) aligns `f80` to 8 bytes on both
//! aarch64 profiles, and `f128` on aarch64-macos (where it is not `c_longdouble`); before 0.17 both
//! align to 16 (the native `float` rows of `expected/<zig>/<triple>-ReleaseSafe.txt`, and the
//! whole images of `image.zig`). Each function puts such a value in memory, alone, in an `auto`
//! struct whose layout the cap moves, or in an array, and reads it back through a pointer, so its
//! translation binds the encoding of the type in memory (`test_float_align.py`).

pub const S80 = struct { a: u8, f: f80 };
pub const S128 = struct { a: u8, f: f128 };

pub fn load80(p: *const f80) f80 {
    return p.*;
}

pub fn load128(p: *const f128) f128 {
    return p.*;
}

pub fn alone80(x: f80) f80 {
    var v = x;
    return load80(&v);
}

pub fn alone128(x: f128) f128 {
    var v = x;
    return load128(&v);
}

pub fn field80(x: f80) f80 {
    var s: S80 = .{ .a = 1, .f = x };
    return load80(&s.f);
}

pub fn field128(x: f128) f128 {
    var s: S128 = .{ .a = 1, .f = x };
    return load128(&s.f);
}

pub fn item80(x: f80) f80 {
    var a = [3]f80{ 0, x, 2 };
    return load80(&a[1]);
}

pub fn item128(x: f128) f128 {
    var a = [3]f128{ 0, x, 2 };
    return load128(&a[1]);
}

comptime {
    _ = &alone80;
    _ = &alone128;
    _ = &field80;
    _ = &field128;
    _ = &item80;
    _ = &item128;
}
