//! Source of `air/0.16.0` (README.md; exports.json).
const Pair = struct { a: u32, b: u32 };

fn mk() Pair {
    var s: Pair = undefined;
    s.a = 1;
    return s;
}
pub fn fieldA() u32 {
    var s: Pair = undefined;
    s.a = 1;
    return s.a;
}
pub fn fieldB() u32 {
    var s: Pair = undefined;
    s.a = 1;
    return s.b;
}
pub fn copyA() u32 {
    const s = mk();
    return s.a;
}
pub fn copyB() u32 {
    const s = mk();
    return s.b;
}
pub fn wholeRead() u32 {
    var x: u32 = undefined;
    _ = &x;
    return x +% 1;
}
pub fn writtenRead() u32 {
    var x: u32 = undefined;
    x = 5;
    return x +% 1;
}
pub fn condWrite(c: bool) u32 {
    var x: u32 = undefined;
    if (c) x = 5;
    return x +% 1;
}
pub fn branchOut(c: bool) u32 {
    var x: u32 = 0;
    b: {
        x = undefined;
        if (c) break :b;
        x = 5;
    }
    return x +% 1;
}

comptime {
    _ = &fieldA;
    _ = &fieldB;
    _ = &copyA;
    _ = &copyB;
    _ = &wholeRead;
    _ = &writtenRead;
    _ = &condWrite;
    _ = &branchOut;
}
