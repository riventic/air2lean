//! One function per value-op family whose operands Sema gives one type (`Air.zig`: "Both
//! operands are guaranteed to be the same type"). `operand_cli.py` edits each version's export
//! so that the operands (or the result) disagree, which no Zig source gives, and requires the
//! checker to reject it (`CheckCtx.checkOperandsAgree`); each export unedited is the accepted
//! control.

pub fn cmpLt(a: u8, b: u8) bool {
    return a < b;
}

/// Two error sets: Sema compares them without a coercion (`zirCmpEq`), so the operand types
/// differ in every version's export and stay accepted.
pub fn cmpErr(e: error{ A, B }) bool {
    return e == error.A;
}

pub fn add(a: i8, b: i8) i8 {
    return a + b;
}

pub fn divTrunc(a: i8, b: i8) i8 {
    return @divTrunc(a, b);
}

pub fn divFloat(a: f32, b: f32) f32 {
    return a / b;
}

pub fn minOf(a: i8, b: i8) i8 {
    return @min(a, b);
}

pub fn bitAnd(a: u8, b: u8) u8 {
    return a & b;
}

pub fn addOverflows(a: i8, b: i8) u1 {
    return @addWithOverflow(a, b)[1];
}

pub fn mulAdd(a: f32, b: f32, c: f32) f32 {
    return @mulAdd(f32, a, b, c);
}

pub fn notBits(a: u8) u8 {
    return ~a;
}

pub fn absInt(a: i8) u8 {
    return @abs(a);
}

pub fn negFloat(a: f32) f32 {
    return -a;
}

pub fn vecLt(a: @Vector(4, i8), b: @Vector(4, i8)) @Vector(4, bool) {
    return a < b;
}

pub fn vecSelect(p: @Vector(4, bool), a: @Vector(4, i8), b: @Vector(4, i8)) @Vector(4, i8) {
    return @select(i8, p, a, b);
}

comptime {
    _ = &cmpLt;
    _ = &cmpErr;
    _ = &add;
    _ = &divTrunc;
    _ = &divFloat;
    _ = &minOf;
    _ = &bitAnd;
    _ = &addOverflows;
    _ = &mulAdd;
    _ = &notBits;
    _ = &absInt;
    _ = &negFloat;
    _ = &vecLt;
    _ = &vecSelect;
}
