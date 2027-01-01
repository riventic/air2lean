//! `==` and `!=` of errors and of `bool`s (`Air2Lean/SemCompare.lean`). `type_certificates.py` elaborates the
//! certificates.

const E = error{ Bad, Other };
const Code = @TypeOf(@intFromError(error.Bad));
const Wide = error{ Bad, Other, More };

pub fn errors(a: anyerror, b: anyerror) bool {
    return a == b;
}

pub fn isBad(e: anyerror) bool {
    return e == error.Bad;
}

pub fn notBad(e: anyerror) bool {
    return error.Bad != e;
}

pub fn caught(p: *const E!u32) bool {
    if (p.*) |_| return false else |e| return e == error.Other;
}

pub fn stored(p: *const Wide) u8 {
    return if (p.* != error.More) 1 else 2;
}

/// The code of an error in memory, and back.
pub fn coded(p: *Code, e: E) bool {
    p.* = @intFromError(e);
    return @errorFromInt(p.*) == e;
}

pub fn bools(a: bool, b: bool) bool {
    return a == b;
}

pub fn xor(a: u32, b: u32) bool {
    return (a < 7) != (b < 7);
}

pub fn literal(a: bool) u8 {
    const no: bool = false;
    return if (a == no) 3 else 4;
}

comptime {
    _ = &errors;
    _ = &isBad;
    _ = &notBad;
    _ = &caught;
    _ = &stored;
    _ = &coded;
    _ = &bools;
    _ = &xor;
    _ = &literal;
}
