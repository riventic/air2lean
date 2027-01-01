//! `==` and `!=` of optionals that are no pointers (`Sem.plainEq`, `Air2Lean/CertOptEq.lean`), one per kind of
//! payload. `operand_certificates.py` elaborates the certificates.

const Kind = enum(u3) { low, mid, high };
const Failure = error{ Late, Lost };

pub fn sameWord(a: ?u24, b: ?u24) bool {
    return a == b;
}
/// A constant operand.
pub fn isFive(a: ?u24) bool {
    return a == 5;
}
pub fn otherKind(a: ?Kind, b: ?Kind) bool {
    return a != b;
}
pub fn sameError(a: ?Failure, b: ?Failure) bool {
    return a == b;
}
/// `null` is not the optional that holds `null`.
pub fn sameNested(a: ??bool, b: ??bool) bool {
    return a == b;
}
pub fn sameFlag(a: ?void, b: ?void) bool {
    return a == b;
}

comptime {
    _ = &sameWord;
    _ = &isFive;
    _ = &otherKind;
    _ = &sameError;
    _ = &sameNested;
    _ = &sameFlag;
}
