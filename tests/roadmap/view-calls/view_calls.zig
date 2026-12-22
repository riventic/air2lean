//! Functions that pass their slice parameters on to certified functions (V02,
//! docs/air-semantics.md §Pure-function slices). `tests/roadmap/air-semantics/test_lean.py` checks
//! which of them have a certificate and that the certificate checks.

/// Without memory and slices.
pub fn digit(c: u8) error{NotDigit}!u8 {
    if (c < '0' or c > '9') return error.NotDigit;
    return c - '0';
}

/// A `try` of a call, without a loop.
pub fn firstDigit(xs: []const u8) error{NotDigit}!u8 {
    if (xs.len == 0) return 0;
    const d = try digit(xs[0]);
    return d + 1;
}

/// Recursive.
pub fn countFrom(xs: []const u32, x: u32, i: usize) u32 {
    if (i >= xs.len) return 0;
    const rest = countFrom(xs, x, i + 1);
    return if (xs[i] == x) rest + 1 else rest;
}

/// Mutually recursive.
pub fn evenFrom(xs: []const u32, i: usize) bool {
    if (i >= xs.len) return true;
    return oddFrom(xs, i + 1);
}
pub fn oddFrom(xs: []const u32, i: usize) bool {
    if (i >= xs.len) return false;
    return evenFrom(xs, i + 1);
}

/// A caller of a recursive function.
pub fn countTwo(xs: []const u32, x: u32, y: u32) u32 {
    return countFrom(xs, x, 0) +| countFrom(xs, y, 0);
}

/// Two slices.
pub fn startsWith(xs: []const u32, ys: []const u32) bool {
    if (xs.len < ys.len) return false;
    var i: usize = 0;
    while (i < ys.len) : (i += 1) {
        if (xs[i] != ys[i]) return false;
    }
    return true;
}

/// One callee, with its slices in both orders.
pub fn equal(xs: []const u32, ys: []const u32) bool {
    return startsWith(xs, ys) and startsWith(ys, xs);
}

/// Outside: the callee's slice is a value that the function selected.
pub fn countEither(first: bool, xs: []const u32, ys: []const u32, x: u32) u32 {
    const zs = if (first) xs else ys;
    return countFrom(zs, x, 0);
}

/// Outside: a caller with memory reads the slice itself.
pub fn countStored(xs: []const u32, x: *u32) u32 {
    x.* +%= 1;
    return countFrom(xs, x.*, 0);
}

comptime {
    _ = &firstDigit;
    _ = &evenFrom;
    _ = &countTwo;
    _ = &equal;
    _ = &countEither;
    _ = &countStored;
}
