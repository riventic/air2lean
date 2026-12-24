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

/// The callee's slice is a value that the function selected, so this function reads it itself.
pub fn countEither(first: bool, xs: []const u32, ys: []const u32, x: u32) u32 {
    const zs = if (first) xs else ys;
    return countFrom(zs, x, 0);
}

/// A function in memory reads the callee's slice itself: a store before the call.
pub fn countStored(xs: []const u32, x: *u32) u32 {
    x.* +%= 1;
    return countFrom(xs, x.*, 0);
}

/// Several callees: an exact one with its slices swapped, one without slices, and a `try` of one
/// that can fail.
pub fn digitStored(xs: []const u8, ys: []const u32, zs: []const u32, out: *u8) error{NotDigit}!void {
    if (equal(ys, zs)) out.* = try digit(out.*);
    out.* +%= try firstDigit(xs);
}

/// A call in a loop, between a load and a store.
pub fn countAll(xs: []const u32, keys: []const u32, total: *u32) void {
    var i: usize = 0;
    while (i < keys.len) : (i += 1) {
        total.* +%= countFrom(xs, keys[i], 0);
    }
}

/// A caller of such a caller.
pub fn countNext(xs: []const u32, x: *u32) u32 {
    const n = countStored(xs, x);
    return n +| countStored(xs, x);
}

/// A recursive caller.
pub fn countDown(xs: []const u32, x: *u32) u32 {
    const n = countFrom(xs, x.*, 0);
    if (x.* == 0) return n;
    x.* -= 1;
    return n +| countDown(xs, x);
}

/// Recursive in memory, without a slice.
pub fn halve(x: *u32, n: u32) void {
    if (n == 0) return;
    x.* /= 2;
    halve(x, n - 1);
}

/// Mutually recursive callers; one of them calls the slices' function only through the other.
pub fn countHalves(xs: []const u32, x: *u32) u32 {
    const n = countFrom(xs, x.*, 0);
    return n +| countHalvesRest(xs, x);
}
pub fn countHalvesRest(xs: []const u32, x: *u32) u32 {
    if (x.* == 0) return 0;
    halve(x, 1);
    return countHalves(xs, x);
}

/// Recursive with the slices swapped: neither is the same in every call.
pub fn alternate(xs: []const u32, ys: []const u32, i: usize) u32 {
    if (i >= xs.len) return 0;
    return xs[i] +| alternate(ys, xs, i + 1);
}

/// Recursive with another callee, and errors of both.
pub fn digitSum(xs: []const u8, i: usize) error{NotDigit}!u8 {
    if (i >= xs.len) return 0;
    const d = try digit(xs[i]);
    return d +| try digitSum(xs, i + 1);
}

/// Three functions in a cycle, in memory: each calls only the next, with its parameters in another
/// order. One parameter is the same in every call.
pub fn cycleFirst(x: *u32, n: u32) void {
    if (n == 0) return;
    cycleSecond(n - 1, x);
}
pub fn cycleSecond(n: u32, x: *u32) void {
    x.* +%= n;
    cycleThird(x, n);
}
pub fn cycleThird(x: *u32, n: u32) void {
    if (x.* > 100) return;
    cycleFirst(x, n);
}

/// Recursive in memory with a slice's function that can fail.
pub fn digitsDown(xs: []const u8, x: *u8) error{NotDigit}!u8 {
    const d = try firstDigit(xs);
    if (x.* == 0) return d;
    x.* -= 1;
    return d +| try digitsDown(xs, x);
}

/// Recursive with a loop.
pub fn loopDown(x: *u32, n: u32) void {
    if (n == 0) return;
    var i: u32 = 0;
    while (i < n) : (i += 1) x.* +%= i;
    loopDown(x, n - 1);
}

/// Recursive in a loop, without memory and slices.
pub fn branches(n: u32) u32 {
    var sum: u32 = 1;
    var i: u32 = 0;
    while (i < n) : (i += 1) sum +|= branches(i);
    return sum;
}

/// Recursive in the inner one of two nested loops, with a loop without a call after them.
pub fn nestedDown(x: *u32, n: u32) void {
    if (n == 0) return;
    var i: u32 = 0;
    var j: u32 = 0;
    while (i < n) : (i += 1) {
        j = 0;
        while (j < i) : (j += 1) {
            x.* +%= j;
            nestedDown(x, j);
        }
    }
    while (i > 1) : (i -= 1) x.* ^= i;
}

/// Mutually recursive in memory: one calls the other in a loop, the other has a loop of its own.
pub fn roundFirst(x: *u32, n: u32) void {
    var i: u32 = 0;
    while (i < n) : (i += 1) roundSecond(i, x);
}
pub fn roundSecond(n: u32, x: *u32) void {
    var i: u32 = 0;
    while (i < n) : (i += 1) x.* +%= n;
    roundFirst(x, n);
}

/// Recursive in a loop over the slice, with a `continue`.
pub fn chainsFrom(xs: []const u32, i: usize) u32 {
    var n: u32 = 0;
    var k = i;
    while (k < xs.len) : (k += 1) {
        if (xs[k] == 0) continue;
        n +|= chainsFrom(xs, k + 1) +| 1;
    }
    return n;
}

/// Recursive in a loop with the slices swapped, with another callee, errors of both, a nested loop
/// that returns, and a loop that reads neither slice.
pub fn digitRuns(xs: []const u8, ys: []const u8, i: usize) error{NotDigit}!u8 {
    var sum: u8 = 0;
    var j = i;
    var k: usize = 0;
    while (j < xs.len) : (j += 1) {
        const d = try digit(xs[j]);
        k = 0;
        while (k < ys.len) : (k += 1) {
            if (ys[k] == d) return sum;
        }
        sum +|= try digitRuns(ys, xs, j + 1);
    }
    while (sum > 100) : (sum -= 7) {}
    return sum;
}

/// Recursive in a loop in memory, with a slice's function that is itself recursive in a loop.
pub fn runsDown(xs: []const u8, ys: []const u8, x: *u8) error{NotDigit}!u8 {
    var sum: u8 = 0;
    while (x.* > 0) {
        x.* -= 1;
        sum +|= try digitRuns(xs, ys, x.*);
        sum +|= try runsDown(xs, ys, x);
    }
    return sum;
}

comptime {
    _ = &firstDigit;
    _ = &evenFrom;
    _ = &countTwo;
    _ = &equal;
    _ = &countEither;
    _ = &countStored;
    _ = &digitStored;
    _ = &countAll;
    _ = &countNext;
    _ = &countDown;
    _ = &countHalves;
    _ = &alternate;
    _ = &digitSum;
    _ = &cycleFirst;
    _ = &digitsDown;
    _ = &loopDown;
    _ = &branches;
    _ = &nestedDown;
    _ = &roundFirst;
    _ = &chainsFrom;
    _ = &digitRuns;
    _ = &runsDown;
}
