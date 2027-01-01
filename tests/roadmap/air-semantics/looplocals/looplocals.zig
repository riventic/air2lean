//! Loops beside locals that the interpreter and the generated code keep in different places (`Certificate.LoopLocals`,
//! `Air2Lean/SemLoop.lean`): read-only copies and stack blocks, set or allocated before a loop, in it or after it.
//! `looplocal_certificates.py` elaborates the certificates.

/// A local whose address it gets is a stack block.
fn bump(p: *u32) void {
    p.* +%= 1;
}

/// A copy that is the only field of the generated state.
pub fn copyAlone(items: []const u32) u32 {
    const copy = items;
    const p = &copy;
    while (true) {
        if (p.len != 0) return p.ptr[0];
    }
}

/// A copy of a word from before the loop, which the canonical AIR has forwarded.
pub fn copyBefore(x: u32, n: u32) u32 {
    const copy = x;
    const p = &copy;
    var sum: u32 = 0;
    var i: u32 = 0;
    while (i < n) : (i += 1) sum +%= p.*;
    return sum ^ p.*;
}

/// A copy of each round.
pub fn copyInside(items: []const u32, n: u32) u32 {
    var sum: u32 = n;
    var i: u32 = 0;
    while (i < n) : (i += 1) {
        const copy = items;
        const p = &copy;
        if (p.len != 0) sum ^= p.ptr[0];
    }
    return sum;
}

/// A copy from before two loops, read by the second.
pub fn copyItems(items: []const u32, n: u32) u32 {
    const copy = items;
    const p = &copy;
    var sum: u32 = 0;
    var i: u32 = 0;
    while (i < n) : (i += 1) sum +%= i;
    var k: usize = 0;
    while (k < p.len) : (k += 1) sum +%= p.ptr[k];
    return sum;
}

/// A block of each round.
pub fn blockInside(n: u32) u32 {
    var sum: u32 = 0;
    var i: u32 = 0;
    while (i < n) : (i += 1) {
        var x: u32 = i;
        bump(&x);
        sum +%= x;
    }
    return sum;
}

/// A block after the loop.
pub fn blockAfter(n: u32) u32 {
    var sum: u32 = 0;
    var i: u32 = 0;
    while (i < n) : (i += 1) sum +%= i;
    var x: u32 = sum;
    bump(&x);
    return x;
}

/// A block from before two loops, used in both and after them.
pub fn blockTwice(n: u32) u32 {
    var x: u32 = 0;
    bump(&x);
    var i: u32 = 0;
    while (i < n) : (i += 1) bump(&x);
    var k: u32 = 0;
    while (k < n) : (k += 1) x +%= k;
    return x;
}

/// Blocks of both bodies of two nested loops: the inner loop keeps the outer one's, which is read after it.
pub fn blockNested(n: u32) u32 {
    var total: u32 = 0;
    var i: u32 = 0;
    while (i < n) : (i += 1) {
        var outer: u32 = i;
        bump(&outer);
        var k: u32 = 0;
        while (k < i) : (k += 1) {
            var inner: u32 = k;
            bump(&inner);
            outer +%= inner;
        }
        total +%= outer;
    }
    return total;
}

/// A block and a copy beside a labelled switch.
pub fn blockSwitch(start: u32) u32 {
    const copy = start;
    const p = &copy;
    var x: u32 = 0;
    bump(&x);
    again: switch (start) {
        0 => bump(&x),
        1...9 => |k| {
            x +%= p.*;
            continue :again k - 1;
        },
        else => continue :again 3,
    }
    return x;
}

/// The completeness proof of a recursive function has no state for a loop that allocates a block.
pub fn descend(n: u32) u32 {
    var sum: u32 = 0;
    var i: u32 = 0;
    while (i < n) : (i += 1) {
        var x: u32 = i;
        bump(&x);
        sum +%= x +% descend(i);
    }
    return sum;
}

comptime {
    _ = &copyAlone;
    _ = &copyBefore;
    _ = &copyInside;
    _ = &copyItems;
    _ = &blockInside;
    _ = &blockAfter;
    _ = &blockTwice;
    _ = &blockNested;
    _ = &blockSwitch;
    _ = &descend;
}
