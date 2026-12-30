//! P09 loops that fold a value by operations that may fail (docs/invariant-synthesis.md, "values folded by operations
//! that may fail"): a checked product, flagged float sums. air2lean-invgen gets the operations' values as equations with
//! premises, and names the premises that the caller's walk of an iteration has to show. The items are regions of bytes with
//! known first items (`Zig.FirstItems`). The last five functions are outside the family: they get no invariant.

/// The product of all items is checked.
export fn product(ptr: [*]const u32, len: usize) u32 {
    var p: u32 = 1;
    for (ptr[0..len]) |x| p *= x;
    return p;
}

/// The checked value is in memory, and a second one, unchecked, is folded beside it.
export fn powers(acc: *u64, ptr: [*]const u16, len: usize) u32 {
    var h: u32 = 7;
    for (ptr[0..len]) |x| {
        acc.* *= 10;
        h = (h ^ x) *% 31;
    }
    return h;
}

/// A sum of products in any order.
export fn dot(xs: [*]const f32, ys: [*]const f32, len: usize) f32 {
    @setFloatMode(.optimized);
    var s: f32 = 0;
    for (xs[0..len], ys[0..len]) |x, y| s += x * y;
    return s;
}

/// Horner's rule in any order: the inner product already names the value so far.
export fn horner(ptr: [*]const f64, len: usize, x: f64) f64 {
    @setFloatMode(.optimized);
    var s: f64 = 0;
    for (ptr[0..len]) |c| s = s * x - c;
    return s;
}

/// The items are passed at the front of a slice.
export fn front(ptr: [*]const u32, len: usize) u32 {
    var p: u32 = 1;
    var next = ptr[0..len];
    while (next.len != 0) {
        p *= next[0];
        next = next[1..];
    }
    return p;
}

/// An exit before the last item.
export fn until(ptr: [*]const u32, len: usize) u32 {
    var p: u32 = 1;
    for (ptr[0..len]) |x| {
        if (x == 0) break;
        p *= x;
    }
    return p;
}

/// Two ways through an item.
export fn either(ptr: [*]const u32, len: usize) u32 {
    var p: u32 = 1;
    for (ptr[0..len]) |x| {
        if (x == 0) p ^= 1 else p *= x;
    }
    return p;
}

/// An operation whose value no equation says.
export fn quotients(ptr: [*]const u32, len: usize) u32 {
    var q: u32 = 0xffffffff;
    for (ptr[0..len]) |x| q = (q / x) *% 3;
    return q;
}

/// Two values computed from each other.
export fn crossed(ptr: [*]const u32, len: usize) u32 {
    var a: u32 = 1;
    var b: u32 = 1;
    for (ptr[0..len]) |x| {
        const t = a;
        a = b * x;
        b = t *% 3;
    }
    return a ^ b;
}
