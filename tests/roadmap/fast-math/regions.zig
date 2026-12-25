// F03: programs with flagged float regions, one per namespace. test_regions.py exports each on its own
// (`exports.json`) and compares the translator's diagnostics: which regions a computed float enters from
// outside (Air2Lean/FastMath.lean). The translator rejects every one of them.

// The entry points.
comptime {
    _ = .{
        &dot.run,     &ops.arith,    &ops.rounded,  &ops.floored,    &ops.exact,   &ops.unchecked,   &ops.remainder,
        &ops.modulus, &ops.toInt,    &ops.compares, &ops.lanes,      &axpy.run,    &elsewhere.write, &elsewhere.read,
        &result.run,  &argument.run, &indirect.run, &strict.product, &strict.root, &strict.local,    &strict.branch,
        &changed.run,
    };
}

/// Closed: the leaves are loads of memory that the program does not store to.
pub const dot = struct {
    pub fn run(xs: [*]const f64, ys: [*]const f64, n: usize) f64 {
        @setFloatMode(.optimized);
        var s: f64 = 0;
        for (xs[0..n], ys[0..n]) |x, y| s += x * y;
        return s;
    }
};

/// Closed: one function per flagged tag, so its operands are in the export.
pub const ops = struct {
    pub fn arith(a: f64, b: f64, c: f64) f64 {
        @setFloatMode(.optimized);
        return -(a + b) * (a - c) / b;
    }
    pub fn rounded(a: f32, b: f32) f32 {
        @setFloatMode(.optimized);
        return @divTrunc(a, b);
    }
    pub fn floored(a: f32, b: f32) f32 {
        @setFloatMode(.optimized);
        return @divFloor(a, b);
    }
    pub fn exact(a: f64, b: f64) f64 {
        @setFloatMode(.optimized);
        return @divExact(a, b);
    }
    // Without safety: `div_exact_optimized` and `int_from_float_optimized`.
    pub fn unchecked(a: f64, b: f64) i32 {
        @setRuntimeSafety(false);
        @setFloatMode(.optimized);
        return @intFromFloat(@divExact(a, b));
    }
    pub fn remainder(a: f64, b: f64) f64 {
        @setFloatMode(.optimized);
        return @rem(a, b);
    }
    pub fn modulus(a: f64, b: f64) f64 {
        @setFloatMode(.optimized);
        return @mod(a, b);
    }
    pub fn toInt(a: f64) i32 {
        @setFloatMode(.optimized);
        return @intFromFloat(a);
    }
    pub fn compares(a: f64, b: f64) u8 {
        @setFloatMode(.optimized);
        return @as(u8, @intFromBool(a < b)) | @as(u8, @intFromBool(a <= b)) << 1 | @as(u8, @intFromBool(a == b)) << 2 |
            @as(u8, @intFromBool(a >= b)) << 3 | @as(u8, @intFromBool(a > b)) << 4 | @as(u8, @intFromBool(a != b)) << 5;
    }
    pub fn lanes(p: *const [4]f32) f32 {
        @setFloatMode(.optimized);
        const v: @Vector(4, f32) = p.*;
        const w: @Vector(4, f32) = @splat(1);
        return if (@reduce(.Or, v < w)) @reduce(.Add, v) else @reduce(.Max, v * w);
    }
};

/// A region that loads what it stored: `y[i]` may alias a later `x[i]`, and the loop adds to it again.
pub const axpy = struct {
    pub fn run(a: f64, xs: [*]const f64, ys: [*]f64, n: usize) void {
        @setFloatMode(.optimized);
        for (xs[0..n], ys[0..n]) |x, *y| y.* += a * x;
    }
};

/// The store and the load are in different functions, and the stored float is a strict result.
pub const elsewhere = struct {
    pub fn write(p: *f64, x: f64) void {
        p.* = x * 0.1;
    }
    pub fn read(p: *const f64) f64 {
        @setFloatMode(.optimized);
        return p.* * 0.7;
    }
};

/// A flagged result comes back from a call (E3's `split_region`).
pub const result = struct {
    fn total(xs: *const [8]f64) f64 {
        @setFloatMode(.optimized);
        var s: f64 = 0;
        for (xs) |x| s += x;
        return s;
    }
    pub fn run(xs: *const [8]f64, big: f64) f64 {
        @setFloatMode(.optimized);
        return total(xs) + big;
    }
};

/// A flagged value goes into a flagged operation of a callee. The accessor `first` returns no computed
/// float, so its result is a leaf.
pub const argument = struct {
    fn first(xs: *const [2]f64) f64 {
        return xs[0];
    }
    fn scale(x: f64) f64 {
        @setFloatMode(.optimized);
        return x * 0.7;
    }
    pub fn run(xs: *const [2]f64) f64 {
        @setFloatMode(.optimized);
        return scale(first(xs) * 0.1);
    }
};

/// The callee is not known: any function may get the float.
pub const indirect = struct {
    fn scale(x: f64) f64 {
        @setFloatMode(.optimized);
        return x * 0.7;
    }
    fn half(x: f64) f64 {
        return x * 0.5;
    }
    pub fn run(x: f64, which: bool) f64 {
        const f: *const fn (f64) f64 = if (which) &scale else &half;
        return f(x + 1);
    }
};

/// Strict operations that feed a flagged one (E4), directly and through a local, a negation and a branch.
pub const strict = struct {
    pub fn product(x: f64) f64 {
        @setFloatMode(.optimized);
        const t = blk: {
            @setFloatMode(.strict);
            break :blk x * 0.1;
        };
        return t * 0.7;
    }
    pub fn root(x: f64) f64 {
        const s = @sqrt(x);
        @setFloatMode(.optimized);
        return s * s;
    }
    pub fn local(x: f64, up: bool) f64 {
        var t: f64 = x;
        if (up) t = -(x + 0.1);
        @setFloatMode(.optimized);
        return t + 0.7;
    }
    pub fn branch(x: f64, up: bool) f64 {
        const t = if (up) x * 0.1 else x;
        @setFloatMode(.optimized);
        return t * 0.7;
    }
};

/// A flagged result through an operation that a region's expression has no node for.
pub const changed = struct {
    pub fn run(a: f64, b: f64, c: f64) f64 {
        @setFloatMode(.optimized);
        return @abs(a - b) * c;
    }
};
