//! Illegal-behaviour fixtures (docs/illegal-behavior.md). Each function reaches one illegal
//! behaviour that no ReleaseSafe safety check catches: Sema never checks it (`divExactSafe`,
//! `toIntSafe`), the build deletes the check (`shrExactSafe`), or the function disables runtime
//! safety. The model must give `.illegal` on those inputs. `check.sh` exports the analyzed AIR
//! (ReleaseSafe), translates it and evaluates the generated Lean (`Cases.lean`); `native.zig`
//! prints what ReleaseSafe and ReleaseFast builds return for the same inputs.

/// Float `@divExact` with safety: Sema checks only `floor(q) == q` of the truncated quotient.
pub fn divExactSafe(a: f64, b: f64) f64 {
    return @divExact(a, b);
}

/// Float `@divExact` without safety: AIR `div_exact`.
pub fn divExactUnsafe(a: f64, b: f64) f64 {
    @setRuntimeSafety(false);
    return @divExact(a, b);
}

/// Lane-wise float `@divExact` with safety (`reduce(And)` of the lane checks).
pub fn divExactLanes(a: @Vector(2, f64), b: @Vector(2, f64)) @Vector(2, f64) {
    return @divExact(a, b);
}

/// Integer `@divExact` without safety: AIR `div_exact`.
pub fn divExactIntUnsafe(a: i32, b: i32) i32 {
    @setRuntimeSafety(false);
    return @divExact(a, b);
}

/// `@shlExact` without safety: AIR `shl_exact`.
pub fn shlExactUnsafe(a: u32, b: u5) u32 {
    @setRuntimeSafety(false);
    return @shlExact(a, b);
}

/// A `u5` count can reach the width of a `u24` (24..31).
pub fn shl24Unsafe(a: u24, b: u5) u24 {
    @setRuntimeSafety(false);
    return a << b;
}

pub fn shr24Unsafe(a: u24, b: u5) u24 {
    @setRuntimeSafety(false);
    return a >> b;
}

/// `@intFromFloat` with safety: the range check is false for a NaN.
pub fn toIntSafe(x: f64) i32 {
    return @intFromFloat(x);
}

/// `@intFromFloat` without safety: AIR `int_from_float`.
pub fn toIntUnsafe(x: f64) i32 {
    @setRuntimeSafety(false);
    return @intFromFloat(x);
}

/// Overlapping `@memcpy` without safety (`docs/architecture-audit/trust-chain.md` finding 3).
pub fn copyOverlapUnsafe(buf: [*]u8, n: usize) void {
    @setRuntimeSafety(false);
    @memcpy(buf[1 .. n + 1], buf[0..n]);
}

/// `@memcpy` of two slices without safety: unequal lengths.
pub fn copyLenUnsafe(dst: []u8, src: []const u8) void {
    @setRuntimeSafety(false);
    @memcpy(dst, src);
}

/// A slice item read without safety, in a function that uses memory.
pub fn itemUnsafe(s: *const []const u32, i: usize) u32 {
    @setRuntimeSafety(false);
    return s.*[i];
}

const S = struct { a: u32, b: u32 };

/// A slice end past the length (also a start after the end).
pub fn sliceEnd(s: *const []const u32, a: usize, b: usize) []const u32 {
    @setRuntimeSafety(false);
    return s.*[a..b];
}

/// A slice of an array pointer past its length.
pub fn sliceArray(p: *const [4]u32, a: usize, b: usize) []const u32 {
    @setRuntimeSafety(false);
    return p[a..b];
}

/// A slice of an array pointer cast to items of another size: the count is the whole items that
/// fit in the array's bytes (16 bytes of `*[4]u32` as `[*]u8`).
pub fn sliceCastArray(p: *const [4]u32, n: usize) []const u8 {
    @setRuntimeSafety(false);
    return @as([*]const u8, @ptrCast(p))[0..n];
}

/// Sentinel slicing of bytes: the 0.16.0 export records the sentinel value.
pub fn sentinelBytes(s: []const u8, n: usize) [:0]const u8 {
    @setRuntimeSafety(false);
    return s[0..n :0];
}

/// `for` over two slices of unequal length (pure function).
pub fn forLen(a: []const u32, b: []const u32) u32 {
    @setRuntimeSafety(false);
    var sum: u32 = 0;
    for (a, b) |x, y| sum +%= x +% y;
    return sum;
}

/// `for` over two slices of unequal length (function that uses memory).
pub fn forLenMem(a: *const []const u32, b: *const []const u32) u32 {
    @setRuntimeSafety(false);
    var sum: u32 = 0;
    for (a.*, b.*) |x, y| sum +%= x +% y;
    return sum;
}

/// `for` over a slice and a range of unequal length.
pub fn forRange(a: []const u32, n: usize) u32 {
    @setRuntimeSafety(false);
    var sum: u32 = 0;
    for (a, 0..n) |x, i| sum +%= x +% @as(u32, @truncate(i));
    return sum;
}

/// `for` over a slice and a range that does not start at 0.
pub fn forRangeFrom(a: []const u32, lo: usize, hi: usize) u32 {
    @setRuntimeSafety(false);
    var sum: u32 = 0;
    for (a, lo..hi) |x, i| sum +%= x +% @as(u32, @truncate(i));
    return sum;
}

/// `for` over a slice and an array: the array's comptime length bounds the loop.
pub fn forArray(a: []const u32, b: *const [3]u32) u32 {
    @setRuntimeSafety(false);
    var sum: u32 = 0;
    for (a, b) |x, y| sum +%= x +% y;
    return sum;
}

/// `@fieldParentPtr` of a pointer that is not to that field.
pub fn parentOf(p: *u32) *S {
    @setRuntimeSafety(false);
    return @fieldParentPtr("b", p);
}

/// `&s[i]` without safety: forming an item pointer at or past the length is illegal, also with
/// no access through it (AIR `slice_elem_ptr`).
pub fn itemPtrUnsafe(s: []u32, i: usize) *u32 {
    @setRuntimeSafety(false);
    return &s[i];
}

/// `&s[i]` of a sentinel slice: the sentinel at the length is an item, past it is illegal.
pub fn sentinelItemPtr(s: [:0]u8, i: usize) *u8 {
    @setRuntimeSafety(false);
    return &s[i];
}

/// `&p[i]` of an array pointer past its length (AIR `ptr_elem_ptr`).
pub fn arrayItemPtr(p: *[4]u32, i: usize) *u32 {
    @setRuntimeSafety(false);
    return &p[i];
}

/// `p[i]` of an array pointer past its length (AIR `ptr_elem_val`).
pub fn arrayItem(p: *const [4]u32, i: usize) u32 {
    @setRuntimeSafety(false);
    return p[i];
}

/// `p[i]` of a sentinel array pointer: the sentinel at the length is an item.
pub fn sentinelArrayItem(p: *const [3:0]u8, i: usize) u8 {
    @setRuntimeSafety(false);
    return p[i];
}

/// `&p[i]` of a many-item pointer: no length, so only the allocation bounds it.
pub fn manyItemPtr(p: [*]u32, i: usize) *u32 {
    @setRuntimeSafety(false);
    return &p[i];
}

/// `@shrExact` with safety: Sema checks the result *after* the op (`shrOverflow`), but the op is
/// LLVM `lshr exact`, poison on an inexact shift, and ReleaseSafe deletes the check.
pub fn shrExactSafe(a: u32, b: u5) u32 {
    return @shrExact(a, b);
}

/// `@shrExact` without safety: AIR `shr_exact` alone.
pub fn shrExactUnsafe(a: u32, b: u5) u32 {
    @setRuntimeSafety(false);
    return @shrExact(a, b);
}

comptime {
    _ = &divExactSafe;
    _ = &divExactUnsafe;
    _ = &divExactLanes;
    _ = &divExactIntUnsafe;
    _ = &shlExactUnsafe;
    _ = &shrExactSafe;
    _ = &shrExactUnsafe;
    _ = &shl24Unsafe;
    _ = &shr24Unsafe;
    _ = &toIntSafe;
    _ = &toIntUnsafe;
    _ = &copyOverlapUnsafe;
    _ = &copyLenUnsafe;
    _ = &itemUnsafe;
    _ = &itemPtrUnsafe;
    _ = &sentinelItemPtr;
    _ = &arrayItemPtr;
    _ = &arrayItem;
    _ = &sentinelArrayItem;
    _ = &manyItemPtr;
    _ = &sliceEnd;
    _ = &sliceArray;
    _ = &sliceCastArray;
    _ = &sentinelBytes;
    _ = &forLen;
    _ = &forLenMem;
    _ = &forRange;
    _ = &forRangeFrom;
    _ = &forArray;
    _ = &parentOf;
}
