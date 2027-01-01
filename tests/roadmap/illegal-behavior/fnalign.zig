//! Casts to a pointer to a function with runtime safety off (docs/illegal-behavior.md row 20),
//! exported for targets whose functions have an alignment (`fnalign-air/<version>/<target>/`:
//! aarch64 4, mips64 8, s390x 2) and for x86_64, whose functions have none. The export gives a
//! `*const fn` without `align` no alignment, so the model takes the target's (`fnAlign?`): a
//! misaligned address is illegal behaviour, as for a pointer to data (aligncast.zig).

const Fn = fn (u32) u32;

fn addOne(x: u32) u32 {
    return x +% 1;
}

/// The address of a function, which gives it a block.
pub fn taken() *const Fn {
    return &addOne;
}

/// `*T` → `*const fn`.
pub fn ptrToFn(o: *const anyopaque) *const Fn {
    @setRuntimeSafety(false);
    return @ptrCast(@alignCast(o));
}

/// `?*T` → `*const fn`: unwraps too.
pub fn optToFn(o: ?*const anyopaque) *const Fn {
    @setRuntimeSafety(false);
    return @ptrCast(@alignCast(o));
}

/// `?*T` → `?*const fn`.
pub fn optToOptFn(o: ?*const anyopaque) ?*const Fn {
    @setRuntimeSafety(false);
    return @ptrCast(@alignCast(o));
}

/// `usize` → `*const fn`.
pub fn intToFn(n: usize) *const Fn {
    @setRuntimeSafety(false);
    return @ptrFromInt(n);
}

/// `usize` → `?*const fn`.
pub fn intToOptFn(n: usize) ?*const Fn {
    @setRuntimeSafety(false);
    return @ptrFromInt(n);
}

/// `*align(1) const fn` → `*const fn`: the exported alignment 1 of the operand promises nothing.
pub fn raiseFn(o: *align(1) const Fn) *const Fn {
    @setRuntimeSafety(false);
    return @alignCast(o);
}

/// To `*align(1) const fn`: no check at any target.
pub fn ptrToFn1(o: *const anyopaque) *align(1) const Fn {
    @setRuntimeSafety(false);
    return @ptrCast(o);
}

/// To `*align(16) const fn`: the exported alignment, at every target.
pub fn ptrToFn16(o: *const anyopaque) *align(16) const Fn {
    @setRuntimeSafety(false);
    return @ptrCast(@alignCast(o));
}

/// A function's address through `*const anyopaque` and back: aligned, so the call runs.
pub fn callErased(o: *const anyopaque, x: u32) u32 {
    @setRuntimeSafety(false);
    const f: *const Fn = @ptrCast(@alignCast(o));
    return f(x);
}

/// With runtime safety on, Sema's own test: its mask is the function alignment that `fnAlign?`
/// states (minus 1; on mips64 without bit 0, `functionPointerMask`).
pub fn ptrToFnSafe(o: *const anyopaque) *const Fn {
    @setRuntimeSafety(true);
    return @ptrCast(@alignCast(o));
}

comptime {
    _ = &taken;
    _ = &ptrToFn;
    _ = &optToFn;
    _ = &optToOptFn;
    _ = &intToFn;
    _ = &intToOptFn;
    _ = &raiseFn;
    _ = &ptrToFn1;
    _ = &ptrToFn16;
    _ = &callErased;
    _ = &ptrToFnSafe;
}
