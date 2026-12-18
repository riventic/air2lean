//! Shifts of an integer whose width is not a power of two (docs/illegal-behavior.md row 14),
//! with Sema's shift-amount check on some paths only. A shift is total in the model only where
//! it runs after the check of its own amount (`FCtx.shiftCountGuarded`); every other one checks
//! the amount itself. `check.sh` runs `ShiftCases.lean` on each version's translation.

/// The first shift has no check (safety is off in its scope); the second one has Sema's.
pub fn mixed(x: u24, c: u5, flag: bool) u24 {
    if (flag) {
        @setRuntimeSafety(false);
        return x << c;
    }
    return x << c;
}

/// As `mixed`, for `>>` on a signed operand.
pub fn mixedShr(x: i24, c: u5, flag: bool) i24 {
    if (flag) {
        @setRuntimeSafety(false);
        return x >> c;
    }
    return x >> c;
}

/// The checked shift comes first: its check does not guard the later unchecked one.
pub fn checkedFirst(x: u24, c: u5, flag: bool) u24 {
    const y = x << c;
    if (flag) {
        @setRuntimeSafety(false);
        return y << c;
    }
    return y;
}

/// The amounts differ: the check of `c` does not guard the shift by `d`.
pub fn otherCount(x: u24, c: u5, d: u5) u24 {
    const y = x << c;
    {
        @setRuntimeSafety(false);
        return y << d;
    }
}

/// Every shift has Sema's check.
pub fn safe(x: u24, c: u5) u24 {
    return (x << c) >> c;
}

/// No shift has it.
pub fn unsafeOnly(x: u24, c: u5) u24 {
    @setRuntimeSafety(false);
    return x << c;
}

/// A vector `<<` with Sema's check of every lane before it. The guard is decided for a scalar
/// shift only, so each lane also checks its own amount; the check panics first.
pub fn vecShl(x: @Vector(4, u24), c: @Vector(4, u5)) @Vector(4, u24) {
    return x << c;
}

/// A vector `>>`: Sema's check comes after the shift, so a lane with an amount out of range is
/// `.illegal` in the model where the native program panics (an over-approximation).
pub fn vecShr(x: @Vector(4, i24), c: @Vector(4, u5)) @Vector(4, i24) {
    return x >> c;
}

/// A vector shift without the check.
pub fn vecUnsafe(x: @Vector(4, u24), c: @Vector(4, u5)) @Vector(4, u24) {
    @setRuntimeSafety(false);
    return x << c;
}

/// `<<|` by a comptime-known count. Zig 0.14.1 gives the count the operand's type (`i32`
/// here); later versions the smallest unsigned type that holds it. (A power-of-two width: for
/// another one Zig 0.14.1 also emits a comparison of two `comptime_int` constants, which the
/// translator rejects.)
pub fn satConst(x: i32) i32 {
    return x <<| 3;
}

/// `<<|` by a count wider than the operand: Zig 0.14.1 limits it to the operand's type first,
/// later versions pass it on. Every count is defined (no check, no illegal behaviour; for a
/// width that is not a power of two Zig 0.14.1 adds its shift-amount check and panics).
pub fn satWide(x: u16, c: u32) u16 {
    return x <<| c;
}

comptime {
    _ = &satConst;
    _ = &satWide;
    _ = &vecShl;
    _ = &vecShr;
    _ = &vecUnsafe;
    _ = &mixed;
    _ = &mixedShr;
    _ = &checkedFirst;
    _ = &otherCount;
    _ = &safe;
    _ = &unsafeOnly;
}
