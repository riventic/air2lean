//! `?E` and `E!void` in memory at an error width with padding bits (`--error-limit 63`: 6-bit
//! codes in one byte; docs/architecture-audit/enc-exactness.md, row `?E`). Zig 0.17.1's LLVM
//! backend stores and loads both as the error integer with the extension of an undefined
//! signedness (`Type.intInfo` is `unreachable` for them; the stock compilers sign-extend and load
//! with `trunc nsw`), where an `E` is zero-extended and loaded with `trunc nuw`: an `E` read
//! through the payload pointer of a stored `?E` whose code has the top bit set is poison. The
//! translator rejects this file for Zig 0.17.1 with the LLVM backend (`checkErrIntStorage`) and
//! translates it for 0.14.1 to 0.16.0, which store and load these as the error integer.
//! `opt_error_native.zig` runs the cases natively.
const std = @import("std");
pub const panic = std.debug.no_panic;

pub const E = error{ E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15, E16, E17, E18, E19, E20, E21, E22, E23, E24, E25, E26, E27, E28, E29, E30, E31, E32, E33, E34, E35, E36, E37, E38, E39 };

/// Stores `e` as a `?E`.
pub fn storeOpt(cell: *?E, e: E) void {
    cell.* = e;
}

/// Stores `e` as an `E`.
pub fn storeErr(cell: *E, e: E) void {
    cell.* = e;
}

/// The payload pointer of `cell`, if not null.
pub fn payloadPtr(cell: *?E) ?*E {
    if (cell.*) |*p| return p;
    return null;
}

/// Whether the errors behind `p` and `q` are equal.
pub fn sameVia(p: *const E, q: *const E) bool {
    return p.* == q.*;
}

/// `e` stored as a `?E` and as an `E`, compared through `*E`: equal at every version up to 0.16.0;
/// on 0.17.1 ReleaseSafe native code compares the sign-extended and the zero-extended byte.
pub fn sameOptAndErr(e: E) bool {
    var o: ?E = null;
    var x: E = error.E0;
    storeOpt(&o, e);
    storeErr(&x, e);
    if (payloadPtr(&o)) |p| return sameVia(p, &x);
    return false;
}

/// `e` stored as an `E!void` and read back.
pub fn unionRoundTrip(cell: *E!void, e: E) bool {
    cell.* = e;
    if (cell.*) |_| return false else |x| return x == e;
}

comptime {
    _ = &storeOpt;
    _ = &storeErr;
    _ = &payloadPtr;
    _ = &sameVia;
    _ = &sameOptAndErr;
    _ = &unionRoundTrip;
}
