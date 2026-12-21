//! The cases of `opt_error.zig` for a native run (`check.sh --native`): built as an object with
//! `--error-limit 63` and linked with `opt_error_main.c`, which prints one line `name: value` per
//! case. `std`'s start and `Io` code does not compile at a 6-bit error width, so `main` is C and
//! the object names no `std` beyond `std.debug.no_panic`. The operand is a volatile load, so the
//! compiler cannot fold the cases.
const std = @import("std");
const oe = @import("opt_error.zig");
pub const panic = std.debug.no_panic;

var operand: oe.E = error.E39;
var unionCell: oe.E!void = {};

fn ld() oe.E {
    return @as(*volatile oe.E, &operand).*;
}

/// The code of `error.E39`: at least 32, so its top bit is set.
export fn caseCode() c_uint {
    return @intFromError(ld());
}

export fn caseSameOptAndErr() c_uint {
    return @intFromBool(oe.sameOptAndErr(ld()));
}

export fn caseUnionRoundTrip() c_uint {
    return @intFromBool(oe.unionRoundTrip(&unionCell, ld()));
}
