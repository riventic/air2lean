//! T03, L07: error storage in a `@bitCast` at both byte orders (Zig 0.14.1 and 0.15.2; a later Zig
//! rejects the cast). An array of errors, of optional errors or of error unions is a memory
//! reinterpretation, and an error in it is its code, an integer of the target's byte order
//! (`Zig.errorCodeEnc` and its siblings). No function returns a code: the numbering differs between
//! compilations. The endian-aware test runs natively on s390x, mips64 and x86_64 (`check.sh --native`).
const std = @import("std");
const builtin = @import("builtin");

pub const E = error{ A, B };

/// The first error's code is in the high half: at big endian.
pub fn firstIsHigh(a: [2]E) bool {
    const x: u32 = @bitCast(a);
    return x >> 16 == @intFromError(a[0]) and x & 0xffff == @intFromError(a[1]);
}

/// The code in the high half is the first error: at big endian. (`e` is `B`: the low half is `A`'s.)
pub fn highIsFirst(e: E) bool {
    const x = @as(u32, @intFromError(e)) << 16 | @intFromError(error.A);
    const a: [2]E = @bitCast(x);
    return a[0] == e;
}

/// The code in the low half is the second item, so the first is null: at big endian.
pub fn highNull(e: E) bool {
    const a: [2]?E = @bitCast(@as(u32, @intFromError(e)));
    return a[0] == null;
}

/// The high half of an error union's bytes, the payload and then the code 0: `x` at big endian.
pub fn unionHigh(x: u16) u16 {
    const a = [1]E!u16{x};
    const y: u32 = @bitCast(a);
    return @truncate(y >> 16);
}

comptime {
    _ = &firstIsHigh;
    _ = &highIsFirst;
    _ = &highNull;
    _ = &unionHigh;
}

test "byte order" {
    const big = builtin.cpu.arch.endian() == .big;
    var errors = [2]E{ error.A, error.B };
    std.mem.doNotOptimizeAway(&errors);
    try std.testing.expectEqual(big, firstIsHigh(errors));
    try std.testing.expectEqual(big, highIsFirst(errors[1]));
    try std.testing.expectEqual(big, highNull(errors[1]));
    var x: u16 = 0x1234;
    std.mem.doNotOptimizeAway(&x);
    try std.testing.expectEqual(if (big) x else 0, unionHigh(x));
}
