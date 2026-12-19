//! `@enumFromInt` to an exhaustive enum at Zig 0.14.1 on the self-hosted x86_64 backend: Sema
//! emits an unchecked `bitcast` to the enum, then `is_named_enum_value` and a safety check with
//! the `invalidEnumValue` handler (`Dialect.enumFromIntExpanded`), instead of `intcast_safe`. The
//! family: tag types of several widths and both signednesses (one narrower than the operand, so
//! Sema's integer cast checks the range first), a non-exhaustive enum (no check, nothing to
//! read as checked), and casts in nested bodies (a branch, a loop). From 0.15.2 every one is an
//! `intcast_safe`. Each exported function is called from `main` with an argument from the command
//! line, so nothing folds at comptime.
const std = @import("std");

pub const Light = enum(u8) { red, yellow, green };
pub const Small = enum(u2) { a, b, c };
pub const Signed = enum(i8) { neg = -3, zero = 0, pos = 5 };
pub const Wide = enum(u64) { lo = 1, hi = 1 << 40 };
pub const Open = enum(u8) { x, y, _ };

pub fn lightOf(x: u8) Light {
    return @enumFromInt(x);
}

pub fn smallOf(x: u8) Small {
    return @enumFromInt(x);
}

pub fn signedOf(x: i8) Signed {
    return @enumFromInt(x);
}

pub fn wideOf(x: u64) Wide {
    return @enumFromInt(x);
}

pub fn openOf(x: u8) Open {
    return @enumFromInt(x);
}

pub fn lightIf(x: u8, flag: bool) Light {
    if (flag) return @enumFromInt(x);
    return .red;
}

pub fn lightSum(xs: []const u8) u32 {
    var sum: u32 = 0;
    for (xs) |x| {
        const l: Light = @enumFromInt(x);
        sum += @intFromEnum(l);
    }
    return sum;
}

pub fn main() !void {
    var args = std.process.args();
    _ = args.skip();
    const x = std.fmt.parseInt(u8, args.next() orelse "1", 10) catch 1;
    const xs = [_]u8{ x, 1 };
    std.debug.print("{} {} {} {} {} {} {}\n", .{
        lightOf(x),            smallOf(x),       signedOf(@bitCast(x)), wideOf(x),
        @intFromEnum(openOf(x)), lightIf(x, x > 0), lightSum(&xs),
    });
}
