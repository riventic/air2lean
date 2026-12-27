//! T03 native observations of `f80.zig`: each function on fixed inputs, one line per case on
//! stderr (`<function> <inputs> -> <result bytes or integer>`), in `native.zig`'s format.
//! `BigEndian/F80/<V>/Diff.lean` prints the same lines from the generated model of each target;
//! `check.sh` compares them with `observed/f80-<version>-<arch>-linux.txt`, and
//! `check.sh --native` this program's output with the same file.
const std = @import("std");
const f = @import("f80.zig");

fn line(name: []const u8, args: anytype, result: anytype) void {
    std.debug.print("{s}", .{name});
    inline for (args) |a| std.debug.print(" {d}", .{a});
    std.debug.print(" ->", .{});
    switch (@typeInfo(@TypeOf(result))) {
        .array => for (result) |x| std.debug.print(" {d}", .{x}),
        else => std.debug.print(" {d}", .{result}),
    }
    std.debug.print("\n", .{});
}

pub fn main() void {
    // 1.0 + 2^-63, -2.5 * 2^100 with a low mantissa byte (every byte differs), 4.0, -0.0 and the
    // smallest denormal: no NaN, whose bits the model leaves undetermined at run time.
    const xs = [_]u80{ 0x3fff_8000_0000_0000_0001, 0xc063_a1b2_c3d4_e5f6_0718, 0x4001_8000_0000_0000_0000, 1 << 79, 1 };
    for (xs) |x| {
        line("f80Bytes", .{x}, f.f80Bytes(@bitCast(x)));
        line("f80OfBits", .{x}, @as(u80, @bitCast(f.f80OfBits(x))));
        line("negBits", .{x}, f.negBits(x));
        line("absBits", .{x}, f.absBits(x));
        line("arrayItem", .{x}, f.arrayItem(x));
        line("structField", .{ 7, x }, f.structField(7, x));
        line("optional", .{ x, 1 }, f.optional(x, true));
        line("optional", .{ x, 0 }, f.optional(x, false));
    }
    // Value bytes that are a valid `f80` (no NaN, no unnormal: the integer bit set where the
    // exponent is not 0) as a big-endian `u80`, as big-endian words and at little endian.
    const tens = [_][10]u8{
        .{ 0xc0, 0x63, 0xa1, 0xb2, 0xc3, 0xd4, 0xe5, 0xf6, 0x07, 0x18 },
        .{ 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0x40, 0x09 },
        .{ 0x80, 0, 0, 0, 0, 0, 0, 0x80, 0x3f, 0xff },
    };
    for (tens) |b| line("f80FromBytes", b, f.f80FromBytes(b));
    // A NaN constant's bytes: its bits are determined.
    line("nanStore", .{}, f.nanStore());
    line("nanGlobal", .{}, f.nanGlobal());
    line("nanField", .{}, f.nanField());
    line("nanMemset", .{}, f.nanMemset());
}
