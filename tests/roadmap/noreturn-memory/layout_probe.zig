//! The layout Zig gives `noreturn` inside other types (README.md, observed.txt): build with a
//! stock compiler (`-OReleaseSafe`) for each target and run natively.
const std = @import("std");
const builtin = @import("builtin");
const new = builtin.zig_version.order(.{ .major = 0, .minor = 16, .patch = 0 }) != .lt;

const S = struct { a: u32, w: ?noreturn, b: u8 };
const SN = struct { w: ?noreturn };
const SArr = struct { a: u16, w: [3]?noreturn, b: u16 };
const SE = struct { a: u32, r: anyerror!noreturn };
const U = union { a: u32, n: noreturn };
const UT = union(enum) { a: u32, n: noreturn };
const UT1 = union(enum) { n: noreturn, a: u64 };
const UT2 = union(enum) { n: noreturn, m: noreturn, a: u8 };
const SNR = if (new) struct { a: u32, w: noreturn } else struct { a: u32 };

fn line(comptime name: []const u8, comptime T: type) void {
    std.debug.print("{s} size={d} align={d}\n", .{ name, @sizeOf(T), @alignOf(T) });
}

pub fn main() void {
    std.debug.print("zig {s} target {s}-{s}\n", .{ builtin.zig_version_string, @tagName(builtin.cpu.arch), @tagName(builtin.os.tag) });
    line("?noreturn", ?noreturn);
    line("??noreturn", ??noreturn);
    line("[3]?noreturn", [3]?noreturn);
    line("[0]?noreturn", [0]?noreturn);
    line("?[3]?noreturn", ?[3]?noreturn);
    // The Sema of 0.14.1 and 0.15.2 crashes on `@alignOf(anyerror!noreturn)` (a bare error union
    // type; docs/upstream/noreturn-error-union-capture.md).
    if (new) {
        line("anyerror!noreturn", anyerror!noreturn);
        line("?(anyerror!noreturn)", ?(anyerror!noreturn));
    }
    line("S", S);
    std.debug.print("S off a={d} w={d} b={d}\n", .{ @offsetOf(S, "a"), @offsetOf(S, "w"), @offsetOf(S, "b") });
    line("SN", SN);
    line("?SN", ?SN);
    line("SArr", SArr);
    std.debug.print("SArr off a={d} w={d} b={d}\n", .{ @offsetOf(SArr, "a"), @offsetOf(SArr, "w"), @offsetOf(SArr, "b") });
    line("SE", SE);
    std.debug.print("SE off a={d} r={d}\n", .{ @offsetOf(SE, "a"), @offsetOf(SE, "r") });
    line("U", U);
    line("UT", UT);
    line("UT1", UT1);
    line("UT2", UT2);
    std.debug.print("UT tag a={d} n={d}; UT1 tag n={d} a={d}; tagsize UT={d}\n", .{
        @intFromEnum(std.meta.Tag(UT).a), @intFromEnum(std.meta.Tag(UT).n),
        @intFromEnum(std.meta.Tag(UT1).n), @intFromEnum(std.meta.Tag(UT1).a),
        @sizeOf(std.meta.Tag(UT)),
    });
    if (new) {
        line("?SNR (uninstantiable)", ?SNR);
        line("*SNR", *SNR);
    }
    var s: S = .{ .a = 7, .w = null, .b = 9 };
    const p: *volatile S = &s;
    std.debug.print("S.w null={}\n", .{p.w == null});
    var ut: UT1 = .{ .a = 0x1122334455667788 };
    const bytes = std.mem.asBytes(&ut);
    std.debug.print("UT1 bytes", .{});
    for (bytes) |b| std.debug.print(" {x:0>2}", .{b});
    std.debug.print("\n", .{});
}
