//! The native side of `native.sh`: runs the functions of `crc32.zig` (a separate object, so exactly
//! the exported code) and prints a row `name message checksum` for each call, in hex.
const std = @import("std");

const Checksum = fn (ptr: [*]const u8, len: usize) callconv(.c) u32;
extern fn crc32cHard(ptr: [*]const u8, len: usize) u32;
extern fn crc32cSoft(ptr: [*]const u8, len: usize) u32;
extern fn crc32Hard(ptr: [*]const u8, len: usize) u32;
extern fn crc32Soft(ptr: [*]const u8, len: usize) u32;

fn rows(message: []const u8) void {
    row("crc32cHard", &crc32cHard, message);
    row("crc32cSoft", &crc32cSoft, message);
    row("crc32Hard", &crc32Hard, message);
    row("crc32Soft", &crc32Soft, message);
}

fn row(name: []const u8, checksum: *const Checksum, message: []const u8) void {
    std.debug.print("{s} .", .{name});
    for (message) |b| std.debug.print("{x:0>2}", .{b});
    std.debug.print(" {x}\n", .{checksum(message.ptr, message.len)});
}

pub fn main() void {
    // The check value of both algorithms, and the messages of RFC 3720, appendix B.4.
    rows("123456789");
    rows(&@as([32]u8, @splat(0)));
    rows(&@as([32]u8, @splat(0xff)));
    var ascending: [32]u8 = undefined;
    var descending: [32]u8 = undefined;
    for (&ascending, &descending, 0..) |*a, *d, i| {
        a.* = @intCast(i);
        d.* = @intCast(31 - i);
    }
    rows(&ascending);
    rows(&descending);
    // Every length up to 40 at four alignments.
    var state: u64 = 0xA02;
    var buffer: [48]u8 = undefined;
    for (0..41) |len| {
        for (0..4) |offset| {
            for (&buffer) |*b| {
                state = state *% 6364136223846793005 +% 1442695040888963407;
                b.* = @truncate(state >> 56);
            }
            rows(buffer[offset..][0..len]);
        }
    }
}
