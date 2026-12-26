//! The native side of `native.sh`: runs the functions of `sha2.zig` (a separate object, so exactly the
//! exported code) and prints a row `name split .message .digest` for each message, in hex. The message goes
//! in with two `update`s, the first one of `split` bytes. `hash` must give the same digest.
const std = @import("std");
const sha2 = std.crypto.hash.sha2;

extern fn sha256Update(d: *sha2.Sha256, ptr: [*]const u8, len: usize) void;
extern fn sha256Final(d: *sha2.Sha256, out: *[32]u8) void;
extern fn sha256Hash(ptr: [*]const u8, len: usize, out: *[32]u8) void;
extern fn sha512Update(d: *sha2.Sha512, ptr: [*]const u8, len: usize) void;
extern fn sha512Final(d: *sha2.Sha512, out: *[64]u8) void;
extern fn sha512Hash(ptr: [*]const u8, len: usize, out: *[64]u8) void;

fn row(comptime name: []const u8, message: []const u8, split: usize) void {
    const Hash = if (comptime std.mem.eql(u8, name, "sha256")) sha2.Sha256 else sha2.Sha512;
    const update = if (Hash == sha2.Sha256) sha256Update else sha512Update;
    const final = if (Hash == sha2.Sha256) sha256Final else sha512Final;
    const hash = if (Hash == sha2.Sha256) sha256Hash else sha512Hash;
    var state = Hash.init(.{});
    update(&state, message.ptr, split);
    update(&state, message.ptr + split, message.len - split);
    var digest: [Hash.digest_length]u8 = undefined;
    final(&state, &digest);
    var whole: [Hash.digest_length]u8 = undefined;
    hash(message.ptr, message.len, &whole);
    if (!std.mem.eql(u8, &digest, &whole)) @panic("hash differs from update and final");
    std.debug.print("{s} {d} .", .{ name, split });
    for (message) |b| std.debug.print("{x:0>2}", .{b});
    std.debug.print(" .", .{});
    for (digest) |b| std.debug.print("{x:0>2}", .{b});
    std.debug.print("\n", .{});
}

pub fn main() void {
    row("sha256", "abc", 0);
    row("sha512", "abc", 0);
    // Every length up to two blocks and a little more, each with one split.
    var state: u64 = 0xA02;
    var buffer: [300]u8 = undefined;
    for (0..270) |len| {
        for (buffer[0..len]) |*b| {
            state = state *% 6364136223846793005 +% 1442695040888963407;
            b.* = @truncate(state >> 56);
        }
        const split: usize = @intCast((state >> 32) % (len + 1));
        if (len < 140) row("sha256", buffer[0..len], split);
        row("sha512", buffer[0..len], split);
    }
}
