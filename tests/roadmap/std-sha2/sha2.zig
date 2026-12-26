//! std's software SHA-2 (A02): the streaming functions of `std.crypto.hash.sha2` with the caller's state, and
//! `hash`, whose state is its own local. Built for a CPU without the SHA-2 instructions, so `round` is the
//! portable compression function.
const std = @import("std");
const sha2 = std.crypto.hash.sha2;

export fn sha256Update(d: *sha2.Sha256, ptr: [*]const u8, len: usize) void {
    d.update(ptr[0..len]);
}

export fn sha256Final(d: *sha2.Sha256, out: *[32]u8) void {
    d.final(out);
}

export fn sha512Update(d: *sha2.Sha512, ptr: [*]const u8, len: usize) void {
    d.update(ptr[0..len]);
}

export fn sha512Final(d: *sha2.Sha512, out: *[64]u8) void {
    d.final(out);
}

export fn sha256Hash(ptr: [*]const u8, len: usize, out: *[32]u8) void {
    sha2.Sha256.hash(ptr[0..len], out, .{});
}

export fn sha512Hash(ptr: [*]const u8, len: usize, out: *[64]u8) void {
    sha2.Sha512.hash(ptr[0..len], out, .{});
}
