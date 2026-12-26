//! CRC-32C and CRC-32 with the aarch64 CRC32 instructions, next to std's table-driven code for the
//! same algorithms (A02, premise ASM-07). std has no accelerated CRC for aarch64: `accelerated` is
//! the byte-order and tail handling every such implementation needs, `std.hash.crc` is std's own.
const std = @import("std");
const crc = std.hash.crc;

/// The names changed in Zig 0.17.
const Crc32c = if (@hasDecl(crc, "Crc32Iscsi")) crc.Crc32Iscsi else crc.@"CRC-32/ISCSI";
const Crc32 = std.hash.Crc32;

/// One `crc32{b,h,w,x}` or `crc32c{b,h,w,x}`: the checksum `state` after the bytes of `data`, lowest
/// first.
inline fn step(comptime castagnoli: bool, state: u32, data: anytype) u32 {
    const mnemonic = if (castagnoli) "crc32c" else "crc32";
    const form = switch (@TypeOf(data)) {
        u8 => "b %[out:w], %[state:w], %[data:w]",
        u16 => "h %[out:w], %[state:w], %[data:w]",
        u32 => "w %[out:w], %[state:w], %[data:w]",
        u64 => "x %[out:w], %[state:w], %[data:x]",
        else => comptime unreachable,
    };
    return asm (mnemonic ++ form
        : [out] "=r" (-> u32),
        : [state] "r" (state),
          [data] "r" (data),
    );
}

inline fn accelerated(comptime castagnoli: bool, bytes: []const u8) u32 {
    var state: u32 = 0xffffffff;
    var next = bytes;
    while (next.len >= 8) {
        state = step(castagnoli, state, std.mem.readInt(u64, next[0..8], .little));
        next = next[8..];
    }
    if (next.len >= 4) {
        state = step(castagnoli, state, std.mem.readInt(u32, next[0..4], .little));
        next = next[4..];
    }
    if (next.len >= 2) {
        state = step(castagnoli, state, std.mem.readInt(u16, next[0..2], .little));
        next = next[2..];
    }
    if (next.len >= 1) state = step(castagnoli, state, next[0]);
    return ~state;
}

export fn crc32cHard(ptr: [*]const u8, len: usize) u32 {
    return accelerated(true, ptr[0..len]);
}

export fn crc32Hard(ptr: [*]const u8, len: usize) u32 {
    return accelerated(false, ptr[0..len]);
}

export fn crc32cSoft(ptr: [*]const u8, len: usize) u32 {
    return Crc32c.hash(ptr[0..len]);
}

export fn crc32Soft(ptr: [*]const u8, len: usize) u32 {
    return Crc32.hash(ptr[0..len]);
}
