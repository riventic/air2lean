//! Prints each byte-valued case of `union_field_write.zig` as one line `name: value` on stderr
//! (hex); `Model.lean` prints the model's lines for the same cases. The operands are volatile
//! loads, so the compiler cannot fold the writes. Run by `check.sh --native`.
const std = @import("std");
const uf = @import("union_field_write.zig");

/// Byte 4 is `2`: not a `bool` at `W.flag`.
var flag2: u64 = 0x0807_0602_0203_0405;
/// Byte 0 is `2`: not a `bool` at `N.w.flag`.
var nested: u64 = 0x0807_0605_0403_0202;
var bytes: u64 = 0x0807_0605_0403_0201;
/// The high byte `5` is not an `E`.
var enum5: u16 = 0x0500;
/// The bits 3 to 7 are `5`: not a `PS2.e`.
var bits5: u16 = 0x0028;
var v32: u32 = 0x11;
var v8: u8 = 0x11;

fn ld(comptime T: type, p: *T) T {
    return @as(*volatile T, p).*;
}

fn hex(name: []const u8, v: anytype) void {
    std.debug.print("{s}: 0x{x}\n", .{ name, v });
}

pub fn main() void {
    hex("externByte", uf.externByte(ld(u64, &flag2), ld(u32, &v32)));
    hex("externPtrField", uf.externPtrField(ld(u64, &flag2), ld(u32, &v32)));
    hex("externNested", uf.externNested(ld(u64, &nested), ld(u32, &v32)));
    hex("externPadding", uf.externPadding(ld(u64, &bytes), ld(u8, &v8)));
    hex("externPointer", uf.externPointer(ld(u32, &v32)));
    hex("inStruct", uf.inStruct(ld(u64, &flag2), ld(u32, &v32)));
    hex("viaCopy", uf.viaCopy(ld(u64, &flag2), ld(u32, &v32)));
    hex("packedByte", uf.packedByte(ld(u16, &enum5), ld(u8, &v8)));
    hex("packedBits", uf.packedBits(ld(u16, &bits5), ld(u8, &v8)));
    hex("errorKept", uf.errorKept(ld(u32, &v32)));
}
