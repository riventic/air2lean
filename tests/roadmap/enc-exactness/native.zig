//! Prints each case of `enc_exactness.zig`, `opaque_bytes.zig` and `union_padding.zig` as one line `name: value` on
//! stderr (hex); `Model.lean` prints the model's lines for the same cases (`unspecified` matches
//! any value).
//! The operands are volatile loads, so the compiler cannot fold the cases. Run by
//! `check.sh --native`.
const std = @import("std");
const ee = @import("enc_exactness.zig");
const ob = @import("opaque_bytes.zig");
const up = @import("union_padding.zig");

fn ld(comptime T: type, v: T) T {
    var x: T = v;
    return @as(*volatile T, &x).*;
}

fn hex(name: []const u8, v: anytype) void {
    const T = @TypeOf(v);
    const U = if (@bitSizeOf(T) == 16) u16 else if (@bitSizeOf(T) == 32) u32 else if (@bitSizeOf(T) == 64) u64 else u8;
    std.debug.print("{s}: 0x{x}\n", .{ name, @as(U, @bitCast(v)) });
}

/// `enc_exactness.boolOfBitStore` through volatile pointers, so that the optimizer keeps the
/// `load i1` of the byte Zig filled with 0xaa instead of folding the bit it just stored.
fn boolOfBitStore(b: bool) u8 {
    var p: ee.Bit0 = undefined;
    const q: *volatile ee.Bit0 = &p;
    q.b = b;
    return @intFromBool(@as(*const volatile bool, @ptrCast(&p)).*);
}

pub fn main() void {
    hex("i10ZeroPad", ee.i10ZeroPad(ld(u16, 0x0200)));
    hex("u24SetPad", ee.u24SetPad(ld(u32, 0x0100_0005)));
    hex("i24ZeroPad", ee.i24ZeroPad(ld(u32, 0x0080_0000)));
    hex("e24SetPad", ee.e24SetPad(ld(u32, 0x0100_0005)));
    hex("i10StoreBytes", ee.i10StoreBytes(ld(i10, -1)));
    hex("u24StoreBytes", ee.u24StoreBytes(ld(u24, 5)));
    hex("i24RoundTrip", ee.i24RoundTrip(ld(i24, -2)));
    hex("boolByte", ee.boolByte(ld(bool, true)));
    hex("boolOfU8Zero", ee.boolOfU8(ld(u8, 0)));
    hex("boolOfU8One", ee.boolOfU8(ld(u8, 1)));
    hex("boolOfAtomicU8", ee.boolOfAtomicU8(ld(u8, 1)));
    hex("boolOfMemset", ee.boolOfMemset(ld(u8, 1)));
    hex("boolRoundTrip", ee.boolRoundTrip(ld(bool, true)));
    hex("boolOfAtomicBool", ee.boolOfAtomicBool(ld(bool, true)));
    hex("boolOfBitStore", boolOfBitStore(ld(bool, false)));
    // The allocator's `vtable` word is an address: only whether it is 0.
    hex("allocatorWordIsZero", @as(u8, @intFromBool(ob.allocatorWord(std.heap.page_allocator) == 0)));
    // Packed unions with padding bits (BUG-4).
    hex("signedThenUnsigned7", up.signedThenUnsigned7(ld(i7, -1)));
    hex("signedThenUnsigned8", up.signedThenUnsigned8(ld(i8, -1)));
    hex("signedThenUnsigned24", up.signedThenUnsigned24(ld(i24, -1)));
    hex("unsignedThenSigned24", up.unsignedThenSigned24(ld(u24, 0xff_ffff)));
    hex("signedThenUnsigned32", up.signedThenUnsigned32(ld(i32, -1)));
    hex("signedThenUnsigned33", up.signedThenUnsigned33(ld(i33, -1)));
    hex("initThenUnsigned24", up.initThenUnsigned24(ld(i24, -1)));
    hex("sameField24", up.sameField24(ld(i24, -1)));
    hex("wholeCast24", up.wholeCast24(ld(i24, -1)));
    hex("globalSignedThenUnsigned24", up.globalSignedThenUnsigned24(ld(i24, -1)));
    hex("pointerSignedThenUnsigned24", up.pointerSignedThenUnsigned24(ld(i24, -1)));
    hex("signedThenEnum", up.signedThenEnum(ld(i24, -1)));
}
