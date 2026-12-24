//! Prints each case of `packed_casts.zig` (and of `logical017.zig` on Zig 0.17, of
//! `vector_fields.zig`, `auto_items.zig`, `opt_items.zig`, `tuple_items.zig` and `error_items.zig` on 0.14.1/0.15.2, of `sentinel_arrays.zig` up to
//! 0.16, of `void_casts.zig`, of `void017.zig` on 0.17, of `packed_eq.zig`, of `packed_eq016.zig`
//! and `packed_const016.zig` from 0.16, and of `zero_bits.zig` from 0.15) as one
//! line `name: value` on stderr, values in hex; `Model.lean` prints the model's lines for the
//! same cases.
//! A float is printed as its bits. Run by `check.sh --native`.
const std = @import("std");
const builtin = @import("builtin");
const pc = @import("packed_casts.zig");
const logical = builtin.zig_version.minor >= 17;
const l17 = if (logical) @import("logical017.zig") else struct {};
/// Vector fields of packed structs exist in 0.14.1 and 0.15.2 only.
const vector_fields = builtin.zig_version.minor <= 15;
const vf = if (vector_fields) @import("vector_fields.zig") else struct {};
const ai = if (vector_fields) @import("auto_items.zig") else struct {};
const oi = if (vector_fields) @import("opt_items.zig") else struct {};
const ti = if (vector_fields) @import("tuple_items.zig") else struct {};
const ei = if (vector_fields) @import("error_items.zig") else struct {};
const tf = if (vector_fields) @import("tuple_fields.zig") else struct {};
const sf = if (vector_fields) @import("struct_fields.zig") else struct {};
const up = if (vector_fields) @import("union_payloads.zig") else struct {};
/// Sentinel arrays cast as memory up to 0.16; 0.17 is rejected (`reject_sentinel.zig`).
const memory = builtin.zig_version.minor <= 16;
const sa = if (memory) @import("sentinel_arrays.zig") else struct {};
const vc = @import("void_casts.zig");
const v17 = if (logical) @import("void017.zig") else struct {};
const pe = @import("packed_eq.zig");
/// `==` on packed unions and `switch` on packed structs exist from 0.16 on.
const eq016 = builtin.zig_version.minor >= 16;
const pe16 = if (eq016) @import("packed_eq016.zig") else struct {};
/// Zero-bit fields of constants: 0.14.1's AIR for them is invalid (README.md §Scope).
const zero_bits = builtin.zig_version.minor >= 15;
const zb = if (zero_bits) @import("zero_bits.zig") else struct {};

/// `uN` of `bits` bits, for the widths here (`std.meta.Int` is gone in 0.17).
fn Uint(comptime bits: u16) type {
    return switch (bits) {
        1 => u1,
        2 => u2,
        4 => u4,
        6 => u6,
        8 => u8,
        12 => u12,
        16 => u16,
        18 => u18,
        24 => u24,
        32 => u32,
        40 => u40,
        48 => u48,
        64 => u64,
        80 => u80,
        96 => u96,
        128 => u128,
        192 => u192,
        else => @compileError("add the width"),
    };
}

/// The output goes to stderr (`std.debug.print`, the same API in every version).
fn line(name: []const u8, comptime fmt: []const u8, args: anytype) void {
    std.debug.print("{s}: " ++ fmt ++ "\n", .{name} ++ args);
}

pub fn hex(name: []const u8, v: anytype) void {
    line(name, "0x{x}", .{@as(Uint(@bitSizeOf(@TypeOf(v))), @bitCast(v))});
}

fn hexs(name: []const u8, a: anytype) void {
    var buf: [256]u8 = undefined;
    var n: usize = 0;
    for (a, 0..) |v, i| {
        const I = Uint(@bitSizeOf(@TypeOf(v)));
        const s = std.fmt.bufPrint(buf[n..], "{s}0x{x}", .{ if (i == 0) "" else " ", @as(I, @bitCast(v)) }) catch unreachable;
        n += s.len;
    }
    line(name, "[{s}]", .{buf[0..n]});
}

/// `error_items.zig`: this compilation's code of `e`, as a `u128` to shift into inputs. Codes
/// differ between compilations, so inputs are built from them and results mapped back
/// (`ixs`); `ModelErr.lean` does the same with the exported numbering.
fn code(e: anyerror) u128 {
    return @intFromError(e);
}

/// Each 16-bit code of `x` as 1 to 4 (`A` to `D`) or 0, the code of item `i` in nibble `i`.
fn ixs(x: anytype) u32 {
    var n: u32 = 0;
    var i: u5 = 0;
    while (i < @bitSizeOf(@TypeOf(x)) / 16) : (i += 1) {
        const c: u128 = (@as(u128, x) >> (@as(u7, i) * 16)) & 0xffff;
        const k: u32 = for ([_]anyerror{ error.A, error.B, error.C, error.D }, 1..) |e, j| {
            if (c == code(e)) break @intCast(j);
        } else 0;
        n |= k << (i * 4);
    }
    return n;
}

/// `struct_fields.zig`: `v` at field `f` of item `i` of an array of the `auto` struct `T`, whose
/// field order is the compiler's.
fn at(comptime T: type, comptime f: []const u8, i: u32, v: u128) u128 {
    return v << @intCast((i * @sizeOf(T) + @offsetOf(T, f)) * 8);
}

fn vec(comptime n: usize, T: type, v: @Vector(n, T)) [n]T {
    return v;
}

/// `v` as a runtime value: LLVM must not fold `x / x` of a known `x` (its folded NaN has other
/// bits than the hardware's).
pub fn rt(comptime T: type, v: T) T {
    var x = v;
    return @as(*volatile T, &x).*;
}

pub fn main() void {
    hex("setUnion", pc.setUnion());
    hex("unionKeepsA", pc.unionKeepsA());
    hex("unionHalfHi", pc.unionHalfHi());
    hex("unionFloatView", pc.unionFloatView());
    hex("setFloat", pc.setFloat());
    hex("floatKeepsNeighbours", pc.floatKeepsNeighbours());
    hex("floatInPlace", pc.floatInPlace(1.25));
    hex("wideFloat", pc.wideFloat(3.5));
    hex("wToInt", pc.wToInt(@bitCast(@as(u64, 0x0000_0E5F_3F80_0000))));
    hex("rToInt", pc.rToInt(@bitCast(@as(u40, 0x5A_3C00_1234))));
    hex("intToR", pc.rToInt(pc.intToR(0x12_3456_7890)));
    hex("makeR", pc.makeR(0xA, 1.0));
    hex("floatField", pc.floatField(-0.5));
    hex("floatFieldNaN", pc.floatField(std.math.nan(f16)));
    hexs("uToBytes", pc.uToBytes(@bitCast(@as(u16, 0xABCD))));
    hex("bytesToU", pc.bytesToU(.{ 0x34, 0x12 }));
    hex("uToHalf", pc.uToHalf(@bitCast(@as(u16, 0xBEEF))));
    hex("halfToF16", pc.halfToF16(.{ .lo = 0x00, .hi = 0x3C }));
    hex("f16ToU", pc.f16ToU(-1.0));
    hex("floatsToInt", pc.floatsToInt(.{ 1.0, -2.0 }));
    hexs("intToFloats", pc.intToFloats(0x4040_0000_BF80_0000));
    hex("vecToInt", pc.vecToInt(.{ 0.5, 4.0 }));
    hexs("intToVec", vec(2, f32, pc.intToVec(0x3F80_0000_C000_0000)));
    if (vector_fields) {
        hex("setVector", vf.setVector(1, 2, 3));
        hex("lane1", vf.lane1(0x321A));
        hex("laneSum", vf.laneSum(0x321A));
        hex("structsToInt", ai.structsToInt(.{ .{ .a = 1, .b = 2 }, .{ .a = 3, .b = 4 } }));
        hex("structB1", ai.structB1(0x0004_0003_0002_0001));
        hex("unionPayload1", ai.unionPayload1(0x0000_BEEF_0001_1234));
        hex("unionsToInt", ai.unionsToInt(.{ .{ .a = 0x1234 }, .{ .b = 0x56 } }));
        hex("opt_u8sToInt", oi.u8sToInt(.{ 0x12, 0x34 }));
        hex("opt_nullToInt", oi.u8sToInt(.{ null, 0x34 }));
        hex("opt_intToU8s", oi.intToU8s(0x0134_0012));
        hex("opt_intToU8sNull", oi.intToU8s(0x0034_0112));
        // A flag byte of 2: the model says `unspecified`, native code goes on (non-null).
        hex("opt_intToU8sBadFlag", oi.intToU8s(0x0234_0012));
        hex("opt_u16sToInt", oi.u16sToInt(.{ 0x1234, 0x5678 }));
        hex("opt_intToU16s", oi.intToU16s(0xEE01_5678_FF01_1234));
        hex("opt_zerosToInt", oi.zerosToInt(.{ 0, null, 0, 0 }));
        hex("opt_intToZeros", oi.intToZeros(0x0100_0101));
        hex("opt_intToU12s", oi.intToU12s(0xAA01_0ABC));
        hex("opt_intToU24s", oi.intToU24s(0x0000_0001_0012_3456_0000_0000_0000_0000));
        hex("opt_intToI8s", oi.intToI8s(0x0180_0000));
        hex("opt_intToU64", oi.intToU64(0x1_0123_4567_89AB_CDEF));
        hex("opt_intToU128", oi.intToU128((1 << 128) | 0x0123_4567_89AB_CDEF_FEDC_BA98_7654_3210));
        hex("opt_boolsToInt", oi.boolsToInt(.{ true, false }));
        hex("opt_intToBools", oi.intToBools(0x0100_0101));
        hex("opt_intToF16", oi.intToF16(0x0001_3C00));
        hex("opt_intToF32", oi.intToF32(0x1_3F80_0000));
        hex("opt_intToF64", oi.intToF64((1 << 64) | 0x3FF0_0000_0000_0000));
        hex("opt_intToF80", oi.intToF80((1 << 128) | 0x3FFF_8000_0000_0000_0000));
        hex("opt_intToF128", oi.intToF128((1 << 128) | 0x3FFF_0000_0000_0000_0000_0000_0000_0000));
        hex("opt_enumsToInt", oi.enumsToInt(.{ .c, .b }));
        hex("opt_intToEnums", oi.intToEnums(0x0102_0000));
        hex("opt_arraysToInt", oi.arraysToInt(.{ .{ 1, 2, 3 }, .{ 4, 5, 6 } }));
        hex("opt_intToArrays", oi.intToArrays(0x0106_0504_0003_0201));
        hex("opt_gridToInt", oi.gridToInt(.{ .{ 1, 2 }, .{ 3, 4 } }));
        hex("opt_intToGrid", oi.intToGrid(0x0000_0109_0000_0000));
        hex("opt_nestedToInt", oi.nestedToInt(.{ 0x11, 0x22 }));
        hex("opt_intToNested", oi.intToNested(0x0101_2200_0000));
        hex("opt_intToNestedInner", oi.intToNested(0x0100_AA00_0000));
        hex("opt_intToExtern", oi.intToExtern(0x0134_1200_0000));
        hex("opt_intToPacked", oi.intToPacked(0x0001_ABC5_0000_0000));
        hex("opt_intToAuto", oi.intToAuto(0x0001_0005_0010_0000_0000_0000));
        hex("opt_intToVector", oi.intToVector((1 << 128) | 0x4444_4444_3333_3333_2222_2222_1111_1111));
        // `tuple_items.zig`: a padding byte makes the model's integer `unspecified`.
        hex("tup_pairsToInt", ti.pairsToInt(.{ .{ 0x11, 0x2233 }, .{ 0x44, 0x5566 } }));
        hex("tup_intToPair11", ti.intToPair11(0x5566_0044_2233_0011));
        hex("tup_intToPair00", ti.intToPair00(0x5566_0044_2233_0011));
        hex("tup_widesToInt", ti.widesToInt(.{ .{ 1, 2, 3 }, .{ 4, 5, 6 } }));
        hex("tup_intToWide1", ti.intToWide1((0x1234_5678 << 128) | (0x5A << 64)));
        hex("tup_intToWide2", ti.intToWide2((0x1234_5678 << 128) | (0x5A << 64)));
        hex("tup_nestedToInt", ti.nestedToInt(.{ .{ .{ 1, 2 }, 0x0304 }, .{ .{ 5, 6 }, 0x0708 } }));
        hex("tup_intToNested", ti.intToNested(0x0708_0605_0304_0201));
        hex("tup_mixedToInt", ti.mixedToInt(.{.{ .{ 1, 2 }, true, .low, 1.0, .{ .a = 3, .b = 4 }, .{ .lo = 5, .hi = 6 } }}));
        const mixed: u96 = (0xA5 << 80) | (0x3F80_0000 << 32) | (0x02 << 24);
        hex("tup_intToMixedF", ti.intToMixedF(mixed));
        hex("tup_intToMixedHi", ti.intToMixedHi(mixed));
        hex("tup_intToMixedMode", @intFromEnum(ti.intToMixedMode(mixed)));
        hex("tup_onesToInt", ti.onesToInt(.{ .{0x1122_3344}, .{0x5566_7788} }));
        hex("tup_intToOne1", ti.intToOne1(0x5566_7788_1122_3344));
        hex("tup_optPairsToInt", ti.optPairsToInt(.{ .{ 0x11, 0x2233 }, null }));
        hex("tup_intToOptPair", ti.intToOptPair((0x01 << 80) | (0xBEEF << 64)));
        hex("tup_intToOptPairNull", ti.intToOptPair(0xBEEF << 64));
        hex("tup_holdersToInt", ti.holdersToInt(.{ .{ .t = .{ 1, 2 }, .c = 3 }, .{ .t = .{ 4, 5 }, .c = 6 } }));
        hex("tup_intToHolder", ti.intToHolder(0xCAFE << 64));
        // Padded integer fields; their padding bits hold zero, which the LLVM model decodes
        // (`ModelTuple.lean` and `ModelTupleX64.lean` have the other bits).
        hex("tup_trisToInt", ti.trisToInt(.{ .{ 0x123456, 0x78 }, .{ 0x9ABCDE, 0xF0 } }));
        hex("tup_intToTri10", ti.intToTri10(0x0000_009A_0012_3456 << 64));
        hex("tup_intToTri11", ti.intToTri11(0x0000_009A_0012_3456 << 64));
        hex("tup_intToOdd10", ti.intToOdd10(0x005D_0ABC_0000_0000));
        // `error_items.zig`: inputs from this compilation's codes, results as `ixs`. A code 0 in
        // an error set, a code without an error or outside the item's set: the model's line is
        // `unspecified`, native code goes on with a corrupt value.
        const cA = code(error.A);
        const cB = code(error.B);
        const cC = code(error.C);
        const cD = code(error.D);
        hex("err_errorsToInt", ixs(ei.errorsToInt(.{ error.A, error.B })));
        hex("err_intToErrors", ei.intToErrors(@intCast(cA | cB << 16)));
        hex("err_intToErrorsZero", ei.intToErrors(@intCast(cA << 16)));
        hex("err_intToErrorsOther", ei.intToErrors(@intCast(cC | cA << 16)));
        hex("err_intToErrorsUnused", ei.intToErrors(@intCast(0x7fff | cA << 16)));
        hex("err_anyErrorsToInt", ixs(ei.anyErrorsToInt(.{ error.C, error.D })));
        hex("err_intToAnyErrors", ei.intToAnyErrors(@intCast(cC | cD << 16)));
        hex("err_intToAnyErrorsZero", ei.intToAnyErrors(@intCast(cD << 16)));
        hex("err_optErrorsToInt", ixs(ei.optErrorsToInt(.{ null, error.B })));
        hex("err_intToOptErrors", ei.intToOptErrors(@intCast(cB << 16)));
        hex("err_intToOptErrorsOther", ei.intToOptErrors(@intCast(cC | cB << 16)));
        hex("err_voidUnionsToInt", ixs(ei.voidUnionsToInt(.{ {}, error.A })));
        hex("err_intToVoidUnions", ei.intToVoidUnions(@intCast(cA << 16)));
        hex("err_errorUnionsToInt", ei.errorUnionsToInt(.{ 0x1234, 0x5678 }));
        // An error's payload bytes are undefined: `unspecified`.
        hex("err_errorUnionsToIntErr", ei.errorUnionsToInt(.{ 0x1234, error.B }));
        hex("err_intToErrorUnions", ei.intToErrorUnions(0x0000_5678_0000_1234));
        hex("err_intToErrorUnionsErr", ei.intToErrorUnions(@intCast(cB << 48 | 0xBEEF << 32)));
        hex("err_intToErrorUnionsBad", ei.intToErrorUnions(0x7fff << 48));
        hex("err_intToStructUnions", ei.intToStructUnions((0x05 << 64) | (0x1234 << 48)));
        hex("err_intToStructUnionsErr", ei.intToStructUnions(@intCast(cB << 80)));
        hex("err_intToOptErrorUnions", ei.intToOptErrorUnions((1 << 80) | (0x5A << 64)));
        hex("err_intToOptErrorUnionsErr", ei.intToOptErrorUnions(@intCast((1 << 80) | cA << 48)));
        hex("err_intToOptErrorUnionsNull", ei.intToOptErrorUnions(0x5A << 64));
        hex("err_intToOptErrorUnionsBadFlag", ei.intToOptErrorUnions(2 << 80));
        hex("err_gridToInt", ixs(ei.gridToInt(.{ .{ error.A, error.B }, .{ error.B, error.A } })));
        // Every item valid: one corrupt item makes the model's whole cast `unspecified`.
        hex("err_intToGrid", ei.intToGrid(@intCast(cA | cA << 16 | cB << 32 | cA << 48)));
        // `tuple_fields.zig`: error storage, optionals, `auto` structs and tagged unions as tuple
        // fields of items. Codes as for `error_items.zig`; the other bytes of an integer holding
        // codes are printed apart (`ixs` reads every 16 bits as a code).
        const ef = tf.errFieldsToInt(.{ .{ error.A, 0x11, 0x22 }, .{ error.B, 0x33, 0x44 } });
        hex("tf_errFieldsToInt", ixs(ef & 0x0000_ffff_0000_ffff));
        hex("tf_errFieldsToIntBytes", ef & 0xffff_0000_ffff_0000);
        hex("tf_intToErrFields", tf.intToErrFields(@intCast(0x4433 << 48 | cB << 32 | 0x2211 << 16 | cA)));
        hex("tf_intToErrFieldsZero", tf.intToErrFields(@intCast(0x4433 << 48 | 0x2211 << 16 | cA)));
        hex("tf_intToErrFieldsOther", tf.intToErrFields(@intCast(cC << 32 | cA)));
        const af = tf.anyFieldsToInt(.{ .{ 0x1111, error.C }, .{ 0x2222, error.D } });
        hex("tf_anyFieldsToInt", ixs(af & 0xffff_0000_ffff_0000));
        hex("tf_anyFieldsToIntData", af & 0x0000_ffff_0000_ffff);
        hex("tf_intToAnyFields", tf.intToAnyFields(@intCast(cD << 48 | 0x2222 << 32 | cC << 16 | 0x1111)));
        hex("tf_intToAnyFieldsZero", tf.intToAnyFields(@intCast(cC << 16)));
        hex("tf_intToOptErrFields", tf.intToOptErrFields(@intCast(0x5555 << 48 | cB << 32)));
        hex("tf_intToOptErrFieldsNull", tf.intToOptErrFields(0x5555 << 48));
        hex("tf_intToUnionFields", tf.intToUnionFields(0x5A << 80 | 0x77 << 48));
        hex("tf_intToUnionFieldsErr", tf.intToUnionFields(@intCast(cA << 64)));
        hex("tf_intToOptUnionFields", tf.intToOptUnionFields(1 << 96 | 0x5A << 80));
        hex("tf_intToOptUnionFieldsErr", tf.intToOptUnionFields(@intCast(1 << 96 | cB << 64)));
        hex("tf_intToOptUnionFieldsNull", tf.intToOptUnionFields(0x5A << 80));
        hex("tf_intToOptUnionFieldsBadFlag", tf.intToOptUnionFields(2 << 96));
        hex("tf_optFieldsToInt", tf.optFieldsToInt(.{ .{ 0x11, 0x22 }, .{ 0x44, 0x33 } }));
        // A null payload's byte is undefined: `unspecified`.
        hex("tf_optFieldsToIntNull", tf.optFieldsToInt(.{ .{ 0x11, 0x22 }, .{ null, 0x33 } }));
        hex("tf_intToOptFields", tf.intToOptFields(0x33_01_44 << 24));
        hex("tf_intToOptFieldsNull", tf.intToOptFields(0x33_00_44 << 24));
        hex("tf_intToOptFieldsBadFlag", tf.intToOptFields(0x33_02_44 << 24));
        hex("tf_intToAutoFields", tf.intToAutoFields(0x05_1234 << 32));
        hex("tf_intToTaggedFields", tf.intToTaggedFields(0x07 << 80 | 0x01 << 64 | 0x1234 << 48));
        hex("tf_intToTaggedFieldsA", tf.intToTaggedFields(0x07 << 80 | 0x12 << 48));
        hex("tf_nestedToInt", ixs(tf.nestedToInt(.{ .{.{ error.B, 0x1111 }}, .{.{ error.A, 0x2222 }} }) & 0x0000_ffff_0000_ffff));
        hex("tf_intToNested", tf.intToNested(@intCast(cA << 32 | cB)));
        hex("tf_intToOptTuples", tf.intToOptTuples(@intCast(1 << 80 | 0xBEEF << 64 | cB << 48)));
        hex("tf_intToOptTuplesNull", tf.intToOptTuples(0xBEEF << 64));
        hex("tf_intToUnionTuples", tf.intToUnionTuples(@intCast(0x1234 << 64 | cD << 48 | cC)));
        hex("tf_intToUnionTuplesErr", tf.intToUnionTuples(@intCast(cB << 80 | cC)));
        hex("tf_intToUnionTuplesOther", tf.intToUnionTuples(@intCast(0x1234 << 64 | cA << 48 | cC)));
        hex("tf_comptimeFieldToInt", tf.comptimeFieldToInt(.{ .{ 5, 0x1111 }, .{ 5, 0x2222 } }));
        hex("tf_intToComptimeField", tf.intToComptimeField(0x2222_1111));
        // `struct_fields.zig`: error storage, optionals, tuples, structs and tagged unions as
        // fields of `auto` struct items, at the compiler's field offsets (`at`). Codes as for
        // `error_items.zig`; the other bytes of an integer holding codes are printed apart. An
        // `E!u8` is the code, then the payload at 2; an `E!Inner` the payload, then the code at 4;
        // a tagged union the payload, then the tag.
        const SE = sf.SE;
        const seCodes: u64 = @intCast(at(SE, "e", 0, 0xffff) | at(SE, "e", 1, 0xffff));
        const se = sf.errStructsToInt(.{ .{ .a = 0x11, .e = error.A, .b = 0x22 }, .{ .a = 0x33, .e = error.B, .b = 0x44 } });
        hex("sf_errStructsToInt", ixs(se & seCodes));
        hex("sf_errStructsToIntBytes", se & ~seCodes);
        const seIn = at(SE, "a", 0, 0x11) | at(SE, "b", 0, 0x22) | at(SE, "a", 1, 0x33) | at(SE, "b", 1, 0x44);
        hex("sf_intToErrStructs", sf.intToErrStructs(@intCast(seIn | at(SE, "e", 0, cA) | at(SE, "e", 1, cB))));
        hex("sf_intToErrStructsZero", sf.intToErrStructs(@intCast(seIn | at(SE, "e", 0, cA))));
        hex("sf_intToErrStructsOther", sf.intToErrStructs(@intCast(seIn | at(SE, "e", 0, cA) | at(SE, "e", 1, cC))));
        const SAny = sf.SAny;
        hex("sf_intToAnyStructs", sf.intToAnyStructs(@intCast(at(SAny, "x", 0, 0x1111) | at(SAny, "e", 0, cC) |
            at(SAny, "x", 1, 0x2222) | at(SAny, "e", 1, cD))));
        hex("sf_intToAnyStructsZero", sf.intToAnyStructs(@intCast(at(SAny, "e", 0, cC))));
        const SOptE = sf.SOptE;
        hex("sf_intToOptErrStructs", sf.intToOptErrStructs(@intCast(at(SOptE, "x", 1, 0x5555) | at(SOptE, "o", 1, cB))));
        hex("sf_intToOptErrStructsNull", sf.intToOptErrStructs(@intCast(at(SOptE, "x", 1, 0x5555))));
        const SUnion = sf.SUnion;
        hex("sf_intToUnionStructs", sf.intToUnionStructs(@intCast(at(SUnion, "a", 1, 0x77) | at(SUnion, "u", 1, 0x5A << 16))));
        hex("sf_intToUnionStructsErr", sf.intToUnionStructs(@intCast(at(SUnion, "a", 1, 0x77) | at(SUnion, "u", 1, cA))));
        const SOptUnion = sf.SOptUnion;
        hex("sf_intToOptUnionStructs", sf.intToOptUnionStructs(at(SOptUnion, "o", 1, 1 << 32 | 0x5A << 16)));
        hex("sf_intToOptUnionStructsErr", sf.intToOptUnionStructs(at(SOptUnion, "o", 1, 1 << 32 | cB)));
        hex("sf_intToOptUnionStructsNull", sf.intToOptUnionStructs(at(SOptUnion, "o", 1, 0x5A << 16)));
        hex("sf_intToOptUnionStructsBadFlag", sf.intToOptUnionStructs(at(SOptUnion, "o", 1, 2 << 32)));
        const SOpt = sf.SOpt;
        hex("sf_optStructsToInt", sf.optStructsToInt(.{ .{ .o = 0x11, .b = 0x22 }, .{ .o = 0x44, .b = 0x33 } }));
        // A null payload's byte is undefined: `unspecified`.
        hex("sf_optStructsToIntNull", sf.optStructsToInt(.{ .{ .o = 0x11, .b = 0x22 }, .{ .o = null, .b = 0x33 } }));
        hex("sf_intToOptStructs", sf.intToOptStructs(@intCast(at(SOpt, "o", 1, 0x44 | 1 << 8) | at(SOpt, "b", 1, 0x33))));
        hex("sf_intToOptStructsNull", sf.intToOptStructs(@intCast(at(SOpt, "o", 1, 0x44) | at(SOpt, "b", 1, 0x33))));
        hex("sf_intToOptStructsBadFlag", sf.intToOptStructs(@intCast(at(SOpt, "o", 1, 0x44 | 2 << 8) | at(SOpt, "b", 1, 0x33))));
        const STuple = sf.STuple;
        hex("sf_intToTupleStructs", sf.intToTupleStructs(@intCast(at(STuple, "t", 0, cA) | at(STuple, "t", 1, cB | 0x44 << 24))));
        const STupleOpt = sf.STupleOpt;
        hex("sf_intToTupleOptStructs", sf.intToTupleOptStructs(@intCast(at(STupleOpt, "t", 1, 0x44 | 1 << 8 | 0x33 << 16))));
        hex("sf_intToTupleOptStructsBadFlag", sf.intToTupleOptStructs(@intCast(at(STupleOpt, "t", 1, 0x44 | 3 << 8 | 0x33 << 16))));
        const SNested = sf.SNested;
        const ie = @offsetOf(sf.Inner, "e") * 8;
        const iy = @offsetOf(sf.Inner, "y") * 8;
        const snCodes: u96 = @intCast(at(SNested, "s", 0, 0xffff << ie) | at(SNested, "s", 1, 0xffff << ie));
        const sn = sf.nestedStructsToInt(.{ .{ .x = 0x1111, .s = .{ .e = error.C, .y = 0x2222 } }, .{ .x = 0x3333, .s = .{ .e = error.D, .y = 0x4444 } } });
        hex("sf_nestedStructsToInt", ixs(sn & snCodes));
        hex("sf_nestedStructsToIntData", sn & ~snCodes);
        hex("sf_intToNestedStructs", sf.intToNestedStructs(@intCast(at(SNested, "s", 0, cC << ie) |
            at(SNested, "s", 1, cD << ie | 0x4444 << iy) | at(SNested, "x", 1, 0x3355))));
        hex("sf_intToNestedStructsOther", sf.intToNestedStructs(@intCast(at(SNested, "s", 0, cC << ie) | at(SNested, "s", 1, cA << ie))));
        const SWithUnion = sf.SWithUnion;
        hex("sf_intToWithUnionStructs", sf.intToWithUnionStructs(@intCast(at(SWithUnion, "e", 0, cA) |
            at(SWithUnion, "u", 1, 0x1234 | 1 << 16) | at(SWithUnion, "e", 1, cB))));
        hex("sf_intToWithUnionStructsA", sf.intToWithUnionStructs(@intCast(at(SWithUnion, "e", 0, cB) |
            at(SWithUnion, "u", 1, 0x12) | at(SWithUnion, "e", 1, cA))));
        const unionBits = @sizeOf(sf.UStruct) * 8;
        hex("sf_intToStructUnions", sf.intToStructUnions((0x1234 | 0x05 << 16) << unionBits));
        hex("sf_intToStructUnionsX", sf.intToStructUnions((0x77 | 1 << 32) << unionBits));
        const InnerPair = sf.InnerPair;
        hex("sf_intToStructTuples", sf.intToStructTuples(@intCast(at(InnerPair, "0", 0, cC << ie) |
            at(InnerPair, "0", 1, cD << ie | 0x2222 << iy) | at(InnerPair, "1", 1, 0x3344))));
        const optInnerBits = @sizeOf(?sf.Inner) * 8;
        hex("sf_intToOptStructItems", sf.intToOptStructItems(@intCast((cC << ie | 0x2222 << iy | 1 << 32) << optInnerBits)));
        hex("sf_intToOptStructItemsNull", sf.intToOptStructItems(@intCast((cC << ie | 0x2222 << iy) << optInnerBits)));
        const errInnerBits = @sizeOf(sf.E!sf.Inner) * 8;
        // Item 0: the payload `{ .e = C, .y = 0 }` (code 0 at 4).
        const ei0 = cC << ie;
        hex("sf_intToUnionStructItems", sf.intToUnionStructItems(@intCast(ei0 | (cD << ie | 0x2222 << iy) << errInnerBits)));
        hex("sf_intToUnionStructItemsErr", sf.intToUnionStructItems(@intCast(ei0 | (cB << 32) << errInnerBits)));
        hex("sf_intToUnionStructItemsOther", sf.intToUnionStructItems(@intCast(ei0 | (cA << ie | 0x2222 << iy) << errInnerBits)));
        // `union_payloads.zig`: error storage and optionals in tagged unions' payloads. A union
        // with a `u16` tag (`UE`, `UO`, `US`) has the tag at 0 and the payload at 2; the others
        // the payload at 0 and the tag after it. Item `i` at `i * @sizeOf` (`item`).
        const item = struct {
            fn f(comptime T: type, i: u32, v: u128) u128 {
                return v << @intCast(i * @sizeOf(T) * 8);
            }
        }.f;
        const UE = up.UE;
        const ue = up.unionErrToInt(.{ .{ .e = error.A }, .{ .x = 0x1234 } });
        hex("up_unionErrToInt", ixs(ue & 0xffff_0000));
        hex("up_unionErrToIntBytes", ue & ~@as(u64, 0xffff_0000));
        hex("up_intToErrUnions", up.intToErrUnions(@intCast(item(UE, 0, cB << 16) | item(UE, 1, 1 | 0x5678 << 16))));
        hex("up_intToErrUnionsZero", up.intToErrUnions(@intCast(item(UE, 1, 1 | 0x5678 << 16))));
        hex("up_intToErrUnionsOther", up.intToErrUnions(@intCast(item(UE, 0, cC << 16) | item(UE, 1, 1 | 0x5678 << 16))));
        const UAny = up.UAny;
        hex("up_intToAnyUnions", up.intToAnyUnions(@intCast(item(UAny, 0, 0x1111 | 1 << 16) | item(UAny, 1, cD))));
        hex("up_intToAnyUnionsZero", up.intToAnyUnions(@intCast(item(UAny, 0, 0x1111 | 1 << 16))));
        const UOptE = up.UOptE;
        hex("up_intToOptErrUnions", up.intToOptErrUnions(@intCast(item(UOptE, 1, cB))));
        hex("up_intToOptErrUnionsNull", up.intToOptErrUnions(0));
        hex("up_intToOptErrUnionsX", up.intToOptErrUnions(@intCast(item(UOptE, 1, 1 << 16))));
        const UErr = up.UErr;
        hex("up_intToErrPayloadUnions", up.intToErrPayloadUnions(@intCast(item(UErr, 1, 0x5A << 16))));
        hex("up_intToErrPayloadUnionsErr", up.intToErrPayloadUnions(@intCast(item(UErr, 1, cA))));
        hex("up_intToErrPayloadUnionsX", up.intToErrPayloadUnions(@intCast(item(UErr, 1, 0x33 | 1 << 32))));
        const UOptErr = up.UOptErr;
        hex("up_intToOptErrPayloadUnions", up.intToOptErrPayloadUnions(item(UOptErr, 1, 1 << 32 | 0x5A << 16)));
        hex("up_intToOptErrPayloadUnionsErr", up.intToOptErrPayloadUnions(item(UOptErr, 1, 1 << 32 | cB)));
        hex("up_intToOptErrPayloadUnionsNull", up.intToOptErrPayloadUnions(item(UOptErr, 1, 0x5A << 16)));
        hex("up_intToOptErrPayloadUnionsBadFlag", up.intToOptErrPayloadUnions(item(UOptErr, 1, 2 << 32)));
        hex("up_intToOptErrPayloadUnionsX", up.intToOptErrPayloadUnions(item(UOptErr, 1, 0x44 | 1 << 48)));
        const UO = up.UO;
        hex("up_unionOptToInt", up.unionOptToInt(.{ .{ .o = 0x11 }, .{ .x = 0x2233 } }));
        // A null payload's byte and a `void` field's payload are undefined: `unspecified`.
        hex("up_unionOptToIntNull", up.unionOptToInt(.{ .{ .o = null }, .{ .n = {} } }));
        hex("up_intToOptUnions", up.intToOptUnions(@intCast(item(UO, 1, 0x44 << 16 | 1 << 24))));
        hex("up_intToOptUnionsNull", up.intToOptUnions(@intCast(item(UO, 1, 0x44 << 16))));
        hex("up_intToOptUnionsBadFlag", up.intToOptUnions(@intCast(item(UO, 1, 0x44 << 16 | 2 << 24))));
        hex("up_intToOptUnionsX", up.intToOptUnions(@intCast(item(UO, 1, 1 | 0x2233 << 16))));
        hex("up_intToOptUnionsN", up.intToOptUnions(@intCast(item(UO, 1, 2))));
        const US = up.US;
        const ue_ = @offsetOf(up.Inner, "e") * 8 + 16;
        const uy = @offsetOf(up.Inner, "y") * 8 + 16;
        const usCodes: u96 = @intCast(item(US, 0, 0xffff << ue_) | item(US, 1, 0xffff << ue_));
        const us = up.unionStructErrToInt(.{ .{ .s = .{ .e = error.C, .y = 0x1111 } }, .{ .s = .{ .e = error.D, .y = 0x2222 } } });
        hex("up_unionStructErrToInt", ixs(us & usCodes));
        hex("up_unionStructErrToIntBytes", us & ~usCodes);
        // Item 0 holds `z` (a `.s` of zero bytes would hold code 0).
        hex("up_intToStructErrUnions", up.intToStructErrUnions(@intCast(1 | item(US, 1, cD << ue_ | 0x2222 << uy))));
        hex("up_intToStructErrUnionsOther", up.intToStructErrUnions(@intCast(1 | item(US, 1, cA << ue_ | 0x2222 << uy))));
        hex("up_intToStructErrUnionsZ", up.intToStructErrUnions(@intCast(1 | item(US, 1, 1 | 0x77 << 16))));
        const SU = up.SU;
        const suCodes: u96 = @intCast(at(SU, "v", 0, 0xffff << 16) | at(SU, "v", 1, 0xffff << 16));
        const su = up.structUnionErrToInt(.{ .{ .v = .{ .e = error.A }, .x = 0x1111 }, .{ .v = .{ .x = 0x2222 }, .x = 0x3333 } });
        hex("up_structUnionErrToInt", ixs(su & suCodes));
        hex("up_structUnionErrToIntBytes", su & ~suCodes);
        // Item 0's union holds `x`.
        hex("up_intToStructUnionFields", up.intToStructUnionFields(@intCast(at(SU, "v", 0, 1) | at(SU, "v", 1, cB << 16) | at(SU, "x", 1, 0x4444))));
        const TU = up.TU;
        const tuCodes: u96 = @intCast(at(TU, "0", 0, 0xffff << 16) | at(TU, "0", 1, 0xffff << 16));
        const tu = up.tupleUnionErrToInt(.{ .{ .{ .e = error.B }, 0x1111 }, .{ .{ .x = 0x2222 }, 0x3333 } });
        hex("up_tupleUnionErrToInt", ixs(tu & tuCodes));
        hex("up_tupleUnionErrToIntBytes", tu & ~tuCodes);
        hex("up_intToTupleUnionFields", up.intToTupleUnionFields(@intCast(at(TU, "0", 0, 1) | at(TU, "0", 1, cA << 16) | at(TU, "1", 1, 0x4444))));
    }
    if (logical) {
        hex("nestedToInt", l17.nestedToInt(.{ .{ 1, 2, 3 }, .{ 4, 5, 6 } }));
        const nested = l17.intToNested(0xFEDCBA);
        hexs("intToNested0", nested[0]);
        hexs("intToNested1", nested[1]);
        hex("modesToInt", l17.modesToInt(.{ .low, .high, .off, .low }));
        hexs("intToModes", l17.intToModes(0x26));
        hex("nibsToInt", l17.nibsToInt(.{ .{ .a = 1, .m = .high, .b = 3 }, .{ .a = 2, .m = .low, .b = 0 }, .{ .a = 3, .m = .off, .b = 1 } }));
        hexs("intToNibs", l17.intToNibs(0x2_1A5B));
        hex("unionsToInt", l17.unionsToInt(.{ .{ .i = 0x1234 }, .{ .h = 1.0 } }));
        hexs("uToNibbles", l17.uToNibbles(.{ .i = 0xC0DE }));
        hex("nibblesToU", l17.nibblesToU(.{ 0xD, 0xE, 0xA, 0xF }));
        hexs("halvesToVec", vec(4, u8, l17.halvesToVec(.{ 1.0, -2.0 })));
        hexs("vecToHalves", l17.vecToHalves(.{ 0.5, 2.0 }));
        const fl = l17.floatsToNested(.{ 1.0, -0.0 });
        hexs("floatsToNested0", fl[0]);
        hexs("floatsToNested1", fl[1]);
        hexs("fhToBytes", l17.fhToBytes(.{ .lo = -2.0, .hi = 0x1234 }));
    }
    if (memory) {
        hex("sentToInt", sa.sentToInt(.{ 0x11, 2, 3 }));
        hex("wideToInt", sa.wideToInt(.{ 0x77, 2, 3 }));
        hex("nestedToInt", sa.nestedToInt(.{ .{ 0x11, 2, 3 }, .{ 4, 5, 6 } }));
        hex("sentItem3", sa.sentItem3(.{ 0x11, 2, 3 }));
        hex("intToSentAt0", sa.intToSentAt(0xAABB_CCDD, 0));
        hex("intToSentAt3", sa.intToSentAt(0xAABB_CCDD, 3));
        hex("roundTrip", sa.roundTrip(0xAABB_CCDD));
        hex("sentInit", sa.sentInit(0x11));
    }
    hex("voidsToInt", vc.voidsToInt(.{ {}, {}, {}, {} }));
    hex("intToVoids", vc.intToVoids(0));
    hex("emptyToInt", vc.emptyToInt(.{}));
    if (logical) {
        hex("voidToInt", v17.voidToInt({}));
        v17.intToVoid(0);
        line("intToVoid", "void", .{});
        v17.emptyToVoid(.{});
        line("emptyToVoid", "void", .{});
        hex("voidToVoids", v17.voidToVoids({}));
    }
    // `==` and `switch` on packed values (L08). A NaN operand (`x / x` of a runtime `x = 0`):
    // the model's line is `unspecified`.
    const zero = rt(f32, 0.0);
    hex("eqFloat", @intFromBool(pe.eqFloat(rt(f32, 1.5))));
    hex("eqZeros", @intFromBool(pe.eqZeros(zero)));
    hex("eqNan", @intFromBool(pe.eqNan(zero)));
    hex("neNan", @intFromBool(pe.neNan(zero)));
    hex("eqUnionNegNan", @intFromBool(pe.eqUnionNegNan(zero)));
    hex("eqUnionViews", @intFromBool(pe.eqUnionViews(rt(u32, 0x3F80_0000))));
    hex("eqInt", @intFromBool(pe.eqInt(@bitCast(rt(u16, 0x9A5C)), @bitCast(@as(u16, 0x9A5C)))));
    hex("eqIntNe", @intFromBool(pe.eqInt(@bitCast(rt(u16, 0x9A5C)), @bitCast(@as(u16, 0x1A5C)))));
    if (eq016) {
        hex("u_eqUnionNegNan", @intFromBool(pe16.eqUnionNegNan(zero)));
        hex("u_eqUnionViews", @intFromBool(pe16.eqUnionViews(rt(u32, 0x3F80_0000), rt(f32, 1.0))));
        hex("u_eqPadding", @intFromBool(pe16.eqPadding(rt(u12, 0x123))));
        hex("u_switchNan", pe16.switchNan(zero));
        hex("u_switchFloat", pe16.switchFloat(rt(f32, 2.5)));
    }
    if (zero_bits) {
        hex("z_zeroField", zb.zeroField());
        hex("z_zeroDefault", zb.zeroDefault());
        hex("z_zeroFirst", zb.zeroFirst());
        hex("z_zeroNested", zb.zeroNested());
        hex("z_zeroEnum", zb.zeroEnum());
        hex("z_zeroStruct", zb.zeroStruct());
        hex("z_zeroExtern", zb.zeroExtern());
        hex("z_zeroArray", zb.zeroArray());
    }
}
