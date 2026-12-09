//! The native program from Zig 0.16 on: `native.zig`'s lines, then those of `packed_const016.zig`
//! (packed-union constant operands). Its explicit backing integers (`packed union(u16)`) are a
//! syntax error before 0.16, and Zig analyses an `@import`ed file even in an untaken branch, so
//! `native.zig` cannot import it. Run by `check.sh --native` for 0.16.0 and 0.17.1.
const native = @import("native.zig");
const pc16 = @import("packed_const016.zig");
const hex = native.hex;
const rt = native.rt;

pub fn main() void {
    native.main();
    hex("c_eqConst", @intFromBool(pc16.eqConst(@bitCast(rt(u16, 0x123)))));
    hex("c_eqConstNe", @intFromBool(pc16.eqConst(@bitCast(rt(u16, 0x124)))));
    hex("c_neConstNeg", @intFromBool(pc16.neConstNeg(@bitCast(rt(u16, 0xFFFE)))));
    hex("c_eqExplicit", @intFromBool(pc16.eqExplicit(@bitCast(rt(u16, 0xFFFE)))));
    hex("c_eqSigned", @intFromBool(pc16.eqSigned(@bitCast(rt(u12, 0xFFB)))));
    hex("c_eqSignedPos", @intFromBool(pc16.eqSignedPos(@bitCast(rt(u12, 0x7FF)))));
    hex("c_eqWide", @intFromBool(pc16.eqWide(@bitCast(rt(u128, ~@as(u128, 0))))));
    hex("c_eqFloatConst", @intFromBool(pc16.eqFloatConst(@bitCast(rt(u32, 0x3FC0_0000)))));
    hex("c_eqNarrow", @intFromBool(pc16.eqNarrow(@bitCast(rt(u3, 7)))));
    hex("c_switchUnion1", pc16.switchUnion(@bitCast(rt(u16, 1))));
    hex("c_switchUnion2", pc16.switchUnion(@bitCast(rt(u16, 0xFFFF))));
    hex("c_switchUnion0", pc16.switchUnion(@bitCast(rt(u16, 0x55))));
    hex("c_passConst", pc16.passConst());
}
