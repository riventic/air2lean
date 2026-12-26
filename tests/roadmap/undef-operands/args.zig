//! `undefined` call arguments, one root per value kind: every callee leaves the parameter unread,
//! passes it on to one that does, or is one of several targets that all do. The results are defined
//! (args_native.zig prints them, expected-args.txt). `reads*`: the callee may read the argument, which is
//! carried as bytes, or rejected if the callee computes with it (test_args.py). `ptrBit` observes the
//! address of an `undefined` pointer (`--allocator-model translated`: `.unspecified`).
const Pair = struct { a: u32, b: u32 };
const Bits = packed struct { a: u3, b: u5 };
const Color = enum(u8) { red, green };
const Choice = union(enum) { a: u32, b: bool };
const Error = error{Bad};
const Op = *const fn (usize, u32) u32;

fn int(_: usize, x: u32) u32 {
    return x +% 1;
}
fn signed(_: i7, x: u32) u32 {
    return x +% 2;
}
fn wide(_: u128, x: u32) u32 {
    return x +% 3;
}
fn float(_: f64, x: u32) u32 {
    return x +% 4;
}
fn boolean(_: bool, x: u32) u32 {
    return x +% 5;
}
fn enumeration(_: Color, x: u32) u32 {
    return x +% 6;
}
fn structure(_: Pair, x: u32) u32 {
    return x +% 7;
}
fn packedStruct(_: Bits, x: u32) u32 {
    return x +% 8;
}
fn optional(_: ?u32, x: u32) u32 {
    return x +% 9;
}
fn errorSet(_: Error, x: u32) u32 {
    return x +% 10;
}
fn errorUnion(_: Error!u32, x: u32) u32 {
    return x +% 11;
}
fn taggedUnion(_: Choice, x: u32) u32 {
    return x +% 12;
}
fn array(_: [3]u16, x: u32) u32 {
    return x +% 13;
}
fn vector(_: @Vector(4, u32), x: u32) u32 {
    return x +% 14;
}
fn slice(_: []const u8, x: u32) u32 {
    return x +% 15;
}
fn pointer(_: *u32, x: u32) u32 {
    return x +% 16;
}
fn optPointer(_: ?*u32, x: u32) u32 {
    return x +% 17;
}
fn passed(u: usize, x: u32) u32 {
    return int(u, x) +% 100;
}
fn around(u: usize, x: u32) u32 {
    return if (x < 3) x else around(u, x / 2) +% 1;
}
fn twice(_: usize, x: u32) u32 {
    return x *% 2;
}
var ops = [2]Op{ &int, &twice };

export fn argInt(x: u32) u32 {
    return int(undefined, x);
}
export fn argSigned(x: u32) u32 {
    return signed(undefined, x);
}
export fn argWide(x: u32) u32 {
    return wide(undefined, x);
}
export fn argFloat(x: u32) u32 {
    return float(undefined, x);
}
export fn argBool(x: u32) u32 {
    return boolean(undefined, x);
}
export fn argEnum(x: u32) u32 {
    return enumeration(undefined, x);
}
export fn argStruct(x: u32) u32 {
    return structure(undefined, x);
}
export fn argPartial(x: u32) u32 {
    return structure(.{ .a = 1, .b = undefined }, x);
}
export fn argPacked(x: u32) u32 {
    return packedStruct(undefined, x);
}
export fn argOptional(x: u32) u32 {
    return optional(undefined, x);
}
export fn argErrorSet(x: u32) u32 {
    return errorSet(undefined, x);
}
export fn argErrorUnion(x: u32) u32 {
    return errorUnion(undefined, x);
}
export fn argUnion(x: u32) u32 {
    return taggedUnion(undefined, x);
}
export fn argArray(x: u32) u32 {
    return array(undefined, x);
}
export fn argVector(x: u32) u32 {
    return vector(undefined, x);
}
export fn argSlice(x: u32) u32 {
    return slice(undefined, x);
}
export fn argPointer(x: u32) u32 {
    return pointer(undefined, x);
}
export fn argOptPointer(x: u32) u32 {
    return optPointer(undefined, x);
}
export fn argPassed(x: u32) u32 {
    return passed(undefined, x);
}
export fn argAround(x: u32) u32 {
    return around(undefined, x);
}
export fn argIndirect(x: u32) u32 {
    return ops[x % 2](undefined, x);
}
fn holdA(_: *u32, x: u32) u32 {
    return x +% 4;
}
fn holdB(_: *u32, x: u32) u32 {
    return x +% 5;
}
const ptrOps = [2]*const fn (*u32, u32) u32{ holdA, holdB };
export fn argIndirectPtr(x: u32) u32 {
    return ptrOps[x % 2](undefined, x);
}

fn addrBit(p: *u32) bool {
    return @intFromPtr(p) & 4 == 0;
}
export fn ptrBit() bool {
    return addrBit(undefined);
}

fn value(u: usize) usize {
    return u;
}
fn valueIf(u: usize, use: bool) usize {
    return if (use) u else 7;
}
var cell: usize = 0;
fn keep(u: usize) void {
    cell = u;
}
fn valueLater(u: usize, n: u32) usize {
    return if (n == 0) u else valueLater(u, n - 1);
}
fn valueThrough(u: usize, x: u32) u32 {
    return @truncate(value(u) +% x);
}
fn addressOf(u: usize) usize {
    const p: *const usize = &u;
    return p.*;
}
fn sum(u: usize, x: u32, _: u8) u32 {
    return x +% @as(u32, @truncate(u));
}
fn first(_: usize, x: u32, _: u8) u32 {
    return x;
}
var mixed = [2]*const fn (usize, u32, u8) u32{ &first, &sum };

export fn readsValue() usize {
    return value(undefined);
}
export fn readsIf(use: bool) usize {
    return valueIf(undefined, use);
}
export fn readsStore() void {
    keep(undefined);
}
export fn readsLater(n: u32) usize {
    return valueLater(undefined, n);
}
export fn readsThrough(x: u32) u32 {
    return valueThrough(undefined, x);
}
export fn readsAddress() usize {
    return addressOf(undefined);
}
export fn readsIndirect(x: u32) u32 {
    return mixed[x % 2](undefined, x, 0);
}
