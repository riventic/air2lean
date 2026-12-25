//! Globals whose start value has an `undefined` part, one group per value kind. A root without a
//! `u` prefix reads a defined part (native.zig prints it). A `u` root reads an `undefined` part.
//! The model may refuse a defined part (`.unspecified`) when the AIR loads the whole value or the
//! part shares a byte with an `undefined` one; the `*Bytes` roots read such a part alone.
//! `store*` and `uStore*` do the same for a store of a constant of that kind. tls.zig has the
//! thread-local ones.
const Error = error{ Low, High };
const Pair = struct { a: u32, b: u8 };
const Nibbles = packed struct(u8) { l: u4, h: u4 };
const Bits = packed struct(u16) { a: u3, b: u8, c: u5 };
const Nested = packed struct(u16) { x: Nibbles, y: Nibbles };
const Choice = union(enum) { x: u32, p: Pair, none: void };
const Bare = union { x: u32, p: Pair };
const Raw = extern union { x: u32, y: [2]u16, s: extern struct { a: u16, b: u16 } };
const RawBits = packed union { w: u8, n: Nibbles };
const Color = enum(u8) { red, green };
const Ops = struct { add: *const fn (u32) u32, base: *const Pair, sink: *u32, extra: ?*u32 };

fn addOne(x: u32) u32 {
    return x +% 1;
}
fn addTwo(x: u32) u32 {
    return x +% 2;
}

var pair: Pair = .{ .a = 1, .b = undefined };
var pairs: [3]Pair = .{ .{ .a = 1, .b = 2 }, undefined, .{ .a = undefined, .b = 3 } };
var maybe: ?Pair = .{ .a = 4, .b = undefined };
var maybeWord: ?u32 = @as(u32, undefined);
var result: Error!Pair = .{ .a = undefined, .b = 7 };
var resultByte: Error!u8 = @as(u8, undefined);
var choice: Choice = .{ .p = .{ .a = 5, .b = undefined } };
var choiceWord: Choice = .{ .x = undefined };
var bare: Bare = .{ .p = .{ .a = 6, .b = undefined } };
var raw: Raw = .{ .s = .{ .a = 8, .b = undefined } };
var bits: Bits = .{ .a = 1, .b = undefined, .c = 3 };
var nested: Nested = .{ .x = .{ .l = 9, .h = undefined }, .y = undefined };
var rawBits: RawBits = .{ .n = .{ .l = undefined, .h = 10 } };
var words: @Vector(4, u16) = .{ 11, undefined, 12, 13 };
var lanes: @Vector(3, u3) = .{ 1, undefined, 5 };
var tuple: struct { u32, u8 } = .{ 14, undefined };
var slice: []const u8 = @as([*]const u8, undefined)[0..0];
var tagged: struct { name: []const u8, n: u8 } = .{ .name = undefined, .n = 15 };
var text: [2:0]u8 = .{ 16, undefined };
var scalars: struct { b: bool, c: Color, f: f32, e: Error, o: ?u8 } =
    .{ .b = undefined, .c = undefined, .f = undefined, .e = undefined, .o = 17 };
var deep: struct { m: ?struct { r: Error![2]Choice, k: u8 } } =
    .{ .m = .{ .r = .{ .{ .p = .{ .a = undefined, .b = 18 } }, undefined }, .k = 19 } };
var counter: u32 = 20;
var ops: Ops = .{ .add = &addOne, .base = &frozen, .sink = undefined, .extra = &counter };
const frozen: Pair = .{ .a = 21, .b = undefined };

/// The integer at `p`: only its own bytes or bits are read, not the value around it.
inline fn rd(p: anytype) u32 {
    return p.*;
}
noinline fn lenOf(p: *const []const u8) u32 {
    const n = &p.len;
    return @truncate(n.*);
}
/// The sum of the 4 bytes of `p` at `off`.
inline fn sum4(p: anytype, off: usize) u32 {
    const bytes: *const [@sizeOf(@TypeOf(p.*))]u8 = @ptrCast(p);
    return @as(u32, bytes[off]) + bytes[off + 1] + bytes[off + 2] + bytes[off + 3];
}

pub export fn pairA() u32 {
    return rd(&pair.a);
}
pub export fn uPairB() u32 {
    return rd(&pair.b);
}
pub export fn pairsFirst() u32 {
    return rd(&pairs[0].b);
}
pub export fn pairsLast() u32 {
    return rd(&pairs[2].b);
}
pub export fn uPairsWhole() u32 {
    return rd(&pairs[1].a);
}
pub export fn uPairsLastA() u32 {
    return rd(&pairs[2].a);
}
pub export fn maybeA() u32 {
    return if (maybe) |*p| p.a else 99;
}
pub export fn uMaybeB() u32 {
    return if (maybe) |*p| p.b else 99;
}
pub export fn maybeWordSet() u32 {
    return if (maybeWord) |*p| (if (@intFromPtr(p) == @intFromPtr(&maybeWord)) 1 else 0) else 99;
}
pub export fn uMaybeWord() u32 {
    return if (maybeWord) |*p| p.* else 99;
}
pub export fn resultB() u32 {
    return if (result) |*p| p.b else |_| 99;
}
pub export fn uResultA() u32 {
    return if (result) |*p| p.a else |_| 99;
}
pub export fn resultBytes() u32 {
    const bytes: *const [@sizeOf(Error!Pair)]u8 = @ptrCast(&result);
    return @as(u32, bytes[4]) + bytes[8] + bytes[9];
}
pub export fn uResultBytes() u32 {
    return sum4(&result, 0);
}
pub export fn uResultByte() u32 {
    return if (resultByte) |*p| p.* else |_| 99;
}
pub export fn choiceA() u32 {
    return switch (choice) {
        .p => |*p| p.a,
        else => 99,
    };
}
pub export fn uChoiceB() u32 {
    return switch (choice) {
        .p => |*p| p.b,
        else => 99,
    };
}
pub export fn choiceBytes() u32 {
    return sum4(&choice, 0);
}
pub export fn uChoiceBytes() u32 {
    return sum4(&choice, 4);
}
pub export fn choiceWordTag() u32 {
    return switch (choiceWord) {
        .x => 1,
        else => 99,
    };
}
pub export fn uChoiceWord() u32 {
    return switch (choiceWord) {
        .x => |*x| x.*,
        else => 99,
    };
}
pub export fn bareA() u32 {
    return rd(&bare.p.a);
}
pub export fn uBareB() u32 {
    return rd(&bare.p.b);
}
pub export fn bareBytes() u32 {
    return sum4(&bare, 0);
}
pub export fn uBareBytes() u32 {
    return sum4(&bare, 4);
}
pub export fn rawA() u32 {
    return rd(&raw.s.a);
}
pub export fn rawLow() u32 {
    return rd(&raw.y[0]);
}
pub export fn uRawB() u32 {
    return rd(&raw.s.b);
}
pub export fn uRawWhole() u32 {
    return rd(&raw.x);
}
pub export fn bitsA() u32 {
    return rd(&bits.a);
}
pub export fn bitsC() u32 {
    return rd(&bits.c);
}
pub export fn uBitsB() u32 {
    return rd(&bits.b);
}
pub export fn nestedLow() u32 {
    return rd(&nested.x.l);
}
pub export fn uNestedHigh() u32 {
    return rd(&nested.x.h);
}
pub export fn uNestedY() u32 {
    return rd(&nested.y.l);
}
pub export fn uRawBits() u32 {
    return rd(&rawBits.n.l);
}
pub export fn wordsLane() u32 {
    return rd(&words[2]);
}
pub export fn uWordsLane() u32 {
    return rd(&words[1]);
}
pub export fn lanesFirst() u32 {
    return rd(&lanes[0]);
}
pub export fn lanesLast() u32 {
    return rd(&lanes[2]);
}
pub export fn uLanesMid() u32 {
    return rd(&lanes[1]);
}
pub export fn uWordsWhole() u32 {
    return @reduce(.Add, words);
}
pub export fn tupleFirst() u32 {
    return rd(&tuple[0]);
}
pub export fn uTupleSecond() u32 {
    return rd(&tuple[1]);
}
pub export fn sliceLen() u32 {
    return lenOf(&slice);
}
pub export fn uSlice() u32 {
    return if (@intFromPtr(slice.ptr) & 1 == 0) 1 else 0;
}
pub export fn taggedN() u32 {
    return rd(&tagged.n);
}
pub export fn uTaggedLen() u32 {
    return lenOf(&tagged.name);
}
pub export fn textEnds() u32 {
    return rd(&text[0]) + rd(&text[2]);
}
pub export fn uTextMid() u32 {
    return rd(&text[1]);
}
pub export fn scalarsO() u32 {
    const o = &scalars.o;
    return o.* orelse 99;
}
pub export fn uScalarB() u32 {
    return if (scalars.b) 1 else 0;
}
pub export fn uScalarC() u32 {
    return @intFromEnum(scalars.c);
}
pub export fn uScalarF() u32 {
    return if (scalars.f > 0) 1 else 0;
}
pub export fn uScalarE() u32 {
    return if (scalars.e == error.Low) 1 else 0;
}
fn deepChoice(k: usize) ?*Choice {
    if (deep.m) |*m| {
        if (m.r) |*r| return &r[k] else |_| return null;
    }
    return null;
}
pub export fn deepB() u32 {
    return deepChoice(0).?.p.b;
}
pub export fn deepK() u32 {
    return if (deep.m) |*m| m.k else 99;
}
pub export fn uDeepA() u32 {
    return deepChoice(0).?.p.a;
}
pub export fn uDeepTag() u32 {
    return switch (deepChoice(1).?.*) {
        .x => 1,
        .p => 2,
        .none => 3,
    };
}
pub export fn opsAdd() u32 {
    return ops.add(40);
}
pub export fn opsBase() u32 {
    return rd(&ops.base.a);
}
pub export fn opsExtra() u32 {
    const extra = &ops.extra;
    extra.*.?.* += 1;
    return counter;
}
pub export fn uOpsBase() u32 {
    return rd(&ops.base.b);
}
pub export fn uOpsSink() u32 {
    const sink = &ops.sink;
    return sink.*.*;
}
/// The program defines the part later.
pub export fn definedLater() u32 {
    pair.b = 23;
    ops.add = &addTwo;
    return ops.add(pair.b);
}

pub export fn storeMaybe() u32 {
    const value: ?Pair = .{ .a = 30, .b = undefined };
    maybe = value;
    return maybeA();
}
pub export fn uStoreMaybe() u32 {
    const value: ?Pair = .{ .a = undefined, .b = 1 };
    maybe = value;
    return maybeA();
}
pub export fn storeResult() u32 {
    const value: Error!Pair = .{ .a = undefined, .b = 31 };
    result = value;
    return resultB();
}
pub export fn uStoreResult() u32 {
    const value: Error!Pair = .{ .a = 1, .b = undefined };
    result = value;
    return resultB();
}
pub export fn storeResultBytes() u32 {
    const value: Error!Pair = .{ .a = 33, .b = undefined };
    result = value;
    return sum4(&result, 0);
}
pub export fn storeChoice() u32 {
    const value: Choice = .{ .p = .{ .a = 32, .b = undefined } };
    choice = value;
    return choiceA();
}
pub export fn uStoreChoice() u32 {
    const value: Choice = .{ .p = .{ .a = undefined, .b = 1 } };
    choice = value;
    return choiceA();
}
pub export fn storeChoiceBytes() u32 {
    const value: Choice = .{ .p = .{ .a = 32, .b = undefined } };
    choice = value;
    return choiceBytes();
}
pub export fn storeWords() u32 {
    const value: @Vector(4, u16) = .{ undefined, undefined, 34, undefined };
    words = value;
    return wordsLane();
}
pub export fn uStoreWords() u32 {
    const value: @Vector(4, u16) = .{ 1, 2, undefined, 3 };
    words = value;
    return wordsLane();
}
pub export fn storeBits() u32 {
    const value: Bits = .{ .a = 5, .b = undefined, .c = 6 };
    bits = value;
    return rd(&bits.a) + rd(&bits.c);
}
/// The same stores to a local.
pub export fn localMaybe() u32 {
    var m: ?Pair = .{ .a = 35, .b = undefined };
    if (m) |*p| p.a += 1;
    return if (m) |*p| p.a else 99;
}
pub export fn uLocalMaybe() u32 {
    var m: ?Pair = .{ .a = 35, .b = undefined };
    if (m) |*p| p.a += 1;
    return if (m) |*p| p.b else 99;
}
pub export fn localBits() u32 {
    var b: Bits = .{ .a = 5, .b = undefined, .c = 6 };
    const p = &b.a;
    p.* -= 1;
    return rd(p) + rd(&b.c);
}
