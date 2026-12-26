//! Tagged unions, optionals and enum operations as values in certificates (V02,
//! docs/air-semantics.md §Tagged unions). `tests/roadmap/air-semantics/test_lean.py` checks which of them
//! have a certificate and that the certificate checks.

pub const Point = struct { x: i32, y: i32 };
pub const Color = enum(u8) { red, green = 4, blue };
pub const Mode = enum(u8) { off, on, _ };
/// Each kind of payload.
pub const Any = union(enum) {
    small: u7,
    signed: i16,
    flag: bool,
    ratio: f32,
    color: Color,
    cell: *u32,
    items: []const u8,
    count: ?u32,
    at: Point,
    none,
};
/// The fields of `Any` that `Side` shares have another meaning: a certificate must not take one
/// union for the other.
pub const Side = union(enum) { left: u32, right: u32 };
/// Tags that are not the fields' positions.
pub const Level = enum(i8) { low = -3, high = 9 };
pub const Tagged = union(Level) { low: u8, high: u64 };
pub const Single = union(enum) { only: u64 };
pub const Unit = union(enum) { yes, no };
/// A union in a struct, a struct in a union, a union in a union.
pub const Holder = struct { id: u16, side: Side };
pub const Outer = union(enum) { side: Side, id: u16 };
/// A bare union: its tag is a safety tag.
pub const Bare = union { word: u32, half: u16 };
pub const Bits = union(enum) { low: packed struct(u8) { lo: u4, hi: u4 }, none };
pub const Fail = error{ Low, High };

/// A union argument, returned.
pub fn same(s: Side) Side {
    return s;
}

/// Each kind of payload, by a switch.
pub fn score(a: Any) u32 {
    return switch (a) {
        .small => |v| v,
        .signed => |v| if (v < 0) 1 else 2,
        .flag => |v| @intFromBool(v),
        .ratio => |v| if (v > 1.5) 3 else 4,
        .color => |c| @intFromEnum(c),
        .cell => 5,
        .items => |s| @intCast(s.len & 0xff),
        .count => |n| n orelse 6,
        .at => |p| @bitCast(p.x -% p.y),
        .none => 0,
    };
}

/// Several fields in one prong, and `else`.
pub fn coarse(a: Any) u8 {
    return switch (a) {
        .small, .signed => 1,
        .none => 0,
        else => 2,
    };
}

/// A checked field access.
pub fn leftOf(s: Side) u32 {
    return s.left;
}

/// A test of the tag.
pub fn isLeft(s: Side) bool {
    return s == .left;
}
pub fn isHigh(t: Tagged) bool {
    return t == .high;
}
pub fn levelOf(t: Tagged) Level {
    return t;
}

/// A union with one field, and one without payloads.
pub fn unwrap(s: Single) u64 {
    return s.only;
}
pub fn yes(u: Unit) bool {
    return u == .yes;
}

/// A union made of a value (`union_init`), and passed on.
pub fn leftSum(v: u32) u32 {
    return leftOf(.{ .left = v +% 1 });
}
pub fn swapArgs(s: Side) bool {
    return isLeft(s) or yes(.no);
}

/// One of two.
pub fn pick(a: Side, b: Side, second: bool) Side {
    return if (second) b else a;
}

/// A union in a struct, in an optional and in a union.
pub fn heldLeft(h: Holder) bool {
    return h.side == .left;
}
pub fn heldValue(h: Holder) u32 {
    return h.side.left;
}
pub fn orSide(s: ?Side, other: Side) Side {
    return s orelse other;
}
pub fn innerId(o: Outer) u32 {
    return switch (o) {
        .side => |s| switch (s) {
            .left => |v| v,
            .right => 0,
        },
        .id => |i| i,
    };
}

/// A bare union.
pub fn halfOf(b: Bare) u16 {
    return b.half;
}

/// A union with an optional result, and with an error.
pub fn onlyRight(s: Side) ?u32 {
    return switch (s) {
        .left => null,
        .right => |v| v,
    };
}
pub fn needRight(s: Side) Fail!u32 {
    return switch (s) {
        .left => error.Low,
        .right => |v| v,
    };
}
pub fn needTwice(s: Side) Fail!u32 {
    const v = try needRight(s);
    return v +% v;
}

/// A `try`, then a switch on an enum.
pub fn tryColor(s: Side, c: Color) Fail!u32 {
    const v = try needRight(s);
    return switch (c) {
        .red => v,
        .green => v +% 1,
        .blue => 7,
    };
}

/// Optionals: a parameter of each payload, compared and unwrapped.
pub fn orZero(v: ?u32) u32 {
    return v orelse 0;
}
pub fn force(v: ?i64) i64 {
    return v.?;
}
pub fn pointOr(p: ?Point, q: Point) Point {
    return p orelse q;
}
pub fn colorOr(c: ?Color) Color {
    return c orelse .blue;
}
pub fn flagSet(f: ?bool) bool {
    return f == true;
}
/// An error union as a parameter, and one of a declared set: no certificate for that.
pub fn orOne(v: anyerror!u32) u32 {
    return v catch 1;
}
pub fn orHigh(v: Fail!u32) u32 {
    return v catch 1;
}

/// An optional in memory.
pub fn putMaybe(to: *?u32, v: ?u32) void {
    to.* = v;
}
pub fn takeMaybe(from: *const ?u32) ?u32 {
    return from.*;
}

/// Enum operations.
pub fn nextColor(c: Color) Color {
    return switch (c) {
        .red => .green,
        .green => .blue,
        .blue => .red,
    };
}
pub fn colorAt(v: u8) Color {
    return @enumFromInt(v);
}
pub fn modeAt(v: u8) Mode {
    return @enumFromInt(v);
}
pub fn levelAt(v: i8) Level {
    return @enumFromInt(v);
}
pub fn codeOf(l: Level) i32 {
    return @intFromEnum(l);
}
pub fn sameColor(a: Color, b: Color) bool {
    return a == b;
}
pub fn notOn(m: Mode) bool {
    return m != .on;
}
pub fn cycle(c: Color, n: u32) Color {
    var at = c;
    var i: u32 = 0;
    while (i < n) : (i += 1) at = nextColor(at);
    return at;
}

/// A union local that a loop changes: no certificate.
pub fn toggled(s: Side, n: u32) Side {
    var at = s;
    var i: u32 = 0;
    while (i < n) : (i += 1) at = pick(s, at, i & 1 == 0);
    return at;
}
/// A result made in the result's own storage: no certificate.
pub fn turned(s: Side) Side {
    return switch (s) {
        .left => |v| .{ .right = v },
        .right => |v| .{ .left = v },
    };
}
/// A union in memory: no certificate.
pub fn load(s: *const Side) Side {
    return s.*;
}
/// Items that are unions: no certificate.
pub fn lefts(items: []const Side) u32 {
    var n: u32 = 0;
    for (items) |s| {
        if (s == .left) n +%= 1;
    }
    return n;
}
/// A payload without values here: no certificate.
pub fn lowBits(b: Bits) u4 {
    return switch (b) {
        .low => |v| v.lo,
        .none => 0,
    };
}

comptime {
    _ = &same;
    _ = &score;
    _ = &coarse;
    _ = &leftOf;
    _ = &isLeft;
    _ = &isHigh;
    _ = &levelOf;
    _ = &unwrap;
    _ = &yes;
    _ = &leftSum;
    _ = &swapArgs;
    _ = &pick;
    _ = &heldLeft;
    _ = &heldValue;
    _ = &orSide;
    _ = &innerId;
    _ = &halfOf;
    _ = &onlyRight;
    _ = &needRight;
    _ = &needTwice;
    _ = &tryColor;
    _ = &orZero;
    _ = &force;
    _ = &pointOr;
    _ = &colorOr;
    _ = &flagSet;
    _ = &orOne;
    _ = &orHigh;
    _ = &putMaybe;
    _ = &takeMaybe;
    _ = &nextColor;
    _ = &colorAt;
    _ = &modeAt;
    _ = &levelAt;
    _ = &codeOf;
    _ = &sameColor;
    _ = &notOn;
    _ = &cycle;
    _ = &toggled;
    _ = &turned;
    _ = &load;
    _ = &lefts;
    _ = &lowBits;
}
