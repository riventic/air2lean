//! Structs as values and in memory in certificates (V01, V02, docs/air-semantics.md §Structs).
//! `tests/roadmap/air-semantics/test_lean.py` checks which of them have a certificate and that the
//! certificate checks.

pub const Point = struct { x: i32, y: i32 };
/// The fields of `Point` with another meaning: a certificate must not take one struct for the other.
pub const Range = struct { lo: i32, hi: i32 };
pub const Segment = struct { from: Point, to: Point, open: bool };
pub const Path = struct { first: Segment, id: u16 };
pub const Unit = struct { value: u64 };
pub const Color = enum(u8) { red, green = 4, blue };
pub const Mode = enum(u8) { off, on, _ };
/// Each kind of field.
pub const Record = struct {
    small: u7,
    signed: i16,
    flag: bool,
    color: Color,
    mode: Mode,
    cell: *u32,
    items: []const u8,
    count: ?u32,
    next: ?*u32,
    none: void,
    at: Point,
};
/// No pointer, so a slice of them has a view.
pub const Item = struct { key: u16, weight: ?u8, on: bool };
pub const Bits = packed struct(u8) { lo: u4, hi: u4 };
pub const Fail = error{ Low, High };
pub const Outcome = struct { failure: Fail, at: u32 };
pub const Extern = extern struct { tag: u8, value: u32 };

/// A field, wrapping.
pub fn width(r: Range) i32 {
    return r.hi -% r.lo;
}

/// A struct argument, returned.
pub fn same(p: Point) Point {
    return p;
}

/// One of two.
pub fn pick(a: Point, b: Point, second: bool) Point {
    return if (second) b else a;
}

/// A struct made of values, as an argument: `aggregate_init`.
pub fn between(p: Point) i32 {
    return width(.{ .lo = p.x, .hi = p.y });
}

/// The fields of a struct in a struct.
pub fn reach(s: Segment) i32 {
    if (s.open) return 0;
    return s.to.x -% s.from.x;
}

/// A struct in a struct made of values.
pub fn closed(p: Point, q: Point) i32 {
    return reach(.{ .from = p, .to = q, .open = false });
}

/// A struct in a struct in a struct, deeper than `Sem.argsOk` checks: no certificate.
pub fn pathId(p: Path) u32 {
    return if (p.first.open) 0 else p.id;
}

/// One field.
pub fn unwrap(u: Unit) u64 {
    return u.value;
}
pub fn rewrap(v: u64) u64 {
    return unwrap(.{ .value = v +% 1 });
}

/// Each kind of field, read.
pub fn score(r: Record) u32 {
    if (!r.flag) return r.small;
    if (r.at.x == r.signed) return 7;
    const n: u32 = if (r.count) |c| c else 0;
    return n +% @as(u32, @intCast(r.items.len & 0xff));
}

/// An enum field, an open one, and an optional pointer.
pub fn colorOf(r: Record) Color {
    return r.color;
}
pub fn modeOf(r: Record) Mode {
    return r.mode;
}
pub fn cellOf(r: Record) *u32 {
    return r.cell;
}

/// A constant struct as an argument.
pub fn origin() i32 {
    return width(.{ .lo = 2, .hi = 9 });
}

/// A struct with an optional payload from a call that may fail.
pub fn checked(p: Point) error{Empty}!Point {
    if (p.x == p.y) return error.Empty;
    return p;
}
pub fn checkedWidth(p: Point) error{Empty}!i32 {
    const q = try checked(p);
    return q.x -% q.y;
}

/// A struct local whose address nothing takes.
pub fn alternate(p: Point, q: Point, n: u32) Point {
    var turn = p;
    var i: u32 = 0;
    while (i < n) : (i += 1) {
        turn = if (i & 1 == 0) q else p;
    }
    return turn;
}

/// The address of a field of a struct local (`best.x`): no certificate.
pub fn greater(p: Point, q: Point) Point {
    var best = p;
    if (q.x > best.x) best = q;
    return best;
}

/// A load and a store of a struct, with each kind of field.
pub fn copy(to: *Record, from: *const Record) void {
    to.* = from.*;
}

/// A struct in memory from a value.
pub fn put(to: *Segment, p: Point) void {
    to.from = p;
}

/// A load through a pointer, then a field.
pub fn widthAt(r: *const Range) i32 {
    const v = r.*;
    return width(v);
}

/// An item of a pointer to many.
pub fn itemAt(items: [*]const Point, i: usize) i32 {
    return items[i].x;
}

/// An `extern` struct, with padding.
pub fn copyExtern(to: *Extern, from: *const Extern) void {
    to.* = from.*;
}

/// Items of a slice, in a function without memory.
pub fn total(items: []const Item) u64 {
    var sum: u64 = 0;
    for (items) |item| {
        if (item.on) sum +%= item.key;
    }
    return sum;
}
pub fn totalTwice(items: []const Item) u64 {
    return total(items) *% 2;
}

/// A struct, or none, from a slice of them.
pub fn find(items: []const Item, key: u16) ?Item {
    for (items) |item| {
        if (item.key == key) return item;
    }
    return null;
}

/// A constant struct in memory.
const start: Range = .{ .lo = 1, .hi = -1 };
pub fn reset(to: *Range) void {
    to.* = start;
}

/// A `packed` struct: no certificate.
pub fn low(b: Bits) u4 {
    return b.lo;
}

/// An error of a declared set in a struct: no certificate.
pub fn where(o: Outcome) u32 {
    return o.at;
}

/// A result made in the result's own storage, field by field (`ret_ptr`): no certificate.
pub fn swapped(p: Point) Point {
    return .{ .x = p.y, .y = p.x };
}

comptime {
    _ = &width;
    _ = &same;
    _ = &pick;
    _ = &between;
    _ = &reach;
    _ = &closed;
    _ = &pathId;
    _ = &unwrap;
    _ = &rewrap;
    _ = &score;
    _ = &colorOf;
    _ = &modeOf;
    _ = &cellOf;
    _ = &origin;
    _ = &checked;
    _ = &checkedWidth;
    _ = &alternate;
    _ = &greater;
    _ = &copy;
    _ = &put;
    _ = &widthAt;
    _ = &itemAt;
    _ = &copyExtern;
    _ = &total;
    _ = &totalTwice;
    _ = &find;
    _ = &reset;
    _ = &low;
    _ = &where;
    _ = &swapped;
}
