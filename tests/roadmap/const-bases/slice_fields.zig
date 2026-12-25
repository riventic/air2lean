//! Constant pointers to the `ptr` and `len` of slices in globals, on 32- and 64-bit targets: `len`
//! is one pointer after `ptr`. Until 2026-12-25 the exporter put it at byte 8 on every target, so
//! on wasm32 `itemLen` read the field after the slice (7, natively 3). Each root returns a value
//! or the byte offset of a slice field in its global; slice_native.zig prints the same rows.
const Item = struct { s: []const u8, n: usize };
const Pick = union(enum) { s: []const u8, n: u8 };
const Deep = struct { head: u64, inner: struct { mark: u16, items: [2]Item }, tail: u16 };
const Lists = struct { all: []const []const u8, n: usize };
const Pair = struct { []const u8, usize };
const Frozen = struct { maybe: ?Item, pick: Pick, ext: Ext };
const Ext = extern struct { a: u16, word: extern union { w: u32, b: [4]u8 } };

const text = "abcdef";
const names = [_][]const u8{ "xy", "z", "uvwxyz" };

var items: [2]Item = .{ .{ .s = "abc", .n = 7 }, .{ .s = "", .n = 9 } };
var deep: Deep = .{
    .head = 1,
    .inner = .{ .mark = 2, .items = .{ .{ .s = "de", .n = 11 }, .{ .s = "fghi", .n = 13 } } },
    .tail = 3,
};
var lists: Lists = .{ .all = &names, .n = 21 };
var pair: Pair = .{ "tuple", 23 };
var opt: ?[]const u8 = "opt";
const frozen: Frozen = .{
    .maybe = .{ .s = "ghij", .n = 15 },
    .pick = .{ .s = "pqrstu" },
    .ext = .{ .a = 1, .word = .{ .w = 0x04030201 } },
};

fn num(n: usize) u32 {
    return @intCast(n);
}
noinline fn lenAt(p: *const usize) usize {
    return p.*;
}
noinline fn setLenAt(p: *usize, n: usize) void {
    p.* = n;
}

// The slices as they start.
pub export fn itemLen() u32 {
    return num(items[0].s.len);
}
pub export fn itemFirst() u32 {
    return items[0].s.ptr[0];
}
pub export fn deepLen() u32 {
    return num(deep.inner.items[1].s.len);
}
pub export fn deepNext() u32 {
    return num(deep.inner.items[1].n);
}
pub export fn listsLen() u32 {
    return num(lists.all.len);
}
pub export fn listsItemLen() u32 {
    return num(lists.all[2].len);
}
pub export fn pairLen() u32 {
    return num(pair[0].len);
}
pub export fn optLen() u32 {
    return num(opt.?.len);
}

// Through the address of the length: in an array, nested, a slice of slices, a tuple, and in the
// payload of an optional and a union.
pub export fn itemLenPtr() u32 {
    return num(lenAt(&items[0].s.len));
}
pub export fn deepLenPtr() u32 {
    return num(lenAt(&deep.inner.items[1].s.len));
}
pub export fn listsLenPtr() u32 {
    return num(lenAt(&lists.all.len));
}
pub export fn pairLenPtr() u32 {
    return num(lenAt(&pair[0].len));
}
pub export fn maybeLenPtr() u32 {
    return num(lenAt(&frozen.maybe.?.s.len));
}
pub export fn pickLenPtr() u32 {
    return num(lenAt(&frozen.pick.s.len));
}

// The offsets, one pointer apart.
pub export fn itemPtrOffset() u32 {
    return num(@intFromPtr(&items[1].s.ptr) - @intFromPtr(&items));
}
pub export fn itemLenOffset() u32 {
    return num(@intFromPtr(&items[1].s.len) - @intFromPtr(&items));
}
pub export fn itemNextOffset() u32 {
    return num(@intFromPtr(&items[1].n) - @intFromPtr(&items));
}

// Written: the slice changes and its neighbours do not.
pub export fn setLen() u32 {
    items[0].s.len = 2;
    return num(items[0].s.len * 100 + items[0].n * 10 + items[1].s.len);
}
pub export fn setLenPtr() u32 {
    setLenAt(&deep.inner.items[0].s.len, 1);
    return num(deep.inner.items[0].s.len * 1000 + deep.inner.items[0].n * 10 + deep.inner.items[1].s.len);
}
pub export fn setPtr() u32 {
    items[0].s.ptr = text[3..];
    return @as(u32, items[0].s[1]) * 10 + num(items[0].s.len);
}
pub export fn setListsLen() u32 {
    lists.all.len = 1;
    return num(lists.all.len * 100 + lists.n);
}
pub export fn setOptLen() u32 {
    opt.?.len = 1;
    return num(opt.?.len);
}
pub export fn extByte() u32 {
    return @as(*const volatile u8, &frozen.ext.word.b[1]).*;
}
