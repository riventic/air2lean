//! The native values of the atomic arms of the AIR interpreter: one line `<check> <value>` per check
//! of `SemArms.lean`'s `atomicChecks` that a run on one thread shows (test_native_atomics.py).
const std = @import("std");

const K = packed struct { a: u8 };
const H = packed struct { a: u8, b: u8 };
const L = enum(u8) { red, yellow, green };

fn text(buf: []u8, v: anytype) []const u8 {
    return switch (@typeInfo(@TypeOf(v))) {
        .int => std.fmt.bufPrint(buf, "{d}", .{v}) catch unreachable,
        .bool => text(buf, @as(u8, @intFromBool(v))),
        .@"enum" => text(buf, @intFromEnum(v)),
        .@"struct" => text(buf, v.a),
        .optional => if (v) |x| blk: {
            var inner: [32]u8 = undefined;
            break :blk std.fmt.bufPrint(buf, "some {s}", .{text(&inner, x)}) catch unreachable;
        } else "null",
        else => @compileError("no rendering"),
    };
}

fn row(comptime name: []const u8, v: anytype) void {
    var buf: [48]u8 = undefined;
    std.debug.print(name ++ " {s}\n", .{text(&buf, v)});
}

/// Byte `k` of the cell at `p`.
fn byte(p: anytype, k: usize) u8 {
    return @as([*]const u8, @ptrCast(p))[k];
}

/// The two rows of `rmwRow`: the old value and the byte in the cell.
fn rmw(comptime T: type, comptime label: []const u8, comptime op: std.builtin.AtomicRmwOp, a: T, b: T) void {
    var cell: T = a;
    row("atomic.rmw." ++ label ++ ".old", @atomicRmw(T, &cell, op, b, .seq_cst));
    row("atomic.rmw." ++ label, byte(&cell, 0));
}

pub fn main() void {
    var word: u32 align(4) = 0;
    @as(*[4]u8, @ptrCast(&word)).* = .{ 1, 2, 3, 4 };
    row("atomic.load", @atomicLoad(u32, &word, .seq_cst));
    row("atomic.load.unordered", @atomicLoad(u32, &word, .unordered));
    @atomicStore(u32, &word, 0x04030201, .seq_cst);
    row("atomic.store", byte(&word, 0));
    word = 0;
    @atomicStore(u32, &word, 0x04030201, .unordered);
    row("atomic.store.unordered", byte(&word, 1));
    var signed: i7 = -1;
    row("atomic.load.signed", @atomicLoad(i7, &signed, .seq_cst));
    var padded: u7 = 5;
    row("atomic.padded.rmw", @atomicRmw(u7, &padded, .Add, 1, .seq_cst));

    var flag: bool = true;
    row("atomic.load.bool", @atomicLoad(bool, &flag, .seq_cst));
    row("atomic.cas.bool", @cmpxchgStrong(bool, &flag, false, true, .seq_cst, .seq_cst));
    row("atomic.xchg.bool", @atomicRmw(bool, &flag, .Xchg, false, .seq_cst));
    @atomicStore(bool, &flag, true, .seq_cst);
    row("atomic.store.bool", @atomicLoad(bool, &flag, .seq_cst));
    var tag: L = .green;
    row("atomic.load.enum", @atomicLoad(L, &tag, .seq_cst));
    _ = @atomicRmw(L, &tag, .Xchg, .yellow, .seq_cst);
    row("atomic.xchg.enum", byte(&tag, 0));
    var pack: K = .{ .a = 7 };
    row("atomic.load.packed", @atomicLoad(K, &pack, .seq_cst));
    row("atomic.load.packed.unordered", @atomicLoad(K, &pack, .unordered));
    _ = @atomicRmw(K, &pack, .Add, .{ .a = 3 }, .seq_cst);
    row("atomic.add.packed", byte(&pack, 0));
    pack = .{ .a = 200 };
    var half: H = .{ .a = 0, .b = 0 };
    @atomicStore(H, &half, .{ .a = 3, .b = 4 }, .seq_cst);
    row("atomic.store.packed", byte(&half, 0));
    half = .{ .a = 0, .b = 0 };
    @atomicStore(H, &half, .{ .a = 3, .b = 4 }, .unordered);
    row("atomic.store.packed.unordered", byte(&half, 0));
    _ = @atomicRmw(K, &pack, .Max, .{ .a = 3 }, .seq_cst);
    row("atomic.max.packed", byte(&pack, 0));

    var cell: u8 = 5;
    row("atomic.cas.hit", @cmpxchgStrong(u8, &cell, 5, 9, .seq_cst, .seq_cst));
    row("atomic.cas.hit.cell", byte(&cell, 0));
    cell = 6;
    row("atomic.cas.miss", @cmpxchgStrong(u8, &cell, 5, 9, .seq_cst, .seq_cst));
    row("atomic.cas.miss.cell", byte(&cell, 0));
    // A weak exchange may fail with the expected value: until it does not.
    cell = 5;
    while (@cmpxchgWeak(u8, &cell, 5, 9, .seq_cst, .seq_cst)) |old| std.debug.assert(old == 5);
    row("atomic.cas.weak.hit", @as(?u8, null));

    var bytes = [2]u8{ 10, 20 };
    const first: *u8 = &bytes[0];
    const second: *u8 = &bytes[1];
    var ptr: *u8 = first;
    row("atomic.ptr.load", @atomicLoad(*u8, &ptr, .seq_cst).*);
    row("atomic.ptr.load.unordered", @atomicLoad(*u8, &ptr, .unordered).*);
    row("atomic.ptr.cas.hit", @cmpxchgStrong(*u8, &ptr, first, first, .seq_cst, .seq_cst) == null);
    ptr = second;
    row("atomic.ptr.cas.miss", @cmpxchgStrong(*u8, &ptr, first, first, .seq_cst, .seq_cst).?.*);
    row("atomic.ptr.xchg", @atomicRmw(*u8, &ptr, .Xchg, first, .seq_cst).*);
    ptr = second;
    @atomicStore(*u8, &ptr, first, .seq_cst);
    row("atomic.ptr.store", ptr.*);
    var opt: ?*u8 = first;
    row("atomic.optptr.load", @atomicLoad(?*u8, &opt, .seq_cst).?.*);
    row("atomic.optptr.cas.miss", @cmpxchgStrong(?*u8, &opt, null, null, .seq_cst, .seq_cst) == null);
    row("atomic.optptr.xchg", @atomicRmw(?*u8, &opt, .Xchg, null, .seq_cst).?.*);
    row("atomic.optptr.load.null", @atomicLoad(?*u8, &opt, .seq_cst) == null);
    row("atomic.optptr.cas.hit", @cmpxchgStrong(?*u8, &opt, null, null, .seq_cst, .seq_cst) == null);
    opt = first;
    @atomicStore(?*u8, &opt, null, .seq_cst);
    row("atomic.optptr.store.null", opt == null);

    rmw(u8, "xchg", .Xchg, 12, 10);
    rmw(u8, "add", .Add, 250, 10);
    rmw(u8, "sub", .Sub, 12, 13);
    rmw(u8, "and", .And, 12, 10);
    rmw(u8, "nand", .Nand, 12, 10);
    rmw(u8, "or", .Or, 12, 10);
    rmw(u8, "xor", .Xor, 12, 10);
    rmw(u8, "max", .Max, 200, 3);
    rmw(u8, "min", .Min, 200, 3);
    rmw(i8, "max.signed", .Max, -56, 3);
    rmw(i8, "min.signed", .Min, -56, 3);
}
