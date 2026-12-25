//! Pointers into globals that hold errors: they are stored in other globals, passed, returned,
//! erased and recovered like any other pointer (the shape of `std.Io` over a global
//! `Io.Threaded`). Every typed view reads an error as that error or as `.unspecified`: a `u` root
//! reads the bytes of an error as an integer, whose native value is the compilation's code.
const Error = error{ Low, High };
const State = struct { last: ?Error = null, status: Error!u32, count: u32, bytes: [4]u8 };
const VTable = struct { bump: *const fn (*anyopaque) u32, failed: *const fn (*anyopaque) bool };
const Iface = struct { ptr: *anyopaque, vtable: *const VTable };

var state: State = .{ .last = error.Low, .status = error.High, .count = 60, .bytes = .{ 1, 2, 3, 4 } };
/// The error-free view of a global that holds errors.
const count_ptr: *u32 = &state.count;
const bytes: []u8 = &state.bytes;
const many: [*]u8 = &state.bytes;
const tail: []u8 = state.bytes[2..];
/// The global itself, by address, in a global and behind an opaque pointer.
var current: *State = &state;
const iface: Iface = .{ .ptr = &state, .vtable = &.{ .bump = &bump, .failed = &failed } };
var plain: Error!u32 = error.High;
var fine: Error!u32 = 61;
const plain_bytes: *const [8]u8 = @ptrCast(&plain);
const fine_bytes: *const [8]u8 = @ptrCast(&fine);
/// One of several states, picked at run time.
var states: [2]State = .{
    .{ .status = 62, .count = 63, .bytes = undefined },
    .{ .last = error.High, .status = error.Low, .count = undefined, .bytes = .{ 5, 6, 7, 8 } },
};

fn bump(p: *anyopaque) u32 {
    const s: *State = @ptrCast(@alignCast(p));
    s.count += 1;
    return s.count;
}
fn failed(p: *anyopaque) bool {
    const s: *State = @ptrCast(@alignCast(p));
    return if (s.status) |_| false else |e| e == error.High;
}
noinline fn add(p: *u32, n: u32) u32 {
    p.* += n;
    return p.*;
}
noinline fn addressOf() *State {
    return &state;
}
noinline fn sum(xs: []const u8) u32 {
    var total: u32 = 0;
    for (xs) |x| total += x;
    return total;
}
noinline fn low(p: *const ?Error) bool {
    return if (p.*) |e| e == error.Low else false;
}
noinline fn pick(k: usize) *State {
    return &states[k];
}

pub export fn passCount() u32 {
    return add(&state.count, 1);
}
pub export fn passConstant() u32 {
    return add(count_ptr, 2);
}
pub export fn returned() u32 {
    return addressOf().count;
}
pub export fn throughGlobal() u32 {
    current.count = 64;
    return state.count;
}
pub export fn uPickCount() u32 {
    return add(&pick(1).count, 0);
}
pub export fn swapped() u32 {
    current = &states[1];
    current.count = 65;
    return add(&states[1].count, 0);
}
pub export fn throughInterface() u32 {
    return iface.vtable.bump(iface.ptr);
}
pub export fn interfaceError() u32 {
    return if (iface.vtable.failed(iface.ptr)) 1 else 0;
}
pub export fn passError() u32 {
    return if (low(&state.last)) 1 else 0;
}
pub export fn errorCleared() u32 {
    current.last = null;
    return if (low(&state.last)) 1 else 0;
}
pub export fn sumSlice() u32 {
    return sum(bytes) + sum(tail);
}
pub export fn manyItem() u32 {
    return many[3];
}
pub export fn pickCount() u32 {
    return pick(0).count + (pick(0).status catch 99);
}
pub export fn pickError() u32 {
    return if (low(&pick(1).last)) 1 else 0;
}
pub export fn finePayload() u32 {
    return fine_bytes[0];
}
pub export fn fineCode() u32 {
    return @as(u32, fine_bytes[4]) + fine_bytes[5];
}
pub export fn uPlainCode() u32 {
    return plain_bytes[4];
}
pub export fn uPickBytes() u32 {
    return sum(&pick(0).bytes);
}
