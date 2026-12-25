//! A request-scoped session (M01), the usual use of an arena: every request copies its fields into the
//! session's scope, answers from the copies and leaves them there; the scope is reset after each request,
//! whether it succeeded or ran out of memory, and deinitialized at the end.
//!
//! `serve` knows no allocator: its scope is an allocator with a reset and a deinit function
//! (`Session/Spec.lean` proves it once for every allocator with a reset ledger). `heap_ArenaAllocator.zig` is
//! the patched arena (`upstream/arena-fix.patch`), a local module as in `native_edge.zig`.
const std = @import("std");
const Allocator = std.mem.Allocator;
const FixedBufferAllocator = std.heap.FixedBufferAllocator;
const ArenaAllocator = @import("heap_ArenaAllocator.zig");

/// A field of a request, as the parser linked them.
pub const Field = struct { next: ?*const Field, bytes: []const u8 };

/// A request of the session. `reply` is the checksum of its fields, `null` when the scope ran out of memory.
pub const Request = struct { next: ?*Request, fields: ?*const Field, reply: ?u64 };

/// An allocator whose blocks all end at once.
pub const Scope = struct {
    allocator: Allocator,
    reset: *const fn (*anyopaque) void,
    deinit: *const fn (*anyopaque) void,
};

const Copy = struct { next: ?*Copy, bytes: []u8 };

/// Copies of all fields, the last one first. On an error the copies made so far stay in the scope.
fn copyAll(a: Allocator, fields: ?*const Field) error{OutOfMemory}!?*Copy {
    var copies: ?*Copy = null;
    var it = fields;
    while (it) |field| : (it = field.next) {
        const copy = try a.create(Copy);
        const bytes = try a.dupe(u8, field.bytes);
        copy.* = .{ .next = copies, .bytes = bytes };
        copies = copy;
    }
    return copies;
}

fn sumBytes(bytes: []const u8) u64 {
    var sum: u64 = 0;
    for (bytes) |b| sum +%= b;
    return sum;
}

fn checksum(copies: ?*const Copy) u64 {
    var sum: u64 = 0;
    var it = copies;
    while (it) |copy| : (it = copy.next) sum +%= sumBytes(copy.bytes);
    return sum;
}

fn answer(a: Allocator, fields: ?*const Field) error{OutOfMemory}!u64 {
    return checksum(try copyAll(a, fields));
}

/// Answers every request; each one has the whole scope for itself.
pub fn serve(scope: Scope, requests: ?*Request) void {
    var it = requests;
    while (it) |request| : (it = request.next) {
        request.reply = answer(scope.allocator, request.fields) catch null;
        scope.reset(scope.allocator.ptr);
    }
    scope.deinit(scope.allocator.ptr);
}

fn arenaReset(ctx: *anyopaque) void {
    const arena: *ArenaAllocator = @ptrCast(@alignCast(ctx));
    _ = arena.reset(.free_all);
}

fn arenaDeinit(ctx: *anyopaque) void {
    const arena: *ArenaAllocator = @ptrCast(@alignCast(ctx));
    arena.deinit();
}

fn fixedReset(ctx: *anyopaque) void {
    const fixed: *FixedBufferAllocator = @ptrCast(@alignCast(ctx));
    fixed.reset();
}

/// A fixed buffer has nothing to give back.
fn fixedDeinit(ctx: *anyopaque) void {
    _ = ctx;
}

pub fn arenaScope(arena: *ArenaAllocator) Scope {
    return .{ .allocator = arena.allocator(), .reset = &arenaReset, .deinit = &arenaDeinit };
}

pub fn fixedScope(fixed: *FixedBufferAllocator) Scope {
    return .{ .allocator = fixed.allocator(), .reset = &fixedReset, .deinit = &fixedDeinit };
}

/// Two requests (the bytes `v`, `v + 1` in two fields; `v + 2` in one) and the encoding of their replies.
fn twoRequests(scope: Scope, v: u8) u64 {
    var text = [3]u8{ v, v +% 1, v +% 2 };
    var second: Field = .{ .next = null, .bytes = text[1..2] };
    var first: Field = .{ .next = &second, .bytes = text[0..1] };
    var third: Field = .{ .next = null, .bytes = text[2..3] };
    var last: Request = .{ .next = null, .fields = &third, .reply = null };
    var head: Request = .{ .next = &last, .fields = &first, .reply = null };
    serve(scope, &head);
    return (head.reply orelse 0xffff) | (last.reply orelse 0xffff) << 16;
}

var session_buffer: [1024]u8 = undefined;
var session_log: [16]u8 = undefined;
/// The program's arena and the memory it takes its nodes from.
var session_fixed: FixedBufferAllocator = .init(&session_buffer);
var session_arena: ArenaAllocator = .init(session_fixed.allocator());

/// The session over an arena over the first `cap` bytes of a buffer. A block of another allocator, made
/// before the session, holds `v` until after it.
pub export fn arena_session(v: u8, cap: usize) u64 {
    var log = FixedBufferAllocator.init(&session_log);
    const kept = log.allocator().create(u64) catch return 0;
    kept.* = v;
    session_fixed = .init(session_buffer[0..@min(cap, session_buffer.len)]);
    session_arena = .init(session_fixed.allocator());
    const replies = twoRequests(arenaScope(&session_arena), v);
    const result = replies | kept.* << 32;
    log.allocator().destroy(kept);
    return result;
}

/// The same session over the fixed buffer itself.
pub export fn arena_session_fixed(v: u8, cap: usize) u64 {
    var fixed = FixedBufferAllocator.init(session_buffer[0..@min(cap, session_buffer.len)]);
    return twoRequests(fixedScope(&fixed), v);
}

/// Wrong: reads a block after the reset that ended it.
pub export fn arena_stale(v: u8) u8 {
    var arena = ArenaAllocator.init(std.heap.page_allocator);
    const p = arena.allocator().create(u8) catch return 0;
    p.* = v;
    arenaReset(&arena);
    return p.*;
}

/// Wrong: gives a block of the arena to another allocator.
pub export fn arena_cross_free(v: u8) u8 {
    var log = FixedBufferAllocator.init(&session_log);
    var arena = ArenaAllocator.init(std.heap.page_allocator);
    const p = arena.allocator().create(u8) catch return 0;
    p.* = v;
    log.allocator().destroy(p);
    return v;
}

/// Wrong unless `close`: the arena's pages outlive the session.
pub export fn arena_close(v: u8, close: bool) u8 {
    var arena = ArenaAllocator.init(std.heap.page_allocator);
    const p = arena.allocator().create(u8) catch return 0;
    p.* = v;
    const r = p.*;
    if (close) arenaDeinit(&arena);
    return r;
}
