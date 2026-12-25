const std = @import("std");
const Allocator = std.mem.Allocator;
const Alignment = std.mem.Alignment;

/// A program's own allocator: it passes every request on to a child allocator and keeps the bytes that
/// are out within a budget. `used` counts the bytes of the grants that are out. A request that
/// would take it above `limit` is refused, and what comes back is counted off again.
pub const Budget = struct {
    child: Allocator,
    limit: usize,
    used: usize,

    pub fn init(child: Allocator, limit: usize) Budget {
        return .{ .child = child, .limit = limit, .used = 0 };
    }

    pub fn allocator(self: *Budget) Allocator {
        return .{ .ptr = self, .vtable = &.{ .alloc = alloc, .resize = resize, .remap = remap, .free = free } };
    }

    /// Whether a grant of `old` bytes may become one of `new` bytes.
    fn admits(self: *const Budget, old: usize, new: usize) bool {
        return new <= old or new - old <= self.limit - self.used;
    }

    /// The request is charged first and taken off again when the child has no room.
    fn alloc(ctx: *anyopaque, len: usize, alignment: Alignment, ra: usize) ?[*]u8 {
        const self: *Budget = @ptrCast(@alignCast(ctx));
        if (!self.admits(0, len)) return null;
        self.used += len;
        return self.child.rawAlloc(len, alignment, ra) orelse {
            self.used -= len;
            return null;
        };
    }

    fn resize(ctx: *anyopaque, memory: []u8, alignment: Alignment, new_len: usize, ra: usize) bool {
        const self: *Budget = @ptrCast(@alignCast(ctx));
        if (!self.admits(memory.len, new_len)) return false;
        if (!self.child.rawResize(memory, alignment, new_len, ra)) return false;
        self.used = self.used - memory.len + new_len;
        return true;
    }

    fn remap(ctx: *anyopaque, memory: []u8, alignment: Alignment, new_len: usize, ra: usize) ?[*]u8 {
        const self: *Budget = @ptrCast(@alignCast(ctx));
        if (!self.admits(memory.len, new_len)) return null;
        const p = self.child.rawRemap(memory, alignment, new_len, ra) orelse return null;
        self.used = self.used - memory.len + new_len;
        return p;
    }

    fn free(ctx: *anyopaque, memory: []u8, alignment: Alignment, ra: usize) void {
        const self: *Budget = @ptrCast(@alignCast(ctx));
        self.child.rawFree(memory, alignment, ra);
        self.used -= memory.len;
    }
};

/// A client of any allocator: it names none. It keeps `v` in four bytes, grows them to eight, and
/// gives everything back on every path.
pub fn client(a: Allocator, v: u8) Allocator.Error!u32 {
    const s = try a.alloc(u8, 4);
    @memset(s, v);
    const t = a.realloc(s, 8) catch |err| {
        a.free(s);
        return err;
    };
    t[7] = v +% 1;
    const r = @as(u32, t[0]) + t[3] + t[7];
    a.free(t);
    return r;
}

var buffer: [32]u8 = undefined;

/// The client over a budget of `limit` bytes of a fixed buffer. `1000` is out of memory, and `2000`
/// would be a budget that is not whole again after the client.
pub export fn budget_client(v: u8, limit: usize) u32 {
    var fba = std.heap.FixedBufferAllocator.init(&buffer);
    var budget = Budget.init(fba.allocator(), limit);
    const r = client(budget.allocator(), v) catch 1000;
    if (budget.used != 0) return 2000;
    return r;
}
