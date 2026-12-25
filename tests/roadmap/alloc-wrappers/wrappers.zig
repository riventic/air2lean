const std = @import("std");
const Allocator = std.mem.Allocator;
const Alignment = std.mem.Alignment;
const FixedBufferAllocator = std.heap.FixedBufferAllocator;

/// Keeps the bytes that are out within `cap`, as alloc-budget's `Budget` does, with another layout, other names
/// and other code: the count is the first word, the child is asked before the count moves, and no entry changes
/// `seed` and `tag`.
pub const Quota = struct {
    out: usize,
    tag: u32,
    child: Allocator,
    cap: usize,
    seed: u64,

    pub fn init(child: Allocator, cap: usize) Quota {
        return .{ .out = 0, .tag = 7, .child = child, .cap = cap, .seed = 1 };
    }

    pub fn allocator(self: *Quota) Allocator {
        return .{ .ptr = self, .vtable = &.{ .alloc = take, .resize = grow, .remap = move, .free = give } };
    }

    fn take(ctx: *anyopaque, len: usize, alignment: Alignment, ra: usize) ?[*]u8 {
        const self: *Quota = @ptrCast(@alignCast(ctx));
        if (len > self.cap - self.out) return null;
        const p = self.child.rawAlloc(len, alignment, ra) orelse return null;
        self.out += len;
        return p;
    }

    fn grow(ctx: *anyopaque, memory: []u8, alignment: Alignment, new_len: usize, ra: usize) bool {
        const self: *Quota = @ptrCast(@alignCast(ctx));
        const rest = self.out - memory.len;
        if (new_len > self.cap - rest) return false;
        if (!self.child.rawResize(memory, alignment, new_len, ra)) return false;
        self.out = rest + new_len;
        return true;
    }

    fn move(ctx: *anyopaque, memory: []u8, alignment: Alignment, new_len: usize, ra: usize) ?[*]u8 {
        const self: *Quota = @ptrCast(@alignCast(ctx));
        const rest = self.out - memory.len;
        if (new_len > self.cap - rest) return null;
        const p = self.child.rawRemap(memory, alignment, new_len, ra) orelse return null;
        self.out = rest + new_len;
        return p;
    }

    fn give(ctx: *anyopaque, memory: []u8, alignment: Alignment, ra: usize) void {
        const self: *Quota = @ptrCast(@alignCast(ctx));
        self.out -= memory.len;
        self.child.rawFree(memory, alignment, ra);
    }
};

/// Counts the bytes that are out and has no limit: it refuses only what the count cannot hold. It never remaps.
pub const Counter = struct {
    child: Allocator,
    live: usize,
    owner: u32,

    pub fn init(child: Allocator) Counter {
        return .{ .child = child, .live = 0, .owner = 3 };
    }

    pub fn allocator(self: *Counter) Allocator {
        return .{ .ptr = self, .vtable = &.{ .alloc = alloc, .resize = resize, .remap = Allocator.noRemap, .free = free } };
    }

    fn alloc(ctx: *anyopaque, len: usize, alignment: Alignment, ra: usize) ?[*]u8 {
        const self: *Counter = @ptrCast(@alignCast(ctx));
        if (len > std.math.maxInt(usize) - self.live) return null;
        const p = self.child.rawAlloc(len, alignment, ra) orelse return null;
        self.live += len;
        return p;
    }

    fn resize(ctx: *anyopaque, memory: []u8, alignment: Alignment, new_len: usize, ra: usize) bool {
        const self: *Counter = @ptrCast(@alignCast(ctx));
        const rest = self.live - memory.len;
        if (new_len > std.math.maxInt(usize) - rest) return false;
        if (!self.child.rawResize(memory, alignment, new_len, ra)) return false;
        self.live = rest + new_len;
        return true;
    }

    fn free(ctx: *anyopaque, memory: []u8, alignment: Alignment, ra: usize) void {
        const self: *Counter = @ptrCast(@alignCast(ctx));
        self.child.rawFree(memory, alignment, ra);
        self.live -= memory.len;
    }
};

/// Only forwards: it refuses a request above `largest`, and none of its words ever changes.
/// The translator renames its field `id`, a name of the runtime.
pub const Forward = struct {
    largest: usize,
    child: Allocator,
    id: u32,

    pub fn init(child: Allocator, largest: usize) Forward {
        return .{ .largest = largest, .child = child, .id = 5 };
    }

    pub fn allocator(self: *Forward) Allocator {
        return .{ .ptr = self, .vtable = &.{ .alloc = alloc, .resize = resize, .remap = remap, .free = free } };
    }

    fn alloc(ctx: *anyopaque, len: usize, alignment: Alignment, ra: usize) ?[*]u8 {
        const self: *Forward = @ptrCast(@alignCast(ctx));
        if (len > self.largest) return null;
        return self.child.rawAlloc(len, alignment, ra);
    }

    fn resize(ctx: *anyopaque, memory: []u8, alignment: Alignment, new_len: usize, ra: usize) bool {
        const self: *Forward = @ptrCast(@alignCast(ctx));
        if (new_len > self.largest) return false;
        return self.child.rawResize(memory, alignment, new_len, ra);
    }

    fn remap(ctx: *anyopaque, memory: []u8, alignment: Alignment, new_len: usize, ra: usize) ?[*]u8 {
        const self: *Forward = @ptrCast(@alignCast(ctx));
        if (new_len > self.largest) return null;
        return self.child.rawRemap(memory, alignment, new_len, ra);
    }

    fn free(ctx: *anyopaque, memory: []u8, alignment: Alignment, ra: usize) void {
        const self: *Forward = @ptrCast(@alignCast(ctx));
        self.child.rawFree(memory, alignment, ra);
    }
};

/// Just outside the family: besides the count it moves a second word, the most bytes that were ever out. The
/// family's memory pins every word but the count, so the generator gives it no invariant and says so.
pub const Peak = struct {
    child: Allocator,
    limit: usize,
    used: usize,
    peak: usize,

    pub fn init(child: Allocator, limit: usize) Peak {
        return .{ .child = child, .limit = limit, .used = 0, .peak = 0 };
    }

    pub fn allocator(self: *Peak) Allocator {
        return .{ .ptr = self, .vtable = &.{ .alloc = alloc, .resize = Allocator.noResize, .remap = Allocator.noRemap, .free = free } };
    }

    fn alloc(ctx: *anyopaque, len: usize, alignment: Alignment, ra: usize) ?[*]u8 {
        const self: *Peak = @ptrCast(@alignCast(ctx));
        if (len > self.limit - self.used) return null;
        const p = self.child.rawAlloc(len, alignment, ra) orelse return null;
        self.used += len;
        if (self.used > self.peak) self.peak = self.used;
        return p;
    }

    fn free(ctx: *anyopaque, memory: []u8, alignment: Alignment, ra: usize) void {
        const self: *Peak = @ptrCast(@alignCast(ctx));
        self.child.rawFree(memory, alignment, ra);
        self.used -= memory.len;
    }
};

/// The translator renames `id` to the name that `Shadow`'s field has, so the generator cannot tell the two
/// structs apart by their fields and gives `Twin` no state.
pub const Twin = struct {
    child: Allocator,
    id: u32,

    pub fn allocator(self: *Twin) Allocator {
        return self.child;
    }
};

pub const Shadow = struct {
    child: Allocator,
    id_air2lean1: u32,

    fn sameChild(self: *const Shadow, twin: *Twin) bool {
        return self.child.ptr == twin.allocator().ptr and self.id_air2lean1 == twin.id;
    }
};

pub export fn wrappers_twins(id: u32) bool {
    var fba = FixedBufferAllocator.init(&buffer);
    var twin: Twin = .{ .child = fba.allocator(), .id = id };
    const shadow: Shadow = .{ .child = fba.allocator(), .id_air2lean1 = id };
    return shadow.sameChild(&twin);
}

/// Four bytes, grown to eight in place or by a new block, and everything given back on every path.
fn client(a: Allocator, v: u8) Allocator.Error!u32 {
    var s = try a.alloc(u8, 4);
    @memset(s, v);
    if (a.resize(s, 8)) {
        s.len = 8;
    } else {
        s = a.realloc(s, 8) catch |err| {
            a.free(s);
            return err;
        };
    }
    s[7] = v +% 1;
    const r = @as(u32, s[0]) + s[3] + s[7];
    a.free(s);
    return r;
}

var buffer: [32]u8 = undefined;

/// The client over the wrappers on top of each other and a fixed buffer. `1000` is out of memory, and `2000`
/// would be a count that is not zero again after the client. Then the same client over `Peak`, whose peak is
/// returned in the upper half.
pub export fn wrappers_client(v: u8, cap: usize) u64 {
    var fba = FixedBufferAllocator.init(&buffer);
    var forward = Forward.init(fba.allocator(), 16);
    var counter = Counter.init(forward.allocator());
    var quota = Quota.init(counter.allocator(), cap);
    const r = client(quota.allocator(), v) catch 1000;
    if (quota.out != 0 or counter.live != 0) return 2000;
    var peak = Peak.init(quota.allocator(), 16);
    _ = client(peak.allocator(), v) catch 1000;
    return @as(u64, r) + (@as(u64, peak.peak) << 32);
}
