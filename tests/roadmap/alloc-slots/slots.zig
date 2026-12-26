const std = @import("std");
const budget = @import("budget");
const Allocator = std.mem.Allocator;
const Alignment = std.mem.Alignment;

/// The memory of one grant. While it is free, its first bytes link it to the next free slot (`null` in
/// the last one).
pub const Slot = extern union { next: ?*Slot, bytes: [16]u8 };

/// A program's own allocator over slots that it owns, with no allocator below it. Every grant is one
/// slot. A slot that comes back goes to the front of the free list, which is threaded through the free
/// slots, and the next request takes it. While the list is empty, a request takes the first slot that
/// was never used. A request that no slot fits is refused.
pub const Pool = struct {
    slots: []Slot,
    /// The number of slots at the front that were handed out at least once.
    cut: usize,
    free_list: ?*Slot,

    pub fn init(slots: []Slot) Pool {
        return .{ .slots = slots, .cut = 0, .free_list = null };
    }

    const vtable: Allocator.VTable = .{ .alloc = alloc, .resize = resize, .remap = remap, .free = free };

    pub fn allocator(self: *Pool) Allocator {
        return .{ .ptr = self, .vtable = &vtable };
    }

    fn fits(len: usize, alignment: Alignment) bool {
        return len <= @sizeOf(Slot) and alignment.toByteUnits() <= @alignOf(Slot);
    }

    /// Whether `p` is the start of a slot that was handed out.
    fn owns(self: *const Pool, p: [*]const u8) bool {
        const at = @intFromPtr(p) -% @intFromPtr(self.slots.ptr);
        return at < self.cut * @sizeOf(Slot) and at % @sizeOf(Slot) == 0;
    }

    fn alloc(ctx: *anyopaque, len: usize, alignment: Alignment, ra: usize) ?[*]u8 {
        _ = ra;
        const self: *Pool = @ptrCast(@alignCast(ctx));
        if (!fits(len, alignment)) return null;
        if (self.free_list) |slot| {
            self.free_list = slot.next;
            return @ptrCast(slot);
        }
        if (self.cut == self.slots.len) return null;
        const slot = &self.slots[self.cut];
        self.cut += 1;
        return @ptrCast(slot);
    }

    /// A grant can take any length that its slot holds.
    fn resize(ctx: *anyopaque, memory: []u8, alignment: Alignment, new_len: usize, ra: usize) bool {
        _ = .{ ctx, memory, ra };
        return fits(new_len, alignment);
    }

    fn remap(ctx: *anyopaque, memory: []u8, alignment: Alignment, new_len: usize, ra: usize) ?[*]u8 {
        _ = .{ ctx, ra };
        return if (fits(new_len, alignment)) memory.ptr else null;
    }

    fn free(ctx: *anyopaque, memory: []u8, alignment: Alignment, ra: usize) void {
        _ = .{ alignment, ra };
        const self: *Pool = @ptrCast(@alignCast(ctx));
        std.debug.assert(self.owns(memory.ptr));
        const slot: *Slot = @ptrCast(@alignCast(memory.ptr));
        slot.next = self.free_list;
        self.free_list = slot;
    }
};

var buffer: [4]Slot = undefined;

/// The client of `alloc-budget`, which names no allocator, over a pool of the first `n` slots (at most all
/// of them). `1000` is out of memory.
pub export fn slots_client(v: u8, n: usize) u32 {
    var pool = Pool.init(buffer[0..@min(n, buffer.len)]);
    return budget.client(pool.allocator(), v) catch 1000;
}
