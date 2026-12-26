const std = @import("std");
const Allocator = std.mem.Allocator;
const Alignment = std.mem.Alignment;

/// 24 bytes at the alignment 8: a size that is no power of two.
pub const Cell = struct { next: ?*Cell, data: [2]u64 };

/// Slots of 24 bytes. The fields are in the reverse order of alloc-slots' `Pool`, and the word counts the slots
/// that were never handed out. `give` does not look at the pointer.
pub const Cells = struct {
    free: ?*Cell,
    left: usize,
    cells: []Cell,

    pub fn init(cells: []Cell) Cells {
        return .{ .free = null, .left = cells.len, .cells = cells };
    }

    pub fn allocator(self: *Cells) Allocator {
        return .{ .ptr = self, .vtable = &.{ .alloc = take, .resize = Allocator.noResize, .remap = Allocator.noRemap, .free = give } };
    }

    fn take(ctx: *anyopaque, len: usize, alignment: Alignment, ra: usize) ?[*]u8 {
        _ = ra;
        const self: *Cells = @ptrCast(@alignCast(ctx));
        if (len > @sizeOf(Cell) or alignment.toByteUnits() > @alignOf(Cell)) return null;
        if (self.free) |cell| {
            self.free = cell.next;
            return @ptrCast(cell);
        }
        if (self.left == 0) return null;
        const cell = &self.cells[self.cells.len - self.left];
        self.left -= 1;
        return @ptrCast(cell);
    }

    fn give(ctx: *anyopaque, memory: []u8, alignment: Alignment, ra: usize) void {
        _ = .{ alignment, ra };
        const self: *Cells = @ptrCast(@alignCast(ctx));
        const cell: *Cell = @ptrCast(@alignCast(memory.ptr));
        cell.next = self.free;
        self.free = cell;
    }
};

/// 64 bytes at the alignment 8.
pub const Line = extern struct { next: ?*Line, bytes: [56]u8 };

/// Slots of 64 bytes, each at the alignment 64: the slice has it, not the item. The word comes first and counts the
/// slots that were handed out.
pub const Lines = struct {
    used: usize,
    lines: []align(64) Line,
    list: ?*Line,

    pub fn init(lines: []align(64) Line) Lines {
        return .{ .used = 0, .lines = lines, .list = null };
    }

    pub fn allocator(self: *Lines) Allocator {
        return .{ .ptr = self, .vtable = &.{ .alloc = alloc, .resize = Allocator.noResize, .remap = Allocator.noRemap, .free = free } };
    }

    fn alloc(ctx: *anyopaque, len: usize, alignment: Alignment, ra: usize) ?[*]u8 {
        _ = ra;
        const self: *Lines = @ptrCast(@alignCast(ctx));
        if (len > @sizeOf(Line) or alignment.toByteUnits() > 64) return null;
        const line = self.list orelse {
            if (self.used == self.lines.len) return null;
            self.used += 1;
            return @ptrCast(&self.lines[self.used - 1]);
        };
        self.list = line.next;
        return @ptrCast(line);
    }

    fn free(ctx: *anyopaque, memory: []u8, alignment: Alignment, ra: usize) void {
        _ = .{ alignment, ra };
        const self: *Lines = @ptrCast(@alignCast(ctx));
        const line: *Line = @ptrCast(@alignCast(memory.ptr));
        line.next = self.list;
        self.list = line;
    }
};

/// Has the family's shape and is no slot pool of it: the word counts the grants that are out, and every slot
/// comes to the free list by `add`. No reading of the word fits, so the generator gives it no state.
pub const Loose = struct {
    cells: []Cell,
    out: usize,
    free: ?*Cell,

    pub fn add(self: *Loose, i: usize) void {
        self.cells[i].next = self.free;
        self.free = &self.cells[i];
    }

    pub fn allocator(self: *Loose) Allocator {
        return .{ .ptr = self, .vtable = &.{ .alloc = take, .resize = Allocator.noResize, .remap = Allocator.noRemap, .free = give } };
    }

    fn take(ctx: *anyopaque, len: usize, alignment: Alignment, ra: usize) ?[*]u8 {
        _ = ra;
        const self: *Loose = @ptrCast(@alignCast(ctx));
        if (len > @sizeOf(Cell) or alignment.toByteUnits() > @alignOf(Cell)) return null;
        const cell = self.free orelse return null;
        self.free = cell.next;
        self.out += 1;
        return @ptrCast(cell);
    }

    fn give(ctx: *anyopaque, memory: []u8, alignment: Alignment, ra: usize) void {
        _ = .{ alignment, ra };
        const self: *Loose = @ptrCast(@alignCast(ctx));
        const cell: *Cell = @ptrCast(@alignCast(memory.ptr));
        cell.next = self.free;
        self.free = cell;
        self.out -= 1;
    }
};

/// The three below are outside the family by their types. They refuse every request, as only the types matter here.
fn refuse(_: *anyopaque, _: usize, _: Alignment, _: usize) ?[*]u8 {
    return null;
}

const refusing: Allocator.VTable = .{ .alloc = refuse, .resize = Allocator.noResize, .remap = Allocator.noRemap, .free = Allocator.noFree };

pub const Tail = extern struct { bytes: [16]u8, next: ?*Tail };

/// The link is at the end of a slot, which the first bytes of a grant do not overwrite.
pub const Tails = struct {
    tails: []Tail,
    cut: usize,
    free: ?*Tail,

    pub fn allocator(self: *Tails) Allocator {
        return .{ .ptr = self, .vtable = &refusing };
    }
};

pub const Link = struct { next: ?*Link };

/// The free list is of another type than the items.
pub const Blocks = struct {
    blocks: [][2]u64,
    cut: usize,
    free: ?*Link,

    pub fn allocator(self: *Blocks) Allocator {
        return .{ .ptr = self, .vtable = &refusing };
    }
};

/// A second word: the refusals are counted.
pub const Counted = struct {
    cells: []Cell,
    cut: usize,
    refused: usize,
    free: ?*Cell,

    pub fn allocator(self: *Counted) Allocator {
        return .{ .ptr = self, .vtable = &refusing };
    }
};

/// Two blocks, the first given back and taken again: the sum of what they hold.
fn client(a: Allocator, v: u8) Allocator.Error!u32 {
    var s = try a.alloc(u8, 4);
    @memset(s, v);
    const t = a.alloc(u8, 20) catch |err| {
        a.free(s);
        return err;
    };
    @memset(t, 1);
    a.free(s);
    s = a.alloc(u8, 24) catch |err| {
        a.free(t);
        return err;
    };
    @memset(s, 2);
    if (a.resize(s, 8)) s.len = 8;
    const r = @as(u32, @intCast(s.len)) + s[0] + t[19];
    a.free(t);
    a.free(s);
    return r;
}

var cell_buffer: [2]Cell = undefined;
/// (the alignment by the type: the AIR export does not carry the `align` of a global)
var line_buffer: struct { lines: [2]Line align(64) } = undefined;
var tail_buffer: [1]Tail = undefined;
var block_buffer: [1][2]u64 = undefined;

/// The client over the first `n` slots of each pool, `1000` when they run out, and in the upper half over `Lines`.
pub export fn pools_client(v: u8, n: usize) u64 {
    var a = Cells.init(cell_buffer[0..@min(n, cell_buffer.len)]);
    const r: u64 = client(a.allocator(), v) catch 1000;
    var b = Lines.init(line_buffer.lines[0..@min(n, line_buffer.lines.len)]);
    const s: u64 = client(b.allocator(), v) catch 1000;
    return r + (s << 32);
}

fn refuses(a: Allocator, v: u8) bool {
    return if (client(a, v)) |_| false else |_| true;
}

/// The client over `Loose`, and one refusal by each of the others.
pub export fn pools_refused(v: u8) u32 {
    var a: Loose = .{ .cells = &cell_buffer, .out = 0, .free = null };
    a.add(0);
    a.add(1);
    const r = client(a.allocator(), v) catch 1000;
    var t: Tails = .{ .tails = &tail_buffer, .cut = 0, .free = null };
    var b: Blocks = .{ .blocks = &block_buffer, .cut = 0, .free = null };
    var c: Counted = .{ .cells = &cell_buffer, .cut = 0, .refused = 0, .free = null };
    if (!refuses(t.allocator(), v) or !refuses(b.allocator(), v) or !refuses(c.allocator(), v)) return 2000;
    return r;
}
