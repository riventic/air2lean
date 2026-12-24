//! C07: native witness for Linux without libc (`README.md`, "Native runs"): does the kernel write
//! into memory that replaced a detached thread's block? After each detach `main` maps a file filled
//! with 0xAA at the thread's address as soon as the address is free, and watches the word where the
//! thread's `child_tid` was. Nothing in the program writes there, so a 0 is the kernel's
//! CHILD_CLEARTID write at the thread's exit. 0.15.2 and 0.14.1 show it, 0.16.0 and 0.17.1 do not.
const std = @import("std");
const linux = std.os.linux;
var gate: u32 = 0;
fn worker(g: *u32) void {
    while (@atomicLoad(u32, g, .acquire) == 0) {}
}
fn sys(n: linux.SYS, a: [6]usize) isize {
    return @bitCast(linux.syscall6(n, a[0], a[1], a[2], a[3], a[4], a[5]));
}
pub fn main() void {
    const size = 1 << 25;
    const fd = sys(.memfd_create, .{ @intFromPtr("x"), 0, 0, 0, 0, 0 });
    if (fd < 0) @panic("memfd");
    const ufd: usize = @intCast(fd);
    var page: [65536]u8 = @splat(0xAA);
    var done: usize = 0;
    while (done < size) done += @intCast(sys(.write, .{ ufd, @intFromPtr(&page), page.len, 0, 0, 0 }));
    var hits: usize = 0;
    const rounds = 20000;
    for (0..rounds) |_| {
        @atomicStore(u32, &gate, 0, .release);
        const t = std.Thread.spawn(.{ .stack_size = 1 << 16 }, worker, .{&gate}) catch @panic("spawn");
        const block = t.impl.thread.mapped;
        const word: *const u32 = @ptrCast(&t.impl.thread.child_tid);
        const addr = @intFromPtr(block.ptr);
        const len = block.len;
        t.detach();
        @atomicStore(u32, &gate, 1, .release);
        // MAP_PRIVATE | MAP_FIXED_NOREPLACE: fails while the thread's block is still mapped.
        while (sys(.mmap, .{ addr, len, 3, 0x02 | 0x100000, ufd, 0 }) != @as(isize, @bitCast(addr))) {}
        for (0..2000) |_| {
            if (@atomicLoad(u32, word, .acquire) != 0xAAAAAAAA) break;
            std.atomic.spinLoopHint();
        }
        if (@atomicLoad(u32, word, .acquire) == 0) hits += 1;
        if (sys(.munmap, .{ addr, len, 0, 0, 0, 0 }) != 0) @panic("munmap");
    }
    std.debug.print("rounds {d}, words overwritten with 0: {d}\n", .{ rounds, hits });
}
