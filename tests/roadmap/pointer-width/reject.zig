//! T02 rejections: wasm32 operations that the 32-bit pointer model does not parameterize.
//! `atomicRead` is the control: an integer atomic op is admitted at both widths.
const std = @import("std");

pub fn atomicRead(p: *const u32) u32 {
    return @atomicLoad(u32, p, .seq_cst);
}

pub fn atomicPtrRead(p: *const *u32) *u32 {
    return @atomicLoad(*u32, p, .seq_cst);
}

pub fn asmBarrier() void {
    asm volatile ("" ::: .{ .memory = true });
}

pub fn copyOf(a: std.mem.Allocator, s: []const u8) ![]u8 {
    return a.dupe(u8, s);
}

comptime {
    _ = &atomicRead;
    _ = &atomicPtrRead;
    _ = &asmBarrier;
    _ = &copyOf;
}
