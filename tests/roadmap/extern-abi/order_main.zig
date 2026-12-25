//! The root of the AIR export of `order.zig` (`zig translate-c` of `order.c`) with Zig's libc in
//! the same compilation, as `abi_main.zig`.
comptime {
    _ = @import("order.zig");
}

pub fn main() void {}
