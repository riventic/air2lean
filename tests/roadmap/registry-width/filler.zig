//! A module whose AIR the program does not have: `filler.fill` is a registry model.

/// Writes `byte` to every byte of `buf`.
pub fn fill(buf: []u8, byte: u8) void {
    for (buf) |*b| b.* = byte;
}
