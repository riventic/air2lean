//! The negative case of `cptrs.zig`: a C pointer to `u32` made from the misaligned address 2 is
//! illegal behaviour; ReleaseSafe panics ("incorrect alignment"), and the model's line is
//! `error Zig.Error.panic` (`PointerWidth/CPtrs/*/*/Lines.lean`, its `#guard`s).
const c = @import("cptrs.zig");

pub fn main() void {
    _ = c.cWordIsNull(2);
}
