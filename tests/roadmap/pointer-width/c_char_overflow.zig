//! The negative case of `c_char.zig`: the checked increment of `maxInt(c_char)` (255 on
//! aarch64-linux, 127 on x86_64-linux and wasm32) is illegal behaviour; ReleaseSafe panics
//! ("integer overflow"), and the model's line is `error Zig.Error.panic`
//! (`PointerWidth/CChar/*/*/Lines.lean`, its `#guard`).
const c = @import("c_char.zig");

pub fn main() void {
    _ = c.succMax();
}
