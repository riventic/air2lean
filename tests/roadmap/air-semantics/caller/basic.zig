//! Source of `fixtures/caller` (../exports.json): a non-recursive caller of the golden
//! `basic.scale` (`examples/basic`), a path the committed examples do not have
//! (docs/air-semantics.md, `test_lean.py` (c)).
export fn scale(a: u32, b: u8) u32 {
    return a * b;
}

pub fn scaleTwice(a: u32) u32 {
    return scale(scale(a, 2), 2);
}

comptime {
    _ = &scaleTwice;
}
