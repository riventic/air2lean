//! Undefined constants in values that the translation cannot carry as bytes, because a use computes with the whole
//! value: each root is rejected with the reason (`undefValueIssues`).

/// The operand of an addition.
export fn computed(c: bool) u32 {
    const x: u32 = if (c) undefined else 5;
    return x +% 1;
}
/// An optional without a flag byte: the test reads the pointer itself.
export fn tested(c: bool, q: *const u8) bool {
    const p: ?*const u8 = if (c) undefined else q;
    return p == null;
}
