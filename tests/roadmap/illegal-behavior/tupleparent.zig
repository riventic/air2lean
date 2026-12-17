//! `@fieldParentPtr` to a tuple (`tuple-air/`, 0.17.1; docs/illegal-behavior.md row 40): a tuple
//! has no defined layout, so a field pointer that is not into a tuple is unchecked illegal
//! behaviour. The checker rejects the function: a tuple in memory is outside the subset
//! (`modelLayout`), so the model never gives the parent pointer a value.

pub const Tup = struct { u32, u64 };

pub fn tupleParent(p: *u64) *Tup {
    return @fieldParentPtr("1", p);
}

comptime {
    _ = &tupleParent;
}
