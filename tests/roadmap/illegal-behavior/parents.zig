//! `@fieldParentPtr` to every kind of struct and union parent that Sema accepts, exported by
//! every supported Zig version (`parent-air/<version>/`; docs/illegal-behavior.md row 40). A
//! field pointer that is not to that field of a parent is unchecked illegal behaviour when the
//! parent has no defined layout (an `auto` struct, an `auto` union, bare or tagged): the model
//! must check that the parent is a live, aligned object of its size (`Zig.checkParent`). An
//! `extern` parent and a packed union have a defined layout and no check; a packed struct is
//! rejected (`CheckCtx.checkPackedLayout`), and so is a tuple parent (`tupleparent.zig`).

pub const S = struct { a: u32, b: u64 };
pub const U = union { a: u32, b: u64 };
pub const T = union(enum) { a: u32, b: u64 };
pub const ES = extern struct { a: u32, b: u64 };
pub const EU = extern union { a: u32, b: u64 };
pub const PU = packed union { a: i64, b: u64 };

pub fn structParent(p: *u64) *S {
    return @fieldParentPtr("b", p);
}

// A union's members share its address, and a `*u64` member pointer keeps the union's alignment.
pub fn bareParent(p: *u64) *U {
    return @fieldParentPtr("b", p);
}

pub fn taggedParent(p: *u64) *T {
    return @fieldParentPtr("b", p);
}

pub fn externStructParent(p: *u64) *ES {
    return @fieldParentPtr("b", p);
}

pub fn externUnionParent(p: *u64) *EU {
    return @fieldParentPtr("b", p);
}

pub fn packedUnionParent(p: *u64) *PU {
    return @fieldParentPtr("b", p);
}

comptime {
    _ = &structParent;
    _ = &bareParent;
    _ = &taggedParent;
    _ = &externStructParent;
    _ = &externUnionParent;
    _ = &packedUnionParent;
}
