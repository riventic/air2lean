//! Source of the compiler exports in `air-opt/<version>` (L07, every supported version): the
//! optional-pointer conversions, which are pointer casts and not `@bitCast`s, so every version
//! compiles them (`aggregate_casts.zig`'s representation casts do not compile on 0.17). Each
//! function converts a runtime operand. `opt_probe.zig` runs these functions natively.
pub fn optAddr(p: ?*u32) usize {
    return @intFromPtr(p);
}
pub fn optFromAddr(a: usize) ?*u32 {
    return @ptrFromInt(a);
}
pub fn optUnwrap(p: ?*u32) *u32 {
    return @ptrCast(p);
}
pub fn ptrWrap(p: *u32) ?*u32 {
    return @ptrCast(p);
}
/// `@ptrCast(@alignCast(p))` from `?*u8`: the null check and the alignment check.
pub fn optAlignUnwrap(p: ?*u8) *u32 {
    return @ptrCast(@alignCast(p));
}

comptime {
    _ = &optAddr;
    _ = &optFromAddr;
    _ = &optUnwrap;
    _ = &ptrWrap;
    _ = &optAlignUnwrap;
}
