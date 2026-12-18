// An `@export` of the function of a type without a name. Its export record (Zig 0.17.1's
// export table, docs/air-json.md §Export table) names the function `<...>__struct_<n>.impl`
// with the compiler's number; the translator renumbers the record with the function, so the
// call through the symbol binds to it. An older compiler writes no table, and the call stays
// unbound there.
comptime {
    @export(&(struct {
        fn impl(a: u32) callconv(.c) u32 {
            return a +% 8;
        }
    }).impl, .{ .name = "instance_identity_impl" });
}
extern fn instance_identity_impl(a: u32) callconv(.c) u32;

pub fn viaSymbol(x: u32) u32 {
    return instance_identity_impl(x);
}

comptime {
    _ = &viaSymbol;
}
