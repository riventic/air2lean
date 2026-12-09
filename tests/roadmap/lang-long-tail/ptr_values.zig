//! Pointer values in functions without pointer parameters (`docs/generated-code.md` §Memory). A
//! pointer value that is not a place, here a pointer field read out of an extern union local, is
//! a `Zig.Ptr`: its address, comparison, projection and accesses read `Zig.Mem`, so such a
//! function uses memory (`Func.ptrValueAt`) although no parameter, return value, escaping local
//! or constant has a pointer. The functions are `pub` and referenced in a `comptime` block.
const Word = extern union { int: usize, ptr: *u32 };
const OptWord = extern union { int: usize, ptr: ?*u32 };
const Pair = extern struct { a: u32, b: u32 };
const PairWord = extern union { int: usize, ptr: *Pair };

/// `@intFromPtr` of a pointer read from integer bytes (`Zig.ptrAddr`).
pub fn addrOfUnion(x: usize) usize {
    const w: Word = .{ .int = x };
    return @intFromPtr(w.ptr);
}

/// The same through a `var` local.
pub fn addrOfVarUnion(x: usize) usize {
    var w: Word = .{ .int = x };
    _ = &w;
    return @intFromPtr(w.ptr);
}

/// `@intFromPtr` of an optional pointer read from integer bytes (`Zig.optPtrAddr`).
pub fn addrOfOptUnion(x: usize) usize {
    const w: OptWord = .{ .int = x };
    return @intFromPtr(w.ptr);
}

/// A field pointer of a pointer value (`Zig.ptrProject`), then its address.
pub fn fieldAddrOfUnion(x: usize) usize {
    const w: PairWord = .{ .int = x };
    return @intFromPtr(&w.ptr.b);
}

/// `==` of two pointer values (`Zig.ptrEqAddr`).
pub fn unionPtrEq(x: usize, y: usize) bool {
    const v: Word = .{ .int = x };
    const w: Word = .{ .int = y };
    return v.ptr == w.ptr;
}

/// A load and a store through a pointer value.
pub fn loadThroughUnion(x: usize) u32 {
    const w: Word = .{ .int = x };
    return w.ptr.*;
}

pub fn storeThroughUnion(x: usize) void {
    const w: Word = .{ .int = x };
    w.ptr.* = 5;
}

/// A pointer stored in an extern union and read back: the read pointer is the local's.
pub fn unionRoundTrip(x: u32) u32 {
    var a: u32 = x;
    const w: Word = .{ .ptr = &a };
    return w.ptr.*;
}

/// Address facts of genuine pointers: equal for one place, different for two, a field's offset.
pub fn selfEqual() bool {
    var a: u32 = 1;
    _ = &a;
    return @intFromPtr(&a) == @intFromPtr(&a);
}

pub fn distinctLocals() bool {
    var a: u32 = 1;
    var b: u32 = 2;
    _ = &a;
    _ = &b;
    return @intFromPtr(&a) != @intFromPtr(&b);
}

pub fn fieldDistance() usize {
    var s: Pair = .{ .a = 1, .b = 2 };
    _ = &s;
    return @intFromPtr(&s.b) - @intFromPtr(&s.a);
}

/// The item distance of a pointer parameter's array, called with a local.
pub fn itemDistance(p: *const [2]u32) usize {
    return @intFromPtr(&p[1]) - @intFromPtr(&p[0]);
}

pub fn callItemDistance(x: u32) usize {
    const a: [2]u32 = .{ x, x +% 1 };
    return itemDistance(&a);
}

/// Negative: only the union's integer field is used, so no pointer value exists and the
/// function stays pure (`Zig.Result`).
pub fn unionIntOnly(x: usize) usize {
    var w: Word = .{ .int = x };
    w.int +%= 1;
    return w.int;
}

comptime {
    // Resolves `PairWord`'s layout before Sema analyses `fieldAddrOfUnion`: the 0.14.1 and
    // 0.15.2 exports have no layout of it otherwise.
    _ = @sizeOf(PairWord);
    _ = &addrOfUnion;
    _ = &addrOfVarUnion;
    _ = &addrOfOptUnion;
    _ = &fieldAddrOfUnion;
    _ = &unionPtrEq;
    _ = &loadThroughUnion;
    _ = &storeThroughUnion;
    _ = &unionRoundTrip;
    _ = &selfEqual;
    _ = &distinctLocals;
    _ = &fieldDistance;
    _ = &callItemDistance;
    _ = &unionIntOnly;
}
