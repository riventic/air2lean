//! Pairs of constants whose addresses Zig leaves open (premise SEM-07,
//! docs/architecture-audit/2027-01-01-constant-addresses.md): each root returns 1 if the two of its pair have
//! one address. native.txt has the results of the compiled program and model.txt the model's under each placement.
const A = struct { x: u32 };
const B = struct { y: u32 };
const U = extern union { a: u32, b: u32 };
const named1: [2]u32 = .{ 81, 82 };
const named2: [2]u32 = .{ 81, 82 };
const named3: [2]u32 = .{ 83, 84 };
const target1: u32 = 991;
const target2: u32 = 991;
var variable: [2]u32 = .{ 85, 86 };
var sink: u32 = 0;

noinline fn same(p: *const anyopaque, q: *const anyopaque) u32 {
    return @intFromBool(p == q);
}
noinline fn first(x: u32) u32 {
    sink +%= x *% 7;
    return sink;
}
noinline fn second(x: u32) u32 {
    sink +%= x *% 7;
    return sink;
}

// The rows of the note's table, in its order.
pub export fn twice() u32 {
    const a: [2]u32 = .{ 77, 78 };
    const b: [2]u32 = .{ 77, 78 };
    return same(&a, &b);
}
pub export fn signs() u32 {
    const a: [2]u32 = .{ 71, 72 };
    const b: [2]i32 = .{ 71, 72 };
    return same(&a, &b);
}
pub export fn structs() u32 {
    const a: A = .{ .x = 73 };
    const b: B = .{ .y = 73 };
    return same(&a, &b);
}
pub export fn floatInt() u32 {
    const a: f32 = 1.0;
    const b: u32 = 0x3f800000;
    return same(&a, &b);
}
pub export fn lanes() u32 {
    const a: [2]u16 = .{ 0x0201, 0x0403 };
    const b: [4]u8 = .{ 1, 2, 3, 4 };
    return same(&a, &b);
}
pub export fn named() u32 {
    return same(&named1, &named2);
}
pub export fn namedUnnamed() u32 {
    const b: [2]u32 = .{ 83, 84 };
    return same(&named3, &b);
}
pub export fn tail() u32 {
    const a: []const u8 = "xyzzy-tail";
    const b: []const u8 = "tail";
    return same(a.ptr + 6, b.ptr);
}
pub export fn empty() u32 {
    const a: [0]i64 = .{};
    const b: [0]i48 = .{};
    return same(&a, &b);
}
pub export fn emptyAligned() u32 {
    const a: [0]u8 align(16) = .{};
    const b: [0]u8 = .{};
    return same(&a, &b);
}

// One constant of two functions.
noinline fn text() [*]const u8 {
    return "one text";
}
pub export fn across() u32 {
    const b: []const u8 = "one text";
    return same(text(), b.ptr);
}

// More of them: one Zig type and equal bytes, but two values (in Zig 0.14); pointers to two constants that
// may be one; two functions of one body; two types that the exported AIR does not tell apart.
pub export fn unions() u32 {
    const a: U = .{ .a = 74 };
    const b: U = .{ .b = 74 };
    return same(&a, &b);
}
pub export fn pointers() u32 {
    const a: *const u32 = &target1;
    const b: *const u32 = &target2;
    return same(@ptrCast(&a), @ptrCast(&b));
}
pub export fn functions() u32 {
    return same(@ptrCast(&first), @ptrCast(&second));
}
pub export fn words() u32 {
    const a: [2]usize = .{ 75, 76 };
    const b: [2]u64 = .{ 75, 76 };
    return same(&a, &b);
}

// Never one address: other bytes, and a variable that holds the constant's.
pub export fn other() u32 {
    const a: [2]u32 = .{ 87, 88 };
    const b: [2]u32 = .{ 87, 89 };
    return same(&a, &b);
}
pub export fn writable() u32 {
    const b: [2]u32 = .{ 85, 86 };
    return same(&variable, &b);
}
