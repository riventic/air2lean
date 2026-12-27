//! Calls through a function pointer in the AIR semantics (V01) and in certificates (V02,
//! docs/air-semantics.md): the pointer is a parameter, a field of a struct value, loaded from a vtable,
//! an array or a variable, or the result of a call. `tests/roadmap/air-semantics/test_lean.py` checks which
//! functions have a certificate and that the certificate checks.

const Op = *const fn (u32) u32;

fn double(x: u32) u32 {
    return x *% 2;
}
fn square(x: u32) u32 {
    return x *% x;
}
/// Panics for `x == 0`.
fn pred(x: u32) u32 {
    return x - 1;
}
/// Another signature: no `Op` is this function.
fn isOdd(x: u32) bool {
    return x & 1 == 1;
}

const ops = [_]Op{ &double, &square, &pred };
var current: Op = &double;

/// A parameter.
pub fn apply(f: Op, x: u32) u32 {
    return f(x);
}
pub fn applyTwice(f: Op, x: u32) u32 {
    return f(f(x));
}
pub fn testWith(p: *const fn (u32) bool, x: u32) u32 {
    return if (p(x)) 1 else 0;
}
/// One of the program's functions, chosen at run time.
pub fn pick(sq: bool) Op {
    return if (sq) &square else &double;
}
pub fn pickAndCall(sq: bool, x: u32) u32 {
    return pick(sq)(x);
}
/// A constant table and a variable.
pub fn applyOp(i: usize, x: u32) u32 {
    return ops[i](x);
}
pub fn setCurrent(f: Op) void {
    current = f;
}
pub fn callCurrent(x: u32) u32 {
    return current(x);
}

pub const Pair = struct { first: Op, second: Op };
/// A field of a struct value, and a field in memory.
pub fn compose(p: Pair, x: u32) u32 {
    return p.second(p.first(x));
}
pub fn composeAt(p: *const Pair, x: u32) u32 {
    return p.second(p.first(x));
}
pub fn applyOr(f: ?Op, x: u32) u32 {
    return if (f) |g| g(x) else x;
}

/// A vtable: the callees take a context pointer and use memory.
pub const Counter = struct {
    ctx: *u32,
    vtable: *const VTable,
    pub const VTable = struct {
        add: *const fn (*u32, u32) void,
        get: *const fn (*u32) u32,
    };
};
fn addPlain(c: *u32, n: u32) void {
    c.* +%= n;
}
fn getPlain(c: *u32) u32 {
    return c.*;
}
fn addTwice(c: *u32, n: u32) void {
    c.* +%= 2 *% n;
}
pub const plain: Counter.VTable = .{ .add = &addPlain, .get = &getPlain };
pub const twice: Counter.VTable = .{ .add = &addTwice, .get = &getPlain };

pub fn bump(c: Counter, n: u32) u32 {
    c.vtable.add(c.ctx, n);
    return c.vtable.get(c.ctx);
}
pub fn bumpKind(two: bool, start: u32, n: u32) u32 {
    var cell: u32 = start;
    return bump(.{ .ctx = &cell, .vtable = if (two) &twice else &plain }, n);
}
/// Calls in a loop.
pub fn repeat(f: Op, n: u32, x: u32) u32 {
    var v = x;
    var i: u32 = 0;
    while (i < n) : (i += 1) v = f(v);
    return v;
}
/// Recursion through a pointer.
pub fn countdown(f: *const fn (u32) u32, x: u32) u32 {
    return if (x == 0) 0 else f(x);
}
fn step(x: u32) u32 {
    return countdown(&step, x - 1);
}
pub fn down(x: u32) u32 {
    return countdown(&step, x);
}

comptime {
    _ = &apply;
    _ = &applyTwice;
    _ = &testWith;
    _ = &pick;
    _ = &pickAndCall;
    _ = &applyOp;
    _ = &setCurrent;
    _ = &callCurrent;
    _ = &compose;
    _ = &composeAt;
    _ = &applyOr;
    _ = &bump;
    _ = &bumpKind;
    _ = &repeat;
    _ = &down;
    _ = &oddPointer;
}

/// `isOdd`'s address, so that a pointer of its type has a function.
pub fn oddPointer() *const fn (u32) bool {
    return &isOdd;
}
