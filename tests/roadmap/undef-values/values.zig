//! Values with undefined parts, returned, passed, stored and copied by value (`Zig.Bytes`): one function per
//! kind of value and one per way it goes. The roots `ok*` read defined parts only and have one result on every
//! target; each `bad*` root reads the undefined part, which the model answers with `.unspecified`.

const State = struct { s: [2]u32, buf: [4]u8, len: u8 };
const Nested = struct { st: State, k: u16 };
const Errs = error{ Big, Small };
const Choice = union(enum) { st: State, n: u8 };
const Refs = struct { p: ?*const u8, st: State };

const filled: State = .{ .s = .{ 4, 5 }, .buf = .{ 1, 2, 3, 4 }, .len = 6 };

// ----- Results: comptime-known (one constant) and made at run time (field by field, or of other values).

fn state() State {
    return .{ .s = .{ 1, 2 }, .buf = undefined, .len = 3 };
}
fn stateOf(x: u8) State {
    return .{ .s = .{ 1, 2 }, .buf = undefined, .len = x };
}
fn whole() State {
    return undefined;
}
fn scalar() u32 {
    return undefined;
}
fn array() [3]u8 {
    return .{ 7, undefined, 9 };
}
fn arrayOf(x: u8) [3]u8 {
    return .{ x, undefined, 9 };
}
fn tupleOf(x: u8) struct { u8, [2]u8 } {
    return .{ x, undefined };
}
fn nested() Nested {
    return .{ .st = .{ .s = .{ 1, 2 }, .buf = undefined, .len = 3 }, .k = 5 };
}
fn nestedOf(x: u16) Nested {
    return .{ .st = state(), .k = x };
}
fn optional(some: bool) ?State {
    if (some) return .{ .s = .{ 1, 2 }, .buf = undefined, .len = 3 };
    return null;
}
fn optionalOf(some: bool, x: u8) ?State {
    if (some) return stateOf(x);
    return null;
}
fn result(fails: bool) Errs!State {
    if (fails) return error.Big;
    return .{ .s = .{ 1, 2 }, .buf = undefined, .len = 3 };
}
fn resultOf(fails: bool, x: u8) Errs!State {
    if (fails) return error.Small;
    return stateOf(x);
}
fn choice() Choice {
    return .{ .st = .{ .s = .{ 1, 2 }, .buf = undefined, .len = 3 } };
}
fn choiceOf(x: u8) Choice {
    return .{ .st = stateOf(x) };
}
fn refs() Refs {
    return .{ .p = null, .st = state() };
}
fn branch(full: bool) State {
    const v: State = if (full) filled else .{ .s = .{ 1, 2 }, .buf = undefined, .len = 3 };
    return v;
}

// ----- Parameters, tried payloads and copies.

fn lenOf(s: State) u8 {
    return s.len;
}
fn bufOf(s: State) u8 {
    return s.buf[1];
}
fn through(s: State) State {
    return s;
}
fn tried(fails: bool) Errs!u32 {
    const v = try result(fails);
    return v.s[1] + v.len;
}
fn triedOf(fails: bool, x: u8) Errs!State {
    const v = try resultOf(fails, x);
    return v;
}
fn call(f: *const fn () State) u32 {
    return f().len;
}
fn callBad(f: *const fn () State) u32 {
    return f().buf[1];
}
fn complete() State {
    return filled;
}
fn pass(f: *const fn (State) u8) u32 {
    return f(state());
}

pub export fn okStruct() u32 {
    const v = state();
    return v.s[1] + v.len;
}
pub export fn badStruct() u32 {
    return state().buf[1];
}
pub export fn okStructOf(x: u8) u32 {
    const v = stateOf(x);
    return v.s[0] + v.len;
}
pub export fn badStructOf(x: u8) u32 {
    return stateOf(x).buf[0];
}
pub export fn okWhole() u32 {
    var v = whole();
    v.len = 4;
    return v.len;
}
pub export fn badWhole() u32 {
    return whole().len;
}
pub export fn badScalar() u32 {
    return scalar();
}
pub export fn okArray() u32 {
    const v = array();
    return @as(u32, v[0]) + v[2];
}
pub export fn badArray() u32 {
    return array()[1];
}
pub export fn okArrayOf(x: u8) u32 {
    return arrayOf(x)[0];
}
pub export fn badArrayOf(x: u8) u32 {
    return arrayOf(x)[1];
}
pub export fn okTupleOf(x: u8) u32 {
    return tupleOf(x)[0];
}
pub export fn badTupleOf(x: u8) u32 {
    return tupleOf(x)[1][1];
}
pub export fn okNested() u32 {
    const v = nested();
    return @as(u32, v.st.len) + v.k;
}
pub export fn badNested() u32 {
    return nested().st.buf[3];
}
pub export fn okNestedOf(x: u16) u32 {
    const v = nestedOf(x);
    return @as(u32, v.st.s[1]) + v.k;
}
pub export fn badNestedOf(x: u16) u32 {
    return nestedOf(x).st.buf[3];
}
pub export fn okOptional(some: bool) u32 {
    const v = optional(some) orelse return 77;
    return v.len;
}
pub export fn badOptional(some: bool) u32 {
    const v = optional(some) orelse return 77;
    return v.buf[2];
}
pub export fn okOptionalOf(some: bool, x: u8) u32 {
    if (optionalOf(some, x)) |v| return v.s[1] + v.len;
    return 78;
}
pub export fn badOptionalOf(some: bool, x: u8) u32 {
    if (optionalOf(some, x)) |v| return v.buf[2];
    return 78;
}
pub export fn okResult(fails: bool) u32 {
    const v = result(fails) catch return 79;
    return v.len;
}
pub export fn badResult(fails: bool) u32 {
    const v = result(fails) catch return 79;
    return v.buf[2];
}
pub export fn okTried(fails: bool) u32 {
    return tried(fails) catch |e| switch (e) {
        error.Big => 80,
        error.Small => 81,
    };
}
pub export fn okTriedOf(fails: bool, x: u8) u32 {
    const v = triedOf(fails, x) catch |e| switch (e) {
        error.Big => return 80,
        error.Small => return 81,
    };
    return v.len;
}
pub export fn badTriedOf(fails: bool, x: u8) u32 {
    const v = triedOf(fails, x) catch return 82;
    return v.buf[0];
}
pub export fn okChoice() u32 {
    switch (choice()) {
        .st => |s| return s.len,
        .n => |n| return n,
    }
}
pub export fn badChoice() u32 {
    switch (choice()) {
        .st => |s| return s.buf[0],
        .n => |n| return n,
    }
}
pub export fn okChoiceOf(x: u8) u32 {
    switch (choiceOf(x)) {
        .st => |s| return s.len,
        .n => |n| return n,
    }
}
pub export fn okRefs() u32 {
    const v = refs();
    return if (v.p == null) v.st.len else 0;
}
pub export fn badRefs() u32 {
    return refs().st.buf[0];
}
pub export fn okBranch(f: bool) u32 {
    return branch(f).len;
}
pub export fn badBranch(f: bool) u32 {
    return branch(f).buf[2];
}
pub export fn okParam() u32 {
    return lenOf(state());
}
pub export fn badParam() u32 {
    return bufOf(state());
}
pub export fn okThrough() u32 {
    return through(state()).len;
}
pub export fn badThrough() u32 {
    return through(state()).buf[1];
}
pub export fn okCopies() u32 {
    var a = state();
    var b = a;
    a.len = 9;
    b.buf[0] = 1;
    const c = b;
    return @as(u32, c.len) + c.buf[0] + a.len;
}
pub export fn badCopies() u32 {
    var b = state();
    b.buf[0] = 1;
    const c = b;
    return c.buf[1];
}
pub export fn okField(x: u16) u32 {
    var n = nestedOf(x);
    n.st = state();
    const m = n.st;
    return m.len;
}
pub export fn badField(x: u16) u32 {
    var n = nestedOf(x);
    n.st = state();
    const m = n.st;
    return m.buf[3];
}
pub export fn okPointer(f: bool) u32 {
    return if (f) call(&complete) else call(&state);
}
pub export fn badPointer(f: bool) u32 {
    return if (f) callBad(&complete) else callBad(&state);
}
pub export fn okPointerArg(f: bool) u32 {
    return if (f) pass(&lenOf) else 0;
}
pub export fn badPointerArg() u32 {
    return pass(&bufOf);
}
/// A loop fills the array, each item from the one before it: a read meets items that are still undefined.
pub export fn okFilled(x: u32) u32 {
    var w: [8]u32 = undefined;
    w[0] = x;
    var i: usize = 1;
    while (i < w.len) : (i += 1) w[i] = w[i - 1] + 1;
    return w[7];
}
pub export fn badFilled(x: u32) u32 {
    var w: [8]u32 = undefined;
    w[0] = x;
    var i: usize = 1;
    while (i < 4) : (i += 1) w[i] = w[i - 1] + 1;
    return w[i];
}
