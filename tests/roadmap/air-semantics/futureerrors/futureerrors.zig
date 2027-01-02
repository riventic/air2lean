//! Futures whose result has an error of a declared set. The caller of `Io.async` can run the task itself and then stores
//! its result, so the certificate has a theorem that every error of the task is one of the set (`<fn>_errs_ok`). The tasks
//! here give an error by a constant, a branch, a call, a load and a cancelation point. future_certificates.py checks that
//! `awaitLooped`, whose task has a loop, and `awaitSame`, whose task takes an error, are refused.
const Io = @import("std").Io;

const Fail = error{ Zero, Large };

fn small(x: u32) Fail!u32 {
    if (x == 0) return error.Zero;
    if (x > 100) return error.Large;
    return x;
}

/// Passes on the errors of a call, in a wider set.
fn passed(x: u32) (Fail || error{Odd})!u32 {
    const v = try small(x);
    if (v % 2 == 1) return error.Odd;
    return v / 2;
}

/// The result of a call as it is.
fn direct(x: u32) Fail!u32 {
    return small(x);
}

fn checked(io: Io, x: u32) (Io.Cancelable || Fail)!u32 {
    try io.checkCancel();
    const v = try small(x);
    try io.checkCancel();
    return v;
}

fn nothing(x: u32) error{Zero}!void {
    if (x == 0) return error.Zero;
}

fn looped(x: u32) Fail!u32 {
    var i: u32 = x;
    while (i > 100) i -= 7;
    return small(i);
}

fn loaded(p: *const Fail!u32) Fail!u32 {
    return p.*;
}

fn same(r: Fail!u32) Fail!u32 {
    return r;
}

pub fn awaitPassed(io: Io, x: u32) (Fail || error{Odd})!u32 {
    var f = io.async(passed, .{x});
    return f.await(io);
}

pub fn awaitDirect(io: Io, x: u32) Fail!u32 {
    var f = io.async(direct, .{x});
    return f.await(io);
}

pub fn cancelChecked(io: Io, x: u32) u32 {
    var f = io.async(checked, .{ io, x });
    return f.cancel(io) catch 0;
}

pub fn awaitNothing(io: Io, x: u32) error{Zero}!void {
    var f = io.async(nothing, .{x});
    return f.await(io);
}

/// Two futures: the second store comes after the first.
pub fn awaitTwo(io: Io, x: u32) Fail!u32 {
    var a = io.async(small, .{x});
    var b = io.async(direct, .{x});
    const v = a.await(io) catch 1;
    return (try b.await(io)) ^ v;
}

pub fn awaitLooped(io: Io, x: u32) Fail!u32 {
    var f = io.async(looped, .{x});
    return f.await(io);
}

pub fn awaitLoaded(io: Io, p: *const Fail!u32) Fail!u32 {
    var f = io.async(loaded, .{p});
    return f.await(io);
}

pub fn awaitSame(io: Io, r: Fail!u32) Fail!u32 {
    var f = io.async(same, .{r});
    return f.await(io);
}

comptime {
    _ = &awaitPassed;
    _ = &awaitDirect;
    _ = &cancelChecked;
    _ = &awaitNothing;
    _ = &awaitTwo;
    _ = &awaitLooped;
    _ = &awaitLoaded;
    _ = &awaitSame;
}
