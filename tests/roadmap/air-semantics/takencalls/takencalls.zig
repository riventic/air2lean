//! Registry models that the program calls through their address alone (V02, docs/air-semantics.md): each function
//! type below has a model and, but for `Tick`, a function of the program, and no model has a direct call.

const Scale = *const fn (u32, bool) callconv(.c) u32;
const Half = *const fn (f64) callconv(.c) f64;
const Span = *const fn (*const u32, usize) callconv(.c) usize;
const Note = *const fn (*u32, i16) callconv(.c) void;
const Tick = *const fn () callconv(.c) u64;

extern fn ext_scale(x: u32, up: bool) callconv(.c) u32;
extern fn ext_half(x: f64) callconv(.c) f64;
extern fn ext_span(p: *const u32, n: usize) callconv(.c) usize;
extern fn ext_note(p: *u32, d: i16) callconv(.c) void;
extern fn ext_tick() callconv(.c) u64;

pub const Ops = struct { scale: Scale, half: Half, span: Span, note: Note, tick: Tick };

fn scaleHere(x: u32, up: bool) callconv(.c) u32 {
    return if (up) x +% x else x;
}
fn halfHere(x: f64) callconv(.c) f64 {
    return x * 0.5;
}
fn spanHere(p: *const u32, n: usize) callconv(.c) usize {
    return if (p.* == 0) 0 else n;
}
fn noteHere(p: *u32, d: i16) callconv(.c) void {
    if (d < 0) p.* = 0;
}

const outside: Ops = .{ .scale = &ext_scale, .half = &ext_half, .span = &ext_span, .note = &ext_note, .tick = &ext_tick };
const inside: Ops = .{ .scale = &scaleHere, .half = &halfHere, .span = &spanHere, .note = &noteHere, .tick = &ext_tick };

pub fn scale(o: *const Ops, x: u32) u32 {
    return o.scale(x, true) ^ o.scale(x, false);
}
pub fn half(o: *const Ops, x: f64) f64 {
    return o.half(x);
}
pub fn span(o: *const Ops, p: *const u32, n: usize) usize {
    return o.span(p, n);
}
pub fn note(o: *const Ops, p: *u32, d: i16) u32 {
    o.note(p, d);
    return p.*;
}
pub fn tick(o: *const Ops) u64 {
    return o.tick() ^ 1;
}
pub fn repeat(f: Scale, x: u32, n: u8) u32 {
    var y = x;
    var i: u8 = 0;
    while (i < n) : (i += 1) y = f(y, i == 0);
    return y;
}
pub fn pick(here: bool, x: u32) u32 {
    return scale(if (here) &inside else &outside, x);
}

comptime {
    _ = &half;
    _ = &span;
    _ = &note;
    _ = &tick;
    _ = &repeat;
    _ = &pick;
}
