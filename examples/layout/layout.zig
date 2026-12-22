//! M20: casts (`@intFromPtr`, `@ptrFromInt`, `@ptrCast`, `@constCast`, `@volatileCast`,
//! `@alignCast`), `@fieldParentPtr`, `packed` and `extern` structs, function pointers, tagged,
//! bare, `extern` and `packed` unions and error unions in memory, `noreturn` in memory (`?noreturn`,
//! `E!noreturn`), and a write to a `const` global.

pub const Point = struct {
    x: u32,
    y: u32,
};

/// Two pointers are equal iff their addresses are (`@intFromPtr`).
pub fn addrEq(a: *const u32, b: *const u32) bool {
    return @intFromPtr(a) == @intFromPtr(b);
}

/// A pointer through its own address and back (`@intFromPtr` then `@ptrFromInt`): the identity.
pub fn ptrRoundTrip(p: *u32) *u32 {
    return @ptrFromInt(@intFromPtr(p));
}

/// The pointer at address `a` (`@ptrFromInt`; panics `castToNull` if `a` is 0,
/// `incorrectAlignment` if `a` is not a multiple of 4). A non-panicking `@ptrFromInt` is already
/// exercised through `ptrRoundTrip`: a valid address here would need a real allocation, since the
/// diff-test harness reads back the pointee.
pub fn ptrFromAddr(a: usize) *u32 {
    return @ptrFromInt(a);
}

/// `p` viewed as `const` (`@ptrCast`).
pub fn asConst(p: *u32) *const u32 {
    return @ptrCast(p);
}

/// `p` with `const` removed (`@constCast`).
pub fn dropConst(p: *const u32) *u32 {
    return @constCast(p);
}

/// `p` viewed as `volatile` (`@volatileCast`).
pub fn asVolatile(p: *u32) *volatile u32 {
    return @volatileCast(p);
}

/// `p` re-aligned to 4 (`@alignCast`; panics `incorrectAlignment` if `p`'s address is not a
/// multiple of 4).
pub fn align4(p: *align(1) u32) *align(4) u32 {
    return @alignCast(p);
}

/// The `Point` that has `xp` as its `x` field (`@fieldParentPtr`).
pub fn parentOfX(xp: *u32) *Point {
    return @fieldParentPtr("x", xp);
}

/// The `Point` that has `yp` as its `y` field.
pub fn parentOfY(yp: *u32) *Point {
    return @fieldParentPtr("y", yp);
}

/// A flags register: 8 bits, first field in the lowest bit.
pub const Flags = packed struct(u8) {
    ready: bool,
    err: bool,
    mode: u2,
    count: u4,
};

/// The byte of `f` (`@bitCast` of a packed struct).
pub fn flagsToByte(f: Flags) u8 {
    return @bitCast(f);
}

/// The flags of `b`.
pub fn byteToFlags(b: u8) Flags {
    return @bitCast(b);
}

/// `b` with its `mode` bits set to `m`.
pub fn setMode(b: u8, m: u2) u8 {
    var f: Flags = @bitCast(b);
    f.mode = m;
    return @bitCast(f);
}

/// Add 1 to `p.count`, wrapping (a bit-pointer read and write through memory).
pub fn incCount(p: *Flags) void {
    p.count +%= 1;
}

/// `p.ready and !p.err`.
pub fn isOk(p: *const Flags) bool {
    return p.ready and !p.err;
}

/// A mode of 2 bits: 3 has no name.
pub const Mode = enum(u2) { off, low, high };

/// A control byte with an enum field.
pub const Ctl = packed struct(u8) {
    on: bool,
    mode: Mode,
    level: u5,
};

/// The mode plus the level of `b` (`@bitCast` to a packed struct with an enum field). A mode of
/// 3 has no name: illegal behaviour, not checked.
pub fn ctlSum(b: u8) u8 {
    const c: Ctl = @bitCast(b);
    return @as(u8, @intFromEnum(c.mode)) + c.level;
}

/// The mode of `p.*`, read through a bit-pointer.
pub fn ctlMode(p: *const Ctl) u8 {
    return @intFromEnum(p.mode);
}

/// A `bool` vector in memory: lane `i` is bit `i` of the byte, the high 4 bits are padding.
/// Lane `i` is set if byte `i` of `a` is above 0x7f.
pub fn maskStore(p: *@Vector(4, bool), a: u32) u32 {
    const v: @Vector(4, u32) = .{ a & 0xff, (a >> 8) & 0xff, (a >> 16) & 0xff, a >> 24 };
    p.* = v > @as(@Vector(4, u32), @splat(0x7f));
    const m = p.*;
    const one: @Vector(4, u32) = @splat(1);
    const zero: @Vector(4, u32) = @splat(0);
    return @reduce(.Add, @select(u32, m, one, zero));
}

/// The number of set lanes of the `bool` vector at `p`. A set padding bit gives no value.
pub fn maskCount(p: *const @Vector(4, bool)) u32 {
    const m = p.*;
    const one: @Vector(4, u32) = @splat(1);
    const zero: @Vector(4, u32) = @splat(0);
    return @reduce(.Add, @select(u32, m, one, zero));
}

/// Lanes of a vector in memory through lane pointers: `r[2] = x`, then `r[1] +% r[2]`.
pub fn laneSet(r: *@Vector(4, u32), x: u32) u32 {
    r[2] = x;
    return r[1] +% r[2];
}

/// A packed struct of 6 bits: the high 2 bits of its byte are padding.
pub const Pair = packed struct(u6) {
    lo: u3,
    hi: u3,
};

/// Store `bits` at `p`, add 1 to `p.hi`, wrapping, then read `p.lo` (bit-pointer accesses to a
/// byte with undefined padding bits).
pub fn bumpPair(p: *Pair, bits: u6) u3 {
    p.* = @bitCast(bits);
    p.hi +%= 1;
    return p.lo;
}

/// A message header in C layout: 8 bytes, `len` at offset 4.
pub const Header = extern struct {
    magic: u32,
    len: u16,
    kind: u8,
    flags: Flags,
};

/// The payload length in the header at the start of `bytes`, or `null` if `bytes` is too short
/// or the magic number is wrong (`@ptrCast` of a byte pointer to an `extern struct`).
pub fn headerLen(bytes: []const u8) ?u16 {
    if (bytes.len < @sizeOf(Header)) return null;
    const h: *align(1) const Header = @ptrCast(bytes.ptr);
    if (h.magic != 0x4C52_4941) return null;
    return h.len;
}

/// The whole header at the start of `bytes` (a load of an `extern struct` through a byte
/// pointer).
pub fn readHeader(bytes: []const u8) Header {
    const h: *align(1) const Header = @ptrCast(bytes.ptr);
    return h.*;
}

/// The bits of the `f32` at `p`, read through a `*const u32` (`@ptrCast`).
pub fn floatBits(p: *const f32) u32 {
    const q: *const u32 = @ptrCast(p);
    return q.*;
}

/// Store `bits` at `p` as a `u32`, then read it back as an `f32`.
pub fn bitsToFloat(p: *f32, bits: u32) f32 {
    const q: *u32 = @ptrCast(p);
    q.* = bits;
    return p.*;
}

fn double(x: u32) u32 {
    return x *% 2;
}

fn square(x: u32) u32 {
    return x *% x;
}

fn succ(x: u32) u32 {
    return x +% 1;
}

/// A global table of function pointers.
const ops = [_]*const fn (u32) u32{ &double, &square, &succ };

/// `ops[i](x)` (an indirect call; panics if `i` is out of bounds).
pub fn applyOp(i: usize, x: u32) u32 {
    return ops[i](x);
}

/// `f(f(x))`: `f` is a runtime function pointer.
fn applyTwice(f: *const fn (u32) u32, x: u32) u32 {
    return f(f(x));
}

/// `square(square(x))` if `sq`, else `double(double(x))`.
pub fn twice(sq: bool, x: u32) u32 {
    return applyTwice(if (sq) &square else &double, x);
}

pub const Rect = struct {
    w: u16,
    h: u16,
};

pub const Shape = union(enum) {
    circle: u32,
    rect: Rect,
    none,
};

/// Store a circle at `p` (a tagged union store).
pub fn setCircle(p: *Shape, r: u32) void {
    p.* = .{ .circle = r };
}

/// `3 * r * r`, `w * h` or 0, wrapping (a tagged union load).
pub fn shapeArea(p: *const Shape) u32 {
    return switch (p.*) {
        .circle => |r| 3 *% r *% r,
        .rect => |q| @as(u32, q.w) *% q.h,
        .none => 0,
    };
}

/// Add 1 to the radius if `p` is a circle (a pointer to the active payload).
pub fn growCircle(p: *Shape) void {
    switch (p.*) {
        .circle => |*r| r.* +%= 1,
        else => {},
    }
}

/// Store the whole union `s` at `p` (one store of a tagged union value: payload and tag), then
/// read it back.
pub fn copyShape(p: *Shape, s: Shape) u32 {
    p.* = s;
    return shapeArea(p);
}

/// A tagged union whose tag is more aligned than its payloads: 8 bytes, the tag at 0 and the
/// payload at 4.
pub const Tagged = union(enum(u32)) {
    byte: u8,
    pair: [2]u8,
};

/// Add `d` to the first byte of the payload through a pointer to the active payload (at byte 4),
/// and return the byte (`.byte`) or the second byte (`.pair`).
pub fn bumpTagged(p: *Tagged, d: u8) u8 {
    switch (p.*) {
        .byte => |*b| {
            b.* +%= d;
            return b.*;
        },
        .pair => |*q| {
            q[0] +%= d;
            return q[1];
        },
    }
}

/// 12 bits: `b` is at bit 4.
pub const Inner = packed struct(u12) {
    a: u4,
    b: u8,
};

/// 16 bits: `mid` is at bit 4, so `mid.b` is at bit 8, a whole byte.
pub const Outer = packed struct(u16) {
    lo: u4,
    mid: Inner,
};

/// Add `d` to the `b` field of the `Inner` that `q` points to.
fn bumpB(q: anytype, d: u8) void {
    const r = &q.b;
    r.* +%= d;
}

/// Store `bits` at `o`, add `d` to `o.mid.b` through a pointer to `o.mid` (a bit-pointer at
/// bit 4), then read `o` back. A pointer to `b` behind it is at bit 8 of the host: a bit-pointer
/// from 0.16.0, a byte pointer to byte 1 before (the compiler's
/// `Type.packedStructFieldPtrInfo`).
pub fn bumpInner(o: *Outer, bits: u16, d: u8) u16 {
    o.* = @bitCast(bits);
    bumpB(&o.mid, d);
    return @bitCast(o.*);
}

pub const ParseError = error{ Empty, TooBig };

fn digit(c: u8) ParseError!u8 {
    if (c == 0) return error.Empty;
    if (c > 9) return error.TooBig;
    return c;
}

/// Add 1 to the payload of `r`, if it has one.
fn bump(r: *ParseError!u8) void {
    if (r.*) |*v| v.* +%= 1 else |_| {}
}

/// `digit(c) + 1`, or 100 for `error.Empty` and 200 for `error.TooBig` (an error union in a
/// memory block).
pub fn bumpDigit(c: u8) u8 {
    var r = digit(c);
    bump(&r);
    return r catch |e| switch (e) {
        error.Empty => 100,
        error.TooBig => 200,
    };
}

/// A bare union. In `ReleaseSafe` it has a hidden tag: a read of a field that is not active
/// panics.
pub const Num = union {
    int: u32,
    small: u8,
};

/// Store `v` in `p.int` if `big`, else its low byte in `p.small`.
pub fn setNum(p: *Num, big: bool, v: u32) void {
    p.* = if (big) .{ .int = v } else .{ .small = @truncate(v) };
}

/// `p.int` (panics if `small` is active).
pub fn numInt(p: *const Num) u32 {
    return p.int;
}

/// `setNum`, then `numInt`: `v` if `big`, else a panic.
pub fn numRoundTrip(big: bool, v: u32) u32 {
    var n: Num = undefined;
    setNum(&n, big, v);
    return numInt(&n);
}

/// An `extern` union: all fields start at byte 0, and a read of a field reads those bytes.
pub const Word = extern union {
    int: u32,
    half: u16,
    bytes: [4]u8,
};


fn wordOf(v: u32) Word {
    return .{ .int = v };
}

/// A small struct returned by value: the result goes through the return pointer (AIR `ret_ptr`,
/// two field stores, `ret_load`) at every supported Zig version.
pub const Rec = struct { a: u32, b: u8 };

pub fn mkRec(a: u32, b: u8) Rec {
    return .{ .a = a, .b = b };
}

/// `mkRec`'s fields combined (wrapping): the one corpus function whose callee ends in `ret_load`.
pub fn useRec(a: u32, b: u8) u32 {
    const r = mkRec(a, b);
    return r.a +% r.b;
}

/// The low half of `v` (a `Word` returned by value, read through `half`).
pub fn wordHalf(v: u32) u16 {
    return wordOf(v).half;
}

/// Byte `i` of `v`, little-endian (`v` in `int`, read through `bytes` of a local).
pub fn wordByte(v: u32, i: u2) u8 {
    var w = wordOf(v);
    const p: *Word = &w;
    return p.bytes[i];
}

/// Write `v` to `p.half`, then read `p.int`: the two high bytes do not change.
pub fn setHalf(p: *Word, v: u16) u32 {
    p.half = v;
    return p.int;
}

/// A `packed` union: every field has the same bit width and starts at bit 0.
pub const Reg = packed union {
    raw: u8,
    signed: i8,
    flags: Flags,
};

/// `v` as an `i8` (`v` in `raw`, read through `signed`).
pub fn regSigned(v: u8) i8 {
    const r: Reg = .{ .raw = v };
    return r.signed;
}

/// Write `f` to `p.flags`, then read `p.raw`.
pub fn setRegFlags(p: *Reg, f: Flags) u8 {
    p.flags = f;
    return p.raw;
}

fn lowByte(w: Word) u8 {
    return w.bytes[0];
}

/// The low byte of `v` (a `Word` built as a call argument: `union_init`).
pub fn wordArg(v: u32) u8 {
    return lowByte(.{ .int = v });
}

/// A `packed` union of 4-bit fields: the high 4 bits of its byte are padding.
pub const Nib = packed union {
    lo: u4,
    signed: i4,
};

fn nibSigned(n: Nib) i4 {
    return n.signed;
}

/// `v` as an `i4` (a `Nib` built as a call argument: `union_init` in 0.14.1 and 0.15.2,
/// `bitcast` in 0.16.0).
pub fn nibArg(v: u4) i4 {
    return nibSigned(.{ .lo = v });
}

/// Write `v` to `p.lo`, then read `p.signed`. After the write, the high 4 bits of `p.*` are
/// undefined.
pub fn setNib(p: *Nib, v: u4) i4 {
    p.lo = v;
    return p.signed;
}

/// A `const` global: its block is read-only.
const table = [_]u32{ 10, 20, 30 };

/// Write `v` to `table[i]` through `@constCast`: illegal behaviour (the model throws
/// `.illegal`).
pub fn writeTable(i: usize, v: u32) u32 {
    const p: *u32 = @constCast(&table[i]);
    p.* = v;
    return table[i];
}

/// A `?noreturn` field (`std.Io.Threaded.Thread.futex_waiter` off the parking-futex targets): it
/// is always null and has no bytes, so it shares its offset with the field after it. 8 bytes.
pub const Waiter = struct {
    next: u32,
    waiter: ?noreturn,
    flag: u8,
};

/// Write all of `p.*`, then an `undefined` over the `?noreturn` field (no bytes), then read it
/// back: `next +% flag`, or 1000 if `waiter` were not null.
pub fn waiterInit(p: *Waiter, n: u32, f: u8) u32 {
    p.* = .{ .next = n, .waiter = null, .flag = f };
    p.waiter = undefined;
    if (p.waiter) |_| return 1000;
    return p.next +% p.flag;
}

/// Copy `src.*` to `dst.*` and return the copy's `flag` if its `waiter` is null (always).
pub fn waiterCopy(dst: *Waiter, src: *const Waiter) u8 {
    dst.* = src.*;
    return if (dst.waiter == null) dst.flag else 0;
}

/// `??noreturn` is a flag byte (null or the inner null); `[3]?noreturn` has no bytes. 2 bytes.
pub const Nest = struct {
    x: ??noreturn,
    w: [3]?noreturn,
    y: u8,
};

/// Store the inner null (`inner`) or null in `p.x`, then read its flag: 2 for the inner null, 1
/// for null, plus `p.y`.
pub fn nestSet(p: *Nest, inner: bool) u8 {
    p.x = if (inner) @as(?noreturn, null) else null;
    p.w[1] = null;
    return (if (p.x != null) @as(u8, 2) else 1) +% p.y;
}

pub const Failure = error{ Alpha, Beta };

/// An error union whose payload is `noreturn` holds an error only: its error code (2 bytes),
/// here at byte 4.
pub const Failed = struct {
    a: u32,
    r: Failure!noreturn,
};

/// Store `error.Alpha` (`alpha`) or `error.Beta` in `p.r`, then read it back: 1 or 2, plus `p.a`.
/// (`if (p.r) |_| … else |e| …` crashes Zig 0.15.2's Sema:
/// docs/upstream/noreturn-error-union-capture.md; tests/roadmap/noreturn-memory has it for the
/// other versions.)
pub fn failedSet(p: *Failed, alpha: bool) u32 {
    p.r = if (alpha) error.Alpha else error.Beta;
    p.r catch |e| return p.a +% @as(u32, switch (e) {
        error.Alpha => 1,
        error.Beta => 2,
    });
}

comptime {
    _ = &addrEq;
    _ = &ptrRoundTrip;
    _ = &ptrFromAddr;
    _ = &asConst;
    _ = &dropConst;
    _ = &asVolatile;
    _ = &align4;
    _ = &parentOfX;
    _ = &parentOfY;
    _ = &flagsToByte;
    _ = &byteToFlags;
    _ = &setMode;
    _ = &incCount;
    _ = &isOk;
    _ = &headerLen;
    _ = &readHeader;
    _ = &floatBits;
    _ = &bitsToFloat;
    _ = &applyOp;
    _ = &twice;
    _ = &setCircle;
    _ = &shapeArea;
    _ = &growCircle;
    _ = &copyShape;
    _ = &bumpTagged;
    _ = &bumpInner;
    _ = &bumpDigit;
    _ = &setNum;
    _ = &numInt;
    _ = &numRoundTrip;
    _ = &wordByte;
    _ = &wordHalf;
    _ = &mkRec;
    _ = &useRec;
    _ = &setHalf;
    _ = &regSigned;
    _ = &setRegFlags;
    _ = &wordArg;
    _ = &nibArg;
    _ = &setNib;
    _ = &bumpPair;
    _ = &writeTable;
    _ = &ctlSum;
    _ = &ctlMode;
    _ = &maskStore;
    _ = &maskCount;
    _ = &laneSet;
    _ = &waiterInit;
    _ = &waiterCopy;
    _ = &nestSet;
    _ = &failedSet;
}
