//! Atomic ops of every kind of the AIR interpreter's arms (`Sem.evalAtomic`), one function per shape:
//! their certificates are equations of trees of sync ops (docs/air-semantics.md §Concurrent functions).
const little = @import("builtin").cpu.arch.endian() == .little;
const L = enum(u8) { red, yellow, green };
const K = packed struct { a: u8, b: u8 };

pub fn loadAcquire(p: *const u32) u32 {
    return @atomicLoad(u32, p, .acquire);
}

pub fn storeRelease(p: *u64, v: u64) void {
    @atomicStore(u64, p, v, .release);
}

/// `unordered` loads and stores have ops of their own.
pub fn loadUnordered(p: *const u16) u16 {
    return @atomicLoad(u16, p, .unordered);
}

pub fn storeUnordered(p: *u16, v: u16) void {
    @atomicStore(u16, p, v, .unordered);
}

pub fn swapSigned(p: *i32, v: i32) i32 {
    return @atomicRmw(i32, p, .Xchg, v, .acq_rel);
}

pub fn addSub(p: *u8, v: u8) u8 {
    return @atomicRmw(u8, p, .Add, v, .monotonic) +% @atomicRmw(u8, p, .Sub, 1, .seq_cst);
}

pub fn bits(p: *u16, v: u16) void {
    _ = @atomicRmw(u16, p, .And, v, .seq_cst);
    _ = @atomicRmw(u16, p, .Nand, v, .seq_cst);
    _ = @atomicRmw(u16, p, .Or, v, .seq_cst);
    _ = @atomicRmw(u16, p, .Xor, v, .seq_cst);
}

/// `.Max` and `.Min` compare by the signedness of the type.
pub fn limits(p: *i8, q: *u8, v: i8, w: u8) void {
    _ = @atomicRmw(i8, p, .Max, v, .seq_cst);
    _ = @atomicRmw(u8, q, .Min, w, .seq_cst);
}

/// An integer with padding bits; its RMW has no model at a big-endian target.
pub fn padded(p: *u24, v: u24) u24 {
    @atomicStore(u24, p, v, .seq_cst);
    if (little) _ = @atomicRmw(u24, p, .Add, 1, .seq_cst);
    return @atomicLoad(u24, p, .seq_cst);
}

pub fn casStrong(p: *u32, old: u32, new: u32) ?u32 {
    return @cmpxchgStrong(u32, p, old, new, .acq_rel, .acquire);
}

/// A CAS loop: the result of a failed exchange is the next expected value.
pub fn addCas(p: *u32, v: u32) u32 {
    var old = @atomicLoad(u32, p, .monotonic);
    while (@cmpxchgWeak(u32, p, old, old +% v, .release, .monotonic)) |seen| old = seen;
    return old;
}

pub fn swapPtr(p: **u32, q: *u32) *u32 {
    return @atomicRmw(*u32, p, .Xchg, q, .acq_rel);
}

/// `null` is a message of an optional pointer.
pub fn takeOpt(p: *?*u32) ?*u32 {
    const old = @atomicLoad(?*u32, p, .acquire);
    @atomicStore(?*u32, p, null, .release);
    return old;
}

pub fn casPtr(p: **u32, old: *u32, new: *u32) bool {
    return @cmpxchgStrong(*u32, p, old, new, .seq_cst, .seq_cst) == null;
}

/// A local whose address escapes, a concurrent callee and one with no atomic op.
pub fn twice(p: *u32) u32 {
    var step: u32 = 1;
    setStep(&step);
    _ = addCas(p, step);
    return addCas(p, step);
}

fn setStep(p: *u32) void {
    p.* +%= 1;
}

pub fn takeFlag(p: *bool) bool {
    if (@atomicLoad(bool, p, .acquire)) return false;
    @atomicStore(bool, p, true, .monotonic);
    return !@atomicRmw(bool, p, .Xchg, true, .acq_rel);
}

/// `null` when this call set the flag.
pub fn casFlag(p: *bool) ?bool {
    return @cmpxchgStrong(bool, p, false, true, .acq_rel, .acquire);
}

pub fn swapTag(p: *L, v: L) L {
    return @atomicRmw(L, p, .Xchg, v, .seq_cst);
}

pub fn addPacked(p: *K) void {
    _ = @atomicRmw(K, p, .Add, .{ .a = 1, .b = 0 }, .seq_cst);
}

comptime {
    _ = &loadAcquire;
    _ = &storeRelease;
    _ = &loadUnordered;
    _ = &storeUnordered;
    _ = &swapSigned;
    _ = &addSub;
    _ = &bits;
    _ = &limits;
    _ = &padded;
    _ = &casStrong;
    _ = &addCas;
    _ = &swapPtr;
    _ = &takeOpt;
    _ = &casPtr;
    _ = &twice;
    _ = &takeFlag;
    _ = &casFlag;
    _ = &swapTag;
    _ = &addPacked;
}
