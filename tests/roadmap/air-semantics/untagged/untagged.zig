//! Values of `extern` and `packed` unions in certificates (`Air2Lean/CertUntagged.lean`): in memory, as a parameter, a
//! result, a call's argument, a constant, an item of an array, a field of a struct and a payload, a read and a write of
//! each kind of field, `==` and `@bitCast`. `untagged_certificates.py` elaborates the certificates.
const builtin = @import("builtin");

const Parts = extern struct { lo: u16, hi: u16 };
const Word = extern union { n: u32, f: f32, b: [4]u8, s: Parts };
const Addr = extern union { p: *u32, n: usize };
const Mixed = extern union { small: u8, big: u64 };
const Halves = packed struct(u32) { lo: u16, hi: u16 };
const Bits = packed union { u: u32, f: f32, s: Halves };
/// Eight padding bits.
const Odd = packed union { u: u24, i: i24 };
const Box = packed struct(u64) { tag: u32, bits: Bits };
const Rec = struct { id: u32, w: Word, o: Odd };

// Memory.
pub noinline fn loadWord(p: *const Word) Word {
    return p.*;
}
pub noinline fn storeWord(p: *Word, w: Word) void {
    p.* = w;
}
pub noinline fn loadBits(p: *const Bits) Bits {
    return p.*;
}
pub noinline fn storeBits(p: *Bits, b: Bits) void {
    p.* = b;
}
pub noinline fn loadOdd(p: *const Odd) Odd {
    return p.*;
}
pub noinline fn storeOdd(p: *Odd, o: Odd) void {
    p.* = o;
}
pub noinline fn itemWord(p: [*]const Word, i: usize) Word {
    return p[i];
}
pub noinline fn itemOdd(s: []Odd, i: usize, o: Odd) void {
    s[i] = o;
}
pub noinline fn fillWords(p: *[4]Word, w: Word) void {
    @memset(p, w);
}

// A read of each kind of field.
pub noinline fn wordInt(w: Word) u32 {
    return w.n;
}
pub noinline fn wordFloat(w: Word) f32 {
    return w.f;
}
pub noinline fn wordByte(w: Word, i: u2) u8 {
    return w.b[i];
}
pub noinline fn wordPart(w: Word) u16 {
    return w.s.hi;
}
pub noinline fn throughAddr(a: Addr) u32 {
    return a.p.*;
}
pub noinline fn addrInt(a: Addr) usize {
    return a.n;
}
pub noinline fn bitsInt(b: Bits) u32 {
    return b.u;
}
pub noinline fn bitsFloat(b: Bits) f32 {
    return b.f;
}
pub noinline fn bitsPart(b: Bits) u16 {
    return b.s.hi;
}
pub noinline fn oddSigned(o: Odd) i24 {
    return o.i;
}

// `union_init`, and a write of a field.
pub noinline fn makeWord(n: u32) Word {
    const w = Word{ .n = n };
    return w;
}
pub noinline fn makeParts(lo: u16, hi: u16) Word {
    const s = Parts{ .lo = lo, .hi = hi };
    const w = Word{ .s = s };
    return w;
}
/// The seven bytes after the field are undefined.
pub noinline fn makeSmall(v: u8) Mixed {
    const m = Mixed{ .small = v };
    return m;
}
pub noinline fn makeAddr(p: *u32) Addr {
    const a = Addr{ .p = p };
    return a;
}
pub noinline fn makeBits(f: f32) Bits {
    const b = Bits{ .f = f };
    return b;
}
pub noinline fn makeOdd(v: u24) Odd {
    const o = Odd{ .u = v };
    return o;
}
pub noinline fn setWord(w: Word, hi: u16) Word {
    var r = w;
    r.s.hi = hi;
    return r;
}
/// Refused: the pointer to the field puts the local in memory in the semantics, and the translator has a register.
pub noinline fn setBits(b: Bits, v: u32) Bits {
    var r = b;
    r.u = v;
    return r;
}

// Constants.
pub noinline fn constWord(second: bool) Word {
    const a = Word{ .n = 0x01020304 };
    const b = Word{ .s = .{ .lo = 5, .hi = 6 } };
    return if (second) b else a;
}
pub noinline fn constSmall() Mixed {
    const m = Mixed{ .small = 7 };
    return m;
}
pub noinline fn constBits(second: bool) Bits {
    const a = Bits{ .f = 1.5 };
    const b = Bits{ .s = .{ .lo = 5, .hi = 6 } };
    return if (second) b else a;
}
pub noinline fn constOdd() Odd {
    return .{ .i = -2 };
}
pub noinline fn constRec(p: *Rec) void {
    p.* = .{ .id = 3, .w = .{ .n = 4 }, .o = .{ .u = 5 } };
}
pub noinline fn constWords() [2]Word {
    const r = [2]Word{ .{ .n = 1 }, .{ .b = .{ 1, 2, 3, 4 } } };
    return r;
}
pub noinline fn constOdds(p: *[2]Odd) void {
    p.* = .{ .{ .u = 1 }, .{ .i = -2 } };
}
/// A union in a struct in an array, and in an optional.
pub noinline fn constRecs(i: u1) [2]Rec {
    const r = [2]Rec{ .{ .id = i, .w = .{ .n = 4 }, .o = .{ .u = 5 } }, .{ .id = 6, .w = .{ .f = 1 }, .o = .{ .i = -7 } } };
    return r;
}
pub noinline fn constMaybe(p: *?Word, set: bool) ?Word {
    const r: ?Word = .{ .b = .{ 1, 2, 3, 4 } };
    p.* = r;
    return if (set) r else null;
}
pub noinline fn constArgument() u32 {
    return wordInt(.{ .n = 9 }) +% bitsInt(.{ .u = 8 });
}

// In other values.
pub noinline fn rec(id: u32, w: Word, o: Odd) Rec {
    const r = Rec{ .id = id, .w = w, .o = o };
    return r;
}
pub noinline fn recWord(r: Rec) Word {
    return r.w;
}
pub noinline fn recOdd(p: *const Rec) i24 {
    return p.o.i;
}
pub noinline fn loadRec(p: *const Rec) Rec {
    return p.*;
}
pub noinline fn words(a: Word, b: Word) [2]Word {
    const r = [2]Word{ a, b };
    return r;
}
pub noinline fn ofWords(a: [2]Word, i: u1) Word {
    return a[i];
}
pub noinline fn maybe(n: u32) ?Word {
    const w = Word{ .n = n };
    return if (n == 0) null else w;
}
pub noinline fn orOther(m: ?Bits, b: Bits) Bits {
    return m orelse b;
}
pub noinline fn tried(o: Odd, bad: bool) error{Bad}!Odd {
    if (bad) return error.Bad;
    return o;
}
pub noinline fn box(tag: u32, b: Bits) Box {
    const r = Box{ .tag = tag, .bits = b };
    return r;
}
pub noinline fn boxBits(b: Box) Bits {
    return b.bits;
}
pub noinline fn boxStore(p: *Box, b: Bits) void {
    p.bits = b;
}
pub noinline fn boxLoad(p: *const Box) Bits {
    return p.bits;
}
pub noinline fn viaCall(p: *const Word, n: u32) u32 {
    return wordInt(makeWord(n)) +% wordInt(loadWord(p));
}

// `@bitCast`.
pub noinline fn bitsOfInt(v: u32) Bits {
    return @bitCast(v);
}
pub noinline fn oddOfInt(v: u24) Odd {
    return @bitCast(v);
}
pub noinline fn bitsOfStruct(s: Halves) Bits {
    return @bitCast(s);
}
pub noinline fn structOfBits(b: Bits) Halves {
    return @bitCast(b);
}
pub noinline fn floatOfBits(b: Bits) f32 {
    return @bitCast(b);
}
pub noinline fn boxOfInt(v: u64) Box {
    return @bitCast(v);
}
pub noinline fn intOfBox(b: Box) u64 {
    return @bitCast(b);
}
pub noinline fn intOfBits(b: Bits) u32 {
    return @bitCast(b);
}
/// Through the bytes, up to Zig 0.16.
pub noinline fn wordOfInt(v: u32) Word {
    return @bitCast(v);
}
pub noinline fn intOfWord(w: Word) u32 {
    return @bitCast(w);
}
pub noinline fn partsOfWord(w: Word) Parts {
    return @bitCast(w);
}

// `==` and `switch`, from Zig 0.16 on.
pub noinline fn equal(a: Bits, b: Bits) bool {
    return a == b;
}
pub noinline fn differ(a: Odd, v: u24) bool {
    const b = Odd{ .u = v };
    return a != b;
}
pub noinline fn isConst(a: Bits) bool {
    return a == Bits{ .u = 77 };
}
pub noinline fn chosen(a: Bits) u8 {
    return switch (a) {
        Bits{ .u = 1 } => 1,
        Bits{ .f = 2 }, Bits{ .s = .{ .lo = 5, .hi = 6 } } => 2,
        else => 0,
    };
}

/// Refused: the items of a view hold no pointer's bytes, which those of an untagged union can be.
pub noinline fn viewed(s: []const Word, i: usize) u32 {
    return s[i].n;
}

export fn roots() void {
    _ = &loadWord;
    _ = &storeWord;
    _ = &loadBits;
    _ = &storeBits;
    _ = &loadOdd;
    _ = &storeOdd;
    _ = &itemWord;
    _ = &itemOdd;
    _ = &fillWords;
    _ = &wordFloat;
    _ = &wordByte;
    _ = &wordPart;
    _ = &throughAddr;
    _ = &addrInt;
    _ = &bitsFloat;
    _ = &bitsPart;
    _ = &oddSigned;
    _ = &makeParts;
    _ = &makeSmall;
    _ = &makeAddr;
    _ = &makeBits;
    _ = &makeOdd;
    _ = &setWord;
    _ = &setBits;
    _ = &constWord;
    _ = &constSmall;
    _ = &constBits;
    _ = &constOdd;
    _ = &constRec;
    _ = &constWords;
    _ = &constOdds;
    _ = &constRecs;
    _ = &constMaybe;
    _ = &constArgument;
    _ = &rec;
    _ = &recWord;
    _ = &recOdd;
    _ = &loadRec;
    _ = &words;
    _ = &ofWords;
    _ = &maybe;
    _ = &orOther;
    _ = &tried;
    _ = &box;
    _ = &boxBits;
    _ = &boxStore;
    _ = &boxLoad;
    _ = &viaCall;
    _ = &bitsOfInt;
    _ = &oddOfInt;
    _ = &bitsOfStruct;
    _ = &structOfBits;
    _ = &floatOfBits;
    _ = &boxOfInt;
    _ = &intOfBox;
    _ = &intOfBits;
    _ = &viewed;
    if (builtin.zig_version.minor <= 16) {
        _ = &wordOfInt;
        _ = &intOfWord;
        _ = &partsOfWord;
    }
    if (builtin.zig_version.minor >= 16) {
        _ = &equal;
        _ = &differ;
        _ = &isConst;
        _ = &chosen;
    }
}
