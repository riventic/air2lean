//! Operations on an `undefined` pointer (`Zig.Ptr.isUndef`), in pairs: `undef*` passes `undefined`,
//! `real*` a pointer to `cell` (the control). An operation that depends on the pointer's address or on
//! whether it is null has no result for `undefined` (`.unspecified`): native builds go on with some
//! value (`observe_native.zig`). A copy, a cast, an offset or a conversion to `?*T` does not look at
//! the pointer: `carried` returns.
const Pair = struct { a: u32, b: u32 };
var cell: Pair = .{ .a = 1, .b = 2 };
var other: u32 = 3;
var items: [2]u32 = .{ 4, 5 };

noinline fn isSet(p: *u32) bool {
    const o: ?*u32 = p;
    return o != null;
}
noinline fn isNull(p: *u32) bool {
    const o: ?*u32 = p;
    return o == null;
}
noinline fn unwraps(p: *u32) bool {
    const o: ?*u32 = p;
    return if (o) |_| true else false;
}
noinline fn sliceSet(p: [*]u32) bool {
    const o: ?[]u32 = p[0..2];
    return o != null;
}
noinline fn inMemory(o: *?*u32, p: *u32) bool {
    o.* = p;
    return o.* != null;
}
noinline fn setInMemory(p: *u32) bool {
    var o: ?*u32 = null;
    return inMemory(&o, p);
}
noinline fn cIsNull(p: *u32) bool {
    const c: [*c]u32 = p;
    return c == null;
}
noinline fn equal(p: *u32) bool {
    return p == &other;
}
noinline fn optEqual(p: *u32) bool {
    const o: ?*u32 = p;
    const q: ?*u32 = &other;
    return o == q;
}
noinline fn below(p: *u32) bool {
    const c: [*c]u32 = p;
    const d: [*c]u32 = &other;
    return c < d;
}
noinline fn addressBit(p: *u32) bool {
    return @intFromPtr(p) & 4 == 0;
}
noinline fn fieldBit(p: *Pair) bool {
    return @intFromPtr(&p.b) & 4 == 0;
}
noinline fn itemSet(p: [*]u32) bool {
    const o: ?*u32 = &p[1];
    return o != null;
}
// A compare-exchange whose expected value is the pointer that the word holds.
inline fn exchangeOf(p: *u32) bool {
    var word: *u32 = p;
    return @cmpxchgStrong(*u32, &word, p, &other, .seq_cst, .seq_cst) == null;
}
noinline fn exchange(p: *u32) bool {
    return exchangeOf(p);
}
// Its only caller passes `undefined`, so LLVM makes the stored and the expected value two uses of it.
noinline fn exchangeOnce(p: *u32) bool {
    return exchangeOf(p);
}
noinline fn carry(p: *Pair) u32 {
    const q: *u32 = &p.b;
    const o: ?*u32 = q;
    const c: [*c]u32 = q;
    const many: [*]u32 = @ptrCast(q);
    _ = .{ o, c, many[1..2] };
    return 7;
}

export fn undefIsSet() bool {
    return isSet(undefined);
}
export fn realIsSet() bool {
    return isSet(&cell.a);
}
export fn undefIsNull() bool {
    return isNull(undefined);
}
export fn realIsNull() bool {
    return isNull(&cell.a);
}
export fn undefUnwraps() bool {
    return unwraps(undefined);
}
export fn realUnwraps() bool {
    return unwraps(&cell.a);
}
export fn undefSliceSet() bool {
    return sliceSet(undefined);
}
export fn realSliceSet() bool {
    return sliceSet(&items);
}
export fn undefSetInMemory() bool {
    return setInMemory(undefined);
}
export fn realSetInMemory() bool {
    return setInMemory(&cell.a);
}
export fn undefCIsNull() bool {
    return cIsNull(undefined);
}
export fn realCIsNull() bool {
    return cIsNull(&cell.a);
}
export fn undefEqual() bool {
    return equal(undefined);
}
export fn realEqual() bool {
    return equal(&other);
}
export fn undefOptEqual() bool {
    return optEqual(undefined);
}
export fn realOptEqual() bool {
    return optEqual(&other);
}
export fn undefBelow() bool {
    return below(undefined);
}
export fn realBelow() bool {
    return below(&other);
}
export fn undefAddressBit() bool {
    return addressBit(undefined);
}
export fn realAddressBit() bool {
    return addressBit(&cell.a) != addressBit(&cell.b);
}
export fn undefFieldBit() bool {
    return fieldBit(undefined);
}
export fn realFieldBit() bool {
    return fieldBit(&cell) != addressBit(&cell.a);
}
export fn undefItemSet() bool {
    return itemSet(undefined);
}
export fn realItemSet() bool {
    return itemSet(&items);
}
export fn undefExchange() bool {
    return exchangeOnce(undefined);
}
export fn realExchange() bool {
    return exchange(&cell.a);
}
export fn undefCarry() bool {
    return carry(undefined) == 7;
}
export fn realCarry() bool {
    return carry(&cell) == 7;
}

// An item of a local array with undefined items: `undef*` reads an undefined item, `real*` a defined
// one. Zig 0.14.1 and 0.15.2 load the whole array, check the index and then take the item out of the
// loaded value; the other items do not matter.
noinline fn arrayItem(i: usize) bool {
    var a: [4]u32 = undefined;
    a[0] = 5;
    a[1] = 7;
    return a[i] == 7;
}
// The index is itself such an item, read behind the load of `a`.
noinline fn itemOfItem(i: usize) bool {
    var a: [4]u32 = undefined;
    var b: [4]u8 = undefined;
    a[1] = 7;
    b[0] = 1;
    b[1] = 2;
    return a[b[i]] == 7;
}
export fn undefArrayItem() bool {
    return arrayItem(2);
}
export fn realArrayItem() bool {
    return arrayItem(1);
}
export fn undefItemOfItem() bool {
    return itemOfItem(1);
}
export fn realItemOfItem() bool {
    return itemOfItem(0);
}
