//! P04: a finite map from `u8` keys to `u32` values as an interface (docs/interfaces.md): `Map`
//! is a context pointer and two function pointers, `getFn` and `putFn`, which the caller
//! supplies. Two implementations, `Direct` (a flag and a value per key) and `Bits` (a word of
//! present bits and a value per key), and two clients, `swap` and `bump`, that use only the
//! interface. The contract of the two functions is the library's finite-map contract
//! (ZigLean/Sep/Iface/MapIface.lean): `get` returns the key's value, `put` stores it or fails, and
//! never fails for a key that is present. Every index and every add is checked (ReleaseSafe): the
//! proofs show that no check fails.

pub const Map = struct {
    ptr: *anyopaque,
    getFn: *const fn (*anyopaque, u8) ?u32,
    putFn: *const fn (*anyopaque, u8, u32) bool,

    /// The value of `k`, or null when `k` has none.
    pub fn get(m: Map, k: u8) ?u32 {
        return m.getFn(m.ptr, k);
    }

    /// Stores `v` at `k`; false (and no change) when there is no room for `k`.
    pub fn put(m: Map, k: u8, v: u32) bool {
        return m.putFn(m.ptr, k, v);
    }
};

/// Client 1: exchanges the values of `a` and `b`; false (and no change) when one has none. The
/// two keys are present, so neither `put` can fail.
pub fn swap(m: Map, a: u8, b: u8) bool {
    const va = m.get(a) orelse return false;
    const vb = m.get(b) orelse return false;
    if (!m.put(a, vb)) unreachable;
    if (!m.put(b, va)) unreachable;
    return true;
}

/// Client 2: adds one to the value of `k` (an absent key counts as 0), wrapping around.
pub fn bump(m: Map, k: u8) bool {
    const v = m.get(k) orelse 0;
    return m.put(k, v +% 1);
}

/// A flag and a value per key below the capacity `present.len` (`vals.len` is the same).
pub const Direct = struct {
    present: []bool,
    vals: []u32,

    fn get(ctx: *anyopaque, k: u8) ?u32 {
        const d: *Direct = @ptrCast(@alignCast(ctx));
        if (k >= d.present.len) return null;
        if (!d.present[k]) return null;
        return d.vals[k];
    }

    fn put(ctx: *anyopaque, k: u8, v: u32) bool {
        const d: *Direct = @ptrCast(@alignCast(ctx));
        if (k >= d.present.len) return false;
        d.present[k] = true;
        d.vals[k] = v;
        return true;
    }

    pub fn map(d: *Direct) Map {
        return .{ .ptr = d, .getFn = get, .putFn = put };
    }
};

/// The second implementation: bit `k` of `mask` says whether key `k` is present, for the keys
/// below the capacity `min(64, vals.len)`.
pub const Bits = struct {
    mask: u64,
    vals: []u32,

    fn get(ctx: *anyopaque, k: u8) ?u32 {
        const b: *Bits = @ptrCast(@alignCast(ctx));
        if (k >= 64 or k >= b.vals.len) return null;
        const s: u6 = @intCast(k);
        if (b.mask >> s & 1 == 0) return null;
        return b.vals[k];
    }

    fn put(ctx: *anyopaque, k: u8, v: u32) bool {
        const b: *Bits = @ptrCast(@alignCast(ctx));
        if (k >= 64 or k >= b.vals.len) return false;
        const s: u6 = @intCast(k);
        b.mask |= @as(u64, 1) << s;
        b.vals[k] = v;
        return true;
    }

    pub fn map(b: *Bits) Map {
        return .{ .ptr = b, .getFn = get, .putFn = put };
    }
};

comptime {
    _ = &swap;
    _ = &bump;
    _ = &Direct.map;
    _ = &Bits.map;
}
