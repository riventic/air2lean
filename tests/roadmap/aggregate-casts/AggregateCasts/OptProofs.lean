import AggregateCasts.OptPointers

/-!
# Optional-pointer conversions on the 0.17.1 export

`AggregateCasts.OptPointers` is the translation of `air-opt/0.17.1`, the patched 0.17.1
compiler's export of `opt_pointers.zig`; the 0.16.0, 0.15.2 and 0.14.1 exports translate to the
same text apart from the profile header (`check.sh`), so these theorems hold for every version.
0.17.1 writes `@intFromPtr`, `@ptrFromInt` and `@ptrCast` with their own tags (`int_from_ptr`,
`ptr_from_int`, `ptr_cast`), which `Air2Lean/Air/Canon.lean` renames to `bitcast`; the compiler
adds the null and alignment checks of ReleaseSafe (`docs/aggregate-casts.md`).
-/

open AggregateCasts.OptPointers Zig

namespace AggregateCastsOptClients

/-- `@intFromPtr` of null is 0, in every memory. -/
theorem optAddr_null (m : Mem) : (optAddr none).run m = pure (0, m) := rfl

/-- `@ptrFromInt(0)` to `?*u32` is null. -/
theorem optFromAddr_zero (m : Mem) : (optFromAddr 0).run m = pure (none, m) := rfl

/-- `@ptrFromInt` of an address that is not a multiple of 4 panics (ReleaseSafe's check). -/
theorem optFromAddr_misaligned (m : Mem) : (optFromAddr 0x1001).run m = throw .panic := rfl

/-- `@ptrCast` of a null `?*u32` to `*u32` panics. -/
theorem optUnwrap_null (m : Mem) : (optUnwrap none).run m = throw .panic := rfl

/-- `@ptrCast(@alignCast(p))` of a null `?*u8` panics. -/
theorem optAlignUnwrap_null (m : Mem) : (optAlignUnwrap none).run m = throw .panic := rfl

/-- Wrapping `*u32` as `?*u32` is never null. -/
theorem ptrWrap_some (p : Ptr) (m : Mem) : (ptrWrap p).run m = pure (some p, m) := rfl

/-- The unwrap tests the address first (`cmp_neq addr 0`, then the `castToNull` panic): a
pointer whose address is not 0 mod 2^64 is returned unchanged. -/
theorem optUnwrap_some (p : Ptr) (m : Mem) (a : Int)
    (hp : (ptrAddr p).run m = pure (a, m)) (ha : BitVec.ofInt 64 a ≠ 0#64) :
    (optUnwrap (some p)).run m = pure (p, m) := by
  have ha' : (BitVec.ofInt 64 a = 0#64) = False := eq_false ha
  simp [optUnwrap, Zig.callM, Zig.optPtrAddr, hp, Zig.optPtrUnwrap, ha']

/-- Wrap then unwrap is the pointer, for a pointer with a nonzero address. -/
theorem wrap_unwrap (p : Ptr) (m : Mem) (a : Int)
    (hp : (ptrAddr p).run m = pure (a, m)) (ha : BitVec.ofInt 64 a ≠ 0#64) :
    (ptrWrap p >>= optUnwrap).run m = pure (p, m) := by
  simp [StateT.run_bind, ptrWrap_some, optUnwrap_some p m a hp ha]

/-- `@ptrFromInt` of a nonzero aligned address outside every block, then `@intFromPtr`, gives the
address back (here in the program's start memory, which has no block). -/
theorem optFromAddr_optAddr :
    (do optAddr (← optFromAddr 0x1000)).run (mem0 .fresh) = pure (0x1000, mem0 .fresh) := rfl

end AggregateCastsOptClients
