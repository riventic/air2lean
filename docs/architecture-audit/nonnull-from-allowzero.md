# A null `*allowzero` pointer became a nonnull pointer (2026-12-23)

Found while proving the translator's pointer rules for V01 (pointer names and casts). This is a
wrong model that says too much: a legal value where the Zig program has illegal behaviour. It was
reachable on `main`, in every supported version.

## Counterexample

```zig
noinline fn arrSlice(p: *allowzero [4]u32) []u32 {
    @setRuntimeSafety(false);
    return p;
}
noinline fn arrOpt(p: *allowzero [4]u32) ?[*]u32 {
    @setRuntimeSafety(false);
    const s: []u32 = arrSlice(p);
    return s.ptr;
}
noinline fn arrIsNull(p: *allowzero [4]u32) bool {
    return arrOpt(p) == null;
}
```

- Native, Zig 0.17.1 and 0.16.0, in Debug, ReleaseSafe and ReleaseFast: `arrIsNull(null)` is `true`.
  The slice's pointer has address 0, which is the byte pattern of a null optional pointer.
- Model: `(arrIsNull Ptr.null).run m = pure (false, m)`, by `rfl`. The slice carried `Ptr.null` as
  if it were a pointer, and the optional was `some Ptr.null`.

`optional_payload_ptr` had the same gap for a `*allowzero ?T` base (`&p.*.?` typed `*T`; Zig 0.16.0
and older, since 0.17.1 types it `*allowzero T`), and `optional_payload_ptr_set` for an optional
without a flag byte (`?*T`). With `zeroAddr(q: *u32) = @intFromPtr(q) == 0` called on that pointer,
the 0.16.0 build modes even disagree (Debug `true`, ReleaseSafe and ReleaseFast `false`): the null
nonnull pointer is illegal behaviour, not a value.

## Cause

Two AIR instructions keep the address of their operand and change its type: `array_to_slice` and
`optional_payload_ptr(_set)`. `Air2Lean/Emit.lean` emitted the operand itself. A `bitcast` between
the same two types already ran `Zig.ptrRequireNonNull`, and the projections with an offset
(`struct_field_ptr`, `ptr_add`, …) already ran `Zig.ptrProjectNonnull`.

## Fix

`FCtx.sameAddrExpr` is the one rule for a pointer whose address is unchanged: from a C/allowzero
base to a nonnullable result it emits `Zig.ptrRequireNonNull` (`.illegal` at address zero),
otherwise the pointer. To a nullable result (`[]allowzero T`) null stays null.

The other conversions from a nullable to a nonnullable pointer were read for the same gap: item,
field and parent projections go through `projectExpr`, `slice` runs `Zig.ptrNonnull`, `bitcast`
runs `Zig.ptrRequireNonNull`, a cast between a nullable and another slice type is rejected, and a
load of zero bytes as a plain pointer is `.unspecified`.

## Found in the same place

A `bitcast` from `*T` to `?*U` emitted the bare pointer. Lean's coercion wrapped it only where the
expected type was known, so a program that compared the result with null generated a file that did
not compile. The cast now emits `some p`, and a `slice` of a `?[*]T` (`@ptrCast` to `?[]T`) maps
it, so null stays null (`optSlice`). This was a fail-closed gap, not a wrong model.

## Checks

`tests/roadmap/null-pointers`: `azArraySlice`, `azArraySliceNullable`, `azOptPayloadPtr` and
`azOptPayloadPtrSet` (generated code at address zero and at a nonzero address), and `arrayNonnull`
exported from all four versions and run at a live address.
