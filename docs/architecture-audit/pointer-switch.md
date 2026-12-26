# A `switch` on a pointer compared blocks, not addresses (2026-12-26)

Found while the AIR semantics got its arm for pointer selectors (V01). This is a wrong model: the
generated code took another case than the native code. It was reachable on `main`.

## Counterexample

```zig
var a: [4]u8 = undefined;
var b: u8 = undefined;

fn which(p: *const u8) u8 {
    return switch (p) {
        &b => 1,
        else => 2,
    };
}
```

- Native: `switch_br` on a pointer is an integer comparison of addresses. Where the linker places `b`
  right after `a`, `which(@ptrCast(@as([*]u8, &a) + 4))` returns 1. A pointer without a block at `b`'s
  address (one that `@ptrFromInt` gave) also returns 1.
- Generated code before the fix: `if p0 == ⟨some 1, 0⟩ then …`, the equality of the structure
  `Zig.Ptr`. The block ids differ, so it returns 2 in every placement, and `which` was provably 2 for
  that argument.

`p == &b` in the same function compared addresses (`Zig.ptrEqAddr`, MM-4,
[address-placement.md](../address-placement.md#pointer-equality)).

## Cause and fix

`lowerSwitchChain` (`Air2Lean/Emit.lean`) compared each item with `==`. A packed selector had its own
comparison, a pointer had none. `addrPtr` now decides for `==`, `!=` and `switch` which types compare
by address, and the chain calls `Zig.ptrEqAddr`. A function with a pointer selector already runs in
`Zig.MemM` (`Func.usesMemoryAt`), so no signature changes. Labeled switches on pointers stay rejected
(`checkDispatchScopes`).

## Regression

- `tests/roadmap/dispatch`: `pointerSwitch` runs the generated `switch` on a pointer into a block, one
  past it, and two without a block; the mutant `pointer_switch_by_block` restores the old comparison.
- `tests/roadmap/air-semantics/SemArms.lean`: `flow.switch.ptr.*` and `flow.dispatch.ptr`; the mutant
  `switch-pointer-by-block`.
