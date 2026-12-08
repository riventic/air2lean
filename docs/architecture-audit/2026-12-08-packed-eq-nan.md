# Soundness finding: `==` and `switch` on packed values compared Lean structures (L08)

Class: SOUNDNESS (the model gave a definite result where native code gives another). Status:
fixed by `Zig.Packed.eq?` (`ZigLean/Packed.lean`) and its emission (`Air2Lean/Emit.lean`,
`FCtx.packedEqByBits`); regression fixture `tests/roadmap/packed-casts/packed_eq.zig`,
`packed_eq016.zig`. Found by lane l08-packed's gap list (2026-12-08).

## Finding

Zig compares packed values by their backing integers: `==`/`!=` of a packed struct (0.14.1 and
later), of a packed union (0.16.0 and later), and the items of a `switch` on a packed struct
(0.16.0 and later). The translator emitted Lean's structural equality (`a == b` of the generated
structure, `DecidableEq`). That compares something else in three cases:

1. **A NaN field.** The model holds every NaN an operation makes as the canonical quiet NaN
   (`Float.nan`, f16 `0x7e00`, f32 `0x7fc00000`), so structural equality said that a computed NaN
   equals a constant with the canonical bits. Native x86_64 makes `0xfe00` / `0xffc00000` (sign
   set), so the comparison is `false` there; aarch64 and Debug x86_64 f16 make `0x7e00`, so it is
   `true`. Zig leaves the NaN's bits open; the model must not choose.
2. **A NaN's sign.** `-n` flips the sign bit of the canonical NaN, which happens natively too, so
   this case agreed by luck, not by rule.
3. **Padding bits of a packed union.** A packed union value is its bytes (`Vector Byte n`), so
   structural equality compared the padding bits above the backing integer. Native code compares
   only the backing integer's bits.

## Counterexamples

(a) NaN, every version (Zig 0.14.1, 0.15.2, 0.16.0, 0.17.1), x86_64-linux ReleaseSafe:

```zig
const F = packed struct(u24) { f: f16, a: u8 };
export fn eqNan(x: f16) bool {
    const a: F = .{ .f = x / x, .a = 1 };
    const b: F = .{ .f = @bitCast(@as(u16, 0x7e00)), .a = 1 };
    return a == b;
}
```

Old model, `eqNan 0`: `some (.ok true)` (evaluated on the 0.14.1 and 0.17.1 translations). Native
`eqNan(0)`: `false` (the NaN's bits are `0xfe00`). The f32 instance is `packed_eq.zig`'s `eqNan`;
the wrong result is `expected/wrong.txt`'s `eqNan: 0x1`, killed by the native observation.

(b) Padding, Zig 0.16.0 and 0.17.1 (`packed_eq016.zig`, `eqPadding`): a `u16` global holding
`0xF123` read through `*const packed union { i: u12, j: i12 }` and compared with `.{ .i = 0x123 }`.
Old model: `false` (the bytes differ in the four padding bits). Native, ReleaseSafe and Debug:
`true`. Wrong result `u_eqPadding: 0x0`.

(c) `switch`, Zig 0.16.0 and 0.17.1 (`switchNan`): `switch (r) { .{ .f = <0x7fc00000>, .a = 1 } =>
1, else => 0 }` with `r.f = x / x`. Old model `1`, native x86_64 `0`. Wrong result
`u_switchNan: 0x1`.

## Fix

`Zig.Packed.eq? a b` compares `Packed.toBits? a` with `Packed.toBits? b`: the backing integers,
or `.unspecified` when either has an undetermined bit (a NaN field, an undefined bit of a packed
union). `Packed.eq?_of_mask` reduces it to the bits comparison when both masks are full. The
translator emits it for `cmp_eq`/`cmp_neq` and for `switch` items whenever the operand's type is a
packed struct or packed union that can carry undetermined bits (`packedHasMask`); a packed type
without float or union fields keeps the structural comparison, which equals the bits comparison
there (its `toBits` is injective on valid values). `toBits?` reads a packed union at the
profile's byte order (`Zig.PackedU.bitsAt`, T03), so the comparison holds at big endian too; this
PR's native rows are little endian only. `+0 == -0` of such a struct is `false` in the
model and natively (bits, not floats); `wrong.txt`'s `eqZeros: 0x1` (a field-wise float reading)
is killed.

## Reachability

Any proof whose program compared packed values with float or packed-union fields could have
concluded a result native code does not produce. No committed proof or fixture compared such
values before this fix (the goldens did not change).

## Not changed here

`Air2Lean/Sem*.lean` (the AIR interpreter, lane v01-families) must give `cmp_eq`/`cmp_neq` and
`switch_br` on these types the same bits semantics; reported to that lane, not edited here.
