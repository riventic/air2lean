# Draft upstream bug: a float `@atomicRmw` loses its update (aarch64 without LSE, 0.14.1)

Status: draft, not filed (a row for the issue #131 table). Target: LLVM's AArch64 backend as bundled
with Zig 0.14.1; 0.15.2, 0.16.0 and 0.17.1 are not affected. The translator is not affected either: it
rejects every float atomic ([aarch64-abi.md](../aarch64-abi.md#atomic-f80), `CheckCtx.atomicChild`).

## Summary

On aarch64 without LSE, `@atomicRmw` on an `f16`, `f32` or `f64` with an arithmetic operation (`.Add`
and `.Min` were compiled) becomes a loop around a load-exclusive/store-exclusive pair. Zig 0.14.1 writes
the status of the store-exclusive to `wzr` and then tests `wzr`, which is always zero. When the store
fails (an interrupt or another core's access between the pair clears the reservation), the loop ends as if
it had stored: the operation returns the old value and the cell keeps it.

## Reproducer

```zig
export fn addf(p: *f32, x: f32) f32 {
    return @atomicRmw(f32, p, .Add, x, .seq_cst);
}
```

`zig build-obj a.zig -target aarch64-linux-gnu -mcpu=generic -OReleaseSafe -fno-emit-bin -femit-asm=a.s`
with 0.14.1:

```
.LBB0_3:
	ldaxr	w10, [x0]
	cmp	w10, w9
	b.ne	.LBB0_1
	stlxr	wzr, w8, [x0]
	cbnz	wzr, .LBB0_3      // never taken: a failed store is not retried
	b	.LBB0_1
```

The same holds for ReleaseFast and ReleaseSmall. Debug, `-mcpu=generic+lse`, and the integer cells
(`u8` to `u128`; add, min, nand, xchg, both `cmpxchg`) test a real status register in 0.14.1, and so does
every one of these operations in 0.15.2, 0.16.0 and 0.17.1.

## Observed

One of seven CI runs of the native probe on 2026-12-29 and 2026-12-30
(`tests/roadmap/aarch64-abi/probe.zig`, 0.14.1, aarch64-linux, one thread) printed

```
-atomic_ext f32 4 4 3fc00000 40700000 bf800000 bfc00000
+atomic_ext f32 4 4 3fc00000 3fc00000 bf800000 bfc00000
```

After `.Add` of 2.25 to 1.5 the next operation still found 1.5 (`3fc00000`), not 3.75 (`40700000`). The
`atomic_ext` rows of `f32` and `f64` are therefore not deterministic on this version.
