# Draft upstream bug: `__aarch64_cas16_*` returns an unpaired `ldxp` on failure (aarch64, outline atomics)

Status: draft, not filed (a row for the issue #131 table). Target: ziglang/zig
(`tools/gen_outline_atomics.zig`, `lib/compiler_rt/aarch64_outline_atomics.zig`). Soundness note:
[architecture-audit/2026-12-08-outline-cas16-torn-read.md](../architecture-audit/2026-12-08-outline-cas16-torn-read.md).

## Summary

1. The load-exclusive/store-exclusive fallback of the 16-byte compare-and-swap helpers
   (`__aarch64_cas16_relax`, `_acq`, `_rel`, `_acq_rel`) returns the pair read by `ldxp`/`ldaxp`
   when the comparison fails, without a store-exclusive. The Arm architecture makes a
   load-exclusive pair single-copy atomic only together with a successful store-exclusive pair, so
   on an ARMv8.0 core a failing `@cmpxchgStrong(u128, …)` can return a value the cell never held,
   and a strong `cmpxchg` can fail although the cell holds the expected value. LLVM's inline
   lowering of the same operation stores the read value back on failure and retries until the
   store succeeds.
2. `__aarch64_have_lse_atomics` ("overridden at runtime after inspecting CPU properties") is not
   exported and never written, so LLVM folds it to its initializer: with `+outline_atomics` and
   without `+lse` every helper always takes the fallback, also on hardware with LSE.

## Reproducer

`zig build-obj -fllvm -OReleaseSafe -target aarch64-linux-gnu -mcpu=generic+outline_atomics
-femit-asm=rt.s -fno-emit-bin -Mroot=$(zig env | …lib_dir…)/compiler_rt.zig` (0.17.1; 0.14.1 to
0.16.0 the same), then in `rt.s`:

```
__aarch64_cas16_acq_rel:
	mov	w16, wzr
	cbz	w16, .Ltmp396
	.inst	0x4860fc82          // caspal
	ret
.Ltmp396:
	mov	x16, x0
	mov	x17, x1
.Ltmp397:
	ldaxp	x0, x1, [x4]
	cmp	x0, x16
	ccmp	x1, x17, #0, eq
	b.ne	.Ltmp398            // returns x0:x1 of an unpaired ldaxp
	stlxp	w15, x2, x3, [x4]
	cbnz	w15, .Ltmp397
.Ltmp398:
	ret
```

## Suggested fix

On the failure path store the read pair back (`stxp`/`stlxp` of `x0`, `x1`, with the helper's
release semantics) and retry while it fails, as LLVM's `CMP_SWAP_128` expansion does; and set
`__aarch64_have_lse_atomics` at startup (or drop the runtime test when it cannot be set).
