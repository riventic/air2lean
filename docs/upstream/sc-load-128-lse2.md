# Draft upstream bug: a `seq_cst` 128-bit atomic load with LSE2 is `ldp; dmb ish`, not sequentially consistent (aarch64)

Status: draft, not filed (a row for the issue #131 table). Target: LLVM's AArch64 backend (the
lowering of a 128-bit `load atomic … seq_cst` with `+lse2`), reached through ziglang/zig
(`@atomicLoad(u128, p, .seq_cst)`). Soundness note:
[architecture-audit/2026-12-14-sc-load-128-lse2.md](../architecture-audit/2026-12-14-sc-load-128-lse2.md).

Already known upstream in LLVM: [llvm/llvm-project#62652](https://github.com/llvm/llvm-project/issues/62652)
(the same `ldp; dmb ish` reordered before an earlier `seq_cst` RMW's `stlxp`) and
[#81978](https://github.com/llvm/llvm-project/issues/81978) (mixed armv8.0/armv8.4 code). Their
current state was not checked; every recorded Zig version (0.14.1-0.17.1) still emits the
sequence. A Zig issue, if any, would only point at those; a new LLVM report would duplicate them.

## Summary

With FEAT_LSE2, a `seq_cst` 128-bit atomic load is lowered to `ldp` followed by `dmb ish`, with no
barrier before the `ldp`. A `seq_cst` store of 8 bytes or fewer is a bare `stlr`. The Arm
architecture orders a Store-Release before a later load only if the load is a Load-Acquire (`ldar`,
not `ldapr` and not a plain `ldp`), or if a full `dmb` lies between them. So a `seq_cst` 64-bit
store followed by a `seq_cst` 128-bit load of another location may be reordered, and store
buffering between `seq_cst` operations (forbidden by C++11/C11 and by Zig's `.seq_cst`) is
architecturally allowed. GCC's libatomic had the same sequence and fixed it with a barrier before
the `ldp` (GCC bug 108891: without it the load "effectively has Load-AcquirePC semantics similar
to LDAPR").

## Reproducer

```zig
const Cells = extern struct { x: u64 align(128), y: u128 align(128), r1: u128, r2: u64 };
export fn t1(c: *Cells) void {
    @atomicStore(u64, &c.x, 1, .seq_cst);
    c.r1 = @atomicLoad(u128, &c.y, .seq_cst);
}
export fn t2(c: *Cells) void {
    @atomicStore(u128, &c.y, 1, .seq_cst);
    c.r2 = @atomicLoad(u64, &c.x, .seq_cst);
}
```

`zig build-obj -OReleaseSafe -target aarch64-macos-none -femit-asm=sb.s -fno-emit-bin sb.zig`
(or `-target aarch64-linux-gnu -mcpu=neoverse_v1`; 0.14.1, 0.15.2, 0.16.0 and 0.17.1 the same):

```
t1: stlr x8, [x0]
    ldp  x8, x9, [x0, #128]
    dmb  ish
t2: dmb  ish
    stp  x8, xzr, [x0, #128]
    dmb  ish
    ldar x8, [x0]
```

From `x = y = 0`, `r1 == 0 and r2 == 0` is allowed by the Arm memory model (`t1`'s `ldp` is
satisfied before its `stlr` is visible), and forbidden for `seq_cst`.

## Expected

A barrier before the `ldp` for `seq_cst` (`dmb ish; ldp; dmb ish`), as libatomic does, or the
`ldaxp`/`stlxp` loop used without LSE2.
