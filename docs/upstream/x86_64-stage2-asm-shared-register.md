# Draft upstream bug: the self-hosted x86_64 backend gives an `r` asm operand the register of a pinned operand

Status: draft, not filed (a row for the issue #131 table). Target: ziglang/zig (self-hosted
x86_64 backend, inline assembly register allocation). Found by the A02 assemble-and-disassemble
row (`tests/roadmap/asm-semantics/check-assembler.py`), which also checks that the registers the
compiler gives the operands are admissible (distinct, except an input sharing an output without
`&`). The LLVM backend of the same compilers allocates distinct registers. air2lean fails closed:
the backend table (`Air2Lean/AsmBackends.lean`) does not qualify these spellings for
`stage2_x86_64`, so the translator rejects such a block on that backend.

## Summary

An operand with an `r` constraint gets the register that another operand of the same asm
statement is pinned to, although both are live at once, so the two values merge silently. With
`[x] "+r"` and `[y] "+{eax}"`, `xchgl %[x], %[y]` is emitted as `xchgl %eax, %eax` (encoded
`90`, a `nop`); `add %%eax, %[x]` with an `{eax}` operand becomes `addl %eax, %eax`.

The probe also checks clobbers. In the multiline `mov.8.cr` probe, the template zeroes
`%eax` and copies `%al` to an `=r` output while declaring `rax` clobbered. On Zig
0.14.1 and 0.16.0 at baseline, LLVM chose `%cl` for the output and the self-hosted
backend chose `%al`. This example exposes the register overlap even though both
instructions produce zero. The table excludes the overlapping placement.

The same happens with vector registers (2026-12-26): in `sha256rnds2 %[o1], %[o0]` with `[o0] "+x"` and
an input pinned to `{xmm0}`, `o0` gets `xmm0`. std's own SHA-256 with SHA-NI (`=x` and an input tied to it)
gives the right digest of "abc" in all four versions.

## Reproducer

```zig
export fn sharedRegister(a: u32, b: u32) u32 {
    var x: u32 = a;
    var y: u32 = b;
    asm volatile ("xchgl %[x], %[y]"
        : [x] "+r" (x),
          [y] "+{eax}" (y),
        :
        : .{ .cc = true });
    return x +% y;
}
```

`zig build-obj repro.zig -target x86_64-linux -mcpu=baseline -OReleaseSafe -fno-llvm`, then
`llvm-objdump -d --no-show-raw-insn`:

```
Expected (-fllvm):  xchgl %edi, %eax
Actual (-fno-llvm): nop
```

## Expected

Operands that are live at the same time get distinct registers (an input may share the register
of an output without `&`, nothing else).

## Affected versions

Zig 0.14.1, 0.15.2, 0.16.0 and 0.17.1 (every supported release; the probe gives the same result
in each), at `-mcpu=baseline` and `-mcpu=x86_64_v4`. The reproducer above uses the 0.15+ clobber
syntax; 0.14.1 spells it `: "cc"`.
