# Draft upstream bug: the self-hosted x86_64 backend prints a pinned asm operand at the width of the pin's name

Status: draft, not filed (a row for the issue #131 table). Target: ziglang/zig (self-hosted
x86_64 backend, inline assembly). Found by the A02 assemble-and-disassemble row
(`tests/roadmap/asm-semantics/check-assembler.py`), which compiles every modelled instruction in
every spelling with both backends and compares the disassembly with the instruction the template
names. The LLVM backend of the same compilers assembles every case as written. air2lean fails
closed: the backend table (`Air2Lean/AsmBackends.lean`) does not qualify these spellings for
`stage2_x86_64`, so the translator rejects such a block on that backend.

## Summary

`%[x]` of an operand pinned to a register (`"+{rdi}"`) is printed at the width of the register
*name in the constraint*, not of the operand's type. In a template without an AT&T size suffix
the instruction takes that width, silently: a `u8` operand pinned `{rdi}` in `add $1, %[x]`
gives `addq $1, %rdi` (LLVM: `addb $1, %dil`). With `{edi}` it is `addl`, with `{dil}` `addb`.
With a size suffix (`addb`) or a named `%%dil` the result is right.

## Reproducer

```zig
export fn widthOfPin(a: u8) u8 {
    var x: u8 = a;
    asm volatile ("add $1, %[x]"
        : [x] "+{rdi}" (x),
        :
        : .{ .cc = true });
    return x;
}
```

`zig build-obj repro.zig -target x86_64-linux -mcpu=baseline -OReleaseSafe -fno-llvm`, then
`llvm-objdump -d --no-show-raw-insn`:

```
Expected (-fllvm):  addb $0x1, %dil
Actual (-fno-llvm): addq $0x1, %rdi
```

## Expected

`%[x]` names the operand's register at the width of the operand's type (GCC and LLVM semantics;
the template has no modifier).

## Affected versions

Zig 0.14.1, 0.15.2, 0.16.0 and 0.17.1 (every supported release; the probe gives the same result
in each), at `-mcpu=baseline` and `-mcpu=x86_64_v4`. The reproducer above uses the 0.15+ clobber
syntax; 0.14.1 spells it `: "cc"`.
