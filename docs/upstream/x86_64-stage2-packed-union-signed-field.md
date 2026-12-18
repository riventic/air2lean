# Draft upstream bug: a signed sub-byte field of a packed union is read without sign extension on the self-hosted x86_64 backend

Status: draft, not filed (a row for the issue #131 table). Target: ziglang/zig (self-hosted
x86_64 backend, `-fno-llvm`). Observed natively on x86_64 Linux hardware (no emulation) with Zig
0.14.1, 0.15.2, 0.16.0 and 0.17.1, in Debug and ReleaseSafe, at `-mcpu=baseline`. The LLVM backend
of the same compilers is right. air2lean fails closed: `CheckCtx.checkStage2Backend` rejects a
read of a signed packed-union field narrower than its container on the stage2_x86_64 profile, and
the `layout` example is excluded from the stage2_x86_64 build-mode records with this reason.

## Summary

After `p.lo = v` writes the `u4` member of `packed union { lo: u4, signed: i4 }`, reading the `i4`
member `p.signed` gives a value outside the range of `i4`: the four bits are zero-extended instead
of sign-extended. `setNib(8)` returns an `i4` that prints as `8` (expected `-8`), and widening it
to `i32` keeps `8`. The same happens for a plain read through a `*const` pointer.

## Reproducer

```zig
const std = @import("std");

const Nib = packed union {
    lo: u4,
    signed: i4,
};

noinline fn setNib(p: *Nib, v: u4) i4 {
    p.lo = v;
    return p.signed;
}

noinline fn readNib(p: *const Nib) i4 {
    return p.signed;
}

pub fn main() void {
    var n: Nib = .{ .lo = 0 };
    const a = setNib(&n, 8);
    n = .{ .lo = 15 };
    const b = readNib(&n);
    const wide: i32 = a;
    std.debug.print("setNib(8)={d} readNib(15)={d} widened={d}\n", .{ a, b, wide });
}
```

```
$ zig run -OReleaseSafe -fllvm    -mcpu=baseline nib.zig
setNib(8)=-8 readNib(15)=-1 widened=-8
$ zig run -OReleaseSafe -fno-llvm -mcpu=baseline nib.zig
setNib(8)=8 readNib(15)=15 widened=8
```

The output is the same in Debug, and for Zig 0.14.1, 0.15.2, 0.16.0 and 0.17.1 (x86_64-linux).

## Expected

`setNib(8)=-8 readNib(15)=-1 widened=-8`: the bit pattern `0b1000` read as `i4` is `-8`, and
`0b1111` is `-1`. An `i4` can never hold `8` or `15`.

## Issue #131 row

| x86_64 stage2: signed sub-byte packed-union field read without sign extension | 0.14.1–0.17.1, `-fno-llvm`, native x86_64-linux, Debug and ReleaseSafe | [draft](docs/upstream/x86_64-stage2-packed-union-signed-field.md) | air2lean rejects the read on the stage2_x86_64 profile (`checkStage2Backend`); `layout` excluded from the stage2 records |
