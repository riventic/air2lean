# Draft upstream bug: `?E` and `E!void` loads and stores at a padded error width (0.17)

Status: draft, not filed. Target: ziglang/zig (`src/codegen/llvm/FuncGen.zig` `load`/`store`,
0.17.1). The translator's mitigation is `Check.lean`'s `checkErrIntStorage`
([enc-exactness audit](../architecture-audit/enc-exactness.md), row `?E`).

## Summary

With an `--error-limit` whose error integer has padding bits (`errorSetBits` not 8, 16 or 32:
a limit of 63 gives `u6` in one byte), the LLVM backend lowers a `?E` and an `E!T` whose `T` has no
runtime bits to the error integer itself (`Object.lowerType`, `opt_type` and `error_union_type`),
with `.as_value` `i6` and `.memory_access` `i8`. `FuncGen.store` and `FuncGen.load` then pick the
extension of such a padded integer from

```zig
const signedness: std.lang.Signedness = switch (elem_ty.toIntern()) {
    .bool_type => .unsigned,
    else => elem_ty.intInfo(zcu).signedness,
};
```

and `Type.intInfo` is `unreachable` for `.opt_type` and `.error_union_type`. A Debug compiler panics;
the release compilers have undefined behaviour there. The stock 0.17.1 compilers emit `sext` at the
store and `trunc nsw` at the load, while an `E` (an error set, `intInfo` unsigned) is stored with
`zext` and loaded with `trunc nuw`. So the same code reads differently through the two types, and an
`E` read from a stored `?E` whose code has the top bit set is poison.

## Reproducer

`tests/roadmap/enc-exactness/opt_error.zig` (built by `opt_error_native.zig` and
`opt_error_main.c`: `std`'s start code does not compile at a 6-bit error width, so `main` is C):

```zig
pub const E = error{ E0, E1, ..., E39 };      // 40 names: E39 has code 40 (0b101000)

pub fn sameOptAndErr(e: E) bool {
    var o: ?E = null;
    var x: E = error.E0;
    storeOpt(&o, e);                           // o = e   (store i8 (sext i6 e))
    storeErr(&x, e);                           // x = e   (store i8 (zext i6 e))
    if (payloadPtr(&o)) |p| return sameVia(p, &x);   // p.* == x.*, both `trunc nuw` loads
    return false;
}
```

`zig build-obj -fno-error-tracing --error-limit 63 -OReleaseSafe` (then `zig cc` with the C main)
prints `sameOptAndErr: 0x0` for `sameOptAndErr(error.E39)` with the stock 0.17.1 compiler on
x86_64-linux-musl (Docker `linux/amd64`), aarch64-linux-musl (`linux/arm64`) and aarch64-macos:
LLVM folds `icmp eq (trunc nuw a), (trunc nuw b)` to `icmp eq a, b` and compares the bytes `0xe8`
and `0x28`. Debug (LLVM) prints `0x1`, and so does Debug x86_64 (the self-hosted backend, which
extends without asking `intInfo`). 0.14.1, 0.15.2 and 0.16.0 print `0x1` in every mode
(`expected/opt-error-*.txt`).

The undefined behaviour is host-dependent: the stock 0.17.1 compiler running on x86_64-linux dies
of SIGSEGV on any `?E` in memory at this width (`export fn f(p: *?anyerror) bool { return p.* == null; }`
with `--error-limit 63`, LLVM backend: ReleaseSafe, and Debug for aarch64), while the aarch64-macos
compiler goes on and emits the `sext`. `check.sh --native` confirms such a crash against a control
that builds and does not recompare the recorded `expected/opt-error-0.17.1-*` there.

The bytes: with 600 errors and `--error-limit 1023` (10 bits in two bytes) a `?E` store of the code
`0x272` writes `0xfe72`, an `E` store `0x0272` (0.17.1, aarch64-macos, both modes).

## LLVM IR (0.17.1, Debug, aarch64-macos)

```
; g: ?E = e
%4 = sext i10 %1 to i16
store i16 %4, ptr @g, align 2
; ?E load
%7 = trunc nsw i16 %6 to i10
; E store / load
%4 = zext i10 %1 to i16
%10 = trunc nuw i16 %9 to i10
```

## Expected

The extension of a `?E` and of an `E!void` is the error integer's (unsigned): `zext` and
`trunc nuw`, as for `E`. A fix: take the signedness of an optional or error union that lowers to the
error integer from the error integer (`Type.intInfo` of the payload, or `.unsigned`).

## Issue #131 row

| Version | Area | Bug | Draft |
|---|---|---|---|
| 0.17.1 | LLVM `FuncGen.load`/`store` | `?E`/`E!void` at a padded error width: `Type.intInfo` `unreachable` (sext/`trunc nsw` in release compilers, poison through `*E`) | `docs/upstream/optional-error-padded-store.md` |
