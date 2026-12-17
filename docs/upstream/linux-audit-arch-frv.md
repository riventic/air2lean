# Draft upstream bug: `std.os.linux.AUDIT.ARCH` does not compile (`elf.EM` has no `FRV`)

Status: draft, not filed. Target: ziglang/zig (`lib/std/os/linux.zig`, `AUDIT.ARCH`).
`AUDIT.ARCH` lists a member `FRV = toAudit(.FRV, 0)`, but `std.elf.EM` has no member `FRV`, so
any use of the enum (a member, or `AUDIT.ARCH.current`, which a seccomp filter needs to check
`seccomp_data.arch`) fails to compile.

## Reproducer

```zig
const std = @import("std");
pub fn main() void {
    std.debug.print("{x}\n", .{@intFromEnum(std.os.linux.AUDIT.ARCH.current)});
}
```

`zig build-exe a.zig -target x86_64-linux`, stock Zig 0.17.1, 0.16.0 and 0.15.2 (2026-12-17):

```
lib/std/os/linux.zig:11027:24: error: enum 'elf.EM' has no member named 'FRV'
        FRV = toAudit(.FRV, 0),
                      ~^~~
```

(0.16.0: line 9949; 0.15.2: line 9534.) Expected: `0xc000003e` (`AUDIT_ARCH_X86_64`). Either
`elf.EM` regains `FRV` (Linux's `EM_FRV`, 0x5441) or `AUDIT.ARCH` drops the member.

## In air2lean

Test machinery only: the seccomp supervisor of `tests/roadmap/allocation-policy` (`supervisor.zig`)
spells out `AUDIT_ARCH_X86_64` and `AUDIT_ARCH_AARCH64` and rejects other targets at compile time.
No translated code uses `AUDIT.ARCH`.
