# Draft upstream bug: Sema crashes on an error union whose payload is `noreturn` (Zig 0.14.1, 0.15.2)

Status: draft, not filed (a row for issue #131). Target: ziglang/zig (Sema's
`switch_block_err_union` and `align_of` of an `E!noreturn`). Found while laying out
`std.Io.Threaded.Thread`'s `futex_waiter: ?noreturn` for blocker B1
(`docs/thread-io-translation.md`; `tests/roadmap/noreturn-memory`).

## Reproducers

A value capture of an `E!noreturn` whose error branch switches on the error:

```zig
const F = error{ A, B };
export fn f(r: *const (F!noreturn)) u32 {
    return if (r.*) |_| 0 else |e| switch (e) {
        error.A => 1,
        error.B => 2,
    };
}
```

`zig build-obj -fno-emit-bin f.zig`, any optimize mode, on aarch64-macos and for
`-target x86_64-linux`:

* 0.15.2 (release build): segmentation fault (exit 139);
* 0.15.2 built with safety checks (air2lean's patched compiler): `panic: reached unreachable
  code` (exit 134) while analysing `err_union_payload_unsafe` in the `non_err` prong of
  `switch_block_err_union`;
* 0.14.1, 0.16.0 and 0.17.1 compile it. The `catch |e| return …` form compiles on every version,
  and so does `if (r.*) |_| 0 else |_| 1` (no switch on the error).

The alignment of a bare `E!noreturn`:

```zig
const std = @import("std");
pub fn main() void {
    std.debug.print("{d}\n", .{@alignOf(anyerror!noreturn)});
}
```

* 0.15.2 (release build): `Trace/BPT trap` (exit 133) in `zig build-exe -OReleaseSafe`;
* 0.14.1 and 0.15.2 built with safety checks: `panic: reached unreachable code` at
  `align_of(error_union_type(anyerror, noreturn))`;
* 0.16.0 and 0.17.1: `2`. `@sizeOf(anyerror!noreturn)` and `@alignOf` of a struct with an
  `anyerror!noreturn` field compile on every version.

## Cause

Not located further. Both crashes are in Sema, on an error union type whose payload has no
values. In the first one, the `non_err` prong unwraps the payload of an operand that can never
hold one. The second is the type's ABI alignment. 0.16.0 reworked both paths, and the crashes
are gone there.

## Effect on air2lean

None on the model. The layout of `E!noreturn` (its error code; 2 and 2 for `anyerror!noreturn` on
0.16.0 and later) comes from the exporter as for any type, and it is checked against
`modelLayout`. The capture is exported on 0.14.1, 0.16.0 and 0.17.1
(`tests/roadmap/noreturn-memory/capture.zig`). The layout example (`examples/layout`'s
`failedSet`) uses the `catch` form, so it has a 0.15.2 golden too. The native probe
(`layout_probe.zig`) prints `anyerror!noreturn` on 0.16.0 and later only.
