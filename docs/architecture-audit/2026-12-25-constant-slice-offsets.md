# The `len` of a constant slice at byte 8 on every target

Class: SOUNDNESS (exporter, wasm32). Status: fixed. No committed result was wrong.

## Finding

The exporter resolves a constant pointer to a global and a byte offset (`resolvePtr`,
`zig-patch/air-json/json.zig`). For a pointer to the `ptr` or `len` of a slice it added
`f.index * 8`. On a 32-bit target `len` is at 4 (`codegen.lowerPtr`: `ptrBitWidth() / 8`).

```zig
var g: [2]struct { s: []const u8, n: usize } = .{ .{ .s = "abc", .n = 7 }, .{ .s = "", .n = 9 } };
fn f() usize { return g[0].s.len; } // wasm32: 3; the model read `n` and gave 7
```

The model's run did not fail: the next field is a defined `usize`, so a wrong theorem
(`f` returns 7) was provable. A write went to the next field too: after `g[0].s.len = 2` through its
address the model's slice kept its length and `n` was 2.

**Affected:** wasm32-wasi and wasm32-freestanding, the only 32-bit targets the translator admits
(`Target.qualified`; no big-endian target is 32-bit), with every supported version. Only the forms
differ. Values that the model gave for `slice_fields.zig` (`tests/roadmap/const-bases`), with the
unfixed exporters:

| Root | Native | 0.17.1, 0.16.0 | 0.15.2, 0.14.1 |
|---|---|---|---|
| `itemLen` (read) | 3 | 7 | 3 (loads the whole array) |
| `itemLenPtr` (read through the address) | 3 | 7 | 7 |
| `itemLenOffset` (`@intFromPtr`) | 16 | 20 | 20 |
| `setLen` (written) | 270 | 229 | 320 |
| `pickLenPtr` (in a union payload) | 6 | error | error |

In all, 14 of the 23 roots were wrong with 0.17.1 and 0.16.0 and 11 with 0.15.2 and 0.14.1. The
64-bit targets were right: 8 is their pointer size.

**Committed results.** Of the 1296 committed 32-bit AIR files two have a constant pointer at a nonzero
offset (`alloc-fba`, `client.fba_client`, 0.16.0 and 0.17.1): `&buf[15]`, a byte offset of an array
item. None projects a slice, so no committed translation, theorem or claim used a wrong offset. The
re-export with the fixed exporters changed 281 committed AIR files (279 of them 64-bit), each only by
the added `projections` table, and every committed translation stayed byte-identical.

## Fix

1. The exporter takes the offset from the target's pointer size.
2. The offset is no longer the exporter's word. The export did not have the facts for a check: at
   offset 8 of the example there is a `usize`, so `off` and the pointer's type look right. The
   exporter now writes the projections of each constant (`projections`,
   [air-json.md](../air-json.md#projections)): the type and field, or payload, of every step and the
   byte offsets between them. The translator recomputes the offset from the layouts that its loads
   and stores use (`Check.checkProjections`) and rejects a difference. This covers every kind of step
   (struct and tuple fields, unions, slices, optional and error-union payloads) on every target. A
   constant at a nonzero offset without an entry is rejected, so an older export fails closed.

What stays trusted: the byte offsets between the steps. Sema folds an array index into them, and a
pointer cast leaves no trace, so they cannot be derived from types.

## The family: fixed pointer-dependent sizes

| Place | Fixed size | Verdict |
|---|---|---|
| `json.zig` `resolvePtr`, slice field | `index * 8` | **affected, fixed** |
| `json.zig` `resolvePtr`, struct and tuple fields | `structFieldOffset` | not affected: the compiler's; now checked |
| `json.zig` `unionPayloadOffset` | tag size and alignment | not affected: `abiSize`, compared with `structFieldOffset`; now checked |
| `json.zig` `resolvePtr`, error-union payload | error code of 2 bytes | not affected: another size, or a difference from `errUnionPayloadOffset`, gives `unsupported` |
| `json.zig` `resolvePtr`, optional payload | 0 | not affected: the payload is first; an optional pointer or slice gives `unsupported` |
| `pointer-offset.zig` | `u64` sums, 64 steps | not affected: checked additions, a bound on the depth |
| `identity.zig`, `<version>/hook.patch` | hashes, handles | not affected: no layout |
| `Check.modelLayout`, `Emit` `slice…FieldPtr`, `Sem` `sliceFieldPtr` | `ptrBytes` of the profile | not affected |
| `Check.modelLayout`: `std.Io`, `Io.Group`, `Io.Future` | 8, 16 | not affected: rejected on a 32-bit profile |
| `Check`: thread, futex, `Io`, OS and timed models (`usize` as 64 bits) | 8, 64 | not affected: the signature or layout check rejects a 32-bit program |
| `Check`, `Emit`: inline assembly, pointer atomics | 64 | not affected: rejected on a 32-bit profile |
| `Canon.laneElemPtrs` (0.17.1) | a `u64` lane index | not affected: a constant below the lane count, a value and no layout |
| `ptrBytesOf`, `emitTy`, … defaults (`8`, `64`) | without a type table | not affected: every function has a return type, and every caller passes the profile's width |
| `ZigLean` 64-bit runtime (`Enc Ptr`, `Enc Slice`, `memcpy`, `checkSentinelByte`, …) | 8, 16 | not affected: a 32-bit translation opens `Zig.Wasm32` and uses the `…Of` forms, and `Emit.width64Leak` refuses an output with a 64-bit name |
| `ZigLean/Mem/ConstPtr.lean` | a comment said `len` is at 8 | comment corrected; `Proj.field` takes the offset |

## Tests

`tests/roadmap/const-bases` (`slice_fields.zig`): slices in a struct, an array, nested, a tuple, a
slice of slices, an optional and a union; read, written and with the address taken. The model's rows
are the native ones for all four versions at both pointer widths (native: `check.sh
--native-slices`, wasm32-wasi under Node and a 64-bit host, Debug, ReleaseSafe and ReleaseFast).
`slice_mutants.py`: the constant 8 is rejected with its table and without one, and gives `itemLen 7`
if the table hides it; an offset one byte off is rejected for every projected constant of
`const_bases.zig` and `union_bases.zig`. Once by hand: a 0.17.1 exporter with `f.index * 8` restored
and the table kept; the translator rejects its wasm32-wasi export of `slice_fields.zig` ("the exporter
puts the pointer constant at offset 28 of global 0, but its projections give offset 24").

Not covered: a constant `&optional_slice.?.len`. The exporter refuses it on every target
(`optional_payload_layout`), so an optional slice is read and written only as a whole value.
