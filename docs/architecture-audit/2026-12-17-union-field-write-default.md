# A write of part of an `extern` or `packed` union field stored `default` (2026-12-17)

Status: fixed (branch `claude/sound-union-write`). Reported by the review of the opaque round
trip (PR #1171, `2026-12-17-error-storage-cast-rules.md`, "Review findings outside the cast
rules", finding 1).

## Finding (soundness)

A local `extern` or `packed` union is a `Locals` field that holds the union's bytes
(`ZigLean/Union.lean`). A write to a place inside one of its fields, `u.w.lo = v`, was emitted as
`U.modify_w (fun x => { x with lo := v }) u`, and `modify_w` was

```lean
⟨Zig.Raw.set u.bytes (g (Zig.Raw.getD (Zig.Raw.get W u.bytes)))⟩
```

`Raw.getD` gave `default` where the bytes were no `W` (a pointer read as integers, an error
code, a `bool` byte other than 0 or 1, an enum tag without a name, an undefined byte), and
`Raw.set` wrote that value's bytes over the whole field. Native code writes only `lo`'s bytes.
So the model derived values native code does not produce. Through the opaque round trip, an
error union recovered as such a union and written in part read as `.ok`.

Even where the field decoded, the write was not exact: `W`'s padding came back undefined, where
native code keeps the old bytes (an over-approximation, `.unspecified` on a later read).

## Checked counterexample

`tests/roadmap/union-field-write/union_field_write.zig`, translated by the translator before the
fix (0.17.1 export; the 0.14.1, 0.15.2 and 0.16.0 translations have the same `modify_w (fun x =>
…)` writes), with kernel-checked `example`s (`decide +kernel`) on the generated functions:

| Case | Old model | Native (x86_64-linux, aarch64-linux, aarch64-macos) |
|---|---|---|
| `externByte(0x0807060202030405, 0x11)`: `U = extern union { q: u64, w: extern struct { lo: u32, flag: bool, rest: [3]u8 } }`, `u.w.lo = v`, return `u.q` | `0x11` | `0x807060200000011` |
| `externNested(0x0807060504030202, 0x11)`: `u.w.inner.x = v` behind a `bool` byte `2` | `0x1100000000` | `0x1104030202` |
| `externPadding(0x0807060504030201, 0x11)`: a field after 3 padding bytes | `.unspecified` | `0x807060504030211` |
| `packedByte(0x0500, 0x11)`: `packed union { b: u16, s: packed struct { lo: u8, e: enum(u8) { a, b } } }`, `u.s.lo = v` | `0x11` | `0x511` |
| `packedBits(0x0028, 0x11)`: a packed struct field at bit 8 behind an enum tag `5` | `0x1100` | `0x1128` |
| the finding's `P = extern union { p: *const u8, w: extern struct { lo: u32, hi: u32 } }`, `u.p = x; u.w.lo = v; return u.w.hi` | `0` | the upper half of `x`'s address |

Affected: every Zig version (`ZigVersion.all`: 0.14.1, 0.15.2, 0.16.0, 0.17.1), `extern` and
`packed` unions (little and big endian: `tests/roadmap/big-endian`'s `unionWriteLow` had the
form), every path that ends inside a field of one (a struct field, a nested union's field, at any
depth; a pointer to the field, `(&u.w).lo`; the union as a field of a struct local; a copy
`var c = p.*; c.w.lo = v; p.* = c`). Not affected: a bare union (in a safe build a tagged union;
without a tag outside the subset, `Check.lean`), a tagged union (its `modify_f` keeps a payload
that is not active as `undef_f`, which reads as `.unspecified`), a union in memory (a store
through the field pointer writes its bytes), and an array element of a union field (a place
only through `ptr_elem_ptr`, which already made the local memory).

## Fix

One mechanism, the memory model's: a place strictly inside a field of an `extern` or `packed`
union makes its local escape (`Air2Lean/Memory.lean`'s `rawFieldPtrs`, used by
`usesEscapingAllocs`; the renaming lemma `rawFieldPtrs_ren` keeps `usesEscapingAllocs_ren`). In
memory the write is `Zig.store` at the field's address (bytes) or `Zig.storeBits` (a packed
field's bits, either byte order), which keep every other byte and bit; a later read of the union
or another field reads them. This covers every layout, path shape and version with no new
library operation and no new judgment. A whole-field write stays a `Locals` update, `U.set_f v u`,
which never reads the field (`set_f` replaces the raw union's `modify_f`); `Zig.Raw.getD` is
deleted. A write into part of a `Locals` raw union field can no longer be emitted: `setPath`
fails closed (`EMITTER_PLACEHOLDER`) if it ever meets one.

Cost: a function with such a write uses memory (`Zig.MemM`) instead of being pure. The other
option, a byte- or bit-level update of the `Locals` bytes at the field's offset, would need a
second write model for the mixed shapes memory already covers (a packed struct inside an
`extern` union, a big-endian packed field) and was not taken.

## What was re-proved

- `Air2Lean.usesEscapingAllocs_ren` (new arm), new `ptrToRawUnion_ren`, `rawFieldPtrs_ren`.
- `tests/roadmap/big-endian`'s `union_*` theorems (`BigEndian.PackedBits.V0_17_1.Proofs`, its
  0.16.0 instance): `unionWriteLow` now runs from `mem0 .fresh`; the stated value (`0x12ab`) is
  unchanged.
- New fixture `tests/roadmap/union-field-write` (all four versions, model = native on
  x86_64-linux and aarch64-linux, ReleaseSafe and Debug; mutants `decode-then-default`,
  `store-wrong-width`, `packed-wrong-offset`, L07 rows of `assurance/mutation-map.json`).

## Remaining defaulting reads in generated code

- An enum's `Zig.Packed.ofBits` is `(ofInt? b).getD default`. Every path where bits become a
  value goes through `Packed.ofBits?`, which throws `.illegal` unless `valid` (a packed struct's
  `valid` checks each enum field, `Packed.validAt`), so the default is never observed.
- A tagged union's `modify_f`, `setTag_f`, `setField_f` use `default` only under the `undef_f`
  constructor (MM-13), which `get_f` reads as `.unspecified`; `setField_f` makes the payload
  defined only once every struct field was written; and for a field without a fresh payload
  (void, a struct without fields) `default` is its only value.

## Over-approximations kept (documented where the model lives)

- 0.14.1 and 0.15.2 read `u.w.hi` by loading the whole union and reading `w` from the value
  (`Zig.Raw.get`), where a pointer byte read as an integer is `.unspecified` (`intOfBytes`,
  `ZigLean/Mem/Enc.lean`); 0.16+ loads `hi` itself and `Zig.load` exposes the pointer bytes.
- Finding 2 of the review (`decodeLoad`'s exposure retry gives `.illegal` for a genuine pointer
  field of the same value) and finding 3 (a function's code read as data is out of bounds) were
  not stated as over-approximations where the model lives; they now are: `Zig.decodeLoad`'s
  docstring (`ZigLean/Mem/Basic.lean`) and the function-pointer paragraph of
  `docs/generated-code.md` (the 1-byte function block, L11). Neither changes.

## Follow-up for PR #1171

#1171 (`d4a738735`) rejects recovering from an opaque pointer a pointee that reaches a bare
union (`Check.lean`, the pointer-cast arm of `checkOp`: `let bareUnion := castReach … (.union _ _
none _)` and `if fromOpaque && bareUnion != some false then cx.fail … "recovering a pointer that
reaches a bare (extern, packed or untagged) union from an opaque pointer …"`). With this fix that
check is removable (keep `castReach`, which `castErrorCapability` uses). Its controls in
`tests/roadmap/opaque-pointers/Checker.lean`, the casts `(5, 45)`, `(2, 45)` and `(5, 47)`
(`*anyopaque` and the other opaque source to `*U` and to `*Holder`), flip from rejected to
admitted (`(ptrCast model s d).isOk`), next to the controls `(45, 5)`, `(47, 5)` that are
admitted already. The finding's error-union case (`var c = u.*; c.s.a = v; u.* = c` over an
`anyerror!u32` holding an error) then becomes a fixture row: on this branch the cast is rejected
before the write ("a pointer cast has unresolved or cyclic symbolic storage provenance").
