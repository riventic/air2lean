# Audit: the error-storage cast rules after the byte model (2026-12-17)

Class: relaxation of fail-closed checker rules (no soundness finding). Status: rules R-a..R-c
relaxed in PR "opaque round trip" (lane `io-threaded-gaps`); the typed↔typed arm relaxed with the
error numbering (L04, branch `claude/l04-try`; rows in the differential table below); R-d (pointer
escapes from error-bearing globals) relaxed in PR #1461 (2026-12-25), with its rows in
`tests/roadmap/global-init/escape.zig`. A row in which the model gives a value native code does not
give stops the relaxation and keeps the rejection.

## The rules

The finite error-storage fragment (`tests/roadmap/error-storage/README.md`; #45, `9bd3265d0`,
`7fcfdba86`) rejected four forms in `Air2Lean/Check.lean`:

| Rule | Form | Old diagnostic |
|---|---|---|
| R-a | erasing `*T` to a pointer to an opaque type when `T` reaches error storage (`toOpaque`) | `a pointer cast exposing symbolic error storage …` |
| R-b | recovering `*T` from an opaque pointer when `T` reaches error storage (`fromOpaque`; std allocator model: every recovery) | `recovering a symbolic error pointer from an integer or opaque value …` / `… unresolved or cyclic symbolic storage provenance` |
| R-c | a global alias whose pointee graph contains an opaque pointer or a cycle (`closedErrorFreeAliasGraph`) | `global alias has unresolved or cyclic …` |
| R-d | a pointer into an error-bearing global escaping through a call, store or return (`checkErrorGlobalInstruction`) | `… escapes …` |

Io.Threaded hits all four: `Threaded` holds error unions, `Io.userdata` is `?*anyopaque`, every
vtable entry recovers `*Threaded` with `@ptrCast(@alignCast(userdata))`, and
`global_single_threaded.io()` lets a pointer into an error-bearing global escape.

## What the rules protected

They were written when error values in memory were numeric ordinals. A store of `error.Busy`
wrote the bytes of a number the model chose, which is not the number the native compiler chose
(the global error numbering is fixed only at link time). Any view of those bytes as another type
gave a value with no native counterpart: `*anyerror!u32 → *u32` read the model's ordinal, and
`*anyopaque → *usize` over a std handle read 0 where native reads an address
(`2026-11-26-std-model-handles.md`). The rules kept every typed view of error storage at its
declared type, so the ordinal never surfaced. No concrete counterexample was recorded for R-a..R-d
themselves; they were the fail-closed boundary of that representation.

## Why the byte model makes the round trip sound

Errors are now stored symbolically: `Zig.Byte.errFrag name i` (`ZigLean/Mem/Basic.lean`), and
handles as `Byte.handle`. The opaque round trip changes no byte and no provenance: `Zig.Ptr`
keeps its block and offset through `@ptrCast`, an opaque pointer cannot be loaded through, and
every access through the recovered pointer is a typed access checked by `memAccess` that decodes
the bytes there. So a recovery as the type that was stored reads exactly what was stored. A
recovery as another type reads foreign bytes, and every decoder turns foreign symbolic bytes into
`.unspecified`, never into a value. This is the kernel-checked library statement
`ZigLean/Mem/ForeignBytes.lean`, stated once over the decoders, not per type:

| Lemma | Statement |
|---|---|
| `intOfBytes_symbolic` | an integer read over any error fragment, pointer fragment, handle or undefined byte is `.unspecified` |
| `errOfBytes_int`, `errOfBytesW_zero` | an error read over integer bytes: zero is "no error" (as natively), any nonzero code is `.unspecified` |
| `errOfBytes_other`, `errOfBytesW_foreign` | an error read over mixed or foreign content is `.unspecified` |
| `ptr_decode_errFrag`, `ptr_decode_handle` | a pointer read over error or handle bytes is `.unspecified` |
| `ptr_decode_int` | a pointer read over integer bytes is `.illegal` (documented over-approximation, `docs/illegal-behavior.md`) |
| `handleOfBytes_foreign` | a handle decoder reads only its own handle's bytes |
| `bool_decode_symbolic` | a `bool` read over symbolic bytes is `.unspecified` |

`.unspecified` is not a native stop (`Error.nativeStops`), so neither a partial nor a total proof
can discharge a path that reaches it. Where native code would read the error's number, the model
is a conservative over-approximation; it never claims a value. The one value a foreign read can
give is the zero code read as an error, which natively also means "no error".

The capability walk is now one function, `castErrorCapability` (a visited-set reachability over
values and typed pointers, cycles admitted, unknown/`anyerror`/budget → `none`), and it does not
follow `untypedPointee` edges (opaque or function pointees): what is behind an opaque pointer is
reached only by a later recovery, which is itself checked.

## What changes

- R-a, R-b: `toOpaque` and `fromOpaque` are admitted for every pointee and in both allocator
  models.
- R-c: a global alias is decided by `castErrorCapability`; an opaque field no longer makes the
  graph unresolved. A cycle no longer rejects. A constant opaque pointer to an error-free global
  (`const h: *Handle = @ptrCast(&g)`) views no bytes and is admitted; over a global that
  holds errors too, since R-d.
- R-d (PR #1461): a pointer into a global that holds errors is an ordinary value. An error-free
  view of such a global is admitted at any offset, by the lemmas above; an error-bearing view must
  still match a typed subobject of the global. The exception for immutable numeric initializers and
  the tracking of such pointers through a function are gone.
- The walk's bound is now on distinct types (1024), not on visits; the budget controls of
  `GlobalAlias.lean` use a chain of 1100 distinct types.

## What stays rejected, and why

| Form | Why |
|---|---|
| typed↔typed casts that change the decoder over error storage (`*anyerror!u32 → *u32`), in an export without the error numbering | the bytes are the compilation's codes; with `error-table.air2lean` (docs/air-json.md §Error table) the cast is admitted (L04) |
| vector pointees on either side of a cast | a vector has no defined byte layout (langref §Vectors) |
| `@ptrFromInt` to an error-bearing pointee, `extern` opaque handles | no provenance: the bytes were not written by the program |
| std-declared opaque types (`Io.AnyFuture`) | a model handle, not program storage; rejected in every use by `checkTy`, and neither side of a round trip in `CheckCtx.bitcast` |
| a constant pointer whose pointee holds errors and is no typed subobject of its global | the bytes there are of another type; `GlobalAlias.lean` has the cases |
| a capability walk that does not finish (unknown type, `anyerror` set, budget) | `none` fails closed |

## Review findings outside the cast rules (2026-12-17)

The review of this change looked for decoders that turn foreign bytes into a value. The leaf
decoders above do not. Three model paths outside the cast rules do, or give a stop where
native code has a value. All three are reachable without this change, so they are reported
rather than fixed here:

1. **Fixed in #1183.** A field write into an extern union over foreign bytes once
   decoded the entire field through `Zig.Raw.getD`. When the decode failed, the write
   replaced untouched bytes with bytes of `default`. For example, after storing a pointer
   in `extern union { p: *u8, w: extern struct { lo: u32, hi: u32 } }`, writing
   `u.w.lo = 0` could zero the high half of the address. Through an opaque pointer,
   a partial write over an `anyerror!u32` holding an error could turn the error into `.ok`.
   [Union field stores](2026-12-17-union-field-write-default.md) now preserve every
   byte outside the write. The checker admits recovery of these pointers in both
   allocator models, including unions reached through typed pointers.
2. **Over-approximation, pre-existing: `decodeLoad`'s exposure retry.** A load whose first
   decode is `.unspecified` is retried with every pointer fragment of the value exposed. A
   genuine pointer field of the same value then reads integer bytes as a pointer, which is
   `.illegal`, a native stop. Example: `extern struct { a: *u8, b: *u8 }` read as `extern
   struct { a: *u8, b: usize }`. Typed↔typed casts between error-free pointees reached this
   before; the round trip reaches it for every pointee.
3. **Over-approximation, pre-existing: reading a function's code as data.** A function is a
   1-byte undefined block (L11). A data read through an erased function pointer is
   out-of-bounds (`.illegal`), where native code reads machine code. Translated mode admitted
   this before; the std model now does too.

Over-rejections kept as they are (fail closed):

- `@ptrFromInt` straight to an opaque pointer (the integer-recovery arm). The same address
  through `*usize` and `*anyopaque` is admitted.

The direct typed↔typed rejection (`*anyerror!u32 → *u32`) can be bypassed through
`*anyopaque` (`Checker.lean` admits `(20, 5)` and `(5, 6)`). This is the argument of this note:
the foreign read is `.unspecified` either way. Since L04 the direct arm is admitted too, when the
export has the numbering.

## Differential table

Typed↔typed casts (L04). The functions are in `tests/roadmap/try-pointers/lifetimes/try_payloads.zig`
(`union*`, a `*Failure!u8` viewed as `*[4]u8`: code bytes 0 and 1, payload byte 2), run natively by
the tests of that file (stock 0.14.1, 0.15.2, 0.16.0 and 0.17.1, ReleaseSafe and Debug) and checked
in the kernel on each version's translation (`TryLifetimes/V*/Payloads.lean`).

| Case | Native | Model |
|---|---|---|
| write the payload's byte, then read the union (`unionPayloadByte`), union holds a payload | the byte written | the same (`_native`, and for every value `_owned`) |
| the same, union holds an error | the error, unchanged | the same (`_error`) |
| clear the code bytes and write the payload's (`unionClearCode`), union holds an error | the payload written | the same (`_native`) |
| read a code byte (`unionCodeByte`), union holds a payload | 0 | 0 (`_native`) |
| read a code byte, union holds an error | a byte of the compilation's code | `.unspecified` (`_error`): no value, a conservative stop |
| the cast in an export without `error-table.air2lean` | (no run) | rejected by the translator (`lifetimes/check.sh`, `error-storage/Qualifier.lean`) |

Pointers into globals that hold errors (R-d). The functions are in
`tests/roadmap/global-init/escape.zig`, run natively by `check.sh --native` (stock 0.14.1, 0.15.2,
0.16.0 and 0.17.1, ReleaseSafe and Debug) and evaluated in the model for each version.

| Case | Native | Model |
|---|---|---|
| pass, return, store and offset such a pointer, then read or write a number through it (`passCount`, `returned`, `throughGlobal`, `sumSlice`, `pickCount`) | the number | the same |
| an interface `{ptr, vtable}` over the global (`throughInterface`, `interfaceError`) | the number, the error | the same |
| read an error through a passed pointer, overwrite it (`passError`, `errorCleared`) | the error | the same |
| read the code bytes of a payload as numbers (`fineCode`) | 0 | the same |
| read the code byte of an error as a number (`uPlainCode`) | a byte of the compilation's code | `.unspecified` |
