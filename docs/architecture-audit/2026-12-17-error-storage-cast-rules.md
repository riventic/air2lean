# Audit: the error-storage cast rules after the byte model (2026-12-17)

Class: relaxation of fail-closed checker rules (no soundness finding). Status: rules R-a..R-c
relaxed in PR "opaque round trip" (lane `io-threaded-gaps`); the typed↔typed arm follows in its
own PR; R-d (pointer escapes from error-bearing globals) follows in a third PR with the
differential table appended below. A row in which the model gives a value native code does not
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
  (`const h: *Handle = @ptrCast(&g)`) views no bytes and is admitted; over an error-bearing
  global it stays with the subobject checks (and R-d).
- The walk's bound is now on distinct types (1024), not on visits; the budget controls of
  `GlobalAlias.lean` use a chain of 1100 distinct types.

## What stays rejected, and why

| Form | Why |
|---|---|
| typed↔typed casts that change the decoder over error storage (`*anyerror!u32 → *u32`) | held for its own PR with rows for a `u8` read of a code byte, a write-then-error-read and a padding/undefined pointee pair; until then the old diagnostic |
| vector pointees on either side of a cast | a vector has no defined byte layout (langref §Vectors) |
| `@ptrFromInt` to an error-bearing pointee, `extern` opaque handles | no provenance: the bytes were not written by the program |
| std-declared opaque types (`Io.AnyFuture`) | a model handle, not program storage; rejected in every use by `checkTy`, and neither side of a round trip in `CheckCtx.bitcast` |
| R-d (escapes from error-bearing globals: an interface over a context in a global, `Io.Threaded.global_single_threaded.io()`) | its own PR, with the `GlobalAlias.lean` negatives as differential rows |
| a capability walk that does not finish (unknown type, `anyerror` set, budget) | `none` fails closed |
| recovery from an opaque pointer of a pointee that reaches a bare union with an aggregate field or fields of different sizes | a union field write would drop foreign bytes (review finding 1 below); until `claude/sound-union-write` |

## Review findings outside the cast rules (2026-12-17)

The review of this change looked for decoders that turn foreign bytes into a value. The leaf
decoders above do not. Three model paths outside the cast rules do, or give a stop where
native code has a value. All three are reachable without this change, so they are reported
rather than fixed here:

1. **SOUNDNESS, pre-existing: a field write into an extern union over foreign bytes.**
   `modify_f` of an extern union (`Air2Lean/Emit.lean`, `setPath`) reads the field through
   `Zig.Raw.getD` (`ZigLean/Union.lean`). Bytes that do not decode as the field become
   `default`, and the write stores that value's bytes back.
   - Counterexample without any cast: `U = extern union { p: *u8, w: extern struct { lo: u32,
     hi: u32 } }`; `var u: U = .{ .p = &x }; u.w.lo = 0;`. The model gives `u.w.hi == 0`;
     natively `hi` is the upper half of the address.
   - Through the round trip, error bytes get the same treatment. A write `u.s.a = 1` to a `U`
     recovered over an `anyerror!u32` that holds an error makes the error union read `.ok`.
     This input was rejected before this change, because erasing `*anyerror!u32` failed R-a.
     So this change rejects it (fail closed): a recovery from an opaque pointer whose pointee
     reaches a bare (extern, packed or untagged) union with a partial field write is rejected,
     whether the union is reached by value or through a typed pointer (`CheckCtx.bitcast`,
     `castReach`). A union is exempt only when every field is a scalar whose value bits fill
     one common size: an integer `uN`/`iN` with `N = 8·size`, a float other than `f80` with
     `bits = 8·size`, a non-slice pointer, or an optional non-slice pointer whose null is
     address 0. A field store then defines exactly the union's bytes, as natively, and
     `default` is never written back. `os.linux.Sigaction`'s handler, two function pointers, is
     such a union, and `Io.Threaded` embeds it. Without the exemption the rule rejected 101
     recoveries in the twrite closure.

     Rejected controls (`Checker.lean`):
     - `extern union { a: u24, b: u32 }`: a padding byte in `a`;
     - `extern union { a: f80, b: u128 }`: six padding bytes in `a`;
     - `extern union { a: bool, b: u8 }`: `bool` has invalid bit patterns;
     - a union with an aggregate field, or one reached through a typed pointer.

     Erasing such a pointer stays admitted. The rule is transitional: engine-ledger row
     `opaque-recovery-bare-union`, deleted by sound-union-write's PR #1183.
   - The fix is the follow-up branch `claude/sound-union-write` (note
     `2026-12-17-union-field-write-default.md`). Once it lands, the recovery rejection above is
     dropped.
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

- an opaque pointer to an **error-bearing global** (`castErrorCapability` of the opaque pointee
  is `none`), with R-d;
- `@ptrFromInt` straight to an opaque pointer (the integer-recovery arm). The same address
  through `*usize` and `*anyopaque` is admitted.

The direct typed↔typed rejection (`*anyerror!u32 → *u32`) can be bypassed through
`*anyopaque` (`Checker.lean` admits `(20, 5)` and `(5, 6)`). This is the argument of this note:
the foreign read is `.unspecified` either way. The direct arm is held for PR2's rows only.

## Differential table

Added when R-d lands.
