# Error storage in a `@bitCast` was little-endian at every target (2026-12-27)

Status: fixed in the same change. Found while the AIR semantics got its representation casts (V01).

## The fact

Zig 0.14.1 and 0.15.2 accept a `@bitCast` between an integer and an array of errors, optional errors
or error unions. The model reinterprets the bytes, and an error's bytes are the integer of its code
(`Zig.errorCodeEnc`, `Zig.optionalErrorCodeEnc`, `Zig.errorUnionCodeEnc` in `ZigLean/Mem/ErrRepr.lean`).
Those three dictionaries always used the little-endian integer encoding, and the checker accepts the
cast at a big-endian target too. The other side of the cast had the target's byte order.

## Failure scenario

`fn errorsToInt(a: [2]E) u32 { return @bitCast(a); }` with `E = error{ A, B }`, exported for
s390x-linux by Zig 0.15.2, translated without a diagnostic. With the codes 1 and 2 the model gave
`0x01000200`. Native code gives `0x00010002`: stock Zig 0.15.2 and 0.14.1, s390x-linux-musl, ReleaseSafe
and Debug, print the first error's code in the high half and the second's in the low half. A theorem
about the generated function could state a value that the program never returns.

Reachable only at big endian, only with those two versions, and only for error storage inside the operand
or the result: no corpus function and no committed export had it.

## The fix

The dictionaries take the byte order (`o : ByteOrder`, `.little` when not given) and encode the code as
every integer of the target is (`intEncOf o`). `Emit.lean` passes the target's order, so generated code for a
little-endian target is unchanged. `tests/roadmap/big-endian/err_casts.zig` has one function per kind of
storage, a native test for s390x, mips64 and x86_64, and proofs of the same facts about its translations
(`BigEndian.ErrCasts`); the mutant `repr-error-little-endian` of
`tests/roadmap/air-semantics/mutations.py` puts the defect back into the interpreter.
