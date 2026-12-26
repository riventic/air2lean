# Soundness finding: a stored `[]allowzero T` had a little-endian length at big-endian targets

Class: SOUNDNESS (the generated model disagreed with native code, T03). Status: fixed (branch
`claude/t03-nullable-slice-order`). Found by reading the emitter while the interpreter got its
dictionaries for big-endian targets (V01).

## Finding

`emitStorageEnc` (`Air2Lean/Emit.lean`) names the memory dictionary of a type whose registered
instance is not the right one. For a slice of an `allowzero` pointer it named
`Zig.nullableSliceEnc` at every 64-bit profile. The length half of that dictionary is
`Enc (BitVec 64)`, elaborated in `ZigLean/Mem/Null.lean`, where the instance is the little-endian one.
`open scoped Zig.BigEndian` in a big-endian translation does not reach into it. The dictionaries of an
ordinary slice and of an optional one are instances, so they were right (`Zig.sliceEncOf .big`).

## Counterexample

```zig
fn storedNullableLenByte(a: usize, n: usize, i: usize) u8 {
    const p: [*]allowzero const u8 = @ptrFromInt(a);
    var s: []allowzero const u8 = p[0..n];
    const bytes: *const [2 * @sizeOf(usize)]u8 = @ptrCast(&s);
    return bytes[@sizeOf(usize) + i];
}
```

`storedNullableLenByte(0, 5, 7)` on s390x-linux:

- Native, stock Zig 0.17.1, 0.16.0, 0.15.2 and 0.14.1: 5, the least significant byte of the length.
- Model before the fix: 0, and 5 for `i = 0`. A theorem could state either value of a program that
  returns the other one.

A program that stores such a slice and loads it as a slice again was modelled correctly, since the same
dictionary decodes the bytes. Only a view of the bytes, or a load of the length as an integer, differed.

## Reach

Every accepted big-endian profile (s390x-linux, mips64-linux), every Zig version, also below an
optional, an array, a struct or an error union, whose dictionaries take the payload's from the same
function. No committed big-endian translation stored such a slice, so no committed theorem was wrong.
Little-endian and 32-bit profiles are not affected (32-bit big endian is rejected). A nullable
*pointer* has no byte order in the model: its bytes are symbolic, or all zero.

## Fix

`Zig.nullableSliceEncAt` (`ZigLean/Endian.lean`) takes the byte order, and the emitter passes the
profile's. At `.little` it is `Zig.nullableSliceEnc` by `rfl`, and little-endian translations keep that
name, so their text does not change. `nullableSliceEncAt_lawful` (`ZigLean/EndianLemmas.lean`) proves
that a slice reads back as stored at both orders, and `nullableSliceEncAt_big_len` that a length of 1 is
in the last byte.

## Regression

`tests/roadmap/big-endian/names.zig` has the function above, exported by four Zig versions for s390x,
mips64 and x86_64. `BigEndian/Names/V0_17_1/Proofs.lean` proves its bytes at each target
(`storedNullableLenByte_s390x`, `_mips64`, `_x64`), and the older versions' copies prove the same. The
mutant `nullable-slice-little-order` (`mutations.py`) puts the old order back, and those proofs fail.
