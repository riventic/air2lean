# Soundness finding: the model decides whether two constants have one address

Class: SOUNDNESS (the generated `mem0`, the AIR interpreter's `Sem.withGlobals`, premise SEM-07). Status: resolved
by option 3, approved by the maintainer on 2027-01-01 (§Resolution). Found while the two sides' keys of unnamed constants were to be made one rule (V02).

## Finding

Zig does not say whether two constants with equal bytes are one object, and its backends differ. The model decides it
twice, and each answer is false for some build:

- **One block** for two constants makes their addresses equal under every placement.
- **Two blocks** of nonzero size makes them different under every placement: `Mem.placeOk` takes no address that
  meets a live block (SEM-07).

Native results of `p == q` in a `noinline` function with two `*const anyopaque` parameters, x86_64-linux, stock
compilers 0.14.1, 0.15.2, 0.16.0 and 0.17.1 (the four agree on every row):

| Two constants | Debug, self-hosted | Debug, LLVM | ReleaseSafe, LLVM | Generated model | Interpreter |
| --- | --- | --- | --- | --- | --- |
| `[2]u32` twice, equal | equal | equal | equal | one block | one block |
| `[2]u32{71, 72}`, `[2]i32{71, 72}` | **different** | equal | equal | one block | one block |
| `struct { x: u32 }`, `struct { y: u32 }`, both 73 | different | **equal** | **equal** | two blocks | one block |
| `f32` 1.0, `u32` 0x3f800000 | different | **equal** | **equal** | two blocks | one block |
| `[2]u16`, `[4]u8` of the same bytes | different | **equal** | **equal** | two blocks | two blocks |
| two named `const` `[2]u32`, equal | different | **equal** | **equal** | two blocks | two blocks |
| a named `const` and an unnamed constant, equal | different | **equal** | **equal** | two blocks | two blocks |
| `"xyzzy-tail" + 6`, `"tail"` | different | different | **equal** | two blocks | two blocks |
| `[0]i64`, `[0]i48` | equal | equal | equal | two blocks | one block |
| `[0]u8 align(16)`, `[0]u8` | **different** | **different** | **different** | one block | one block |

Bold is a native result that the generated model excludes. The generated column was run for Zig 0.17.1 at ba326dc5b0
(ReleaseSafe on LLVM and Debug on the self-hosted backend, equal results) under two placements: `Placement.fresh` and one
that proposes one address for every block. One block gives `true` under both. Two blocks give `false` under both, and under
every placement (`Mem.ofGlobals_liveDisjoint`, `Mem.LiveDisjoint.addr_ne`), except at size zero, where the result follows
the placement. The interpreter column is read from its key (`withGlobals`), not run.

The self-hosted backend's Debug build is the default of Zig 0.15 and later on x86_64-linux, and ReleaseSafe on LLVM is the
reference profile, so both columns are builds that the project makes claims about. The self-hosted backend writes one object per Zig type and
value; LLVM marks constants `unnamed_addr`, so its optimizer and the linker may merge equal ones, also parts of them. A
pointer to a constant without run-time bits is no object at all: it is a number made from the pointer type's alignment.

The program of the third row, for the LLVM profile:

```zig
const A = struct { x: u32 };
const B = struct { y: u32 };
noinline fn same(p: *const anyopaque, q: *const anyopaque) bool {
    return p == q;
}
pub noinline fn structs() bool {
    const a: A = .{ .x = 73 };
    const b: B = .{ .y = 73 };
    return same(&a, &b);
}
```

## What it means for the two keys

The interpreter's key of an unnamed constant is its alignment and its bytes. The emitter's is the Lean term of the bytes,
which names the Lean type. Neither key is right for every build, and no key can be:

- The interpreter's key on both sides turns rows 3 and 4 from false for LLVM into false for the self-hosted backend.
- A key that names the Zig type on both sides corrects row 2 for the self-hosted backend and makes it false for LLVM.

Two blocks of size zero claim nothing: a zero-size block constrains no placement. One block for two zero-size constants
does claim equality, which the last row refutes even at one type.

## Options

1. **Alignment and bytes on both sides.** No change of `Sem`. Adds false equalities for the self-hosted backend.
2. **The Zig type, alignment and bytes on both sides.** Changes `Sem`. Leaves the false inequalities for LLVM.
3. **Option 2, and the placement may let constants overlap (recommended).** A block per Zig type and value, none shared
   at size zero. Two read-only global blocks do not constrain each other's addresses where the overlapping bytes agree.
   Then a theorem for every placement claims neither equality nor inequality, which covers every row. It changes the
   placement rule (`Mem.addrFree`), SEM-07's "disjoint from every live block of nonzero size", and
   `Mem.LiveDisjoint` with `Mem.keyAt_ne`, whose users would show that one of the two blocks is writable. Its two parts
   land together: the key alone makes row 2 false for LLVM, the reference profile.

## Resolution

Option 3, both parts. The table and the section on the two keys describe the state before.

- **Key** (`Func.constKey?`, `Air2Lean/Program.lean`; the emitter and the interpreter have this one rule): the Zig type and the
  value. Not the bytes: in Zig 0.14.1 two values of one type with equal bytes are two objects in a Debug build of the
  self-hosted backend (`extern union { a: u32, b: u32 }` by `.a` and by `.b`). Equal values have equal bytes, so this
  only separates more. The AIR does not tell `u64` from `usize`, `i32` from `c_int`, or an inferred error set
  from the explicit one, and that backend writes two objects for them; such a type counts as the type of its own
  function only (`Func.zigTyKey`).
- **Placement** (`Mem.sharedPlace?`, `ZigLean/Mem/Basic.lean`): a read-only global at program start may lie on other
  read-only globals where the bytes of both may agree. `Mem.addrFree` is unchanged, and every other block has it.
  A function is a read-only block of one undefined byte, so two functions may have one address, as LLVM gives two of
  one body in ReleaseSafe. The old rule excluded that too.
- **Statements** that were false for such a build now ask that one of the two blocks is no read-only global:
  `Mem.LiveDisjoint`, `LiveDisjoint.addr_ne`, `Mem.keyAt_ne`, `Holds.apart`, `FTriple.apart`, `Holds.owned_length_le`,
  `MemFacts.bytes_apart`, `MemFacts.bytes_total` and the pointer comparison `ptrEqAddr_live` (`OneMutable`).

`tests/roadmap/constant-addresses` has each row of the table and the cases above: native.txt the native results, model.txt
the model's under three placements. The check requires every native result to be the model's under one of them, and the
mutants of the key and of the placement fail.
