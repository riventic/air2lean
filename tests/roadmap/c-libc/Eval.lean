import CLibc.Gen

/-! `strfns.c` (X01): `<string.h>`'s `memset`, `strlen`, `strcmp`, `memcmp` and `strchr` through
`zig translate-c`, run on the translations of their definitions in the program's own compilation
(Zig 0.17.1's compiler_rt and libc, `exports.json`). Each case evaluates to the native result
(`expected.txt`, from `native.zig` on x86_64-linux). -/
namespace CLibc.Eval

private def ok (a b r : BitVec 32) : Bool :=
  match ((CLibc.entry a b).run' (CLibc.mem0 .fresh)).run with
  | some (.ok x) => x == r
  | _ => false

#guard ok 0#32 0#32 6111100#32
#guard ok 1#32 3#32 6011101#32
#guard ok 2#32 7#32 6001102#32
#guard ok 3#32 25#32 6001103#32
#guard ok 5#32 1#32 6011105#32
#guard ok 11#32 0#32 6011111#32
#guard ok 15#32 24#32 6001115#32

end CLibc.Eval
