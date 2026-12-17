import CLibc.Gen
import ZigLean.Sep.Full.CString
import ZigLean.Sep.Full.AutoAll

/-! `strfns.c`'s `entry` from the `<string.h>` contracts (`ZigLean/Sep/Full/CString.lean`), for
every implementation of each function: the theorem assumes the contract of the definition each
call runs (compiler_rt's `memset`, `strlen`, `memcmp`; Zig's libc `strcmp`, `strchr`). -/
namespace CLibc.Spec

open Zig Zig.Full FAssn

/-- The string literal `"hello world"`'s bytes (global 0 of `mem0`). -/
def lit : Array Byte := Enc.encode ((#v[(104 : BitVec 8), (101 : BitVec 8), (108 : BitVec 8),
  (108 : BitVec 8), (111 : BitVec 8), (32 : BitVec 8), (119 : BitVec 8), (111 : BitVec 8),
  (114 : BitVec 8), (108 : BitVec 8), (100 : BitVec 8), (0 : BitVec 8)] : Vector (BitVec 8) 12))

/-- Probe: the walk of `entry` from the contracts. -/
theorem entry_probe (a b : BitVec 32) (A : Nat) (hA : 0 < A)
    (hset : MemsetSpec compiler_rt_compiler_rt_fastMemset)
    (hlen : StrlenSpec compiler_rt_compiler_rt_strlen)
    (hcmp : StrcmpSpec zigc_c_string_strcmp)
    (hmcmp : MemcmpSpec compiler_rt_compiler_rt_memcmp)
    (hchr : StrchrSpec zigc_c_string_strchr) :
    FTriple (plain ⋆ cbytesAt ⟨some 0, 0⟩ A lit) (entry a b)
      (fun _ => plain ⋆ cbytesAt ⟨some 0, 0⟩ A lit) := by
  unfold MemsetSpec at hset
  unfold StrlenSpec at hlen
  unfold StrcmpSpec at hcmp
  unfold MemcmpSpec at hmcmp
  unfold StrchrSpec at hchr
  fsym [hset, hlen, hcmp, hmcmp, hchr]

end CLibc.Spec
