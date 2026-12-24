import Crc32.Gen
import ZigLean.CrcLemmas
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Mem.ArrVec

open Zig Zig.FAssn Zig.Crc

namespace Crc32

/-- The initial state of both algorithms. -/
abbrev ones : BitVec 32 := 0xffffffff

/-- The accelerated loop: `next` is the rest of the message, `state` the checksum of what is before
it. -/
abbrev hardInv (poly : BitVec 32) (p : Ptr) (bs : List (BitVec 8)) (state : BitVec 32) (next : Slice) :
    FAssn :=
  ⟪next.len.toNat ≤ bs.length ∧ next.ptr = p.add ((bs.length - next.len.toNat : Nat) : Int) ∧
    state = bytes poly ones (bs.take (bs.length - next.len.toNat))⟫ ⋆ up (arr p bs) ⋆ plain

@[fsym_inv] def crc32cHard.loop11.inv (p : Ptr) (bs : List (BitVec 8)) (s : crc32cHardLocals) : FAssn :=
  hardInv castagnoli p bs s.state s.next

@[fsym_inv] def crc32cHard.loop11.meas (s : crc32cHardLocals) : Nat := s.next.len.toNat

theorem x_c (c : BitVec 32) (d : BitVec 64) : airIsa_4075706400 c d = crc32 castagnoli c d := by
  simp [zig_unfold]

theorem crc32cHard_spec (p : Ptr) (n : BitVec 64) (bs : List (BitVec 8)) (h : n.toNat = bs.length) :
    FTotalTriple (up (arr p bs) ⋆ plain) (crc32cHard p n)
      (fun r => ⟪r = ~~~(bytes castagnoli ones bs)⟫ ⋆ up (arr p bs) ⋆ plain) := by
  unfold crc32cHard
  fsym [x_c]

/-- The table loop: `*state` is the checksum of the first `i` bytes. -/
abbrev softInv (poly : BitVec 32) (state : Ptr) (msg : Slice) (bs : List (BitVec 8)) (i : BitVec 64) :
    FAssn :=
  ⟪i.toNat ≤ bs.length ∧ msg.len.toNat = bs.length⟫ ⋆
    up (pts state 4 (bytes poly ones (bs.take i.toNat))) ⋆ up (arr msg.ptr bs) ⋆ plain

@[fsym_inv] def hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update.loop5.inv (p0 : Ptr) (p1 : Slice)
    (bs : List (BitVec 8)) (s : hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals) : FAssn :=
  softInv castagnoli p0 p1 bs s.i

@[fsym_inv] def hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___update.loop5.meas (p1 : Slice)
    (s : hash_crc_Generic_u32_____polynomial___517762881___initial___4294967295___reflect_input___true___reflect_output___true___xor_output___4294967295___updateLocals) : Nat :=
  p1.len.toNat - s.i.toNat

theorem crc32cSoft_spec (p : Ptr) (n : BitVec 64) (bs : List (BitVec 8)) (h : n.toNat = bs.length) :
    FTotalTriple (up (arr p bs) ⋆ plain) (crc32cSoft p n)
      (fun r => ⟪r = ~~~(bytes castagnoli ones bs)⟫ ⋆ up (arr p bs) ⋆ plain) := by
  unfold crc32cSoft
  fsym

end Crc32
