/-!
# CRC-32 with a reflected state (A02)

The checksum step that the CRC instructions of aarch64 and x86_64 compute. `crc32 poly acc data` is the
definition of the Arm ARM (C6.2, `CRC32B` … `CRC32CX`, with `Poly32Mod2`); the Intel SDM (vol. 2A,
`CRC32`) writes the same one with `BIT_REFLECT` and `MOD2`. Both are the remainder of a polynomial over
GF(2), on bit-reversed operands. The laws are in `ZigLean/CrcLemmas.lean`.
-/

namespace Zig.Crc

/-- The CRC-32 polynomial (IEEE 802.3), without its leading term. -/
def ieee : BitVec 32 := 0x04c11db7

/-- The CRC-32C polynomial (Castagnoli), without its leading term. -/
def castagnoli : BitVec 32 := 0x1edc6f41

/-- `Poly32Mod2`: the remainder of the polynomial `d` by `x^32 + poly`, one leading bit at a time. -/
def poly32Mod2 (poly : BitVec 32) : (n : Nat) → BitVec (n + 32) → BitVec 32
  | 0, d => d.setWidth 32
  | n + 1, d =>
    poly32Mod2 poly n ((if d.msb then d ^^^ (poly.setWidth (n + 1 + 32) <<< n) else d).setWidth (n + 32))

/-- The state `acc` after the `n` bits `data`, lowest bit first:
`BitReverse(Poly32Mod2((BitReverse(acc):Zeros(n)) EOR (BitReverse(data):Zeros(32)), poly))`. -/
def crc32 {n : Nat} (poly acc : BitVec 32) (data : BitVec n) : BitVec 32 :=
  (poly32Mod2 poly n ((acc.reverse.setWidth (n + 32) <<< n) ^^^
    (data.reverse.setWidth (n + 32) <<< 32))).reverse

/-- The state after the bytes `l`, first byte first. -/
def bytes (poly acc : BitVec 32) (l : List (BitVec 8)) : BitVec 32 := l.foldl (crc32 poly) acc

end Zig.Crc
