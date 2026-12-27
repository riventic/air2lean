import ZigLean

/-! What `f80.zig`'s native test expects at Zig 0.17.1 where it differs between versions, written
for this version (not an instance: `BigEndian.F80.V0_17_1.Proofs`, stated once for every
version, names these values by its version). Where `long double` is not `f80` (s390x, mips64),
Zig 0.17 stores an `f80` as its 64-bit mantissa word, then its 16-bit sign and exponent word,
each big endian (`valueBytes`; native: `check.sh --native 0.17.1`). -/

namespace BigEndian.F80.V0_17_1.Expected

/-- The value bytes of `0x3fff_8000_0000_0000_0001` (1.0 + 2^-63) at big endian. -/
def oneBe : Vector (BitVec 8) 10 := #v[0x80, 0, 0, 0, 0, 0, 0, 0x01, 0x3f, 0xff]

/-- The value bytes of `0xc063_a1b2_c3d4_e5f6_0718` at big endian. -/
def otherBe : Vector (BitVec 8) 10 := #v[0xa1, 0xb2, 0xc3, 0xd4, 0xe5, 0xf6, 0x07, 0x18, 0xc0, 0x63]

/-- The value bytes of `0x7fff_c000_0000_0001_0203` (a quiet NaN with a payload) at big endian. -/
def nanBe : Vector (BitVec 8) 10 := #v[0xc0, 0, 0, 0, 0, 0x01, 0x02, 0x03, 0x7f, 0xff]

end BigEndian.F80.V0_17_1.Expected
