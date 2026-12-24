import ZigLean

/-! The model's big-endian values of `padded_packed.zig` at Zig 0.17.1 where they differ between
versions, written for this version (not an instance: `BigEndian.PaddedPacked.V0_17_1.Proofs`,
stated once for every version, names them by its version). Zig 0.17 stores a packed type extended
to its ABI integer, so the padding comes first and is defined where the top value bit is 0
(`ZigLean/PackedExt.lean`). -/

namespace BigEndian.PaddedPacked.V0_17_1.Expected

/-- What a read of one byte gives. -/
abbrev Read := Option (Except Zig.Error (BitVec 8))

/-- A defined byte. -/
def b (x : BitVec 8) : Read := some (.ok x)

/-- An undefined byte. -/
def undef : Read := some (.error .unspecified)

/-- The stored bytes of a value: its bytes `value` (most significant first) and the padding `pad`
of an extended store. -/
def image (pad value : List Read) : List Read := pad ++ value

/-- The byte `x` that holds the top value bits and padding bits, `x` as an extended store writes
it. -/
def topByte (x : Read) : Read := x

/-- The bytes `x`, `y`, `z` of a 24-bit value, most significant first, with the padding `pad`. -/
def bytes (pad x y z : BitVec 8) : Vector (BitVec 8) 4 := #v[pad, x, y, z]

/-- A copy of a value whose top bit is 0 and whose padding is not: the load has no value. `copied`:
the copy's bytes where a load ignores the padding. -/
def dirtyCopy (copied : List Read) : List Read := copied.map fun _ => undef

end BigEndian.PaddedPacked.V0_17_1.Expected
