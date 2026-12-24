import ZigLean

/-! The model's big-endian values of `padded_packed.zig` at Zig 0.15.2 where they differ between
versions, written for this version (not an instance: `BigEndian.PaddedPacked.V0_15_2.Proofs`,
stated once for every version, names them by its version). Up to Zig 0.16 a store writes the value
bytes first and leaves the padding undefined (`Zig.Packed.encodeOf`); a load ignores it. -/

namespace BigEndian.PaddedPacked.V0_15_2.Expected

/-- What a read of one byte gives. -/
abbrev Read := Option (Except Zig.Error (BitVec 8))

/-- A defined byte. -/
def b (x : BitVec 8) : Read := some (.ok x)

/-- An undefined byte. -/
def undef : Read := some (.error .unspecified)

/-- The stored bytes of a value: its bytes `value` (most significant first), then undefined padding
(`pad`: the padding of an extended store). -/
def image (pad value : List Read) : List Read := value ++ pad.map fun _ => undef

/-- The byte that holds the top value bits and padding bits: undefined as a whole byte. -/
def topByte (_ : Read) : Read := undef

/-- The bytes `x`, `y`, `z` of a 24-bit value, most significant first, with the padding `pad`. -/
def bytes (pad x y z : BitVec 8) : Vector (BitVec 8) 4 := #v[x, y, z, pad]

/-- A copy of a value whose top bit is 0 and whose padding is not: a load ignores the padding.
`copied`: the copy's bytes. -/
def dirtyCopy (copied : List Read) : List Read := copied

end BigEndian.PaddedPacked.V0_15_2.Expected
