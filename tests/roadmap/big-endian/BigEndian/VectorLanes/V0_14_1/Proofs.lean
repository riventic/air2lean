import BigEndian.VectorLanes.V0_14_1.S390x.Gen
import BigEndian.VectorLanes.V0_14_1.Mips64.Gen
import BigEndian.VectorLanes.V0_14_1.X64.Gen

/-!
# T03: vectors in memory at both byte orders

`vector_lanes.zig` translated from its s390x-linux, mips64-linux (big endian) and x86_64-linux
(little endian) exports by one Zig version (`check.sh`). The file of the 0.17.1 translations is
written; the older versions use the same proofs with their own namespaces (`scripts/fixtures.py
instance`). A vector in memory is its packed lanes' integer at the profile's order, lane 0 the most
significant at big endian (`Zig.Vec.packedEncOf`), and a lane pointer reads and writes the lane's
bits of that integer (`Zig.loadLaneOf`, `Zig.storeLaneOf`). Each value below is the one
`vector_lanes.zig`'s native test expects on that target (`check.sh --native`); a lane at the wrong
bits gives another lane's value. The memory images are the ones the native lane probe printed on
s390x and mips64 (Zig 0.14.1 to 0.17.1, `docs/profiles.md` §Byte order), the partly used byte first.

An undefined vector filled lane by lane is defined in the model only if each lane lands on
defined bits below it: a `Byte` holds a defined low prefix (`Zig.Byte.setLane`), so a lane
written above undefined bits of a byte leaves it undefined and the vector reads as
`.unspecified`, never as a wrong value. Lane 0 first (`buildUp`, and the runtime initializer
`.{ a, b, c, d }`, which Zig writes lane by lane, `buildInit`) is defined at little endian and
`.unspecified` at big endian, where lane 0 is the high bits; the last lane first (`buildDown`) is
the converse. Natively all three give the lanes.
-/

namespace BigEndian.VectorLanes.V0_14_1.Proofs

open Zig BigEndian.VectorLanes.V0_14_1

def v9 : Vec (BitVec 9) 4 := ⟨#v[0x1ff, 0, 0x0aa, 1]⟩
def v12 : Vec (BitVec 12) 3 := ⟨#v[0xabc, 0x123, 0xfff]⟩
def vi9 : Vec (BitVec 9) 2 := ⟨#v[0x1ff, 1]⟩
def v4 : Vec (BitVec 4) 4 := ⟨#v[1, 2, 3, 4]⟩
def v1 : Vec (BitVec 1) 8 := ⟨#v[1, 0, 1, 0, 0, 0, 0, 1]⟩
def b5 : Vec Bool 5 := ⟨#v[true, false, true, true, false]⟩
def b16 : Vec Bool 16 := ⟨Vector.replicate 16 true⟩
def b16f : Vec Bool 16 := ⟨(Vector.replicate 16 true).set 15 false⟩

/-! ## The big-endian memory image (the native probe's bytes) -/

/-- `u9x4`: 36 bits in 5 bytes, lane 0 in the high bits of the first two, the 4 padding bits at
the top of byte 0; after a store of `0x0aa` to lane 2, only lane 2's bits differ. -/
theorem image_u9 :
    ((Vec.packedEncOf .big 4 9 id id).encode (⟨#v[0x1ff, 0, 0x1ff, 1]⟩ : Vec (BitVec 9) 4)).extract 0 5 =
        #[.part 4 0x0f, .int 0xf8, .int 0x03, .int 0xfe, .int 0x01] ∧
      ((Vec.packedEncOf .big 4 9 id id).encode v9).extract 0 5 =
        #[.part 4 0x0f, .int 0xf8, .int 0x01, .int 0x54, .int 0x01] := by
  decide +kernel

/-- `bool5` and `u12x3`. -/
theorem image_bool_u12 :
    (Vec.boolEncOf .big 5).encode b5 = #[.part 5 0x16] ∧
    ((Vec.packedEncOf .big 3 12 id id).encode v12).extract 0 5 =
        #[.part 4 0x0a, .int 0xbc, .int 0x12, .int 0x3f, .int 0xff] := by
  decide +kernel

/-! ## s390x-linux (big endian) -/

theorem lanes_s390x :
    ((S390x.u9Lane v9).run' (S390x.mem0 .fresh)).run = some (.ok 0x0aa) ∧
    ((S390x.u9SetLane v9 0x155).run' (S390x.mem0 .fresh)).run =
      some (.ok ⟨#v[0x1ff, 0x155, 0x0aa, 1]⟩) ∧
    ((S390x.i9Lane vi9).run' (S390x.mem0 .fresh)).run = some (.ok 0x1ff) ∧
    ((S390x.i9SetLane vi9 0x100).run' (S390x.mem0 .fresh)).run = some (.ok ⟨#v[0x1ff, 0x100]⟩) ∧
    ((S390x.u12Lane v12).run' (S390x.mem0 .fresh)).run = some (.ok 0xabc) ∧
    ((S390x.u12SetLane v12 0x555).run' (S390x.mem0 .fresh)).run =
      some (.ok ⟨#v[0xabc, 0x123, 0x555]⟩) ∧
    ((S390x.u4Lane v4).run' (S390x.mem0 .fresh)).run = some (.ok 4) ∧
    ((S390x.u4SetLane v4 0xf).run' (S390x.mem0 .fresh)).run = some (.ok ⟨#v[0xf, 2, 3, 4]⟩) ∧
    ((S390x.u1SetLane v1 1).run' (S390x.mem0 .fresh)).run =
      some (.ok ⟨#v[1, 0, 1, 0, 0, 0, 1, 1]⟩) ∧
    ((S390x.u24Lane ⟨#v[0xabcdef, 0x123456]⟩).run' (S390x.mem0 .fresh)).run = some (.ok 0x123456) ∧
    ((S390x.boolLane b5).run' (S390x.mem0 .fresh)).run = some (.ok true) ∧
    ((S390x.boolSetLane b16 false).run' (S390x.mem0 .fresh)).run = some (.ok b16f) ∧
    ((S390x.u16SetLane ⟨#v[1, 0x8000, 3]⟩ 0xbeef).run' (S390x.mem0 .fresh)).run =
      some (.ok ⟨#v[0xbeef, 0x8000, 3]⟩) ∧
    ((S390x.arrayLane v12 ⟨#v[0x111, 0x456, 0x789]⟩).run' (S390x.mem0 .fresh)).run =
      some (.ok 0x456) ∧
    ((S390x.buildDown 1 2 0x100 0x1ff).run' (S390x.mem0 .fresh)).run =
      some (.ok ⟨#v[1, 2, 0x100, 0x1ff]⟩) ∧
    ((S390x.buildUp 1 2 0x100 0x1ff).run' (S390x.mem0 .fresh)).run = some (.error .unspecified) ∧
    ((S390x.buildInit 1 2 0x100 0x1ff).run' (S390x.mem0 .fresh)).run =
      some (.error .unspecified) := by
  decide +kernel

/-! ## mips64-linux (big endian) -/

theorem lanes_mips64 :
    ((Mips64.u9Lane v9).run' (Mips64.mem0 .fresh)).run = some (.ok 0x0aa) ∧
    ((Mips64.u9SetLane v9 0x155).run' (Mips64.mem0 .fresh)).run =
      some (.ok ⟨#v[0x1ff, 0x155, 0x0aa, 1]⟩) ∧
    ((Mips64.i9Lane vi9).run' (Mips64.mem0 .fresh)).run = some (.ok 0x1ff) ∧
    ((Mips64.i9SetLane vi9 0x100).run' (Mips64.mem0 .fresh)).run = some (.ok ⟨#v[0x1ff, 0x100]⟩) ∧
    ((Mips64.u12Lane v12).run' (Mips64.mem0 .fresh)).run = some (.ok 0xabc) ∧
    ((Mips64.u12SetLane v12 0x555).run' (Mips64.mem0 .fresh)).run =
      some (.ok ⟨#v[0xabc, 0x123, 0x555]⟩) ∧
    ((Mips64.u4Lane v4).run' (Mips64.mem0 .fresh)).run = some (.ok 4) ∧
    ((Mips64.u4SetLane v4 0xf).run' (Mips64.mem0 .fresh)).run = some (.ok ⟨#v[0xf, 2, 3, 4]⟩) ∧
    ((Mips64.u1SetLane v1 1).run' (Mips64.mem0 .fresh)).run =
      some (.ok ⟨#v[1, 0, 1, 0, 0, 0, 1, 1]⟩) ∧
    ((Mips64.u24Lane ⟨#v[0xabcdef, 0x123456]⟩).run' (Mips64.mem0 .fresh)).run = some (.ok 0x123456) ∧
    ((Mips64.boolLane b5).run' (Mips64.mem0 .fresh)).run = some (.ok true) ∧
    ((Mips64.boolSetLane b16 false).run' (Mips64.mem0 .fresh)).run = some (.ok b16f) ∧
    ((Mips64.u16SetLane ⟨#v[1, 0x8000, 3]⟩ 0xbeef).run' (Mips64.mem0 .fresh)).run =
      some (.ok ⟨#v[0xbeef, 0x8000, 3]⟩) ∧
    ((Mips64.arrayLane v12 ⟨#v[0x111, 0x456, 0x789]⟩).run' (Mips64.mem0 .fresh)).run =
      some (.ok 0x456) ∧
    ((Mips64.buildDown 1 2 0x100 0x1ff).run' (Mips64.mem0 .fresh)).run =
      some (.ok ⟨#v[1, 2, 0x100, 0x1ff]⟩) ∧
    ((Mips64.buildUp 1 2 0x100 0x1ff).run' (Mips64.mem0 .fresh)).run = some (.error .unspecified) ∧
    ((Mips64.buildInit 1 2 0x100 0x1ff).run' (Mips64.mem0 .fresh)).run =
      some (.error .unspecified) := by
  decide +kernel

/-! ## x86_64-linux (little endian) -/

theorem lanes_x64 :
    ((X64.u9Lane v9).run' (X64.mem0 .fresh)).run = some (.ok 0x0aa) ∧
    ((X64.u9SetLane v9 0x155).run' (X64.mem0 .fresh)).run =
      some (.ok ⟨#v[0x1ff, 0x155, 0x0aa, 1]⟩) ∧
    ((X64.i9Lane vi9).run' (X64.mem0 .fresh)).run = some (.ok 0x1ff) ∧
    ((X64.i9SetLane vi9 0x100).run' (X64.mem0 .fresh)).run = some (.ok ⟨#v[0x1ff, 0x100]⟩) ∧
    ((X64.u12Lane v12).run' (X64.mem0 .fresh)).run = some (.ok 0xabc) ∧
    ((X64.u12SetLane v12 0x555).run' (X64.mem0 .fresh)).run =
      some (.ok ⟨#v[0xabc, 0x123, 0x555]⟩) ∧
    ((X64.u4Lane v4).run' (X64.mem0 .fresh)).run = some (.ok 4) ∧
    ((X64.u4SetLane v4 0xf).run' (X64.mem0 .fresh)).run = some (.ok ⟨#v[0xf, 2, 3, 4]⟩) ∧
    ((X64.u1SetLane v1 1).run' (X64.mem0 .fresh)).run =
      some (.ok ⟨#v[1, 0, 1, 0, 0, 0, 1, 1]⟩) ∧
    ((X64.u24Lane ⟨#v[0xabcdef, 0x123456]⟩).run' (X64.mem0 .fresh)).run = some (.ok 0x123456) ∧
    ((X64.boolLane b5).run' (X64.mem0 .fresh)).run = some (.ok true) ∧
    ((X64.boolSetLane b16 false).run' (X64.mem0 .fresh)).run = some (.ok b16f) ∧
    ((X64.u16SetLane ⟨#v[1, 0x8000, 3]⟩ 0xbeef).run' (X64.mem0 .fresh)).run =
      some (.ok ⟨#v[0xbeef, 0x8000, 3]⟩) ∧
    ((X64.arrayLane v12 ⟨#v[0x111, 0x456, 0x789]⟩).run' (X64.mem0 .fresh)).run =
      some (.ok 0x456) ∧
    ((X64.buildDown 1 2 0x100 0x1ff).run' (X64.mem0 .fresh)).run =
      some (.error .unspecified) ∧
    ((X64.buildUp 1 2 0x100 0x1ff).run' (X64.mem0 .fresh)).run =
      some (.ok ⟨#v[1, 2, 0x100, 0x1ff]⟩) ∧
    ((X64.buildInit 1 2 0x100 0x1ff).run' (X64.mem0 .fresh)).run =
      some (.ok ⟨#v[1, 2, 0x100, 0x1ff]⟩) := by
  decide +kernel

end BigEndian.VectorLanes.V0_14_1.Proofs
