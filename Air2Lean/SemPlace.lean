import ZigLean.Packed
import ZigLean.PackedExt
import ZigLean.Endian

/-!
# Accesses to some bits of a host (V01)

The type of a bit-pointer, or of a pointer to a lane of a packed vector, names the bits behind it: the
pointer is the address of a *host* integer, and the type has the first bit and the number of bits in it. An
access reads and writes these bits and keeps the others. `BitRule` selects the ZigLean operations of
such a pointer, those that the generated code calls (`Air2Lean/Emit.lean`'s `loadMem` and `store`), at
every byte order; `Air2Lean/Sem.lean`'s `loadPlace` and `storePlace` go through it.

Every one of them is one shape (`readPart`, `writePart`): the host's bytes are loaded, and some bits of them are
decoded, or replaced and the bytes stored back. A law of the memory steps is proved of the shape once.
-/

namespace Air2Lean.Sem
open Zig

/-- How the bits behind a pointer are read from its host and written to it. -/
inductive BitRule where
  /-- A field of a packed struct, in a host of as many bytes as the type says (`Zig.loadBitsOf`). -/
  | field
  /-- Such a field, where the host is accessed as its ABI integer of `size` bytes, with padding
  (`extHostSize?`, `Zig.loadBitsExt`). -/
  | padded (size : Nat)
  /-- A lane of a vector whose lanes' bits are one integer (`Zig.loadLaneOf`). -/
  | lane

/-- The bytes that an access to a host of `host` bytes loads and stores. -/
def BitRule.size : BitRule → Nat → Nat
  | .padded size, _ => size
  | _, host => host

/-- The load of the `n` bits at bit `off` of the host at `p`. -/
def BitRule.load (r : BitRule) (o : ByteOrder) (α : Type) {n : Nat} [Packed α n] (host align off : Nat)
    (p : Ptr) : MemM α :=
  match r with
  | .field => loadBitsOf o α host align off p
  | .padded size => loadBitsExt o host α size align off p
  | .lane => loadLaneOf o α host align off p

/-- The store of `v` to the `n` bits at bit `off` of the host at `p`. -/
def BitRule.store (r : BitRule) (o : ByteOrder) {α : Type} {n : Nat} [Packed α n] (host align off : Nat)
    (p : Ptr) (v : α) : MemM Unit :=
  match r with
  | .field => storeBitsOf o host align off p v
  | .padded size => storeBitsExt o host size align off p v
  | .lane => storeLaneOf o host align off p v

/-- The store of `undefined` to the `n` bits at bit `off` of the host at `p`. The checker rejects one to a
lane (`Check.lean`), so the generated code has no operation for it: it is a field's. -/
def BitRule.storeUndef (r : BitRule) (o : ByteOrder) (n host align off : Nat) (p : Ptr) : MemM Unit :=
  match r with
  | .field | .lane => storeUndefBitsOf o n host align off p
  | .padded size => storeUndefBitsExt o host n size align off p

/-! ## The shape of these accesses -/

/-- Load `size` bytes and decode the bits that `get` reads from them; `.unspecified` if it reads none. -/
def readPart (α : Type) {n : Nat} [Packed α n] (get : Array Byte → Option (BitVec n)) (size align : Nat)
    (p : Ptr) : MemM α := do
  let bs ← loadBytes p size align
  match get bs with
  | some b => Packed.ofBits? b
  | none => throw .unspecified

/-- Load `size` bytes and store what `put` makes of them. -/
def writePart (put : Array Byte → Array Byte) (size align : Nat) (p : Ptr) : MemM Unit := do
  let bs ← loadBytes p size align
  storeBytes p align (put bs)

theorem BitRule.load_eq (r : BitRule) (o : ByteOrder) (α : Type) {n : Nat} [Packed α n]
    (host align off : Nat) (p : Ptr) :
    ∃ get, r.load o α host align off p = readPart α get (r.size host) align p := by
  cases r with
  | field => exact ⟨fun bs => readBits (o.arrange bs) off n, rfl⟩
  | padded size => exact ⟨fun bs => readHostExt o host bs off n, rfl⟩
  | lane =>
    refine ⟨fun bs => if laneDefined (o.arrange bs) off n then
      some (BitVec.ofNat n (hostVal (o.arrange bs) >>> off)) else none, ?_⟩
    simp only [BitRule.load, loadLaneOf, readPart, BitRule.size]
    refine bind_congr fun bs => ?_
    split <;> rfl

theorem BitRule.store_eq (r : BitRule) (o : ByteOrder) {α : Type} {n : Nat} [Packed α n]
    (host align off : Nat) (p : Ptr) (v : α) :
    ∃ put, r.store o host align off p v = writePart put (r.size host) align p := by
  cases r <;> exact ⟨_, rfl⟩

theorem BitRule.storeUndef_eq (r : BitRule) (o : ByteOrder) (n host align off : Nat) (p : Ptr) :
    ∃ put, r.storeUndef o n host align off p = writePart put (r.size host) align p := by
  cases r <;> exact ⟨_, rfl⟩

/-! ## A lane at a runtime index

Inside the vector, the store of a lane at a runtime index is the store through the pointer to that lane:
the generated operations (`Zig.storeLaneAt`, `Zig.storeLaneAtOf`, `Zig.storeCellAt`) at the place that
`Air2Lean/Sem.lean`'s `laneAt?` names. Past it, they are illegal behaviour. -/

theorem storeLaneAt_place {α : Type} {w n : Nat} [Packed α w] (lanes host align : Nat) (p : Ptr)
    (i : BitVec n) (v : α) :
    storeLaneAt lanes host align p i v = if i.toNat < lanes then
      BitRule.lane.store .little host align (laneBitOf .little lanes w i.toNat) p v else throw .illegal := rfl

theorem storeLaneAtOf_place (o : ByteOrder) {α : Type} {w : Nat} [Packed α w] (lanes host align : Nat)
    (p : Ptr) (i : BitVec 64) (v : α) :
    storeLaneAtOf o lanes host align p i v = if i.toNat < lanes then
      BitRule.lane.store o host align (laneBitOf o lanes w i.toNat) p v else throw .illegal := rfl

theorem storeCellAt_place {α : Type} {_ : Enc α} (lanes size align : Nat) (p : Ptr) (i : BitVec 64) (v : α) :
    storeCellAt lanes size (Nat.gcd align size) p i v = if i.toNat < lanes then
      store (Nat.gcd (Nat.gcd align size) (i.toNat * size)) (p.add ↑(i.toNat * size)) v
        else throw .illegal := by
  have hg : Nat.gcd (Nat.gcd align size) (i.toNat * size) = Nat.gcd align size :=
    Nat.gcd_eq_left (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right align size) _)
  rw [hg]
  simp only [storeCellAt, Ptr.elem, Nat.mul_comm i.toNat size, Int.natCast_mul]

end Air2Lean.Sem
