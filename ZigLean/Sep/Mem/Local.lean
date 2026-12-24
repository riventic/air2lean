import ZigLean.Sep.Mem.Block
import ZigLean.Sep.Fsym.AutoAttr

/-!
# Escaping locals in the full-state logic (library `Mem/Local`)

A local whose address escapes is a stack block (`allocStack`): `fsym` holds its bytes and its
full extent, `up (bytesAt p A S K bs) ⋆ bext b S K`, until `FTotalTriple.free` gives the block
back. The `@[fsym]` rules here are the stores and loads at the start of such a block:
`storeBytesBlock` (raw bytes, `storeUndef`), `storeBlock`, `loadBlock`, `loadBlock_stored` (a
load of what a store wrote) and `loadBlock_u8` (the first item of a `u8` buffer), `storeBlock` and
`loadBlock` for a value of a type without a law (`Enc.ReadsBack`: `storeBlock_readsBack`,
`loadBlock_readsBack`), and at byte `k` of its bytes `storeBytesAt` and `loadBytesAt` (a field).
They are the
native byte rules of `Mem/Ops` (`storeBytes_bytesAt`, `load_bytesAt`, no legacy lifting) at
byte 0, with the extent framed.

In a thread, `FTTriple.ptrProjectAt` is the pointer `k` bytes into a block with the extent framed
(`FTTotalTriple.ptrProject_of` of `Mem/Ops`). Every load and store in a thread (a typed value
`pts`, a block's bytes at byte `k`), `alloc` and `free` is `fsym`'s step with the sequential
rule (the `@[fsym]` rules above, `Mem/Ops`, `Mem/Block`) lifted by `FTTriple.ofSeq`
(`Fsym/AutoThread`), also where a term-level bridge takes the step:
`(by fsym : FTTriple (up (bytesAt p A S K bs) ⋆ bext b S K) _ _)`, whose post is the rule's
(`Auto.stepPost`). `ptrProjectAt` is this module's only thread rule.
-/

namespace Zig

open FAssn

/-- The dictionary `d` reads the value `v` back from the bytes `enc v`; `enc` is the `encode` of the
dictionary that stored it. The law of one value, where `LawfulEnc` is the law of a type: a
dictionary that names errors reads back only the errors of its set (`Mem/ReadsBack.lean`). -/
structure Enc.ReadsBack {α : Type} (enc : α → Array Byte) (d : Enc α) (v : α) : Prop where
  size_encode : (enc v).size = d.size
  decode_encode : d.decode (enc v) = pure v

section Block

variable {T : Type} [Enc T] {p : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte} {b : BlockId}
  {al : Nat}

/-- **A store of raw bytes at the start of a block's bytes** held with the block's extent
(`storeUndef` of an escaping local): the bytes become `bs'`, followed by the rest. -/
@[fsym] theorem FTotalTriple.storeBytesBlock {bs' : Array Byte} (_hpb : p.block = some b)
    (hn : 0 < bs'.size) (hk : bs'.size ≤ bs.size) (ha : (A + p.off.toNat) % al = 0)
    (hK : K ≠ .constGlobal) :
    FTotalTriple (up (bytesAt p A S K bs) ⋆ bext b S K) (Zig.storeBytes p al bs')
      (fun _ => up (bytesAt p A S K (writeBytes bs 0 bs')) ⋆ bext b S K) := by
  have t := (FTotalTriple.storeBytes_bytesAt (q := p) (k := 0) (bs := bs) (A := A) (S := S)
    (K := K) (al := al) hn (by omega) (by simpa using ha) hK).frame (R := bext b S K)
  simpa only [Int.natCast_zero, Ptr.add_zero] using t

/-- `storeBlock` for a value that a dictionary reads back (`Enc.ReadsBack`): its size is the
dictionary's, where no law of the type gives it. Declared before `storeBlock`, so tried after it. -/
@[fsym] theorem FTotalTriple.storeBlock_readsBack {w : T} (_hpb : p.block = some b)
    (hn : 0 < Enc.size T) (hk : Enc.size T ≤ bs.size) (ha : (A + p.off.toNat) % al = 0)
    (hK : K ≠ .constGlobal) (h : Enc.ReadsBack Enc.encode (inferInstanceAs (Enc T)) w) :
    FTotalTriple (up (bytesAt p A S K bs) ⋆ bext b S K) (Zig.store al p w)
      (fun _ => up (bytesAt p A S K (writeBytes bs 0 (Enc.encode w))) ⋆ bext b S K) := by
  have hs : (Enc.encode w).size = Enc.size T := h.size_encode
  have t := (FTotalTriple.store_bytesAt (q := p) (k := 0) (bs := bs) (A := A) (S := S) (K := K)
    w (hs ▸ hn) (by omega) (by simpa using ha) hK).frame (R := bext b S K)
  simpa only [Int.natCast_zero, Ptr.add_zero] using t

/-- **A store at the start of a block's bytes** held with the block's extent (an escaping local):
the bytes become the value's, followed by the rest. -/
@[fsym] theorem FTotalTriple.storeBlock (w : T) (_hpb : p.block = some b)
    (hn : 0 < (Enc.encode w).size) (hk : (Enc.encode w).size ≤ bs.size)
    (ha : (A + p.off.toNat) % al = 0) (hK : K ≠ .constGlobal) :
    FTotalTriple (up (bytesAt p A S K bs) ⋆ bext b S K) (Zig.store al p w)
      (fun _ => up (bytesAt p A S K (writeBytes bs 0 (Enc.encode w))) ⋆ bext b S K) := by
  have t := (FTotalTriple.store_bytesAt (q := p) (k := 0) (bs := bs) (A := A) (S := S) (K := K)
    w hn (by omega) (by simpa using ha) hK).frame (R := bext b S K)
  simpa only [Int.natCast_zero, Ptr.add_zero] using t

/-- **A load, with the dictionary of `T`, of the value that another dictionary stored** at the start
of a block's bytes (`storeBlock`): it reads that value (`Enc.ReadsBack`). Declared before
`loadBlock`, so tried after it. -/
@[fsym] theorem FTotalTriple.loadBlock_readsBack {enc : T → Array Byte} {w : T}
    (_hpb : p.block = some b) (hn : 0 < Enc.size T) (hk : Enc.size T ≤ bs.size)
    (ha : (A + p.off.toNat) % al = 0) (h : Enc.ReadsBack enc (inferInstanceAs (Enc T)) w) :
    FTotalTriple (up (bytesAt p A S K (writeBytes bs 0 (enc w))) ⋆ bext b S K) (Zig.load T al p)
      (fun x => ⟪x = w⟫ ⋆ (up (bytesAt p A S K (writeBytes bs 0 (enc w))) ⋆ bext b S K)) := by
  have hw : (enc w).size = Enc.size T := h.size_encode
  have hx := extract_writeBytes bs 0 (enc w) (by omega)
  rw [hw, Nat.zero_add] at hx
  have t := (FTotalTriple.load_bytesAt (q := p) (k := 0) (bs := writeBytes bs 0 (enc w)) (A := A)
    (S := S) (K := K) (al := al) (v := w) hn
    (by rw [writeBytes_size _ _ _ (by omega)]; omega) (by simpa using ha)
    (by rw [Nat.zero_add, hx]; exact h.decode_encode)).frame (R := bext b S K)
  simp only [Int.natCast_zero, Ptr.add_zero] at t
  exact t.post fun _ _ h => sep_assoc h

/-- **A load at the start of a block's bytes** held with the block's extent, whose first bytes
decode to `v`. -/
@[fsym] theorem FTotalTriple.loadBlock {v : T} (_hpb : p.block = some b) (hn : 0 < Enc.size T)
    (hk : Enc.size T ≤ bs.size) (hv : Enc.decode (bs.extract 0 (Enc.size T)) = pure v)
    (ha : (A + p.off.toNat) % al = 0) :
    FTotalTriple (up (bytesAt p A S K bs) ⋆ bext b S K) (Zig.load T al p)
      (fun x => ⟪x = v⟫ ⋆ (up (bytesAt p A S K bs) ⋆ bext b S K)) := by
  have t := (FTotalTriple.load_bytesAt (q := p) (k := 0) (al := al) (bs := bs) (A := A) (S := S)
    (K := K) hn (by omega) (by simpa using ha) (by simpa using hv)).frame (R := bext b S K)
  simp only [Int.natCast_zero, Ptr.add_zero] at t
  exact t.post fun _ _ h => sep_assoc h

/-- **A load of the value stored at the start of a block's bytes** (`storeBlock`, then
`loadBlock`): it reads back what was stored. -/
@[fsym] theorem FTotalTriple.loadBlock_stored [LawfulEnc T] {w : T} (hpb : p.block = some b)
    (hn : 0 < Enc.size T) (hk : Enc.size T ≤ bs.size) (ha : (A + p.off.toNat) % al = 0) :
    FTotalTriple (up (bytesAt p A S K (writeBytes bs 0 (Enc.encode w))) ⋆ bext b S K)
      (Zig.load T al p)
      (fun x => ⟪x = w⟫ ⋆ (up (bytesAt p A S K (writeBytes bs 0 (Enc.encode w))) ⋆ bext b S K)) := by
  have hs := LawfulEnc.size_encode w
  refine FTotalTriple.loadBlock hpb hn (by rw [writeBytes_size _ _ _ (by omega)]; omega) ?_ ha
  have e := extract_writeBytes bs 0 (Enc.encode w) (by omega)
  rw [hs, Nat.zero_add] at e
  rw [e]; exact LawfulEnc.decode_encode w

/-- The first byte of a buffer of `u8`s is the encoding of its first item. -/
theorem u8s_extract {vs : Array (BitVec 8)} (hn : 0 < vs.size) :
    (vs.map Byte.int).extract 0 (Enc.size (BitVec 8)) = Enc.encode vs[0]! := by
  have he := Enc.encode_byte vs[0]!
  rw [show Enc.size (BitVec 8) = 1 from rfl, he]
  apply Array.ext
  · simp; omega
  · intro i _ h2
    simp at h2
    subst h2
    simp [hn]

/-- **A load of the first `u8` of a buffer of `u8`s** (the integer bytes that a `std.Random`
fill leaves, `randomFillPost`) at the start of a block's bytes. -/
@[fsym] theorem FTotalTriple.loadBlock_u8 {vs : Array (BitVec 8)} (hpb : p.block = some b)
    (hn : 0 < vs.size) (ha : (A + p.off.toNat) % al = 0) :
    FTotalTriple (up (bytesAt p A S K (vs.map Byte.int)) ⋆ bext b S K) (Zig.load (BitVec 8) al p)
      (fun x => ⟪x = vs[0]!⟫ ⋆ (up (bytesAt p A S K (vs.map Byte.int)) ⋆ bext b S K)) :=
  FTotalTriple.loadBlock hpb (by decide) (by simp [show Enc.size (BitVec 8) = 1 from rfl]; omega)
    (by rw [u8s_extract hn]; exact LawfulEnc.decode_encode _) ha

/-- **A store at byte `k` of a block's bytes** (a field of an escaping local, after its
`ptrProject`; the offset an `Int` as generated code writes it): `FTotalTriple.store_bytesAt`. -/
@[fsym] theorem FTotalTriple.storeBytesAt {k : Int} (w : T) (h0 : 0 ≤ k)
    (hn : 0 < (Enc.encode w).size) (hk : k.toNat + (Enc.encode w).size ≤ bs.size)
    (ha : (A + p.off.toNat + k.toNat) % al = 0) (hK : K ≠ .constGlobal) :
    FTotalTriple (up (bytesAt p A S K bs)) (Zig.store al (p.add k) w)
      (fun _ => up (bytesAt p A S K (writeBytes bs k.toNat (Enc.encode w)))) := by
  have t := FTotalTriple.store_bytesAt (q := p) (k := k.toNat) (bs := bs) (A := A) (S := S)
    (K := K) w hn hk ha hK
  rwa [Int.toNat_of_nonneg h0] at t

/-- **A load at byte `k` of a block's bytes** (`storeBytesAt`'s counterpart): the value that the
bytes from `k` decode to. -/
@[fsym] theorem FTotalTriple.loadBytesAt {k : Int} {v : T} (h0 : 0 ≤ k) (hn : 0 < Enc.size T)
    (hk : k.toNat + Enc.size T ≤ bs.size)
    (hv : Enc.decode (bs.extract k.toNat (k.toNat + Enc.size T)) = pure v)
    (ha : (A + p.off.toNat + k.toNat) % al = 0) :
    FTotalTriple (up (bytesAt p A S K bs)) (Zig.load T al (p.add k))
      (fun x => ⟪x = v⟫ ⋆ up (bytesAt p A S K bs)) := by
  have t := FTotalTriple.load_bytesAt (q := p) (k := k.toNat) (al := al) (bs := bs) (A := A)
    (S := S) (K := K) hn hk ha hv
  rwa [Int.toNat_of_nonneg h0] at t

end Block

/-! ## In a thread -/

namespace FTTriple

variable {p : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte} {b : BlockId} {k : Nat}

/-- The pointer `k` bytes into a thread's block. -/
theorem ptrProjectAt (hpb : p.block = some b) (hk : k ≤ bs.size) (hpos : 0 < bs.size) :
    FTTriple (up (bytesAt p A S K bs) ⋆ bext b S K) (ptrProject p (·.add k))
      (fun x => ⟪x = p.add k⟫ ⋆ (up (bytesAt p A S K bs) ⋆ bext b S K)) := by
  have hr : Reaches b (p.off.toNat + (bs.size - 1) + 1) (up (bytesAt p A S K bs) ⋆ bext b S K) :=
    (Reaches.owned fun _ hp =>
      (up_bytesAt_cell hp hpb (j := bs.size - 1) (by omega)).imp fun _ h => h.1).sepL
  refine (FTTotalTriple.lift fun h0 => FTTotalTriple.ptrProject_of (k := (k : Int)) hpb hr h0
    (by omega) (by omega) (by omega)).toPartial.pre fun r hp => sep_lift.mpr ⟨?_, hp⟩
  obtain ⟨-, -, -, -, ⟨⟨-, -, h0, -⟩, -⟩, -⟩ := hp
  exact h0

end FTTriple

end Zig
