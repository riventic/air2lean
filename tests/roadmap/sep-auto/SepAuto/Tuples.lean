import ZigLean.Sep.Full.Auto
import ZigLean.Sep.Full.Typed
import ZigLean.Endian

/-!
# Fields of a stored tuple (`EncField` of a tuple dictionary, `docs/proof-automation.md` §Fields)

A tuple in memory is one typed value `up (pts p a s)` at the dictionary the translator binds at
the access (`Zig.Enc.tupleCons`, `Zig.Enc.tupleLast`; there is no instance for a product). `fsym`
reads and writes it by field as it does a struct: the field's `EncField` is built from the
library's `EncField.tupleHead`/`tupleTail`/`tupleLast` (`Auto.lean` `tupleFields?`), for any
arity, offsets and field dictionaries. The dictionaries below are written as the translator writes
them (`tests/roadmap/tuple-memory`, whose generated accesses `Walk.lean` there walks).
-/

namespace SepAuto.Tuples

open Zig Zig.Full Zig.Full.FAssn

/-! ## Arities, offsets and byte orders -/

/-- `struct { u8, u32, u8 }`: padding between the fields and after them. -/
abbrev t3 : Enc (BitVec 8 × BitVec 32 × BitVec 8) :=
  Enc.tupleCons 0 (inferInstance : Enc (BitVec 8)) (Enc.tupleCons 4 (inferInstance : Enc (BitVec 32))
    (Enc.tupleLast 12 4 8 (inferInstance : Enc (BitVec 8))))

/-- Each field is loaded: the first (at the tuple's own address), an inner one and the last. -/
theorem load_each (p : Ptr) (v : BitVec 8 × BitVec 32 × BitVec 8) :
    FTotalTriple (up (@pts _ t3 p 4 v))
      (do let a ← load (BitVec 8) 1 p; let b ← load (BitVec 32) 4 (p.add 4)
          let c ← load (BitVec 8) 1 (p.add 8); pure (a, b, c))
      (fun r => ⟪r = v⟫ ⋆ up (@pts _ t3 p 4 v)) := by
  fsym

/-- A field store replaces that field and keeps the others. -/
theorem store_inner (p : Ptr) (v : BitVec 8 × BitVec 32 × BitVec 8) (x : BitVec 32) :
    FTotalTriple (up (@pts _ t3 p 4 v)) (store 4 (p.add 4) x)
      (fun _ => up (@pts _ t3 p 4 (v.1, x, v.2.2))) := by
  fsym

/-- Every field stored, one read back, then the whole tuple loaded. -/
theorem store_each (p : Ptr) (v : BitVec 8 × BitVec 32 × BitVec 8) (a c : BitVec 8) (b : BitVec 32) :
    FTotalTriple (up (@pts _ t3 p 4 v))
      (do store 1 p a; store 4 (p.add 4) b; store 1 (p.add 8) c
          let b' ← load (BitVec 32) 4 (p.add 4); store 4 (p.add 4) (b' + 1)
          @load _ t3 4 p)
      (fun r => ⟪r = (a, b + 1, c)⟫ ⋆ up (@pts _ t3 p 4 (a, b + 1, c))) := by
  fsym

/-- Two fields (`struct { u16, u64 }`). -/
theorem pair_swap (p : Ptr) (a : BitVec 16) (b : BitVec 64) :
    letI := Enc.tupleCons 0 (inferInstance : Enc (BitVec 16))
      (Enc.tupleLast 16 8 8 (inferInstance : Enc (BitVec 64)))
    FTotalTriple (up (pts p 8 (a, b)))
      (do let x ← load (BitVec 16) 2 p; let y ← load (BitVec 64) 8 (p.add 8)
          store 8 (p.add 8) (y + 1); store 2 p (x + 1))
      (fun _ => up (pts p 8 (a + 1, b + 1))) := by
  fsym

/-- One field: the tuple's Lean type is the field's, its dictionary another. -/
theorem single (p : Ptr) (v x : BitVec 32) :
    FTotalTriple (up (@pts _ (Enc.tupleLast 4 4 0 (inferInstance : Enc (BitVec 32))) p 4 v))
      (do let y ← load (BitVec 32) 4 p; store 4 p x; pure y)
      (fun r => ⟪r = v⟫ ⋆
        up (@pts _ (Enc.tupleLast 4 4 0 (inferInstance : Enc (BitVec 32))) p 4 x)) := by
  fsym

/-- Five fields, a zero-bit one (`u0`, no bytes, at another field's offset) and a `bool` among
them. -/
abbrev t5 : Enc (BitVec 64 × BitVec 0 × Bool × BitVec 16 × BitVec 128) :=
  Enc.tupleCons 0 (inferInstance : Enc (BitVec 64)) (Enc.tupleCons 8 (inferInstance : Enc (BitVec 0))
    (Enc.tupleCons 8 (inferInstance : Enc Bool) (Enc.tupleCons 10 (inferInstance : Enc (BitVec 16))
      (Enc.tupleLast 32 16 16 (inferInstance : Enc (BitVec 128))))))

theorem five (p : Ptr) (v : BitVec 64 × BitVec 0 × Bool × BitVec 16 × BitVec 128) (x : BitVec 128)
    (b : Bool) :
    FTotalTriple (up (@pts _ t5 p 16 v))
      (do let y ← load (BitVec 16) 2 (p.add 10); store 16 (p.add 16) x; store 1 (p.add 8) b
          let z ← load (BitVec 128) 16 (p.add 16); let c ← load Bool 1 (p.add 8); pure (y, z, c))
      (fun r => ⟪r = (v.2.2.2.1, x, b)⟫ ⋆
        up (@pts _ t5 p 16 (v.1, v.2.1, b, v.2.2.2.1, x))) := by
  fsym

/-- In a thread: the same rules with the locality of the field's access. -/
theorem in_thread (p : Ptr) (v : BitVec 8 × BitVec 32 × BitVec 8) (x : BitVec 32) :
    FTTotalTriple (up (@pts _ t3 p 4 v))
      (do let y ← load (BitVec 32) 4 (p.add 4); store 4 (p.add 4) x; pure y)
      (fun r => ⟪r = v.2.1⟫ ⋆ up (@pts _ t3 p 4 (v.1, x, v.2.2))) := by
  fsym

/-- A global tuple's field pointers are literals (`⟨some 7, 12⟩`: byte 4 of the tuple at
`⟨some 7, 8⟩`). -/
theorem literal_pointer (v : BitVec 8 × BitVec 32 × BitVec 8) (x : BitVec 8) :
    FTotalTriple (up (@pts _ t3 ⟨some 7, 8⟩ 4 v))
      (do let y ← load (BitVec 32) 4 (⟨some 7, 12⟩ : Ptr); store 1 (⟨some 7, 16⟩ : Ptr) x; pure y)
      (fun r => ⟪r = v.2.1⟫ ⋆ up (@pts _ t3 ⟨some 7, 8⟩ 4 (v.1, v.2.1, x))) := by
  fsym

section Big

open scoped Zig.BigEndian

/-- The tuple of a big-endian profile: its field dictionaries are the big-endian ones. -/
abbrev t3be : Enc (BitVec 8 × BitVec 32 × BitVec 8) :=
  Enc.tupleCons 0 (inferInstance : Enc (BitVec 8)) (Enc.tupleCons 4 (inferInstance : Enc (BitVec 32))
    (Enc.tupleLast 12 4 8 (inferInstance : Enc (BitVec 8))))

/-- (The two byte orders' dictionaries differ.) -/
theorem t3be_bytes : t3be.encode (1, 0x02030405, 6) ≠ t3.encode (1, 0x02030405, 6) := by
  decide +kernel

theorem load_big (p : Ptr) (v : BitVec 8 × BitVec 32 × BitVec 8) :
    FTotalTriple (up (@pts _ t3be p 4 v)) (load (BitVec 32) 4 (p.add 4))
      (fun r => ⟪r = v.2.1⟫ ⋆ up (@pts _ t3be p 4 v)) := by
  fsym

theorem store_big (p : Ptr) (v : BitVec 8 × BitVec 32 × BitVec 8) (x : BitVec 32) (y : BitVec 8) :
    FTotalTriple (up (@pts _ t3be p 4 v)) (do store 4 (p.add 4) x; store 1 (p.add 8) y)
      (fun _ => up (@pts _ t3be p 4 (v.1, x, y))) := by
  fsym

/-- A little-endian tuple's field is not read with the big-endian dictionary. -/
example (p : Ptr) (v : BitVec 8 × BitVec 32 × BitVec 8) : True := by
  fail_if_success
    have : FTotalTriple (up (@pts _ t3 p 4 v)) (load (BitVec 32) 4 (p.add 4))
        (fun _ => up (@pts _ t3 p 4 v)) := by
      fsym
  trivial

end Big

/-! ## Fields of fields -/

/-- `struct { u8, struct { u16, u64 } }`. -/
abbrev pair : Enc (BitVec 16 × BitVec 64) :=
  Enc.tupleCons 0 (inferInstance : Enc (BitVec 16))
    (Enc.tupleLast 16 8 8 (inferInstance : Enc (BitVec 64)))
abbrev nested : Enc (BitVec 8 × (BitVec 16 × BitVec 64)) :=
  Enc.tupleCons 0 (inferInstance : Enc (BitVec 8)) (Enc.tupleLast 24 8 8 pair)

/-- A field of the inner tuple, and the inner tuple whole. -/
theorem tuple_in_tuple (p : Ptr) (v : BitVec 8 × (BitVec 16 × BitVec 64)) (x : BitVec 64) :
    FTotalTriple (up (@pts _ nested p 8 v))
      (do store 8 (p.add 16) x; let a ← load (BitVec 16) 2 (p.add 8)
          let q ← @load _ pair 8 (p.add 8); pure (a, q))
      (fun r => ⟪r = (v.2.1, (v.2.1, x))⟫ ⋆ up (@pts _ nested p 8 (v.1, (v.2.1, x)))) := by
  fsym

/-- `struct { u8, []u8 }`: the slice's pointer and length are fields of a struct in the tuple. -/
theorem slice_in_tuple (p : Ptr) (v : BitVec 8 × Slice) (n : BitVec 64) :
    letI := Enc.tupleCons 0 (inferInstance : Enc (BitVec 8))
      (Enc.tupleLast 24 8 8 (inferInstance : Enc Slice))
    FTotalTriple (up (pts p 8 v))
      (do let q ← load Ptr 8 (p.add 8); store 8 (p.add 16) n; pure q)
      (fun r => ⟪r = v.2.ptr⟫ ⋆ up (pts p 8 (v.1, (⟨v.2.ptr, n⟩ : Slice)))) := by
  fsym

/-- A struct with a tuple field, as the translator writes it (`Holder` of the tuple-memory
fixture): the field is stored by the tuple's dictionary. -/
structure Holder where
  tag : BitVec 8
  pair : BitVec 16 × BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Holder :=
  Zig.Enc.record 12 4 (fun (v : Holder) => (v.tag, v.pair)) (fun t => ({ tag := t.1, pair := t.2 } : Holder)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.last 0 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 16)) (Zig.Enc.tupleLast 8 4 4 (inferInstance : Zig.Enc (BitVec 32))))))

theorem tuple_in_struct (p : Ptr) (h : Holder) (x : BitVec 32) (t : BitVec 8) :
    FTotalTriple (up (pts p 4 h))
      (do let a ← load (BitVec 16) 2 p; store 4 (p.add 4) x; store 1 (p.add 8) t; pure a)
      (fun r => ⟪r = h.pair.1⟫ ⋆ up (pts p 4 ({ tag := t, pair := (h.pair.1, x) } : Holder))) := by
  fsym

/-! ## Rejected -/

/-- A dictionary whose fields overlap (a `u32` at byte 2 under the `u32` at 0): a store into one
changes the other, so it has no field view (the bytes 2 and 3 are both's). -/
abbrev overlap : Enc (BitVec 32 × BitVec 32) :=
  Enc.tupleCons 0 (inferInstance : Enc (BitVec 32)) (Enc.tupleLast 8 2 2 (inferInstance : Enc (BitVec 32)))

set_option linter.unusedVariables false in
/-- Overlapping field ranges: neither field is written through its pointer. -/
example (p : Ptr) (v : BitVec 32 × BitVec 32) (x : BitVec 32) : True := by
  fail_if_success
    have : FTotalTriple (up (@pts _ overlap p 4 v)) (store 4 p x)
        (fun _ => up (@pts _ overlap p 4 (x, v.2))) := by
      fsym
  fail_if_success
    have : FTotalTriple (up (@pts _ overlap p 4 v)) (store 2 (p.add 2) x)
        (fun _ => up (@pts _ overlap p 4 (v.1, x))) := by
      fsym
  trivial

/-- The rejected store is wrong of the model: the first field written, the second reads back
changed. -/
theorem overlap_wrong :
    (overlap.decode (writeBytes ((Array.replicate 8 (.int 0))) 0 (Enc.encode (0xffffffff : BitVec 32)))).run =
      some (.ok (0xffffffff, 0xffff)) := by
  decide +kernel

set_option linter.unusedVariables false in
/-- A pointer to another field, to bytes across fields, to padding, or of another type gives no
field's value. -/
example (p : Ptr) (v : BitVec 8 × BitVec 32 × BitVec 8) (x : BitVec 8) : True := by
  -- the last field's pointer does not read the first field
  fail_if_success
    have : FTotalTriple (up (@pts _ t3 p 4 v)) (load (BitVec 8) 1 (p.add 8))
        (fun r => ⟪r = v.1⟫ ⋆ up (@pts _ t3 p 4 v)) := by
      fsym
  -- a store into the last field leaves the first
  fail_if_success
    have : FTotalTriple (up (@pts _ t3 p 4 v)) (store 1 (p.add 8) x)
        (fun _ => up (@pts _ t3 p 4 (x, v.2))) := by
      fsym
  -- the `u32` at 4 is not at 8
  fail_if_success
    have : FTotalTriple (up (@pts _ t3 p 4 v)) (load (BitVec 32) 4 (p.add 8))
        (fun r => ⟪r = v.2.1⟫ ⋆ up (@pts _ t3 p 4 v)) := by
      fsym
  -- padding (byte 1) is no field
  fail_if_success
    have : FTotalTriple (up (@pts _ t3 p 4 v)) (load (BitVec 8) 1 (p.add 1))
        (fun _ => up (@pts _ t3 p 4 v)) := by
      fsym
  trivial

end SepAuto.Tuples
