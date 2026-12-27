import ZigLean.Sep.Fsym.AutoAll

/-!
# Item pointers however they were computed (`docs/proof-automation.md`)

A moving pointer, an index before it and a C pointer's signed index (`Ptr.elemSigned`) are items of
the owned array by their offset (`FTotalTriple.arr_loadAt`/`arr_storeAt`), at every index width and
item size. The items `vs[i]` and `vs[j]` of equal indices are equal although their bounds are other
proofs (`congrArgs`). A run of `n` items loads as one `[n]T` (`FTotalTriple.arr_loadVecAt`). A field of
an item (`xs[i].f`) is read and written in place (`FTotalTriple.arr_loadFieldOf` and the rules after it).
-/

namespace SepAuto.ItemPtr

open Zig Zig.FAssn

variable {p : Ptr} {b A : Nat}

/-- The item before a moving pointer, 32-bit index (wasm32), 8-byte items. -/
theorem load_before {vs : List (BitVec 64)} {k : Nat} (h0 : 0 < k) (hk : k < vs.length) :
    FTotalTriple (up (arr p vs))
      (Zig.load (BitVec 64) 8 ((p.add (8 * k)).elemSigned 8 (4294967295 : BitVec 32)))
      (fun r => ⟪r = vs[k - 1]⟫ ⋆ up (arr p vs)) := by
  fsym

/-- The items before and after a moving pointer by `ptr_sub`, unsigned and signed. -/
theorem store_around {vs : List (BitVec 16)} {k : Nat} (h0 : 0 < k) (hk : k + 1 < vs.length) :
    FTotalTriple (up (arr p vs))
      (do let x ← Zig.load (BitVec 16) 2 ((p.add (2 * k)).elemSub 2 (1 : BitVec 64))
          Zig.store 2 ((p.add (2 * k)).elemSubSigned 2 (4294967295 : BitVec 32)) x)
      (fun _ => up (arr p (vs.set (k + 1) vs[k - 1]))) := by
  fsym

/-- Four items as one `[4]T` from a moving pointer (`buf[k..][0..4].*`); the array stays whole. -/
theorem load_vector {vs : List (BitVec 16)} {k : Nat} (hk : k + 4 ≤ vs.length) :
    FTotalTriple (up (arr p vs)) (Zig.load (Vector (BitVec 16) 4) 2 (p.add (2 * k)))
      (fun v => ⟪v = itemsAt vs k 4 hk⟫ ⋆ up (arr p vs)) := by
  fsym

/-- `p.*[i]` as Zig 0.14.1 and 0.15.2 lower it: the whole array, then an item of the value. -/
theorem load_whole {vs : List (BitVec 16)} {i : BitVec 64} (hl : vs.length = 4) (hi : i.toNat < 4) :
    FTotalTriple (up (arr p vs))
      ((do let v ← Zig.callM (Zig.load (Vector (BitVec 16) 4) 2 p)
           Zig.callR (Zig.vindex v i) : Zig.MM Unit (BitVec 16)).run' ())
      (fun r => ⟪r = vs[i.toNat]⟫ ⋆ up (arr p vs)) := by
  fsym

/-- Forming the pointer one past the end, by a signed offset. -/
theorem project_end {vs : List (BitVec 32)} {k : Nat} {i : BitVec 64} (hb : p.block = some b)
    (hi : (k : Int) + i.toInt = vs.length) (hk : k < vs.length) :
    FTotalTriple (known b A ⋆ up (arr p vs)) (Zig.ptrProject (p.add (4 * k)) (·.elemSigned 4 i))
      (fun r => ⟪r.off = p.off + 4 * vs.length⟫ ⋆ (known b A ⋆ up (arr p vs))) := by
  fsym

/-- Items of equal indices, the bounds other proofs. -/
theorem items_eq {vs : List (BitVec 32)} {i j k : Nat} (hi : i < vs.length) (hj : j + k < vs.length)
    (h : i = k + j) : vs[i] = vs[j + k] := by
  fsym_arith

/-- The same in an owned array. -/
theorem owned_items_eq {vs : List (BitVec 32)} {i j k : Nat} (hi : i < vs.length)
    (hj : j + k < vs.length) (h : i = k + j) :
    EUpd (up (arr p (vs.set 0 vs[i]))) (up (arr p (vs.set 0 vs[j + k]))) := by
  fsym_entail

set_option linter.unusedVariables false in
/-- Rejected: a run of items that ends past the array. -/
example {vs : List (BitVec 16)} {k : Nat} (hk : k + 3 ≤ vs.length) : True := by
  fail_if_success
    have : FTotalTriple (up (arr p vs)) (Zig.load (Vector (BitVec 16) 4) 2 (p.add (2 * k)))
        (fun _ => up (arr p vs)) := by fsym; done
  trivial

set_option linter.unusedVariables false in
/-- Rejected: the item before the first one. -/
example {vs : List (BitVec 64)} (hk : 0 < vs.length) : True := by
  fail_if_success
    have : FTotalTriple (up (arr p vs))
        (Zig.load (BitVec 64) 8 (p.elemSigned 8 (4294967295 : BitVec 32)))
        (fun _ => up (arr p vs)) := by fsym; done
  trivial

set_option linter.unusedVariables false in
/-- Rejected: a pointer between two items. -/
example {vs : List (BitVec 64)} {k : Nat} (hk : k + 1 < vs.length) : True := by
  fail_if_success
    have : FTotalTriple (up (arr p vs)) (Zig.load (BitVec 64) 8 (p.add (8 * k + 4)))
        (fun _ => up (arr p vs)) := by fsym; done
  trivial

set_option linter.unusedVariables false in
/-- Rejected: another item. -/
example {vs : List (BitVec 32)} {i j : Nat} (hi : i < vs.length) (hj : j + 1 < vs.length)
    (h : i = j) : True := by
  fail_if_success
    have : vs[i] = vs[j + 1] := by fsym_arith; done
  trivial

/-! ## A field of an item -/

/-- An item with padding between its fields, as the translator writes it. -/
structure Row where
  tag : BitVec 8
  name : Zig.Slice
  count : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Row :=
  Zig.Enc.record 32 8 (fun (v : Row) => (v.tag, v.name, v.count))
    (fun t => ({ tag := t.1, name := t.2.1, count := t.2.2 } : Row))
    (Zig.Enc.Parts.cons 24 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Slice)) (Zig.Enc.Parts.last 16 (inferInstance : Zig.Enc (BitVec 32)))))

/-- `rows[i].count`, and the item still a whole. -/
theorem load_field {rows : List Row} {i : BitVec 64} (hi : i.toNat < rows.length) :
    FTotalTriple (up (arr p rows))
      (do let n ← Zig.load (BitVec 32) 4 ((p.elem 32 i).add 16)
          let r ← Zig.load Row 8 (p.elem 32 i)
          pure (n, r))
      (fun r => ⟪r = (rows[i.toNat].count, rows[i.toNat])⟫ ⋆ up (arr p rows)) := by
  fsym

/-- `rows[i].name.len`, a field of a field, 32-bit index. -/
theorem load_field_len {rows : List Row} {i : BitVec 32} (hi : i.toNat < rows.length) :
    FTotalTriple (up (arr p rows)) (Zig.load (BitVec 64) 8 ((p.elemOf 32 i).add 8))
      (fun r => ⟪r = rows[i.toNat].name.len⟫ ⋆ up (arr p rows)) := by
  fsym

/-- The field at byte 0, through the item's pointer itself, and through the array's. -/
theorem load_first {rows : List Row} {i : BitVec 64} (hi : i.toNat < rows.length) :
    FTotalTriple (up (arr p rows))
      (do let a ← Zig.load Zig.Slice 8 (p.elem 32 i); let b ← Zig.load Zig.Slice 8 p; pure (a, b))
      (fun r => ⟪r = (rows[i.toNat].name, rows[0].name)⟫ ⋆ up (arr p rows)) := by
  fsym

/-- `rows[i].count = c`: the other fields and items stay. -/
theorem store_field {rows : List Row} {i : BitVec 64} (hi : i.toNat < rows.length) (c : BitVec 32) :
    FTotalTriple (up (arr p rows)) (Zig.store 4 ((p.elem 32 i).add 16) c)
      (fun _ => up (arr p (rows.set i.toNat { rows[i.toNat] with count := c }))) := by
  fsym

/-- `rows[0].name = s`, through the array's own pointer. -/
theorem store_first {rows : List Row} (h0 : 0 < rows.length) (s : Zig.Slice) :
    FTotalTriple (up (arr p rows)) (Zig.store 8 p s)
      (fun _ => up (arr p (rows.set 0 { rows[0] with name := s }))) := by
  fsym

set_option linter.unusedVariables false in
/-- Rejected: a field of an item that may be past the end. -/
example {rows : List Row} {i : BitVec 64} (hi : i.toNat ≤ rows.length) : True := by
  fail_if_success
    have : FTotalTriple (up (arr p rows)) (Zig.load (BitVec 32) 4 ((p.elem 32 i).add 16))
        (fun _ => up (arr p rows)) := by fsym; done
  trivial

set_option linter.unusedVariables false in
/-- Rejected: bytes of an item that are no field (its padding). -/
example {rows : List Row} {i : BitVec 64} (hi : i.toNat < rows.length) : True := by
  fail_if_success
    have : FTotalTriple (up (arr p rows)) (Zig.load (BitVec 32) 4 ((p.elem 32 i).add 20))
        (fun _ => up (arr p rows)) := by fsym; done
  trivial

set_option linter.unusedVariables false in
/-- Rejected: an alignment that the item does not give. -/
example {rows : List Row} {i : BitVec 64} (hi : i.toNat < rows.length) : True := by
  fail_if_success
    have : FTotalTriple (up (arr p rows)) (Zig.load (BitVec 32) 32 ((p.elem 32 i).add 16))
        (fun _ => up (arr p rows)) := by fsym; done
  trivial

set_option linter.unusedVariables false in
/-- Rejected: the value of another field. -/
example {rows : List Row} {i : BitVec 64} (hi : i.toNat < rows.length) : True := by
  fail_if_success
    have : FTotalTriple (up (arr p rows)) (Zig.load (BitVec 8) 1 ((p.elem 32 i).add 24))
        (fun r => ⟪r = rows[i.toNat].count.setWidth 8⟫ ⋆ up (arr p rows)) := by fsym; done
  trivial

end SepAuto.ItemPtr
