import ZigLean.Sep.Core.Loop
import ZigLean.Sep.Fsym.Auto
import ZigLean.Sep.Inv.ListSeg
import ZigLean.Sep.Alloc.GrantFields

/-!
# A struct's fields as a specification states them (`ptsFields`, P09)

A specification names a translated struct's type and its fields' values; the offsets are the
translation's (`Enc.record`). `fsym` unfolds the atom into the fields' `pts`. The same statements
are proved here for two layouts of one struct (`Auto`: `next` first; `Ext`: `val` first), for a
struct with a struct field, and for lists of such nodes, whose generated invariants state their
own node: a view between the lists of two nodes (`listSeg_mono`, any registered congruence) and a
view between two alignments of a typed value (`EUpd.pts_align_le`, `EUpd.pts_align_of`). A node of
another layout or with a field of another type is none of these (fail closed).
-/

namespace SepAuto.StructAtoms

open Zig Zig.FAssn

/-- As Zig lays a plain `struct` out: the wider field first. -/
structure Auto where
  val : BitVec 32
  next : Option Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Auto :=
  Zig.Enc.record 16 8 (fun (v : Auto) => (v.val, v.next))
    (fun t => ({ val := t.1, next := t.2 } : Auto))
    (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Option Ptr))))

/-- The same fields in an `extern struct`: in the order of their declaration. -/
structure Ext where
  val : BitVec 32
  next : Option Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Ext :=
  Zig.Enc.record 16 8 (fun (v : Ext) => (v.val, v.next))
    (fun t => ({ val := t.1, next := t.2 } : Ext))
    (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Option Ptr))))

/-- A struct with a struct field. -/
structure Outer where
  tag : BitVec 8
  node : Ext
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Outer :=
  Zig.Enc.record 24 8 (fun (v : Outer) => (v.tag, v.node))
    (fun t => ({ tag := t.1, node := t.2 } : Outer))
    (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc Ext)))

/-! ## Programs -/

/-- A load of a field, at the layout's offset. -/
theorem load_val (p : Ptr) (v : Auto) :
    FTotalTriple (ptsFields p v ⋆ plain) (Zig.load (BitVec 32) 4 (p.add 8))
      (fun r => ⟪r = v.val⟫ ⋆ (ptsFields p v ⋆ plain)) := by
  fsym

/-- The same in the other layout. -/
theorem load_val_ext (p : Ptr) (v : Ext) :
    FTotalTriple (ptsFields p v ⋆ plain) (Zig.load (BitVec 32) 4 p)
      (fun r => ⟪r = v.val⟫ ⋆ (ptsFields p v ⋆ plain)) := by
  fsym

/-- A store to a field changes that field of the value. -/
theorem store_next (p : Ptr) (v : Ext) (q : Option Ptr) :
    FTotalTriple (ptsFields p v ⋆ plain) (Zig.store 8 (p.add 8) q)
      (fun _ => ptsFields p { v with next := q } ⋆ plain) := by
  fsym

/-- A field of the struct field: its `pts` is split at the load. -/
theorem load_inner (p : Ptr) (v : Outer) :
    FTotalTriple (ptsFields p v ⋆ plain) (Zig.load (Option Ptr) 8 (p.add 8))
      (fun r => ⟪r = v.node.next⟫ ⋆ (ptsFields p v ⋆ plain)) := by
  fsym

set_option linter.unusedVariables false in
/-- The offset of the field in the other layout is rejected. -/
example (p : Ptr) (v : Ext) : True := by
  fail_if_success
    have : FTotalTriple (ptsFields p v ⋆ plain) (Zig.load (BitVec 32) 4 (p.add 8))
        (fun r => ⟪r = v.val⟫ ⋆ (ptsFields p v ⋆ plain)) := by
      fsym; done
  trivial

/-! ## Lists over another statement of the node -/

/-- A list of structs is one of its nodes' fields, as a generated invariant states them. -/
theorem list_fields (X : Ptr → FAssn) (hd : Option Ptr) (xs : List (BitVec 32)) :
    EUpd (listSeg (fun p v q => ptsFields p ({ val := v, next := q } : Auto) ⋆ X p) hd none xs)
      (listSeg (fun p v q => up (pts p 8 q) ⋆ up (pts (p.add 8) 4 v) ⋆ X p) hd none xs) := by
  fsym_entail

/-- And back, with the other layout; the item is owned at the alignment of an access to it. -/
theorem list_fields_ext (X : Ptr → FAssn) (hd : Option Ptr) (xs : List (BitVec 32)) :
    EUpd (listSeg (fun p v q => up (pts (p.add 8) 8 q) ⋆ up (pts p 8 v) ⋆ X p) hd none xs)
      (listSeg (fun p v q => ptsFields p ({ val := v, next := q } : Ext) ⋆ X p) hd none xs) := by
  fsym_entail

set_option linter.unusedVariables false in
/-- A list of nodes in the other layout is rejected. -/
example (X : Ptr → FAssn) (hd : Option Ptr) (xs : List (BitVec 32)) : True := by
  fail_if_success
    have : EUpd (listSeg (fun p v q => ptsFields p ({ val := v, next := q } : Ext) ⋆ X p) hd none xs)
        (listSeg (fun p v q => up (pts p 8 q) ⋆ up (pts (p.add 8) 4 v) ⋆ X p) hd none xs) := by
      fsym_entail; done
  trivial

set_option linter.unusedVariables false in
/-- A node with a field of another type is rejected. -/
example (X : Ptr → FAssn) (hd : Option Ptr) (xs : List (BitVec 32)) : True := by
  fail_if_success
    have : EUpd (listSeg (fun p v q => ptsFields p ({ val := v, next := q } : Auto) ⋆ X p) hd none xs)
        (listSeg (fun p v q => up (pts p 8 q) ⋆ up (pts (p.add 8) 8 (v.setWidth 64)) ⋆ X p) hd none xs) := by
      fsym_entail; done
  trivial

set_option linter.unusedVariables false in
/-- What the nodes do not own is not made up: the rest `X` is missing. -/
example (X : Ptr → FAssn) (hd : Option Ptr) (xs : List (BitVec 32)) : True := by
  fail_if_success
    have : EUpd (listSeg (fun p v q => ptsFields p ({ val := v, next := q } : Auto)) hd none xs)
        (listSeg (fun p v q => up (pts p 8 q) ⋆ up (pts (p.add 8) 4 v) ⋆ X p) hd none xs) := by
      fsym_entail; done
  trivial

/-! ## Alignments -/

/-- A weaker alignment. -/
theorem align_weaker (p : Ptr) (v : BitVec 32) : EUpd (up (pts p 8 v)) (up (pts p 4 v)) := by
  fsym_entail

/-- A stronger alignment that a neighbour in the block gives. -/
theorem align_neighbour (p : Ptr) (v : BitVec 32) (q : Option Ptr) :
    EUpd (up (pts p 4 v) ⋆ up (pts (p.add 8) 8 q)) (up (pts p 8 v) ⋆ up (pts (p.add 8) 8 q)) := by
  fsym_entail

set_option linter.unusedVariables false in
/-- Without the neighbour it is rejected. -/
example (p : Ptr) (v : BitVec 32) : True := by
  fail_if_success
    have : EUpd (up (pts p 4 v)) (up (pts p 8 v)) := by fsym_entail; done
  trivial

set_option linter.unusedVariables false in
/-- A neighbour at a distance that is no multiple of the alignment does not give it. -/
example (p : Ptr) (v : BitVec 32) (q : Option Ptr) : True := by
  fail_if_success
    have : EUpd (up (pts p 4 v) ⋆ up (pts (p.add 4) 8 q)) (up (pts p 8 v) ⋆ up (pts (p.add 4) 8 q)) := by
      fsym_entail; done
  trivial

set_option linter.unusedVariables false in
/-- A value of another block does not give it. -/
example (p s : Ptr) (v : BitVec 32) (q : Option Ptr) : True := by
  fail_if_success
    have : EUpd (up (pts p 4 v) ⋆ up (pts s 8 q)) (up (pts p 8 v) ⋆ up (pts s 8 q)) := by
      fsym_entail; done
  trivial

/-! ## Grants -/

/-- A struct without padding. -/
structure Full where
  a : BitVec 32
  b : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Full :=
  Zig.Enc.record 8 4 (fun (v : Full) => (v.a, v.b))
    (fun t => ({ a := t.1, b := t.2 } : Full))
    (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 32))
      (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (BitVec 32))))

/-- Structs without padding inside a struct. -/
structure Twice where
  x : Full
  y : Full
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Twice :=
  Zig.Enc.record 16 4 (fun (v : Twice) => (v.x, v.y))
    (fun t => ({ x := t.1, y := t.2 } : Twice))
    (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc Full) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc Full)))

/-- A field without bytes. -/
structure Zero where
  a : BitVec 32
  z : Unit
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Zero :=
  Zig.Enc.record 4 4 (fun (v : Zero) => (v.a, v.z))
    (fun t => ({ a := t.1, z := t.2 } : Zero))
    (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc Unit)))

/-- A struct without bytes. -/
structure Nothing where
  z : Unit
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Nothing :=
  Zig.Enc.record 0 1 (fun (v : Nothing) => v.z) (fun t => ({ z := t } : Nothing))
    (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc Unit))

/-- The grant of a struct without padding is its fields and the rest, and these are the grant. -/
theorem full_fields (I : FAllocInv) (p : Ptr) (φ : Frac) (v : Full) :
    EUpd (I.grantedAs p 2 φ v) (ptsFields p v ⋆ I.fieldsRest Full 2 φ p) :=
  EUpd.fields_of_grantedAs ⟨by decide, by decide⟩

theorem full_grant (I : FAllocInv) (p : Ptr) (φ : Frac) (v : Full) :
    EUpd (ptsFields p v ⋆ I.fieldsRest Full 2 φ p) (I.grantedAs p 2 φ v) :=
  EUpd.grantedAs_of_fields ⟨by decide, by decide⟩

/-- The same for a struct with padding. -/
theorem auto_grant (I : FAllocInv) (p : Ptr) (φ : Frac) (v : Auto) :
    EUpd (ptsFields p v ⋆ I.fieldsRest Auto 3 φ p) (I.grantedAs p 3 φ v) :=
  EUpd.grantedAs_of_fields ⟨by decide, by decide⟩

/-- Structs inside a struct, without padding and with it. -/
theorem twice_grant (I : FAllocInv) (p : Ptr) (φ : Frac) (v : Twice) :
    EUpd (ptsFields p v ⋆ I.fieldsRest Twice 2 φ p) (I.grantedAs p 2 φ v) :=
  EUpd.grantedAs_of_fields ⟨by decide, by decide⟩

theorem outer_grant (I : FAllocInv) (p : Ptr) (φ : Frac) (v : Outer) :
    EUpd (ptsFields p v ⋆ I.fieldsRest Outer 3 φ p) (I.grantedAs p 3 φ v) :=
  EUpd.grantedAs_of_fields ⟨by decide, by decide⟩

/-- A field without bytes. -/
theorem zero_grant (I : FAllocInv) (p : Ptr) (φ : Frac) (v : Zero) :
    EUpd (ptsFields p v ⋆ I.fieldsRest Zero 2 φ p) (I.grantedAs p 2 φ v) :=
  EUpd.grantedAs_of_fields ⟨by decide, by decide⟩

/-- No byte at all. -/
theorem nothing_grant (I : FAllocInv) (p : Ptr) (φ : Frac) (v : Nothing) :
    EUpd (ptsFields p v ⋆ I.fieldsRest Nothing 0 φ p) (I.grantedAs p 0 φ v) :=
  EUpd.grantedAs_of_fields ⟨by decide, by decide⟩

/-- A larger alignment than the struct's. -/
theorem full_grant_aligned (I : FAllocInv) (p : Ptr) (φ : Frac) (v : Full) :
    EUpd (ptsFields p v ⋆ I.fieldsRest Full 6 φ p) (I.grantedAs p 6 φ v) :=
  EUpd.grantedAs_of_fields ⟨by decide, by decide⟩

/-- A grant at a weaker alignment than a field's does not fit. -/
example : ¬ Enc.IsRecord.Fits Auto 2 := fun h => absurd h.aligned (by decide)

end SepAuto.StructAtoms

-- Only the standard axioms: no `sorryAx`, no `native_decide` (`Lean.ofReduceBool`).
#print axioms SepAuto.StructAtoms.load_inner
#print axioms SepAuto.StructAtoms.list_fields_ext
#print axioms SepAuto.StructAtoms.full_fields
#print axioms SepAuto.StructAtoms.full_grant
