import Proofs.Lists.Grants
import Proofs.Lists.LinkedCases
import Proofs.Lists.Open.V0_14_1.H_6c696e7578.Gen
import Proofs.Lists.Open.V0_15_2.H_6c696e7578.Gen
import Proofs.Lists.Open.V0_16_0.H_6c696e7578.Gen
import Proofs.Lists.Open.V0_17_1.H_6c696e7578.Gen

/-!
# `destroy`'s contract for each Open interface case with its own translation

The theorems of `Proofs/Lists/AllocNode.lean`, with the same statements, over each Open interface
case's own translation (Proofs/Lists/Open/V…/H_…/Gen.lean: the lists program of
tests/roadmap/interfaces/air/<v>/lists for Zig 0.14.1, 0.15.2, 0.16.0 and 0.17.1 on
Linux, docs/interfaces.md). `fsym` walks that case's own `destroy`.
Each case's `destroy_fields` is the contract that the generated invariant of that case's
`freeAll` loop is read from (Proofs/Lists/AllocInv/V…/H_….lean, scripts/invgen.py `OPEN_CASES`).
Each block is the public module's, copied by `scripts/gen-integrity.py write-instances` and checked
by `scripts/gen-integrity.py instances`, which requires one block per case.
-/

open Zig Zig.FAssn

namespace Lists.OpenContracts.V0_15_2.H_6c696e7578.Alloc

open Lists.Open.V0_15_2.H_6c696e7578
open Lists.Alloc (destroy_of_grant)

-- BEGIN case instances
/-! ## Nodes -/

/-- The rest of a node's grant for the fee `φ` besides its fields. -/
abbrev nodeRest (I : FAllocInv) (φ : Frac) (p : Ptr) : FAssn :=
  I.fieldsRest Node (Enc.log2Align Node) φ p

/-- A node that `I`'s allocator granted for the fee `φ`. -/
abbrev node (I : FAllocInv) (φ : Frac) (p : Ptr) (v : BitVec 32) (q : Option Ptr) : FAssn :=
  Linked.node (nodeRest I φ) p v q

/-- The list at `hd` of nodes that `I`'s allocator granted for the fee `φ` holds `xs`. -/
abbrev list (I : FAllocInv) (φ : Frac) (hd : Option Ptr) (xs : List (BitVec 32)) : FAssn :=
  Linked.list (nodeRest I φ) hd xs

/-- The layout of `Node` in this translation: its fields fit in a grant for a `Node`. -/
theorem node_fits : Enc.IsRecord.Fits Node (Enc.log2Align Node) :=
  ⟨by decide, by decide⟩

/-! ## The allocator -/

/-- The alignment argument of the generated entries, from its log2. -/
def al (k : Nat) : mem_Alignment := ⟨BitVec.ofNat 6 k⟩

variable [Ext]

/-- The environment's allocator entries: `Ext.call0` (`alloc`), `Ext.call1` (`remap`) and
`Ext.call2` (`free`); `e`'s `resize`, which the program never calls. -/
def env (e : AllocEnv Tgt) : AllocEnv Tgt :=
  { e with
    alloc := fun f a => Ext.call0 f a.1 a.2.1 (al a.2.2.1) a.2.2.2
    remap := fun f a => Ext.call1 f a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2
    free := fun f a => Ext.call2 f a.1 a.2.1 (al a.2.2.1) a.2.2.2 }

variable (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-! ## `destroy` -/

/-- `destroy` of a grant: its fee back, and what the allocator tells about the freed pointer
(`FAllocInv.freed`). -/
theorem destroy_grant (p : Ptr) (bs : Array Byte) (hbs : bs.size = Enc.size Node)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted p (Enc.log2Align Node) φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) := by
  unfold mem_Allocator_destroy__anon_a9add1f02861
  fsym [CAllocSpec.free h]

/-- **The contract of `destroy` on a node**: its grant goes back to the allocator. The generated
invariant of `freeAll`'s loop is read from this contract (`Proofs/Lists/AllocInv.lean`). -/
theorem destroy_fields (p : Ptr) (v : BitVec 32) (q : Option Ptr)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (node I φ p v q ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) :=
  destroy_of_grant node_fits fun bs hbs => destroy_grant ctx vtp fns I e φ p bs hbs h
-- END case instances

end Lists.OpenContracts.V0_15_2.H_6c696e7578.Alloc

namespace Lists.OpenContracts.V0_16_0.H_6c696e7578.Alloc

open Lists.Open.V0_16_0.H_6c696e7578
open Lists.Alloc (destroy_of_grant)

-- BEGIN case instances
/-! ## Nodes -/

/-- The rest of a node's grant for the fee `φ` besides its fields. -/
abbrev nodeRest (I : FAllocInv) (φ : Frac) (p : Ptr) : FAssn :=
  I.fieldsRest Node (Enc.log2Align Node) φ p

/-- A node that `I`'s allocator granted for the fee `φ`. -/
abbrev node (I : FAllocInv) (φ : Frac) (p : Ptr) (v : BitVec 32) (q : Option Ptr) : FAssn :=
  Linked.node (nodeRest I φ) p v q

/-- The list at `hd` of nodes that `I`'s allocator granted for the fee `φ` holds `xs`. -/
abbrev list (I : FAllocInv) (φ : Frac) (hd : Option Ptr) (xs : List (BitVec 32)) : FAssn :=
  Linked.list (nodeRest I φ) hd xs

/-- The layout of `Node` in this translation: its fields fit in a grant for a `Node`. -/
theorem node_fits : Enc.IsRecord.Fits Node (Enc.log2Align Node) :=
  ⟨by decide, by decide⟩

/-! ## The allocator -/

/-- The alignment argument of the generated entries, from its log2. -/
def al (k : Nat) : mem_Alignment := ⟨BitVec.ofNat 6 k⟩

variable [Ext]

/-- The environment's allocator entries: `Ext.call0` (`alloc`), `Ext.call1` (`remap`) and
`Ext.call2` (`free`); `e`'s `resize`, which the program never calls. -/
def env (e : AllocEnv Tgt) : AllocEnv Tgt :=
  { e with
    alloc := fun f a => Ext.call0 f a.1 a.2.1 (al a.2.2.1) a.2.2.2
    remap := fun f a => Ext.call1 f a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2
    free := fun f a => Ext.call2 f a.1 a.2.1 (al a.2.2.1) a.2.2.2 }

variable (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-! ## `destroy` -/

/-- `destroy` of a grant: its fee back, and what the allocator tells about the freed pointer
(`FAllocInv.freed`). -/
theorem destroy_grant (p : Ptr) (bs : Array Byte) (hbs : bs.size = Enc.size Node)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted p (Enc.log2Align Node) φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) := by
  unfold mem_Allocator_destroy__anon_a9add1f02861
  fsym [CAllocSpec.free h]

/-- **The contract of `destroy` on a node**: its grant goes back to the allocator. The generated
invariant of `freeAll`'s loop is read from this contract (`Proofs/Lists/AllocInv.lean`). -/
theorem destroy_fields (p : Ptr) (v : BitVec 32) (q : Option Ptr)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (node I φ p v q ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) :=
  destroy_of_grant node_fits fun bs hbs => destroy_grant ctx vtp fns I e φ p bs hbs h
-- END case instances

end Lists.OpenContracts.V0_16_0.H_6c696e7578.Alloc

namespace Lists.OpenContracts.V0_17_1.H_6c696e7578.Alloc

open Lists.Open.V0_17_1.H_6c696e7578
open Lists.Alloc (destroy_of_grant)

-- BEGIN case instances
/-! ## Nodes -/

/-- The rest of a node's grant for the fee `φ` besides its fields. -/
abbrev nodeRest (I : FAllocInv) (φ : Frac) (p : Ptr) : FAssn :=
  I.fieldsRest Node (Enc.log2Align Node) φ p

/-- A node that `I`'s allocator granted for the fee `φ`. -/
abbrev node (I : FAllocInv) (φ : Frac) (p : Ptr) (v : BitVec 32) (q : Option Ptr) : FAssn :=
  Linked.node (nodeRest I φ) p v q

/-- The list at `hd` of nodes that `I`'s allocator granted for the fee `φ` holds `xs`. -/
abbrev list (I : FAllocInv) (φ : Frac) (hd : Option Ptr) (xs : List (BitVec 32)) : FAssn :=
  Linked.list (nodeRest I φ) hd xs

/-- The layout of `Node` in this translation: its fields fit in a grant for a `Node`. -/
theorem node_fits : Enc.IsRecord.Fits Node (Enc.log2Align Node) :=
  ⟨by decide, by decide⟩

/-! ## The allocator -/

/-- The alignment argument of the generated entries, from its log2. -/
def al (k : Nat) : mem_Alignment := ⟨BitVec.ofNat 6 k⟩

variable [Ext]

/-- The environment's allocator entries: `Ext.call0` (`alloc`), `Ext.call1` (`remap`) and
`Ext.call2` (`free`); `e`'s `resize`, which the program never calls. -/
def env (e : AllocEnv Tgt) : AllocEnv Tgt :=
  { e with
    alloc := fun f a => Ext.call0 f a.1 a.2.1 (al a.2.2.1) a.2.2.2
    remap := fun f a => Ext.call1 f a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2
    free := fun f a => Ext.call2 f a.1 a.2.1 (al a.2.2.1) a.2.2.2 }

variable (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-! ## `destroy` -/

/-- `destroy` of a grant: its fee back, and what the allocator tells about the freed pointer
(`FAllocInv.freed`). -/
theorem destroy_grant (p : Ptr) (bs : Array Byte) (hbs : bs.size = Enc.size Node)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted p (Enc.log2Align Node) φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) := by
  unfold mem_Allocator_destroy__anon_a9add1f02861
  fsym [CAllocSpec.free h]

/-- **The contract of `destroy` on a node**: its grant goes back to the allocator. The generated
invariant of `freeAll`'s loop is read from this contract (`Proofs/Lists/AllocInv.lean`). -/
theorem destroy_fields (p : Ptr) (v : BitVec 32) (q : Option Ptr)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (node I φ p v q ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) :=
  destroy_of_grant node_fits fun bs hbs => destroy_grant ctx vtp fns I e φ p bs hbs h
-- END case instances

end Lists.OpenContracts.V0_17_1.H_6c696e7578.Alloc

namespace Lists.OpenContracts.V0_14_1.H_6c696e7578.Alloc

open Lists.Open.V0_14_1.H_6c696e7578
open Lists.Alloc (destroy_of_grant)

-- BEGIN case instances
/-! ## Nodes -/

/-- The rest of a node's grant for the fee `φ` besides its fields. -/
abbrev nodeRest (I : FAllocInv) (φ : Frac) (p : Ptr) : FAssn :=
  I.fieldsRest Node (Enc.log2Align Node) φ p

/-- A node that `I`'s allocator granted for the fee `φ`. -/
abbrev node (I : FAllocInv) (φ : Frac) (p : Ptr) (v : BitVec 32) (q : Option Ptr) : FAssn :=
  Linked.node (nodeRest I φ) p v q

/-- The list at `hd` of nodes that `I`'s allocator granted for the fee `φ` holds `xs`. -/
abbrev list (I : FAllocInv) (φ : Frac) (hd : Option Ptr) (xs : List (BitVec 32)) : FAssn :=
  Linked.list (nodeRest I φ) hd xs

/-- The layout of `Node` in this translation: its fields fit in a grant for a `Node`. -/
theorem node_fits : Enc.IsRecord.Fits Node (Enc.log2Align Node) :=
  ⟨by decide, by decide⟩

/-! ## The allocator -/

/-- The alignment argument of the generated entries, from its log2. -/
def al (k : Nat) : mem_Alignment := ⟨BitVec.ofNat 6 k⟩

variable [Ext]

/-- The environment's allocator entries: `Ext.call0` (`alloc`), `Ext.call1` (`remap`) and
`Ext.call2` (`free`); `e`'s `resize`, which the program never calls. -/
def env (e : AllocEnv Tgt) : AllocEnv Tgt :=
  { e with
    alloc := fun f a => Ext.call0 f a.1 a.2.1 (al a.2.2.1) a.2.2.2
    remap := fun f a => Ext.call1 f a.1 a.2.1 (al a.2.2.1) a.2.2.2.1 a.2.2.2.2
    free := fun f a => Ext.call2 f a.1 a.2.1 (al a.2.2.1) a.2.2.2 }

variable (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-! ## `destroy` -/

/-- `destroy` of a grant: its fee back, and what the allocator tells about the freed pointer
(`FAllocInv.freed`). -/
theorem destroy_grant (p : Ptr) (bs : Array Byte) (hbs : bs.size = Enc.size Node)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted p (Enc.log2Align Node) φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) := by
  unfold mem_Allocator_destroy__anon_a9add1f02861
  fsym [CAllocSpec.free h]

/-- **The contract of `destroy` on a node**: its grant goes back to the allocator. The generated
invariant of `freeAll`'s loop is read from this contract (`Proofs/Lists/AllocInv.lean`). -/
theorem destroy_fields (p : Ptr) (v : BitVec 32) (q : Option Ptr)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (node I φ p v q ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) :=
  destroy_of_grant node_fits fun bs hbs => destroy_grant ctx vtp fns I e φ p bs hbs h
-- END case instances

end Lists.OpenContracts.V0_14_1.H_6c696e7578.Alloc
