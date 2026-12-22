import Proofs.Lists.Grants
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

open Zig Zig.Full Zig.Full.FAssn

namespace Lists.OpenContracts.V0_15_2.H_6c696e7578.Alloc

open Lists.Open.V0_15_2.H_6c696e7578
open Lists.Alloc (node nodeRest destroy_of_grant)

-- BEGIN case instances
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

set_option maxRecDepth 20000 in
/-- `destroy` of a grant: its fee back, and what the allocator tells about the freed pointer
(`FAllocInv.freed`). -/
theorem destroy_grant (p : Ptr) (bs : Array Byte) (hbs : bs.size = 16)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted p 3 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) := by
  unfold mem_Allocator_destroy__anon_a9add1f02861
  fsym [CAllocSpec.free h]

set_option maxRecDepth 20000 in
/-- `destroy` of a node gives its grant back to the allocator. -/
theorem destroy_spec (p : Ptr) (v : BitVec 32) (q : Option Ptr)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (node I φ p v q ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) :=
  destroy_of_grant fun bs hbs => destroy_grant ctx vtp fns I e φ p bs hbs h

set_option maxRecDepth 20000 in
/-- **The contract of `destroy` on a node**, with the node's fields in view (the form the loop
body of `freeAll` has): the contract that the generated invariant of `freeAll`'s loop is read
from (`Proofs/Lists/AllocInv.lean`). -/
theorem destroy_fields (p : Ptr) (v : BitVec 32) (q : Option Ptr)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ ((up (pts p 8 q) ⋆ (up (pts (p.add 8) 4 v) ⋆ nodeRest I φ p)) ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) :=
  destroy_spec ctx vtp fns I e φ p v q h
-- END case instances

end Lists.OpenContracts.V0_15_2.H_6c696e7578.Alloc

namespace Lists.OpenContracts.V0_16_0.H_6c696e7578.Alloc

open Lists.Open.V0_16_0.H_6c696e7578
open Lists.Alloc (node nodeRest destroy_of_grant)

-- BEGIN case instances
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

set_option maxRecDepth 20000 in
/-- `destroy` of a grant: its fee back, and what the allocator tells about the freed pointer
(`FAllocInv.freed`). -/
theorem destroy_grant (p : Ptr) (bs : Array Byte) (hbs : bs.size = 16)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted p 3 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) := by
  unfold mem_Allocator_destroy__anon_a9add1f02861
  fsym [CAllocSpec.free h]

set_option maxRecDepth 20000 in
/-- `destroy` of a node gives its grant back to the allocator. -/
theorem destroy_spec (p : Ptr) (v : BitVec 32) (q : Option Ptr)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (node I φ p v q ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) :=
  destroy_of_grant fun bs hbs => destroy_grant ctx vtp fns I e φ p bs hbs h

set_option maxRecDepth 20000 in
/-- **The contract of `destroy` on a node**, with the node's fields in view (the form the loop
body of `freeAll` has): the contract that the generated invariant of `freeAll`'s loop is read
from (`Proofs/Lists/AllocInv.lean`). -/
theorem destroy_fields (p : Ptr) (v : BitVec 32) (q : Option Ptr)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ ((up (pts p 8 q) ⋆ (up (pts (p.add 8) 4 v) ⋆ nodeRest I φ p)) ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) :=
  destroy_spec ctx vtp fns I e φ p v q h
-- END case instances

end Lists.OpenContracts.V0_16_0.H_6c696e7578.Alloc

namespace Lists.OpenContracts.V0_17_1.H_6c696e7578.Alloc

open Lists.Open.V0_17_1.H_6c696e7578
open Lists.Alloc (node nodeRest destroy_of_grant)

-- BEGIN case instances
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

set_option maxRecDepth 20000 in
/-- `destroy` of a grant: its fee back, and what the allocator tells about the freed pointer
(`FAllocInv.freed`). -/
theorem destroy_grant (p : Ptr) (bs : Array Byte) (hbs : bs.size = 16)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted p 3 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) := by
  unfold mem_Allocator_destroy__anon_a9add1f02861
  fsym [CAllocSpec.free h]

set_option maxRecDepth 20000 in
/-- `destroy` of a node gives its grant back to the allocator. -/
theorem destroy_spec (p : Ptr) (v : BitVec 32) (q : Option Ptr)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (node I φ p v q ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) :=
  destroy_of_grant fun bs hbs => destroy_grant ctx vtp fns I e φ p bs hbs h

set_option maxRecDepth 20000 in
/-- **The contract of `destroy` on a node**, with the node's fields in view (the form the loop
body of `freeAll` has): the contract that the generated invariant of `freeAll`'s loop is read
from (`Proofs/Lists/AllocInv.lean`). -/
theorem destroy_fields (p : Ptr) (v : BitVec 32) (q : Option Ptr)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ ((up (pts p 8 q) ⋆ (up (pts (p.add 8) 4 v) ⋆ nodeRest I φ p)) ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) :=
  destroy_spec ctx vtp fns I e φ p v q h
-- END case instances

end Lists.OpenContracts.V0_17_1.H_6c696e7578.Alloc

namespace Lists.OpenContracts.V0_14_1.H_6c696e7578.Alloc

open Lists.Open.V0_14_1.H_6c696e7578
open Lists.Alloc (node nodeRest destroy_of_grant)

-- BEGIN case instances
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

set_option maxRecDepth 20000 in
/-- `destroy` of a grant: its fee back, and what the allocator tells about the freed pointer
(`FAllocInv.freed`). -/
theorem destroy_grant (p : Ptr) (bs : Array Byte) (hbs : bs.size = 16)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted p 3 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) := by
  unfold mem_Allocator_destroy__anon_a9add1f02861
  fsym [CAllocSpec.free h]

set_option maxRecDepth 20000 in
/-- `destroy` of a node gives its grant back to the allocator. -/
theorem destroy_spec (p : Ptr) (v : BitVec 32) (q : Option Ptr)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (node I φ p v q ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) :=
  destroy_of_grant fun bs hbs => destroy_grant ctx vtp fns I e φ p bs hbs h

set_option maxRecDepth 20000 in
/-- **The contract of `destroy` on a node**, with the node's fields in view (the form the loop
body of `freeAll` has): the contract that the generated invariant of `freeAll`'s loop is read
from (`Proofs/Lists/AllocInv.lean`). -/
theorem destroy_fields (p : Ptr) (v : BitVec 32) (q : Option Ptr)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ ((up (pts p 8 q) ⋆ (up (pts (p.add 8) 4 v) ⋆ nodeRest I φ p)) ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) :=
  destroy_spec ctx vtp fns I e φ p v q h
-- END case instances

end Lists.OpenContracts.V0_14_1.H_6c696e7578.Alloc
