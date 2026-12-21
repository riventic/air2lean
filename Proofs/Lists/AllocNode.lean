import Proofs.Lists.Grants
import Proofs.Lists.Linked

/-!
# `destroy`'s contract on the nodes of `examples/lists/lists.zig`

The specification that `Proofs/Lists/Alloc.lean` and the generated invariant of `freeAll`'s loop
(`Proofs/Lists/AllocInv.lean`, `air2lean-invgen --spec Proofs.Lists.AllocNode --contract
Lists.Alloc.destroy_fields`) share: the generator reads the contract of the call that the loop
hands each node to, so this module is its input and comes before the invariant.

The nodes that an allocator granted (`node I φ p v q`, `nodeRest`, `list`) are stated once for
every translation in `Proofs/Lists/Grants.lean`. `destroy_fields` is the contract of
`a.destroy(n)` on such a node, for every allocator that meets `CAllocSpec` (the environment's, at
the vtable `fns`): the node's fields and the rest of its grant go back, the fee `I.fee φ`
returns, and the allocator tells what it knows of the freed pointer (`FAllocInv.freed`). The walk
is `destroy_grant`, of a grant of 16 bytes; the node is one again by `destroy_of_grant`.

Each Open interface case that claims the allocator proofs has these theorems over its own
translation (`Proofs/Lists/AllocNodeCases.lean`: the block below, copied by
`scripts/gen-integrity.py write-instances`).
-/

namespace Lists.Alloc

open Zig Zig.Full Zig.Full.FAssn Lists.Open Lists.Linked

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

end Lists.Alloc
