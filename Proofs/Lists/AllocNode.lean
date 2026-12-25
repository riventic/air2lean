import Proofs.Lists.Grants
import Proofs.Lists.Linked

/-!
# `destroy`'s contract on the nodes of `examples/lists/lists.zig`

The specification that `Proofs/Lists/Alloc.lean` and the generated invariant of `freeAll`'s loop
(`Proofs/Lists/AllocInv.lean`, `air2lean-invgen --spec Proofs.Lists.AllocNode --contract
Lists.Alloc.destroy_fields`) share: the generator reads the contract of the call that the loop
hands each node to, so this module is its input and comes before the invariant.

A node that an allocator granted for the fee `φ` (`node I φ p v q`) is the fields of the struct
`Node` at `p` (`Linked.node`) and the rest of its grant (`nodeRest`: the block's address and kind,
the padding bytes, the allocator's token, which records `φ`, the grant's extent share and claim); `list` is the list of such
nodes. They name the struct type and its fields, and the translation gives the layout, its size and
alignment too (`Enc.size Node`, `Enc.log2Align Node`): `node_fits` is what it must meet, by
`decide`. `destroy_fields` is the contract of
`a.destroy(n)` on such a node, for every allocator that meets `CAllocSpec` (the environment's, at
the vtable `fns`): the node's fields and the rest of its grant go back, the fee `I.fee φ`
returns, and the allocator tells what it knows of the freed pointer (`FAllocInv.freed`). The walk
is `destroy_grant`, of a grant for one `Node`; the node is one again by `destroy_of_grant`.

Each Open interface case that claims the allocator proofs has these theorems over its own
translation (`Proofs/Lists/AllocNodeCases.lean`: the block below, copied by
`scripts/gen-integrity.py write-instances`).
-/

namespace Lists.Alloc

open Zig Zig.FAssn Lists.Open Lists.Linked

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

end Lists.Alloc
