import Proofs.Lists.AllocInv.V0_14_1.H_6c696e7578
import Proofs.Lists.AllocInv.V0_15_2.H_6c696e7578
import Proofs.Lists.AllocInv.V0_16_0.H_6c696e7578
import Proofs.Lists.AllocInv.V0_17_1.H_6c696e7578
import ZigLean.Sep.Mem.Typed
import ZigLean.Sep.Mem.Try
import ZigLean.Sep.Alloc.Region
import ZigLean.Sep.Mem.Fields

/-!
# `push` and `freeAll` for each Open interface case with its own translation

The theorems of `Proofs/Lists/Alloc.lean`, with the same statements, for every allocator that
meets the contract `CAllocSpec`, over each Open interface case's own translation
(Proofs/Lists/Open/V…/H_…/Gen.lean, Zig 0.14.1, 0.15.2, 0.16.0 and 0.17.1 on
Linux, docs/interfaces.md). `fsym` walks that case's own `create`, `push`
and `freeAll`, the loop from the invariants generated from that translation with that case's
`destroy_fields` (Proofs/Lists/AllocInv/V…/H_….lean, Proofs/Lists/AllocNodeCases.lean); the
other theorems are the lemmas of Proofs/Lists/Grants.lean, stated once. Each block is the public
module's, copied by `scripts/gen-integrity.py write-instances` and checked by
`scripts/gen-integrity.py instances`, which requires one block per case.
-/

open Zig Zig.FAssn

namespace Lists.OpenContracts.V0_15_2.H_6c696e7578.Alloc

open Lists.Open.V0_15_2.H_6c696e7578
open Lists.Alloc (pushedOr pushRoom fees freedSeg destroy_of_grant push_of_grant plain_of_room
  freed_of_done forget_freed)

-- BEGIN case instances
variable [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-! ## `push` -/

/-- What `push` returns: a new node in front of `next`, or `error.OutOfMemory` and the fee back. -/
abbrev pushed (I : FAllocInv) (φ : Frac) (next : Option Ptr) (v : BitVec 32) :
    Except ErrName Ptr → FAssn :=
  pushedOr (node I φ · v next) I φ

/-- `push`'s grant, as it wrote it: its bytes hold the new node. -/
abbrev pushResult (I : FAllocInv) (φ : Frac) (next : Option Ptr) (v : BitVec 32) :
    Except ErrName Ptr → FAssn :=
  pushedOr (I.grantedAs · (Enc.log2Align Node) φ (Linked.nodeOf v next)) I φ

/-- `create`: its result slot is a stack local, so it needs room for it (`pushRoom`), in either
stack mode (`Core/Room`). -/
theorem create_spec {κ : StackPos} {k : Nat} (hk : pushRoom ≤ k)
    (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ room κ k)
      (mem_Allocator_create__anon_48603a336c43 ⟨ctx, vtp⟩)
      (fun r => I.own ⋆ (I.allocResult (Enc.log2Align Node) (Enc.size Node) φ r ⋆
        vtR vtp fns.toList) ⋆ room κ k) := by
  fsym [CAllocSpec.alloc h]

-- the store of `next` at the start of the node's region (not a default rule, `Alloc/Region.lean`)
attribute [local fsym] FTotalTriple.regionStore0

-- the 0.15.2 and 0.16.0 translations of `create` take longer to walk (`Proofs/Lists/Append.lean`);
-- budgets measured over those translations (`perf-budgets.py heartbeats record … --tree`)
set_option maxHeartbeats 400000 in
theorem push_grant {κ : StackPos} {k : Nat} (hk : pushRoom ≤ k) (next : Option Ptr)
    (v : BitVec 32) (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ room κ k) (push ⟨ctx, vtp⟩ next v)
      (fun r => I.own ⋆ (pushResult I φ next v r ⋆ vtR vtp fns.toList) ⋆ room κ k) := by
  fsym [create_spec ctx vtp fns I e φ hk hfit h]

-- (applied in explicit mode, `@` with `_` for the environment `Ext` and the implicit arguments:
-- as an instance argument `Ext` stays a pending type-class problem while Lean matches the
-- theorem's statement, which names `push`, so the match fails and Lean unfolds `push`'s code, on
-- 0.15.2 and 0.16.0 about 780M heartbeats; as an explicit `_`, unification assigns it: about 100k.
-- The stack position and room are given and `push` is sealed for the same reason.)
seal push in
/-- **`push`** takes a fee and returns a new node in front of `next`, or `error.OutOfMemory` and
the fee back, for every allocator that meets the contract, with room for its stack need
(`pushRoom`) in either stack mode. -/
theorem push_room {κ : StackPos} {k : Nat} (hk : pushRoom ≤ k) (next : Option Ptr)
    (v : BitVec 32) (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ room κ k) (push ⟨ctx, vtp⟩ next v)
      (fun r => I.own ⋆ (pushed I φ next v r ⋆ vtR vtp fns.toList) ⋆ room κ k) :=
  push_of_grant node_fits (@push_grant _ ctx vtp fns I e φ κ k hk next v hfit h)

seal push in
/-- **`push` in the plain mode** (`push_room` where no thread has a stack budget). -/
theorem push_spec (next : Option Ptr) (v : BitVec 32)
    (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) (push ⟨ctx, vtp⟩ next v)
      (fun r => I.own ⋆ (pushed I φ next v r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  plain_of_room
    (@push_room _ ctx vtp fns I e φ .noBudget pushRoom (Nat.le_refl _) next v hfit h)

/-! ## `freeAll` -/

/-- **`freeAll` hands every node of the list to `destroy`**: what is left of the list is what
`destroy`'s contract (`destroy_fields`) leaves of each node (the segment of them told from its
end, `listSegRev`). The loop is walked by `fsym` from its generated invariant
(`Proofs/Lists/AllocInv.lean`, `air2lean-invgen`'s consuming walk, read off that
contract): no step or loop lemma. -/
theorem freeAll_done (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList) ⋆ plain) (freeAll ⟨ctx, vtp⟩ hd)
      (fun _ => listSegRev (freeAll.loop5.done I φ) hd none xs.reverse ⋆ I.own ⋆
        vtR vtp fns.toList ⋆ plain) := by
  unfold freeAll
  fsym [destroy_fields ctx vtp fns I e φ (h := h)]

/-- **`freeAll`, with what the allocator told of the nodes** (`FAllocInv.freed` of each, from
`hd`): every node given back, the fee of every node back. A client of the contract alone forgets
the last part (`freeAll_spec`); a client that knows the allocator reads it. -/
theorem freeAll_freed (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList) ⋆ plain) (freeAll ⟨ctx, vtp⟩ hd)
      (fun _ => (I.own ⋆ ((fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆
        freedSeg I hd none xs.length)) ⋆ plain) :=
  freed_of_done (freeAll_done ctx vtp fns I e φ hd xs h)

/-- **`freeAll`** gives every node of the list back to the allocator: afterwards the caller owns
nothing of the list, and the fee of every node is back, for every allocator that meets the
contract. -/
theorem freeAll_spec (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList) ⋆ plain) (freeAll ⟨ctx, vtp⟩ hd)
      (fun _ => I.own ⋆ (fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ plain) :=
  forget_freed (freeAll_freed ctx vtp fns I e φ hd xs h)

/-! ## `freeAll` with its exact step count -/

/-- **`freeAll_done` with its exact step count**: the walk pays its steps with credits, so `fsym`
takes the loop's generated credit-mode invariant (`freeAll.loop5.credits.inv`,
`Proofs/Lists/AllocInv.lean`: the plain-mode one at the exact count of the body runs left) and
the counted loop rule `CTriple.loop_exact`: no step or loop lemma. -/
theorem freeAll_done_exact (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple ((I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) ⋆ credits (xs.length + 1))
      (freeAll ⟨ctx, vtp⟩ hd)
      (fun _ => listSegRev (freeAll.loop5.done I φ) hd none xs.reverse ⋆ I.own ⋆
        vtR vtp fns.toList ⋆ spent (xs.length + 1)) := by
  unfold freeAll
  fsym [destroy_fields ctx vtp fns I e φ (h := h)]

/-- **`freeAll` with its exact step count**: as `freeAll_freed`, paying `xs.length + 1` credits
(one per run of its loop's body: one per node and the final null test) and returning as many
receipts, for every allocator that meets the contract. The allocator's calls take none of them. -/
theorem freeAll_exact (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple ((I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) ⋆ credits (xs.length + 1))
      (freeAll ⟨ctx, vtp⟩ hd)
      (fun _ => (I.own ⋆ ((fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆
        freedSeg I hd none xs.length)) ⋆ spent (xs.length + 1)) :=
  freed_of_done (freeAll_done_exact ctx vtp fns I e φ hd xs h)

/-- **`freeAll` runs exactly `xs.length + 1` steps**: from a credit-free start `m` that holds the
allocator's state, the list and the vtable (`r`) and a frame `rF`, every run of `freeAll` read in
one thread (`soloRun`, `CTriple.toSolo`) that returns has run exactly `xs.length + 1` steps; the
live bytes of its final memory are the frame's and a part that holds the allocator's state, every
node's fee and the vtable, and nothing of the list. Whether it returns is the allocator's
business: the contract `CAllocSpec` is partial (`freeAll_steps_total` for one that returns). -/
theorem freeAll_steps (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) (fuel : Nat) {m : Mem} {r rF : Res}
    (hh : Holds m r rF) (hp : (I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) r) (hs : m.FSeq)
    (hc : CreditFree r rF) {v : Unit} {m' : Mem}
    (hr : (Sched.soloRun fuel (freeAll ⟨ctx, vtp⟩ hd)).run m = pure (v, m')) :
    m'.ticks = m.ticks + (xs.length + 1) ∧ ∃ r', FHeap.Disjoint r'.heap rF.heap ∧
      SMatch m' (r'.heap ∪ rF.heap) (r'.gh.add rF.gh).share ∧
      (I.own ⋆ ((fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ freedSeg I hd none xs.length)) r' ∧
      m'.FSeq :=
  ((freeAll_exact ctx vtp fns I e φ hd xs h).toSolo fuel).ticks_eq_post hh hp hs hc hr

/-! ## `freeAll` returns, for an allocator that does -/

/-- `destroy_fields` over an allocator whose entries return within `d` stops. -/
theorem destroy_total {d : Nat} (p : Ptr) (v : BitVec 32) (q : Option Ptr)
    (h : CAllocSpec ((CVTable.env (env e) fns).deadline d) ctx I) :
    CTriple (I.own ⋆ (node I φ p v q ⋆ vtR vtp fns.toList))
      ((mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p).deadline d)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) :=
  destroy_of_grant node_fits fun bs hbs => by
    unfold mem_Allocator_destroy__anon_a9add1f02861
    fsym [CAllocSpec.free h]

theorem freeAll_done_total {d : Nat} (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec ((CVTable.env (env e) fns).deadline d) ctx I) :
    CTriple ((I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) ⋆ credits (xs.length + 1))
      ((freeAll ⟨ctx, vtp⟩ hd).deadline (d * (xs.length + 1)))
      (fun _ => listSegRev (freeAll.loop5.done I φ) hd none xs.reverse ⋆ I.own ⋆
        vtR vtp fns.toList ⋆ spent (xs.length + 1)) := by
  unfold freeAll
  fsym [destroy_total ctx vtp fns I e φ (h := h)]

/-- **`freeAll` returns** (`freeAll_exact` with termination): over every allocator whose entries
return within `d` stops, it returns within `d` stops per run of its loop's body. -/
theorem freeAll_total {d : Nat} (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec ((CVTable.env (env e) fns).deadline d) ctx I) :
    CTriple ((I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) ⋆ credits (xs.length + 1))
      ((freeAll ⟨ctx, vtp⟩ hd).deadline (d * (xs.length + 1)))
      (fun _ => (I.own ⋆ ((fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆
        freedSeg I hd none xs.length)) ⋆ spent (xs.length + 1)) :=
  freed_of_done (freeAll_done_total ctx vtp fns I e φ hd xs h)

/-- **`freeAll` returns, after exactly `xs.length + 1` steps** (`freeAll_steps` without its premise
that the run returns): over an allocator whose entries return within `d` stops, read in one thread
at every depth that the deadline allows. -/
theorem freeAll_steps_total {d fuel : Nat} (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec ((CVTable.env (env e) fns).deadline d) ctx I)
    (hf : d * (xs.length + 1) ≤ fuel) {m : Mem} {r rF : Res}
    (hh : Holds m r rF) (hp : (I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) r) (hs : m.FSeq)
    (hc : CreditFree r rF) :
    ∃ v m', (Sched.soloRun fuel (freeAll ⟨ctx, vtp⟩ hd)).run m = pure (v, m') ∧
      m'.ticks = m.ticks + (xs.length + 1) ∧ ∃ r', FHeap.Disjoint r'.heap rF.heap ∧
      SMatch m' (r'.heap ∪ rF.heap) (r'.gh.add rF.gh).share ∧
      (I.own ⋆ ((fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ freedSeg I hd none xs.length)) r' ∧
      m'.FSeq :=
  ((freeAll_total ctx vtp fns I e φ hd xs h).deadline_solo hf).ticks_eq_post hh hp hs hc
-- END case instances

end Lists.OpenContracts.V0_15_2.H_6c696e7578.Alloc

namespace Lists.OpenContracts.V0_16_0.H_6c696e7578.Alloc

open Lists.Open.V0_16_0.H_6c696e7578
open Lists.Alloc (pushedOr pushRoom fees freedSeg destroy_of_grant push_of_grant plain_of_room
  freed_of_done forget_freed)

-- BEGIN case instances
variable [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-! ## `push` -/

/-- What `push` returns: a new node in front of `next`, or `error.OutOfMemory` and the fee back. -/
abbrev pushed (I : FAllocInv) (φ : Frac) (next : Option Ptr) (v : BitVec 32) :
    Except ErrName Ptr → FAssn :=
  pushedOr (node I φ · v next) I φ

/-- `push`'s grant, as it wrote it: its bytes hold the new node. -/
abbrev pushResult (I : FAllocInv) (φ : Frac) (next : Option Ptr) (v : BitVec 32) :
    Except ErrName Ptr → FAssn :=
  pushedOr (I.grantedAs · (Enc.log2Align Node) φ (Linked.nodeOf v next)) I φ

/-- `create`: its result slot is a stack local, so it needs room for it (`pushRoom`), in either
stack mode (`Core/Room`). -/
theorem create_spec {κ : StackPos} {k : Nat} (hk : pushRoom ≤ k)
    (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ room κ k)
      (mem_Allocator_create__anon_48603a336c43 ⟨ctx, vtp⟩)
      (fun r => I.own ⋆ (I.allocResult (Enc.log2Align Node) (Enc.size Node) φ r ⋆
        vtR vtp fns.toList) ⋆ room κ k) := by
  fsym [CAllocSpec.alloc h]

-- the store of `next` at the start of the node's region (not a default rule, `Alloc/Region.lean`)
attribute [local fsym] FTotalTriple.regionStore0

-- the 0.15.2 and 0.16.0 translations of `create` take longer to walk (`Proofs/Lists/Append.lean`);
-- budgets measured over those translations (`perf-budgets.py heartbeats record … --tree`)
set_option maxHeartbeats 400000 in
theorem push_grant {κ : StackPos} {k : Nat} (hk : pushRoom ≤ k) (next : Option Ptr)
    (v : BitVec 32) (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ room κ k) (push ⟨ctx, vtp⟩ next v)
      (fun r => I.own ⋆ (pushResult I φ next v r ⋆ vtR vtp fns.toList) ⋆ room κ k) := by
  fsym [create_spec ctx vtp fns I e φ hk hfit h]

-- (applied in explicit mode, `@` with `_` for the environment `Ext` and the implicit arguments:
-- as an instance argument `Ext` stays a pending type-class problem while Lean matches the
-- theorem's statement, which names `push`, so the match fails and Lean unfolds `push`'s code, on
-- 0.15.2 and 0.16.0 about 780M heartbeats; as an explicit `_`, unification assigns it: about 100k.
-- The stack position and room are given and `push` is sealed for the same reason.)
seal push in
/-- **`push`** takes a fee and returns a new node in front of `next`, or `error.OutOfMemory` and
the fee back, for every allocator that meets the contract, with room for its stack need
(`pushRoom`) in either stack mode. -/
theorem push_room {κ : StackPos} {k : Nat} (hk : pushRoom ≤ k) (next : Option Ptr)
    (v : BitVec 32) (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ room κ k) (push ⟨ctx, vtp⟩ next v)
      (fun r => I.own ⋆ (pushed I φ next v r ⋆ vtR vtp fns.toList) ⋆ room κ k) :=
  push_of_grant node_fits (@push_grant _ ctx vtp fns I e φ κ k hk next v hfit h)

seal push in
/-- **`push` in the plain mode** (`push_room` where no thread has a stack budget). -/
theorem push_spec (next : Option Ptr) (v : BitVec 32)
    (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) (push ⟨ctx, vtp⟩ next v)
      (fun r => I.own ⋆ (pushed I φ next v r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  plain_of_room
    (@push_room _ ctx vtp fns I e φ .noBudget pushRoom (Nat.le_refl _) next v hfit h)

/-! ## `freeAll` -/

/-- **`freeAll` hands every node of the list to `destroy`**: what is left of the list is what
`destroy`'s contract (`destroy_fields`) leaves of each node (the segment of them told from its
end, `listSegRev`). The loop is walked by `fsym` from its generated invariant
(`Proofs/Lists/AllocInv.lean`, `air2lean-invgen`'s consuming walk, read off that
contract): no step or loop lemma. -/
theorem freeAll_done (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList) ⋆ plain) (freeAll ⟨ctx, vtp⟩ hd)
      (fun _ => listSegRev (freeAll.loop5.done I φ) hd none xs.reverse ⋆ I.own ⋆
        vtR vtp fns.toList ⋆ plain) := by
  unfold freeAll
  fsym [destroy_fields ctx vtp fns I e φ (h := h)]

/-- **`freeAll`, with what the allocator told of the nodes** (`FAllocInv.freed` of each, from
`hd`): every node given back, the fee of every node back. A client of the contract alone forgets
the last part (`freeAll_spec`); a client that knows the allocator reads it. -/
theorem freeAll_freed (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList) ⋆ plain) (freeAll ⟨ctx, vtp⟩ hd)
      (fun _ => (I.own ⋆ ((fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆
        freedSeg I hd none xs.length)) ⋆ plain) :=
  freed_of_done (freeAll_done ctx vtp fns I e φ hd xs h)

/-- **`freeAll`** gives every node of the list back to the allocator: afterwards the caller owns
nothing of the list, and the fee of every node is back, for every allocator that meets the
contract. -/
theorem freeAll_spec (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList) ⋆ plain) (freeAll ⟨ctx, vtp⟩ hd)
      (fun _ => I.own ⋆ (fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ plain) :=
  forget_freed (freeAll_freed ctx vtp fns I e φ hd xs h)

/-! ## `freeAll` with its exact step count -/

/-- **`freeAll_done` with its exact step count**: the walk pays its steps with credits, so `fsym`
takes the loop's generated credit-mode invariant (`freeAll.loop5.credits.inv`,
`Proofs/Lists/AllocInv.lean`: the plain-mode one at the exact count of the body runs left) and
the counted loop rule `CTriple.loop_exact`: no step or loop lemma. -/
theorem freeAll_done_exact (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple ((I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) ⋆ credits (xs.length + 1))
      (freeAll ⟨ctx, vtp⟩ hd)
      (fun _ => listSegRev (freeAll.loop5.done I φ) hd none xs.reverse ⋆ I.own ⋆
        vtR vtp fns.toList ⋆ spent (xs.length + 1)) := by
  unfold freeAll
  fsym [destroy_fields ctx vtp fns I e φ (h := h)]

/-- **`freeAll` with its exact step count**: as `freeAll_freed`, paying `xs.length + 1` credits
(one per run of its loop's body: one per node and the final null test) and returning as many
receipts, for every allocator that meets the contract. The allocator's calls take none of them. -/
theorem freeAll_exact (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple ((I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) ⋆ credits (xs.length + 1))
      (freeAll ⟨ctx, vtp⟩ hd)
      (fun _ => (I.own ⋆ ((fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆
        freedSeg I hd none xs.length)) ⋆ spent (xs.length + 1)) :=
  freed_of_done (freeAll_done_exact ctx vtp fns I e φ hd xs h)

/-- **`freeAll` runs exactly `xs.length + 1` steps**: from a credit-free start `m` that holds the
allocator's state, the list and the vtable (`r`) and a frame `rF`, every run of `freeAll` read in
one thread (`soloRun`, `CTriple.toSolo`) that returns has run exactly `xs.length + 1` steps; the
live bytes of its final memory are the frame's and a part that holds the allocator's state, every
node's fee and the vtable, and nothing of the list. Whether it returns is the allocator's
business: the contract `CAllocSpec` is partial (`freeAll_steps_total` for one that returns). -/
theorem freeAll_steps (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) (fuel : Nat) {m : Mem} {r rF : Res}
    (hh : Holds m r rF) (hp : (I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) r) (hs : m.FSeq)
    (hc : CreditFree r rF) {v : Unit} {m' : Mem}
    (hr : (Sched.soloRun fuel (freeAll ⟨ctx, vtp⟩ hd)).run m = pure (v, m')) :
    m'.ticks = m.ticks + (xs.length + 1) ∧ ∃ r', FHeap.Disjoint r'.heap rF.heap ∧
      SMatch m' (r'.heap ∪ rF.heap) (r'.gh.add rF.gh).share ∧
      (I.own ⋆ ((fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ freedSeg I hd none xs.length)) r' ∧
      m'.FSeq :=
  ((freeAll_exact ctx vtp fns I e φ hd xs h).toSolo fuel).ticks_eq_post hh hp hs hc hr

/-! ## `freeAll` returns, for an allocator that does -/

/-- `destroy_fields` over an allocator whose entries return within `d` stops. -/
theorem destroy_total {d : Nat} (p : Ptr) (v : BitVec 32) (q : Option Ptr)
    (h : CAllocSpec ((CVTable.env (env e) fns).deadline d) ctx I) :
    CTriple (I.own ⋆ (node I φ p v q ⋆ vtR vtp fns.toList))
      ((mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p).deadline d)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) :=
  destroy_of_grant node_fits fun bs hbs => by
    unfold mem_Allocator_destroy__anon_a9add1f02861
    fsym [CAllocSpec.free h]

theorem freeAll_done_total {d : Nat} (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec ((CVTable.env (env e) fns).deadline d) ctx I) :
    CTriple ((I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) ⋆ credits (xs.length + 1))
      ((freeAll ⟨ctx, vtp⟩ hd).deadline (d * (xs.length + 1)))
      (fun _ => listSegRev (freeAll.loop5.done I φ) hd none xs.reverse ⋆ I.own ⋆
        vtR vtp fns.toList ⋆ spent (xs.length + 1)) := by
  unfold freeAll
  fsym [destroy_total ctx vtp fns I e φ (h := h)]

/-- **`freeAll` returns** (`freeAll_exact` with termination): over every allocator whose entries
return within `d` stops, it returns within `d` stops per run of its loop's body. -/
theorem freeAll_total {d : Nat} (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec ((CVTable.env (env e) fns).deadline d) ctx I) :
    CTriple ((I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) ⋆ credits (xs.length + 1))
      ((freeAll ⟨ctx, vtp⟩ hd).deadline (d * (xs.length + 1)))
      (fun _ => (I.own ⋆ ((fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆
        freedSeg I hd none xs.length)) ⋆ spent (xs.length + 1)) :=
  freed_of_done (freeAll_done_total ctx vtp fns I e φ hd xs h)

/-- **`freeAll` returns, after exactly `xs.length + 1` steps** (`freeAll_steps` without its premise
that the run returns): over an allocator whose entries return within `d` stops, read in one thread
at every depth that the deadline allows. -/
theorem freeAll_steps_total {d fuel : Nat} (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec ((CVTable.env (env e) fns).deadline d) ctx I)
    (hf : d * (xs.length + 1) ≤ fuel) {m : Mem} {r rF : Res}
    (hh : Holds m r rF) (hp : (I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) r) (hs : m.FSeq)
    (hc : CreditFree r rF) :
    ∃ v m', (Sched.soloRun fuel (freeAll ⟨ctx, vtp⟩ hd)).run m = pure (v, m') ∧
      m'.ticks = m.ticks + (xs.length + 1) ∧ ∃ r', FHeap.Disjoint r'.heap rF.heap ∧
      SMatch m' (r'.heap ∪ rF.heap) (r'.gh.add rF.gh).share ∧
      (I.own ⋆ ((fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ freedSeg I hd none xs.length)) r' ∧
      m'.FSeq :=
  ((freeAll_total ctx vtp fns I e φ hd xs h).deadline_solo hf).ticks_eq_post hh hp hs hc
-- END case instances

end Lists.OpenContracts.V0_16_0.H_6c696e7578.Alloc

namespace Lists.OpenContracts.V0_17_1.H_6c696e7578.Alloc

open Lists.Open.V0_17_1.H_6c696e7578
open Lists.Alloc (pushedOr pushRoom fees freedSeg destroy_of_grant push_of_grant plain_of_room
  freed_of_done forget_freed)

-- BEGIN case instances
variable [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-! ## `push` -/

/-- What `push` returns: a new node in front of `next`, or `error.OutOfMemory` and the fee back. -/
abbrev pushed (I : FAllocInv) (φ : Frac) (next : Option Ptr) (v : BitVec 32) :
    Except ErrName Ptr → FAssn :=
  pushedOr (node I φ · v next) I φ

/-- `push`'s grant, as it wrote it: its bytes hold the new node. -/
abbrev pushResult (I : FAllocInv) (φ : Frac) (next : Option Ptr) (v : BitVec 32) :
    Except ErrName Ptr → FAssn :=
  pushedOr (I.grantedAs · (Enc.log2Align Node) φ (Linked.nodeOf v next)) I φ

/-- `create`: its result slot is a stack local, so it needs room for it (`pushRoom`), in either
stack mode (`Core/Room`). -/
theorem create_spec {κ : StackPos} {k : Nat} (hk : pushRoom ≤ k)
    (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ room κ k)
      (mem_Allocator_create__anon_48603a336c43 ⟨ctx, vtp⟩)
      (fun r => I.own ⋆ (I.allocResult (Enc.log2Align Node) (Enc.size Node) φ r ⋆
        vtR vtp fns.toList) ⋆ room κ k) := by
  fsym [CAllocSpec.alloc h]

-- the store of `next` at the start of the node's region (not a default rule, `Alloc/Region.lean`)
attribute [local fsym] FTotalTriple.regionStore0

-- the 0.15.2 and 0.16.0 translations of `create` take longer to walk (`Proofs/Lists/Append.lean`);
-- budgets measured over those translations (`perf-budgets.py heartbeats record … --tree`)
set_option maxHeartbeats 400000 in
theorem push_grant {κ : StackPos} {k : Nat} (hk : pushRoom ≤ k) (next : Option Ptr)
    (v : BitVec 32) (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ room κ k) (push ⟨ctx, vtp⟩ next v)
      (fun r => I.own ⋆ (pushResult I φ next v r ⋆ vtR vtp fns.toList) ⋆ room κ k) := by
  fsym [create_spec ctx vtp fns I e φ hk hfit h]

-- (applied in explicit mode, `@` with `_` for the environment `Ext` and the implicit arguments:
-- as an instance argument `Ext` stays a pending type-class problem while Lean matches the
-- theorem's statement, which names `push`, so the match fails and Lean unfolds `push`'s code, on
-- 0.15.2 and 0.16.0 about 780M heartbeats; as an explicit `_`, unification assigns it: about 100k.
-- The stack position and room are given and `push` is sealed for the same reason.)
seal push in
/-- **`push`** takes a fee and returns a new node in front of `next`, or `error.OutOfMemory` and
the fee back, for every allocator that meets the contract, with room for its stack need
(`pushRoom`) in either stack mode. -/
theorem push_room {κ : StackPos} {k : Nat} (hk : pushRoom ≤ k) (next : Option Ptr)
    (v : BitVec 32) (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ room κ k) (push ⟨ctx, vtp⟩ next v)
      (fun r => I.own ⋆ (pushed I φ next v r ⋆ vtR vtp fns.toList) ⋆ room κ k) :=
  push_of_grant node_fits (@push_grant _ ctx vtp fns I e φ κ k hk next v hfit h)

seal push in
/-- **`push` in the plain mode** (`push_room` where no thread has a stack budget). -/
theorem push_spec (next : Option Ptr) (v : BitVec 32)
    (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) (push ⟨ctx, vtp⟩ next v)
      (fun r => I.own ⋆ (pushed I φ next v r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  plain_of_room
    (@push_room _ ctx vtp fns I e φ .noBudget pushRoom (Nat.le_refl _) next v hfit h)

/-! ## `freeAll` -/

/-- **`freeAll` hands every node of the list to `destroy`**: what is left of the list is what
`destroy`'s contract (`destroy_fields`) leaves of each node (the segment of them told from its
end, `listSegRev`). The loop is walked by `fsym` from its generated invariant
(`Proofs/Lists/AllocInv.lean`, `air2lean-invgen`'s consuming walk, read off that
contract): no step or loop lemma. -/
theorem freeAll_done (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList) ⋆ plain) (freeAll ⟨ctx, vtp⟩ hd)
      (fun _ => listSegRev (freeAll.loop5.done I φ) hd none xs.reverse ⋆ I.own ⋆
        vtR vtp fns.toList ⋆ plain) := by
  unfold freeAll
  fsym [destroy_fields ctx vtp fns I e φ (h := h)]

/-- **`freeAll`, with what the allocator told of the nodes** (`FAllocInv.freed` of each, from
`hd`): every node given back, the fee of every node back. A client of the contract alone forgets
the last part (`freeAll_spec`); a client that knows the allocator reads it. -/
theorem freeAll_freed (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList) ⋆ plain) (freeAll ⟨ctx, vtp⟩ hd)
      (fun _ => (I.own ⋆ ((fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆
        freedSeg I hd none xs.length)) ⋆ plain) :=
  freed_of_done (freeAll_done ctx vtp fns I e φ hd xs h)

/-- **`freeAll`** gives every node of the list back to the allocator: afterwards the caller owns
nothing of the list, and the fee of every node is back, for every allocator that meets the
contract. -/
theorem freeAll_spec (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList) ⋆ plain) (freeAll ⟨ctx, vtp⟩ hd)
      (fun _ => I.own ⋆ (fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ plain) :=
  forget_freed (freeAll_freed ctx vtp fns I e φ hd xs h)

/-! ## `freeAll` with its exact step count -/

/-- **`freeAll_done` with its exact step count**: the walk pays its steps with credits, so `fsym`
takes the loop's generated credit-mode invariant (`freeAll.loop5.credits.inv`,
`Proofs/Lists/AllocInv.lean`: the plain-mode one at the exact count of the body runs left) and
the counted loop rule `CTriple.loop_exact`: no step or loop lemma. -/
theorem freeAll_done_exact (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple ((I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) ⋆ credits (xs.length + 1))
      (freeAll ⟨ctx, vtp⟩ hd)
      (fun _ => listSegRev (freeAll.loop5.done I φ) hd none xs.reverse ⋆ I.own ⋆
        vtR vtp fns.toList ⋆ spent (xs.length + 1)) := by
  unfold freeAll
  fsym [destroy_fields ctx vtp fns I e φ (h := h)]

/-- **`freeAll` with its exact step count**: as `freeAll_freed`, paying `xs.length + 1` credits
(one per run of its loop's body: one per node and the final null test) and returning as many
receipts, for every allocator that meets the contract. The allocator's calls take none of them. -/
theorem freeAll_exact (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple ((I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) ⋆ credits (xs.length + 1))
      (freeAll ⟨ctx, vtp⟩ hd)
      (fun _ => (I.own ⋆ ((fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆
        freedSeg I hd none xs.length)) ⋆ spent (xs.length + 1)) :=
  freed_of_done (freeAll_done_exact ctx vtp fns I e φ hd xs h)

/-- **`freeAll` runs exactly `xs.length + 1` steps**: from a credit-free start `m` that holds the
allocator's state, the list and the vtable (`r`) and a frame `rF`, every run of `freeAll` read in
one thread (`soloRun`, `CTriple.toSolo`) that returns has run exactly `xs.length + 1` steps; the
live bytes of its final memory are the frame's and a part that holds the allocator's state, every
node's fee and the vtable, and nothing of the list. Whether it returns is the allocator's
business: the contract `CAllocSpec` is partial (`freeAll_steps_total` for one that returns). -/
theorem freeAll_steps (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) (fuel : Nat) {m : Mem} {r rF : Res}
    (hh : Holds m r rF) (hp : (I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) r) (hs : m.FSeq)
    (hc : CreditFree r rF) {v : Unit} {m' : Mem}
    (hr : (Sched.soloRun fuel (freeAll ⟨ctx, vtp⟩ hd)).run m = pure (v, m')) :
    m'.ticks = m.ticks + (xs.length + 1) ∧ ∃ r', FHeap.Disjoint r'.heap rF.heap ∧
      SMatch m' (r'.heap ∪ rF.heap) (r'.gh.add rF.gh).share ∧
      (I.own ⋆ ((fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ freedSeg I hd none xs.length)) r' ∧
      m'.FSeq :=
  ((freeAll_exact ctx vtp fns I e φ hd xs h).toSolo fuel).ticks_eq_post hh hp hs hc hr

/-! ## `freeAll` returns, for an allocator that does -/

/-- `destroy_fields` over an allocator whose entries return within `d` stops. -/
theorem destroy_total {d : Nat} (p : Ptr) (v : BitVec 32) (q : Option Ptr)
    (h : CAllocSpec ((CVTable.env (env e) fns).deadline d) ctx I) :
    CTriple (I.own ⋆ (node I φ p v q ⋆ vtR vtp fns.toList))
      ((mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p).deadline d)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) :=
  destroy_of_grant node_fits fun bs hbs => by
    unfold mem_Allocator_destroy__anon_a9add1f02861
    fsym [CAllocSpec.free h]

theorem freeAll_done_total {d : Nat} (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec ((CVTable.env (env e) fns).deadline d) ctx I) :
    CTriple ((I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) ⋆ credits (xs.length + 1))
      ((freeAll ⟨ctx, vtp⟩ hd).deadline (d * (xs.length + 1)))
      (fun _ => listSegRev (freeAll.loop5.done I φ) hd none xs.reverse ⋆ I.own ⋆
        vtR vtp fns.toList ⋆ spent (xs.length + 1)) := by
  unfold freeAll
  fsym [destroy_total ctx vtp fns I e φ (h := h)]

/-- **`freeAll` returns** (`freeAll_exact` with termination): over every allocator whose entries
return within `d` stops, it returns within `d` stops per run of its loop's body. -/
theorem freeAll_total {d : Nat} (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec ((CVTable.env (env e) fns).deadline d) ctx I) :
    CTriple ((I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) ⋆ credits (xs.length + 1))
      ((freeAll ⟨ctx, vtp⟩ hd).deadline (d * (xs.length + 1)))
      (fun _ => (I.own ⋆ ((fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆
        freedSeg I hd none xs.length)) ⋆ spent (xs.length + 1)) :=
  freed_of_done (freeAll_done_total ctx vtp fns I e φ hd xs h)

/-- **`freeAll` returns, after exactly `xs.length + 1` steps** (`freeAll_steps` without its premise
that the run returns): over an allocator whose entries return within `d` stops, read in one thread
at every depth that the deadline allows. -/
theorem freeAll_steps_total {d fuel : Nat} (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec ((CVTable.env (env e) fns).deadline d) ctx I)
    (hf : d * (xs.length + 1) ≤ fuel) {m : Mem} {r rF : Res}
    (hh : Holds m r rF) (hp : (I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) r) (hs : m.FSeq)
    (hc : CreditFree r rF) :
    ∃ v m', (Sched.soloRun fuel (freeAll ⟨ctx, vtp⟩ hd)).run m = pure (v, m') ∧
      m'.ticks = m.ticks + (xs.length + 1) ∧ ∃ r', FHeap.Disjoint r'.heap rF.heap ∧
      SMatch m' (r'.heap ∪ rF.heap) (r'.gh.add rF.gh).share ∧
      (I.own ⋆ ((fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ freedSeg I hd none xs.length)) r' ∧
      m'.FSeq :=
  ((freeAll_total ctx vtp fns I e φ hd xs h).deadline_solo hf).ticks_eq_post hh hp hs hc
-- END case instances

end Lists.OpenContracts.V0_17_1.H_6c696e7578.Alloc

namespace Lists.OpenContracts.V0_14_1.H_6c696e7578.Alloc

open Lists.Open.V0_14_1.H_6c696e7578
open Lists.Alloc (pushedOr pushRoom fees freedSeg destroy_of_grant push_of_grant plain_of_room
  freed_of_done forget_freed)

-- BEGIN case instances
variable [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

/-! ## `push` -/

/-- What `push` returns: a new node in front of `next`, or `error.OutOfMemory` and the fee back. -/
abbrev pushed (I : FAllocInv) (φ : Frac) (next : Option Ptr) (v : BitVec 32) :
    Except ErrName Ptr → FAssn :=
  pushedOr (node I φ · v next) I φ

/-- `push`'s grant, as it wrote it: its bytes hold the new node. -/
abbrev pushResult (I : FAllocInv) (φ : Frac) (next : Option Ptr) (v : BitVec 32) :
    Except ErrName Ptr → FAssn :=
  pushedOr (I.grantedAs · (Enc.log2Align Node) φ (Linked.nodeOf v next)) I φ

/-- `create`: its result slot is a stack local, so it needs room for it (`pushRoom`), in either
stack mode (`Core/Room`). -/
theorem create_spec {κ : StackPos} {k : Nat} (hk : pushRoom ≤ k)
    (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ room κ k)
      (mem_Allocator_create__anon_48603a336c43 ⟨ctx, vtp⟩)
      (fun r => I.own ⋆ (I.allocResult (Enc.log2Align Node) (Enc.size Node) φ r ⋆
        vtR vtp fns.toList) ⋆ room κ k) := by
  fsym [CAllocSpec.alloc h]

-- the store of `next` at the start of the node's region (not a default rule, `Alloc/Region.lean`)
attribute [local fsym] FTotalTriple.regionStore0

-- the 0.15.2 and 0.16.0 translations of `create` take longer to walk (`Proofs/Lists/Append.lean`);
-- budgets measured over those translations (`perf-budgets.py heartbeats record … --tree`)
set_option maxHeartbeats 400000 in
theorem push_grant {κ : StackPos} {k : Nat} (hk : pushRoom ≤ k) (next : Option Ptr)
    (v : BitVec 32) (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ room κ k) (push ⟨ctx, vtp⟩ next v)
      (fun r => I.own ⋆ (pushResult I φ next v r ⋆ vtR vtp fns.toList) ⋆ room κ k) := by
  fsym [create_spec ctx vtp fns I e φ hk hfit h]

-- (applied in explicit mode, `@` with `_` for the environment `Ext` and the implicit arguments:
-- as an instance argument `Ext` stays a pending type-class problem while Lean matches the
-- theorem's statement, which names `push`, so the match fails and Lean unfolds `push`'s code, on
-- 0.15.2 and 0.16.0 about 780M heartbeats; as an explicit `_`, unification assigns it: about 100k.
-- The stack position and room are given and `push` is sealed for the same reason.)
seal push in
/-- **`push`** takes a fee and returns a new node in front of `next`, or `error.OutOfMemory` and
the fee back, for every allocator that meets the contract, with room for its stack need
(`pushRoom`) in either stack mode. -/
theorem push_room {κ : StackPos} {k : Nat} (hk : pushRoom ≤ k) (next : Option Ptr)
    (v : BitVec 32) (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ room κ k) (push ⟨ctx, vtp⟩ next v)
      (fun r => I.own ⋆ (pushed I φ next v r ⋆ vtR vtp fns.toList) ⋆ room κ k) :=
  push_of_grant node_fits (@push_grant _ ctx vtp fns I e φ κ k hk next v hfit h)

seal push in
/-- **`push` in the plain mode** (`push_room` where no thread has a stack budget). -/
theorem push_spec (next : Option Ptr) (v : BitVec 32)
    (hfit : I.fits (Enc.size Node) (Enc.log2Align Node))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) (push ⟨ctx, vtp⟩ next v)
      (fun r => I.own ⋆ (pushed I φ next v r ⋆ vtR vtp fns.toList) ⋆ plain) :=
  plain_of_room
    (@push_room _ ctx vtp fns I e φ .noBudget pushRoom (Nat.le_refl _) next v hfit h)

/-! ## `freeAll` -/

/-- **`freeAll` hands every node of the list to `destroy`**: what is left of the list is what
`destroy`'s contract (`destroy_fields`) leaves of each node (the segment of them told from its
end, `listSegRev`). The loop is walked by `fsym` from its generated invariant
(`Proofs/Lists/AllocInv.lean`, `air2lean-invgen`'s consuming walk, read off that
contract): no step or loop lemma. -/
theorem freeAll_done (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList) ⋆ plain) (freeAll ⟨ctx, vtp⟩ hd)
      (fun _ => listSegRev (freeAll.loop5.done I φ) hd none xs.reverse ⋆ I.own ⋆
        vtR vtp fns.toList ⋆ plain) := by
  unfold freeAll
  fsym [destroy_fields ctx vtp fns I e φ (h := h)]

/-- **`freeAll`, with what the allocator told of the nodes** (`FAllocInv.freed` of each, from
`hd`): every node given back, the fee of every node back. A client of the contract alone forgets
the last part (`freeAll_spec`); a client that knows the allocator reads it. -/
theorem freeAll_freed (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList) ⋆ plain) (freeAll ⟨ctx, vtp⟩ hd)
      (fun _ => (I.own ⋆ ((fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆
        freedSeg I hd none xs.length)) ⋆ plain) :=
  freed_of_done (freeAll_done ctx vtp fns I e φ hd xs h)

/-- **`freeAll`** gives every node of the list back to the allocator: afterwards the caller owns
nothing of the list, and the fee of every node is back, for every allocator that meets the
contract. -/
theorem freeAll_spec (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList) ⋆ plain) (freeAll ⟨ctx, vtp⟩ hd)
      (fun _ => I.own ⋆ (fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ plain) :=
  forget_freed (freeAll_freed ctx vtp fns I e φ hd xs h)

/-! ## `freeAll` with its exact step count -/

/-- **`freeAll_done` with its exact step count**: the walk pays its steps with credits, so `fsym`
takes the loop's generated credit-mode invariant (`freeAll.loop5.credits.inv`,
`Proofs/Lists/AllocInv.lean`: the plain-mode one at the exact count of the body runs left) and
the counted loop rule `CTriple.loop_exact`: no step or loop lemma. -/
theorem freeAll_done_exact (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple ((I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) ⋆ credits (xs.length + 1))
      (freeAll ⟨ctx, vtp⟩ hd)
      (fun _ => listSegRev (freeAll.loop5.done I φ) hd none xs.reverse ⋆ I.own ⋆
        vtR vtp fns.toList ⋆ spent (xs.length + 1)) := by
  unfold freeAll
  fsym [destroy_fields ctx vtp fns I e φ (h := h)]

/-- **`freeAll` with its exact step count**: as `freeAll_freed`, paying `xs.length + 1` credits
(one per run of its loop's body: one per node and the final null test) and returning as many
receipts, for every allocator that meets the contract. The allocator's calls take none of them. -/
theorem freeAll_exact (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple ((I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) ⋆ credits (xs.length + 1))
      (freeAll ⟨ctx, vtp⟩ hd)
      (fun _ => (I.own ⋆ ((fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆
        freedSeg I hd none xs.length)) ⋆ spent (xs.length + 1)) :=
  freed_of_done (freeAll_done_exact ctx vtp fns I e φ hd xs h)

/-- **`freeAll` runs exactly `xs.length + 1` steps**: from a credit-free start `m` that holds the
allocator's state, the list and the vtable (`r`) and a frame `rF`, every run of `freeAll` read in
one thread (`soloRun`, `CTriple.toSolo`) that returns has run exactly `xs.length + 1` steps; the
live bytes of its final memory are the frame's and a part that holds the allocator's state, every
node's fee and the vtable, and nothing of the list. Whether it returns is the allocator's
business: the contract `CAllocSpec` is partial (`freeAll_steps_total` for one that returns). -/
theorem freeAll_steps (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) (fuel : Nat) {m : Mem} {r rF : Res}
    (hh : Holds m r rF) (hp : (I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) r) (hs : m.FSeq)
    (hc : CreditFree r rF) {v : Unit} {m' : Mem}
    (hr : (Sched.soloRun fuel (freeAll ⟨ctx, vtp⟩ hd)).run m = pure (v, m')) :
    m'.ticks = m.ticks + (xs.length + 1) ∧ ∃ r', FHeap.Disjoint r'.heap rF.heap ∧
      SMatch m' (r'.heap ∪ rF.heap) (r'.gh.add rF.gh).share ∧
      (I.own ⋆ ((fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ freedSeg I hd none xs.length)) r' ∧
      m'.FSeq :=
  ((freeAll_exact ctx vtp fns I e φ hd xs h).toSolo fuel).ticks_eq_post hh hp hs hc hr

/-! ## `freeAll` returns, for an allocator that does -/

/-- `destroy_fields` over an allocator whose entries return within `d` stops. -/
theorem destroy_total {d : Nat} (p : Ptr) (v : BitVec 32) (q : Option Ptr)
    (h : CAllocSpec ((CVTable.env (env e) fns).deadline d) ctx I) :
    CTriple (I.own ⋆ (node I φ p v q ⋆ vtR vtp fns.toList))
      ((mem_Allocator_destroy__anon_a9add1f02861 ⟨ctx, vtp⟩ p).deadline d)
      (fun _ => I.own ⋆ (I.fee φ ⋆ (vtR vtp fns.toList ⋆ I.freed p))) :=
  destroy_of_grant node_fits fun bs hbs => by
    unfold mem_Allocator_destroy__anon_a9add1f02861
    fsym [CAllocSpec.free h]

theorem freeAll_done_total {d : Nat} (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec ((CVTable.env (env e) fns).deadline d) ctx I) :
    CTriple ((I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) ⋆ credits (xs.length + 1))
      ((freeAll ⟨ctx, vtp⟩ hd).deadline (d * (xs.length + 1)))
      (fun _ => listSegRev (freeAll.loop5.done I φ) hd none xs.reverse ⋆ I.own ⋆
        vtR vtp fns.toList ⋆ spent (xs.length + 1)) := by
  unfold freeAll
  fsym [destroy_total ctx vtp fns I e φ (h := h)]

/-- **`freeAll` returns** (`freeAll_exact` with termination): over every allocator whose entries
return within `d` stops, it returns within `d` stops per run of its loop's body. -/
theorem freeAll_total {d : Nat} (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec ((CVTable.env (env e) fns).deadline d) ctx I) :
    CTriple ((I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) ⋆ credits (xs.length + 1))
      ((freeAll ⟨ctx, vtp⟩ hd).deadline (d * (xs.length + 1)))
      (fun _ => (I.own ⋆ ((fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆
        freedSeg I hd none xs.length)) ⋆ spent (xs.length + 1)) :=
  freed_of_done (freeAll_done_total ctx vtp fns I e φ hd xs h)

/-- **`freeAll` returns, after exactly `xs.length + 1` steps** (`freeAll_steps` without its premise
that the run returns): over an allocator whose entries return within `d` stops, read in one thread
at every depth that the deadline allows. -/
theorem freeAll_steps_total {d fuel : Nat} (hd : Option Ptr) (xs : List (BitVec 32))
    (h : CAllocSpec ((CVTable.env (env e) fns).deadline d) ctx I)
    (hf : d * (xs.length + 1) ≤ fuel) {m : Mem} {r rF : Res}
    (hh : Holds m r rF) (hp : (I.own ⋆ (list I φ hd xs ⋆ vtR vtp fns.toList)) r) (hs : m.FSeq)
    (hc : CreditFree r rF) :
    ∃ v m', (Sched.soloRun fuel (freeAll ⟨ctx, vtp⟩ hd)).run m = pure (v, m') ∧
      m'.ticks = m.ticks + (xs.length + 1) ∧ ∃ r', FHeap.Disjoint r'.heap rF.heap ∧
      SMatch m' (r'.heap ∪ rF.heap) (r'.gh.add rF.gh).share ∧
      (I.own ⋆ ((fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ freedSeg I hd none xs.length)) r' ∧
      m'.FSeq :=
  ((freeAll_total ctx vtp fns I e φ hd xs h).deadline_solo hf).ticks_eq_post hh hp hs hc
-- END case instances

end Lists.OpenContracts.V0_14_1.H_6c696e7578.Alloc
