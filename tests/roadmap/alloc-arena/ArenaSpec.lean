import ArenaSpec.Entries
import ArenaSpec.Loop66C0
import ArenaSpec.Loop66C1

/-!
# The translated `ArenaAllocator`'s `free`, `resize` and `remap` against `FAllocSpec`

`free_spec`, `resize_spec`, `remap_spec`: the entries of the translated `std.heap.ArenaAllocator`
(Zig 0.16.0, x86_64-linux, `AllocArena/ArenaLinux.lean`) meet `FAllocSpec`'s contracts for the
arena invariant `inv CI γ e ctx` below, read in the caller's thread (`CTriple`, `Sched.soloRun`),
from the generated code only. No model of the arena is used. `alloc` is not here: the stock arena
does not meet `FAllocSpec`'s `alloc` field for any child (O-E, O-B in `docs/alloc-arena.md`).

**The invariant** `own CI γ e ctx` (for a child allocator `CI : Child`: its invariant, context
pointer `CI.cctx` and vtable `CI.vtp` with entries `CI.fns`; ghost name `γ`, epoch `e`):

* the arena struct at `ctx`: the child allocator (16 bytes `CI.bytes`: `cctx` and `vtp`, not read
  here) and the child's vtable as persistent knowledge (`vtR`), `used_list` and `free_list` as
  pointer-valued atomic words (`aptsE`);
* the ghost authority `gauthP γ e M CI.tag`: the grant map `M` of epoch `e`, grant id ↦ region
  and lent fraction (`docs/sep-full-state.md` §Ghost state), under the child's tag;
* the first node of `used_list`, if any (`FirstPart`): its header words (`size` and `end_index`
  atomic words, `wpts`: the thread rules of the atomic ops take them, `Core.Header`; `next`
  plain), the unused tail of its buffer (from `end_index` on), the child's token
  for the node and the part of the node's extent share that the arena keeps; the other used nodes
  (`rest`, a list of node records `NodeV`) and the free list (`Chain`): headers, tokens and
  shares, the free nodes with their whole buffers;
* the child's state `CI.own`, the junk `JunkAt jh` (bytes that frees which were not the last
  allocation, shrinks and padding leaked back; the arena never touches them until `reset`), one
  receipt per grant together with the grant's fee (`LedgerRcpts`, `ledgerRcpt`: the reset ledger,
  `ZigLean/Sep/Full/ResetLedger.lean`, of which the arena is an instance, `Core.ledger`) and the shares that frees
  gave back (`Pool`).

With no first node, `M` is empty. Every byte of a used node's buffer is in the junk's heap `jh`,
in a grant, or in the first node's unused tail (`OV.Cov`), which `reset` needs to give each node
back whole. Every grant lies in the block of a used node, with that node's
address and kind labels, at a nonnegative offset past that node's header (`GrantOk`). A token for the slice `(p, n)` with
cell labels `A`, `K` is `gfrag γ e i (p, n, q, A, K, φ)` for some grant id `i`, with the fraction `q`
of the grant's extent share (tagged `(γ, e)`) and the fee `φ`: it names exactly that region, so a token of the
current epoch shows `M i = some (p, n, q, A, K, φ)` (`gfrag_mem`), hence a first node: **O-A is excluded by ghost state**, not by a premise, and a `free` of a slice
that this arena did not grant has no token: a permission violation. A token of an older epoch
(after `reset`) is stale: it belongs to `inv … e'` for `e' < e`, whose `own` needs the authority
of epoch `e'`, which no longer exists.

**The proofs** are the invariant, `fsym` and the updates at the returns (`fsym [u]`,
`docs/proof-automation.md`): `fsym` walks each entry's generated code from `own` with the
library's rules, and each return is closed by the update of its branch (`Core.free_last_upd`, …).
The invariant supplies the facts about a grant that its token does not carry (`Core.grant_facts`,
`Core.grant_first`, `Core.grant_live`).

**`free`** loads the first node, compares `buf + end_index` with the slice's end by address
(`ptrEqAddr`), and on a match moves `end_index` back by a strong `cmpxchg`. The comparison is
decided by the blocks and offsets (O-F, the library rule `ptrEqAddr_live`): the node and the slice
reach their ends by their extent shares, both blocks are live below the pointers (owned bytes: the
node's `next` word, and for the slice the `next` word of the node it lies past, `grant_live`), and
two live blocks share no byte address (`Mem.LiveDisjoint.addr_ne`); a slice of the node's block
that ends at `buf + end_index` carries the node's labels and lies past the header, which the arena
owns. On a match the slice's bytes rejoin the tail; otherwise (a grant that is not the last
one) they become junk. Either way the grant's share goes back against its receipt into the pool
and the grant is retired (`ledger_return`).

**`resize`** meets the refined contract (`FAllocSpec.resize`, `docs/sep-full-state.md`
§`FAllocSpec` refined): the client gives the token, a part `q'` of the grant's share and only the
bytes a shrink releases. It has the same prefix. A slice that is not the first node's last one only
shrinks (the released bytes become junk); the last one moves `end_index` back (a shrink: the
released bytes rejoin the tail) or forward into the tail when it has room (`Node.loadBuf` reads
the `size` word: `FTTriple.atomicLoadAs`; `fsym` reads the packed `Node.Size` through its
`Packed` instance): the client gets the new bytes with its
labels, and its part of the share is re-lent at the new end against a split receipt
(`ledger_regrow_rcpt`: `brcpt_split`, `EUpd.returnTw`, `EUpd.lendT`, `EUpd.rjoin`). A successful
resize re-points the grant at the new length (`Upd.reassign`; `ledger_shrink`, `ledger_regrow`).
**`remap`** is `resize` (the whole-region form, `FAllocInv.resize_granted_of`) and returns
`memory.ptr`.

**The fee** (`FAllocInv.fee`, `docs/sep-full-state.md` §The fee of a grant) is `epFee γ e φ`, a
nonzero part `φ` of the epoch token `epTok γ e`. `alloc` takes it, the state keeps it with the
grant's receipt, and `free` (and the ghost `grant_return`, which gives a grant back without
running code) gives it back. So a client that holds the whole token `epTok γ e 1` next to `own`
has no outstanding grant (`own_epTok_empty`; `granted_epTok_false`): what a `reset` that gives
the nodes back to the child needs (`ArenaObstruction.not_reset_own`: a `reset` from `own` alone
is unsound).

**`reset`'s ghost part** (`AllocArena/Reset.lean`, `reset_release`): from `own` and the whole epoch
token, the ledger at epoch `e + 1` with that epoch's whole token and both lists as lists of whole
nodes (`Released`), which the code gives back to the child or keeps.

**`reset`'s retaining modes** (`Code.reset_retain_capacity_spec`,
`Code.reset_retain_with_limit_spec`) end at the next epoch with no grant, as `free_all` does, and
state the capacity they keep: from `ReleasedC` (`Released` with each list's capacity, `cu` and
`cf`), each list gives every node back to the child but its last one, which it keeps, resized to
its share of the limit in place, replaced by a new node from the child, or as it is
(`loop78_ct`, `loop66_ct`); the kept nodes, whole and empty, are the arena at epoch `e + 1` with
their buffer sizes as its capacities (`own_kept`, `ownC`): each list's share rounded down to even
when the result is `true`, at most its capacity always (`Code.RetainPost`). The child takes every
request up to `2 ^ 63` bytes (`FAllocInv.FitsUpTo`).

**O-E** (`ArenaObstruction.oob_free_illegal`): the invariant keeps `end_index` within the first
node's buffer (`OV.Facts`: `24 + ei ≤ sz`). A failed `alloc` leaves it past the buffer, so the reachable
states this specification covers end at the first failed `alloc`.

**One statement, one walk per translation.** The statements are `AllocArena/Code.lean`'s, once for
every translation: the contract of each walk (`FreeCt`, `ResizeCt`, `RemapCt`, `CountCt`,
`DeinitCt`, `ResetFreeAllCt`, `ResetRetainCt`, `ResetLimitCt`) and the theorems that follow from
the contracts for every translation (`Code.free_spec`, `Code.resize_spec`, `Code.remap_spec`,
`Code.reset_free_all_spec`, `Code.reset_free_all_frame`, `Code.reset_retain_capacity_spec`,
`Code.reset_retain_with_limit_spec`). This translation proves each contract by `fsym` over its own
code (`free_ct`, `resize_ct`, `remap_ct`, `count_spec`, `deinit_ct`, `reset_free_all_ct`,
`reset_retain_capacity_ct`, `reset_retain_with_limit_ct`); `Code`'s theorems applied to them are its
specification (`Code.free_spec free_ct`, …). The blocks between the `case instances` markers of this module and its parts are the
public walks: `scripts/gen-integrity.py write-instances` derives them onto the other translations
(`ArenaSpecMacos*.lean`, `ArenaSpecFixed*.lean`), and its `instances` check keeps them equal; a
translation owns a block only where its code differs (the patched arena's `free` and `resize`, the
vtable ids of its `tables`).

**Modules.** The proofs are split so that the heavy walks build in parallel: `free`, `resize` and
`remap` in `ArenaSpec/Entries.lean`; the child's `tables`, `loop78` and `loop66`'s invariant in
`ArenaSpec/Retain.lean`; `loop66`'s body per list in `ArenaSpec/Loop66C0.lean` and
`ArenaSpec/Loop66C1.lean`. This module imports them and holds the rest.
-/

namespace AllocArena.ArenaSpec

open Zig Zig.Region Zig.Full Zig.Full.FAssn AllocArena.Core AllocArena.ArenaLinux

-- BEGIN case instances source reset
/-! ## `deinit` and `reset`

The child enters through `CAllocSpec` of the allocator that the arena's vtable selects among the
module's allocators (`tables`, `CVTable.dispatch`). Each loop is `CTriple.loop` with its invariant;
the bodies and the entries are walked by `fsym`. -/

/-- `countListCapacity`'s loop over a list from `it`, by induction on the list (the loop unfolded
once, `Full.loop_run`), in the caller's thread (`reset` runs it). -/
theorem count_loop (CI : Child) (free : Bool) :
    ∀ (ns : List NodeV) (it : Option Ptr) (c : BitVec 64),
      FTTotalTriple (⟪c.toNat + capOf ns < 2 ^ 64⟫ ⋆ (Chain CI free ns it ⋆ plain))
        ((Zig.loop heap_ArenaAllocator_countListCapacity.loop6
          heap_ArenaAllocator_countListCapacity.again6).run ⟨c, it⟩)
        (fun r => FAssn.ex fun c' : BitVec 64 =>
          ⟪r = (.br5, ⟨c', none⟩) ∧ c'.toNat = c.toNat + capOf ns⟫ ⋆ (Chain CI free ns it ⋆ plain))
  | [], none, c => by
    rw [Full.loop_run]
    conv in StateT.run heap_ArenaAllocator_countListCapacity.loop6 _ =>
      rw [heap_ArenaAllocator_countListCapacity.loop6]
    fsym [heap_ArenaAllocator_countListCapacity.again6.eq_def]
  | nd :: ns, some N, c => by
    rw [Full.loop_run]
    conv in StateT.run heap_ArenaAllocator_countListCapacity.loop6 _ =>
      rw [heap_ArenaAllocator_countListCapacity.loop6]
    fsym [heap_ArenaAllocator_countListCapacity.again6.eq_def, count_loop CI free]
  | [], some _, _ | _ :: _, none, _ => by
    rw [Full.loop_run]
    conv in StateT.run heap_ArenaAllocator_countListCapacity.loop6 _ =>
      rw [heap_ArenaAllocator_countListCapacity.loop6]
    fsym

/-- `countListCapacity` (`CountCt`). -/
theorem count_spec : CountCt heap_ArenaAllocator_countListCapacity := fun CI ns x =>
  FTTotalTriple.eupd (chain_capOf_le CI ns x).sepL.eupd <| FTTotalTriple.lift fun _ => by
    unfold heap_ArenaAllocator_countListCapacity
    fsym [count_loop CI true]

section Deinit

variable (CI : Child) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)

/-- The inner loop's invariant: the list from `it` (`FreeList`, its nodes opened). -/
def Inv19 (l : BitVec 64) (s : heap_ArenaAllocator_deinitLocals) : FAssn :=
  FAssn.ex fun ns : List NodeV => ⟪s.local1 = l⟫ ⋆
    (Chain CI true (ns.map NodeV.full) s.it ⋆ FreeCl CI ns ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList ⋆ plain))

/-- The inner loop's exit. -/
def Exit19 (l : BitVec 64) (r : heap_ArenaAllocator_deinitExit × heap_ArenaAllocator_deinitLocals) :
    FAssn :=
  ⟪r = (.br18, ⟨l, none⟩)⟫ ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList ⋆ plain)

include h in
/-- One node given back to the child (`free` through the vtable; the refund joins the
reservoir). -/
theorem loop19_step (st : heap_ArenaAllocator_State) (l : BitVec 64) (s : heap_ArenaAllocator_deinitLocals) :
    CTriple (Tgt := Tgt) (Inv19 CI l s) ((heap_ArenaAllocator_deinit.loop19 ⟨⟨CI.cctx, CI.vtp⟩, st⟩).run s)
      (fun r => if heap_ArenaAllocator_deinit.again19 r.1 then Inv19 CI l r.2 else Exit19 CI l r) := by
  refine CTriple.ex fun ns => ?_
  rcases s with ⟨l', it⟩
  unfold heap_ArenaAllocator_deinit.loop19
  cases ns <;> cases it <;> simp only [List.map_cons, List.map_nil] <;>
    fsym [CAllocSpec.free' h, Child.cown_refund]

include h in
theorem loop19_ct (st : heap_ArenaAllocator_State) (l : BitVec 64) (s : heap_ArenaAllocator_deinitLocals) :
    CTriple (Tgt := Tgt) (Inv19 CI l s)
      ((Zig.loop (heap_ArenaAllocator_deinit.loop19 ⟨⟨CI.cctx, CI.vtp⟩, st⟩)
        heap_ArenaAllocator_deinit.again19).run s)
      (Exit19 CI l) :=
  CTriple.loop (Inv19 CI l) _ (loop19_step CI h st l) s

/-- The outer loop's invariant (the lists not given back yet: `Lists9`). -/
def Inv9 (used fl : Option Ptr) (s : heap_ArenaAllocator_deinitLocals) : FAssn :=
  ⟪s.local1.toNat ≤ 2⟫ ⋆ (Lists9 CI used fl s.local1 ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList ⋆ plain))

/-- The outer loop's exit. -/
def Exit9 (r : heap_ArenaAllocator_deinitExit × heap_ArenaAllocator_deinitLocals) : FAssn :=
  FAssn.ex fun s' => ⟪r = (.br8, s')⟫ ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList ⋆ plain)

include h in
theorem loop9_step (used fl : Option Ptr) (s : heap_ArenaAllocator_deinitLocals) :
    CTriple (Tgt := Tgt) (Inv9 CI used fl s)
      ((heap_ArenaAllocator_deinit.loop9 ⟨⟨CI.cctx, CI.vtp⟩, ⟨used, fl⟩⟩ #v[used, fl]).run s)
      (fun r => if heap_ArenaAllocator_deinit.again9 r.1 then Inv9 CI used fl r.2 else Exit9 CI r) := by
  rcases s with ⟨l, it⟩
  unfold heap_ArenaAllocator_deinit.loop9
  obtain rfl | rfl | hl : l = 0 ∨ l = 1 ∨ 2 ≤ l.toNat := by bv_omega
  all_goals fsym [loop19_ct CI h]

include h in
theorem loop9_ct (used fl : Option Ptr) (s : heap_ArenaAllocator_deinitLocals) :
    CTriple (Tgt := Tgt) (Inv9 CI used fl s)
      ((Zig.loop (heap_ArenaAllocator_deinit.loop9 ⟨⟨CI.cctx, CI.vtp⟩, ⟨used, fl⟩⟩ #v[used, fl])
        heap_ArenaAllocator_deinit.again9).run s)
      (Exit9 CI) :=
  CTriple.loop (Inv9 CI used fl) _ (loop9_step CI h used fl) s

end Deinit

/-- `deinit` (`DeinitCt`): both lists, by `loop9`. -/
theorem deinit_ct : DeinitCt tables fun c v u f => heap_ArenaAllocator_deinit ⟨⟨c, v⟩, ⟨u, f⟩⟩ := by
  intro CI h used fl
  unfold heap_ArenaAllocator_deinit
  fsym [loop9_ct CI h]

/-! ## `reset`'s retaining modes

`loop78`, `loop66`'s invariant (`Inv66`, `Exit66`) and the walks of its body per list
(`loop66_c0`, `loop66_c1`) are in this module's parts `Retain`, `Loop66C0` and `Loop66C1` (the
doc of `Retain`'s block describes the walk). -/

section Retain

variable (CI : Child) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)
  (ctx : Ptr) (Ac Sc : Nat) (Kc : BlockKind)

attribute [local fsym_facts] MemFacts.region_end

include h in
/-- One run of `loop66`'s body, for every list index: the first list (`loop66_c0`), the second
(`loop66_c1`), or past both (`br65`). -/
theorem loop66_step (hfit : CI.FitsUpTo (2 ^ 63) 3) (pu pf : Ptr) (xu xf : Option Ptr)
    (nsu nsf : List NodeV) (v0 v1 : BitVec 64) (hv0 : v0.toNat + 24 ≤ 2 ^ 63)
    (hv1 : v1.toNat + 24 ≤ 2 ^ 63) (hu : v0.toNat ≤ capOf nsu) (hf : v1.toNat ≤ capOf nsf)
    (s : heap_ArenaAllocator_resetLocals) :
    CTriple (Tgt := Tgt) (Inv66 CI ctx Ac Sc Kc pu pf xu xf nsu nsf v0.toNat v1.toNat s)
      ((heap_ArenaAllocator_reset.loop66 ctx #v[pu, pf] #v[v0, v1]).run s)
      (fun r => if heap_ArenaAllocator_reset.again66 r.1 then
          Inv66 CI ctx Ac Sc Kc pu pf xu xf nsu nsf v0.toNat v1.toNat r.2
        else Exit66 CI ctx Ac Sc Kc pu pf nsu nsf v0.toNat v1.toNat r) := by
  rcases s with ⟨ok, l, it⟩
  obtain rfl | rfl | hl : l = 0 ∨ l = 1 ∨ 2 ≤ l.toNat := by bv_omega
  · exact loop66_c0 CI h ctx Ac Sc Kc hfit pu pf xu xf nsu nsf v0 v1 hv0 hu ok it
  · exact loop66_c1 CI h ctx Ac Sc Kc hfit pu pf xu xf nsu nsf v0 v1 hv1 hf ok it
  · unfold heap_ArenaAllocator_reset.loop66
    fsym

include h in
/-- **`loop66`** handles both lists in turn (`CTriple.loop`, `Inv66`): each list's nodes go back to
the child but the one it keeps (`KeptAt`), asked to keep `v0` of the used list `nsu` and `v1` of
the free list `nsf`. -/
theorem loop66_ct (hfit : CI.FitsUpTo (2 ^ 63) 3) (pu pf : Ptr) (xu xf : Option Ptr)
    (nsu nsf : List NodeV) (v0 v1 : BitVec 64) (hv0 : v0.toNat + 24 ≤ 2 ^ 63)
    (hv1 : v1.toNat + 24 ≤ 2 ^ 63) (hu : v0.toNat ≤ capOf nsu) (hf : v1.toNat ≤ capOf nsf)
    (ok : Bool) (it : Option Ptr) :
    CTriple (Tgt := Tgt) (Inv66 CI ctx Ac Sc Kc pu pf xu xf nsu nsf v0.toNat v1.toNat ⟨ok, 0, it⟩)
      ((Zig.loop (heap_ArenaAllocator_reset.loop66 ctx #v[pu, pf] #v[v0, v1])
        heap_ArenaAllocator_reset.again66).run ⟨ok, 0, it⟩)
      (Exit66 CI ctx Ac Sc Kc pu pf nsu nsf v0.toNat v1.toNat) :=
  CTriple.loop (Inv66 CI ctx Ac Sc Kc pu pf xu xf nsu nsf v0.toNat v1.toNat) _
    (loop66_step CI h ctx Ac Sc Kc hfit pu pf xu xf nsu nsf v0 v1 hv0 hv1 hu hf) _

end Retain

/-! ## `reset` -/

/-- `reset(.free_all)` (`ResetFreeAllCt`): `deinit` gives both lists back to the child, the list
heads become empty, and the arena has no node at epoch `e + 1` (`own_empty`). -/
theorem reset_free_all_ct : ResetFreeAllCt tables fun ctx => heap_ArenaAllocator_reset ctx .free_all := by
  intro CI h γ e ctx
  have hd := child_decode CI
  unfold heap_ArenaAllocator_reset
  fsym [deinit_ct CI h, own_empty]

/-- `reset(.retain_capacity)` (`ResetRetainCt`): each list's capacity (`count_spec`), then
`loop66_ct` gives every node back to the child except at most one per list, and what is kept is
the arena at epoch `e + 1` with the kept nodes' capacities (`own_kept`). -/
theorem reset_retain_capacity_ct :
    ResetRetainCt tables fun ctx => heap_ArenaAllocator_reset ctx .retain_capacity := by
  intro CI h hfit γ e ctx cu cf
  have hd := child_decode CI
  unfold heap_ArenaAllocator_reset RetainPost
  fsym [count_spec CI, loop66_ct CI h ctx, own_kept]

/-- `reset(.retain_with_limit l)` (`ResetLimitCt`): as `retain_capacity` with the limit `l` (a
limit of `0` is `free_all`'s path: `deinit`, `own_emptyC`). -/
theorem reset_retain_with_limit_ct :
    ResetLimitCt tables fun ctx l => heap_ArenaAllocator_reset ctx (.retain_with_limit l) := by
  intro CI h hfit γ e ctx cu cf l
  have hd := child_decode CI
  unfold heap_ArenaAllocator_reset RetainPost
  fsym [count_spec CI, loop66_ct CI h ctx, own_kept, deinit_ct CI h, own_emptyC]
-- END case instances

end AllocArena.ArenaSpec

#print axioms AllocArena.ArenaSpec.free_ct
#print axioms AllocArena.ArenaSpec.resize_ct
#print axioms AllocArena.ArenaSpec.remap_ct
#print axioms AllocArena.ArenaSpec.count_spec
#print axioms AllocArena.ArenaSpec.deinit_ct
#print axioms AllocArena.ArenaSpec.reset_free_all_ct
#print axioms AllocArena.ArenaSpec.reset_retain_capacity_ct
#print axioms AllocArena.ArenaSpec.reset_retain_with_limit_ct
#print axioms AllocArena.Code.free_spec
#print axioms AllocArena.Code.resize_spec
#print axioms AllocArena.Code.remap_spec
#print axioms AllocArena.Code.reset_free_all_spec
#print axioms AllocArena.Code.reset_free_all_frame
#print axioms AllocArena.Code.reset_retain_capacity_spec
#print axioms AllocArena.Code.reset_retain_with_limit_spec
#print axioms AllocArena.Core.grant_return
#print axioms AllocArena.Core.own_epTok_empty
#print axioms AllocArena.Core.granted_epTok_false
#print axioms AllocArena.Core.reset_release
#print axioms AllocArena.Core.reset_releaseC
#print axioms AllocArena.Core.ownC_even
#print axioms AllocArena.Core.own_kept
#print axioms AllocArena.Core.chain_sizes_le
#print axioms AllocArena.Core.granted_in_node
#print axioms AllocArena.ArenaSpec.loop78_ct
