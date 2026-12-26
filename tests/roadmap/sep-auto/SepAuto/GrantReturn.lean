import ZigLean.Sep.Fsym.AutoAll

/-!
# The grant that an allocator over nodes returns

A return of `alloc`: the node's index word already holds the grant's end, the ledger is still at the
old index, and the postcondition is `FAllocInv.allocPost` of the node family's invariant. The registered
updates carve the grant (`bumps_alloc`: from the head node; `node_push_alloc`: from a node that joins the
list with it). The wanted `bumps` names neither the grant's pointer nor its alignment: they are read off
the grant's token and region, of which the postcondition has two (the node's link is one, too).
-/

namespace SepAuto.GrantReturn

open Zig Zig.FAssn

/-- A node: its size, its index, the link. -/
abbrev node : NodeLayout where
  hdr := 24
  link := 16
  lg := 3
  unit := 2
  words N sz i := wpts N (BitVec.ofNat 64 sz) ⋆ wpts (N.add 8) i

instance : node.Lawful := ⟨rfl, by decide, rfl, ownsList_words2⟩

/-- The allocator's own words: the heads of its two lists. -/
abbrev heads (c : Ptr) (u f : Option Ptr) : FAssn := aptsE c u ⋆ aptsE (c.add 8) f

abbrev inv (CI : ChildAlloc) (c : Ptr) (γ e : Nat) : FAllocInv := nodeInv node CI (heads c) γ e

variable (CI : ChildAlloc) (c : Ptr) (γ e : Nat)

/-- What a return leaves alone. -/
abbrev rest (f : Option Ptr) (cf : Nat) : FAssn := (CI.cown ⋆ vtR CI.vtp CI.fns.toList) ⋆ node.ChainC CI f cf

/-- The state at a return of a block of the head node `nd`, whose index word holds `i`. -/
abbrev Head (nd : ChildNode) (ns : List ChildNode) (i : BitVec 64) (ei : Nat) (φ : Frac) (f : Option Ptr) (cf : Nat) : FAssn :=
  heads c (some nd.N) f ⋆ (rest CI f cf ⋆ (node.own1 CI nd i ⋆
    (up (regionIn (nd.N.add 16) nd.A nd.S nd.K 8 (Enc.encode (ns.head?.map ChildNode.N))) ⋆
      (bumps (node.lay CI) CI.tag (nd :: ns) γ e ei ⋆ epFee γ e φ))))

/-- **A block of the head node**: `n` bytes at `p`, aligned to `2 ^ k`, from the index on and up to the new one. -/
theorem ret_head (nd : ChildNode) (ns : List ChildNode) (i : BitVec 64) (ei n k : Nat) (φ : Frac) (f : Option Ptr) (cf : Nat) (p : Ptr)
    (hf : nd.Facts node) (hn : 0 < n) (hb : p.block = nd.N.block) (hlo : nd.N.off + 24 + ei ≤ p.off)
    (hhi : p.off.toNat + n = nd.N.off.toNat + 24 + i.toNat) (hcap : 24 + i.toNat ≤ nd.sz) (hal : (nd.A + p.off.toNat) % 2 ^ k = 0) :
    FTotalTriple (Head CI c γ e nd ns i ei φ f cf) (pure (some p)) (fun r => (inv CI c γ e).allocPost n k φ r) := by
  fsym

/-- **The same after an atomic op on the index word**, which leaves the word's atom an `apts`: the new index is
read off it as the view shows it (`apts_wpts_view`). The block's pointer is computed from the node's, so that no hypothesis names it
alone: it is the return's, by the grant's token. -/
theorem ret_head_atomic (nd : ChildNode) (ns : List ChildNode) (i : BitVec 64) (ei n k : Nat) (φ : Frac) (f : Option Ptr) (cf : Nat)
    (j : BitVec 64) (hf : nd.Facts node) (hn : 0 < n) (hlo : ei ≤ j.toNat)
    (hhi : j.toNat + n = i.toNat) (hcap : 24 + i.toNat ≤ nd.sz) (hal : (nd.A + (nd.N.off + 1 * 24).toNat + j.toNat) % 2 ^ k = 0) :
    FTotalTriple (heads c (some nd.N) f ⋆ (rest CI f cf ⋆ ((wpts nd.N (BitVec.ofNat 64 nd.sz) ⋆ apts (nd.N.add 8) i) ⋆
        (CI.ntok nd.N nd.sz 3 nd.A nd.S nd.K nd.q ⋆ (pclaim nd.N nd.N.off.toNat (nd.N.off.toNat + 24) CI.tag ⋆
          (up (regionIn (nd.N.add 16) nd.A nd.S nd.K 8 (Enc.encode (ns.head?.map ChildNode.N))) ⋆
            (bumps (node.lay CI) CI.tag (nd :: ns) γ e ei ⋆ epFee γ e φ))))))) (pure (some ((nd.N.elem 1 24#64).elem 1 j)))
      (fun r => (inv CI c γ e).allocPost n k φ r) := by
  fsym

/-- **A block of the head node after the step changed the node** (a resize in place): the ledger's node is a record
built from `nd`, so the words' address alone does not tell which node is meant. -/
theorem ret_head_grown (nd : ChildNode) (ns : List ChildNode) (S sz : Nat) (K : BlockKind) (i : BitVec 64) (ei n k : Nat) (φ : Frac)
    (f : Option Ptr) (cf : Nat) (p : Ptr) (hf : ChildNode.Facts node ⟨nd.N, nd.A, S, K, sz, nd.q⟩) (hn : 0 < n)
    (hb : p.block = nd.N.block) (hlo : nd.N.off + 24 + ei ≤ p.off) (hhi : p.off.toNat + n = nd.N.off.toNat + 24 + i.toNat)
    (hcap : 24 + i.toNat ≤ sz) (hal : (nd.A + p.off.toNat) % 2 ^ k = 0) :
    FTotalTriple (Head CI c γ e ⟨nd.N, nd.A, S, K, sz, nd.q⟩ ns i ei φ f cf) (pure (some p))
      (fun r => (inv CI c γ e).allocPost n k φ r) := by
  fsym

/-- The state at a return of a block of a node that the caller has just linked before the head `u`. -/
abbrev New (N : Ptr) (A Sz sz : Nat) (K : BlockKind) (q : Frac) (i : BitVec 64) (buf : Array Byte) (φ : Frac) (u f : Option Ptr)
    (cu cf : Nat) : FAssn :=
  heads c (some N) f ⋆ (rest CI f cf ⋆ (node.Used CI γ e cu u ⋆ (up (regionIn (N.add 16) A Sz K 8 (Enc.encode u)) ⋆
    (up (regionIn (N.add 24) A Sz K 1 buf) ⋆ (pshare N q (N.off.toNat + sz) CI.tag ⋆
      (pclaim N N.off.toNat (N.off.toNat + sz) CI.tag ⋆ ((wpts N (BitVec.ofNat 64 sz) ⋆ wpts (N.add 8) i) ⋆
        (CI.ntok N sz 3 A Sz K q ⋆ epFee γ e φ))))))))

/-- **A block of a new node**, whatever the list behind it. -/
theorem ret_new (N : Ptr) (A Sz sz : Nat) (K : BlockKind) (q : Frac) (i : BitVec 64) (buf : Array Byte) (φ : Frac) (u f : Option Ptr)
    (cu cf n k : Nat) (p : Ptr) (h0 : 0 ≤ N.off) (hal : (A + N.off.toNat) % 2 ^ 3 = 0) (hsz : sz % 2 = 0)
    (hbuf : buf.size = sz - 24) (hn : 0 < n) (hb : p.block = N.block) (hlo : N.off + 24 ≤ p.off)
    (hhi : p.off.toNat + n = N.off.toNat + 24 + i.toNat) (hcap : 24 + i.toNat ≤ sz) (hpa : (A + p.off.toNat) % 2 ^ k = 0) :
    FTotalTriple (New CI c γ e N A Sz sz K q i buf φ u f cu cf) (pure (some p)) (fun r => (inv CI c γ e).allocPost n k φ r) := by
  fsym

/-- **An update whose key the state names unfolded in part**: at the start of an epoch the nodes kept of the two
lists (`NodeLayout.Kept`) are by cases on the list heads, their nodes' `NodeLayout.Whole` below; `node_keep`. -/
theorem ret_keep (u f : Option Ptr) (su sf : Nat) :
    FTotalTriple (heads c u f ⋆ (node.Kept CI su u ⋆ (node.Kept CI sf f ⋆ (noGrants CI.tag γ e ⋆ CI.own)))) (pure ())
      (fun _ => heads c u f ⋆ (node.Used CI γ e (su - node.hdr) u ⋆ (node.ChainC CI f (sf - node.hdr) ⋆ CI.own))) := by
  fsym

/-! ## Rejected

A return that no update closes is planned with each of them, and again with more facts of the state: 300 to 440
thousand heartbeats, against 52 and 78 for the two above. -/

include CI c e γ in
set_option maxHeartbeats 800000 in
set_option linter.unusedVariables false in
/-- The pointer is not aligned as the request asks. -/
example (nd : ChildNode) (ns : List ChildNode) (i : BitVec 64) (ei n k : Nat) (φ : Frac) (f : Option Ptr) (cf : Nat) (p : Ptr)
    (hf : nd.Facts node) (hn : 0 < n) (hb : p.block = nd.N.block) (hlo : nd.N.off + 24 + ei ≤ p.off)
    (hhi : p.off.toNat + n = nd.N.off.toNat + 24 + i.toNat) (hcap : 24 + i.toNat ≤ nd.sz)
    (hal : (nd.A + p.off.toNat) % 2 ^ k = 1) : True := by
  fail_if_success
    have : FTotalTriple (Head CI c γ e nd ns i ei φ f cf) (pure (some p)) (fun r => (inv CI c γ e).allocPost n k φ r) := by
      fsym
      done
  trivial

include CI c e γ in
set_option maxHeartbeats 800000 in
set_option linter.unusedVariables false in
/-- The block starts before the index: its first bytes are another grant's. -/
example (nd : ChildNode) (ns : List ChildNode) (i : BitVec 64) (ei n k : Nat) (φ : Frac) (f : Option Ptr) (cf : Nat) (p : Ptr)
    (hf : nd.Facts node) (hn : 0 < n) (hb : p.block = nd.N.block) (hlo : nd.N.off + 24 ≤ p.off) (hlt : p.off < nd.N.off + 24 + ei)
    (hhi : p.off.toNat + n = nd.N.off.toNat + 24 + i.toNat) (hcap : 24 + i.toNat ≤ nd.sz)
    (hal : (nd.A + p.off.toNat) % 2 ^ k = 0) : True := by
  fail_if_success
    have : FTotalTriple (Head CI c γ e nd ns i ei φ f cf) (pure (some p)) (fun r => (inv CI c γ e).allocPost n k φ r) := by
      fsym
      done
  trivial

include CI c e γ in
set_option maxHeartbeats 800000 in
set_option linter.unusedVariables false in
/-- The new node's index word does not cover the block. -/
example (N : Ptr) (A Sz sz : Nat) (K : BlockKind) (q : Frac) (i : BitVec 64) (buf : Array Byte) (φ : Frac) (u f : Option Ptr)
    (cu cf n k : Nat) (p : Ptr) (h0 : 0 ≤ N.off) (hal : (A + N.off.toNat) % 2 ^ 3 = 0) (hsz : sz % 2 = 0)
    (hbuf : buf.size = sz - 24) (hn : 0 < n) (hb : p.block = N.block) (hlo : N.off + 24 ≤ p.off)
    (hhi : p.off.toNat + n = N.off.toNat + 24 + i.toNat + 1) (hcap : 24 + i.toNat ≤ sz) (hpa : (A + p.off.toNat) % 2 ^ k = 0) : True := by
  fail_if_success
    have : FTotalTriple (New CI c γ e N A Sz sz K q i buf φ u f cu cf) (pure (some p)) (fun r => (inv CI c γ e).allocPost n k φ r) := by
      fsym
      done
  trivial

end SepAuto.GrantReturn
