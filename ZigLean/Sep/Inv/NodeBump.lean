import ZigLean.Sep.Inv.BumpList
import ZigLean.Sep.Iface.Dispatch
import ZigLean.Sep.Atomic.AtomicPlain
import ZigLean.Sep.Core.OwnedBound

/-!
# A bump allocator over the nodes of a child allocator (P09, `docs/invariant-synthesis.md` §Layers, 3)

An allocator that takes **nodes** from a child allocator and hands out grants from the front of the
newest one: every node is one grant of the child, starts with a header whose last word links the
next node, and is a buffer behind it. The struct has two list heads, the **used** nodes (the head is
the one carved now) and the **free** ones (whole nodes kept for reuse). Both are the linked instance
of the bump-ledger family (`bumps`, `ZigLean/Sep/Inv/BumpList.lean`).

The module supplies its **node layout** `Y : NodeLayout` (the header's size, the link word's offset, the
node's alignment, what the other header words hold) and its struct's own memory `S u f` when the two
list heads are `u` and `f`; both are read off the struct and the node struct (`air2lean-invgen`).
Nothing here names a module's type.

| | |
|---|---|
| `Y.Chain CI ns x` | the whole nodes `ns` linked from `x`: bytes, tokens, shares and claims of the child |
| `Y.UsedL CI γ e ns x` | the used nodes at epoch `e` of the ledger `γ`: the head's words and `bumps` |
| `nodeOwnC Y CI S γ e cu cf` | the allocator's state, whose lists have the capacities `cu` and `cf` |
| `nodeInv Y CI S γ e` | the allocator invariant (`FAllocInv`), a reset ledger (`nodeInv.ledger`) |
| `node_releaseC` | the whole epoch token: both lists are whole nodes, the ledger is at the next epoch |
| `node_keep` | from at most one whole node per list (`Y.Kept`), the lists of an epoch with no grant |
| `CAllocSpec.resize_head` | the child grows the head node in place while clients hold grants in it |
| `node_push_alloc` | a node joins the used list with a grant in it |
| `nodeInv_create` | a new allocator over the child: no node, a fresh ledger, a fee |
-/

namespace Zig

open FAssn

/-! ## The child allocator -/

/-- **An allocator used through `std.mem.Allocator`** by another one: its invariant, the context and
vtable pointers that the user's struct holds, and the vtable's entries (persistent knowledge of a
`const` global, `vtR`). A specification that calls the child takes the child's `CAllocSpec` for the
implementation that those entries select (`CVTable.dispatch`). -/
structure ChildAlloc extends FAllocInv where
  cctx : Ptr
  vtp : Ptr
  fns : VTableFns

namespace ChildAlloc

variable (CI : ChildAlloc)

/-- The bytes of the `std.mem.Allocator` value (`ptr` at 0, `vtable` at 8). -/
def bytes : Array Byte := Enc.fields 16 [(0, Enc.encode CI.cctx), (8, Enc.encode CI.vtp)]

@[simp, fsym_arith] theorem bytes_size : CI.bytes.size = 16 := by
  have h1 : (Enc.encode CI.cctx).size = 8 := LawfulEnc.size_encode _
  have h2 : (Enc.encode CI.vtp).size = 8 := LawfulEnc.size_encode _
  simp only [bytes, Enc.fields, List.foldl, writeBytes_eq, Array.size_append, Array.size_extract,
    Array.size_replicate, h1, h2]
  omega

theorem layout : LayoutOk 16 (partSizes [(0, Enc.encode CI.cctx), (8, Enc.encode CI.vtp)]) = true := by
  simp only [partSizes, List.map, LawfulEnc.size_encode]; decide

/-- The context pointer read back from the bytes. -/
theorem decodeAt0 : (Enc.decodeAt CI.bytes 0 : Result Ptr) = pure CI.cctx := by
  have h := fields_extract (pre := []) (post := [(8, Enc.encode CI.vtp)]) CI.layout
  rw [LawfulEnc.size_encode] at h
  unfold Enc.decodeAt bytes
  rw [show [(0, Enc.encode CI.cctx), (8, Enc.encode CI.vtp)] =
    [] ++ (0, Enc.encode CI.cctx) :: [(8, Enc.encode CI.vtp)] from rfl, h, LawfulEnc.decode_encode]

/-- The vtable pointer read back from the bytes. -/
theorem decodeAt8 : (Enc.decodeAt CI.bytes 8 : Result Ptr) = pure CI.vtp := by
  have h := fields_extract (pre := [(0, Enc.encode CI.cctx)]) (post := []) CI.layout
  rw [LawfulEnc.size_encode] at h
  unfold Enc.decodeAt bytes
  rw [show [(0, Enc.encode CI.cctx), (8, Enc.encode CI.vtp)] =
    [(0, Enc.encode CI.cctx)] ++ (8, Enc.encode CI.vtp) :: [] from rfl, h, LawfulEnc.decode_encode]

/-- **The child's state and a reservoir of its fee**: the user pays the child's fee
(`FAllocInv.fee`) for each grant it takes, so it keeps a part `CI.fee φc` of nonzero fraction,
supplied at creation; the child's `free` refunds a grant's fee into it (`FAllocInv.fee_join`). For a
child without a fee the reservoir is `emp`. -/
def cown : FAssn :=
  CI.own ⋆ FAssn.ex fun φc : Frac => ⟪0 < φc.val⟫ ⋆ CI.fee φc

/-- The child's token for a grant, for the nonzero fee paid for it: only needed to give the grant
back. -/
def ntok (N : Ptr) (n k A S : Nat) (K : BlockKind) (q : Frac) : FAssn :=
  FAssn.ex fun φ => ⟪0 < φ.val⟫ ⋆ CI.tok N n k A S K q φ

/-- **A refund joins the reservoir** (`FAllocInv.fee_join`). -/
theorem cown_refund {u v : Frac} :
    EUpd ((⟪0 < u.val⟫ ⋆ CI.fee u) ⋆ (⟪0 < v.val⟫ ⋆ CI.fee v))
      (FAssn.ex fun χ : Frac => ⟪0 < χ.val⟫ ⋆ CI.fee χ) :=
  EUpd.of_imp fun _ h => by
    obtain ⟨r₁, r₂, hd, e, h1, h2⟩ := h
    obtain ⟨hu, f1⟩ := sep_lift.mp h1
    obtain ⟨hv, f2⟩ := sep_lift.mp h2
    obtain ⟨h, hpos⟩ := CI.fee_join hu hv ⟨r₁, r₂, hd, e, f1, f2⟩
    exact ⟨u.add v, sep_lift.mpr ⟨hpos, h⟩⟩

end ChildAlloc

/-- **An allocation of the child paid from the reservoir** (`ChildAlloc.cown`), which keeps a positive part of the fee:
`CAllocSpec.alloc_upTo` for half of it (`FAllocInv.fee_half`). -/
theorem CAllocSpec.alloc_cown {Tgt : Type} {vt : CVTable Tgt} {CI : ChildAlloc} (h : CAllocSpec vt CI.cctx CI.toFAllocInv)
    {m k : Nat} (hfit : CI.FitsUpTo m k) (len ra : BitVec 64) (φ : Frac) (hφ : 0 < φ.val) (h1 : 0 < len.toNat) (h2 : k < 64)
    (h3 : len.toNat ≤ m) :
    CTriple (CI.own ⋆ CI.fee φ) (vt.alloc CI.cctx len k ra)
      (fun
        | none => CI.own ⋆ CI.fee φ
        | some p => FAssn.ex fun ψ : Frac => ⟪0 < ψ.val⟫ ⋆ ((CI.own ⋆ CI.fee ψ) ⋆
            FAssn.ex fun bs => ⟪bs.size = len.toNat⟫ ⋆ CI.granted p k ψ bs)) := by
  rw [CI.fee_half hφ]
  refine CTriple.pre (CTriple.post ((h.alloc_upTo hfit len ra φ.half h1 h2 h3).frame (R := CI.fee φ.half)) fun r _ x => ?_)
    fun _ x => sep_assoc' x
  cases r with
  | none => exact sep_assoc x
  | some p => exact ⟨φ.half, sep_lift.mpr ⟨Frac.half_pos hφ, of_eq (by simp only [FAllocInv.allocPost]; ac_rfl) x⟩⟩

/-- **A grant given back to the child, its fee joined into the reservoir** (`ChildAlloc.cown`): `CAllocSpec.free'` with the
refund's update (`ChildAlloc.cown_refund`) inside the call's contract, for a walk that ends in another update. -/
theorem CAllocSpec.free_cown {Tgt : Type} {vt : CVTable Tgt} {CI : ChildAlloc} (h : CAllocSpec vt CI.cctx CI.toFAllocInv)
    (s : Slice) (k : Nat) (ra : BitVec 64) (φ ψ : Frac) (bs : Array Byte)
    (h1 : k < 64) (h2 : s.len.toNat = bs.size) (h3 : 0 < bs.size) (hφ : 0 < φ.val) (hψ : 0 < ψ.val) :
    CTriple ((CI.own ⋆ CI.fee ψ) ⋆ CI.granted s.ptr k φ bs) (vt.free CI.cctx s k ra)
      (fun _ => CI.own ⋆ FAssn.ex fun χ : Frac => ⟪0 < χ.val⟫ ⋆ CI.fee χ) := by
  rw [show ((CI.own ⋆ CI.fee ψ) ⋆ CI.granted s.ptr k φ bs) = ((CI.own ⋆ CI.granted s.ptr k φ bs) ⋆ CI.fee ψ) by ac_rfl]
  refine CTriple.post (CTriple.frame (h.free' s k ra φ bs h1 h2 h3) (R := CI.fee ψ)) fun _ _ x => ?_
  refine sep_mono_right (fun _ y => ?_) (sep_assoc x)
  obtain ⟨hp, hχ⟩ := CI.fee_join hφ hψ y
  exact ⟨φ.add ψ, sep_lift.mpr ⟨hχ, hp⟩⟩

/-! ## Nodes -/

/-- **What a node looks like** (module doc). -/
structure NodeLayout where
  /-- The header's size: the buffer starts there. The header's last word is the link. -/
  hdr : Nat
  /-- The offset of the link word (the next node, `?*Node`), an integer: `N.add 16` in an instance, as in
  the translated code. -/
  link : Int
  /-- The node's alignment, a power of two. -/
  lg : Nat
  /-- A node's size is a multiple of it. -/
  unit : Nat
  /-- The header words before the link, for a node of `sz` bytes whose index word holds `i`. -/
  words : Ptr → Nat → BitVec 64 → FAssn

/-- The layout is a struct's: the words own the bytes before the link, which ends the header. -/
class NodeLayout.Lawful (Y : NodeLayout) : Prop where
  link : Y.link + 8 = Y.hdr
  link0 : 0 ≤ Y.link
  hdr : Y.hdr % Y.unit = 0
  words : ∀ {N : Ptr} {b : BlockId} {sz : Nat} {i : BitVec 64}, N.block = some b →
    OwnsList (locRange b N.off.toNat Y.link.toNat) (Y.words N sz i)

/-- **A node**: a grant of the child of `sz` bytes at `N`, with the labels of its cells and the
share of its block's extent that came with it. -/
structure ChildNode where
  N : Ptr
  A : Nat
  S : Nat
  K : BlockKind
  sz : Nat
  q : Frac

/-- The pure facts of a node: aligned, with room for its header. Its end is at an offset of at most
`2 ^ 63` (what the bytes of a node that the child just granted give, `MemFacts.regionIn_bound`). -/
abbrev ChildNode.Facts (Y : NodeLayout) (nd : ChildNode) : Prop :=
  0 ≤ nd.N.off ∧ (nd.A + nd.N.off.toNat) % 2 ^ Y.lg = 0 ∧ Y.hdr ≤ nd.sz ∧ nd.sz % Y.unit = 0 ∧
    nd.N.off.toNat + nd.sz ≤ 2 ^ 63

namespace ChildNode.Facts

variable {Y : NodeLayout} {nd : ChildNode} (h : nd.Facts Y)

include h

theorem off0 : 0 ≤ nd.N.off := h.1
theorem al : (nd.A + nd.N.off.toNat) % 2 ^ Y.lg = 0 := h.2.1
theorem hdr : Y.hdr ≤ nd.sz := h.2.2.1
theorem unit : nd.sz % Y.unit = 0 := h.2.2.2.1
theorem small : nd.N.off.toNat + nd.sz ≤ 2 ^ 63 := h.2.2.2.2

end ChildNode.Facts

namespace NodeLayout

variable (Y : NodeLayout) (CI : ChildAlloc)

/-- What the owner keeps with a node besides its link word, its buffer and its block's share: the other
header words, the child's token and the claim of the header. -/
def own1 (nd : ChildNode) (i : BitVec 64) : FAssn :=
  Y.words nd.N nd.sz i ⋆ (CI.ntok nd.N nd.sz Y.lg nd.A nd.S nd.K nd.q ⋆
    pclaim nd.N nd.N.off.toNat (nd.N.off.toNat + Y.hdr) CI.tag)

/-- **The nodes as regions of the bump-ledger family.** Reducible: a region's block is its node's. -/
@[reducible] def lay : BumpLayout ChildNode where
  buf nd := ⟨nd.N.add Y.hdr, nd.sz - Y.hdr, nd.A, nd.S, nd.K⟩
  q nd := nd.q
  node nd := nd.N
  link nd := nd.N.add Y.link
  hdr nd := FAssn.ex fun i : BitVec 64 => ⟪nd.Facts Y⟫ ⋆ Y.own1 CI nd i
  linked := true

@[simp, fsym_arith] theorem lay_buf (nd : ChildNode) :
    (Y.lay CI).buf nd = ⟨nd.N.add Y.hdr, nd.sz - Y.hdr, nd.A, nd.S, nd.K⟩ := rfl

/-- The head's region is in its node's block (the walk then has one name for the block). -/
@[fsym_facts] theorem facts_lay {t : STag} {nd : ChildNode} {ns : List ChildNode} {γ e ei : Nat} :
    Auto.AtomFacts (bumps (Y.lay CI) t (nd :: ns) γ e ei) (((Y.lay CI).buf nd).ptr.block = nd.N.block) :=
  fun _ _ => rfl

instance [Y.Lawful] : (Y.lay CI).Linked where
  on := rfl
  blk _ := rfl
  off nd := by
    have := Lawful.link (Y := Y)
    simp only [Ptr.add]; omega

/-- A grant's block is live from 8 bytes below the grant on (`Live.bumps_grant`, a `Live` provider; the
grant is the one that a token of the state names). -/
@[fsym_provider] theorem live_grant [Y.Lawful] {t : STag} {nd : ChildNode} {ns : List ChildNode} {γ e ei i n A : Nat}
    {p : Ptr} {q φ : Frac} {K : BlockKind} {b : BlockId} {P : FAssn} (_ : Within (gfrag γ e i (p, n, q, A, K, φ)) P)
    (hw : Within (bumps (Y.lay CI) t (nd :: ns) γ e ei) P) (hs : (Y.lay CI).Starts (nd :: ns) p)
    (hn : Within (up (regionIn (nd.N.add Y.link) nd.A nd.S nd.K 8 (Enc.encode (ns.head?.map ChildNode.N)))) P)
    (hb : p.block = some b) : Live b (p.off.toNat - 8) 0 P :=
  Live.bumps_grant hs hw hn hb

/-- **A list of whole nodes** from the pointer `x`: each with its header, its link to the next node, its
buffer, the child's token, its block's share and its claim. -/
def Chain : List ChildNode → Option Ptr → FAssn
  | [], none => FAssn.emp
  | nd :: ns, some N =>
    FAssn.ex fun i : BitVec 64 => FAssn.ex fun nxt : Option Ptr => FAssn.ex fun buf : Array Byte =>
      ⟪nd.N = N ∧ nd.Facts Y ∧ buf.size = nd.sz - Y.hdr⟫ ⋆
        ((Y.words nd.N nd.sz i ⋆ (up (regionIn (nd.N.add Y.link) nd.A nd.S nd.K 8 (Enc.encode nxt)) ⋆
          (CI.ntok nd.N nd.sz Y.lg nd.A nd.S nd.K nd.q ⋆ pshare nd.N nd.q (nd.N.off.toNat + nd.sz) CI.tag))) ⋆
          (up (regionIn (nd.N.add Y.hdr) nd.A nd.S nd.K 1 buf) ⋆
            (pclaim nd.N nd.N.off.toNat (nd.N.off.toNat + nd.sz) CI.tag ⋆ Chain ns nxt)))
  | _, _ => ⟪False⟫

/-- The used nodes `ns` from the pointer `x` at epoch `e` of the ledger `γ`: the head's own words, its
link and the family's state at its index. -/
def UsedL (γ e : Nat) : List ChildNode → Option Ptr → FAssn
  | [], none => bumps (Y.lay CI) CI.tag [] γ e 0
  | nd :: ns, some N =>
    FAssn.ex fun i : BitVec 64 => ⟪nd.N = N ∧ nd.Facts Y⟫ ⋆
      (Y.own1 CI nd i ⋆ (up (regionIn (nd.N.add Y.link) nd.A nd.S nd.K 8 (Enc.encode (ns.head?.map ChildNode.N))) ⋆
        bumps (Y.lay CI) CI.tag (nd :: ns) γ e i.toNat))
  | _, _ => ⟪False⟫

/-- **The capacity of a list**: the sum of its nodes' buffer sizes. -/
def cap (ns : List ChildNode) : Nat := (ns.map fun nd => nd.sz - Y.hdr).sum

@[simp, fsym_arith] theorem cap_nil : Y.cap [] = 0 := rfl

@[simp, fsym_arith] theorem cap_cons (nd : ChildNode) (ns : List ChildNode) :
    Y.cap (nd :: ns) = (nd.sz - Y.hdr) + Y.cap ns := rfl

/-- **The used nodes** of capacity `c` from the pointer `x` (`UsedL`, `used_eq`), by cases of the pointer,
which is what an entry reads. -/
def Used (γ e c : Nat) : Option Ptr → FAssn
  | none => ⟪c = 0⟫ ⋆ bumps (Y.lay CI) CI.tag [] γ e 0
  | some N =>
    FAssn.ex fun nd : ChildNode => FAssn.ex fun ns : List ChildNode => FAssn.ex fun i : BitVec 64 =>
      ⟪nd.N = N ∧ nd.Facts Y ∧ Y.cap (nd :: ns) = c⟫ ⋆
        (Y.own1 CI nd i ⋆ (up (regionIn (nd.N.add Y.link) nd.A nd.S nd.K 8 (Enc.encode (ns.head?.map ChildNode.N))) ⋆
          bumps (Y.lay CI) CI.tag (nd :: ns) γ e i.toNat))

/-- A list of whole nodes of capacity `c`. -/
def ChainC (x : Option Ptr) (c : Nat) : FAssn :=
  FAssn.ex fun ns => ⟪Y.cap ns = c⟫ ⋆ Y.Chain CI ns x

/-- **A whole node** at `N` of `sz` bytes whose index word holds `i` and which `nxt` follows: its header, its
buffer, and the child's token and share of it. -/
def Whole (sz : Nat) (i : BitVec 64) (nxt : Option Ptr) (N : Ptr) : FAssn :=
  FAssn.ex fun A : Nat => FAssn.ex fun S : Nat => FAssn.ex fun K : BlockKind =>
    FAssn.ex fun q : Frac => FAssn.ex fun buf : Array Byte =>
    ⟪0 ≤ N.off ∧ (A + N.off.toNat) % 2 ^ Y.lg = 0 ∧ Y.hdr ≤ sz ∧ sz % Y.unit = 0 ∧
        N.off.toNat + sz ≤ 2 ^ 63 ∧ buf.size = sz - Y.hdr⟫ ⋆
      ((Y.words N sz i ⋆ (up (regionIn (N.add Y.link) A S K 8 (Enc.encode nxt)) ⋆
        (CI.ntok N sz Y.lg A S K q ⋆ pshare N q (N.off.toNat + sz) CI.tag))) ⋆
        (up (regionIn (N.add Y.hdr) A S K 1 buf) ⋆ pclaim N N.off.toNat (N.off.toNat + sz) CI.tag))

/-- **At most one whole node** with an empty index and no next node, of `sz` bytes (its header's when
there is none): what an owner that keeps capacity keeps of a list. -/
def Kept (sz : Nat) : Option Ptr → FAssn
  | none => ⟪sz = Y.hdr⟫
  | some N => Y.Whole CI sz 0 none N

end NodeLayout

/-! ## The allocator's state -/

section State

variable (Y : NodeLayout) (CI : ChildAlloc) (S : Option Ptr → Option Ptr → FAssn)

/-- The state at epoch `e` of the ledger `γ`, whose used nodes are `ns` and whose free list has
capacity `cf` (`nodeOwnC_eq`). -/
def nodeOwnL (γ e : Nat) (ns : List ChildNode) (cf : Nat) : FAssn :=
  FAssn.ex fun u : Option Ptr => FAssn.ex fun f : Option Ptr =>
    S u f ⋆ ((CI.cown ⋆ vtR CI.vtp CI.fns.toList) ⋆ (Y.UsedL CI γ e ns u ⋆ Y.ChainC CI f cf))

/-- **The state at epoch `e`** of the ledger `γ`, whose used list has capacity `cu` and whose free list
`cf`: the struct's own memory `S`, the child, the used nodes with the ledger, the free nodes. -/
def nodeOwnC (γ e cu cf : Nat) : FAssn :=
  FAssn.ex fun u : Option Ptr => FAssn.ex fun f : Option Ptr =>
    S u f ⋆ ((CI.cown ⋆ vtR CI.vtp CI.fns.toList) ⋆ (Y.Used CI γ e cu u ⋆ Y.ChainC CI f cf))

/-- The state at epoch `e` of the ledger `γ`. -/
def nodeOwn (γ e : Nat) : FAssn := FAssn.ex fun cu => FAssn.ex fun cf => nodeOwnC Y CI S γ e cu cf

/-- **Released**: both lists are whole nodes, the ledger is at epoch `e + 1` with no grant and its
whole token. -/
def nodeReleasedC (γ e cu cf : Nat) : FAssn :=
  FAssn.ex fun u : Option Ptr => FAssn.ex fun f : Option Ptr =>
    S u f ⋆ ((noGrants CI.tag γ (e + 1) ⋆ epTok γ (e + 1) Frac.one) ⋆ ((CI.cown ⋆ vtR CI.vtp CI.fns.toList) ⋆ (Y.ChainC CI u cu ⋆ Y.ChainC CI f cf)))

end State

/-! ## Lemmas on lists of nodes -/

section Lemmas

variable {Y : NodeLayout} {CI : ChildAlloc} {S : Option Ptr → Option Ptr → FAssn} {γ e : Nat}

theorem used_eq {c : Nat} {x : Option Ptr} :
    Y.Used CI γ e c x = FAssn.ex fun ns => ⟪Y.cap ns = c⟫ ⋆ Y.UsedL CI γ e ns x := by
  funext r
  refine propext ⟨fun h => ?_, fun ⟨ns, h⟩ => ?_⟩
  · cases x with
    | none =>
      have h := sep_lift.mp h
      exact ⟨[], sep_lift.mpr ⟨h.1.symm, h.2⟩⟩
    | some N =>
      obtain ⟨nd, ns, i, h⟩ := h
      obtain ⟨⟨h1, h2, h3⟩, h⟩ := sep_lift.mp h
      exact ⟨nd :: ns, sep_lift.mpr ⟨h3, i, sep_lift.mpr ⟨⟨h1, h2⟩, h⟩⟩⟩
  · obtain ⟨hc, h⟩ := sep_lift.mp h
    cases ns with
    | nil => cases x with
      | none => exact sep_lift.mpr ⟨hc.symm, h⟩
      | some N => exact h.1.elim
    | cons nd ns => cases x with
      | none => exact h.1.elim
      | some N =>
        obtain ⟨i, h⟩ := h
        obtain ⟨⟨h1, h2⟩, h⟩ := sep_lift.mp h
        exact ⟨nd, ns, i, sep_lift.mpr ⟨⟨h1, h2, hc⟩, h⟩⟩

theorem nodeOwnC_eq {cu cf : Nat} : nodeOwnC Y CI S γ e cu cf =
    FAssn.ex fun ns => ⟪Y.cap ns = cu⟫ ⋆ nodeOwnL Y CI S γ e ns cf := by
  funext r
  refine propext ⟨fun ⟨u, f, h⟩ => ?_, fun ⟨ns, h⟩ => ?_⟩
  · have h := of_eq (Q := Y.Used CI γ e cu u ⋆ (S u f ⋆ ((CI.cown ⋆ vtR CI.vtp CI.fns.toList) ⋆ Y.ChainC CI f cf)))
      (by ac_rfl) h
    rw [used_eq] at h
    obtain ⟨ns, h⟩ := sep_ex.mp h
    obtain ⟨hc, h⟩ := sep_lift.mp (sep_assoc h)
    exact ⟨ns, sep_lift.mpr ⟨hc, u, f, of_eq (by ac_rfl) h⟩⟩
  · obtain ⟨hc, u, f, h⟩ := sep_lift.mp h
    refine ⟨u, f, ?_⟩
    have h := of_eq (Q := Y.UsedL CI γ e ns u ⋆ (S u f ⋆ ((CI.cown ⋆ vtR CI.vtp CI.fns.toList) ⋆ Y.ChainC CI f cf)))
      (by ac_rfl) h
    have h := sep_mono_left (Q := Y.Used CI γ e cu u) (fun _ x => by
      rw [used_eq]; exact ⟨ns, sep_lift.mpr ⟨hc, x⟩⟩) h
    exact of_eq (by ac_rfl) h

/-- The used nodes as the family's state next to the head's memory. -/
theorem used_elim : ∀ {ns : List ChildNode} {x : Option Ptr} {r : Res}, Y.UsedL CI γ e ns x r →
    (FAssn.ex fun i => ⟪x = ns.head?.map ChildNode.N⟫ ⋆
      ((Y.lay CI).headMem ns ⋆ bumps (Y.lay CI) CI.tag ns γ e i)) r
  | [], none, _, h => ⟨0, sep_lift.mpr ⟨rfl, by
      simp only [BumpLayout.headMem, Zig.emp_sep_eq]; exact h⟩⟩
  | nd :: ns, some N, _, ⟨i, h⟩ => by
    obtain ⟨⟨hN, hf⟩, h'⟩ := sep_lift.mp h
    refine ⟨i.toNat, sep_lift.mpr ⟨by simp [hN], sep_mono_left (fun _ x => ?_) (sep_assoc' h')⟩⟩
    exact sep_mono_left (fun _ x => ⟨i, sep_lift.mpr ⟨hf, x⟩⟩) x
  | [], some _, _, h => h.1.elim
  | _ :: _, none, _, h => h.1.elim

/-- Where a node's buffer starts and ends, and the node's claim as its header's and its buffer's. -/
theorem ChildNode.Facts.ends {nd : ChildNode} (hf : nd.Facts Y) :
    (nd.N.add Y.hdr).off.toNat = nd.N.off.toNat + Y.hdr ∧ ((Y.lay CI).buf nd).fin = nd.N.off.toNat + nd.sz ∧
      pclaim nd.N nd.N.off.toNat (nd.N.off.toNat + nd.sz) CI.tag =
        (pclaim nd.N nd.N.off.toNat (nd.N.off.toNat + Y.hdr) CI.tag ⋆
          pclaim (nd.N.add Y.hdr) (nd.N.off.toNat + Y.hdr) (nd.N.off.toNat + nd.sz) CI.tag) := by
  have h0 := hf.off0
  have h1 := hf.hdr
  have e1 : (nd.N.add Y.hdr).off.toNat = nd.N.off.toNat + Y.hdr := by simp only [Ptr.add]; omega
  refine ⟨e1, by simp only [BumpBuf.fin, e1]; omega, ?_⟩
  rw [pclaim_rebase (p := nd.N.add Y.hdr) (p' := nd.N) rfl, pclaim_split (by omega) (by omega)]

/-- One node's memory from the family's, folded: its header, its buffer and its claim whole. -/
theorem node_whole [Y.Lawful] {nd : ChildNode} {ns : List ChildNode} {R : FAssn} {r : Res}
    (h : (((Y.lay CI).whole CI.tag nd ⋆ (Y.lay CI).mem nd ns) ⋆ R) r) :
    (known ((Y.lay CI).buf nd).blk nd.A ⋆ (FAssn.ex fun i : BitVec 64 => FAssn.ex fun buf : Array Byte =>
      ⟪nd.Facts Y ∧ buf.size = nd.sz - Y.hdr⟫ ⋆
        ((Y.words nd.N nd.sz i ⋆ (up (regionIn (nd.N.add Y.link) nd.A nd.S nd.K 8
            (Enc.encode (ns.head?.map ChildNode.N))) ⋆
          (CI.ntok nd.N nd.sz Y.lg nd.A nd.S nd.K nd.q ⋆ pshare nd.N nd.q (nd.N.off.toNat + nd.sz) CI.tag))) ⋆
          (up (regionIn (nd.N.add Y.hdr) nd.A nd.S nd.K 1 buf) ⋆
            (pclaim nd.N nd.N.off.toNat (nd.N.off.toNat + nd.sz) CI.tag ⋆ R))))) r := by
  have h := of_eq (Q := (Y.lay CI).hdr nd ⋆ ((FAssn.ex fun bs : Array Byte => ⟪bs.size = nd.sz - Y.hdr⟫ ⋆
      up (regionIn (nd.N.add Y.hdr) nd.A nd.S nd.K 1 bs)) ⋆ (known ((Y.lay CI).buf nd).blk nd.A ⋆
        ((Y.lay CI).linkAt nd ns ⋆ (pclaim (nd.N.add Y.hdr) (nd.N.add Y.hdr).off.toNat ((Y.lay CI).buf nd).fin CI.tag ⋆
          (pshare (nd.N.add Y.hdr) nd.q ((Y.lay CI).buf nd).fin CI.tag ⋆ R)))))) (by
    simp only [BumpLayout.whole, BumpLayout.mem, ite_true]
    simp only [NodeLayout.lay]; ac_rfl) h
  obtain ⟨i, h⟩ := sep_ex.mp h
  obtain ⟨hf, h⟩ := sep_lift.mp (sep_assoc h)
  obtain ⟨buf, h⟩ := sep_ex.mp (of_eq (sep_left_comm_eq _ _ _) h)
  obtain ⟨hs, h⟩ := sep_lift.mp (of_eq (Q := ⟪buf.size = nd.sz - Y.hdr⟫ ⋆ (Y.own1 CI nd i ⋆
    (up (regionIn (nd.N.add Y.hdr) nd.A nd.S nd.K 1 buf) ⋆ (known ((Y.lay CI).buf nd).blk nd.A ⋆
        ((Y.lay CI).linkAt nd ns ⋆ (pclaim (nd.N.add Y.hdr) (nd.N.add Y.hdr).off.toNat ((Y.lay CI).buf nd).fin CI.tag ⋆
          (pshare (nd.N.add Y.hdr) nd.q ((Y.lay CI).buf nd).fin CI.tag ⋆ R))))))) (by ac_rfl) h)
  obtain ⟨e1, e2, e4⟩ := hf.ends (CI := CI)
  have e3 : pshare (nd.N.add Y.hdr) nd.q (nd.N.off.toNat + nd.sz) CI.tag =
      pshare nd.N nd.q (nd.N.off.toNat + nd.sz) CI.tag := by simp only [pshare, Ptr.add]
  rw [e1, e2, e3] at h
  refine sep_mono_right (fun _ x => ⟨i, buf, sep_lift.mpr ⟨⟨hf, hs⟩, x⟩⟩) (of_eq ?_ h)
  rw [e4]
  simp only [NodeLayout.own1, BumpLayout.linkAt]
  ac_rfl

/-- **The family's whole regions are the list of whole nodes.** -/
theorem wholes_chain [hY : Y.Lawful] {R : FAssn} : ∀ ns : List ChildNode,
    EUpd ((Y.lay CI).wholes CI.tag ns ⋆ R) (Y.Chain CI ns (ns.head?.map ChildNode.N) ⋆ R)
  | [] => EUpd.of_imp fun _ h => h
  | nd :: ns => by
    refine EUpd.trans (EUpd.of_imp fun _ h => node_whole (R := (Y.lay CI).wholes CI.tag ns ⋆ R) (sep_assoc h)) ?_
    refine EUpd.trans Auto.known_drop (EUpd.exAll fun i => EUpd.exAll fun buf => EUpd.lift fun ⟨hf, hs⟩ => ?_)
    refine EUpd.trans (EUpd.of_ac (Q := (Y.lay CI).wholes CI.tag ns ⋆ (((Y.words nd.N nd.sz i ⋆
        (up (regionIn (nd.N.add Y.link) nd.A nd.S nd.K 8 (Enc.encode (ns.head?.map ChildNode.N))) ⋆
          (CI.ntok nd.N nd.sz Y.lg nd.A nd.S nd.K nd.q ⋆ pshare nd.N nd.q (nd.N.off.toNat + nd.sz) CI.tag))) ⋆
          (up (regionIn (nd.N.add Y.hdr) nd.A nd.S nd.K 1 buf) ⋆
            pclaim nd.N nd.N.off.toNat (nd.N.off.toNat + nd.sz) CI.tag)) ⋆ R)) (by ac_rfl)) ?_
    refine EUpd.trans (wholes_chain ns) (EUpd.of_imp fun _ h => ?_)
    exact sep_mono_left (fun _ x => ⟨i, ns.head?.map ChildNode.N, buf, sep_lift.mpr ⟨⟨rfl, hf, hs⟩, x⟩⟩)
      (of_eq (by ac_rfl) h)

/-- **Release of the used nodes**: with the whole epoch token every node is whole again and the ledger
is at the next epoch with no grant. `P` witnesses the child's tag as active. -/
theorem used_release [hY : Y.Lawful] {ns : List ChildNode} {x : Option Ptr} {P : FAssn}
    (hact : ∀ r, P r → Act r.gh.ls CI.tag) :
    EUpd ((Y.UsedL CI γ e ns x ⋆ epTok γ e Frac.one) ⋆ P)
      ((noGrants CI.tag γ (e + 1) ⋆ epTok γ (e + 1) Frac.one) ⋆ (Y.Chain CI ns x ⋆ P)) := by
  refine EUpd.trans (EUpd.of_imp (P' := FAssn.ex fun i => ⟪x = ns.head?.map ChildNode.N⟫ ⋆
    ((bumps (Y.lay CI) CI.tag ns γ e i ⋆ epTok γ e Frac.one) ⋆ ((Y.lay CI).headMem ns ⋆ P))) fun _ h => ?_)
    (EUpd.exAll fun i => EUpd.lift fun hx => ?_)
  · obtain ⟨i, h⟩ := sep_ex.mp (sep_mono_left (fun _ => used_elim) (sep_assoc h))
    exact ⟨i, of_eq (by ac_rfl) h⟩
  subst hx
  refine EUpd.trans (bumps_release fun _ => hact) (EUpd.exAll fun jh => EUpd.lift fun _ => ?_)
  refine EUpd.trans (EUpd.of_ac (Q := (Y.lay CI).wholes CI.tag ns ⋆ (((gauthP γ (e + 1) GMap.empty CI.tag ⋆
    LedgerRcpts γ (e + 1) GMap.empty) ⋆ (JunkAt jh ⋆ epTok γ (e + 1) Frac.one)) ⋆ P)) (by ac_rfl))
    (EUpd.trans (wholes_chain ns) (EUpd.of_imp fun _ h => ?_))
  exact of_eq (by simp only [noGrants]; ac_rfl) (sep_mono_left (Q := Junk) (fun _ h => JunkAt.junk h) (of_eq (Q := JunkAt jh ⋆
    (Y.Chain CI ns (ns.head?.map ChildNode.N) ⋆ (((gauthP γ (e + 1) GMap.empty CI.tag ⋆
      LedgerRcpts γ (e + 1) GMap.empty) ⋆ epTok γ (e + 1) Frac.one) ⋆ P))) (by ac_rfl) h))

/-- **An empty ledger starts over what was kept of the used nodes** (`bumps_nil`, `bumps_push`): one
whole node with an empty index, or none. `P` witnesses the child's tag as active. -/
theorem used_keep [hY : Y.Lawful] {sz : Nat} {x : Option Ptr} {P : FAssn} (hact : ∀ r, P r → Act r.gh.ls CI.tag) :
    EUpd (Y.Kept CI sz x ⋆ (noGrants CI.tag γ e ⋆ P))
      ((FAssn.ex fun ns => ⟪Y.cap ns = sz - Y.hdr⟫ ⋆ Y.UsedL CI γ e ns x) ⋆ P) := by
  cases x with
  | none =>
    refine EUpd.lift fun hs => ?_
    refine EUpd.trans (EUpd.frame (bumps_restart (L := Y.lay CI))) (EUpd.of_imp fun _ h => ?_)
    exact sep_mono_left (fun _ x => ⟨[], sep_lift.mpr ⟨by simp [hs], x⟩⟩) h
  | some N =>
    refine EUpd.ex fun A => EUpd.ex fun Sz => EUpd.ex fun K => EUpd.ex fun q => EUpd.ex fun buf =>
      EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h) (EUpd.lift fun ⟨h0, hal, h1, hu, hsm, hb⟩ => ?_)
    let nd : ChildNode := ⟨N, A, Sz, K, sz, q⟩
    have hf : nd.Facts Y := ⟨h0, hal, h1, hu, hsm⟩
    change EUpd (((Y.words nd.N nd.sz 0 ⋆ (up (regionIn (nd.N.add Y.link) nd.A nd.S nd.K 8
        (Enc.encode (none : Option Ptr))) ⋆ (CI.ntok nd.N nd.sz Y.lg nd.A nd.S nd.K nd.q ⋆
          pshare nd.N nd.q (nd.N.off.toNat + nd.sz) CI.tag))) ⋆
        (up (regionIn (nd.N.add Y.hdr) nd.A nd.S nd.K 1 buf) ⋆
          pclaim nd.N nd.N.off.toNat (nd.N.off.toNat + nd.sz) CI.tag)) ⋆
      (noGrants CI.tag γ e ⋆ P))
      ((FAssn.ex fun ns => ⟪Y.cap ns = nd.sz - Y.hdr⟫ ⋆ Y.UsedL CI γ e ns (some nd.N)) ⋆ P)
    have hb : buf.size = nd.sz - Y.hdr := hb
    clear_value nd
    clear h0 hal h1 hu hsm
    have h0 := hf.off0
    have h1 := hf.hdr
    have hl := hY.link
    have hl0 := hY.link0
    have e8 : (Enc.encode (none : Option Ptr)).size = 8 := LawfulEnc.size_encode _
    obtain ⟨e1, e2, e4⟩ := hf.ends (CI := CI)
    have e3 : pshare nd.N nd.q (nd.N.off.toNat + nd.sz) CI.tag =
        pshare (nd.N.add Y.hdr) nd.q (nd.N.off.toNat + nd.sz) CI.tag := by simp only [pshare, Ptr.add]
    let LK := up (regionIn (nd.N.add Y.link) nd.A nd.S nd.K 8 (Enc.encode (none : Option Ptr)))
    let F := (Y.own1 CI nd 0 ⋆ (up (regionIn (nd.N.add Y.hdr) nd.A nd.S nd.K 1 buf) ⋆
      (pclaim (nd.N.add Y.hdr) (nd.N.off.toNat + Y.hdr) (nd.N.off.toNat + nd.sz) CI.tag ⋆
        noGrants CI.tag γ e)))
    refine EUpd.trans (EUpd.of_ac (Q := LK ⋆ (pshare nd.N nd.q (nd.N.off.toNat + nd.sz) CI.tag ⋆ (P ⋆ F)))
      (by rw [e4]; simp only [LK, F, NodeLayout.own1]; ac_rfl)) ?_
    refine EUpd.withFact (φ := ∃ b, nd.N.block = some b ∧ nd.K ≠ .constGlobal ∧ 0 < nd.q.val ∧
      nd.A + (nd.N.off.toNat + nd.sz) < 2 ^ 64) (fun m r rF hh h hsq => ?_) fun ⟨b, hbk, hK, hq, hA⟩ => ?_
    · obtain ⟨r₁, r₂, -, rfl, h2, ⟨r₃, r₄, -, rfl, h3, ⟨r₅, r₆, -, rfl, h5, h6⟩⟩⟩ := id h
      obtain ⟨b, hbk⟩ : ∃ b, nd.N.block = some b := by obtain ⟨-, -, b, hb, -⟩ := h2.1; exact ⟨b, hb⟩
      obtain ⟨blk, hm, hl', hk, -⟩ := hh.pshareW (Within.sepR (Within.sepL (Within.refl _))) h hbk
        ((((hact r₅ h5).mono (Ghost.ls_add _ _)).mono (Ghost.ls_add' _ _)).mono (Ghost.ls_add' _ _))
      obtain ⟨blk', hm', -, -, -, ha, -⟩ := ((Owns.region (p := nd.N.add Y.link) (A := nd.A) (S := nd.S) (K := nd.K)
        (a := 8) (bs := Enc.encode (none : Option Ptr)) (b := b) (i := 0) hbk (by omega)).within
          (Within.sepL (Within.refl _))).block hh h
      rw [hm] at hm'; cases hm'
      have := hsq.2.2.2 b blk hm hl'
      exact ⟨b, hbk, h2.1.2.1, ((pshare_iff hbk).mp h3).1, by omega⟩
    have hbf : ((Y.lay CI).buf nd).blk = b := by simp only [BumpBuf.blk, Ptr.add, hbk, Option.getD_some]
    refine EUpd.trans (known_of_owns ((Owns.region (p := nd.N.add Y.link) (A := nd.A) (S := nd.S) (K := nd.K)
      (a := 8) (bs := Enc.encode (none : Option Ptr)) (b := b) (i := 0) hbk (by omega)).within
        (Within.sepL (Within.refl _)))) ?_
    refine EUpd.trans (EUpd.of_ac (Q := noGrants CI.tag γ e ⋆
      (LK ⋆ (up (regionIn (nd.N.add Y.hdr) nd.A nd.S nd.K 1 buf) ⋆ (known b nd.A ⋆ (pshare nd.N nd.q
        (nd.N.off.toNat + nd.sz) CI.tag ⋆ (pclaim (nd.N.add Y.hdr) (nd.N.off.toNat + Y.hdr) (nd.N.off.toNat + nd.sz) CI.tag ⋆
          (Y.own1 CI nd 0 ⋆ P))))))) (by simp only [F]; ac_rfl)) ?_
    refine EUpd.trans (EUpd.frame (bumps_restart (L := Y.lay CI))) ?_
    refine EUpd.trans (EUpd.of_imp (P' := (bumps (Y.lay CI) CI.tag [] γ e 0 ⋆ ((Y.lay CI).headMem [] ⋆
      ((Y.lay CI).whole CI.tag nd ⋆ (Y.lay CI).linkAt nd []))) ⋆ (Y.own1 CI nd 0 ⋆ P)) fun _ h => ?_) ?_
    · have h := sep_mono_left (Q := FAssn.ex fun bs : Array Byte => ⟪bs.size = nd.sz - Y.hdr⟫ ⋆
          up (regionIn (nd.N.add Y.hdr) nd.A nd.S nd.K 1 bs)) (fun _ x => ⟨buf, sep_lift.mpr ⟨hb, x⟩⟩)
        (of_eq (Q := up (regionIn (nd.N.add Y.hdr) nd.A nd.S nd.K 1 buf) ⋆ (bumps (Y.lay CI) CI.tag [] γ e 0 ⋆ (LK ⋆
          (known b nd.A ⋆ (pshare nd.N nd.q (nd.N.off.toNat + nd.sz) CI.tag ⋆
            (pclaim (nd.N.add Y.hdr) (nd.N.off.toNat + Y.hdr) (nd.N.off.toNat + nd.sz) CI.tag ⋆
              (Y.own1 CI nd 0 ⋆ P))))))) (by ac_rfl) h)
      refine of_eq ?_ h
      simp only [BumpLayout.whole, BumpLayout.headMem, Zig.emp_sep_eq, BumpLayout.linkAt, hbf, e2, LK]
      rw [e3, ← e1]
      simp only [NodeLayout.lay, List.head?_nil, Option.map_none]
      ac_rfl
    refine EUpd.trans (EUpd.frame (bumps_push (v := nd) ⟨by rw [hbf]; exact hbk, by simp only [Ptr.add]; omega,
      by rw [e2]; exact hA, hK⟩ hq)) (EUpd.of_imp fun _ h => ?_)
    exact sep_mono_left (fun _ x => ⟨[nd], sep_lift.mpr ⟨by simp, 0, sep_lift.mpr ⟨⟨rfl, hf⟩, x⟩⟩⟩)
      (of_eq (Q := (Y.own1 CI nd 0 ⋆ ((Y.lay CI).linkAt nd [] ⋆ bumps (Y.lay CI) CI.tag [nd] γ e 0)) ⋆ P) (by ac_rfl) h)

/-- Every node of a list of whole nodes has its facts. -/
theorem chain_facts : ∀ {ns : List ChildNode} {x : Option Ptr} {r : Res}, Y.Chain CI ns x r → ∀ nd ∈ ns, nd.Facts Y
  | [], _, _, _ => fun _ h => absurd h List.not_mem_nil
  | _ :: _, none, _, h => h.1.elim
  | nd :: ns, some N, r, ⟨i, nxt, buf, h⟩ => fun nd' hm => by
    obtain ⟨⟨-, hf, -⟩, h⟩ := sep_lift.mp h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hf
    · obtain ⟨_, r₂, -, -, -, ⟨_, r₃, -, -, -, ⟨_, r₄, -, -, -, h⟩⟩⟩ := h
      exact chain_facts h nd' hm

/-- Every used node has its facts. -/
theorem used_facts {ns : List ChildNode} {x : Option Ptr} {r : Res} (h : Y.UsedL CI γ e ns x r) : ∀ nd ∈ ns, nd.Facts Y := by
  have hs : ∀ {vs : List ChildNode} {r : Res}, (Y.lay CI).sealed γ e vs r → ∀ nd ∈ vs, nd.Facts Y := fun {vs} => by
    induction vs with
    | nil => exact fun _ _ h => absurd h List.not_mem_nil
    | cons v vs ih =>
      intro r h nd hm
      obtain ⟨r₁, r₂, -, -, ⟨_, _, -, -, -, ⟨_, _, -, -, -, ⟨_, _, -, -, ⟨i, h1⟩, -⟩⟩⟩, h2⟩ := h
      rcases List.mem_cons.mp hm with rfl | hm
      · exact (sep_lift.mp h1).1
      · exact ih h2 nd hm
  obtain ⟨i, h⟩ := used_elim h
  obtain ⟨r₁, r₂, -, -, h1, ⟨w, h2⟩⟩ := (sep_lift.mp h).2
  obtain ⟨-, ⟨_, _, -, -, -, ⟨_, _, -, -, -, ⟨r₃, _, -, -, h3, -⟩⟩⟩⟩ := sep_lift.mp h2
  cases ns with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons v vs =>
    intro nd hm
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨_, _, -, -, ⟨i, h1⟩, -⟩ := h1; exact (sep_lift.mp h1).1
    · exact hs h3 nd hm

/-- **A list's capacity is a multiple of the unit**: every node's size and the header's are. -/
theorem cap_unit [hY : Y.Lawful] : ∀ {ns : List ChildNode}, (∀ nd ∈ ns, nd.Facts Y) → Y.cap ns % Y.unit = 0
  | [], _ => by simp
  | nd :: ns, h => by
    have h1 := (h nd (List.mem_cons_self ..)).unit
    have h2 := hY.hdr
    have h3 := cap_unit fun u hu => h u (List.mem_cons_of_mem _ hu)
    rw [NodeLayout.cap_cons]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2))
      (Nat.dvd_of_mod_eq_zero h3))

theorem locRange_append (b lo n k : Nat) : locRange b lo n ++ locRange b (lo + n) k = locRange b lo (n + k) := by
  simp only [locRange, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, Nat.add_assoc]

/-- Two lock-free words own the 16 bytes of a header before the link (`NodeLayout.Lawful.words`). -/
theorem ownsList_words2 {N : Ptr} {b : BlockId} {v w : BitVec 64} (hb : N.block = some b) :
    OwnsList (locRange b N.off.toNat 16) (wpts N v ⋆ wpts (N.add 8) w) := fun r h => by
  obtain ⟨_, _, -, -, h1, -⟩ := id h
  have h0 := (facts_wpts _ h1).2
  refine (OwnsList.of_eq ((OwnsList.wpts hb).sep (OwnsList.wpts (p := N.add 8) hb)) ?_) r h
  rw [show (N.add 8).off.toNat = N.off.toNat + 8 by simp only [Ptr.add]; omega, locRange_append]

/-- The bytes of a node. -/
def ChildNode.locs (nd : ChildNode) : List Loc := locRange (nd.N.block.getD 0) nd.N.off.toNat nd.sz

/-- **A list of whole nodes owns every byte of its nodes.** -/
theorem chain_ownsList [hY : Y.Lawful] (CI : ChildAlloc) :
    ∀ (ns : List ChildNode) (x : Option Ptr), OwnsList (ns.flatMap ChildNode.locs) (Y.Chain CI ns x)
  | [], none => OwnsList.nil
  | [], some _ => fun _ h => h.1.elim
  | _ :: _, none => fun _ h => h.1.elim
  | nd :: ns, some N => fun r h => by
    obtain ⟨i, nxt, buf, h⟩ := h
    obtain ⟨⟨-, hf, hbuf⟩, h⟩ := sep_lift.mp h
    obtain ⟨b, hb⟩ : ∃ b, nd.N.block = some b := by
      obtain ⟨_, _, -, -, ⟨_, _, -, -, -, ⟨_, _, -, -, ⟨⟨-, -, b, hb, -⟩, -⟩, -⟩⟩, -⟩ := h
      exact ⟨b, hb⟩
    have h0 := hf.off0
    have hsz := hf.hdr
    have hl := hY.link
    have hl0 := hY.link0
    have el : (nd.N.add Y.link).off.toNat = nd.N.off.toNat + Y.link.toNat := by simp only [Ptr.add]; omega
    have eh : (nd.N.add Y.hdr).off.toNat = nd.N.off.toNat + (Y.link.toNat + 8) := by simp only [Ptr.add]; omega
    have e8 : (Enc.encode nxt).size = 8 := LawfulEnc.size_encode _
    refine (OwnsList.of_eq (((hY.words hb).sep ((OwnsList.region (p := nd.N.add Y.link) hb).sep OwnsList.nil)).sep
      ((OwnsList.region (p := nd.N.add Y.hdr) hb).sep (OwnsList.nil.sep (chain_ownsList CI ns nxt)))) ?_) r h
    simp only [el, eh, e8, hbuf, List.append_nil, List.nil_append, ← List.append_assoc, List.flatMap_cons]
    rw [locRange_append, locRange_append]
    simp only [ChildNode.locs, hb, Option.getD_some]
    congr 2; omega

/-- **The sizes of a list's nodes sum to at most `2 ^ 63`.** -/
theorem chain_sizes_le [Y.Lawful] {ns : List ChildNode} {x : Option Ptr} {m : Mem} {r rF : Res}
    (hh : Holds m r rF) (hp : Y.Chain CI ns x r) (hs : m.FSeq) : (ns.map ChildNode.sz).sum ≤ 2 ^ 63 := by
  have := (chain_ownsList CI ns x).length_le hh hp hs
  simpa [ChildNode.locs, locRange, List.length_flatMap] using this

/-- **The capacity of a list of whole nodes and a header fit in `2 ^ 63`** (`chain_sizes_le`), if a
header does. -/
theorem chain_cap_le [Y.Lawful] (hh : Y.hdr ≤ 2 ^ 63) {ns : List ChildNode} {x : Option Ptr} :
    MemFacts (Y.Chain CI ns x) (Y.cap ns + Y.hdr ≤ 2 ^ 63) := fun _ _ _ hh' hp hs => by
  have hsum := chain_sizes_le hh' hp hs
  have hf := chain_facts hp
  clear hp hh'
  have : ∀ {ns : List ChildNode}, (∀ nd ∈ ns, nd.Facts Y) → Y.cap ns ≤ (ns.map ChildNode.sz).sum := fun {ns} h => by
    induction ns with
    | nil => simp
    | cons nd ns ih =>
      have := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
      simp only [NodeLayout.cap_cons, List.map_cons, List.sum_cons]; omega
  cases ns with
  | nil => simpa using hh
  | cons nd ns =>
    have h1 := (hf nd (List.mem_cons_self ..)).hdr
    have := this fun u hu => hf u (List.mem_cons_of_mem _ hu)
    simp only [NodeLayout.cap_cons, List.map_cons, List.sum_cons] at hsum ⊢
    omega

/-- What was kept of a list is the list. -/
theorem kept_chain {sz : Nat} : ∀ {x : Option Ptr} {r : Res}, Y.Kept CI sz x r → Y.ChainC CI x (sz - Y.hdr) r
  | none, _, h => ⟨[], sep_lift.mpr ⟨by rw [h.1]; simp, h.2⟩⟩
  | some N, _, ⟨A, S, K, q, buf, h⟩ => by
    obtain ⟨⟨h0, hal, h1, hu, hsm, hb⟩, h⟩ := sep_lift.mp h
    exact ⟨[⟨N, A, S, K, sz, q⟩], sep_lift.mpr ⟨by simp, 0, none, buf, sep_lift.mpr ⟨⟨rfl, ⟨h0, hal, h1, hu, hsm⟩, hb⟩, of_eq (by
      simp only [NodeLayout.Chain, Zig.sep_emp_eq]) h⟩⟩⟩

/-- **A node joins the used list with a grant in it** (`bumps_push`, `bumps_alloc`): a node whole but for its
header's words, whose link names the old head and whose index word `i` is past the grant at `p`, becomes
the head; the grant's bytes, share and claim are the client's, for the fee `φ`. -/
@[fsym_upd] theorem node_push_alloc [hY : Y.Lawful] {c : Nat} {u : Option Ptr} {N : Ptr} {A Sz sz a : Nat} {K : BlockKind} {q φ : Frac}
    {i : BitVec 64} {buf : Array Byte} {p : Ptr} (h0 : 0 ≤ N.off) (hal : (A + N.off.toNat) % 2 ^ Y.lg = 0)
    (hsz : sz % Y.unit = 0) (hb : buf.size = sz - Y.hdr) (hpb : p.block = N.block) (hlo : N.off + Y.hdr ≤ p.off)
    (hhi : p.off.toNat < N.off.toNat + Y.hdr + i.toNat) (hcap : Y.hdr + i.toNat ≤ sz) (hpa : (A + p.off.toNat) % a = 0) :
    EUpd (Y.Used CI γ e c u ⋆ (up (regionIn (N.add Y.link) A Sz K 8 (Enc.encode u)) ⋆ (up (regionIn (N.add Y.hdr) A Sz K 1 buf) ⋆
        (pshare N q (N.off.toNat + sz) CI.tag ⋆ (pclaim N N.off.toNat (N.off.toNat + sz) CI.tag ⋆ (Y.words N sz i ⋆
          (CI.ntok N sz Y.lg A Sz K q ⋆ epFee γ e φ)))))))
      (Y.Used CI γ e (sz - Y.hdr + c) (some N) ⋆ FAssn.ex fun bs : Array Byte => FAssn.ex fun q' => FAssn.ex fun j =>
        ⟪bs.size = N.off.toNat + Y.hdr + i.toNat - p.off.toNat⟫ ⋆ (up (regionIn p A Sz K a bs) ⋆
          (gfrag γ e j (p, bs.size, q', A, K, φ) ⋆ (pshare p q' (p.off.toNat + bs.size) (some (γ, e)) ⋆
            pclaim p p.off.toNat (p.off.toNat + bs.size) (some (γ, e)))))) := by
  have hl := hY.link
  have hl0 := hY.link0
  have e8 : (Enc.encode u).size = 8 := LawfulEnc.size_encode _
  let LK := up (regionIn (N.add Y.link) A Sz K 8 (Enc.encode u))
  let BF := up (regionIn (N.add Y.hdr) A Sz K 1 buf)
  let R0 := pshare N q (N.off.toNat + sz) CI.tag ⋆ (pclaim N N.off.toNat (N.off.toNat + sz) CI.tag ⋆ (Y.words N sz i ⋆
    (CI.ntok N sz Y.lg A Sz K q ⋆ epFee γ e φ)))
  refine EUpd.trans (EUpd.of_ac (Q := BF ⋆ (LK ⋆ (Y.Used CI γ e c u ⋆ R0))) (by simp only [LK, BF, R0]; ac_rfl)) ?_
  refine EUpd.withFact (φ := (∃ b, N.block = some b) ∧ K ≠ .constGlobal ∧ A + (N.off.toNat + sz) ≤ 2 ^ 63 ∧ 0 < q.val)
    (fun m r rF hh hp hsq => ?_) fun ⟨⟨b, hbk⟩, hK, hA, hq⟩ => ?_
  · have hbd := (MemFacts.regionIn_bound (by omega)).sepL m r rF hh hp hsq
    obtain ⟨_, _, -, -, ⟨⟨-, hc, b, hb', -⟩, -⟩, ⟨_, _, -, -, -, ⟨_, _, -, -, -, ⟨_, _, -, -, hsh, -⟩⟩⟩⟩ := hp
    refine ⟨⟨b, hb'⟩, hc, ?_, ((pshare_iff hb').mp hsh).1⟩
    simp only [Ptr.add] at hbd; omega
  let nd : ChildNode := ⟨N, A, Sz, K, sz, q⟩
  have hf : nd.Facts Y := ⟨h0, hal, by simp only [nd]; omega, hsz, by simp only [nd]; omega⟩
  obtain ⟨e1, e2, e4⟩ := hf.ends (CI := CI)
  have hbf : ((Y.lay CI).buf nd).blk = b := by simp only [BumpBuf.blk, nd, Ptr.add, hbk, Option.getD_some]
  have es : pshare N q (N.off.toNat + sz) CI.tag = pshare (N.add Y.hdr) q (N.off.toNat + sz) CI.tag := by simp only [pshare, Ptr.add]
  refine EUpd.trans (known_of_owns ((Owns.region (p := N.add Y.link) (A := A) (S := Sz) (K := K) (a := 8) (bs := Enc.encode u)
    (b := b) (i := 0) hbk (by omega)).within (Within.sepR (Within.sepL (Within.refl _))))) ?_
  refine EUpd.trans (EUpd.of_imp (P' := FAssn.ex fun ns => FAssn.ex fun ei => ⟪u = ns.head?.map ChildNode.N ∧ Y.cap ns = c⟫ ⋆
    ((bumps (Y.lay CI) CI.tag ns γ e ei ⋆ ((Y.lay CI).headMem ns ⋆ ((Y.lay CI).whole CI.tag nd ⋆ LK))) ⋆
      (epFee γ e φ ⋆ Y.own1 CI nd i))) fun _ h => ?_) ?_
  · rw [used_eq] at h
    obtain ⟨ns, h⟩ := sep_exR (of_eq (Q := (known b A ⋆ (BF ⋆ (LK ⋆ R0))) ⋆ FAssn.ex fun ns => ⟪Y.cap ns = c⟫ ⋆ Y.UsedL CI γ e ns u)
      (by ac_rfl) h)
    obtain ⟨hc, h⟩ := sep_lift.mp (of_eq (sep_left_comm_eq _ _ _) h)
    obtain ⟨ei, h⟩ := sep_exR (sep_mono_right (fun _ => used_elim) h)
    obtain ⟨hu, h⟩ := sep_lift.mp (of_eq (sep_left_comm_eq _ _ _) h)
    refine ⟨ns, ei, sep_lift.mpr ⟨⟨hu, hc⟩, ?_⟩⟩
    have h := sep_mono_left (Q := FAssn.ex fun bs : Array Byte => ⟪bs.size = sz - Y.hdr⟫ ⋆ up (regionIn (N.add Y.hdr) A Sz K 1 bs))
      (fun _ x => ⟨buf, sep_lift.mpr ⟨hb, x⟩⟩) (of_eq (Q := BF ⋆ ((known b A ⋆ (LK ⋆ R0)) ⋆ ((Y.lay CI).headMem ns ⋆
        bumps (Y.lay CI) CI.tag ns γ e ei))) (by ac_rfl) h)
    refine of_eq ?_ h
    have e4 : pclaim N N.off.toNat (N.off.toNat + sz) CI.tag = (pclaim N N.off.toNat (N.off.toNat + Y.hdr) CI.tag ⋆
      pclaim (N.add Y.hdr) (N.off.toNat + Y.hdr) (N.off.toNat + sz) CI.tag) := e4
    simp only [R0, BumpLayout.whole, NodeLayout.own1, hbf, e2, es, e4]
    rw [← e1]
    simp only [NodeLayout.lay, nd]
    ac_rfl
  refine EUpd.exAll fun ns => EUpd.exAll fun ei => EUpd.lift fun ⟨hu, hc⟩ => ?_
  have hLK : LK = (Y.lay CI).linkAt nd ns := by simp only [LK, BumpLayout.linkAt, hu, nd]
  rw [hLK]
  have hv : ((Y.lay CI).buf nd).Ok := ⟨by rw [hbf]; exact hbk, by simp only [nd, Ptr.add]; omega,
    by rw [e2]; simp only [nd]; omega, hK⟩
  refine EUpd.trans (EUpd.frame (bumps_push (v := nd) hv hq)) ?_
  refine EUpd.trans (EUpd.of_ac (Q := (bumps (Y.lay CI) CI.tag (nd :: ns) γ e 0 ⋆ epFee γ e φ) ⋆ ((Y.lay CI).linkAt nd ns ⋆ Y.own1 CI nd i))
    (by ac_rfl)) (EUpd.trans (EUpd.frame (bumps_alloc (p := p) (ej := i.toNat) (a := a) hpb (by simp only [nd, Ptr.add]; omega)
      (by simp only [nd, Ptr.add]; omega) (by simp only [nd]; omega) hpa)) (EUpd.of_imp fun _ h => ?_))
  have e1 : (N.add Y.hdr).off.toNat = N.off.toNat + Y.hdr := e1
  have h := sep_mono_left (Q := Y.Used CI γ e (sz - Y.hdr + c) (some N)) (fun _ x => ⟨nd, ns, i, sep_lift.mpr
    ⟨⟨rfl, hf, by simp only [NodeLayout.cap_cons, hc, nd]⟩, x⟩⟩) (of_eq (Q := (Y.own1 CI nd i ⋆ ((Y.lay CI).linkAt nd ns ⋆
      bumps (Y.lay CI) CI.tag (nd :: ns) γ e i.toNat)) ⋆ FAssn.ex fun bs : Array Byte => FAssn.ex fun q' => FAssn.ex fun j =>
        ⟪bs.size = (N.add Y.hdr).off.toNat + i.toNat - p.off.toNat⟫ ⋆ (up (regionIn p A Sz K a bs) ⋆
          (gfrag γ e j (p, bs.size, q', A, K, φ) ⋆ (pshare p q' (p.off.toNat + bs.size) (some (γ, e)) ⋆
            pclaim p p.off.toNat (p.off.toNat + bs.size) (some (γ, e)))))) (by ac_rfl) h)
  rw [e1] at h
  exact h

/-- **The child grows the head node in place** (`bumps_grow_node`) while clients hold grants in it: the
request takes the child's token and the share that the ledger keeps of the node's block, and no bytes.
The node is told by its parts, which are the old ones on failure and have the new size and buffer on
success. The header's words are the caller's: its size word still holds the old size. -/
theorem CAllocSpec.resize_head {Tgt : Type} {vt : CVTable Tgt} (h : CAllocSpec vt CI.cctx CI.toFAllocInv) {m : Nat}
    (hfit : CI.FitsUpTo m Y.lg) (s : Slice) (n ra : BitVec 64) {nd : ChildNode} {ns : List ChildNode} {ei : Nat}
    {lk : Array Byte} (hs : s.ptr = nd.N) (hl : s.len.toNat = nd.sz) (hf : nd.Facts Y) (hlg : Y.lg < 64)
    (h0 : 0 < nd.sz) (hn : nd.sz < n.toNat) (hm : n.toNat ≤ m) (hu : n.toNat % Y.unit = 0) :
    CTriple (CI.own ⋆ (CI.ntok nd.N nd.sz Y.lg nd.A nd.S nd.K nd.q ⋆
        (up (regionIn (nd.N.add Y.link) nd.A nd.S nd.K 8 lk) ⋆ bumps (Y.lay CI) CI.tag (nd :: ns) γ e ei)))
      (vt.resize CI.cctx s Y.lg n ra)
      (fun
        | false => CI.own ⋆ (CI.ntok nd.N nd.sz Y.lg nd.A nd.S nd.K nd.q ⋆
            (up (regionIn (nd.N.add Y.link) nd.A nd.S nd.K 8 lk) ⋆ bumps (Y.lay CI) CI.tag (nd :: ns) γ e ei))
        | true => FAssn.ex fun S : Nat => FAssn.ex fun K : BlockKind => ⟪ChildNode.Facts Y ⟨nd.N, nd.A, S, K, n.toNat, nd.q⟩⟫ ⋆
            (CI.own ⋆ (CI.ntok nd.N n.toNat Y.lg nd.A S K nd.q ⋆ (up (regionIn (nd.N.add Y.link) nd.A S K 8 lk) ⋆
              bumps (Y.lay CI) CI.tag (⟨nd.N, nd.A, S, K, n.toNat, nd.q⟩ :: ns) γ e ei)))) := by
  obtain ⟨p, len⟩ := s
  dsimp only at hs hl
  subst hs
  have hh := hf.hdr
  have ho := hf.off0
  obtain ⟨e1, e2, -⟩ := hf.ends (CI := CI)
  have es : ∀ q k, pshare (nd.N.add Y.hdr) q k CI.tag = pshare nd.N q k CI.tag := fun q k => by
    simp only [pshare, Ptr.add]
  let LK := fun S K => up (regionIn (nd.N.add Y.link) nd.A S K 8 lk)
  refine CTriple.pre (P := FAssn.ex fun φ : Frac => FAssn.ex fun q : Frac => ⟪0 < φ.val ∧ q.val ≤ nd.q.val⟫ ⋆
      ((CI.own ⋆ (CI.held nd.N len.toNat Y.lg nd.A nd.S nd.K nd.q q φ ⋆
        CI.relBytes nd.N nd.A nd.S nd.K n.toNat len.toNat #[])) ⋆
        (LK nd.S nd.K ⋆ bumpsLent (Y.lay CI) CI.tag nd ns γ e ei q)))
    (CTriple.ex fun φ => CTriple.ex fun q => CTriple.lift fun ⟨hφ, hq⟩ => CTriple.eupd_post
      (CTriple.frame (h.resize ⟨nd.N, len⟩ Y.lg n ra nd.A nd.S nd.K nd.q q φ #[] hlg (by omega) (hfit.fits hm)
        (by dsimp only; omega) hq (fun hh => absurd hh (by dsimp only; omega)))) fun b => ?_) fun r hr => ?_
  · cases b with
    | false =>
      refine EUpd.of_imp fun _ x => ?_
      rw [bumps_lent]
      have x := of_eq (Q := (CI.tok nd.N nd.sz Y.lg nd.A nd.S nd.K nd.q φ) ⋆ ((pshare (nd.N.add Y.hdr) q
          ((Y.lay CI).buf nd).fin CI.tag ⋆ bumpsLent (Y.lay CI) CI.tag nd ns γ e ei q) ⋆ (CI.own ⋆ LK nd.S nd.K))) (by
        simp only [FAllocInv.rresizePost, FAllocInv.held, FAllocInv.relBytes, hl, e2, es,
          if_neg (Nat.not_lt.mpr (Nat.le_of_lt hn)), Zig.sep_emp_eq]; ac_rfl) x
      have x := sep_mono_left (Q := CI.ntok nd.N nd.sz Y.lg nd.A nd.S nd.K nd.q) (fun _ y => ⟨φ, sep_lift.mpr ⟨hφ, y⟩⟩) x
      have x := sep_mono_left (Q := FAssn.ex fun q => ⟪q.val ≤ nd.q.val⟫ ⋆ (pshare (nd.N.add Y.hdr) q
          ((Y.lay CI).buf nd).fin CI.tag ⋆ bumpsLent (Y.lay CI) CI.tag nd ns γ e ei q))
        (fun _ y => ⟨q, sep_lift.mpr ⟨hq, y⟩⟩) (of_eq (sep_left_comm_eq _ _ _) x)
      exact of_eq (by simp only [LK]; ac_rfl) x
    | true =>
      refine EUpd.trans (EUpd.of_imp (P' := FAssn.ex fun S' : Nat => FAssn.ex fun K' : BlockKind => FAssn.ex fun t : Array Byte =>
        ⟪K'.norm = nd.K.norm ∧ t.size = n.toNat - nd.sz⟫ ⋆ (up (regionIn (nd.N.add nd.sz) nd.A S' K' 1 t) ⋆
          (pclaim nd.N (nd.N.off.toNat + nd.sz) (nd.N.off.toNat + n.toNat) CI.tag ⋆ (CI.own ⋆
            (CI.held nd.N n.toNat Y.lg nd.A S' K' nd.q q φ ⋆ (LK nd.S nd.K ⋆ bumpsLent (Y.lay CI) CI.tag nd ns γ e ei q)))))) fun _ x => ?_) ?_
      · obtain ⟨S', x⟩ := sep_exR (of_eq (Q := (CI.own ⋆ (LK nd.S nd.K ⋆ bumpsLent (Y.lay CI) CI.tag nd ns γ e ei q)) ⋆
          FAssn.ex fun S' : Nat => FAssn.ex fun K' : BlockKind => ⟪K'.norm = nd.K.norm⟫ ⋆
            (CI.held nd.N n.toNat Y.lg nd.A S' K' nd.q q φ ⋆ CI.newBytes nd.N nd.A S' K' len.toNat n.toNat))
          (by simp only [FAllocInv.rresizePost]; ac_rfl) x)
        obtain ⟨K', x⟩ := sep_exR x
        obtain ⟨hK, x⟩ := sep_lift.mp (of_eq (sep_left_comm_eq _ _ _) x)
        simp only [FAllocInv.newBytes, hl, if_pos hn] at x
        obtain ⟨t, x⟩ := sep_exR (of_eq (Q := ((CI.own ⋆ (LK nd.S nd.K ⋆ bumpsLent (Y.lay CI) CI.tag nd ns γ e ei q)) ⋆
          CI.held nd.N n.toNat Y.lg nd.A S' K' nd.q q φ) ⋆ FAssn.ex fun t : Array Byte => ⟪t.size = n.toNat - nd.sz⟫ ⋆
            (up (regionIn (nd.N.add nd.sz) nd.A S' K' 1 t) ⋆
              pclaim nd.N (nd.N.off.toNat + nd.sz) (nd.N.off.toNat + n.toNat) CI.tag)) (by ac_rfl) x)
        obtain ⟨ht, x⟩ := sep_lift.mp (of_eq (sep_left_comm_eq _ _ _) x)
        exact ⟨S', K', t, sep_lift.mpr ⟨⟨hK, ht⟩, of_eq (by ac_rfl) x⟩⟩
      refine EUpd.exAll fun S' => EUpd.exAll fun K' => EUpd.exAll fun t => EUpd.lift fun ⟨hK, ht⟩ => ?_
      refine EUpd.withFact (φ := (∃ b, nd.N.block = some b) ∧ K' ≠ .constGlobal ∧ nd.A + (nd.N.off.toNat + n.toNat) ≤ 2 ^ 63)
        (fun m r rF hh hp hsq => ?_) fun ⟨⟨b, hb⟩, hKc, hA⟩ => ?_
      · have hbd := (MemFacts.regionIn_bound (by omega)).sepL m r rF hh hp hsq
        obtain ⟨_, _, -, -, ⟨⟨-, hc, b, hb, -⟩, -⟩, -⟩ := hp
        refine ⟨⟨b, hb⟩, hc, ?_⟩
        simp only [Ptr.add] at hbd; omega
      let nd' : ChildNode := ⟨nd.N, nd.A, S', K', n.toNat, nd.q⟩
      have hf' : nd'.Facts Y := ⟨ho, hf.al, by simp only [nd']; omega, hu, by simp only [nd']; omega⟩
      obtain ⟨-, e2', -⟩ := hf'.ends (CI := CI)
      have ep : (nd.N.add Y.hdr).add ((nd.sz - Y.hdr : Nat) : Int) = nd.N.add nd.sz := by
        simp only [Ptr.add, Ptr.mk.injEq, true_and]; omega
      have hv : ((Y.lay CI).buf nd').Ok := ⟨by simp only [BumpBuf.blk, nd', Ptr.add, hb, Option.getD_some],
        by simp only [nd', Ptr.add]; omega, by rw [e2']; simp only [nd']; omega, hKc⟩
      refine EUpd.trans (EUpd.of_imp fun _ x => ?_) (EUpd.trans (EUpd.frame (bumps_grow_node (L := Y.lay CI) (v := nd)
        (v' := nd') (vs := ns) (t := CI.tag) (γ := γ) (e := e) (ei := ei) (q := q) rfl rfl hK (by simp only [nd']; omega) rfl hv))
        (EUpd.trans (EUpd.frameL (EUpd.frame (R := CI.tok nd.N n.toNat Y.lg nd.A S' K' nd.q φ ⋆ CI.own)
          (EUpd.relabel (p := nd.N.add Y.link) (A := nd.A) (S := nd.S) (a := 8) (bs := lk) (S' := S') hK)))
          (EUpd.of_imp fun _ x => ?_)))
      · have x := sep_mono_left (Q := FAssn.ex fun bs : Array Byte => ⟪bs.size = (n.toNat - Y.hdr) - (nd.sz - Y.hdr)⟫ ⋆
            (up (regionIn (nd.N.add nd.sz) nd.A S' K' 1 bs) ⋆
              pclaim nd.N (nd.N.off.toNat + nd.sz) (nd.N.off.toNat + n.toNat) CI.tag))
          (fun _ y => ⟨t, sep_lift.mpr ⟨by omega, y⟩⟩) (sep_assoc' x)
        refine of_eq ?_ x
        simp only [e2, e2', ep, es, FAllocInv.held, LK, nd']
        rw [pclaim_rebase (p := nd.N.add Y.hdr) (p' := nd.N) rfl]
        ac_rfl
      · refine ⟨S', K', sep_lift.mpr ⟨hf', ?_⟩⟩
        have x := sep_mono_left (Q := CI.ntok nd.N n.toNat Y.lg nd.A S' K' nd.q) (fun _ y => ⟨φ, sep_lift.mpr ⟨hφ, y⟩⟩)
          (of_eq (Q := CI.tok nd.N n.toNat Y.lg nd.A S' K' nd.q φ ⋆ (CI.own ⋆ (LK S' K' ⋆
            bumps (Y.lay CI) CI.tag (nd' :: ns) γ e ei))) (by simp only [LK]; ac_rfl) x)
        exact of_eq (by simp only [LK, nd']; ac_rfl) x
  · rw [bumps_lent] at hr
    obtain ⟨φ, hr⟩ := sep_exR (of_eq (Q := (CI.own ⋆ (LK nd.S nd.K ⋆ FAssn.ex fun q => ⟪q.val ≤ nd.q.val⟫ ⋆
      (pshare (nd.N.add Y.hdr) q ((Y.lay CI).buf nd).fin CI.tag ⋆ bumpsLent (Y.lay CI) CI.tag nd ns γ e ei q))) ⋆
        CI.ntok nd.N nd.sz Y.lg nd.A nd.S nd.K nd.q) (by simp only [LK]; ac_rfl) hr)
    obtain ⟨hφ, hr⟩ := sep_lift.mp (of_eq (sep_left_comm_eq _ _ _) hr)
    obtain ⟨q, hr⟩ := sep_exR (of_eq (Q := (CI.own ⋆ (LK nd.S nd.K ⋆ CI.tok nd.N nd.sz Y.lg nd.A nd.S nd.K nd.q φ)) ⋆
      FAssn.ex fun q => ⟪q.val ≤ nd.q.val⟫ ⋆ (pshare (nd.N.add Y.hdr) q ((Y.lay CI).buf nd).fin CI.tag ⋆
        bumpsLent (Y.lay CI) CI.tag nd ns γ e ei q)) (by ac_rfl) hr)
    obtain ⟨hq, hr⟩ := sep_lift.mp (of_eq (sep_left_comm_eq _ _ _) hr)
    refine ⟨φ, q, sep_lift.mpr ⟨⟨hφ, hq⟩, of_eq ?_ hr⟩⟩
    simp only [FAllocInv.held, FAllocInv.relBytes, hl, e2, es, if_neg (Nat.not_lt.mpr (Nat.le_of_lt hn)), Zig.sep_emp_eq]
    ac_rfl

end Lemmas

/-! ## The allocator invariant -/

section Inv

variable (Y : NodeLayout) (CI : ChildAlloc) (S : Option Ptr → Option Ptr → FAssn)

theorem cown_act {CI : ChildAlloc} {P : FAssn} {r : Res} (hw : Within CI.cown P) (hp : P r) : Act r.gh.ls CI.tag :=
  CI.act_within (Within.trans (Within.sepL (Within.refl _)) hw) hp

/-- **The allocator over nodes of a child** at epoch `e` of the ledger `γ`. A grant's token is the
ledger's, its fee a part of the epoch token, its share and claim are tagged with the epoch. It takes every
request (`fits`); a bound on what it asks its child for is a hypothesis (`FAllocInv.FitsUpTo`) of the theorems
that call the child. -/
def nodeInv (γ e : Nat) : FAllocInv where
  own := nodeOwn Y CI S γ e
  tok := ledgerTok γ e
  fee := epFee γ e
  tag := some (γ, e)
  act r h := by
    obtain ⟨_, _, h⟩ := h
    rw [nodeOwnC_eq] at h
    obtain ⟨_, h⟩ := h
    obtain ⟨u, f, h⟩ := (sep_lift.mp h).2
    have ha := cown_act (Within.sepR (Within.sepL (Within.sepL (Within.refl _)))) h
    have h := sep_mono_left (fun _ => used_elim) (of_eq (Q := Y.UsedL CI γ e _ u ⋆ (S u f ⋆ ((CI.cown ⋆
      vtR CI.vtp CI.fns.toList) ⋆ Y.ChainC CI f _))) (by ac_rfl) h)
    obtain ⟨i, h⟩ := sep_ex.mp h
    have h := (sep_lift.mp (sep_assoc h)).2
    exact bumps_act (Within.sepL (Within.sepR (Within.refl _))) h ha
  fee_add _ _ ha hb := epFee_add γ e ha hb

/-- **The allocator over nodes is a reset ledger** (`bumpsLedger`): a client can give a grant back
without running code, and the whole epoch token leaves no grant. -/
def nodeInv.ledger (γ e : Nat) : ResetLedger (nodeInv Y CI S γ e) γ e :=
  bumpsLedger (L := Y.lay CI) (t := CI.tag)
    (ι := (Option Ptr × Option Ptr) × (List ChildNode × BitVec 64 × Nat))
    (hdr := fun x => S x.1.1 x.1.2 ⋆ ((CI.cown ⋆ vtR CI.vtp CI.fns.toList) ⋆ (Y.ChainC CI x.1.2 x.2.2.2 ⋆
      match x.2.1, x.1.1 with
      | [], none => ⟪x.2.2.1 = 0⟫
      | nd :: ns, some N => ⟪nd.N = N ∧ nd.Facts Y⟫ ⋆ (Y.own1 CI nd x.2.2.1 ⋆
          up (regionIn (nd.N.add Y.link) nd.A nd.S nd.K 8 (Enc.encode (ns.head?.map ChildNode.N))))
      | _, _ => ⟪False⟫)))
    (vs := fun x => x.2.1) (ei := fun x => x.2.2.1.toNat)
    (funext fun r => propext (by
      constructor
      · rintro ⟨cu, cf, h⟩
        rw [nodeOwnC_eq] at h
        obtain ⟨ns, h⟩ := h
        obtain ⟨-, u, f, h⟩ := sep_lift.mp h
        have h := of_eq (Q := Y.UsedL CI γ e ns u ⋆ (S u f ⋆ ((CI.cown ⋆ vtR CI.vtp CI.fns.toList) ⋆ Y.ChainC CI f cf)))
          (by ac_rfl) h
        cases ns with
        | nil =>
          cases u with
          | none => exact ⟨((none, f), ([], 0, cf)), of_eq (by dsimp only; ac_rfl) (sep_lift.mpr ⟨rfl, h⟩)⟩
          | some N => obtain ⟨_, _, -, -, h, -⟩ := h; exact h.1.elim
        | cons nd ns =>
          cases u with
          | none => obtain ⟨_, _, -, -, h, -⟩ := h; exact h.1.elim
          | some N =>
            obtain ⟨i, h⟩ := sep_ex.mp h
            exact ⟨((some N, f), (nd :: ns, i, cf)), of_eq (by dsimp only; ac_rfl) h⟩
      · rintro ⟨⟨⟨u, f⟩, ⟨ns, i, cf⟩⟩, h⟩
        refine ⟨Y.cap ns, cf, ?_⟩
        dsimp only
        rw [nodeOwnC_eq]
        refine ⟨ns, sep_lift.mpr ⟨rfl, u, f, ?_⟩⟩
        suffices h : (Y.UsedL CI γ e ns u ⋆ (S u f ⋆ ((CI.cown ⋆ vtR CI.vtp CI.fns.toList) ⋆ Y.ChainC CI f cf))) r from
          of_eq (by ac_rfl) h
        dsimp only at h
        cases ns with
        | nil =>
          cases u with
          | none =>
            obtain ⟨hi, h⟩ := sep_lift.mp (of_eq (Q := ⟪i = 0⟫ ⋆ (bumps (Y.lay CI) CI.tag [] γ e i.toNat ⋆ (S none f ⋆
              ((CI.cown ⋆ vtR CI.vtp CI.fns.toList) ⋆ Y.ChainC CI f cf)))) (by dsimp only; ac_rfl) h)
            subst hi; exact h
          | some N => exact (sep_lift.mp (of_eq (Q := ⟪False⟫ ⋆ (bumps (Y.lay CI) CI.tag [] γ e i.toNat ⋆ (S (some N) f ⋆
              ((CI.cown ⋆ vtR CI.vtp CI.fns.toList) ⋆ Y.ChainC CI f cf)))) (by dsimp only; ac_rfl) h)).1.elim
        | cons nd ns =>
          cases u with
          | none => exact (sep_lift.mp (of_eq (Q := ⟪False⟫ ⋆ (bumps (Y.lay CI) CI.tag (nd :: ns) γ e i.toNat ⋆ (S none f ⋆
              ((CI.cown ⋆ vtR CI.vtp CI.fns.toList) ⋆ Y.ChainC CI f cf)))) (by dsimp only; ac_rfl) h)).1.elim
          | some N => exact sep_mono_left (fun _ x => ⟨i, x⟩) (of_eq (by simp only [NodeLayout.own1]; ac_rfl) h)))
    rfl rfl rfl

variable {Y CI S} {γ e : Nat}

/-- **A grant is in the block of a used node, past its header.** -/
theorem node_granted [Y.Lawful] {p : Ptr} {k : Nat} {φ : Frac} {bs : Array Byte} {m : Mem} {r rF : Res}
    (hh : Holds m r rF) (hs : m.FSeq) (h : ((nodeInv Y CI S γ e).own ⋆ (nodeInv Y CI S γ e).granted p k φ bs) r) :
    (FAssn.ex fun ns => FAssn.ex fun cf => ⟪∃ nd ∈ ns, p.block = nd.N.block ∧ nd.N.off + Y.hdr ≤ p.off⟫ ⋆
      (nodeOwnL Y CI S γ e ns cf ⋆ (nodeInv Y CI S γ e).granted p k φ bs)) r := by
  obtain ⟨cu, h⟩ := sep_ex.mp h
  obtain ⟨cf, h⟩ := sep_ex.mp h
  rw [nodeOwnC_eq] at h
  obtain ⟨ns, h⟩ := sep_ex.mp h
  obtain ⟨-, h⟩ := sep_lift.mp (sep_assoc h)
  refine ⟨ns, cf, sep_lift.mpr ⟨?_, h⟩⟩
  obtain ⟨u, h⟩ := sep_ex.mp h
  obtain ⟨f, h⟩ := sep_ex.mp h
  obtain ⟨A, h⟩ := sep_exR h
  obtain ⟨Sz, h⟩ := sep_exR h
  obtain ⟨K, h⟩ := sep_exR h
  obtain ⟨q, h⟩ := sep_exR h
  let R := S u f ⋆ ((CI.cown ⋆ vtR CI.vtp CI.fns.toList) ⋆ (Y.ChainC CI f cf ⋆ (up (regionIn p A Sz K (2 ^ k) bs) ⋆
    (pshare p q (p.off.toNat + bs.size) (some (γ, e)) ⋆ pclaim p p.off.toNat (p.off.toNat + bs.size) (some (γ, e))))))
  obtain ⟨j, h⟩ := sep_ex.mp (of_eq (Q := ledgerTok γ e p bs.size k A Sz K q φ ⋆ (Y.UsedL CI γ e ns u ⋆ R))
    (by simp only [R, nodeInv]; ac_rfl) h)
  obtain ⟨i, h⟩ := sep_ex.mp (sep_mono_left (fun _ => used_elim) (of_eq (sep_left_comm_eq _ _ _) h))
  have h := (sep_lift.mp (sep_assoc h)).2
  have h := of_eq (Q := (bumps (Y.lay CI) CI.tag ns γ e i ⋆ gfrag γ e j (p, bs.size, q, A, K, φ)) ⋆
    ((Y.lay CI).headMem ns ⋆ R)) (by ac_rfl) h
  obtain ⟨⟨nd, hnd, hb, -, -, ho⟩, -⟩ := bumps_grant.sepL m r rF hh h hs
  exact ⟨nd, hnd, hb, by simpa [Ptr.add] using ho⟩

/-- **The capacities of the state are multiples of the unit** (`cap_unit`). -/
theorem nodeOwnC_unit [Y.Lawful] {cu cf : Nat} {r : Res} (h : nodeOwnC Y CI S γ e cu cf r) :
    cu % Y.unit = 0 ∧ cf % Y.unit = 0 := by
  rw [nodeOwnC_eq] at h
  obtain ⟨ns, h⟩ := h
  obtain ⟨hu, u, f, ⟨_, _, -, -, -, ⟨_, _, -, -, -, ⟨_, _, -, -, h1, ⟨ms, h2⟩⟩⟩⟩⟩ := sep_lift.mp h
  have h2 := sep_lift.mp h2
  exact ⟨hu ▸ cap_unit (used_facts h1), h2.1 ▸ cap_unit (chain_facts h2.2)⟩

/-- **The ghost part of a reset**: from the state and the whole epoch token (no grant is out), both lists
whole and the ledger at the next epoch (`used_release`). The code then gives nodes back or keeps
them. -/
theorem node_releaseC [Y.Lawful] {cu cf : Nat} :
    EUpd (nodeOwnC Y CI S γ e cu cf ⋆ epTok γ e Frac.one) (nodeReleasedC Y CI S γ e cu cf) := by
  rw [nodeOwnC_eq]
  refine EUpd.ex fun ns => EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h) (EUpd.lift fun hc => ?_)
  refine EUpd.ex fun u => EUpd.ex fun f => ?_
  refine EUpd.trans (EUpd.of_ac (Q := (Y.UsedL CI γ e ns u ⋆ epTok γ e Frac.one) ⋆ (CI.cown ⋆ (vtR CI.vtp CI.fns.toList ⋆
    (S u f ⋆ Y.ChainC CI f cf)))) (by ac_rfl)) (EUpd.trans (used_release fun _ => cown_act (Within.sepL (Within.refl _)))
      (EUpd.of_imp fun _ h => ⟨u, f, ?_⟩))
  exact of_eq (by ac_rfl) (sep_mono_left (Q := Y.ChainC CI u cu) (fun _ x => ⟨ns, sep_lift.mpr ⟨hc, x⟩⟩)
    (of_eq (Q := Y.Chain CI ns u ⋆ (S u f ⋆ ((noGrants CI.tag γ (e + 1) ⋆ epTok γ (e + 1) Frac.one) ⋆ ((CI.cown ⋆
        vtR CI.vtp CI.fns.toList) ⋆ Y.ChainC CI f cf)))) (by ac_rfl) h))

/-- **The lists from what was kept of each** (`used_keep`), over a ledger with no grant: at most one whole
node of the used list, with an empty index, and one of the free list. A reset that keeps nothing restarts the
ledger alone (`bumps_restart`). -/
@[fsym_upd] theorem node_keep [Y.Lawful] {u f : Option Ptr} {su sf : Nat} :
    EUpd (Y.Kept CI su u ⋆ (Y.Kept CI sf f ⋆ (noGrants CI.tag γ e ⋆ CI.own)))
      (Y.Used CI γ e (su - Y.hdr) u ⋆ (Y.ChainC CI f (sf - Y.hdr) ⋆ CI.own)) := by
  refine EUpd.trans (EUpd.of_ac (Q := Y.Kept CI su u ⋆ (noGrants CI.tag γ e ⋆ (CI.own ⋆ Y.Kept CI sf f))) (by ac_rfl))
    (EUpd.trans (used_keep fun _ => CI.act_within (Within.sepL (Within.refl _))) (EUpd.of_imp fun _ h => ?_))
  rw [← used_eq] at h
  exact sep_mono_right (fun _ h => sep_comm (sep_mono_right (fun _ => kept_chain) h)) h

/-- **A new state** from the struct's memory with empty lists and the child's state with a part of its fee: the
ledger is new, at epoch `0`, and its whole token is the owner's. -/
theorem nodeInv_start [Y.Lawful] : EUpd (S none none ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList))
    (FAssn.ex fun γ => (nodeInv Y CI S γ 0).own ⋆ epTok γ 0 Frac.one) := by
  refine EUpd.trans (ledger_new (t := CI.tag)) (EUpd.exAll fun γ => ?_)
  refine EUpd.trans (EUpd.frame (bumps_nil (L := Y.lay CI))) (EUpd.of_imp fun _ h => ⟨γ, ?_⟩)
  exact sep_mono_left (fun _ x => ⟨0, 0, none, none, sep_mono_right (fun _ => sep_mono_right fun _ b =>
      sep_mono_left (fun _ b => sep_lift.mpr ⟨rfl, b⟩) (sep_mono_right (Q := emp) (fun _ e => ⟨[], sep_lift.mpr ⟨rfl, e⟩⟩)
        (sep_emp.mpr b))) x⟩)
    (of_eq (Q := (S none none ⋆ ((CI.cown ⋆ vtR CI.vtp CI.fns.toList) ⋆ bumps (Y.lay CI) CI.tag [] γ 0 0)) ⋆ epTok γ 0 Frac.one)
      (by ac_rfl) h)

/-- **Creation** from the struct's memory with empty lists and the child's state with a part of its fee:
the state with the whole fee of a new ledger at epoch `0` (acceptance of a request is not success). -/
@[fsym_upd] theorem nodeInv_create [Y.Lawful] :
    EUpd (S none none ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList)) (FAssn.ex fun γ => (nodeInv Y CI S γ 0).creationPost) :=
  EUpd.trans nodeInv_start (EUpd.exAll fun γ => EUpd.trans
    ((nodeInv.ledger Y CI S γ 0).creationPost ⟨1, 0, by decide, by decide, trivial⟩) (EUpd.of_imp fun _ h => ⟨γ, h⟩))

end Inv

end Zig
