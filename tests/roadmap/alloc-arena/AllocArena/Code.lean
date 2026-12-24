import AllocArena.Core
import ZigLean.Sep.Iface.AllocHolding

/-!
# The translated `ArenaAllocator`: its contracts, once for every translation

Each translation of the arena (`AllocArena/ArenaLinux.lean`, `ArenaMacos.lean`,
`ArenaFixedLinux.lean`, and Zig 0.17.1's in the check tree) is its own generated module, with its
own spawn-target type `Tgt` and its own copies of the std types, so no generated term of one is a
term of another. The specification is therefore stated here once, over a generic translation:
the contract each walk of a translation discharges (`FreeCt`, `ResizeCt`, `RemapCt`, `CountCt`,
`DeinitCt`, `ResetFreeAllCt`, `ResetRetainCt`, `ResetLimitCt`; stated over the invariant of
`AllocArena/Core.lean`, the library's node family at the arena's layout, for the translation's
entries and the module's allocators `tables` as parameters) and the theorems that follow from the
contracts for every translation (`Code.free_spec`, `Code.reset_free_all_spec`, …). A translation's
specification module (`ArenaSpec*.lean`) proves each contract by `fsym` over its own code
(`free_ct`, `resize_ct`, …); the theorems here applied to those walks are its specification. The
walks of a translation whose code is the stock arena's are the public walks of `ArenaSpec*.lean`
derived onto its translation (`scripts/gen-integrity.py write-instances`), so only code that
differs (the patched arena's `free` and `resize`, a vtable's ids) has its own text.
-/

namespace AllocArena

open Zig Zig.Region Zig.FAssn AllocArena.Core

variable {Tgt : Type}

/-! ## The contracts of a translation's walks -/

/-- `free` from a grant's token and bytes: the state and the grant's fee back. -/
abbrev FreeCt (free : Ptr → Slice → Nat → BitVec 64 → ConcM Tgt Unit) : Prop :=
  ∀ (CI : ChildAlloc) (γ e : Nat) (ctx : Ptr) (s : Slice) (k : Nat) (ra : BitVec 64) (φ : Frac)
    (bs : Array Byte), s.len.toNat = bs.size → 0 < bs.size →
    CTriple (Tgt := Tgt) ((inv CI γ e ctx).own ⋆ (inv CI γ e ctx).granted s.ptr k φ bs)
      (free ctx s k ra) (fun _ => (inv CI γ e ctx).own ⋆ (inv CI γ e ctx).fee φ)

/-- The largest node that `alloc` of `len` bytes at alignment `2 ^ k` asks the child for (the first node has
at most `2 ^ 63` bytes): `(prev_size + @sizeOf(Node) + 16 + alignment + len) * 3 / 2`, rounded. -/
def need (len k : Nat) : Nat := (2 ^ 63 + 2 ^ k + len + 42) * 3 / 2

/-- **`alloc`** of `len` bytes at alignment `2 ^ k` for the fee `φ`: a grant of the arena, or `null` and the fee
back (`FAllocSpec.alloc`). The arena takes every request but `len + 2 ^ k = 2 ^ 64` (`nodeFits`); its child takes what
the arena asks for (`need`). The caller's thread (`plain`): `alloc` counts a step of the clock. -/
abbrev AllocCt (tables : AllocTables Tgt) (alloc : Ptr → BitVec 64 → Nat → BitVec 64 → ConcM Tgt (Option Ptr)) :
    Prop :=
  ∀ (CI : ChildAlloc), CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv →
    ∀ (γ e : Nat) (ctx : Ptr) (len : BitVec 64) (k : Nat) (ra : BitVec 64) (φ : Frac), 0 < len.toNat → k < 64 →
      (inv CI γ e ctx).fits len.toNat k → CI.FitsUpTo (need len.toNat k) 3 →
      CTriple (Tgt := Tgt) (((inv CI γ e ctx).own ⋆ (inv CI γ e ctx).fee φ) ⋆ plain) (alloc ctx len k ra)
        (fun r => (inv CI γ e ctx).allocPost len.toNat k φ r ⋆ plain)

/-- `resize` against the refined contract (`FAllocSpec.resize`): from the token, the client's part
`q'` of the grant's share and the bytes a shrink releases. -/
abbrev ResizeCt (resize : Ptr → Slice → Nat → BitVec 64 → BitVec 64 → ConcM Tgt Bool) : Prop :=
  ∀ (CI : ChildAlloc) (γ e : Nat) (ctx : Ptr) (s : Slice) (k : Nat) (n ra : BitVec 64) (A S : Nat)
    (K : BlockKind) (q q' φ : Frac) (tl : Array Byte), 0 < s.len.toNat → 0 < n.toNat →
    q'.val ≤ q.val →
    CTriple (Tgt := Tgt) ((inv CI γ e ctx).own ⋆ ((inv CI γ e ctx).held s.ptr s.len.toNat k A S K q q' φ ⋆
        (inv CI γ e ctx).relBytes s.ptr A S K n.toNat s.len.toNat tl))
      (resize ctx s k n ra)
      ((inv CI γ e ctx).rresizePost s.ptr k s.len.toNat n.toNat A S K q q' φ tl)

/-- The whole-region `resize` (`FAllocInv.resize_granted_of`). -/
abbrev ResizeGrantedCt (resize : Ptr → Slice → Nat → BitVec 64 → BitVec 64 → ConcM Tgt Bool) :
    Prop :=
  ∀ (CI : ChildAlloc) (γ e : Nat) (ctx : Ptr) (s : Slice) (k : Nat) (n ra : BitVec 64) (φ : Frac)
    (bs : Array Byte), s.len.toNat = bs.size → 0 < bs.size → 0 < n.toNat →
    CTriple (Tgt := Tgt) ((inv CI γ e ctx).own ⋆ (inv CI γ e ctx).granted s.ptr k φ bs)
      (resize ctx s k n ra) ((inv CI γ e ctx).resizePost s.ptr k φ bs n.toNat)

/-- `remap`: `resize`, returning `memory.ptr` when it succeeds. -/
abbrev RemapCt (remap : Ptr → Slice → Nat → BitVec 64 → BitVec 64 → ConcM Tgt (Option Ptr)) :
    Prop :=
  ∀ (CI : ChildAlloc) (γ e : Nat) (ctx : Ptr) (s : Slice) (k : Nat) (n ra : BitVec 64) (φ : Frac)
    (bs : Array Byte), s.len.toNat = bs.size → 0 < bs.size → 0 < n.toNat →
    CTriple (Tgt := Tgt) ((inv CI γ e ctx).own ⋆ (inv CI γ e ctx).granted s.ptr k φ bs)
      (remap ctx s k n ra) ((inv CI γ e ctx).remapPost s.ptr k φ bs n.toNat)

/-- **`countListCapacity`** of a list of whole nodes: the sum of their buffer sizes, which with a
header fits in `2 ^ 63` because the list owns its bytes (`chain_cap_le`), so the checked `+`
never overflows. In the caller's thread. -/
abbrev CountCt (count : Option Ptr → MemM (BitVec 64)) : Prop :=
  ∀ (CI : ChildAlloc) (ns : List ChildNode) (x : Option Ptr),
    FTTotalTriple (node.Chain CI ns x ⋆ plain) (count x)
      (fun c => ⟪c.toNat = node.cap ns ∧ node.cap ns + 24 ≤ 2 ^ 63⟫ ⋆ (node.Chain CI ns x ⋆ plain))

/-- **`deinit` gives every node of both lists back to the child** (the child's `free` through its
vtable, `CAllocSpec` of the allocator that the vtable selects among the module's allocators
`tables`), and each node's fee back into the reservoir (`ChildAlloc.cown_refund`). `deinit` takes the
arena by value: its child allocator `⟨cctx, vtp⟩` and its lists' heads. -/
abbrev DeinitCt (tables : AllocTables Tgt)
    (deinit : Ptr → Ptr → Option Ptr → Option Ptr → ConcM Tgt Unit) : Prop :=
  ∀ (CI : ChildAlloc), CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv →
    ∀ (used fl : Option Ptr) (cu cf : Nat),
      CTriple (Tgt := Tgt) (node.ChainC CI used cu ⋆ node.ChainC CI fl cf ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList ⋆ plain))
        (deinit CI.cctx CI.vtp used fl) (fun _ => CI.cown ⋆ vtR CI.vtp CI.fns.toList ⋆ plain)

/-- **The released arena**: what `reset` starts from once the whole epoch token shows that no grant is out
(`node_releaseC`): both lists whole, with their capacities, and the ledger at epoch `e + 1`. -/
abbrev ReleasedC (CI : ChildAlloc) (γ e : Nat) (ctx : Ptr) (cu cf : Nat) : FAssn :=
  nodeReleasedC node CI (mem CI ctx) γ e cu cf

/-- `reset(.free_all)` from the released arena: both lists back to the child, the list heads empty, and
the arena with no node at epoch `e + 1` (`bumps_restart`). -/
abbrev ResetFreeAllCt (tables : AllocTables Tgt) (reset : Ptr → ConcM Tgt Bool) : Prop :=
  ∀ (CI : ChildAlloc), CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv →
    ∀ (γ e : Nat) (ctx : Ptr) (cu cf : Nat),
      CTriple (Tgt := Tgt) (ReleasedC CI γ e ctx cu cf ⋆ plain) (reset ctx)
        (fun r => ⟪r = true⟫ ⋆ ((inv CI γ (e + 1) ctx).own ⋆ epTok γ (e + 1) Frac.one ⋆ plain))

/-- **What a retaining reset keeps**, from the released arena with the capacities `cu` (used list)
and `cf` (free list), asked to keep `v0` of the used list and `v1` of the free list: the arena at
epoch `e + 1` (`node_keep`) with the capacities `cu' ≤ cu` and `cf' ≤ cf` of the nodes it kept; when
the result is `true` (the child had room for every kept node), exactly `v0` and `v1` rounded down
to an even number (`std.mem.alignBackward(@sizeOf(Node) + v, 2)`: a node's size is even). -/
abbrev RetainPost (CI : ChildAlloc) (γ e : Nat) (ctx : Ptr) (cu cf v0 v1 : Nat) (r : Bool) : FAssn :=
  FAssn.ex fun cu' => FAssn.ex fun cf' =>
    ⟪(r = true → cu' = v0 - v0 % 2 ∧ cf' = v1 - v1 % 2) ∧ cu' ≤ cu ∧ cf' ≤ cf⟫ ⋆
      (ownC CI γ (e + 1) ctx cu' cf' ⋆ epTok γ (e + 1) Frac.one ⋆ plain)

/-- `reset(.retain_capacity)` from the released arena with its capacities: every node back to the
child except at most one per list, each list asked to keep its whole capacity (`RetainPost`). For
every child that takes requests up to `2 ^ 63` bytes (`FAllocInv.FitsUpTo`). -/
abbrev ResetRetainCt (tables : AllocTables Tgt) (reset : Ptr → ConcM Tgt Bool) : Prop :=
  ∀ (CI : ChildAlloc), CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv →
    CI.FitsUpTo (2 ^ 63) 3 → ∀ (γ e : Nat) (ctx : Ptr) (cu cf : Nat),
      CTriple (Tgt := Tgt) (ReleasedC CI γ e ctx cu cf ⋆ plain) (reset ctx)
        (RetainPost CI γ e ctx cu cf cu cf)

/-- `reset(.retain_with_limit l)` from the released arena with its capacities, for every limit `l`:
the used list asked to keep `min l cu`, the free list what is left of the limit (`RetainPost`; a
limit of `0` is `free_all`'s path). -/
abbrev ResetLimitCt (tables : AllocTables Tgt) (reset : Ptr → BitVec 64 → ConcM Tgt Bool) :
    Prop :=
  ∀ (CI : ChildAlloc), CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv →
    CI.FitsUpTo (2 ^ 63) 3 → ∀ (γ e : Nat) (ctx : Ptr) (cu cf : Nat) (l : BitVec 64),
      CTriple (Tgt := Tgt) (ReleasedC CI γ e ctx cu cf ⋆ plain) (reset ctx l)
        (RetainPost CI γ e ctx cu cf (min l.toNat cu) (min (l.toNat - min l.toNat cu) cf))

/-- **The whole-region `resize` from the refined one** (`FAllocInv.resize_granted_of`), for every
`resize` that meets the refined contract. -/
theorem resize_granted_of {resize : Ptr → Slice → Nat → BitVec 64 → BitVec 64 → ConcM Tgt Bool}
    (h : ResizeCt resize) : ResizeGrantedCt resize :=
  fun CI γ e ctx s k n ra φ bs hlen hpos hn =>
    (inv CI γ e ctx).resize_granted_gen (T := CTriple) (fun h hp => CTriple.pre h hp)
      (fun h => CTriple.frame h) (fun h => CTriple.ex h) (fun h hu => CTriple.eupd_post h hu)
      (fun A S K q q' tl h1 _ => h CI γ e ctx s k n ra A S K q q' φ tl (by omega) hn h1) hlen

/-- The lists that `deinit` has not given back yet, from index `k` of `[used_list, free_list]`. -/
def Lists9 (CI : ChildAlloc) (used fl : Option Ptr) (cu cf : Nat) (k : BitVec 64) : FAssn :=
  if k = 0 then node.ChainC CI used cu ⋆ node.ChainC CI fl cf else if k = 1 then node.ChainC CI fl cf else emp

namespace Code

/-! ## `free`, `resize` and `remap` against `FAllocSpec`, for every translation -/

/-- **`free` meets `FAllocSpec`'s `free` field** for the arena invariant at every epoch, every
child `CI` (`ChildAlloc`), and every depth of the one-thread reading (`Sched.soloRun`), for every
translation's `free` with its walk (`FreeCt`). -/
theorem free_spec {free : Ptr → Slice → Nat → BitVec 64 → ConcM Tgt Unit} (hct : FreeCt free)
    (CI : ChildAlloc) (γ e : Nat) (ctx : Ptr) (fuel : Nat) (s : Slice) (k : Nat)
    (ra : BitVec 64) (φ : Frac) (bs : Array Byte) (hlen : s.len.toNat = bs.size)
    (hpos : 0 < bs.size) :
    FLogic.partial.T ((inv CI γ e ctx).own ⋆ (inv CI γ e ctx).granted s.ptr k φ bs)
      (Sched.soloRun fuel (free ctx s k ra))
      (fun _ => (inv CI γ e ctx).own ⋆ (inv CI γ e ctx).fee φ) :=
  (hct CI γ e ctx s k ra φ bs hlen hpos).toSolo fuel

/-- **`resize` meets `FAllocSpec`'s refined `resize` field** for the arena invariant at every
epoch, every child `CI`, and every depth of the one-thread reading (`ResizeCt`). -/
theorem resize_spec {resize : Ptr → Slice → Nat → BitVec 64 → BitVec 64 → ConcM Tgt Bool}
    (hct : ResizeCt resize) (CI : ChildAlloc) (γ e : Nat) (ctx : Ptr) (fuel : Nat) (s : Slice) (k : Nat)
    (n ra : BitVec 64) (A S : Nat) (K : BlockKind) (q q' φ : Frac) (tl : Array Byte)
    (hpos : 0 < s.len.toNat) (hn : 0 < n.toNat) (hq : q'.val ≤ q.val) :
    FLogic.partial.T ((inv CI γ e ctx).own ⋆ ((inv CI γ e ctx).held s.ptr s.len.toNat k A S K q q' φ ⋆
        (inv CI γ e ctx).relBytes s.ptr A S K n.toNat s.len.toNat tl))
      (Sched.soloRun fuel (resize ctx s k n ra))
      ((inv CI γ e ctx).rresizePost s.ptr k s.len.toNat n.toNat A S K q q' φ tl) :=
  (hct CI γ e ctx s k n ra A S K q q' φ tl hpos hn hq).toSolo fuel

/-- **`remap` meets `FAllocSpec`'s `remap` field** (`RemapCt`). -/
theorem remap_spec {remap : Ptr → Slice → Nat → BitVec 64 → BitVec 64 → ConcM Tgt (Option Ptr)}
    (hct : RemapCt remap) (CI : ChildAlloc) (γ e : Nat) (ctx : Ptr) (fuel : Nat) (s : Slice) (k : Nat)
    (n ra : BitVec 64) (φ : Frac) (bs : Array Byte) (hlen : s.len.toNat = bs.size)
    (hpos : 0 < bs.size) (hn : 0 < n.toNat) :
    FLogic.partial.T ((inv CI γ e ctx).own ⋆ (inv CI γ e ctx).granted s.ptr k φ bs)
      (Sched.soloRun fuel (remap ctx s k n ra))
      ((inv CI γ e ctx).remapPost s.ptr k φ bs n.toNat) :=
  (hct CI γ e ctx s k n ra φ bs hlen hpos hn).toSolo fuel

/-- **`alloc` meets `FAllocSpec`'s `alloc` field** for the arena invariant at every epoch, every child `CI` that
meets its contract and takes what the arena asks for, and every depth of the one-thread reading (`AllocCt`). -/
theorem alloc_spec {tables : AllocTables Tgt} {alloc : Ptr → BitVec 64 → Nat → BitVec 64 → ConcM Tgt (Option Ptr)}
    (hct : AllocCt tables alloc) (CI : ChildAlloc)
    (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv) (γ e : Nat) (ctx : Ptr) (fuel : Nat)
    (len : BitVec 64) (k : Nat) (ra : BitVec 64) (φ : Frac) (hpos : 0 < len.toNat) (hk : k < 64)
    (hfit : (inv CI γ e ctx).fits len.toNat k) (hchild : CI.FitsUpTo (need len.toNat k) 3) :
    FLogic.partial.T (((inv CI γ e ctx).own ⋆ (inv CI γ e ctx).fee φ) ⋆ plain) (Sched.soloRun fuel (alloc ctx len k ra))
      (fun r => (inv CI γ e ctx).allocPost len.toNat k φ r ⋆ plain) :=
  (hct CI h γ e ctx len k ra φ hpos hk hfit hchild).toSolo fuel

/-! ## The full contract -/

/-- **The arena's invariant as an instance of the contract**, over every child `CI`: the state also holds the
plain mode, since `alloc` counts steps (`FAllocInv.holding`), and the arena takes a request when its child
takes every size the arena may ask for (`need`). -/
abbrev specInv (CI : ChildAlloc) (γ e : Nat) (ctx : Ptr) : FAllocInv :=
  ((inv CI γ e ctx).fitting fun len k => (inv CI γ e ctx).fits len k ∧ CI.FitsUpTo (need len k) 3).holding plain

/-- **The arena meets `CAllocSpec` over every child that does**: the four fields as they stand in the contract,
from the walks of a translation's entries. -/
theorem cAllocSpec {tables : AllocTables Tgt} {vt : CVTable Tgt} (ha : AllocCt tables vt.alloc)
    (hr : ResizeCt vt.resize) (hm : RemapCt vt.remap) (hf : FreeCt vt.free) (CI : ChildAlloc)
    (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv) (γ e : Nat) (ctx : Ptr) :
    CAllocSpec vt ctx (specInv CI γ e ctx) :=
  .holding_of (fun len k ra φ h1 h2 h3 => ha CI h γ e ctx len k ra φ h1 h2 h3.1 h3.2)
    (fun s k n ra A S K q q' φ tl _ h2 _ h4 h5 _ => (hr CI γ e ctx s k n ra A S K q q' φ tl h4 h2 h5).frame)
    (fun s k n ra φ bs _ h2 _ h4 h5 => (hm CI γ e ctx s k n ra φ bs h4 h5 h2).frame)
    (fun s k ra φ bs _ h2 h3 => ((hf CI γ e ctx s k ra φ bs h2 h3).post fun _ _ => sep_emp.mpr).frame)

/-- **The instance's state from the arena's creation** (`ArenaSpec*.creation`) next to the plain mode, over a child
that takes what the arena asks for to serve one byte. -/
theorem creationPost_spec (CI : ChildAlloc) (γ e : Nat) (ctx : Ptr) (hfit : CI.FitsUpTo (need 1 0) 3) :
    EUpd ((inv CI γ e ctx).creationPost ⋆ plain) (specInv CI γ e ctx).creationPost :=
  EUpd.trans (EUpd.of_imp fun _ => sep_mono_left fun _ => FAllocInv.creationPost_fitting
    ⟨1, 0, by decide, by decide, show nodeFits 1 0 by decide, hfit⟩) FAllocInv.creationPost_holding

/-- The instance's state is a reset ledger: the whole epoch token shows that no grant is out. -/
def specInv.ledger (CI : ChildAlloc) (γ e : Nat) (ctx : Ptr) : ResetLedger (specInv CI γ e ctx) γ e :=
  ((nodeInv.ledger node CI (mem CI ctx) γ e).fitting _).holding plain

/-! ## `reset`, for every translation -/

section Reset

variable {tables : AllocTables Tgt} (CI : ChildAlloc)
  (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)

include h

/-- **`reset(.free_all)` meets the reset contract**: from the arena's state at epoch `e` and the
whole epoch token (no grant outstanding), the arena's state at epoch `e + 1` and that epoch's
whole token; every node is back with the child (`ResetFreeAllCt`). -/
theorem reset_free_all_spec {reset : Ptr → ConcM Tgt Bool} (hct : ResetFreeAllCt tables reset)
    (γ e : Nat) (ctx : Ptr) :
    CTriple (Tgt := Tgt) ((inv CI γ e ctx).own ⋆ epTok γ e Frac.one ⋆ plain) (reset ctx)
      (fun r => ⟪r = true⟫ ⋆ ((inv CI γ (e + 1) ctx).own ⋆ epTok γ (e + 1) Frac.one ⋆ plain)) :=
  CTriple.eupd (EUpd.of_imp fun _ h => sep_assoc' h) <|
    CTriple.eupd (P' := FAssn.ex fun cu => FAssn.ex fun cf => ReleasedC CI γ e ctx cu cf ⋆ plain)
      (EUpd.trans (EUpd.frame (EUpd.ex fun cu => EUpd.ex fun cf => EUpd.trans node_releaseC
        (EUpd.of_imp (P' := FAssn.ex fun cu => FAssn.ex fun cf => ReleasedC CI γ e ctx cu cf)
          fun _ h => ⟨cu, cf, h⟩))) (EUpd.ex fun cu => EUpd.ex fun cf => EUpd.of_imp fun _ h => ⟨cu, cf, h⟩)) <|
    CTriple.ex fun cu => CTriple.ex fun cf => hct CI h γ e ctx cu cf

/-- **`reset(.free_all)` for a client of the instance** (`specInv`): its state at the next epoch. -/
theorem reset_free_all_inst {reset : Ptr → ConcM Tgt Bool} (hct : ResetFreeAllCt tables reset)
    (γ e : Nat) (ctx : Ptr) :
    CTriple (Tgt := Tgt) ((specInv CI γ e ctx).own ⋆ epTok γ e Frac.one) (reset ctx)
      (fun r => ⟪r = true⟫ ⋆ ((specInv CI γ (e + 1) ctx).own ⋆ epTok γ (e + 1) Frac.one)) :=
  (reset_free_all_spec CI h hct γ e ctx).conseq
    (fun _ => of_eq (show (((inv CI γ e ctx).own ⋆ plain) ⋆ epTok γ e Frac.one) = _ by ac_rfl))
    (fun r _ => of_eq (show _ = (⟪r = true⟫ ⋆ (((inv CI γ (e + 1) ctx).own ⋆ plain) ⋆ epTok γ (e + 1) Frac.one)) by
      ac_rfl))

/-- **(M01) `reset(.free_all)` ends exactly the arena's allocations.** Every resource `F` of the
caller (another allocator's grants and state, stack and global buffers, other threads' shares)
is kept unchanged, and no grant of the arena survives: the precondition has the whole epoch
token, which no client holds next to a grant (`ResetLedger.granted_epTok_false`), and a token names its epoch
(`inv`'s `tok`), so one of epoch `e` is no token of the arena at epoch `e + 1`, whose `free`,
`resize` and `remap` take only tokens of their own epoch (`node_granted`). -/
theorem reset_free_all_frame {reset : Ptr → ConcM Tgt Bool} (hct : ResetFreeAllCt tables reset)
    (γ e : Nat) (ctx : Ptr) (F : FAssn) :
    CTriple (Tgt := Tgt) (((inv CI γ e ctx).own ⋆ epTok γ e Frac.one ⋆ plain) ⋆ F) (reset ctx)
      (fun r => (⟪r = true⟫ ⋆ ((inv CI γ (e + 1) ctx).own ⋆ epTok γ (e + 1) Frac.one ⋆ plain)) ⋆ F) :=
  (reset_free_all_spec CI h hct γ e ctx).frame

variable (hfit : CI.FitsUpTo (2 ^ 63) 3)

include hfit

/-- **`reset(.retain_capacity)` keeps the arena's capacity.** From the arena's state at epoch `e`
with the capacities `cu` of its used list and `cf` of its free list (`ownC`: the buffer sizes of
each list's nodes, what `countListCapacity` returns, `CountCt`) and the whole epoch token: the
arena's state at epoch `e + 1` with the capacities `cu' ≤ cu`, `cf' ≤ cf` and that epoch's whole
token; when the result is `true`, exactly `cu` and `cf` (`cu' = cu`, `cf' = cf`: a node's size,
hence a list's capacity, is even, `nodeOwnC_unit`). The result is `false` only when the child had no
room for a node the reset asked it for; then each list keeps at most one of its nodes. Inside,
every node goes back to the child except at most one per list. For every child that takes
requests up to `2 ^ 63` bytes (`hfit`). -/
theorem reset_retain_capacity_spec {reset : Ptr → ConcM Tgt Bool}
    (hct : ResetRetainCt tables reset) (γ e : Nat) (ctx : Ptr) (cu cf : Nat) :
    CTriple (Tgt := Tgt) (ownC CI γ e ctx cu cf ⋆ epTok γ e Frac.one ⋆ plain) (reset ctx)
      (fun r => FAssn.ex fun cu' => FAssn.ex fun cf' =>
        ⟪(r = true → cu' = cu ∧ cf' = cf) ∧ cu' ≤ cu ∧ cf' ≤ cf⟫ ⋆
          (ownC CI γ (e + 1) ctx cu' cf' ⋆ epTok γ (e + 1) Frac.one ⋆ plain)) := by
  refine CTriple.eupd (EUpd.withFact (φ := cu % 2 = 0 ∧ cf % 2 = 0)
    (P' := ⟪cu % 2 = 0 ∧ cf % 2 = 0⟫ ⋆ ((ownC CI γ e ctx cu cf ⋆ epTok γ e Frac.one) ⋆ plain))
    (fun _ _ _ _ hp _ => by obtain ⟨_, _, -, -, hp, -⟩ := hp; exact nodeOwnC_unit hp)
    fun hev => EUpd.of_imp fun _ hp => sep_lift.mpr ⟨hev, sep_assoc' hp⟩) (CTriple.lift fun hev => ?_)
  refine (CTriple.eupd (EUpd.frame node_releaseC) (hct CI h hfit γ e ctx cu cf)).post
    fun r _ hq => ?_
  obtain ⟨cu', cf', hq⟩ := hq
  obtain ⟨⟨hok, hu, hf⟩, hq⟩ := sep_lift.mp hq
  have := hev.1
  have := hev.2
  exact ⟨cu', cf', sep_lift.mpr ⟨⟨fun hr => by obtain ⟨h1, h2⟩ := hok hr; exact ⟨by omega, by omega⟩,
    hu, hf⟩, hq⟩⟩

/-- **`reset(.retain_with_limit l)` keeps the capacity the limit asks for**, for every limit `l`
(`reset_retain_capacity_spec`): the used list asked to keep `v0 = min l cu`, the free list
`v1 = min (l - v0) cf`; the arena at epoch `e + 1` with the capacities `cu' ≤ cu`, `cf' ≤ cf`, and
when the result is `true` exactly `v0` and `v1` rounded down to an even number, so at most `l` in
all. A limit of `0` is `free_all`'s path (no node is kept). -/
theorem reset_retain_with_limit_spec {reset : Ptr → BitVec 64 → ConcM Tgt Bool}
    (hct : ResetLimitCt tables reset) (γ e : Nat) (ctx : Ptr) (cu cf : Nat) (l : BitVec 64) :
    CTriple (Tgt := Tgt) (ownC CI γ e ctx cu cf ⋆ epTok γ e Frac.one ⋆ plain) (reset ctx l)
      (RetainPost CI γ e ctx cu cf (min l.toNat cu) (min (l.toNat - min l.toNat cu) cf)) :=
  CTriple.eupd (EUpd.of_imp fun _ h => sep_assoc' h) <|
    CTriple.eupd (EUpd.frame node_releaseC) (hct CI h hfit γ e ctx cu cf l)

end Reset

end Code

end AllocArena
