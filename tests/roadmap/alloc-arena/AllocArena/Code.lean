import AllocArena.Core
import AllocArena.Reset

/-!
# The translated `ArenaAllocator`: its contracts, once for every translation

Each translation of the arena (`AllocArena/ArenaLinux.lean`, `ArenaMacos.lean`,
`ArenaFixedLinux.lean`, and Zig 0.17.1's in the check tree) is its own generated module, with its
own spawn-target type `Tgt` and its own copies of the std types, so no generated term of one is a
term of another. The specification is therefore stated here once, over a generic translation
(`ArenaCode`): the contract each walk of a translation discharges (`FreeCt`, `ResizeCt`, …,
stated over the invariant of `AllocArena/Core.lean` and `reset`'s ghost part of
`AllocArena/Reset.lean`) and the theorems that follow from the contracts for every translation
(`ArenaCode.free_spec`, `ArenaCode.reset_free_all_spec`, …). A translation's specification module
(`ArenaSpec*.lean`) proves each contract by `fsym` over its own code and instantiates `ArenaCode`
(`code`); the walks of a translation whose code is the stock arena's are the public walks of
`ArenaSpec*.lean` derived onto its translation (`scripts/gen-integrity.py write-instances`), so
only code that differs (the patched arena's `free` and `resize`, a vtable's ids) has its own text.
-/

namespace AllocArena

open Zig Zig.Region Zig.Full Zig.Full.FAssn AllocArena.Core

variable {Tgt : Type}

/-! ## The contracts of a translation's walks -/

/-- `free` from a grant's token and bytes: the state and the grant's fee back. -/
abbrev FreeCt (free : Ptr → Slice → Nat → BitVec 64 → ConcM Tgt Unit) : Prop :=
  ∀ (CI : Child) (γ e : Nat) (ctx : Ptr) (s : Slice) (k : Nat) (ra : BitVec 64) (φ : Frac)
    (bs : Array Byte), s.len.toNat = bs.size → 0 < bs.size →
    CTriple (Tgt := Tgt) ((inv CI γ e ctx).own ⋆ (inv CI γ e ctx).granted s.ptr k φ bs)
      (free ctx s k ra) (fun _ => (inv CI γ e ctx).own ⋆ (inv CI γ e ctx).fee φ)

/-- `resize` against the refined contract (`FAllocSpec.resize`): from the token, the client's part
`q'` of the grant's share and the bytes a shrink releases. -/
abbrev ResizeCt (resize : Ptr → Slice → Nat → BitVec 64 → BitVec 64 → ConcM Tgt Bool) : Prop :=
  ∀ (CI : Child) (γ e : Nat) (ctx : Ptr) (s : Slice) (k : Nat) (n ra : BitVec 64) (A S : Nat)
    (K : BlockKind) (q q' φ : Frac) (tl : Array Byte), 0 < s.len.toNat → 0 < n.toNat →
    q'.val ≤ q.val →
    CTriple (Tgt := Tgt) ((inv CI γ e ctx).own ⋆ ((inv CI γ e ctx).held s.ptr s.len.toNat k A S K q q' φ ⋆
        (inv CI γ e ctx).relBytes s.ptr A S K n.toNat s.len.toNat tl))
      (resize ctx s k n ra)
      ((inv CI γ e ctx).rresizePost s.ptr k s.len.toNat n.toNat A S K q q' φ tl)

/-- The whole-region `resize` (`FAllocInv.resize_granted_of`). -/
abbrev ResizeGrantedCt (resize : Ptr → Slice → Nat → BitVec 64 → BitVec 64 → ConcM Tgt Bool) :
    Prop :=
  ∀ (CI : Child) (γ e : Nat) (ctx : Ptr) (s : Slice) (k : Nat) (n ra : BitVec 64) (φ : Frac)
    (bs : Array Byte), s.len.toNat = bs.size → 0 < bs.size → 0 < n.toNat →
    CTriple (Tgt := Tgt) ((inv CI γ e ctx).own ⋆ (inv CI γ e ctx).granted s.ptr k φ bs)
      (resize ctx s k n ra) ((inv CI γ e ctx).resizePost s.ptr k φ bs n.toNat)

/-- `remap`: `resize`, returning `memory.ptr` when it succeeds. -/
abbrev RemapCt (remap : Ptr → Slice → Nat → BitVec 64 → BitVec 64 → ConcM Tgt (Option Ptr)) :
    Prop :=
  ∀ (CI : Child) (γ e : Nat) (ctx : Ptr) (s : Slice) (k : Nat) (n ra : BitVec 64) (φ : Frac)
    (bs : Array Byte), s.len.toNat = bs.size → 0 < bs.size → 0 < n.toNat →
    CTriple (Tgt := Tgt) ((inv CI γ e ctx).own ⋆ (inv CI γ e ctx).granted s.ptr k φ bs)
      (remap ctx s k n ra) ((inv CI γ e ctx).remapPost s.ptr k φ bs n.toNat)

/-- **`countListCapacity`** of a list of whole nodes: the sum of their buffer sizes, which with a
header fits in `2 ^ 63` because the list owns its bytes (`chain_capOf_le`), so the checked `+`
never overflows. In the caller's thread. -/
abbrev CountSpec (count : Option Ptr → MemM (BitVec 64)) : Prop :=
  ∀ (CI : Child) (ns : List NodeV) (x : Option Ptr),
    FTTotalTriple (Chain CI true ns x ⋆ plain) (count x)
      (fun c => ⟪c.toNat = capOf ns ∧ capOf ns + 24 ≤ 2 ^ 63⟫ ⋆ (Chain CI true ns x ⋆ plain))

/-- **`deinit` gives every node of both lists back to the child** (the child's `free` through its
vtable, `CAllocSpec` of the allocator that the vtable selects among the module's allocators
`tables`), and each node's fee back into the reservoir (`Child.cown_refund`). `deinit` takes the
arena by value: its child allocator `⟨cctx, vtp⟩` and its lists' heads. -/
abbrev DeinitCt (tables : AllocTables Tgt)
    (deinit : Ptr → Ptr → Option Ptr → Option Ptr → ConcM Tgt Unit) : Prop :=
  ∀ (CI : Child), CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv →
    ∀ (used fl : Option Ptr),
      CTriple (Tgt := Tgt) (FreeList CI used ⋆ FreeList CI fl ⋆ (CI.cown ⋆ vtR CI.vtp CI.fns.toList ⋆ plain))
        (deinit CI.cctx CI.vtp used fl) (fun _ => CI.cown ⋆ vtR CI.vtp CI.fns.toList ⋆ plain)

/-- `reset(.free_all)` from the released arena (`reset_release`): both lists back to the child,
the list heads empty, and the arena with no node at epoch `e + 1` (`own_empty`). -/
abbrev ResetFreeAllCt (tables : AllocTables Tgt) (reset : Ptr → ConcM Tgt Bool) : Prop :=
  ∀ (CI : Child), CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv →
    ∀ (γ e : Nat) (ctx : Ptr),
      CTriple (Tgt := Tgt) (Released CI γ e ctx ⋆ plain) (reset ctx)
        (fun r => ⟪r = true⟫ ⋆ (own CI γ (e + 1) ctx ⋆ epTok γ (e + 1) Frac.one ⋆ plain))

/-- `reset(.retain_capacity)` from the released arena: every node back to the child except at most
one per list, and what is kept is the arena at epoch `e + 1` (`own_kept`). For every child that
takes requests up to `2 ^ 63` bytes (`FAllocInv.FitsUpTo`). -/
abbrev ResetRetainCt (tables : AllocTables Tgt) (reset : Ptr → ConcM Tgt Bool) : Prop :=
  ∀ (CI : Child), CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv →
    CI.FitsUpTo (2 ^ 63) 3 → ∀ (γ e : Nat) (ctx : Ptr),
      CTriple (Tgt := Tgt) (Released CI γ e ctx ⋆ plain) (reset ctx)
        (fun _ => own CI γ (e + 1) ctx ⋆ epTok γ (e + 1) Frac.one ⋆ plain)

/-- `reset(.retain_with_limit l)` from the released arena, for every limit `l` (`ResetRetainCt`;
a limit of `0` is `free_all`'s path). -/
abbrev ResetLimitCt (tables : AllocTables Tgt) (reset : Ptr → BitVec 64 → ConcM Tgt Bool) :
    Prop :=
  ∀ (CI : Child), CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv →
    CI.FitsUpTo (2 ^ 63) 3 → ∀ (γ e : Nat) (ctx : Ptr) (l : BitVec 64),
      CTriple (Tgt := Tgt) (Released CI γ e ctx ⋆ plain) (reset ctx l)
        (fun _ => own CI γ (e + 1) ctx ⋆ epTok γ (e + 1) Frac.one ⋆ plain)

/-- **The whole-region `resize` from the refined one** (`FAllocInv.resize_granted_of`), for every
`resize` that meets the refined contract. -/
theorem resize_granted_of {resize : Ptr → Slice → Nat → BitVec 64 → BitVec 64 → ConcM Tgt Bool}
    (h : ResizeCt resize) : ResizeGrantedCt resize :=
  fun CI γ e ctx s k n ra φ bs hlen hpos hn =>
    (inv CI γ e ctx).resize_granted_gen (T := CTriple) (fun h hp => CTriple.pre h hp)
      (fun h => CTriple.frame h) (fun h => CTriple.ex h) (fun h hu => CTriple.eupd_post h hu)
      (fun A S K q q' tl h1 _ => h CI γ e ctx s k n ra A S K q q' φ tl (by omega) hn h1) hlen

/-- The lists that `deinit` has not given back yet, from index `k` of `[used_list, free_list]`. -/
def Lists9 (CI : Child) (used fl : Option Ptr) (k : BitVec 64) : FAssn :=
  if k = 0 then FreeList CI used ⋆ FreeList CI fl else if k = 1 then FreeList CI fl else emp

/-! ## A translation's code -/

/-- **The arena in one translation**: the module's allocators (`tables`, the entries that an
indirect call through the child's vtable can reach), its entries `free`, `resize`, `remap`
(alignment by its log2), `countListCapacity`, `deinit` (the arena by value: child context and
vtable, the lists' heads) and `reset` in each mode, each with its contract, which the
translation's walk proves. -/
structure ArenaCode (Tgt : Type) where
  tables : AllocTables Tgt
  free : Ptr → Slice → Nat → BitVec 64 → ConcM Tgt Unit
  resize : Ptr → Slice → Nat → BitVec 64 → BitVec 64 → ConcM Tgt Bool
  remap : Ptr → Slice → Nat → BitVec 64 → BitVec 64 → ConcM Tgt (Option Ptr)
  count : Option Ptr → MemM (BitVec 64)
  deinit : Ptr → Ptr → Option Ptr → Option Ptr → ConcM Tgt Unit
  resetFreeAll : Ptr → ConcM Tgt Bool
  resetRetain : Ptr → ConcM Tgt Bool
  resetLimit : Ptr → BitVec 64 → ConcM Tgt Bool
  free_ct : FreeCt free
  resize_ct : ResizeCt resize
  remap_ct : RemapCt remap
  count_spec : CountSpec count
  deinit_ct : DeinitCt tables deinit
  reset_free_all_ct : ResetFreeAllCt tables resetFreeAll
  reset_retain_capacity_ct : ResetRetainCt tables resetRetain
  reset_retain_with_limit_ct : ResetLimitCt tables resetLimit

namespace ArenaCode

variable (C : ArenaCode Tgt)

/-! ## `free`, `resize` and `remap` against `FAllocSpec` -/

/-- **`free` meets `FAllocSpec`'s `free` field** for the arena invariant at every epoch, every
child `CI` (`Child`), and every depth of the one-thread reading (`Sched.soloRun`). -/
theorem free_spec (CI : Child) (γ e : Nat) (ctx : Ptr) (fuel : Nat) (s : Slice) (k : Nat)
    (ra : BitVec 64) (φ : Frac) (bs : Array Byte) (hlen : s.len.toNat = bs.size)
    (hpos : 0 < bs.size) :
    FLogic.partial.T ((inv CI γ e ctx).own ⋆ (inv CI γ e ctx).granted s.ptr k φ bs)
      (Sched.soloRun fuel (C.free ctx s k ra))
      (fun _ => (inv CI γ e ctx).own ⋆ (inv CI γ e ctx).fee φ) :=
  (C.free_ct CI γ e ctx s k ra φ bs hlen hpos).toSolo fuel

/-- **`resize` meets `FAllocSpec`'s refined `resize` field** for the arena invariant at every
epoch, every child `CI`, and every depth of the one-thread reading. -/
theorem resize_spec (CI : Child) (γ e : Nat) (ctx : Ptr) (fuel : Nat) (s : Slice) (k : Nat)
    (n ra : BitVec 64) (A S : Nat) (K : BlockKind) (q q' φ : Frac) (tl : Array Byte)
    (hpos : 0 < s.len.toNat) (hn : 0 < n.toNat) (hq : q'.val ≤ q.val) :
    FLogic.partial.T ((inv CI γ e ctx).own ⋆ ((inv CI γ e ctx).held s.ptr s.len.toNat k A S K q q' φ ⋆
        (inv CI γ e ctx).relBytes s.ptr A S K n.toNat s.len.toNat tl))
      (Sched.soloRun fuel (C.resize ctx s k n ra))
      ((inv CI γ e ctx).rresizePost s.ptr k s.len.toNat n.toNat A S K q q' φ tl) :=
  (C.resize_ct CI γ e ctx s k n ra A S K q q' φ tl hpos hn hq).toSolo fuel

/-- **`remap` meets `FAllocSpec`'s `remap` field.** -/
theorem remap_spec (CI : Child) (γ e : Nat) (ctx : Ptr) (fuel : Nat) (s : Slice) (k : Nat)
    (n ra : BitVec 64) (φ : Frac) (bs : Array Byte) (hlen : s.len.toNat = bs.size)
    (hpos : 0 < bs.size) (hn : 0 < n.toNat) :
    FLogic.partial.T ((inv CI γ e ctx).own ⋆ (inv CI γ e ctx).granted s.ptr k φ bs)
      (Sched.soloRun fuel (C.remap ctx s k n ra))
      ((inv CI γ e ctx).remapPost s.ptr k φ bs n.toNat) :=
  (C.remap_ct CI γ e ctx s k n ra φ bs hlen hpos hn).toSolo fuel

/-! ## `reset` -/

section Reset

variable (CI : Child) (h : CAllocSpec (CVTable.dispatch C.tables CI.fns) CI.cctx CI.toFAllocInv)

include h

/-- **`reset(.free_all)` meets the reset contract**: from the arena's state at epoch `e` and the
whole epoch token (no grant outstanding), the arena's state at epoch `e + 1` and that epoch's
whole token; every node is back with the child. -/
theorem reset_free_all_spec (γ e : Nat) (ctx : Ptr) :
    CTriple (Tgt := Tgt) ((inv CI γ e ctx).own ⋆ epTok γ e Frac.one ⋆ plain) (C.resetFreeAll ctx)
      (fun r => ⟪r = true⟫ ⋆ ((inv CI γ (e + 1) ctx).own ⋆ epTok γ (e + 1) Frac.one ⋆ plain)) :=
  CTriple.eupd (EUpd.of_imp fun _ h => sep_assoc' h) <|
    CTriple.eupd (reset_release CI γ e ctx).frame (C.reset_free_all_ct CI h γ e ctx)

/-- **(M01) `reset(.free_all)` ends exactly the arena's allocations.** Every resource `F` of the
caller (another allocator's grants and state, stack and global buffers, other threads' shares)
is kept unchanged, and no grant of the arena survives: the precondition has the whole epoch
token, which no client holds next to a grant (`granted_epTok_false`), and a token names its epoch
(`inv`'s `tok`), so one of epoch `e` is no token of the arena at epoch `e + 1`, whose `free`,
`resize` and `remap` take only tokens of their own epoch (`granted_in_node`). -/
theorem reset_free_all_frame (γ e : Nat) (ctx : Ptr) (F : FAssn) :
    CTriple (Tgt := Tgt) (((inv CI γ e ctx).own ⋆ epTok γ e Frac.one ⋆ plain) ⋆ F)
      (C.resetFreeAll ctx)
      (fun r => (⟪r = true⟫ ⋆ ((inv CI γ (e + 1) ctx).own ⋆ epTok γ (e + 1) Frac.one ⋆ plain)) ⋆ F) :=
  (C.reset_free_all_spec CI h γ e ctx).frame

variable (hfit : CI.FitsUpTo (2 ^ 63) 3)

include hfit

/-- **`reset(.retain_capacity)` meets the reset contract** (`reset_free_all_spec`): from the
arena's state at epoch `e` and the whole epoch token, the arena's state at epoch `e + 1` and that
epoch's whole token, as for `free_all`. The statement is the ownership contract only: the
capacity kept, and its relation to the limit, is not stated (`Kept`'s `sz` is existential; ledger
`arena-retained-capacity`). Inside, the walk gives every node back to the child except at most
one per list. The result (`false` when the child had no room for a kept node) is a capacity hint,
not part of the contract. For every child that takes requests up to `2 ^ 63` bytes (`hfit`). -/
theorem reset_retain_capacity_spec (γ e : Nat) (ctx : Ptr) :
    CTriple (Tgt := Tgt) ((inv CI γ e ctx).own ⋆ epTok γ e Frac.one ⋆ plain) (C.resetRetain ctx)
      (fun _ => (inv CI γ (e + 1) ctx).own ⋆ epTok γ (e + 1) Frac.one ⋆ plain) :=
  CTriple.eupd (EUpd.of_imp fun _ h => sep_assoc' h) <|
    CTriple.eupd (reset_release CI γ e ctx).frame (C.reset_retain_capacity_ct CI h hfit γ e ctx)

/-- **`reset(.retain_with_limit l)` meets the reset contract**, for every limit `l`
(`reset_retain_capacity_spec`). -/
theorem reset_retain_with_limit_spec (γ e : Nat) (ctx : Ptr) (l : BitVec 64) :
    CTriple (Tgt := Tgt) ((inv CI γ e ctx).own ⋆ epTok γ e Frac.one ⋆ plain) (C.resetLimit ctx l)
      (fun _ => (inv CI γ (e + 1) ctx).own ⋆ epTok γ (e + 1) Frac.one ⋆ plain) :=
  CTriple.eupd (EUpd.of_imp fun _ h => sep_assoc' h) <|
    CTriple.eupd (reset_release CI γ e ctx).frame (C.reset_retain_with_limit_ct CI h hfit γ e ctx l)

end Reset

end ArenaCode

end AllocArena
