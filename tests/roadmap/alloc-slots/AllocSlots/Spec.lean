import AllocSlots.Impl
import ZigLean.Sep.Fsym.AutoAll

/-!
# `Pool` against the allocator contract

`Pool` has no child, so its entries are proved with no allocator assumed.

* **The policy.** `alloc_at`, `resize_at`, `remap_at` and `free_at` start from an exact state: the `c` slots that
  were cut and the addresses `fs` of the free ones. A request that fits takes the slot that came back last, else the
  first one that was never used (`Took`); it is refused only when every slot is out. A request that no slot fits is
  refused, and a refusal leaves the state as it was. A freed slot is the next one to be handed out.
* **The contract.** The entries over the invariant forget the state (`FTTotalTriple.slot_any`). They are
  `cAllocSpec_total`; `cAllocSpec_dispatch_total` is the contract of the calls through `Pool`'s own vtable, and
  `fallocSpec_total` the one of a sequential caller. The partial contracts follow.
* **Creation.** `cAllocSpec.creation`: `allocator` on an initialized struct makes the state with every slot fresh.
-/

namespace AllocSlots

open Zig Zig.FAssn Gen Gen.Pool

/-- The requests that a slot fits: at most 16 bytes, aligned to at most 8. -/
abbrev Fits (n k : Nat) : Prop := n ≤ 16 ∧ 2 ^ k ≤ 8

/-- The state `d`, `gs` after a request that takes the slot `p` when `c` slots were cut and `fs` were free. -/
def Took (N : BumpBuf) (c : Nat) (fs : List Ptr) (p : Ptr) (d : Nat) (gs : List Ptr) : Prop :=
  match fs with
  | [] => p.block = N.ptr.block ∧ p.off = N.ptr.off + ((16 * c : Nat) : Int) ∧ d = c + 1 ∧ gs = []
  | f :: fs => p = f ∧ d = c ∧ gs = fs

section Entries

variable (ctx : Ptr) (N : BumpBuf) (m : BitVec 64)

section Exact

variable (c : Nat) (fs : List Ptr)

/-- The invariant of the `Pool` in the state with `c` slots cut and the slots `fs` free. -/
abbrev At : FAllocInv := invAt ctx N m fun d gs => d = c ∧ gs = fs

set_option maxHeartbeats 1600000 in
/-- **`alloc`**, exactly. -/
theorem alloc_at (len : BitVec 64) (k : Nat) (ra : BitVec 64) (φ : Frac) (hk : k < 64) :
    FTTotalTriple ((At ctx N m c fs).own ⋆ (inv ctx N m).fee φ) (vt.alloc ctx len k ra)
      (fun r => match r with
        | none => ⟪¬ Fits len.toNat k ∨ fs = [] ∧ c = m.toNat⟫ ⋆ (At ctx N m c fs).allocPost len.toNat k φ none
        | some p => ⟪Fits len.toNat k⟫ ⋆
            (invAt ctx N m fun d gs => Took N c fs p d gs).allocPost len.toNat k φ (some p)) := by
  cases fs <;> simp only [Took, reduceCtorEq, true_and, false_and, or_false] <;> fsym

/-- **`resize`**, exactly: in place, whenever the slot holds the new length. -/
theorem resize_at (s : Slice) (k : Nat) (n ra : BitVec 64) (A S : Nat) (K : BlockKind) (q q' φ : Frac)
    (tl : Array Byte) (hk : k < 64) (hn : 0 < n.toNat) (hpos : 0 < s.len.toNat) :
    FTTotalTriple ((At ctx N m c fs).own ⋆ ((inv ctx N m).held s.ptr s.len.toNat k A S K q q' φ ⋆
        (inv ctx N m).relBytes s.ptr A S K n.toNat s.len.toNat tl)) (vt.resize ctx s k n ra)
      (fun r => ⟪r = true ↔ Fits n.toNat k⟫ ⋆
        (At ctx N m c fs).rresizePost s.ptr k s.len.toNat n.toNat A S K q q' φ tl r) := by
  rcases Nat.lt_trichotomy n.toNat s.len.toNat with h | h | h <;> fsym

set_option maxHeartbeats 1600000 in
/-- **`remap`**, exactly: as `resize`, so a grant never moves. -/
theorem remap_at (s : Slice) (k : Nat) (n ra : BitVec 64) (φ : Frac) (bs : Array Byte) (hk : k < 64)
    (hn : 0 < n.toNat) (hlen : s.len.toNat = bs.size) (hpos : 0 < bs.size) :
    FTTotalTriple ((At ctx N m c fs).own ⋆ (inv ctx N m).granted s.ptr k φ bs) (vt.remap ctx s k n ra)
      (fun r => ⟪r = if Fits n.toNat k then some s.ptr else none⟫ ⋆
        (At ctx N m c fs).remapPost s.ptr k φ bs n.toNat r) := by
  rcases Nat.lt_trichotomy n.toNat bs.size with h | h | h <;> fsym

/-- **`free`**, exactly: the slot is the next one to be handed out. -/
theorem free_at (s : Slice) (k : Nat) (ra : BitVec 64) (φ : Frac) (bs : Array Byte) :
    FTTotalTriple ((At ctx N m c fs).own ⋆ (inv ctx N m).granted s.ptr k φ bs) (vt.free ctx s k ra)
      (fun _ => ((At ctx N m c (s.ptr :: fs)).own ⋆ (inv ctx N m).fee φ) ⋆ (inv ctx N m).freed s.ptr) :=
  FTTotalTriple.eupd (EUpd.frameL slotInvAt.granted_back) (by fsym)

end Exact

/-! ## The contract -/

theorem alloc_spec (len : BitVec 64) (k : Nat) (ra : BitVec 64) (φ : Frac) (hk : k < 64) :
    FTTotalTriple ((inv ctx N m).own ⋆ (inv ctx N m).fee φ) (vt.alloc ctx len k ra)
      ((inv ctx N m).allocPost len.toNat k φ) :=
  .slot_any (fun c fs => alloc_at ctx N m c fs len k ra φ hk) fun _ _ r _ h => by
    cases r <;> exact sep_mono_left (fun _ => slotInvAt.any) (sep_lift.mp h).2

theorem resize_spec (s : Slice) (k : Nat) (n ra : BitVec 64) (A S : Nat) (K : BlockKind) (q q' φ : Frac)
    (tl : Array Byte) (hk : k < 64) (hn : 0 < n.toNat) (hpos : 0 < s.len.toNat) :
    FTTotalTriple ((inv ctx N m).own ⋆ ((inv ctx N m).held s.ptr s.len.toNat k A S K q q' φ ⋆
        (inv ctx N m).relBytes s.ptr A S K n.toNat s.len.toNat tl)) (vt.resize ctx s k n ra)
      ((inv ctx N m).rresizePost s.ptr k s.len.toNat n.toNat A S K q q' φ tl) :=
  .slot_any (fun c fs => resize_at ctx N m c fs s k n ra A S K q q' φ tl hk hn hpos) fun _ _ r _ h => by
    cases r <;> exact sep_mono_left (fun _ => slotInvAt.any) (sep_lift.mp h).2

theorem remap_spec (s : Slice) (k : Nat) (n ra : BitVec 64) (φ : Frac) (bs : Array Byte) (hk : k < 64)
    (hn : 0 < n.toNat) (hlen : s.len.toNat = bs.size) (hpos : 0 < bs.size) :
    FTTotalTriple ((inv ctx N m).own ⋆ (inv ctx N m).granted s.ptr k φ bs) (vt.remap ctx s k n ra)
      ((inv ctx N m).remapPost s.ptr k φ bs n.toNat) :=
  .slot_any (fun c fs => remap_at ctx N m c fs s k n ra φ bs hk hn hlen hpos) fun _ _ r _ h => by
    cases r <;> exact sep_mono_left (fun _ => slotInvAt.any) (sep_lift.mp h).2

theorem free_spec (s : Slice) (k : Nat) (ra : BitVec 64) (φ : Frac) (bs : Array Byte) :
    FTTotalTriple ((inv ctx N m).own ⋆ (inv ctx N m).granted s.ptr k φ bs) (vt.free ctx s k ra)
      (fun _ => ((inv ctx N m).own ⋆ (inv ctx N m).fee φ) ⋆ (inv ctx N m).freed s.ptr) :=
  .slot_any (fun c fs => free_at ctx N m c fs s k ra φ bs) fun _ _ _ _ =>
    sep_mono_left fun _ => sep_mono_left fun _ => slotInvAt.any

/-- **`Pool` meets the total allocator contract**, with no allocator below it: no entry stops. -/
theorem cAllocSpec_total {Tgt : Type} : CAllocSpec ((CVTable.ofRaw vt : CVTable Tgt).deadline 0) ctx (inv ctx N m) :=
  .ofRaw_deadline (fun len k ra φ _ h2 _ => alloc_spec ctx N m len k ra φ h2)
    (fun s k n ra A S K q q' φ tl h1 h2 _ h4 _ _ => resize_spec ctx N m s k n ra A S K q q' φ tl h1 h2 h4)
    (fun s k n ra φ bs h1 h2 _ h4 h5 => remap_spec ctx N m s k n ra φ bs h1 h2 h4 h5)
    (fun s k ra φ bs _ _ _ => free_spec ctx N m s k ra φ bs)

/-- The partial contract. -/
theorem cAllocSpec {Tgt : Type} : CAllocSpec (CVTable.ofRaw vt : CVTable Tgt) ctx (inv ctx N m) :=
  (cAllocSpec_total ctx N m).of_deadline

/-- The total contract through `Pool`'s vtable. -/
theorem cAllocSpec_dispatch_total [Ext] :
    CAllocSpec ((CVTable.dispatch tables fns).deadline 0) ctx (inv ctx N m) :=
  .dispatch_deadline (impl := CVTable.ofRaw vt) selects (cAllocSpec_total ctx N m)

/-- The partial contract through `Pool`'s vtable. -/
theorem cAllocSpec_dispatch [Ext] : CAllocSpec (CVTable.dispatch tables fns) ctx (inv ctx N m) :=
  (cAllocSpec_dispatch_total ctx N m).of_deadline

/-- **`FAllocSpec` in the total logic**: the entries for a sequential caller. -/
theorem fallocSpec_total : FAllocSpec FLogic.total vt ctx (inv ctx N m) where
  alloc len k ra φ _ h2 _ := (alloc_spec ctx N m len k ra φ h2).toFTotalTriple
  resize s k n ra A S K q q' φ tl h1 h2 _ h4 _ _ :=
    (resize_spec ctx N m s k n ra A S K q q' φ tl h1 h2 h4).toFTotalTriple
  remap s k n ra φ bs h1 h2 _ h4 h5 := (remap_spec ctx N m s k n ra φ bs h1 h2 h4 h5).toFTotalTriple
  free s k ra φ bs _ _ _ := (free_spec ctx N m s k ra φ bs).toFTotalTriple

/-- The same in the partial logic. -/
theorem fallocSpec : FAllocSpec FLogic.partial vt ctx (inv ctx N m) := (fallocSpec_total ctx N m).toPartial

end Entries

/-! ## Creation -/

/-- `Pool`'s vtable: global 0. -/
abbrev vtp : Ptr := ⟨some 0, 0⟩

/-- What a new `Pool` at `ctx` starts from: the struct that `init` returns, and the slots' region of the held block
`b` with its claim. -/
def fresh (ctx : Ptr) (N : BumpBuf) (m : BitVec 64) (b : BlockId) (q : Frac) (a : Nat) (bs : Array Byte) : FAssn :=
  mem ctx N m 0 none ⋆ (known b N.A ⋆ (pshare N.ptr q N.fin none ⋆
    (up (regionIn N.ptr N.A N.S N.K a bs) ⋆ pclaim N.ptr N.ptr.off.toNat N.fin none)))

section Creation

variable (ctx : Ptr) (N : BumpBuf) (m : BitVec 64) (b : BlockId) (q : Frac) (a : Nat) (bs : Array Byte)
  (hN : N.Slots 16 3) (hb : N.ptr.block = some b) (hs : bs.size = N.cap)
include hN hb hs

/-- **`allocator()` of an initialized struct** over slots that the caller owns: the `Allocator` over this struct and
the generated vtable, and the state with no slot cut and none free. -/
theorem allocator_init : FTTotalTriple (fresh ctx N m b q a bs) (Pool_allocator ctx)
    (fun r => ⟪r = (⟨ctx, vtp⟩ : mem_Allocator)⟫ ⋆ (At ctx N m 0 []).own) := by
  refine FTTotalTriple.eupd (P' := (At ctx N m 0 []).own) (slotInv_start hN hb hs) ?_
  fsym

/-- **Creation** (`FAllocInv.creationPost`). -/
theorem cAllocSpec.creation : FTotalTriple (fresh ctx N m b q a bs) (Pool_allocator ctx)
    (fun _ => (inv ctx N m).creationPost) :=
  FTotalTriple.eupd_post (allocator_init ctx N m b q a bs hN hb hs).toFTotalTriple fun _ =>
    EUpd.lift fun _ => EUpd.trans (EUpd.of_imp fun _ => slotInvAt.any) slotInv_create

end Creation

end AllocSlots
