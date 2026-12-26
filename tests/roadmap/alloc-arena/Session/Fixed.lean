import AllocArena.Core
import ArenaSpecFixed.Walk
import ZigLean.Sep.Alloc.AllocBridge
import ZigLean.Sep.Iface.AllocHolding

/-!
# The module's `FixedBufferAllocator` meets the allocator contract

The arena's child in `session.zig`, and a scope of its own there: the entries of `std.heap.FixedBufferAllocator`
that this module translates (`AllocArena/ArenaFixedLinux.lean`, a copy with its own ids), over the generated
invariant (`AllocArena/Inv.lean`), as `AllocFba/Full.lean` and `AllocFba/Threads.lean` prove them for the
copy of the allocator's own fixture.
-/

namespace Session.Fixed

open Zig Zig.FAssn AllocArena.ArenaFixedLinux AllocArena.ArenaSpecFixed

/-- The invariant of the allocator struct at `ctx` over the buffer `N` (generated). -/
abbrev finv := AllocArena.ArenaLinux.heap_FixedBufferAllocator.inv
abbrev hdr := AllocArena.ArenaLinux.heap_FixedBufferAllocator.hdr

/-- The entries. -/
def impl : RawVTable where
  alloc c n k ra := heap_FixedBufferAllocator_alloc c n (al k) ra
  resize c s k n ra := heap_FixedBufferAllocator_resize c s (al k) n ra
  remap c s k n ra := heap_FixedBufferAllocator_remap c s (al k) n ra
  free c s k ra := heap_FixedBufferAllocator_free c s (al k) ra

/-- The vtable, by this module's ids (`tables`). -/
def fns : VTableFns := ⟨⟨some 8, 0⟩, ⟨some 9, 0⟩, ⟨some 10, 0⟩, ⟨some 11, 0⟩⟩

variable (ctx : Ptr) (N : BumpBuf) (γ e : Nat)

theorem alloc_ct (n : BitVec 64) (k : Nat) (ra : BitVec 64)
    (φ : Frac) (hn : 0 < n.toNat) (hk : k < 64) (hfit : (finv ctx N γ e).fits n.toNat k) :
    FTTotalTriple ((finv ctx N γ e).own ⋆ (finv ctx N γ e).fee φ) (impl.alloc ctx n k ra)
      ((finv ctx N γ e).allocPost n.toNat k φ) := by fsym

/-- The invariant's state when the index word holds `i`: `(finv ctx N γ e).own` is `∃ i, stateAt ctx N γ e i`. -/
abbrev stateAt (i : BitVec 64) : FAssn := hdr ctx N i ⋆ bump none N γ e i.toNat

/-- **`alloc` succeeds when the request has room behind the index `i`**, whatever the padding (less than `2 ^ k`
bytes): the bound of the bump ledger, which the contract `CAllocSpec.alloc` does not say. -/
theorem alloc_room (i n : BitVec 64) (k : Nat) (ra : BitVec 64) (φ : Frac) (hn : 0 < n.toNat) (hk : k < 64)
    (hfit : (finv ctx N γ e).fits n.toNat k) (hroom : i.toNat + 2 ^ k + n.toNat ≤ N.cap + 1) :
    FTTotalTriple (stateAt ctx N γ e i ⋆ (finv ctx N γ e).fee φ) (impl.alloc ctx n k ra)
      (fun r => ⟪r ≠ none⟫ ⋆ (finv ctx N γ e).allocPost n.toNat k φ r) := by
  have := Nat.two_pow_pos k
  fsym

theorem resize_ct (s : Slice) (k : Nat) (n ra : BitVec 64)
    (A S : Nat) (K : BlockKind) (q q' φ : Frac) (tl : Array Byte) (hk : k < 64) (hn : 0 < n.toNat)
    (hfit : (finv ctx N γ e).fits n.toNat k) (hpos : 0 < s.len.toNat) (hq : q'.val ≤ q.val) :
    FTTotalTriple ((finv ctx N γ e).own ⋆ ((finv ctx N γ e).held s.ptr s.len.toNat k A S K q q' φ ⋆
      (finv ctx N γ e).relBytes s.ptr A S K n.toNat s.len.toNat tl))
      (impl.resize ctx s k n ra)
      ((finv ctx N γ e).rresizePost s.ptr k s.len.toNat n.toNat A S K q q' φ tl) := by fsym

theorem remap_ct (s : Slice) (k : Nat) (n ra : BitVec 64)
    (φ : Frac) (bs : Array Byte) (hk : k < 64) (hn : 0 < n.toNat) (hfit : (finv ctx N γ e).fits n.toNat k)
    (hlen : s.len.toNat = bs.size) (hpos : 0 < bs.size) :
    FTTotalTriple ((finv ctx N γ e).own ⋆ (finv ctx N γ e).granted s.ptr k φ bs) (impl.remap ctx s k n ra)
      ((finv ctx N γ e).remapPost s.ptr k φ bs n.toNat) := by fsym

theorem free_ct (s : Slice) (k : Nat) (ra : BitVec 64)
    (φ : Frac) (bs : Array Byte) (hlen : s.len.toNat = bs.size) (hpos : 0 < bs.size) :
    FTTotalTriple ((finv ctx N γ e).own ⋆ (finv ctx N γ e).granted s.ptr k φ bs) (impl.free ctx s k ra)
      (fun _ => ((finv ctx N γ e).own ⋆ (finv ctx N γ e).fee φ) ⋆ (finv ctx N γ e).freed s.ptr) := by fsym

theorem cAllocSpec : CAllocSpec (CVTable.ofRaw (Tgt := Tgt) impl) ctx (finv ctx N γ e) :=
  CAllocSpec.ofRaw
    (fun len k ra φ h1 h2 h3 => (alloc_ct ctx N γ e len k ra φ h1 h2 h3).toPartial)
    (fun s k n ra A S K q q' φ tl h1 h2 h3 h4 h5 _ =>
      (resize_ct ctx N γ e s k n ra A S K q q' φ tl h1 h2 h3 h4 h5).toPartial)
    (fun s k n ra φ bs h1 h2 h3 h4 h5 => (remap_ct ctx N γ e s k n ra φ bs h1 h2 h3 h4 h5).toPartial)
    (fun s k ra φ bs _ h2 h3 => (free_ct ctx N γ e s k ra φ bs h2 h3).toPartial)

/-- `alloc_room` through the vtable: the form in which a client calls it (`CAllocSpec.alloc`). -/
theorem alloc_room_dispatch (i n : BitVec 64) (k : Nat) (ra : BitVec 64) (φ : Frac) (hn : 0 < n.toNat) (hk : k < 64)
    (hfit : (finv ctx N γ e).fits n.toNat k) (hroom : i.toNat + 2 ^ k + n.toNat ≤ N.cap + 1) :
    CTriple (stateAt ctx N γ e i ⋆ (finv ctx N γ e).fee φ) ((CVTable.dispatch tables fns).alloc ctx n k ra)
      (fun r => ⟪r ≠ none⟫ ⋆ (finv ctx N γ e).allocPost n.toNat k φ r) := by
  rw [CVTable.dispatch_of_selects (t := tables) (fns := fns) (impl := CVTable.ofRaw impl) ⟨rfl, rfl, rfl, rfl⟩]
  exact CTriple.liftMem (alloc_room ctx N γ e i n k ra φ hn hk hfit hroom).toPartial

/-- **The fixed buffer meets the allocator contract through its vtable.** -/
theorem cAllocSpec_dispatch : CAllocSpec (CVTable.dispatch tables fns) ctx (finv ctx N γ e) :=
  .dispatch (impl := CVTable.ofRaw impl) ⟨rfl, rfl, rfl, rfl⟩ (cAllocSpec ctx N γ e)

theorem reset_ct : FTTotalTriple ((finv ctx N γ e).own ⋆ epTok γ e Frac.one) (session_fixedReset ctx)
    (fun _ => (finv ctx N γ (e + 1)).own ⋆ epTok γ (e + 1) Frac.one) := by
  unfold session_fixedReset
  fsym

theorem deinit_ct {P : FAssn} : FTTotalTriple P (session_fixedDeinit ctx) (fun _ => P) := by
  unfold session_fixedDeinit
  fsym

end Session.Fixed
