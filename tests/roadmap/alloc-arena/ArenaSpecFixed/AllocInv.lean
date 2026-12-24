import ArenaSpecFixed.Retain

/-!
# `ArenaSpecFixed`: `alloc`'s pure helpers and the state between its parts
-/

namespace AllocArena.ArenaSpecFixed

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaFixedLinux

/-- A live block's part lies below `2 ^ 63` in the address space. -/
theorem live_end {b : BlockId} {A l k₀ k : Nat} {P : FAssn} (ha : AddrOf b A P) (hl : Live b l k₀ P) (hr : Reaches b k P) :
    MemFacts P (A + k ≤ 2 ^ 63) := fun m r rF hh hp hs => by
  obtain ⟨b1, h1, rfl⟩ := ha m r rF hh hp
  obtain ⟨b2, h2, hlive, -⟩ := hl m r rF hh hp
  obtain ⟨b3, h3, hk⟩ := hr m r rF hh hp
  cases h1.symm.trans h2
  cases h1.symm.trans h3
  have := hs.2.2.2 b b1 h1 hlive
  omega

/-- The size of a node for `m` bytes: rounded down to even. -/
def SizePost (m : Nat) : Option (BitVec 64) → FAssn
  | none => ⟪2 ^ 64 ≤ m⟫
  | some r => ⟪r.toNat = m - m % 2⟫

theorem nodeSizeFor_spec (a n : BitVec 64) :
    FTotalTriple emp (StateT.lift (heap_ArenaAllocator_nodeSizeFor a n) : MemM _) (SizePost (a.toNat + n.toNat + 1)) := by
  unfold heap_ArenaAllocator_nodeSizeFor
  fsym

theorem alignedIndex_spec {P : FAssn} {b : BlockId} {A l k₀ m : Nat} (p : Ptr) (i : BitVec 64) (k : Nat) (hk : k < 64)
    (hb : p.block = some b) (h0 : 0 ≤ p.off) (ha : AddrOf b A P) (hl : Live b l k₀ P)
    (hr : Reaches b m P) (hm : p.off.toNat + i.toNat ≤ m) :
    FTTotalTriple P (heap_ArenaAllocator_alignedIndex p i ⟨BitVec.ofNat 6 k⟩)
      (fun r => ⟪i.toNat ≤ r.toNat ∧ r.toNat < i.toNat + 2 ^ k ∧ (A + p.off.toNat + r.toNat) % 2 ^ k = 0⟫ ⋆ P) := by
  refine FTTotalTriple.eupd (live_end ha hl hr).eupd (FTTotalTriple.lift fun hA => ?_)
  have h2 : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  unfold heap_ArenaAllocator_alignedIndex
  fsym [FTTotalTriple.ptrAddr_of hb ha]

/-- The body of a function cut at a bind of its locals. -/
theorem cut {σ α β : Type} {P : FAssn} {x : CM Tgt σ α} {f : α → CM Tgt σ β} {s : σ} {S : β × σ → FAssn}
    (Q : α × σ → FAssn) (hx : CTriple P (x.run s) Q) (hf : ∀ r, CTriple (Q r) ((f r.1).run r.2) S) :
    CTriple P ((x >>= f).run s) S := by
  rw [StateT.run_bind]; exact CTriple.bind hx hf

/-- The largest node that `alloc` of `len` bytes at alignment `2 ^ k` asks the child for (the first node has
at most `2 ^ 63` bytes). -/
def need (len k : Nat) : Nat := (2 ^ 63 + 2 ^ k + len + 42) * 3 / 2

section Alloc

variable (CI : ChildAlloc) (γ e : Nat) (ctx : Ptr)

/-- **The used nodes** from the head `u` with the ledger, and the caller's fee. One atom: a part that leaves the
used list alone carries it; `upper_open` and `upper_fold` open and close it. -/
@[fsym_atom] def Upper (φ : Frac) (u : Option Ptr) : FAssn :=
  FAssn.ex fun cu : Nat => node.Used CI γ e cu u ⋆ epFee γ e φ

theorem upper_fold {φ : Frac} {cu : Nat} {u : Option Ptr} :
    EUpd (node.Used CI γ e cu u ⋆ epFee γ e φ) (Upper CI γ e φ u) := EUpd.of_imp fun _ h => ⟨cu, h⟩

/-- What the walk of the free list leaves alone: the child, the used nodes, the caller's fee. -/
def Rest (φ : Frac) (u : Option Ptr) : FAssn :=
  (CI.cown ⋆ vtR CI.vtp CI.fns.toList) ⋆ (Upper CI γ e φ u ⋆ plain)

/-- The arena with the list heads `u` and `f`, and the caller's fee. -/
def At (φ : Frac) (u f : Option Ptr) : FAssn :=
  FAssn.ex fun cf : Nat => mem CI ctx u f ⋆ (node.ChainC CI f cf ⋆ Rest CI γ e φ u)

/-- The state at the top of `loop31`: no new node yet. -/
def Inv31 (φ : Frac) (s : heap_ArenaAllocator_allocLocals) : FAssn :=
  FAssn.ex fun f : Option Ptr => ⟪s.cur_new_node = none⟫ ⋆ At CI γ e ctx φ s.cur_first_node f

/-- The state between the parts of the body: the first node is in the locals with its capacity. -/
def Mid (φ : Frac) (s : heap_ArenaAllocator_allocLocals) : FAssn :=
  FAssn.ex fun f : Option Ptr => ⟪s.cur_new_node = none ∧ s.local34.toNat + 24 ≤ 2 ^ 63⟫ ⋆ At CI γ e ctx φ s.local33 f

/-- What a part of the body leaves: `alloc`'s result, or the state for the next part. -/
def Part (len k : Nat) (φ : Frac) : heap_ArenaAllocator_allocExit × heap_ArenaAllocator_allocLocals → FAssn
  | (.ret v, _) => (inv CI γ e ctx).allocPost len k φ v ⋆ plain
  | (.br35, s) | (.br151, s) | (.br350, s) => Mid CI γ e ctx φ s
  | _ => ⟪False⟫

end Alloc

end AllocArena.ArenaSpecFixed
