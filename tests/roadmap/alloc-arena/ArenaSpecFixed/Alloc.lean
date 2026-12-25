import ArenaSpecFixed.AllocFree
import ArenaSpecFixed.AllocHead

/-!
# `ArenaSpecFixed`: `alloc`'s walk
-/

namespace AllocArena.ArenaSpecFixed

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaFixedLinux NodeLayout

section Alloc

attribute [local fsym_atom] listSeg NodeLayout.Ends NodeLayout.Before NodeLayout.After

variable (CI : ChildAlloc) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)
  (γ e : Nat) (ctx : Ptr)
/-- The chosen node in the locals: the list is off the arena's word, with the node at `local360` after the nodes that end at
`p` and before those that end at `z`; `ψ` says what is known of it. The node is told by its parts, which `resize` changes one by one. -/
def Chosen (ψ : ChildNode → Prop) (φ : Frac) (s : heap_ArenaAllocator_allocLocals) : FAssn :=
  FAssn.ex fun N : Ptr => FAssn.ex fun A : Nat => FAssn.ex fun Sz : Nat => FAssn.ex fun K : BlockKind =>
    FAssn.ex fun sz : Nat => FAssn.ex fun q : Frac => FAssn.ex fun p : Option Ptr =>
      FAssn.ex fun z : Option Ptr => FAssn.ex fun nxt : Option Ptr =>
        ⟪s.cur_new_node = none ∧ s.local34.toNat + 24 ≤ 2 ^ 63 ∧ s.local361 = p ∧
          z.or (some N) = some s.local359 ∧ s.local360 = N ∧ ψ ⟨N, A, Sz, K, sz, q⟩⟫ ⋆
        (mem CI ctx s.local33 none ⋆ (node.Found CI s.local358 N ⟨N, A, Sz, K, sz, q⟩ p z nxt ⋆ Rest CI γ e φ s.local33))

/-- `alloc`'s place in the chosen node: the first aligned index `a` of its buffer. -/
def Place (k a : Nat) (nd : ChildNode) : Prop := a < 2 ^ k ∧ (nd.A + nd.N.off.toNat + 24 + a) % 2 ^ k = 0

/-- What `stealFreeList` leaves: the list off the arena's word, or an empty list. -/
def Stolen (len k : Nat) (φ : Frac) : heap_ArenaAllocator_allocExit × heap_ArenaAllocator_allocLocals → FAssn
  | (.br351 v, s) => ⟪s.cur_new_node = none ∧ s.local34.toNat + 24 ≤ 2 ^ 63⟫ ⋆ (FAssn.ex fun cf : Nat =>
      mem CI ctx s.local33 none ⋆ (node.ChainC CI (some v) cf ⋆ Rest CI γ e φ s.local33))
  | r => Part CI γ e ctx (some .br350) len k φ r

/-- What the search leaves: the chosen node. -/
def Searched (φ : Frac) : heap_ArenaAllocator_allocExit × heap_ArenaAllocator_allocLocals → FAssn
  | (.br362, s) => Chosen CI γ e ctx (fun _ => True) φ s
  | _ => ⟪False⟫

/-- The chosen node with the aligned index in it; `local465` says that the node is too small. -/
def Placed (len k : Nat) (φ : Frac) : heap_ArenaAllocator_allocExit × heap_ArenaAllocator_allocLocals → FAssn
  | (.br466, s) => Chosen CI γ e ctx (fun nd => Place k s.local464.toNat nd ∧
      (s.local465 = false → 24 + s.local464.toNat + len ≤ nd.sz) ∧ (s.local465 = true → nd.sz < 24 + s.local464.toNat + len)) φ s
  | _ => ⟪False⟫

/-- The chosen node with room for the request, or the list given back. -/
def Roomy (len k : Nat) (φ : Frac) : heap_ArenaAllocator_allocExit × heap_ArenaAllocator_allocLocals → FAssn
  | (.br513, s) => Chosen CI γ e ctx (fun nd => Place k s.local464.toNat nd ∧
      24 + s.local464.toNat + len ≤ nd.sz) φ s
  | r => Part CI γ e ctx (some .br350) len k φ r

variable (len : BitVec 64) (k : Nat) (hl : 0 < len.toNat) (hk : k < 64) (hc : len.toNat + 2 ^ k < 2 ^ 64)
  (hfit : CI.FitsUpTo (need len.toNat k) 3)

include h hl hk hc hfit in
set_option maxHeartbeats 4000000 in
theorem loop31_part (φ : Frac) (s0 s : heap_ArenaAllocator_allocLocals) :
    CTriple (Tgt := Tgt) (heap_ArenaAllocator_alloc.loop31.inv len ⟨BitVec.ofNat 6 k⟩ ctx CI γ e k φ s0 s) ((heap_ArenaAllocator_alloc.loop31 len ⟨BitVec.ofNat 6 k⟩ ctx).run s)
      (Part CI γ e ctx none len.toNat k φ) := by
  have hd := child_decode CI
  have h2 : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [heap_ArenaAllocator_alloc.loop31.eq_def]
  refine cut (fun r => ⟪r.2 = s⟫ ⋆ MidF CI γ e ctx φ s) (by fsym) fun r => CTriple.lift fun hr => ?_
  rw [hr]
  refine cut (Part CI γ e ctx none len.toNat k φ) ?_ fun ⟨x, s⟩ => by
    cases x <;> first | exact pass fun _ h => h | exact CTriple.lift fun h => by cases h
  refine cut (Part CI γ e ctx (some .br35) len.toNat k φ) ?first fun ⟨x, s⟩ => ?_
  case first =>
    refine CTriple.eupd_post ?_ (partT_part CI γ e ctx)
    cases s
    fsym [alignedIndex_spec]
  cases x <;> first | exact pass fun _ h => h | (refine CTriple.lift fun h => ?_; cases h; done) | skip
  refine CTriple.lift fun _ => ?_
  refine cut (Part CI γ e ctx (some .br151) len.toNat k φ) ?grow fun ⟨x, s⟩ => ?_
  case grow =>
    refine CTriple.eupd_post (CTriple.pre (P := MidO CI γ e ctx φ s) ?_ fun _ h => h) (partT_part CI γ e ctx)
    cases s
    fsym [beginResize_ct, endResize_ct, nodeSizeFor_spec, alignedIndex_spec, CAllocSpec.resize_head (Y := node) h hfit]
  cases x <;> first | exact pass fun _ h => h | (refine CTriple.lift fun h => ?_; cases h; done) | skip
  refine CTriple.lift fun _ => ?_
  refine cut (Part CI γ e ctx (some .br350) len.toNat k φ) ?free fun ⟨x, s⟩ => ?_
  case free =>
    refine cut (Stolen CI γ e ctx len.toNat k φ) ?steal fun ⟨x, s⟩ => ?_
    case steal => fsym
    cases x <;> try exact pass fun _ h => h
    rename_i v
    refine cut (Searched CI γ e ctx φ) ?search fun ⟨x, s⟩ => ?_
    case search =>
      refine CTriple.pre (P := ⟪s.cur_new_node = none ∧ s.local34.toNat + 24 ≤ 2 ^ 63⟫ ⋆ (mem CI ctx s.local33 none ⋆
        ((FAssn.ex fun ns => listSeg (node.WholeAt CI) (some v) none ns) ⋆ Rest CI γ e φ s.local33))) ?_
        fun _ h => sep_mono_right (fun _ ⟨_, h⟩ => sep_mono_right (fun _ => sep_mono_left fun _ => chainC_seg) h) h
      cases s
      fsym [search_ct CI len k hk hc]
    cases x <;> try exact pass fun _ h => h.1.elim
    refine cut (Placed CI γ e ctx len.toNat k φ) ?place fun ⟨x, s⟩ => ?_
    case place =>
      cases s
      fsym [alignedIndex_spec]
    cases x <;> try exact pass fun _ h => h.1.elim
    refine cut (Roomy CI γ e ctx len.toNat k φ) ?room fun ⟨x, s⟩ => ?_
    case room =>
      cases s
      fsym [nodeSizeFor_spec, CAllocSpec.resize_upTo h hfit, push_found CI ctx]
    cases x <;> try exact pass fun _ h => h
    refine CTriple.eupd_post ?_ (partP_part CI γ e ctx)
    cases s
    refine CTriple.ex fun N => CTriple.ex fun A => CTriple.ex fun Sz => CTriple.ex fun K => CTriple.ex fun sz =>
      CTriple.ex fun q => CTriple.ex fun p => CTriple.ex fun z => CTriple.ex fun nxt =>
        CTriple.lift fun ⟨e1, e2, e3, e4, e5, ⟨e6, e7⟩, e8⟩ => ?_
    dsimp only at e1 e2 e3 e4 e5 e6 e7 e8
    subst e1 e5
    simp only [Rest, NodeLayout.Found]
    rcases p with _ | p <;> subst e3 <;> rcases z with _ | z <;> cases e4 <;> simp only [NodeLayout.Before, NodeLayout.After]
    · fsym [tryPush_ct CI γ e ctx, FTotalTriple.region_storeAll]
    · fsym [push_ends CI ctx, tryPush_ct CI γ e ctx, FTotalTriple.region_storeAll]
    · fsym [push_ends CI ctx, ends_storeNext (Y := node) (CI := CI), tryPush_ct CI γ e ctx, FTotalTriple.region_storeAll]
    · fsym [push_joined CI ctx, ends_storeNext (Y := node) (CI := CI), tryPush_ct CI γ e ctx, FTotalTriple.region_storeAll]
  cases x <;> first | exact pass fun _ h => h | (refine CTriple.lift fun h => ?_; cases h; done) | skip
  refine CTriple.lift fun _ => ?_
  refine CTriple.eupd_post ?_ (partP_part CI γ e ctx)
  cases s
  fsym [nodeSizeFor_spec, alignedIndex_spec, CAllocSpec.alloc_cown h hfit, tryPush_ct CI γ e ctx,
    FTotalTriple.region_storePacked_wpts, FTotalTriple.region_storeAll, FTotalTriple.region_storeBytesAll]

include h hl hk hc hfit in
/-- **The step of `alloc`'s loop**: from the generated invariant to the generated exits, without another try. -/
theorem loop31_ct (φ : Frac) (s0 s : heap_ArenaAllocator_allocLocals) :
    CTriple (Tgt := Tgt) (heap_ArenaAllocator_alloc.loop31.inv len ⟨BitVec.ofNat 6 k⟩ ctx CI γ e k φ s0 s)
      ((heap_ArenaAllocator_alloc.loop31 len ⟨BitVec.ofNat 6 k⟩ ctx).run s)
      (heap_ArenaAllocator_alloc.loop31.post len ⟨BitVec.ofNat 6 k⟩ ctx CI γ e k φ s0) :=
  (loop31_part CI h γ e ctx len k hl hk hc hfit φ s0 s).post fun ⟨x, _⟩ _ h => by
    cases x <;> first | exact h | (cases (sep_lift.mp h).1; done)

end Alloc

end AllocArena.ArenaSpecFixed
