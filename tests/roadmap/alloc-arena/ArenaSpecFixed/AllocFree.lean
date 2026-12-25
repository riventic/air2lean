import ArenaSpecFixed.AllocInv
import ZigLean.Sep.Inv.NodeList
import ZigLean.Sep.Atomic.AtomicBits

/-!
# `ArenaSpecFixed`: `alloc`'s free list

The search for the node that fits best (`loop375`) and `pushFreeList`, which gives a list back to the empty
free list.
-/

namespace AllocArena.ArenaSpecFixed

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaFixedLinux NodeLayout

variable (CI : ChildAlloc) (ctx : Ptr)

/-- `pushFreeList`'s loop: a failed `cmpxchg` writes the free list's head, `null`, to the last node again. -/
theorem push_loop (u : Option Ptr) (F L : Ptr) (A S : Nat) (K : BlockKind) (hL : 0 ≤ L.off)
    (s : heap_ArenaAllocator_pushFreeListLocals) :
    CTriple (Tgt := Tgt) (mem CI ctx u none ⋆ (up (regionIn (L.add 16) A S K 8 (Enc.encode (none : Option Ptr))) ⋆ plain))
      ((Zig.loop (heap_ArenaAllocator_pushFreeList.loop19 ctx F L) heap_ArenaAllocator_pushFreeList.again19).run s)
      (fun r => ⟪r.1 = .br18⟫ ⋆ (mem CI ctx u (some F) ⋆ (up (regionIn (L.add 16) A S K 8 (Enc.encode (none : Option Ptr))) ⋆ plain))) := by
  refine CTriple.loop (fun _ => mem CI ctx u none ⋆ (up (regionIn (L.add 16) A S K 8 (Enc.encode (none : Option Ptr))) ⋆ plain))
    _ (fun s => ?_) s
  unfold heap_ArenaAllocator_pushFreeList.loop19
  fsym [FTotalTriple.region_storeAll]

/-- `pushFreeList` of one node. -/
theorem push_one (u : Option Ptr) (F L : Ptr) (z : ChildNode) (hz : z.N = L) :
    CTriple (Tgt := Tgt) (mem CI ctx u none ⋆ (node.WholeAt CI F z none ⋆ plain)) (heap_ArenaAllocator_pushFreeList ctx F L)
      (fun _ => mem CI ctx u (some F) ⋆ (node.WholeAt CI F z none ⋆ plain)) := by
  subst hz
  unfold heap_ArenaAllocator_pushFreeList
  fsym [push_loop CI ctx]

/-- `pushFreeList` of two nodes. -/
theorem push_two (u : Option Ptr) (F L : Ptr) (y z : ChildNode) :
    CTriple (Tgt := Tgt) (mem CI ctx u none ⋆ (node.WholeAt CI F y (some L) ⋆ (node.WholeAt CI L z none ⋆ plain)))
      (heap_ArenaAllocator_pushFreeList ctx F L)
      (fun _ => mem CI ctx u (some F) ⋆ (node.WholeAt CI F y (some L) ⋆ (node.WholeAt CI L z none ⋆ plain))) := by
  unfold heap_ArenaAllocator_pushFreeList
  fsym [push_loop CI ctx]

set_option maxHeartbeats 450000 in
/-- `pushFreeList` of three nodes or more: the first two and the last. -/
theorem push_more (u q : Option Ptr) (F M L : Ptr) (y m z : ChildNode) :
    CTriple (Tgt := Tgt) (mem CI ctx u none ⋆ (node.WholeAt CI F y (some M) ⋆ (node.WholeAt CI M m q ⋆
        (node.WholeAt CI L z none ⋆ plain)))) (heap_ArenaAllocator_pushFreeList ctx F L)
      (fun _ => mem CI ctx u (some F) ⋆ (node.WholeAt CI F y (some M) ⋆ (node.WholeAt CI M m q ⋆
        (node.WholeAt CI L z none ⋆ plain)))) := by
  unfold heap_ArenaAllocator_pushFreeList
  fsym [push_loop CI ctx]

section List

attribute [local fsym_atom] NodeLayout.WholeAt

/-- **`pushFreeList`** of the list from `F` whose last node is `L`, onto an empty free list. -/
theorem push_ct (u : Option Ptr) (F L : Ptr) (ns : List ChildNode) (hL : lastN ns = some L) :
    CTriple (Tgt := Tgt) (mem CI ctx u none ⋆ (listSeg (node.WholeAt CI) (some F) none ns ⋆ plain))
      (heap_ArenaAllocator_pushFreeList ctx F L)
      (fun _ => mem CI ctx u (some F) ⋆ (listSeg (node.WholeAt CI) (some F) none ns ⋆ plain)) := by
  rcases ns with _ | ⟨y, ns⟩
  · cases hL
  rcases ns.eq_nil_or_concat with rfl | ⟨ms, z, rfl⟩
  · have hy : y.N = L := by simpa [lastN] using hL
    simp only [listSeg]
    fsym [push_one CI ctx, hy]
  · have hz : z.N = L := by
      rw [List.concat_eq_append, ← List.cons_append, lastN_snoc] at hL; exact Option.some.inj hL
    rcases ms with _ | ⟨m, ms⟩
    · simp only [List.concat_eq_append, List.nil_append, listSeg]
      fsym [push_two CI ctx, hz]
    · subst hz
      simp only [List.concat_eq_append, List.cons_append, listSeg, listSeg_append]
      fsym [push_more CI ctx]

end List

/-- `pushFreeList` of a list told by its ends. -/
theorem push_ends (u : Option Ptr) (F L : Ptr) :
    CTriple (Tgt := Tgt) (mem CI ctx u none ⋆ (node.Ends CI F L none ⋆ plain)) (heap_ArenaAllocator_pushFreeList ctx F L)
      (fun _ => FAssn.ex fun cf : Nat => mem CI ctx u (some F) ⋆ (node.ChainC CI (some F) cf ⋆ plain)) := by
  refine CTriple.pre (P := FAssn.ex fun ns => ⟪lastN ns = some L⟫ ⋆ (mem CI ctx u none ⋆
    (listSeg (node.WholeAt CI) (some F) none ns ⋆ plain))) (CTriple.ex fun ns => CTriple.lift fun hL =>
      CTriple.post (push_ct CI ctx u F L ns hL) fun _ _ h => ⟨node.cap ns, sep_mono_right (fun _ => sep_mono_left
        (Q := node.ChainC CI (some F) (node.cap ns)) fun _ h => ⟨ns, sep_lift.mpr ⟨rfl, by rw [chain_seg]; exact h⟩⟩) h⟩) fun _ h => ?_
  obtain ⟨ns, h⟩ := sep_ex.mp (of_eq (Q := node.Ends CI F L none ⋆ (mem CI ctx u none ⋆ plain)) (by ac_rfl) h)
  exact ⟨ns, of_eq (by ac_rfl) h⟩

/-- `pushFreeList` of two lists, the first linked to the second. -/
theorem push_joined (u : Option Ptr) (F M G L : Ptr) :
    CTriple (Tgt := Tgt) (mem CI ctx u none ⋆ (node.Ends CI F M (some G) ⋆ (node.Ends CI G L none ⋆ plain)))
      (heap_ArenaAllocator_pushFreeList ctx F L)
      (fun _ => FAssn.ex fun cf : Nat => mem CI ctx u (some F) ⋆ (node.ChainC CI (some F) cf ⋆ plain)) :=
  CTriple.pre (push_ends CI ctx u F L) fun _ h => sep_mono_right (fun _ h => sep_mono_left (fun _ => ends_join) (sep_assoc' h)) h

/-- The list with the chosen node, by its ends. -/
theorem found_ends {F B L N : Ptr} {A Sz : Nat} {K : BlockKind} {sz : Nat} {q : Frac} {p z nxt : Option Ptr} {r : Res}
    (hL : z.or (some N) = some L)
    (h : (node.Before CI F B p ⋆ (node.NodeAt CI B ⟨N, A, Sz, K, sz, q⟩ nxt ⋆ node.After CI nxt z)) r) :
    node.Ends CI F L none r := by
  have hN : N = B := by obtain ⟨_, _, -, -, -, ⟨_, _, -, -, h, -⟩⟩ := h; exact wholeAt_N _ h
  subst hN
  have h : (node.Before CI F N p ⋆ node.Ends CI N L none) r := by
    refine sep_mono_right (fun _ h => ?_) h
    have hw : ∀ {x r}, node.WholeAt CI N ⟨N, A, Sz, K, sz, q⟩ x r → node.Ends CI N N x r := fun h =>
      ends_last.mpr ⟨[], _, sep_comm (sep_lift.mpr ⟨rfl, h⟩)⟩
    cases z with
    | none =>
      obtain ⟨rfl, h'⟩ := sep_lift.mp (sep_comm h)
      cases hL
      exact hw h'
    | some z =>
      obtain ⟨G, h⟩ := sep_exR h
      obtain ⟨rfl, h'⟩ := sep_lift.mp (of_eq (Q := ⟪nxt = some G⟫ ⋆ (node.WholeAt CI N ⟨N, A, Sz, K, sz, q⟩ nxt ⋆
        node.Ends CI G z none)) (by rw [show node.WholeAt CI N = node.NodeAt CI N from rfl]; ac_rfl) h)
      cases hL
      exact ends_join (sep_mono_left (fun _ => hw) h')
  cases p with
  | none =>
    obtain ⟨rfl, h⟩ := sep_lift.mp h
    exact h
  | some p => exact ends_join h

/-- **The list with the chosen node**: the nodes before the node `nd` at `B` (the last of them `p`), that node, open,
and the nodes after it (the last of them `z`). -/
def Found (F B : Ptr) (nd : ChildNode) (p z nxt : Option Ptr) : FAssn :=
  node.Before CI F B p ⋆ (node.NodeAt CI B nd nxt ⋆ node.After CI nxt z)

/-- `pushFreeList` of a list with a chosen node (told by its parts), whole again. -/
theorem push_found (u : Option Ptr) (F L B N : Ptr) (A Sz : Nat) (K : BlockKind) (sz : Nat) (q : Frac) (p z nxt : Option Ptr)
    (hL : z.or (some N) = some L) :
    CTriple (Tgt := Tgt) (mem CI ctx u none ⋆ (Found CI F B ⟨N, A, Sz, K, sz, q⟩ p z nxt ⋆ plain))
      (heap_ArenaAllocator_pushFreeList ctx F L)
      (fun _ => FAssn.ex fun cf : Nat => mem CI ctx u (some F) ⋆ (node.ChainC CI (some F) cf ⋆ plain)) := by
  refine CTriple.eupd ?_ (push_ends CI ctx u F L)
  refine EUpd.of_imp fun _ h => sep_mono_right (fun _ => sep_mono_left fun _ h => ?_) h
  exact found_ends CI hL h

/-- A store of a whole node's link. -/
theorem wholeAt_storeNext (N : Ptr) (nd : ChildNode) (q x : Option Ptr) :
    FTTotalTriple (node.WholeAt CI N nd q) (Zig.store (α := Option Ptr) 8 (N.add 16) x) (fun _ => node.WholeAt CI N nd x) := by
  fsym [FTotalTriple.region_storeAll]

/-- A store of a list's last link. -/
theorem ends_storeNext (F L : Ptr) (q x : Option Ptr) :
    FTTotalTriple (node.Ends CI F L q) (Zig.store (α := Option Ptr) 8 (L.add 16) x) (fun _ => node.Ends CI F L x) :=
  FTTotalTriple.conseq (P := FAssn.ex fun m : List ChildNode => FAssn.ex fun z : ChildNode =>
      node.WholeAt CI L z q ⋆ listSeg (node.WholeAt CI) (some F) (some L) m)
    (FTTotalTriple.ex fun m => FTTotalTriple.ex fun z => ((wholeAt_storeNext CI L z q x).frame).conseq (fun _ h => h)
      fun _ _ h => ends_last.mpr ⟨m, z, h⟩) (fun _ h => ends_last.mp h) fun _ _ h => h

/-- `loop375`'s invariant: the nodes passed (`NodeLayout.Search`) and the list from the cursor. -/
def Inv375 (x : Option Ptr) (s0 s : heap_ArenaAllocator_allocLocals) : FAssn :=
  FAssn.ex fun ns : List ChildNode =>
    ⟪s.cur_new_node = s0.cur_new_node ∧ s.local33 = s0.local33 ∧ s.local34 = s0.local34 ∧
      (s.best_fit = none → s.best_fit_diff = 18446744073709551615)⟫ ⋆
    (node.Search CI x s.it s.it_prev s.best_fit_prev s.best_fit ⋆ (listSeg (node.WholeAt CI) s.it none ns ⋆ plain))

/-- `loop375`'s exit: every node passed. -/
def Exit375 (x : Option Ptr) (s0 : heap_ArenaAllocator_allocLocals) :
    heap_ArenaAllocator_allocExit × heap_ArenaAllocator_allocLocals → FAssn
  | (.br374, s) => ⟪s.cur_new_node = s0.cur_new_node ∧ s.local33 = s0.local33 ∧ s.local34 = s0.local34⟫ ⋆
      (node.Search CI x none s.it_prev s.best_fit_prev s.best_fit ⋆ plain)
  | _ => ⟪False⟫

set_option maxHeartbeats 1000000 in
/-- One node of the search. A request within `fits` leaves the difference of the first node below the start
value, so a node is chosen. -/
theorem loop375_step (len : BitVec 64) (k : Nat) (hk : k < 64) (hc : len.toNat + 2 ^ k < 2 ^ 64) (x : Option Ptr)
    (s0 s : heap_ArenaAllocator_allocLocals) :
    CTriple (Tgt := Tgt) (Inv375 CI x s0 s) ((heap_ArenaAllocator_alloc.loop375 len ⟨BitVec.ofNat 6 k⟩).run s)
      (fun r => if heap_ArenaAllocator_alloc.again375 r.1 then Inv375 CI x s0 r.2 else Exit375 CI x s0 r) := by
  unfold heap_ArenaAllocator_alloc.loop375
  rcases hb : s.best_fit with _ | B <;>
  fsym [alignedIndex_spec, search_choose (Y := node) (CI := CI), search_pass (Y := node) (CI := CI), hb]

/-- `loop375` from the head of a nonempty list chooses a node. -/
theorem loop375_ct (len : BitVec 64) (k : Nat) (hk : k < 64) (hc : len.toNat + 2 ^ k < 2 ^ 64) (x : Option Ptr)
    (s : heap_ArenaAllocator_allocLocals) :
    CTriple (Tgt := Tgt) (Inv375 CI x s s)
      ((Zig.loop (heap_ArenaAllocator_alloc.loop375 len ⟨BitVec.ofNat 6 k⟩) heap_ArenaAllocator_alloc.again375).run s)
      (Exit375 CI x s) :=
  CTriple.loop (Inv375 CI x s) (Exit375 CI x s) (loop375_step CI len k hk hc x s) s

/-- `loop375` from its entry: every node of the list from `F` passed, and one of them chosen, `best_fit`. The last
node is one of the list's, so its pointer is not `undefined` (the null test of `it_prev` observes it). -/
theorem search_ct (len : BitVec 64) (k : Nat) (hk : k < 64) (hc : len.toNat + 2 ^ k < 2 ^ 64) (F : Ptr) (ns : List ChildNode)
    (s : heap_ArenaAllocator_allocLocals) (h1 : s.it = some F) (h2 : s.it_prev = none) (h3 : s.best_fit_prev = none)
    (h4 : s.best_fit = none) (h5 : s.best_fit_diff = 18446744073709551615) :
    CTriple (Tgt := Tgt) (listSeg (node.WholeAt CI) (some F) none ns ⋆ plain)
      ((Zig.loop (heap_ArenaAllocator_alloc.loop375 len ⟨BitVec.ofNat 6 k⟩) heap_ArenaAllocator_alloc.again375).run s)
      (fun r => FAssn.ex fun nd : ChildNode => FAssn.ex fun p : Option Ptr => FAssn.ex fun z : Option Ptr =>
        FAssn.ex fun nxt : Option Ptr => FAssn.ex fun L : Ptr =>
        ⟪r.1 = .br374 ∧ r.2.cur_new_node = s.cur_new_node ∧ r.2.local33 = s.local33 ∧ r.2.local34 = s.local34 ∧
          r.2.best_fit = some nd.N ∧ r.2.best_fit_prev = p ∧ r.2.it_prev = some L ∧ z.or (some nd.N) = some L ∧ 0 ≤ L.off⟫ ⋆
        (Found CI F nd.N nd p z nxt ⋆ plain)) := by
  refine CTriple.post (CTriple.pre (loop375_ct CI len k hk hc (some F) s) fun _ h =>
    ⟨ns, sep_lift.mpr ⟨⟨rfl, rfl, rfl, fun _ => h5⟩, ?_⟩⟩) fun ⟨x, s'⟩ _ h => ?_
  · rw [h1, h2, h3, h4]
    exact sep_lift.mpr ⟨⟨rfl, rfl, rfl⟩, h⟩
  · cases x <;> try exact h.1.elim
    obtain ⟨⟨e1, e2, e3⟩, h⟩ := sep_lift.mp h
    rcases hb : s'.best_fit with _ | B
    · rw [hb] at h
      obtain ⟨_, _, -, -, h, -⟩ := h
      cases h.1.1
    · rw [hb] at h
      obtain ⟨nd, h⟩ := sep_ex.mp h
      obtain ⟨l₁, h⟩ := sep_ex.mp h
      obtain ⟨l₂, h⟩ := sep_ex.mp h
      obtain ⟨nxt, h⟩ := sep_ex.mp h
      obtain ⟨⟨hp, hi⟩, h⟩ := sep_lift.mp (sep_assoc h)
      have hN : nd.N = B := by obtain ⟨_, _, -, -, ⟨_, _, -, -, -, ⟨_, _, -, -, h, -⟩⟩, -⟩ := h; exact wholeAt_N _ h
      subst hN
      obtain ⟨L, hL⟩ : ∃ L, lastN (l₁ ++ nd :: l₂) = some L :=
        ⟨_, by rw [lastN, List.getLast?_eq_some_getLast (by simp)]; rfl⟩
      have hz : (lastN l₂).or (some nd.N) = some L := by rw [← lastN_mid l₁, hL]
      have h := sep_mono_left (Q := Found CI F nd.N nd (lastN l₁) (lastN l₂) nxt)
        (fun _ h => sep_mono (fun _ => seg_before) (fun _ => sep_mono_right fun _ => seg_after) h) h
      have h0 : 0 ≤ L.off := by
        obtain ⟨_, _, -, -, h, -⟩ := h
        exact (facts_ends _ (found_ends CI hz h)).2.2
      exact ⟨nd, lastN l₁, lastN l₂, nxt, L, sep_lift.mpr ⟨⟨rfl, e1, e2, e3, rfl, hp, hi.trans hL, hz, h0⟩, h⟩⟩

end AllocArena.ArenaSpecFixed
