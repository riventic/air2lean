import ArenaSpecFixed.Alloc

/-!
# `ArenaSpecFixed`: `alloc`

The entry: its guard returns `null` for a request that the size arithmetic cannot take, and its loop keeps the arena
with the first node in the locals (`Inv31`).
-/

namespace AllocArena.ArenaSpecFixed

open Zig Zig.Region Zig.FAssn AllocArena.Core AllocArena.ArenaFixedLinux

/-- `alloc`'s loop: it ends with `alloc`'s result. -/
theorem loop31_run (CI : ChildAlloc) (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv)
    (γ e : Nat) (ctx : Ptr) (len : BitVec 64) (k : Nat) (hl : 0 < len.toNat) (hk : k < 64) (hc : len.toNat + 2 ^ k < 2 ^ 64)
    (hfit : CI.FitsUpTo (need len.toNat k) 3) (φ : Frac) (s : heap_ArenaAllocator_allocLocals) :
    CTriple (Tgt := Tgt) (Inv31 CI γ e ctx φ s)
      ((Zig.loop (heap_ArenaAllocator_alloc.loop31 len ⟨BitVec.ofNat 6 k⟩ ctx) heap_ArenaAllocator_alloc.again31).run s)
      (Part CI γ e ctx none len.toNat k φ) :=
  CTriple.loop (Inv31 CI γ e ctx φ) (Part CI γ e ctx none len.toNat k φ)
    (fun s => (loop31_ct CI h γ e ctx len k hl hk hc hfit φ s).post fun ⟨x, _⟩ _ h => by
      cases x <;> first | exact h | (cases (sep_lift.mp h).1; done)) s

/-- `alloc`'s run, case by case. -/
theorem alloc_ct : AllocCt tables fun ctx len k ra => heap_ArenaAllocator_alloc ctx len ⟨BitVec.ofNat 6 k⟩ ra := by
  intro CI h γ e ctx len k ra φ hl hk hf hfit
  refine CTriple.pre (P := FAssn.ex fun u : Option Ptr => FAssn.ex fun f : Option Ptr => At CI γ e ctx φ u f) ?_ fun _ x => ?_
  · unfold heap_ArenaAllocator_alloc
    by_cases hc : len.toNat + 2 ^ k < 2 ^ 64
    · fsym [loop31_run CI h γ e ctx len k hl hk hc hfit]
    · refine CTriple.post (Q := fun r => ⟪r = none⟫ ⋆ FAssn.ex fun u : Option Ptr => FAssn.ex fun f : Option Ptr => At CI γ e ctx φ u f)
        (by fsym) fun r _ h => ?_
      obtain ⟨rfl, h'⟩ := sep_lift.mp h
      exact at_none CI γ e ctx h'
  · obtain ⟨cu, x⟩ := sep_ex.mp (sep_assoc x)
    obtain ⟨cf, x⟩ := sep_ex.mp x
    obtain ⟨u, x⟩ := sep_ex.mp x
    obtain ⟨f, x⟩ := sep_ex.mp x
    have ac : ∀ M C U F E V : FAssn, ((M ⋆ (C ⋆ (U ⋆ F))) ⋆ (E ⋆ V)) = ((U ⋆ E) ⋆ (M ⋆ (F ⋆ (C ⋆ V)))) := by intros; ac_rfl
    refine ⟨u, f, cf, ?_⟩
    have x := sep_mono_left (Q := Upper CI γ e φ u) (fun _ y => ⟨cu, y⟩) (of_eq (ac _ _ _ _ _ _) x)
    have ac : ∀ M C U F V : FAssn, (U ⋆ (M ⋆ (F ⋆ (C ⋆ V)))) = (M ⋆ (F ⋆ (C ⋆ (U ⋆ V)))) := by intros; ac_rfl
    exact of_eq (ac _ _ _ _ _) x

end AllocArena.ArenaSpecFixed
