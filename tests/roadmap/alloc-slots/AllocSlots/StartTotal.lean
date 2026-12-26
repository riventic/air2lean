import AllocSlots.ClientTotal
import AllocSlots.Start

/-!
# The program returns from its start

`Start.lean` with termination: the program over a `Pool` over its own slots ends without a stop, and from its start
memory with a stack budget it returns the client's sum or `1000` (`client_start_total`). The stack budget is what a
total statement needs: without one, no assertion says that the address space has room for a stack slot (premise
STK-01). Its bound covers the pool's struct and the slot of a wrapper that the client calls.
-/

namespace AllocSlots.Start

open Zig Zig.Witness Zig.FAssn Gen Gen.Pool AllocSlots

/-- What the program pushes: the pool's struct, and the slot of a std wrapper. -/
abbrev need : Nat := stackCharge 32 8 + stackCharge 24 8

/-- **The client over the pool returns** (`client_pool`). -/
theorem client_pool_total [Ext] (ctx : Ptr) (N : BumpBuf) (m : BitVec 64) (t S D : Nat) (v : BitVec 8) :
    CTriple ((inv ctx N m).own ⋆ (vtR vtp fns.toList ⋆ (cur t ⋆ (sp t S D ⋆ ⟪D + stackCharge 24 8 ≤ S⟫))))
      ((budget_budget_client ⟨ctx, vtp⟩ v).deadline 0)
      (fun r => ⟪Client.Out v r⟫ ⋆
        ((FAssn.ex fun c : Nat => FAssn.ex fun hd : Option Ptr => mem ctx N m c hd ⋆ Junk) ⋆
          (vtR vtp fns.toList ⋆ (cur t ⋆ sp t S D)))) := by
  have e (T : FAssn) : ((inv ctx N m).own ⋆ ((inv ctx N m).fee Frac.one ⋆ ((inv ctx N m).fee Frac.one ⋆ T))) =
      ((inv ctx N m).own ⋆ T) := by
    show (_ ⋆ (FAssn.emp ⋆ (FAssn.emp ⋆ _))) = _
    simp only [Zig.emp_sep_eq]
  have h := Client.client_total ctx vtp fns (inv ctx N m) Frac.one t S D v trivial trivial
    (cAllocSpec_dispatch_total ctx N m)
  simp only [e] at h
  exact h.eupd_post fun _ => EUpd.frameL (EUpd.frame slotInvAt.giveUp)

set_option maxHeartbeats 4000000 in
/-- **The program returns** (`slots_client_spec`), from the memory of its buffer and its vtable and room on the
stack. No entry of the pool stops, so its deadline is `0`. -/
theorem slots_client_total [Ext] (v : BitVec 8) (n : BitVec 64) (A S D : Nat) (q : Frac) (bs : Array Byte)
    (hs : bs.size = 64) (hA : A + 64 ≤ 2 ^ 63) (h8 : A % 8 = 0) :
    CTriple ((up (regionIn bufp A 64 .global 8 bs) ⋆ (bshare 5 q 64 ⋆ bclaim 5 0 64 none)) ⋆
        (known 5 A ⋆ (vtR vtp fns.toList ⋆ (cur 0 ⋆ (sp 0 S D ⋆ ⟪D + need ≤ S⟫)))))
      ((slots_client v n).deadline 0) (fun r => ⟪Res v r⟫ ⋆ (sp 0 S D ⋆ Junk)) := by
  have hN : (buf A n).Slots 16 3 := ⟨by decide, rfl, Int.le_refl 0, by simp only; omega, by simpa using h8, by decide⟩
  fsym [fun ctx m => pool_init (q := q) hs h8 hN ctx m,
    fun ctx m t S' D' => client_pool_total ctx (buf A n) m t S' D' v]

/-- The program from the start resources of the globals it uses, read in one thread at any depth. -/
theorem client_start_own [Ext] (S : Nat) (hS : need ≤ S) (v : BitVec 8) (slots : BitVec 64) (n : Nat) :
    FTotalTriple ((globals gs ⋆ stackStart S) ⋆ gclaims gs) (Sched.soloRun n (slots_client v slots))
      (fun x => FAssn.ex fun R : FAssn => ⟪Res v x⟫ ⋆ R) := by
  simp only [globals, gclaims, stackStart, gs, List.length_cons, List.length_nil, sepN, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Nat.reduceAdd, Array.size_replicate, List.size_toArray, vtableBytes_size,
    VTableFns.toList, Nat.reduceMul, Zig.sep_emp_eq]
  -- the buffer and the vtable first; the functions' globals and the vtable's claim are framed
  let b := gblock 5 (Array.replicate 64 .undef) 8 .global
  let vb := gblock 0 (vtableBytes fns.toList) 8 .constGlobal
  let f (j : BlockId) := gblock j #[.undef] 1 .constGlobal ⋆ bclaim j 0 1
  let F := f 1 ⋆ (f 2 ⋆ (f 3 ⋆ (f 4 ⋆ (bclaim 0 0 32 ⋆ unmetered))))
  refine FTotalTriple.pre (P := b ⋆ (vb ⋆ (bclaim 5 0 64 ⋆ (cur 0 ⋆ (sp 0 S 0 ⋆ F))))) ?_
    fun _ h => ac_cast h (by simp only [b, vb, f, F, VTableFns.toList]; ac_rfl)
  refine FTotalTriple.eupd (EUpd.trans (EUpd.frame (gblock_region (n := 64) (by decide) (by decide)
    (Nat.dvd_refl 8) (by simp) (by simp))) (EUpd.frameL (EUpd.frame
      (gblock_vtR (by decide) (by decide) (by simp [VTableFns.toList]))))) ?_
  rw [sep_ex_eq]
  refine FTotalTriple.ex fun A => FTotalTriple.pre ?_ fun _ h => sep_assoc h
  refine FTotalTriple.lift fun ⟨_, h8, hA⟩ => ?_
  simp only [Array.size_replicate] at hA ⊢
  exact FTotalTriple.pre
    ((((slots_client_total v slots A S 0 Frac.one.half (Array.replicate 64 .undef) (by simp) hA h8).deadline_solo
      (Nat.zero_le n)).frame (R := bauth 5 64 .global Frac.one.half ⋆ (vb ⋆ F))).post
      fun _ _ h => ⟨_, sep_assoc h⟩)
    fun _ h => ac_cast (sep_lift.mpr ⟨(by omega : 0 + need ≤ S), h⟩) (by simp only [vb]; ac_rfl)

/-- **The program returns from its start.** From `mem0` with a stack budget `S` that covers what it pushes, under
every placement that has room for that stack, every sequence of the oracle's words, in every environment and for
every number of slots: the run returns the client's sum or `1000`. It does not diverge, overflow the stack, reach
`.illegal` or panic. No allocator is assumed. -/
theorem client_start_total [Ext] (σ : Placement) (arbitrary : Array (BitVec 64)) (S : Nat) (hS : need ≤ S)
    (hr : ((mem0 σ arbitrary).reserveAt? 0 S).isSome) (v : BitVec 8) (slots : BitVec 64) (n : Nat) :
    ∃ r m', (Sched.soloRun n (slots_client v slots)).run ((mem0 σ arbitrary).withStack S) = pure (r, m') ∧
      Res v r := by
  rw [mem0_eq] at hr ⊢
  rw [Mem.reserveAt?_oracle] at hr
  obtain ⟨r, m', r', hrun, -, hq, -⟩ := FTotalTriple.run_init_stack_claims_prefix σ gs _ fit lo S hr arbitrary
    (client_start_own S hS v slots n)
  simp only [sep_ex_eq] at hq
  obtain ⟨R, hq⟩ := hq
  exact ⟨r, m', hrun, (sep_lift.mp (sep_assoc hq)).1⟩

/-- The stack fits: one such run, with the least budget. -/
theorem room : ((mem0 .fresh #[]).reserveAt? 0 need).isSome = true := by decide +kernel

end AllocSlots.Start
