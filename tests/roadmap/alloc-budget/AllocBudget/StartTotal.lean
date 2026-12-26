import AllocBudget.Total
import AllocBudget.ClientTotal
import AllocBudget.Start

/-!
# The program returns from its start

`Start.lean` with termination: the program over a `Budget` over the `FixedBufferAllocator` ends without a stop, and
from its start memory with a stack budget it returns the client's sum or `1000` (`client_start_total`). The stack
budget is what a total statement needs: without one, no assertion says that the address space has room for a
stack slot (premise STK-01). Its bound covers the program's two structs and the slot of a wrapper it calls.
-/

namespace AllocBudget.Start

open Zig Zig.Witness Zig.FAssn Gen Gen.Budget AllocBudget

/-- What the program pushes: its two structs, and the slot of a std wrapper. -/
abbrev need : Nat := stackCharge 24 8 + stackCharge 32 8 + stackCharge 24 8

/-- **The client over a new `Budget` returns**, over any child whose entries return: afterwards the budget is whole
again (`client_whole`). -/
theorem client_whole_total [Ext] {d : Nat} (CI : ChildAlloc)
    (h : CAllocSpec ((CVTable.dispatch tables CI.fns).deadline d) CI.cctx CI.toFAllocInv) (ctx : Ptr)
    (L : BitVec 64) (γ : Nat) (h4 : CI.fits 4 0) (h8 : CI.fits 8 0) (t S D : Nat) (v : BitVec 8) :
    CTriple (((inv CI ctx L γ).own ⋆ (CI.fee Frac.one ⋆ epTok γ 0 Frac.one)) ⋆ (vtR vtp fns.toList ⋆ (unmetered ⋆
        (cur t ⋆ (sp t S D ⋆ ⟪D + stackCharge 24 8 ≤ S⟫)))))
      ((client ⟨ctx, vtp⟩ v).deadline (5 * d))
      (fun r => ⟪Client.Out v r⟫ ⋆ (((invAt CI ctx L γ (· = 0)).own ⋆ (CI.fee Frac.one ⋆ epTok γ 0 Frac.one)) ⋆
        (vtR vtp fns.toList ⋆ (unmetered ⋆ (cur t ⋆ sp t S D))))) := by
  have hc := Client.client_total ctx vtp fns (totalInv CI ctx L γ) Frac.one.half t S D v (fun _ => h4) (fun _ => h8)
    (cAllocSpec_dispatch_total CI h ctx L γ)
  have hf := (fee_one CI ctx L γ).symm.trans ((specInv CI ctx L γ).fee_half (by decide))
  let F := (specInv CI ctx L γ).fee Frac.one.half
  let V := vtR vtp fns.toList
  have hp (T : FAssn) : (((inv CI ctx L γ).own ⋆ (CI.fee Frac.one ⋆ epTok γ 0 Frac.one)) ⋆ (V ⋆ (unmetered ⋆ T))) =
      (((inv CI ctx L γ).own ⋆ unmetered) ⋆ (F ⋆ (F ⋆ (V ⋆ T)))) := by
    rw [hf]; simp only [F]; ac_rfl
  have hq (T : FAssn) : (((inv CI ctx L γ).own ⋆ (CI.fee Frac.one ⋆ epTok γ 0 Frac.one)) ⋆ (V ⋆ (unmetered ⋆ T))) =
      (((inv CI ctx L γ).own ⋆ epTok γ 0 Frac.one) ⋆ (CI.fee Frac.one ⋆ (V ⋆ (unmetered ⋆ T)))) := by ac_rfl
  refine CTriple.pre (CTriple.eupd_post hc fun r => EUpd.lift fun hr => ?_) fun _ => of_eq (hp _)
  refine EUpd.trans (EUpd.of_imp fun _ => of_eq ((hp _).symm.trans (hq _))) (EUpd.trans (EUpd.frame tallyInv_whole)
      (EUpd.of_imp fun _ x => sep_lift.mpr ⟨hr, of_eq (by simp only [V]; ac_rfl) x⟩))

set_option maxHeartbeats 4000000 in
/-- **The program returns** (`budget_client_spec`), from the memory of its buffer and its two vtables and room on
the stack. No allocator takes a stop, so its deadline is `0`. -/
theorem budget_client_total [Ext] (v : BitVec 8) (L : BitVec 64) (A S D : Nat) (q : Frac) (bs : Array Byte)
    (hs : bs.size = 32) (hA : A + 32 ≤ 2 ^ 63) :
    CTriple ((up (regionIn bufp A 32 .global 1 bs) ⋆ (bshare 4 q 32 ⋆ bclaim 4 0 32 none)) ⋆
        ((vtR vtp fns.toList ⋆ vtR ⟨some 10, 0⟩ fbaFns.toList) ⋆ (unmetered ⋆
          (cur 0 ⋆ (sp 0 S D ⋆ ⟪D + need ≤ S⟫)))))
      ((budget_client v L).deadline 0)
      (fun r => ⟪Res v r⟫ ⋆ (sp 0 S D ⋆ (Junk ⋆ unmetered))) := by
  fsym [fun ctx => fba_init ctx (buf A), fun ctx c γ => allocator_init (fba c (buf A) γ 0) ctx L Frac.one,
    fun ctx c γ γ' t S' D' => client_whole_total (fba c (buf A) γ 0) (fba_spec_total c (buf A) γ 0) ctx L γ'
      (show 32 + 2 ^ 0 + 4 ≤ 2 ^ 64 by decide) (show 32 + 2 ^ 0 + 8 ≤ 2 ^ 64 by decide) t S' D' v]

/-- The program from the start resources of the globals it uses, read in one thread at any depth. -/
theorem client_start_own [Ext] (S : Nat) (hS : need ≤ S) (v : BitVec 8) (L : BitVec 64) (n : Nat) :
    FTotalTriple ((globals gs ⋆ stackStart S) ⋆ gclaims gs) (Sched.soloRun n (budget_client v L))
      (fun x => FAssn.ex fun R : FAssn => ⟪Res v x⟫ ⋆ R) := by
  simp only [globals, gclaims, stackStart, gs, List.length_cons, List.length_nil, sepN, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Nat.reduceAdd, Array.size_replicate, List.size_toArray, vtableBytes_size,
    VTableFns.toList, Nat.reduceMul, Zig.sep_emp_eq]
  -- the buffer and the two vtables first; the functions' globals and the vtables' claims are framed
  let b := gblock 4 (Array.replicate 32 .undef) 1 .global
  let vb (j : BlockId) (fs : VTableFns) := gblock j (vtableBytes fs.toList) 8 .constGlobal
  let f (j : BlockId) := gblock j #[.undef] 1 .constGlobal ⋆ bclaim j 0 1
  let F := f 0 ⋆ (f 1 ⋆ (f 2 ⋆ (f 3 ⋆ (f 5 ⋆ (f 6 ⋆ (f 7 ⋆ (f 8 ⋆ (bclaim 9 0 32 ⋆ bclaim 10 0 32))))))))
  refine FTotalTriple.pre (P := b ⋆ (vb 9 fns ⋆ (vb 10 fbaFns ⋆ (bclaim 4 0 32 ⋆ (cur 0 ⋆ (sp 0 S 0 ⋆
    (unmetered ⋆ F))))))) ?_ fun _ h => ac_cast h (by simp only [b, vb, f, F, VTableFns.toList]; ac_rfl)
  have vt (j : BlockId) (fs : VTableFns) : EUpd (vb j fs) (vtR ⟨some j, 0⟩ fs.toList ⋆ vb j fs) :=
    gblock_vtR (by decide) (by decide) (by simp [VTableFns.toList])
  refine FTotalTriple.eupd (EUpd.trans (EUpd.frame (gblock_region (n := 32) (by decide) (by decide)
    (Nat.dvd_refl 1) (by simp) (by simp))) (EUpd.frameL (EUpd.trans (EUpd.frame (vt 9 fns))
      (EUpd.frameL (EUpd.frame (vt 10 fbaFns)))))) ?_
  rw [sep_ex_eq]
  refine FTotalTriple.ex fun A => FTotalTriple.pre ?_ fun _ h => sep_assoc h
  refine FTotalTriple.lift fun ⟨_, _, hA⟩ => ?_
  simp only [Array.size_replicate] at hA ⊢
  exact FTotalTriple.pre
    ((((budget_client_total v L A S 0 Frac.one.half (Array.replicate 32 .undef) (by simp) hA).deadline_solo
      (Nat.zero_le n)).frame
        (R := (known 4 A ⋆ bauth 4 32 .global Frac.one.half) ⋆ (vb 9 fns ⋆ (vb 10 fbaFns ⋆ F)))).post
      fun _ _ h => ⟨_, sep_assoc h⟩)
    fun _ h => ac_cast (sep_lift.mpr ⟨(by omega : 0 + need ≤ S), h⟩) (by ac_rfl)

/-- **The program returns from its start.** From `mem0` with a stack budget `S` that covers what it pushes, under
every placement that has room for that stack, every sequence of the oracle's words, in every environment and for
every limit: the run returns the client's sum or `1000`. It does not diverge, overflow the stack, reach
`.illegal`, panic, or find a budget that is not whole. No allocator is assumed. -/
theorem client_start_total [Ext] (σ : Placement) (arbitrary : Array (BitVec 64)) (S : Nat) (hS : need ≤ S)
    (hr : ((mem0 σ arbitrary).reserveAt? 0 S).isSome) (v : BitVec 8) (L : BitVec 64) (n : Nat) :
    ∃ r m', (Sched.soloRun n (budget_client v L)).run ((mem0 σ arbitrary).withStack S) = pure (r, m') ∧ Res v r := by
  rw [mem0_eq] at hr ⊢
  rw [Mem.reserveAt?_oracle] at hr
  obtain ⟨r, m', r', hrun, -, hq, -⟩ := FTotalTriple.run_init_stack_claims_prefix σ gs _ fit lo S hr arbitrary
    (client_start_own S hS v L n)
  simp only [sep_ex_eq] at hq
  obtain ⟨R, hq⟩ := hq
  exact ⟨r, m', hrun, (sep_lift.mp (sep_assoc hq)).1⟩

/-- The stack fits: one such run, with the least budget. -/
theorem room : ((mem0 .fresh #[]).reserveAt? 0 need).isSome = true := by decide +kernel

end AllocBudget.Start
