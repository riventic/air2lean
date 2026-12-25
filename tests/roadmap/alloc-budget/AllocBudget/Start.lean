import AllocBudget.Spec
import AllocBudget.Fba
import AllocBudget.Client
import ZigLean.Sep.Core.WitnessStart
import ZigLean.Sep.Std.ThreadDeadline

/-!
# The program from its start: the client over a `Budget` over a `FixedBufferAllocator`
-/

namespace AllocBudget.Start

open Zig Zig.FAssn Gen AllocBudget

/-- The program's buffer: global 4. -/
abbrev bufp : Ptr := ⟨some 4, 0⟩

abbrev buf (A : Nat) : BumpBuf := ⟨bufp, 32, A, 32, .global⟩

/-- The child of the program: `allocator()` of an initialized `FixedBufferAllocator`. -/
theorem fba_init (ctx : Ptr) (N : BumpBuf) :
    FTTotalTriple (bumpInit (heap_FixedBufferAllocator.hdr ctx N 0) N) (heap_FixedBufferAllocator_allocator ctx)
      (fun a => ⟪a = (⟨ctx, ⟨some 10, 0⟩⟩ : mem_Allocator)⟫ ⋆
        FAssn.ex fun γ => (finv ctx N γ 0).own ⋆ epTok γ 0 Frac.one) := by fsym

/-- What the program returns: out of memory, or the client's sum. -/
def Res (v : BitVec 8) (r : BitVec 32) : Prop := r = 1000 ∨ r = Client.expected v

/-- The whole fee of a count is a token of the whole epoch. -/
theorem fee_one (CI : ChildAlloc) (ctx : Ptr) (L : BitVec 64) (γ : Nat) :
    (specInv CI ctx L γ).fee Frac.one = (CI.fee Frac.one ⋆ epTok γ 0 Frac.one) := by
  show (CI.fee Frac.one ⋆ epFee γ 0 Frac.one) = _
  congr 1
  funext r
  exact propext ⟨fun h => (sep_lift.mp (sep_comm h)).2, fun h => sep_comm (sep_lift.mpr ⟨by decide, h⟩)⟩

/-- **The client over a new `Budget`**, over any child: afterwards the budget is whole again (`used = 0`). -/
theorem client_whole [Ext] (CI : ChildAlloc)
    (h : CAllocSpec (CVTable.dispatch tables CI.fns) CI.cctx CI.toFAllocInv) (ctx : Ptr) (L : BitVec 64) (γ : Nat)
    (h4 : CI.fits 4 0) (h8 : CI.fits 8 0) (v : BitVec 8) :
    CTriple (((inv CI ctx L γ).own ⋆ (CI.fee Frac.one ⋆ epTok γ 0 Frac.one)) ⋆ (vtR vtp fns.toList ⋆ plain))
      (client ⟨ctx, vtp⟩ v)
      (fun r => ⟪Client.Out v r⟫ ⋆ (((invAt CI ctx L γ (· = 0)).own ⋆ (CI.fee Frac.one ⋆ epTok γ 0 Frac.one)) ⋆
        (vtR vtp fns.toList ⋆ plain))) := by
  have hc := Client.client_spec ctx vtp fns (specInv CI ctx L γ) Frac.one.half v (fun _ => h4) (fun _ => h8)
    (cAllocSpec_dispatch CI h ctx L γ)
  have hf := (fee_one CI ctx L γ).symm.trans ((specInv CI ctx L γ).fee_half (by decide))
  let F := (specInv CI ctx L γ).fee Frac.one.half
  let V := vtR vtp fns.toList
  have hp : (((inv CI ctx L γ).own ⋆ (CI.fee Frac.one ⋆ epTok γ 0 Frac.one)) ⋆ (V ⋆ (plain ⋆ plain))) =
      (((inv CI ctx L γ).own ⋆ plain) ⋆ (F ⋆ (F ⋆ V)) ⋆ plain) := by
    rw [hf]; simp only [F]; ac_rfl
  have hq : (((inv CI ctx L γ).own ⋆ (CI.fee Frac.one ⋆ epTok γ 0 Frac.one)) ⋆ (V ⋆ (plain ⋆ plain))) =
      (((inv CI ctx L γ).own ⋆ epTok γ 0 Frac.one) ⋆ ((CI.fee Frac.one ⋆ (V ⋆ plain)) ⋆ plain)) := by ac_rfl
  refine CTriple.eupd (EUpd.trans (EUpd.frameL (EUpd.frameL EUpd.plain_dup)) (EUpd.of_imp fun _ => of_eq hp))
    (CTriple.eupd_post hc fun r => EUpd.lift fun hr => ?_)
  refine EUpd.trans (EUpd.of_imp fun _ => of_eq (hp.symm.trans hq)) (EUpd.trans (EUpd.frame tallyInv_whole)
    (EUpd.trans (EUpd.of_imp fun _ => sep_assoc') (EUpd.trans EUpd.plain_drop
      (EUpd.of_imp fun _ x => sep_lift.mpr ⟨hr, of_eq (by simp only [V]; ac_rfl) x⟩))))

set_option maxHeartbeats 4000000 in
theorem budget_client_spec [Ext] (v : BitVec 8) (L : BitVec 64) (A : Nat) (q : Frac) (bs : Array Byte)
    (hs : bs.size = 32) (hA : A + 32 < 2 ^ 63) :
    CTriple ((up (regionIn bufp A 32 .global 1 bs) ⋆ (bshare 4 q 32 ⋆ bclaim 4 0 32 none)) ⋆
        ((vtR vtp fns.toList ⋆ vtR ⟨some 10, 0⟩ fbaFns.toList) ⋆ plain)) (budget_client v L)
      (fun r => ⟪Res v r⟫ ⋆ (Junk ⋆ plain)) := by
  fsym [fun ctx => fba_init ctx (buf A), fun ctx c γ => allocator_init (fba c (buf A) γ 0) ctx L Frac.one,
    fun ctx c γ γ' => client_whole (fba c (buf A) γ 0) (fba_spec c (buf A) γ 0) ctx L γ'
      (show 32 + 2 ^ 0 + 4 ≤ 2 ^ 64 by decide) (show 32 + 2 ^ 0 + 8 ≤ 2 ^ 64 by decide) v]

end AllocBudget.Start
