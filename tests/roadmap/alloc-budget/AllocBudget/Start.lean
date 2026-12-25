import AllocBudget.Spec
import AllocBudget.Fba
import AllocBudget.Client
import ZigLean.Sep.Iface.StartGlobals
import ZigLean.Sep.Std.ThreadDeadline

/-!
# The program from its start: the client over a `Budget` over a `FixedBufferAllocator`

`budget_client v limit` makes the `FixedBufferAllocator` over the program's buffer, a `Budget` over it, runs the
client and tests that the budget is whole again.

* `client_whole`: the client over a `Budget` over any child ends with the count at zero, because it gives the whole
  fee back (`tallyInv_whole`). So the program never returns `2000`.
* `budget_client_spec`: the program over the memory of its buffer and its two vtables.
* `start`: the start memory `mem0` holds exactly that. The proof names the globals that the program uses (`gs`) and
  frames the others (0.15.2's and 0.14.1's empty constant), so one text holds for every Zig version.
* `client_start`: both together. No allocator is a hypothesis.
-/

namespace AllocBudget.Start

open Zig Zig.Witness Zig.FAssn Gen Gen.Budget AllocBudget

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
/-- **The program** over the memory of its buffer and its two vtables: the sum or `1000`, never `2000`. The stack
structs and the two counts are given up at the end (`Junk`). -/
theorem budget_client_spec [Ext] (v : BitVec 8) (L : BitVec 64) (A : Nat) (q : Frac) (bs : Array Byte)
    (hs : bs.size = 32) (hA : A + 32 ≤ 2 ^ 63) :
    CTriple ((up (regionIn bufp A 32 .global 1 bs) ⋆ (bshare 4 q 32 ⋆ bclaim 4 0 32 none)) ⋆
        ((vtR vtp fns.toList ⋆ vtR ⟨some 10, 0⟩ fbaFns.toList) ⋆ plain)) (budget_client v L)
      (fun r => ⟪Res v r⟫ ⋆ (Junk ⋆ plain)) := by
  fsym [fun ctx => fba_init ctx (buf A), fun ctx c γ => allocator_init (fba c (buf A) γ 0) ctx L Frac.one,
    fun ctx c γ γ' => client_whole (fba c (buf A) γ 0) (fba_spec c (buf A) γ 0) ctx L γ'
      (show 32 + 2 ^ 0 + 4 ≤ 2 ^ 64 by decide) (show 32 + 2 ^ 0 + 8 ≤ 2 ^ 64 by decide) v]

/-! ## The start memory holds the precondition -/

/-- The globals the program uses, blocks 0 to 10 in every Zig version: the buffer (4), the two vtables (9, 10) and
the functions in them. -/
def gs : List (Array Byte × Nat × BlockKind) :=
  let f := (#[.undef], 1, .constGlobal)
  [f, f, f, f, (Array.replicate 32 .undef, 1, .global), f, f, f, f, (vtableBytes fns.toList, 8, .constGlobal),
    (vtableBytes fbaFns.toList, 8, .constGlobal)]

theorem globals0_eq : globals0 = gs ++ globals0.drop gs.length := by decide +kernel

/-- The start memory: these globals, then the program's others, with the oracle's words set apart. -/
theorem mem0_eq (σ : Placement) (arbitrary : Array (BitVec 64)) :
    mem0 σ arbitrary = { Mem.ofGlobals σ (gs ++ globals0.drop gs.length) with arbitrary } := by
  rw [← globals0_eq]; rfl

theorem fit : Mem.GlobalsFit (gs ++ globals0.drop gs.length) := by decide +kernel

theorem lo : ∀ g ∈ gs ++ globals0.drop gs.length, g.2.2.mappedLo = 0 := by decide +kernel

theorem mem0_fseq (σ : Placement) (arbitrary : Array (BitVec 64)) : (mem0 σ arbitrary).FSeq :=
  mem0_eq σ arbitrary ▸ (Mem.init_fseq σ _ fit).withOracle arbitrary

/-- **The program's precondition holds at its start**, under every placement and oracle. -/
theorem start (σ : Placement) (arbitrary : Array (BitVec 64)) : ∃ A, A + 32 ≤ 2 ^ 63 ∧
    FAdmit.At (mem0 σ arbitrary) ((up (regionIn bufp A 32 .global 1 (Array.replicate 32 .undef)) ⋆
      (bshare 4 Frac.one.half 32 ⋆ bclaim 4 0 32 none)) ⋆
        ((vtR vtp fns.toList ⋆ vtR ⟨some 10, 0⟩ fbaFns.toList) ⋆ plain)) := by
  have h := FAdmit.At.init_claims_prefix σ gs _ lo
  simp only [globals, gclaims, gs, List.length_cons, List.length_nil, sepN, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Nat.reduceAdd, Array.size_replicate, List.size_toArray, vtableBytes_size,
    VTableFns.toList, Nat.reduceMul, Zig.sep_emp_eq] at h
  -- the buffer and the two vtables; the functions' globals and the vtables' claims join the frame
  let b := gblock 4 (Array.replicate 32 .undef) 1 .global
  let v (j : BlockId) (fs : VTableFns) := gblock j (vtableBytes fs.toList) 8 .constGlobal
  let f (j : BlockId) := gblock j #[.undef] 1 .constGlobal
  have h := (h.mono fun _ x => ac_cast x (Q := (b ⋆ (v 9 fns ⋆ (v 10 fbaFns ⋆ (bclaim 4 0 32 ⋆ plain)))) ⋆
      ((f 0 ⋆ f 1 ⋆ f 2 ⋆ f 3 ⋆ f 5 ⋆ f 6 ⋆ f 7 ⋆ f 8) ⋆ (bclaim 0 0 1 ⋆ bclaim 1 0 1 ⋆ bclaim 2 0 1 ⋆ bclaim 3 0 1 ⋆
        bclaim 5 0 1 ⋆ bclaim 6 0 1 ⋆ bclaim 7 0 1 ⋆ bclaim 8 0 1 ⋆ bclaim 9 0 32 ⋆ bclaim 10 0 32))) (by
      simp only [b, v, f, VTableFns.toList]; ac_rfl)).frame
  have vt (j : BlockId) (fs : VTableFns) : EUpd (v j fs) (vtR ⟨some j, 0⟩ fs.toList ⋆ v j fs) :=
    gblock_vtR (by decide) (by decide) (by simp [VTableFns.toList])
  have h := h.eupd (Mem.init_fseq σ _ fit) (EUpd.trans (EUpd.frame (gblock_region (n := 32) (by decide) (by decide)
    (Nat.dvd_refl 1) (by simp) (by simp))) (EUpd.frameL (EUpd.trans (EUpd.frame (vt 9 fns))
      (EUpd.frameL (EUpd.frame (vt 10 fbaFns))))))
  rw [sep_ex_eq] at h
  obtain ⟨A, h⟩ := h.ex
  obtain ⟨⟨-, -, hA⟩, h⟩ := (h.mono fun _ x => sep_assoc x).lift
  simp only [Array.size_replicate] at hA h
  refine ⟨A, hA, mem0_eq σ arbitrary ▸ ((h.mono fun _ x => ac_cast x ?_).frame
    (R := (known 4 A ⋆ bauth 4 32 .global Frac.one.half) ⋆ (v 9 fns ⋆ v 10 fbaFns))).withOracle arbitrary⟩
  ac_rfl

/-- **The program from its start.** From `mem0`, under every placement and every sequence of the oracle's words, in
every environment and for every limit: each run that ends returns the client's sum or `1000`; it is never
`.illegal`, a panic, or a budget that is not whole. No allocator is assumed. -/
theorem client_start [Ext] (σ : Placement) (arbitrary : Array (BitVec 64)) (v : BitVec 8) (L : BitVec 64) (n : Nat) :
    match ((Sched.soloRun n (budget_client v L)).run (mem0 σ arbitrary)).run with
    | none => True
    | some (.error e) => e = .stackOverflow
    | some (.ok (r, _)) => Res v r := by
  obtain ⟨A, hA, r, rF, hh, hp⟩ := start σ arbitrary
  have h := (budget_client_spec v L A _ _ (by simp) hA).toSolo n _ r rF hh hp
    (mem0_fseq σ arbitrary)
  split at h <;> rename_i he <;> rw [he]
  · trivial
  · exact h
  · have ⟨_, _, h, _⟩ := h
    exact (sep_lift.mp h).1

end AllocBudget.Start
