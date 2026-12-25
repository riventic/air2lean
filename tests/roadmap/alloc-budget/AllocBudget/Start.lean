import AllocBudget.Spec
import AllocBudget.Fba
import AllocBudget.Client
import ZigLean.Sep.Core.WitnessStart
import ZigLean.Sep.Std.ThreadDeadline

/-!
# The program from its start: the client over a `Budget` over a `FixedBufferAllocator`

`budget_client v limit` makes the `FixedBufferAllocator` over the program's buffer, a `Budget` over it, runs the
client and tests that the budget is whole again.

* `client_whole`: the client over a `Budget` over any child ends with the count at zero, because it gives the whole
  fee back (`tallyInv_whole`). So the program never returns `2000`.
* `budget_client_spec`: the program over the memory of its buffer and its two vtables.
* `start`: the start memory `mem0` holds exactly that.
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

/-- A vtable's bytes. -/
def vtBytes (fs : VTableFns) : Array Byte :=
  Enc.encode (⟨fs.alloc, fs.resize, fs.remap, fs.free⟩ : mem_Allocator_VTable)

theorem vtBytes_size {fs : VTableFns} (h : fs = fns ∨ fs = fbaFns) : (vtBytes fs).size = 32 := by
  rcases h with rfl | rfl <;> decide +kernel

theorem vtBytes_decode {fs : VTableFns} (h : fs = fns ∨ fs = fbaFns) (i : Nat) (hi : i < fs.toList.length) :
    Enc.decode ((vtBytes fs).extract (8 * i) (8 * i + 8)) = pure fs.toList[i] := by
  simp only [VTableFns.toList, List.length_cons, List.length_nil] at hi
  rcases h with rfl | rfl <;>
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp only [VTableFns.toList, List.getElem_cons_succ, List.getElem_cons_zero]
      exact result_eq _ (by decide +kernel)

/-- A `const` vtable global is known from the start on. -/
theorem vt_start {m : Mem} {P : FAssn} (hs : m.FSeq) {fs : VTableFns} (hf : fs = fns ∨ fs = fbaFns) (j : BlockId)
    (h : FAdmit.At m (gblock j (vtBytes fs) 8 .constGlobal ⋆ P)) : FAdmit.At m (vtR ⟨some j, 0⟩ fs.toList ⋆ P) := by
  unfold gblock at h
  rw [vtBytes_size hf] at h
  simp only [sep_ex_eq] at h
  obtain ⟨A, h⟩ := h.ex
  obtain ⟨hA, h⟩ := (h.mono fun _ x => sep_assoc x).lift
  have h := h.eupd hs (EUpd.frame (EUpd.frame (vtR_intro (vtp := ⟨some j, 0⟩) (fns := fs.toList)
    (by simpa using hA.2 (by decide)) (vtBytes_size hf) (by simp [VTableFns.toList]) (vtBytes_decode hf))))
  exact (h.mono fun _ x => ac_cast x (Q := (vtR ⟨some j, 0⟩ fs.toList ⋆ P) ⋆
    (up (bytesAt ⟨some j, 0⟩ A 32 .constGlobal (vtBytes fs)) ⋆ (known j A ⋆ gext j 32 .constGlobal))) (by ac_rfl)).frame

attribute [local fsym_facts] MemFacts.bytesAt_bound MemFacts.regionIn_bound in
/-- The buffer's bytes as a region, with half of its extent lent off the authority. -/
theorem buffer_parts (A : Nat) :
    EUpd (up (bytesAt bufp A 32 .global (Array.replicate 32 .undef)) ⋆ bext 4 32 .global)
      (⟪A + 0 + 32 ≤ 2 ^ 63⟫ ⋆ (up (regionIn bufp A 32 .global 1 (Array.replicate 32 .undef)) ⋆
        (bshare 4 Frac.one.half 32 ⋆ bauth 4 32 .global Frac.one.half))) := by fsym_entail

/-- The buffer's global gives the allocator's memory. -/
theorem buffer_start {m : Mem} {P : FAssn} (hs : m.FSeq)
    (h : FAdmit.At m ((gblock 4 (Array.replicate 32 .undef) 1 .global ⋆ bclaim 4 0 32) ⋆ P)) :
    ∃ A, A + 32 ≤ 2 ^ 63 ∧ FAdmit.At m ((up (regionIn bufp A 32 .global 1 (Array.replicate 32 .undef)) ⋆
      (bshare 4 Frac.one.half 32 ⋆ bclaim 4 0 32 none)) ⋆ P) := by
  unfold gblock gext at h
  simp only [Array.size_replicate, sep_ex_eq, Nat.reduceLT, ↓reduceIte] at h
  obtain ⟨A, h⟩ := h.ex
  obtain ⟨-, h⟩ := (h.mono fun _ x => ac_cast x (Q := ⟪0 < A ∧ (True → A % 1 = 0)⟫ ⋆
    ((up (bytesAt bufp A 32 .global (Array.replicate 32 .undef)) ⋆ bext 4 32 .global) ⋆
      (known 4 A ⋆ (bclaim 4 0 32 ⋆ P)))) (by ac_rfl)).lift
  obtain ⟨hA, h⟩ := ((h.eupd hs (EUpd.frame (buffer_parts A))).mono fun _ x => sep_assoc x).lift
  exact ⟨A, hA, (h.mono fun _ x => ac_cast x (Q := ((up (regionIn bufp A 32 .global 1 (Array.replicate 32 .undef)) ⋆
    (bshare 4 Frac.one.half 32 ⋆ bclaim 4 0 32 none)) ⋆ P) ⋆ (known 4 A ⋆ bauth 4 32 .global Frac.one.half))
    (by ac_rfl)).frame⟩

/-- The start memory with the oracle's words set apart. -/
theorem mem0_eq (σ : Placement) (arbitrary : Array (BitVec 64)) :
    mem0 σ arbitrary = { Mem.ofGlobals σ globals0 with arbitrary } := rfl

/-- The globals by name: the functions, the buffer (4) and the two vtables (9, 10). -/
theorem globals0_eq : globals0 =
    let f := (#[.undef], 1, .constGlobal)
    [f, f, f, f, (Array.replicate 32 .undef, 1, .global), f, f, f, f, (vtBytes fns, 8, .constGlobal),
      (vtBytes fbaFns, 8, .constGlobal)] := rfl

theorem fit : Mem.GlobalsFit globals0 := by decide +kernel

theorem lo : ∀ g ∈ globals0, g.2.2.mappedLo = 0 := by decide +kernel

/-- **The program's precondition holds at its start**, under every placement and oracle. -/
theorem start (σ : Placement) (arbitrary : Array (BitVec 64)) : ∃ A, A + 32 ≤ 2 ^ 63 ∧
    FAdmit.At (mem0 σ arbitrary) ((up (regionIn bufp A 32 .global 1 (Array.replicate 32 .undef)) ⋆
      (bshare 4 Frac.one.half 32 ⋆ bclaim 4 0 32 none)) ⋆
        ((vtR vtp fns.toList ⋆ vtR ⟨some 10, 0⟩ fbaFns.toList) ⋆ plain)) := by
  have hs := Mem.init_fseq σ globals0 fit
  have h := FAdmit.At.init_claims σ globals0 lo
  rw [globals0_eq] at hs h
  simp only [globals, gclaims, List.length_cons, List.length_nil, sepN, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Nat.reduceAdd, vtBytes_size (.inl rfl), vtBytes_size (.inr rfl), Array.size_replicate,
    List.size_toArray, Zig.sep_emp_eq] at h
  -- the buffer and the two vtables; the functions' globals join the frame
  let f (j : BlockId) := gblock j #[.undef] 1 .constGlobal
  have h := (h.mono fun _ x => ac_cast x (Q := (gblock 9 (vtBytes fns) 8 .constGlobal ⋆
    (gblock 10 (vtBytes fbaFns) 8 .constGlobal ⋆ ((gblock 4 (Array.replicate 32 .undef) 1 .global ⋆ bclaim 4 0 32) ⋆ plain))) ⋆
      ((f 0 ⋆ f 1 ⋆ f 2 ⋆ f 3 ⋆ f 5 ⋆ f 6 ⋆ f 7 ⋆ f 8) ⋆ (bclaim 0 0 1 ⋆ bclaim 1 0 1 ⋆ bclaim 2 0 1 ⋆ bclaim 3 0 1 ⋆
        bclaim 5 0 1 ⋆ bclaim 6 0 1 ⋆ bclaim 7 0 1 ⋆ bclaim 8 0 1 ⋆ bclaim 9 0 32 ⋆ bclaim 10 0 32))) (by
      simp only [f]; ac_rfl)).frame
  have h := vt_start hs (.inl rfl) 9 h
  have h := vt_start hs (.inr rfl) 10 (h.mono fun _ x => of_eq (sep_left_comm_eq _ _ _) x)
  obtain ⟨A, hA, h⟩ := buffer_start hs (h.mono fun _ x => ac_cast x
    (Q := (gblock 4 (Array.replicate 32 .undef) 1 .global ⋆ bclaim 4 0 32) ⋆
      ((vtR vtp fns.toList ⋆ vtR ⟨some 10, 0⟩ fbaFns.toList) ⋆ plain)) (by ac_rfl))
  obtain ⟨r, rF, hh, hp⟩ := h
  exact ⟨A, hA, r, rF, hh.withOracle arbitrary, hp⟩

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
    (mem0_eq σ arbitrary ▸ (Mem.init_fseq σ globals0 fit).withOracle arbitrary)
  split at h <;> rename_i he <;> rw [he]
  · trivial
  · exact h
  · have ⟨_, _, h, _⟩ := h
    exact (sep_lift.mp h).1

end AllocBudget.Start
