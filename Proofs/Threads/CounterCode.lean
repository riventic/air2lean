import Proofs.Threads.CounterInv
import ZigLean.Sep.Inv.Protocol

/-!
# `parallelCounter` over all schedules: the walks

The functions of a code structure `CounterCode` (`CounterForms.lean`, with the protocol) keep the protocol, and the results
for every instance. The invariants of the loops over the protocol are generated (`CounterInv.lean`).
-/

open Zig Zig.Conc Zig.Conc.Proto

namespace Threads.Counter

variable (n : BitVec 32) {Tgt : Type} (K : CounterCode Tgt)

/-- `bump`'s loop invariant: at the loop head the thread did `i` increments. -/
def CounterCode.bumpInv (u : ThreadId) (p : Ptr) (s : K.σb) (G : ThreadId → Gh) (m : Mem)
    (_ : Nat) : Prop :=
  m.current = u ∧ (K.iOf s).toNat ≤ n.toNat ∧
    Inv n (Conc.upd G u (.bump p (K.iOf s).toNat false)) m ∧
    Ex (Conc.upd G u (.bump p (K.iOf s).toNat false)) m

/-- `bump`'s loop ends after `n` increments. -/
def CounterCode.bumpPost (u : ThreadId) (p : Ptr) (r : K.Eb × K.σb) (G : ThreadId → Gh) (m : Mem)
    (_ : Nat) : Prop :=
  r.1 = K.bstop ∧ m.current = u ∧ Inv n (Conc.upd G u (.bump p n.toNat false)) m ∧
    Ex (Conc.upd G u (.bump p n.toNat false)) m

/-- One repeat of `bump`'s loop: one increment and a stop, or the end. -/
theorem CounterCode.bump_body (p : Ptr) (u : ThreadId) (s : K.σb) (G : ThreadId → Gh) (m : Mem)
    (d : Nat) (h : K.bumpInv n u p s G m d) :
    (K.P n).WP u ((K.bbody p).run s) (fun r G' m' d' =>
      if K.bagain r.1 then K.bumpInv n u p r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : K.σb) => 0) s)
      else K.bumpPost n u p r G' m' d') G m d := by
  rw [K.bbody_eq, bumpBodyOf]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
  -- the body's step tick: the invariant does not read the step count
  refine WP.bind (WP.callMC_tick ?_)
  dsimp only
  replace h : K.bumpInv n u p s G { m with ticks := m.ticks + 1 } d := h
  generalize { m with ticks := m.ticks + 1 } = m at h ⊢
  obtain ⟨hcur, hle, hi, he⟩ := h
  have hg : (Conc.upd G u (.bump p (K.iOf s).toNat false)) u = .bump p (K.iOf s).toNat false :=
    Conc.upd_self _ _ _
  have hnd : ∀ q, (Conc.upd G u (.bump p (K.iOf s).toNat false)) m.current ≠
      .bump q n.toNat true := by
    rw [hcur, hg]; intro q h; injection h with _ _ h3; cases h3
  have hlt₀ : m.current < m.threads.size := by rw [hcur]; exact (inv_kid n hi hg).2.1
  have hcs₀ : m.clocks.size = m.threads.size := by
    obtain ⟨_, _, _, _, _, h1, h2, _⟩ := hi; rw [h1, h2]
  refine WP.bind (WP.callMC_ptrProject (proj_ctx n hi he hg (k := 8) (by decide)) ?_)
  dsimp only
  refine WP.bind (WP.liftM (fun e h => (load_n_noErr n hi he hg hcur e h).elim)
    fun a m₁ hl => ?_)
  obtain ⟨ha, o, rfl⟩ := load_n n hi he hg hl
  subst a
  have hi₁ := inv_recordAt (b := 1) (o := o) (len := 4) (k := .read) n hi hnd hlt₀ (by decide)
  have he₁ := ex_recordAt (b := 1) (o := o) (l := 4) (k := .read) he (.inl ⟨rfl, rfl⟩) hlt₀ hcs₀
  refine ⟨rfl, ?_⟩
  simp only
  split
  · rename_i hlt
    simp only [StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
    refine WP.bind (WP.liftM (fun e h => (load_cnt_noErr n hi₁ he₁ hg hcur e h).elim)
      fun a m₂ hl₂ => ?_)
    obtain ⟨ha, o₂, rfl⟩ := load_cnt n hi₁ he₁ hg hl₂
    subst a
    have hi₂ := inv_recordAt (b := 1) (o := o₂) (len := 8) (k := .read) n hi₁ hnd hlt₀ (by decide)
    have he₂ := ex_recordAt (b := 1) (o := o₂) (l := 8) (k := .read) he₁ (.inl ⟨rfl, rfl⟩) hlt₀
      (by simp [Mem.recordAt, hcs₀])
    refine ⟨rfl, ?_⟩
    simp only [atomicRmwC, StateT.run_bind, bind_assoc]
    refine WP.bind (WP.pickC fun k hk => ⟨.bump p (K.iOf s).toNat false, ⟨hi₂, he₂⟩,
      fun G₁ m₃ hg₁ hie₃ c hcr => ?_⟩)
    obtain ⟨hi₃, he₃⟩ := hie₃
    have hi₃' := inv_current (u := u) n hi₃
    have he₃' : Ex G₁ { m₃ with current := u } := he₃
    have hnd₃ : ∀ q, G₁ ({ m₃ with current := u } : Mem).current ≠ .bump q n.toNat true := by
      show ∀ q, G₁ u ≠ _; rw [hg₁]; intro q h; injection h with _ _ h3; cases h3
    have hlt₃ : ({ m₃ with current := u } : Mem).current < ({ m₃ with current := u } : Mem).threads.size :=
      (inv_kid n hi₃ hg₁).2.1
    refine WP.bind (WP.callMC (fun e h => by
      exact (rmw_noErr n hi₃' he₃' hnd₃ hlt₃ hcr e h).elim)
      fun old m₄ hr => ?_)

    obtain ⟨hi₄, he₄, hc₄⟩ := inv_rmw n hi₃' he₃' hg₁ rfl hr
    refine ⟨inv_size n hi₃' hi₄ (Conc.upd_ne _ _ (Nat.ne_of_lt (inv_kid n hi₃ hg₁).1)), ?_⟩
    have hlt' : (K.iOf s).toNat < n.toNat := by simpa [lt, BitVec.ult] using hlt
    refine WP.bind (WP.callRC (fun e h => (add_one_noErr (a := K.iOf s)
      (by have := n.isLt; omega) e h).elim) fun i' hadd => ?_)
    have hin : i'.toNat = (K.iOf s).toNat + 1 := add_one_ok hadd (by have := n.isLt; omega)
    simp only [StateT.run_modify, StateT.run_pure, pure_bind]
    refine WP.pure' ?_
    simp only [K.bagain_rep, ↓reduceIte]
    refine ⟨⟨by rw [hc₄], by simp only [K.iOf_setI]; omega,
      by simp only [K.iOf_setI]; rw [hin]; exact hi₄,
      by simp only [K.iOf_setI]; rw [hin]; exact he₄⟩, .inl ?_⟩
    omega
  · rename_i hge
    simp only [StateT.run_pure, pure_bind]
    refine WP.pure' ?_
    have hge' : ¬ (K.iOf s).toNat < n.toNat := by simpa [lt, BitVec.ult] using hge
    have heq : (K.iOf s).toNat = n.toNat := by omega
    simp only [K.bagain_stop, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, hcur, heq ▸ hi₁, heq ▸ he₁⟩

/-- 4 distinct thread ids in `1 … 4` are all of them. -/
theorem all_joined {J : List Nat} (hnd : J.Nodup) (hl : J.length = 4)
    (hr : ∀ u ∈ J, 1 ≤ u ∧ u ≤ 4) : ∀ u, 1 ≤ u → u ≤ 4 → u ∈ J := by
  intro u h1 h2
  apply Classical.byContradiction
  intro hu
  have hsub : J ⊆ (List.range' 1 4).erase u := by
    intro v hv
    obtain ⟨a, b⟩ := hr v hv
    have hvu : v ≠ u := fun e => hu (e ▸ hv)
    exact (List.mem_erase_of_ne hvu).mpr (List.mem_range'_1.mpr ⟨a, by omega⟩)
  have := hnd.length_le_of_subset hsub
  rw [List.length_erase_of_mem (List.mem_range'_1.mpr ⟨h1, by omega⟩)] at this
  simp at this; omega

/-- `main`'s load after the 4 joins reads `4 * n`: every thread did `n` increments, and `main`'s
clock is `≥` every message's clock, so only the newest message is a read option. -/
theorem final_load {G : ThreadId → Gh} {m m' : Mem} {J : List Nat} {w c : Nat}
    {v : BitVec 32}
    (hi : Inv n G m) (hG0 : G 0 = .main 4 J w) (hJ4 : J.length = 4) (hcur : m.current = 0)
    (h : ((atomicLoadAt c .seqCst 4 counterPtr).run m).run = some (.ok (v, m'))) :
    v = BitVec.ofNat 32 (4 * n.toNat) ∧ m'.threads = m.threads ∧ m'.blocks = m.blocks ∧
      m'.ClocksLe := by
  have hnd' : ∀ q, G m.current ≠ .bump q n.toNat true := by
    intro q hq; rw [hcur, hG0] at hq; cases hq
  have hiR := inv_recordAt (b := 0) (o := 0) (len := 4) (k := .atomicRead) (hn1 := by decide) n hi hnd' (by
    obtain ⟨s, J, w, -, -, hsz, -⟩ := hi; rw [hcur, hsz]; exact Nat.succ_pos _)
  obtain ⟨s, J', w', hG0', hs4, hsz, hcs, hkid, hnone, hnd, hJ, hjoined, hj0, hctx, hcnt, hfp⟩ := hi
  rw [hG0] at hG0'; cases hG0'
  have hall := all_joined hnd hJ4 fun u hu => ⟨(hJ u hu).1, (hJ u hu).2.1⟩
  have htot : total G 4 = 4 * n.toNat := by
    have : ∀ k : Nat, k < 4 → (G (k + 1)).count = n.toNat := by
      intro k hk
      obtain ⟨-, -, ⟨p, hp⟩, -⟩ := hJ (k + 1) (hall (k + 1) (by omega) (by omega))
      rw [hp]; rfl
    simp only [total, List.range_succ, List.range_zero, List.map, List.sum_cons, List.sum_nil,
      List.nil_append, List.cons_append, List.map_cons]
    rw [this 0 (by omega), this 1 (by omega), this 2 (by omega), this 3 (by omega)]; omega
  have hclk : ∀ u, u < m.threads.size → VClock.le (m.clocks[u]!) (m.clocks[0]!) = true := by
    intro u hu
    by_cases h0 : u = 0
    · subst h0; exact VClock.le_refl _
    · exact (hJ u (hall u (Nat.pos_of_ne_zero h0) (by rw [hsz] at hu; omega))).2.2.2.1
  obtain ⟨b, blk, o, li, m₁, pos, ha, -, hl, hpos, hd, hm'⟩ := Proto.atomicLoadAt_ok h
  obtain ⟨hb, hblk, -, -, hbs, -, ho⟩ := access_eq ha
  simp only [counterPtr, Option.some.injEq] at hb ho
  subst hb; subst ho
  obtain ⟨_, _, _, hG0R, _, hszR, hcsR, _, _, _, _, _, _, _, hcntR, hfpR⟩ := hiR
  rw [hG0] at hG0R; cases hG0R
  have hl' : ((locIdx 0 0 4).run (m.recordAt 0 0 4 .atomicRead)).run = some (.ok (li, m₁)) := hl
  obtain ⟨hcat, hth1, hcl1, hbl1, -, hcu1⟩ := cntAt_locIdx hcntR (by rw [hszR]; omega) hl'
  rw [htot] at hcat
  have hsz1 := hcat.size
  -- The newest message happened before `main`'s load.
  have hle : VClock.le ((m₁.atomics[li]!).msgs[4 * n.toNat]'(by omega)).clock
      (m₁.clocks[m₁.current]!) = true := by
    obtain ⟨u, hu, hlu⟩ := hcat.clk (4 * n.toNat) (by omega)
    rw [hth1] at hu
    have hR : ∀ w : Nat, (m.recordAt 0 0 4 .atomicRead).clocks[w]! =
        if w = 0 then VClock.bump (m.clocks[0]!) 0 else m.clocks[w]! := by
      intro w; simp only [Mem.recordAt, hcur]; rw [getElem!_set! _ _ (by rw [hcs]; omega)]
    have hcR : (m.recordAt 0 0 4 .atomicRead).current = 0 := hcur
    rw [hcl1] at hlu ⊢
    rw [hcu1, hR, hcR, ite_eq_left rfl]
    rw [hR] at hlu
    split at hlu
    · subst_vars; exact hlu
    · exact VClock.le_trans hlu (VClock.le_trans (hclk u hu) (VClock.le_bump _ _))
  have hf : floorPos m₁ li = (m₁.atomics[li]!).msgs.size - 1 := by
    have h1 := Proto.le_floorPos (by omega) hle
    have h2 := Proto.floorPos_lt (m := m₁) (li := li) (by omega)
    omega
  rw [Proto.loadOpts_floor (by omega) hf] at hpos
  have hcp : c = 0 ∧ pos = 4 * n.toNat := by
    rcases c with _ | c
    · simp at hpos; omega
    · simp at hpos
  obtain ⟨rfl, rfl⟩ := hcp
  rw [getElem!_pos (m₁.atomics[li]!).msgs _ (by omega), hcat.val _ (by omega)] at hd
  simp only [Option.some.injEq, Except.ok.injEq] at hd
  refine ⟨hd.symm, ?_, ?_, ?_⟩
  · rw [hm']; show m₁.threads = m.threads; rw [hth1]; rfl
  · rw [hm']
    simp only [Proto.loadM, Proto.acqM, Proto.observeM, AtomicOrder.isAcq, ↓reduceIte]
    rw [hbl1]; rfl
  · -- every thread joined into `main`: each clock is below its
    have hR : (m.recordAt 0 0 4 .atomicRead).ClocksLe :=
      (Mem.ClocksLe.of_threads (hcs.trans hsz.symm) (by rw [hcur]; exact hclk)).recordAt _ _ _ _
    have hcl₁ : m₁.ClocksLe := by unfold Mem.ClocksLe; rw [hcl1, hcu1]; exact hR
    rw [hm']; exact hcl₁.loadM _ _ _

/-- The preparation of `main`'s load after the 4 joins: the counter holds `4 * n`, and the load
reads the newest message only. -/
theorem final_prep {G : ThreadId → Gh} {m m₁ : Mem} {J : List Nat} {w li : Nat} {opts : Array Nat}
    (hi : Inv n G m) (hG0 : G 0 = .main 4 J w) (hJ4 : J.length = 4) (hcur : m.current = 0)
    (h : ((loadPrep 32 .seqCst 4 counterPtr false).run m).run = some (.ok ((li, opts), m₁))) :
    CntAt (4 * n.toNat) li m₁ ∧ opts = #[(m₁.atomics[li]!).msgs.size - 1] := by
  have hnd' : ∀ q, G m.current ≠ .bump q n.toNat true := by
    intro q hq; rw [hcur, hG0] at hq; cases hq
  have hiR := inv_recordAt (b := 0) (o := 0) (len := 4) (k := .atomicRead) (hn1 := by decide) n hi hnd' (by
    obtain ⟨s, J, w, -, -, hsz, -⟩ := hi; rw [hcur, hsz]; exact Nat.succ_pos _)
  obtain ⟨s, J', w', hG0', hs4, hsz, hcs, hkid, hnone, hnd, hJ, hjoined, hj0, hctx, hcnt, hfp⟩ := hi
  rw [hG0] at hG0'; cases hG0'
  have hall := all_joined hnd hJ4 fun u hu => ⟨(hJ u hu).1, (hJ u hu).2.1⟩
  have htot : total G 4 = 4 * n.toNat := by
    have : ∀ k : Nat, k < 4 → (G (k + 1)).count = n.toNat := by
      intro k hk
      obtain ⟨-, -, ⟨p, hp⟩, -⟩ := hJ (k + 1) (hall (k + 1) (by omega) (by omega))
      rw [hp]; rfl
    simp only [total, List.range_succ, List.range_zero, List.map, List.sum_cons, List.sum_nil,
      List.nil_append, List.cons_append, List.map_cons]
    rw [this 0 (by omega), this 1 (by omega), this 2 (by omega), this 3 (by omega)]; omega
  have hclk : ∀ u, u < m.threads.size → VClock.le (m.clocks[u]!) (m.clocks[0]!) = true := by
    intro u hu
    by_cases h0 : u = 0
    · subst h0; exact VClock.le_refl _
    · exact (hJ u (hall u (Nat.pos_of_ne_zero h0) (by rw [hsz] at hu; omega))).2.2.2.1
  obtain ⟨b, blk, o, ha, -, hl, rfl⟩ := Proto.loadPrep_ok h
  simp only [Bool.false_eq_true, ↓reduceIte] at ha hl
  obtain ⟨hb, hblk, -, -, hbs, -, ho⟩ := access_eq ha
  simp only [counterPtr, Option.some.injEq] at hb ho
  subst hb; subst ho
  obtain ⟨_, _, _, hG0R, _, hszR, hcsR, _, _, _, _, _, _, _, hcntR, hfpR⟩ := hiR
  rw [hG0] at hG0R; cases hG0R
  have hl' : ((locIdx 0 0 4).run (m.recordAt 0 0 4 .atomicRead)).run = some (.ok (li, m₁)) := hl
  obtain ⟨hcat, hth1, hcl1, -, -, hcu1⟩ := cntAt_locIdx hcntR (by rw [hszR]; omega) hl'
  rw [htot] at hcat
  have hsz1 := hcat.size
  -- The newest message happened before `main`'s load.
  have hle : VClock.le ((m₁.atomics[li]!).msgs[4 * n.toNat]'(by omega)).clock
      (m₁.clocks[m₁.current]!) = true := by
    obtain ⟨u, hu, hlu⟩ := hcat.clk (4 * n.toNat) (by omega)
    rw [hth1] at hu
    have hR : ∀ w : Nat, (m.recordAt 0 0 4 .atomicRead).clocks[w]! =
        if w = 0 then VClock.bump (m.clocks[0]!) 0 else m.clocks[w]! := by
      intro w; simp only [Mem.recordAt, hcur]; rw [getElem!_set! _ _ (by rw [hcs]; omega)]
    have hcR : (m.recordAt 0 0 4 .atomicRead).current = 0 := hcur
    rw [hcl1] at hlu ⊢
    rw [hcu1, hR, hcR, ite_eq_left rfl]
    rw [hR] at hlu
    split at hlu
    · subst_vars; exact hlu
    · exact VClock.le_trans hlu (VClock.le_trans (hclk u hu) (VClock.le_bump _ _))
  have hf : floorPos m₁ li = (m₁.atomics[li]!).msgs.size - 1 := by
    have h1 := Proto.le_floorPos (by omega) hle
    have h2 := Proto.floorPos_lt (m := m₁) (li := li) (by omega)
    omega
  exact ⟨hcat, Proto.loadOpts_floor (by omega) hf⟩

/-- `main`'s load after the 4 joins gives no error. -/
theorem final_noErr {G : ThreadId → Gh} {m : Mem} {J : List Nat} {w c : Nat}
    (hi : Inv n G m) (he : Ex G m) (hG0 : G 0 = .main 4 J w) (hJ4 : J.length = 4)
    (hcur : m.current = 0)
    (hc : c < loadCount 32 .seqCst 4 counterPtr m ∨ loadCount 32 .seqCst 4 counterPtr m = 0 ∧ c = 0)
    (e : Error) :
    ((atomicLoadAt (n := 32) c .seqCst 4 counterPtr).run m).run ≠ some (.error e) := by
  have hnd : ∀ q, G m.current ≠ .bump q n.toNat true := by
    intro q hq; rw [hcur, hG0] at hq; cases hq
  have hlt : m.current < m.threads.size := by
    obtain ⟨s, J', w', -, -, hsz, -⟩ := hi; rw [hcur, hsz]; exact Nat.succ_pos _
  obtain ⟨-, ⟨blk, hb, hl, hs, hk, hadd⟩, -, hf, -⟩ := he
  have hacc : m.access counterPtr (intSize 32) 4 = pure (0, blk, 0) :=
    access_of (by rfl) hb hl (by simp [counterPtr]) (by simp [counterPtr, hs]; decide)
      (by simp [counterPtr]; omega)
  have hcnt1 : loadCount 32 .seqCst 4 counterPtr m ≤ 1 := by
    refine Proto.optCount_le_one fun a m' h => ?_
    obtain ⟨⟨li, opts⟩, hr, rfl⟩ := MemM.map_ok h
    obtain ⟨-, rfl⟩ := final_prep n hi hG0 hJ4 hcur hr
    simp
  have hc0 : c = 0 := by omega
  subst hc0
  refine Proto.atomicLoadAt_noErr ?_ (fun li opts m₁ h => ?_) e
  · refine Proto.loadPrep_noErr (b := 0) (o := 0) (blk := blk) (by simpa using hacc)
      (noRace_b0 hf hlt rfl) ?_
    intro e' h'
    obtain ⟨_, _, _, _, _, hszR, _, _, _, _, _, _, _, _, hcntR, hfpR⟩ :=
      inv_recordAt n hi hnd hlt (b := 0) (o := 0) (len := 4) (k := .atomicRead) (hn1 := by decide)
    refine Proto.locIdx_noErr (fun i hi' => ?_) (fun hn => (hcntR.2.1 hn).2.2) e' h'
    have hlt' := (Array.findIdx?_eq_some_iff_getElem.mp hi').1
    have hq := (Array.findIdx?_eq_some_iff_getElem.mp hi').2.1
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    rw [getElem!_pos (m.recordAt 0 0 4 .atomicRead).atomics i hlt']
    exact (hcntR.1 _ (Array.getElem_mem hlt') hq.1).2
  · obtain ⟨hct, rfl⟩ := final_prep n hi hG0 hJ4 hcur h
    have hsz := hct.size
    have hp : (m₁.atomics[li]!).msgs.size - 1 < (m₁.atomics[li]!).msgs.size := by omega
    refine ⟨_, rfl, BitVec.ofNat 32 ((m₁.atomics[li]!).msgs.size - 1), ?_⟩
    rw [getElem!_pos (m₁.atomics[li]!).msgs _ hp]
    exact hct.val _ hp

/-- After the 4 joins, `main` joined every thread. -/
theorem joined_final {G : ThreadId → Gh} {m : Mem} {J : List Nat} {w : Nat} (hi : Inv n G m)
    (he : Ex G m) (hG0 : G 0 = .main 4 J w) (hJ4 : J.length = 4) : allConsumed m := by
  obtain ⟨s, J', w', hG0', hs4, hsz, hcs, hkid, hnone, hnd, hJ, hjoined, ⟨h0, hj0⟩, -⟩ := hi
  rw [hG0] at hG0'; cases hG0'
  have hall := all_joined hnd hJ4 fun u hu => ⟨(hJ u hu).1, (hJ u hu).2.1⟩
  intro r hr
  rw [(he.2.2.2.2.1 r hr).2.2, Bool.not_false, Bool.and_true]
  obtain ⟨u, hu, rfl⟩ := Array.mem_iff_getElem.mp hr
  by_cases h : u = 0
  · subst h; exact hj0
  · obtain ⟨-, -, -, -, hu', hj⟩ := hJ u (hall u (Nat.pos_of_ne_zero h) (by omega))
    exact hj

/-! ## `main` before its first spawn -/

/-- `main` before its first spawn: one thread, no atomic location yet, and each access happened
before `main`'s clock. -/
structure PreA (m : Mem) : Prop where
  cur : m.current = 0
  th : m.threads = #[{ spawner := 0, joined := true }]
  cs : m.clocks.size = 1
  atm : m.atomics = #[]
  fp : ∀ e ∈ m.footprint, VClock.le e.clock (m.clocks[0]!) = true

/-- A step tick keeps `PreA`: it reads no step count. -/
theorem PreA.ticked {m : Mem} (h : PreA m) : PreA { m with ticks := m.ticks + 1 } :=
  ⟨h.cur, h.th, h.cs, h.atm, h.fp⟩

theorem preA_recordAt {m : Mem} {b o l : Nat} {k : AccessKind} (h : PreA m) :
    PreA (m.recordAt b o l k) := by
  obtain ⟨hc, ht, hs, ha, hf⟩ := h
  have hget : (m.recordAt b o l k).clocks[0]! = VClock.bump (m.clocks[0]!) 0 := by
    simp only [Mem.recordAt, hc]; rw [getElem!_set! _ _ (by omega), ite_eq_left rfl]
  refine ⟨hc, ht, by simp [Mem.recordAt, hs], ha, fun e he => ?_⟩
  rw [hget]
  simp only [Mem.recordAt, Array.mem_push] at he
  rcases he with he | rfl
  · exact VClock.le_trans (hf e he) (VClock.le_bump _ _)
  · simp only [hc]; exact VClock.le_refl _

theorem preA_write {m : Mem} {b o : Nat} {blk : Block} {bs : Array Byte} (h : PreA m) :
    PreA (m.write b blk o bs) := ⟨h.cur, h.th, h.cs, h.atm, h.fp⟩

theorem preA_alloc {m m' : Mem} {kind : BlockKind} {size align : Nat} {q : Ptr} (h : PreA m)
    (ha : ((alloc kind size align).run m).run = some (.ok (q, m'))) : PreA m' := by
  obtain ⟨-, rfl⟩ := Proto.alloc_ok ha; exact ⟨h.cur, h.th, h.cs, h.atm, h.fp⟩

/-- The counter's bytes do not change by a write to another block, or by `recordAccess`. -/
theorem curBytes_write {m : Mem} {b o : Nat} {blk : Block} {bs : Array Byte} (hb : b ≠ 0) :
    Proto.curBytes (m.write b blk o bs) 0 0 4 = Proto.curBytes m 0 0 4 := by
  simp [Proto.curBytes, Mem.write, Array.set!_eq_setIfInBounds, hb]

theorem curBytes_recordAt {m : Mem} {b o l : Nat} {k : AccessKind} :
    Proto.curBytes (m.recordAt b o l k) 0 0 4 = Proto.curBytes m 0 0 4 := rfl

/-- The facts of context slot `k`: the counter's address and `n`. -/
def SlotOk (bs : Array Byte) (k : Nat) : Prop :=
  (Enc.decode (bs.extract (16 * k) (16 * k + 8)) : Result Ptr).run = some (.ok counterPtr) ∧
  (Enc.decode (bs.extract (16 * k + 8) (16 * k + 12)) : Result (BitVec 32)).run = some (.ok n)

/-- The two stores of slot `k` keep slots `0 … k - 1` and fill slot `k`. -/
theorem slots_step {bs : Array Byte} {k : Nat} (hs : ∀ j < k, SlotOk n bs j)
    (hsz : 16 * k + 12 ≤ bs.size) :
    ∀ j < k + 1, SlotOk n (writeBytes (writeBytes bs (16 * k) (Enc.encode counterPtr))
      (16 * k + 8) (Enc.encode n)) j := by
  have h8 : (Enc.encode counterPtr).size = 8 := LawfulEnc.size_encode _
  have h4 : (Enc.encode n).size = 4 := LawfulEnc.size_encode _
  have hsz1 : (writeBytes bs (16 * k) (Enc.encode counterPtr)).size = bs.size :=
    writeBytes_size _ _ _ (by omega)
  intro j hj
  -- A read of `len` bytes at `o` that misses both writes, or hits one of them.
  have miss : ∀ o len, o + len ≤ 16 * k ∨ 16 * k + 12 ≤ o → o + len ≤ bs.size →
      (writeBytes (writeBytes bs (16 * k) (Enc.encode counterPtr)) (16 * k + 8)
        (Enc.encode n)).extract o (o + len) = bs.extract o (o + len) := by
    intro o len hd hl
    rw [extract_writeBytes_disjoint _ _ _ _ _ (by omega) (by omega) (by omega),
      extract_writeBytes_disjoint _ _ _ _ _ (by omega) (by omega) (by omega)]
  by_cases hjk : j < k
  · obtain ⟨hp, hv⟩ := hs j hjk
    refine ⟨?_, ?_⟩
    · rw [miss (16 * j) 8 (by omega) (by omega)]; exact hp
    · have := miss (16 * j + 8) 4 (by omega) (by omega)
      rw [show 16 * j + 8 + 4 = 16 * j + 12 by omega] at this
      rw [this]; exact hv
  · have hj' : j = k := by omega
    subst hj'
    refine ⟨?_, ?_⟩
    · have e1 := extract_writeBytes_disjoint (writeBytes bs (16 * j) (Enc.encode counterPtr))
        (16 * j + 8) (Enc.encode n) (16 * j) 8 (by omega) (by omega) (by omega)
      have e2 := extract_writeBytes bs (16 * j) (Enc.encode counterPtr) (by omega)
      rw [h8] at e2
      rw [e1, e2]
      exact congrArg ExceptT.run (LawfulEnc.decode_encode counterPtr)
    · have e := extract_writeBytes (writeBytes bs (16 * j) (Enc.encode counterPtr)) (16 * j + 8)
        (Enc.encode n) (by omega)
      rw [h4, show 16 * j + 8 + 4 = 16 * j + 12 by omega] at e
      rw [e]
      exact congrArg ExceptT.run (LawfulEnc.decode_encode n)

/-- `main` before its first spawn, the facts of strict mode: the three blocks, and each access is
a write to a context or the counter, or an access to the handles. -/
def PreB (m : Mem) : Prop :=
  BlkAt m 1 64 8 ∧ BlkAt m 0 4 4 ∧ BlkAt m 2 32 8 ∧
    ∀ e ∈ m.footprint, ((e.block = 1 ∨ e.block = 0) ∧ e.kind = .write) ∨ e.block = 2

/-- Before the first spawn, no access races: every access happened before. -/
theorem noRace_pre {m : Mem} {b o l : Nat} {k : AccessKind} (h : PreA m) : NoRace m b o l k :=
  Proto.noRace_of fun e he _ _ _ => .inl (by rw [h.cur]; exact h.fp e he)

/-- A write before the first spawn, to a block that it fits in, keeps `PreB`. -/
theorem preB_store {m : Mem} {b o : Nat} {blk : Block} {bs : Array Byte} (h : PreB m)
    (hb : m.blocks[b]? = some blk) (hfit : o + bs.size ≤ blk.bytes.size)
    (hk : b = 1 ∨ b = 0 ∨ b = 2) :
    PreB ((m.recordAt b o bs.size .write).write b blk o bs) := by
  obtain ⟨h0, h1, h2, hf⟩ := h
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have keep : ∀ b' sz a, BlkAt m b' sz a →
      BlkAt ((m.recordAt b o bs.size .write).write b blk o bs) b' sz a := by
    rintro b' sz a ⟨blk', hb', hl, hs, hkd, ha⟩
    simp only [BlkAt, Mem.write, Mem.recordAt, Array.set!_eq_setIfInBounds]
    by_cases hbb : b = b'
    · subst hbb
      rw [hb] at hb'; cases hb'
      rw [Array.getElem?_setIfInBounds_self_of_lt hlt]
      exact ⟨_, rfl, hl, by rw [writeBytes_size _ _ _ hfit]; exact hs, hkd, ha⟩
    · rw [Array.getElem?_setIfInBounds_ne hbb]
      exact ⟨blk', hb', hl, hs, hkd, ha⟩
  refine ⟨keep _ _ _ h0, keep _ _ _ h1, keep _ _ _ h2, fun e he => ?_⟩
  simp only [Mem.write, Mem.recordAt, Array.mem_push] at he
  rcases he with he | rfl
  · exact hf e he
  · rcases hk with rfl | rfl | rfl
    · exact .inl ⟨.inl rfl, rfl⟩
    · exact .inl ⟨.inr rfl, rfl⟩
    · exact .inr rfl

/-- A store before the first spawn gives no error. -/
theorem store_noErr_pre {m : Mem} {p : Ptr} {a : Nat} {bs : Array Byte} {b o : Nat} {blk : Block}
    (hpa : PreA m) (hacc : m.access p bs.size a = pure (b, blk, o))
    (hk : blk.kind ≠ .constGlobal) (e : Error) :
    ((storeBytes p a bs).run m).run ≠ some (.error e) :=
  MemM.noErr_of_run (storeBytes_run hacc hk (noRace_pre hpa)) e

/-- `main` starts the spawns: the invariant holds with no thread spawned. -/
theorem inv_start {m : Mem} (h : PreA m)
    (hcnt : (intOfBytes 32 (Proto.curBytes m 0 0 4)).run = some (.ok 0))
    (hctx : ∀ blk, m.blocks[1]? = some blk → ∀ k < 4, SlotOk n blk.bytes k) :
    Inv n (fun u => if u = 0 then .main 0 [] 0 else .none) m := by
  obtain ⟨hc, ht, hs, ha, hf⟩ := h
  have hts : m.threads.size = 1 := by rw [ht]; rfl
  refine ⟨0, [], 0, by simp, by omega, hts, hs, fun u h1 h2 => by omega, fun u hu => ?_,
    List.nodup_nil, by simp, fun u h _ => .inl (by omega), ⟨by omega, ?_⟩, hctx, ?_,
    fun e he => ⟨0, by omega, hf e he⟩⟩
  · exact ite_eq_right (Nat.ne_of_gt hu)
  · simp only [ht]; rfl
  · refine ⟨by simp [ha], fun _ => ⟨rfl, hcnt, by simp [ha]⟩, fun i hi => ?_,
      fun e he _ u hu => ?_⟩
    · simp [ha] at hi
    · rw [hts] at hu; rw [show u = 0 by omega]; exact hf e he

/-- The ghost values at the start: `main` spawned nothing. -/
def G0 : ThreadId → Gh := fun u => if u = 0 then .main 0 [] 0 else .none

/-- `main` starts the spawns: `Ex` holds. -/
theorem ex_start {m : Mem} (hpa : PreA m) (hpb : PreB m) : Ex G0 m := by
  obtain ⟨hc, ht, hs, ha, hf⟩ := hpa
  obtain ⟨h0, h1, h2, hk⟩ := hpb
  have hts : m.threads.size = 1 := by rw [ht]; rfl
  refine ⟨h0, h1, h2, fun e he => ?_, fun r hr => ?_, 0, [], 0, by simp [G0],
    fun _ _ k hk => by omega, fun u r hu hr => ?_⟩
  · rcases hk e he with ⟨hb, hw⟩ | hb
    · exact .inr (.inr (.inl ⟨hb, hw, fun u hu => by
        rw [hts] at hu; rw [show u = 0 by omega]; exact hf e he⟩))
    · exact .inr (.inr (.inr ⟨hb, hf e he⟩))
  · rw [ht] at hr
    simp at hr
    rw [hr]; exact ⟨rfl, rfl, rfl⟩
  · rw [ht, Array.getElem?_eq_none (show 1 ≤ u from hu)] at hr; cases hr


/-- The invariant of `main`'s first loop: slots `0 … local6 - 1` are filled. -/
def CounterCode.inv9 (s : K.σ) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  G = G0 ∧ (K.l6 s).toNat ≤ 4 ∧ K.hOf s = ⟨some 2, 0⟩ ∧ PreA m ∧ PreB m ∧
  (intOfBytes 32 (Proto.curBytes m 0 0 4)).run = some (.ok 0) ∧
  ∀ blk, m.blocks[1]? = some blk → ∀ k < (K.l6 s).toNat, SlotOk n blk.bytes k

/-- The end of `main`'s first loop: all 4 slots are filled. -/
def CounterCode.post9 (r : K.E × K.σ) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  r.1 = K.stop9 ∧ G = G0 ∧ K.hOf r.2 = ⟨some 2, 0⟩ ∧ PreA m ∧ PreB m ∧
  (intOfBytes 32 (Proto.curBytes m 0 0 4)).run = some (.ok 0) ∧
  ∀ blk, m.blocks[1]? = some blk → ∀ k < 4, SlotOk n blk.bytes k

theorem CounterCode.loop9_body (s : K.σ) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (h : K.inv9 n s G m d) :
    (K.P n).WP 0 ((K.l9 n counterPtr ⟨some 1, 0⟩).run s) (fun r G' m' d' =>
      if K.again9 r.1 then K.inv9 n r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun (x : K.σ) => 4 - (K.l6 x).toNat) r.2 <
          (fun (x : K.σ) => 4 - (K.l6 x).toNat) s)
      else K.post9 n r G' m' d') G m d := by
  rw [K.l9_eq, loop9Of]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine WP.bind (WP.callMC_tick ?_)
  dsimp only
  replace h : K.inv9 n s G { m with ticks := m.ticks + 1 } d := by
    obtain ⟨h1, h2, h3, hpa, h5⟩ := h; exact ⟨h1, h2, h3, hpa.ticked, h5⟩
  generalize { m with ticks := m.ticks + 1 } = m at h ⊢
  obtain ⟨rfl, hle, hhd, hpa, hpb, hcnt, hsl⟩ := h
  split
  · rename_i hlt
    have hlt' : (K.l6 s).toNat < 4 := by simpa [lt, BitVec.ult] using hlt
    simp only [StateT.run_bind, bind_assoc]
    have e8 : (Enc.encode counterPtr).size = 8 := LawfulEnc.size_encode _
    have e4 : (Enc.encode n).size = 4 := LawfulEnc.size_encode _
    obtain ⟨bk1, hbk1, hk1, hsz64, hacc1⟩ := access_blk (o := 16 * (K.l6 s).toNat)
      (len := (Enc.encode counterPtr).size) (a := 8) hpb.1 (by rw [e8]; omega)
      (fun A h => by omega) (p := (⟨some 1, 0⟩ : Ptr).elem 16 (K.l6 s))
      (by simp [Ptr.elem, Ptr.add])
    -- `&ctxs[i]` (`ptrProject`, MM-3): in bounds of the 64-byte block
    have pr₁ : (ptrProject (⟨some 1, 0⟩ : Ptr) (·.elem 16 (K.l6 s))).run m =
        pure ((⟨some 1, 0⟩ : Ptr).elem 16 (K.l6 s), m) := by
      obtain ⟨-, hblk1, -, -, hn1, -⟩ := access_eq hacc1
      exact ptrProject_run _ rfl (inBounds_of rfl hblk1 (by decide) (by simp))
        (by simpa using inBounds_of_access hacc1 0 (Nat.zero_le _))
    refine WP.bind (WP.callMC_checkIndex (by simpa using hlt') ?_)
    refine WP.bind (WP.callMC_ptrProject pr₁ ?_)
    dsimp only
    refine WP.bind (WP.liftM (fun e h => (store_noErr_pre hpa hacc1 hk1 e h).elim)
      fun _ m₁ hs₁ => ?_)
    obtain ⟨b, blk, o, ha, -, rfl⟩ := Proto.store_ok hs₁
    obtain ⟨hb, hblk, -, -, hsz1, -, ho⟩ := access_eq ha
    simp only [Ptr.elem, Ptr.add, Option.some.injEq] at hb
    subst hb
    have ho' : o = 16 * (K.l6 s).toNat := by rw [ho]; simp only [Ptr.elem, Ptr.add]; omega
    subst ho'
    refine ⟨rfl, ?_⟩
    have hbe : blk = bk1 := by
      rw [ha] at hacc1
      have := congrArg ExceptT.run hacc1
      simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at this
      first | exact this | exact this.symm
    subst hbe
    have hpa1 := preA_write (b := 1) (blk := blk) (o := 16 * (K.l6 s).toNat)
      (bs := Enc.encode counterPtr) (preA_recordAt (b := 1) (o := 16 * (K.l6 s).toNat)
        (l := (Enc.encode counterPtr).size) (k := .write) hpa)
    have hpb1 := preB_store (o := 16 * (K.l6 s).toNat) (bs := Enc.encode counterPtr) hpb hblk
      (by rw [e8, hsz64]; omega) (.inl rfl)
    obtain ⟨bk2, hbk2, hk2, -, hacc2⟩ := access_blk (o := 16 * (K.l6 s).toNat + 8)
      (len := (Enc.encode n).size) (a := 4) hpb1.1 (by rw [e4]; omega)
      (fun A h => by omega) (p := ((⟨some 1, 0⟩ : Ptr).elem 16 (K.l6 s)).add 8)
      (by simp [Ptr.elem, Ptr.add] <;> omega)
    -- `&ctxs[i].n`
    have pr₂ : (ptrProject ((⟨some 1, 0⟩ : Ptr).elem 16 (K.l6 s)) (·.add 8)).run
        (Mem.write (m.recordAt 1 (16 * (K.l6 s).toNat) (Enc.encode counterPtr).size .write) 1 blk
          (16 * (K.l6 s).toNat) (Enc.encode counterPtr)) =
        pure (((⟨some 1, 0⟩ : Ptr).elem 16 (K.l6 s)).add 8, Mem.write (m.recordAt 1
          (16 * (K.l6 s).toNat) (Enc.encode counterPtr).size .write) 1 blk (16 * (K.l6 s).toNat)
          (Enc.encode counterPtr)) := by
      obtain ⟨-, hblk2, -, h02, hn2, -⟩ := access_eq hacc2
      exact ptrProject_add_run
        (inBounds_of (by simp [Ptr.elem]) hblk2 (by simp [Ptr.elem, Ptr.add]; omega) (by simp [Ptr.elem, Ptr.add] at hn2 ⊢; omega))
        (by simpa using inBounds_of_access hacc2 0 (Nat.zero_le _))
    refine WP.bind (WP.callMC_ptrProject pr₂ ?_)
    dsimp only
    refine WP.bind (WP.liftM (fun e h => (store_noErr_pre hpa1 hacc2 hk2 e h).elim)
      fun _ m₂ hs₂ => ?_)
    obtain ⟨b2, blk2, o2, ha2, -, rfl⟩ := Proto.store_ok hs₂
    obtain ⟨hb2, hblk2, -, -, hsz2, -, ho2⟩ := access_eq ha2
    simp only [Ptr.elem, Ptr.add, Option.some.injEq] at hb2
    subst hb2
    have ho2' : o2 = 16 * (K.l6 s).toNat + 8 := by rw [ho2]; simp only [Ptr.elem, Ptr.add]; omega
    subst ho2'
    have hb0 : 1 < m.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
    have hblk2' : blk2 = Block.mk (writeBytes blk.bytes (16 * (K.l6 s).toNat)
        (Enc.encode counterPtr)) blk.align blk.kind blk.live blk.addr := by
      simp only [Mem.write, Mem.recordAt, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds_self_of_lt hb0, Option.some.injEq] at hblk2
      exact hblk2.symm
    subst hblk2'
    refine ⟨rfl, ?_⟩
    simp only [StateT.run_pure, pure_bind, StateT.run_bind]
    refine WP.bind (WP.callRC (fun e h => (add_one_noErr (a := (K.l6 s)) (by omega) e h).elim)
      fun k' hadd => ?_)
    have hkn : k'.toNat = (K.l6 s).toNat + 1 := add_one_ok hadd (by omega)
    simp only [StateT.run_modify, pure_bind]
    refine WP.pure' ?_
    simp only [K.again9_rep, ↓reduceIte]
    refine ⟨⟨rfl, by rw [K.l6_set6]; omega, by rw [K.h_set6]; exact hhd,
      preA_write (preA_recordAt (preA_write (preA_recordAt hpa))),
      preB_store (o := 16 * (K.l6 s).toNat + 8) (bs := Enc.encode n) hpb1 hblk2
        (by simp only [e4]; rw [writeBytes_size _ _ _ (by rw [e8, hsz64]; omega), hsz64]; omega)
        (.inl rfl), ?_, ?_⟩,
      .inr ⟨trivial, by show 4 - (K.l6 (K.set6 k' s)).toNat < 4 - (K.l6 s).toNat
                        rw [K.l6_set6]; omega⟩⟩
    · rw [curBytes_write (by omega), curBytes_recordAt, curBytes_write (by omega),
        curBytes_recordAt]
      exact hcnt
    · intro blk' hb' j hj
      simp only [Mem.write, Mem.recordAt, Array.set!_eq_setIfInBounds] at hb'
      rw [Array.getElem?_setIfInBounds_self_of_lt (by simpa using hb0), Option.some.injEq] at hb'
      subst hb'
      simp only [Ptr.elem, Ptr.add, e8, e4] at hsz1 hsz2
      have hsz8 : 16 * (K.l6 s).toNat + 8 ≤ blk.bytes.size := by omega
      have hsz12 : 16 * (K.l6 s).toNat + 12 ≤ blk.bytes.size := by
        rw [writeBytes_size _ _ _ (by rw [e8]; exact hsz8)] at hsz2; omega
      exact slots_step n (hsl blk hblk) hsz12 j (by rw [K.l6_set6, hkn] at hj; exact hj)
  · rename_i hge
    have hge' : ¬ (K.l6 s).toNat < 4 := by simpa [lt, BitVec.ult] using hge
    simp only [StateT.run_pure, pure_bind]
    refine WP.pure' ?_
    simp only [K.again9_stop, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, hhd, hpa, hpb, hcnt, fun blk hb k hk => hsl blk hb k (by omega)⟩

/-- The invariant of `main`'s spawn loop: it spawned `local29` threads, and the cleanup
counter `started` agrees with the loop index. -/
def CounterCode.inv32 (s : K.σ) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  (K.st s) = (K.l29 s) ∧ (K.l29 s).toNat ≤ 4 ∧ m.current = 0 ∧
    Inv n (Conc.upd G 0 (.main (K.l29 s).toNat [] 0)) m ∧
    Ex (Conc.upd G 0 (.main (K.l29 s).toNat [] 0)) m

def CounterCode.post32 (r : K.E × K.σ) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  r.1 = K.stop32 ∧ m.current = 0 ∧ Inv n (Conc.upd G 0 (.main 4 [] 0)) m ∧
    Ex (Conc.upd G 0 (.main 4 [] 0)) m

theorem CounterCode.loop32_body (s : K.σ) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (h : K.inv32 n s G m d) :
    (K.P n).WP 0 ((K.l32 ⟨some 1, 0⟩ ⟨some 2, 0⟩).run s) (fun r G' m' d' =>
      if K.again32 r.1 then K.inv32 n r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun (_ : K.σ) => 0) r.2 < (fun (_ : K.σ) => 0) s)
      else K.post32 n r G' m' d') G m d := by
  rw [K.l32_eq, loop32Of]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine WP.bind (WP.callMC_tick ?_)
  dsimp only
  replace h : K.inv32 n s G { m with ticks := m.ticks + 1 } d := h
  generalize { m with ticks := m.ticks + 1 } = m at h ⊢
  obtain ⟨hstarted, hle, hcur, hi, he⟩ := h
  split
  · rename_i hlt
    have hlt' : (K.l29 s).toNat < 4 := by simpa [lt, BitVec.ult] using hlt
    simp only [StateT.run_bind, bind_assoc]
    -- `&handles[i]`, `&ctxs[i]` (`ptrProject`, MM-3)
    have prH : (ptrProject (⟨some 2, 0⟩ : Ptr) (·.elem 8 (K.l29 s))).run m =
        pure ((⟨some 2, 0⟩ : Ptr).elem 8 (K.l29 s), m) := by
      obtain ⟨blk, hb, -, hsz, -⟩ := he.2.2.1
      exact ptrProject_run _ rfl (inBounds_of rfl hb (by decide) (by simp))
        (inBounds_of rfl hb (by simp [Ptr.elem, Ptr.add]; omega) (by simp [Ptr.elem, Ptr.add, hsz]; omega))
    have prC : (ptrProject (⟨some 1, 0⟩ : Ptr) (·.elem 16 (K.l29 s))).run m =
        pure ((⟨some 1, 0⟩ : Ptr).elem 16 (K.l29 s), m) := by
      obtain ⟨blk, hb, -, hsz, -⟩ := he.1
      exact ptrProject_run _ rfl (inBounds_of rfl hb (by decide) (by simp))
        (inBounds_of rfl hb (by simp [Ptr.elem, Ptr.add]; omega) (by simp [Ptr.elem, Ptr.add, hsz]; omega))
    refine WP.bind (WP.callMC_checkIndex (by simpa using hlt') ?_)
    refine WP.bind (WP.callMC_ptrProject prH ?_)
    refine WP.bind (WP.callMC_checkIndex (by simpa using hlt') ?_)
    refine WP.bind (WP.callMC_ptrProject prC ?_)
    dsimp only
    refine WP.bind (WP.spawnC fun k hk => ⟨.main (K.l29 s).toNat [] 0, ⟨hi, he⟩,
      fun G₁ m₁ hg₁ hie₁ => ⟨_, K.init_sw n _, fun child m₂ hf => ?_⟩⟩)
    obtain ⟨hi₁, he₁⟩ := hie₁
    have hsz₁ : m₁.threads.size = (K.l29 s).toNat + 1 := by
      obtain ⟨s', J', w', hG', -, h, -⟩ := hi₁; rw [hg₁] at hG'; cases hG'; exact h
    have hcs₁ : m₁.clocks.size = m₁.threads.size := by
      obtain ⟨s', J', w', hG', -, h1, h2, -⟩ := hi₁; rw [h1, h2]
    obtain ⟨he₂, hcur₂, -⟩ := ex_fork (G' := G₁) he₁ hg₁ rfl hcs₁ (by omega) hf
    have hch : child = (K.l29 s).toNat + 1 := by rw [(fork_ok hf).1]; exact hsz₁
    obtain ⟨bk, hbk, hkk, -, hacc⟩ := access_blk (o := 8 * (K.l29 s).toNat)
      (len := (Enc.encode child).size) (a := 8) he₂.2.2.1
      (by rw [show (Enc.encode child).size = 8 from LawfulEnc.size_encode _]; omega)
      (fun A h => by omega) (p := (⟨some 2, 0⟩ : Ptr).elem 8 (K.l29 s))
      (by simp [Ptr.elem, Ptr.add])
    simp only [StateT.run_bind, bind_assoc]
    refine WP.bind (WP.liftM (fun e h => (MemM.noErr_of_run
      (storeBytes_run hacc hkk (noRace_b2 he₂.2.2.2.1 hcur₂)) e h).elim) fun _ m₃ hs₃ => ?_)
    obtain ⟨hc, hcur₃, hi₃⟩ := inv_spawn n hi₁ hg₁ hlt' hf hs₃ (by simp [Ptr.elem, Ptr.add])
    subst hc
    have he₃ := ex_handle (G := G₁)
      (G' := Conc.upd (Conc.upd G₁ ((K.l29 s).toNat + 1) (.bump (ctxPtr (K.l29 s).toNat) 0 false))
        0 (.main ((K.l29 s).toNat + 1) [] 0)) he₂ hg₁ (Conc.upd_self _ _ _) hlt' hcur₂
      (by obtain ⟨_, h⟩ := (fork_ok hf); rw [(fork_eq hf).2]; simp [hcs₁])
      (by rw [(fork_ok hf).2]; omega) (by simp [Ptr.elem, Ptr.add]) hs₃
    refine ⟨by obtain ⟨b, blk, o, -, -, rfl⟩ := Proto.store_ok hs₃; rfl, ?_⟩
    simp only [StateT.run_pure, pure_bind, StateT.run_bind, StateT.run_get]
    refine WP.bind (WP.callRC (fun e h => (add_one_noErr (a := (K.st s))
      (by rw [hstarted]; omega) e h).elim) fun started' hstartedAdd => ?_)
    have hstartedNat : started'.toNat = (K.l29 s).toNat + 1 := by
      rw [add_one_ok hstartedAdd (by rw [hstarted]; omega), hstarted]
    simp only [StateT.run_modify, StateT.run_pure, pure_bind, StateT.run_bind, K.k34_stop]
    refine WP.bind (WP.callRC (fun e h => (add_one_noErr (a := (K.l29 s)) (by omega) e h).elim)
      fun k' hadd => ?_)
    have hkn : k'.toNat = (K.l29 s).toNat + 1 := add_one_ok hadd (by omega)
    simp only [StateT.run_modify, pure_bind]
    refine WP.pure' ?_
    simp only [K.again32_rep, ↓reduceIte]
    refine ⟨⟨?_, by rw [K.l29_set29]; omega, hcur₃, ?_, ?_⟩, .inl (by omega)⟩
    · rw [K.st_set29, K.st_setSt, K.l29_set29]
      exact BitVec.eq_of_toNat_eq (hstartedNat.trans hkn.symm)
    · rw [K.l29_set29, hkn, ctxPtr_elem]
      exact hi₃
    · rw [K.l29_set29, hkn, ctxPtr_elem]
      exact he₃
  · rename_i hge
    have hge' : ¬ (K.l29 s).toNat < 4 := by simpa [lt, BitVec.ult] using hge
    simp only [StateT.run_pure, pure_bind]
    refine WP.pure' ?_
    simp only [K.again32_stop, Bool.false_eq_true, ↓reduceIte]
    have h4 : (K.l29 s).toNat = 4 := by omega
    exact ⟨rfl, hcur, h4 ▸ hi, h4 ▸ he⟩

/-- The invariant of `main`'s join loop: it joined `local85` threads (the list `J`). -/
def CounterCode.inv88 (s : K.σ) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  (K.l85 s).toNat ≤ 4 ∧ m.current = 0 ∧
    ∃ J : List Nat, J.length = (K.l85 s).toNat ∧ (∀ u ∈ J, u ≤ (K.l85 s).toNat) ∧
      Inv n (Conc.upd G 0 (.main 4 J (K.l85 s).toNat)) m ∧
      Ex (Conc.upd G 0 (.main 4 J (K.l85 s).toNat)) m

def CounterCode.post88 (r : K.E × K.σ) (G : ThreadId → Gh) (m : Mem) (_ : Nat) : Prop :=
  r.1 = K.stop88 ∧ m.current = 0 ∧ ∃ J : List Nat, J.length = 4 ∧
    Inv n (Conc.upd G 0 (.main 4 J 4)) m ∧ Ex (Conc.upd G 0 (.main 4 J 4)) m

theorem CounterCode.loop88_body (s : K.σ) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (h : K.inv88 n s G m d) :
    (K.P n).WP 0 ((K.l88 ⟨some 2, 0⟩).run s) (fun r G' m' d' =>
      if K.again88 r.1 then K.inv88 n r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun (_ : K.σ) => 0) r.2 < (fun (_ : K.σ) => 0) s)
      else K.post88 n r G' m' d') G m d := by
  rw [K.l88_eq, loop88Of]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine WP.bind (WP.callMC_tick ?_)
  dsimp only
  replace h : K.inv88 n s G { m with ticks := m.ticks + 1 } d := h
  generalize { m with ticks := m.ticks + 1 } = m at h ⊢
  obtain ⟨hle, hcur, J, hJl, hJle, hi, he⟩ := h
  have hnd : ∀ q, (Conc.upd G 0 (.main 4 J (K.l85 s).toNat)) m.current ≠ .bump q n.toNat true := by
    rw [hcur, Conc.upd_self]; intro q h; cases h
  split
  · rename_i hlt
    have hlt' : (K.l85 s).toNat < 4 := by simpa [lt, BitVec.ult] using hlt
    simp only [StateT.run_bind, bind_assoc]
    have hsz : m.threads.size = 5 := by
      obtain ⟨s', J', w', hG', -, h, -⟩ := hi; rw [Conc.upd_self] at hG'; cases hG'; exact h
    have hcs : m.clocks.size = m.threads.size := by
      obtain ⟨s', J', w', hG', -, h1, h2, -⟩ := hi; rw [h1, h2]
    have hG4 : (Conc.upd G 0 (.main 4 J (K.l85 s).toNat)) 0 = .main 4 J (K.l85 s).toNat :=
      Conc.upd_self _ _ _
    obtain ⟨-, -, B2, hfp, hsp, s', J', w', hG', hd, hop⟩ := id he
    rw [hG4] at hG'; cases hG'
    obtain ⟨bk, hbk, hbK, hbs, hacc⟩ := access_blk (o := 8 * (K.l85 s).toNat)
      (len := Enc.size ThreadId) (a := 8) B2 (by show _ + 8 ≤ 32; omega) (fun A h => by omega)
      (p := (⟨some 2, 0⟩ : Ptr).elem 8 (K.l85 s)) (by simp [Ptr.elem, Ptr.add])
    have hdec := hd bk hbk (K.l85 s).toNat hlt'
    -- `handles[i]` with `i < 4` passes its bounds check.
    simp only [checkIndex_bind_of_lt (len := (4 : BitVec 64)) (i := (K.l85 s)) (by simpa using hlt')]
    refine WP.bind (WP.callMC (fun e h => (MemM.noErr_of_run
      (load_run (v := (K.l85 s).toNat + 1) hacc hdec hbK (noRace_b2 hfp hcur)) e h).elim)
      fun tid m₁ hl => ?_)
    have hl' := hl
    rw [load_run (v := (K.l85 s).toNat + 1) hacc hdec hbK (noRace_b2 hfp hcur)] at hl'
    simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at hl'
    obtain ⟨rfl, rfl⟩ := hl'
    have hi₁ := inv_recordAt (b := 2) (o := 8 * (K.l85 s).toNat) (len := Enc.size ThreadId)
      (k := .read) n hi hnd (by rw [hcur, hsz]; decide) (by decide)
    have he₁ := ex_recordAt (b := 2) (o := 8 * (K.l85 s).toNat) (l := Enc.size ThreadId)
      (k := .read) (G := Conc.upd G 0 (.main 4 J (K.l85 s).toNat)) he (.inr (.inr ⟨rfl, hcur⟩))
      (by rw [hcur, hsz]; decide) hcs
    refine ⟨rfl, ?_⟩
    -- The join call of thread `i + 1`: its handle is open.
    have hlt₁ : (K.l85 s).toNat + 1 < m.threads.size := by rw [hsz]; omega
    have hr : (m.recordAt 2 (8 * (K.l85 s).toNat) (Enc.size ThreadId) .read).threads[
        (K.l85 s).toNat + 1]? = some _ := Array.getElem?_eq_getElem hlt₁
    have hr₁ := hsp _ (Array.getElem_mem hlt₁)
    have hjf : ∀ {G' : ThreadId → Gh} {m' : Mem} {w'}, Inv n G' m' → G' 0 = .main 4 J w' →
        ∀ h : (K.l85 s).toNat + 1 < m'.threads.size,
          (m'.threads[(K.l85 s).toNat + 1]).joined = false := by
      intro G' m' w' hi' hG₀ h
      obtain ⟨s₂, J₂, w₂, hG₂, -, -, -, -, -, -, -, hjoined, -⟩ := hi'
      rw [hG₀] at hG₂; cases hG₂
      cases hjv : (m'.threads[(K.l85 s).toNat + 1]).joined
      · rfl
      · rcases hjoined _ h hjv with h | h
        · omega
        · have := hJle _ h; omega
    have hopen := hop _ _ (Nat.succ_pos _) hr
    rw [ite_eq_right (Nat.not_succ_le_self _)] at hopen
    have hcall := inv_call n hi₁ he₁ hG4 hcur hr
    rw [Proto.upd_upd] at hcall
    refine WP.bind (WP.joinC hr (handleOpen_own hr (hr₁.1.trans hcur.symm) (hjf hi hG4 hlt₁) hopen
      (.inl hr₁.2.1)) (fun h => Nat.succ_ne_zero _ (h.trans hcur))
      fun k hk => ⟨_, hcall, fun G₁ m₂ hg₁ hie₂ => ⟨fun _ => ?_, fun hfin m' hj => ?_⟩⟩)
    · obtain ⟨hi₂, he₂⟩ := hie₂
      have hjf₂ := hjf hi₂ hg₁
      obtain ⟨s₂, J₂, w₂, hG₂, -, hsz₂, -, -, -, -, -, -, ⟨h0, hj0⟩, -⟩ := hi₂
      rw [hg₁] at hG₂; cases hG₂
      obtain ⟨-, -, -, -, hsp₂, s₃, J₃, w₃, hG₃, -, hop₂⟩ := he₂
      rw [hg₁] at hG₃; cases hG₃
      have hlt₂ : (K.l85 s).toNat + 1 < m₂.threads.size := by rw [hsz₂]; omega
      have hr₂ := Array.getElem?_eq_getElem hlt₂
      exact ⟨Nat.succ_pos _, hlt₂, trivial, joinValid_of hr₂
        ((hop₂ _ _ (Nat.succ_pos _) hr₂).trans (ite_eq_left (Nat.le_refl _))) (hjf₂ hlt₂)
        (hsp₂ _ (Array.getElem_mem hlt₂)).2.1
        (joinCycle_of_free fun r h => .inl (by
          rw [Array.getElem?_eq_getElem h0] at h; cases h; exact hj0))
        (hsp₂ _ (Array.getElem_mem hlt₂)).2.2⟩
    obtain ⟨hi₂, he₂⟩ := hie₂
    obtain ⟨p, hp⟩ := hfin
    obtain ⟨htJ, hcur', hi'⟩ := inv_join n hi₂ hg₁ ⟨p, hp⟩ hj
    have hcs₂ : m₂.clocks.size = m₂.threads.size := by
      obtain ⟨s₂, J₂, w₂, -, -, h1, h2, -⟩ := hi₂; rw [h1, h2]
    have hsz₂ : 0 < m₂.threads.size := by
      obtain ⟨s₂, J₂, w₂, -, -, h1, -⟩ := hi₂; rw [h1]; omega
    obtain ⟨he', -⟩ := ex_join
      (G' := Conc.upd G₁ 0 (.main 4 (((K.l85 s).toNat + 1) :: J) ((K.l85 s).toNat + 1)))
      he₂ (.inr ⟨4, J, _, _, hg₁, Conc.upd_self _ _ _⟩) hcs₂ hsz₂ hj
    simp only [StateT.run_pure, pure_bind, StateT.run_bind]
    refine WP.bind (WP.callRC (fun e h => (add_one_noErr (a := (K.l85 s)) (by omega) e h).elim)
      fun k' hadd => ?_)
    have hkn : k'.toNat = (K.l85 s).toNat + 1 := add_one_ok hadd (by omega)
    simp only [StateT.run_modify, pure_bind]
    refine WP.pure' ?_
    simp only [K.again88_rep, ↓reduceIte]
    refine ⟨⟨by rw [K.l85_set85]; omega, hcur', ((K.l85 s).toNat + 1) :: J, ?_, ?_,
      by rw [K.l85_set85, hkn]; exact hi', by rw [K.l85_set85, hkn]; exact he'⟩,
      .inl (by omega)⟩
    · rw [K.l85_set85, hkn, List.length_cons, hJl]
    · intro u hu
      rw [K.l85_set85, hkn]
      rcases List.mem_cons.mp hu with rfl | hu
      · exact Nat.le_refl _
      · exact Nat.le_succ_of_le (hJle u hu)
  · rename_i hge
    have hge' : ¬ (K.l85 s).toNat < 4 := by simpa [lt, BitVec.ult] using hge
    simp only [StateT.run_pure, pure_bind]
    refine WP.pure' ?_
    simp only [K.again88_stop, Bool.false_eq_true, ↓reduceIte]
    have h4 : (K.l85 s).toNat = 4 := by omega
    exact ⟨rfl, hcur, J, by omega, h4 ▸ hi, h4 ▸ he⟩

/-- `Ex` depends on the ghost values only through `main`'s. -/
theorem ex_congr {G G' : ThreadId → Gh} {m : Mem} (h0 : G' 0 = G 0) (he : Ex G m) : Ex G' m := by
  obtain ⟨h0', h1, h2, hf, hsp, s, J, w, hG, hd⟩ := he
  exact ⟨h0', h1, h2, hf, hsp, s, J, w, h0.trans hG, hd⟩

/-- A `bump` thread keeps the protocol. -/
theorem CounterCode.bump_wp (p : Ptr) (u : ThreadId) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (hg : G u = .bump p 0 false) (hi : Inv n G m) (he : Ex G m) :
    (K.P n).WP u ((fun _ => ()) <$> K.bump p) ((K.P n).QKid u) G { m with current := u } d := by
  refine WP.map ?_
  rw [K.bump_eq, bumpFn]
  refine WP.bind ?_
  show (K.P n).WP u ((fun (r : K.Eb × K.σb) => r.1) <$> StateT.run _ default) _ G _ d
  refine WP.map ?_
  simp only [StateT.run_bind, StateT.run_modify, pure_bind]
  refine WP.bind (WP.mono ?_ (WP.loop (K.bbody p) K.bagain (K.bumpInv n u p) (fun _ => 0)
    (K.bumpPost n u p) (fun s G m d h => K.bump_body n p u s G m d h) _ G _ d
    ⟨rfl, by simp [K.iOf_setI], ?_⟩))
  · rintro ⟨e, s'⟩ G' m' d' ⟨hex, hc', hi', he'⟩
    simp only at hex
    subst hex
    have hu0 : u ≠ 0 := Nat.ne_of_gt (inv_kid n hi' (Conc.upd_self _ _ _)).1
    rw [K.bk_stop]
    refine WP.pure' ?_
    simp only [K.bfin_ret]
    refine WP.pure' ⟨_, ⟨inv_finish n hi',
      ex_congr (by rw [Conc.upd_ne _ _ (Ne.symm hu0), Conc.upd_ne _ _ (Ne.symm hu0)]) he'⟩,
      ⟨p, rfl⟩⟩
  · have : (Conc.upd G u (.bump p (K.iOf (K.setI 0 default)).toNat false)) = G := by
      rw [K.iOf_setI, show (0 : BitVec 32).toNat = 0 from rfl, ← hg, upd_same]
    rw [this]; exact ⟨inv_current n hi, he⟩

/-- `main` keeps the protocol, and its result is `4 * n`. -/
theorem CounterCode.main_wp (σ : Placement) (d : Nat) :
    (K.P n).WP 0 (K.main n) (QM n) (fun u => if u = 0 then .main 0 [] 0 else .none)
      { Mem.ofGlobals σ [] with current := 0 } d := by
  rw [K.main_eq, mainOf]
  have hpa0 : PreA { Mem.ofGlobals σ [] with current := 0 } :=
    ⟨rfl, rfl, rfl, rfl, by simp [Mem.ofGlobals]⟩
  refine WP.bind (WP.liftMem' (fun _ h => .inr (alloc_err h)) fun s1 m₁ ha₁ => ?_)
  have hpa1 := preA_alloc hpa0 ha₁
  obtain ⟨rfl, hm₁⟩ := Proto.alloc_ok ha₁
  refine ⟨by rw [hm₁] <;> rfl, ?_⟩
  refine WP.bind (WP.liftMem' (fun _ h => .inr (alloc_err h)) fun s4 m₂ ha₂ => ?_)
  have hpa2 := preA_alloc hpa1 ha₂
  obtain ⟨rfl, hm₂⟩ := Proto.alloc_ok ha₂
  refine ⟨by rw [hm₂] <;> rfl, ?_⟩
  refine WP.bind (WP.liftMem' (fun _ h => .inr (alloc_err h)) fun s25 m₃ ha₃ => ?_)
  have hpa3 := preA_alloc hpa2 ha₃
  obtain ⟨rfl, hm₃⟩ := Proto.alloc_ok ha₃
  refine ⟨by rw [hm₃] <;> rfl, ?_⟩
  have e0 : ({ Mem.ofGlobals σ [] with current := 0 } : Mem).blocks.size = 0 := rfl
  have e1 : m₁.blocks.size = 1 := by rw [hm₁]; rfl
  have e2 : m₂.blocks.size = 2 := by rw [hm₂]; simp [Mem.afterAlloc, e1]
  -- The three blocks.
  have hpb3 : PreB m₃ := by
    subst hm₁ hm₂ hm₃
    refine ⟨(BlkAt.alloc _ _ _ (by decide)).afterAlloc _ _ _,
      ((BlkAt.alloc _ _ _ (by decide)).afterAlloc _ _ _).afterAlloc _ _ _, BlkAt.alloc _ _ _ (by decide),
      fun e he => ?_⟩
    simp [Mem.ofGlobals, Mem.afterAlloc] at he
  simp only [e0, e1, e2]
  refine WP.bind ?_
  show (K.P n).WP 0 ((fun (r : K.E × K.σ) => r.1) <$> StateT.run _ _) _ _ _ _
  refine WP.map ?_
  simp only [StateT.run_bind, StateT.run_get, pure_bind, bind_assoc, K.c_init, K.x_init]
  have hinit : (K.avInit 0).run = some (.ok K.av0) := congrArg ExceptT.run K.avInit_zero
  refine WP.bind (WP.callRC (fun e h => by rw [hinit] at h; cases h) fun a ha => ?_)
  rw [hinit] at ha; simp only [Option.some.injEq, Except.ok.injEq] at ha; subst ha
  -- The counter's store: its bytes read 0.
  have e4 : (Enc.encode K.av0).size = 4 := by
    rw [K.av0_bytes]; exact LawfulEnc.size_encode (α := BitVec 32) 0
  obtain ⟨bk4, hbk4, hk4, hs4, hacc4⟩ := access_blk (o := 0)
    (len := (Enc.encode K.av0).size) (a := 4) hpb3.2.1
    (by simp [e4]) (fun A h => by omega) (p := ⟨some 0, 0⟩) rfl
  refine WP.bind (WP.liftM (fun e h => (store_noErr_pre hpa3 hacc4 hk4 e h).elim)
    fun _ m₄ hs₄ => ?_)
  obtain ⟨b, blk, o, ha₄, -, hm₄⟩ := Proto.store_ok hs₄
  obtain ⟨hb, hblk, -, -, hsz, -, ho⟩ := access_eq ha₄
  simp only [Option.some.injEq] at hb; subst hb
  simp only at ho; subst ho
  have hpa4 : PreA m₄ := hm₄ ▸ preA_write (preA_recordAt hpa3)
  have hpb4 : PreB m₄ := hm₄ ▸ preB_store hpb3 hblk (by simp [e4] at hsz; rw [e4]; omega)
    (.inr (.inl rfl))
  have hc4 : (intOfBytes 32 (Proto.curBytes m₄ 0 0 4)).run = some (.ok 0) := by
    have hv : (intOfBytes 32 (Enc.encode K.av0)).run =
        some (.ok 0) := by
      rw [K.av0_bytes]
      exact congrArg ExceptT.run (LawfulEnc.decode_encode (α := BitVec 32) 0)
    have hb1 : 0 < m₃.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
    rw [hm₄]
    simp only [Proto.curBytes, Mem.write, Mem.recordAt, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds_self_of_lt hb1, Option.map_some, Option.getD_some]
    simp only [e4] at hsz
    have := extract_writeBytes blk.bytes 0 (Enc.encode K.av0)
      (by rw [e4]; simp at hsz; omega)
    rw [e4] at this; simp only [Nat.zero_add] at this
    rw [show (0 : Int).toNat = 0 from rfl, this]; exact hv
  refine ⟨by rw [hm₄]; rfl, ?_⟩
  -- The contexts' `storeUndef`.
  have e64 : (Array.replicate (Enc.size (Vector K.CC 4)) Byte.undef).size = 64 := by
    rw [Array.size_replicate, K.ctxs_size]
  obtain ⟨bk5, hbk5, hk5, -, hacc5⟩ := access_blk (o := 0)
    (len := (Array.replicate (Enc.size (Vector K.CC 4)) Byte.undef).size) (a := 8) hpb4.1
    (by simp [e64]) (fun A h => by omega) (p := ⟨some 1, 0⟩) rfl
  simp only [StateT.run_bind, StateT.run_get, pure_bind, K.x_init]
  refine WP.bind (WP.liftM (fun e h => (store_noErr_pre hpa4 hacc5 hk5 e h).elim)
    fun _ m₅ hs₅ => ?_)
  obtain ⟨b5, blk5, o5, ha₅, -, hm₅⟩ := Proto.storeUndef_ok hs₅
  obtain ⟨hb5, hblk5, -, -, hsz5, -, ho5⟩ := access_eq ha₅
  simp only [Option.some.injEq] at hb5; subst hb5
  simp only at ho5; subst ho5
  have hpa5 : PreA m₅ := hm₅ ▸ preA_write (preA_recordAt hpa4)
  have hpb5 : PreB m₅ := by
    rw [hm₅]
    have := preB_store (o := 0) (bs := Array.replicate (Enc.size (Vector K.CC 4)) Byte.undef)
      hpb4 hblk5 (by rw [e64]; simp [K.ctxs_size] at hsz5 ⊢; omega) (.inl rfl)
    simpa using this
  have hc5 : (intOfBytes 32 (Proto.curBytes m₅ 0 0 4)).run = some (.ok 0) := by
    rw [hm₅, curBytes_write (by omega), curBytes_recordAt]; exact hc4
  refine ⟨by rw [hm₅]; rfl, ?_⟩
  simp only [StateT.run_modify, pure_bind]
  -- The first loop fills the 4 contexts.
  refine WP.bind (WP.mono (fun r G' m' d' hp => ?_) (WP.loop _ _ (K.inv9 n)
    (fun x => 4 - (K.l6 x).toNat) (K.post9 n) (fun s G m d h => K.loop9_body n s G m d h) _ _ _ _
    ⟨rfl, by simp [K.l6_set6], by rw [K.h_set6, K.h_init], hpa5, hpb5, hc5,
      fun blk _ k hk => by simp [K.l6_set6] at hk⟩))
  obtain ⟨hr, rfl, hhd, hpa6, hpb6, hc6, hsl6⟩ := hp
  obtain ⟨e, s₁⟩ := r
  simp only at hr hhd
  subst hr
  simp only [K.k9_stop, StateT.run_bind, StateT.run_get, pure_bind, hhd]
  -- The handles' `storeUndef`, then the invariant holds.
  have e32 : (Array.replicate (Enc.size (Vector ThreadId 4)) Byte.undef).size = 32 := by
    simp; rfl
  obtain ⟨bk7, hbk7, hk7, -, hacc7⟩ := access_blk (o := 0)
    (len := (Array.replicate (Enc.size (Vector ThreadId 4)) Byte.undef).size) (a := 8)
    hpb6.2.2.1 (by simp [e32]) (fun A h => by omega) (p := ⟨some 2, 0⟩) rfl
  refine WP.bind (WP.liftM (fun e h => (store_noErr_pre hpa6 hacc7 hk7 e h).elim)
    fun _ m₇ hs₇ => ?_)
  obtain ⟨b7, blk7, o7, ha₇, -, hm₇⟩ := Proto.storeUndef_ok hs₇
  obtain ⟨hb7, hblk7, -, -, hsz7, -, ho7⟩ := access_eq ha₇
  simp only [Option.some.injEq] at hb7; subst hb7
  simp only at ho7; subst ho7
  have hpa7 : PreA m₇ := hm₇ ▸ preA_write (preA_recordAt hpa6)
  have hpb7 : PreB m₇ := by
    rw [hm₇]
    have := preB_store (o := 0) (bs := Array.replicate (Enc.size (Vector ThreadId 4)) Byte.undef)
      hpb6 hblk7 (by rw [e32]; simp at hsz7 ⊢; omega) (.inr (.inr rfl))
    simpa using this
  have hi₇ : Inv n G0 m₇ := by
    refine inv_start n hpa7 ?_ ?_
    · rw [hm₇, curBytes_write (by omega), curBytes_recordAt]; exact hc6
    · intro blk hb k hk
      rw [hm₇] at hb
      simp only [Mem.write, Mem.recordAt, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds_ne (show (2 : Nat) ≠ 1 by omega)] at hb
      exact hsl6 blk hb k hk
  have he₇ : Ex G0 m₇ := ex_start hpa7 hpb7
  refine ⟨by rw [hm₇]; rfl, ?_⟩
  simp only [StateT.run_modify, pure_bind]
  -- The spawn loop.
  have hG0 : Conc.upd G0 0 (.main 0 [] 0) = G0 := by
    funext u; by_cases hu : u = 0
    · subst hu; simp [Conc.upd, G0]
    · simp [Conc.upd, hu]
  refine WP.bind (WP.mono (fun r G' m' d' hp => ?_) (WP.loop _ _ (K.inv32 n)
    (fun _ => 0) (K.post32 n) (fun s G m d h => K.loop32_body n s G m d h) _ _ _ _
    ⟨by rw [K.st_set29, K.st_setSt, K.l29_set29], by simp [K.l29_set29], hpa7.cur,
      by simpa [hG0, K.l29_set29] using hi₇, by simpa [hG0, K.l29_set29] using he₇⟩))
  obtain ⟨hr, hcur8, hi₈, he₈⟩ := hp
  obtain ⟨e, s₂⟩ := r
  simp only at hr; subst hr
  simp only [K.k32_stop, StateT.run_bind, StateT.run_modify, pure_bind]
  -- The join loop.
  refine WP.bind (WP.mono (fun r G' m' d' hp => ?_) (WP.loop _ _ (K.inv88 n)
    (fun _ => 0) (K.post88 n) (fun s G m d h => K.loop88_body n s G m d h) _ _ _ _
    ⟨by simp [K.l85_set85], hcur8, [], by simp [K.l85_set85], by simp,
      by simpa [K.l85_set85] using hi₈, by simpa [K.l85_set85] using he₈⟩))
  obtain ⟨hr, hcur9, J, hJ4, hi₉, he₉⟩ := hp
  obtain ⟨e, s₃⟩ := r
  simp only at hr; subst hr
  simp only [K.k88_stop, atomicLoadC, StateT.run_bind, bind_assoc]
  -- The load after the joins.
  refine WP.bind (WP.pickC fun k hk => ⟨.main 4 J 4, ⟨hi₉, he₉⟩,
    fun G₁ m₁ hg₁ hie₁ c hcr => ?_⟩)
  obtain ⟨hi₁, he₁⟩ := hie₁
  have hi₁' := inv_current (u := 0) n hi₁
  have he₁' : Ex G₁ { m₁ with current := 0 } := he₁
  refine WP.bind (WP.callMC (fun e h => (final_noErr n hi₁' he₁' hg₁ hJ4 rfl hcr e h).elim)
    fun v m₂ hl => ?_)
  obtain ⟨hv, hth₂, hbl₂, hcl₂⟩ := final_load n hi₁' hg₁ hJ4 rfl hl
  refine ⟨by rw [hth₂], ?_⟩
  simp only [StateT.run_pure]
  refine WP.pure' ?_
  simp only
  -- The frees: the blocks are live; the threads do not change.
  have hjd : allConsumed m₂ := by
    intro r hr; rw [hth₂] at hr; exact joined_final n hi₁' he₁' hg₁ hJ4 r hr
  obtain ⟨⟨f0, hf0, hl0, -, hkf0, -⟩, ⟨f1, hf1, hl1, -, hkf1, -⟩, ⟨f2, hf2, hl2, -, hkf2, -⟩, -⟩ := he₁'
  rw [← hbl₂] at hf0 hf1 hf2
  refine WP.bind (WP.liftMem (fun e h => (free_noErr hf2 hl2 (hcl₂.freeRaces _ _) (by rw [hkf2]; nofun) e h).elim) fun x m₃ hf => ?_)
  obtain ⟨b, blk, hb, hblk, rfl⟩ := Proto.free_ok hf
  simp only [Option.some.injEq] at hb; subst hb
  refine ⟨rfl, ?_⟩
  refine WP.bind (WP.liftMem (fun e h => (free_noErr (blk := f0)
    (by simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne, hf0]) hl0
    (by exact hcl₂.freeRaces _ _) (by rw [hkf0]; nofun) e h).elim)
    fun x m₄ hf => ?_)
  obtain ⟨b, blk', hb, hblk', rfl⟩ := Proto.free_ok hf
  simp only [Option.some.injEq] at hb; subst hb
  refine ⟨rfl, ?_⟩
  refine WP.bind (WP.liftMem (fun e h => (free_noErr (blk := f1)
    (by simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne, hf1]) hl1
    (by exact hcl₂.freeRaces _ _) (by rw [hkf1]; nofun) e h).elim)
    fun x m₅ hf => ?_)
  obtain ⟨b, blk'', hb, hblk'', rfl⟩ := Proto.free_ok hf
  refine ⟨rfl, ?_⟩
  rw [K.fin_ret]
  refine WP.pure' ⟨?_, hjd⟩
  show Except.ok v = Except.ok (4 * n)
  rw [hv]
  congr 1

/-- **The spawn targets**: a target the protocol admits is a `bump` thread's on its context, so
`dispatch` runs `bump`, then its end. -/
theorem CounterCode.dispatch_wp (tgt : Tgt) (g : Gh) (hg : (K.P n).init tgt g) (u : ThreadId)
    (G : ThreadId → Gh) (m : Mem) (d : Nat) (_ : 0 < u) (hgu : G u = g) (hi : (K.P n).inv G m) :
    (K.P n).WP u (K.dispatch tgt) ((K.P n).QKid u) G { m with current := u } d := by
  cases hb : K.bumpOf tgt with
  | none => simp [P, proto, hb] at hg
  | some p =>
    obtain rfl : Gh.bump p 0 false = g := by simpa [P, proto, hb] using hg
    rw [K.dispatch_eq tgt p hb]
    exact K.bump_wp n p u G m d hgu hi.1 hi.2

/-! ## The results, for every instance -/

section Results

variable (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat}

include henv

/-- **`parallelCounter n` gives `4 * n` under every schedule** (every oracle `o`, every
`fuel`). -/
theorem CounterCode.run_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o (K.main n) (Mem.ofGlobals σ₀ [])).run =
      some (.ok (v, m))) : v = .ok (4 * n) := by
  obtain ⟨_, _, hv, -⟩ := (K.P n).run_sound env (Proto.of_available henv) K.dispatch
    (fun u => if u = 0 then .main 0 [] 0 else .none) (K.dispatch_wp n)
    (fun _ _ _ _ _ hq => hq.2) rfl (K.main_wp n σ₀) h
  exact hv

/-- **No run of `parallelCounter n` gives an error**, under any schedule: no data race, no
deadlock, no overflow, no other illegal behaviour. -/
theorem CounterCode.run_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env K.dispatch fuel o (K.main n) (Mem.ofGlobals σ₀ [])).run ≠ some (.error e) :=
  (K.P n).run_safe env (Proto.of_available henv) K.dispatch
    (fun u => if u = 0 then .main 0 [] 0 else .none) rfl (K.dispatch_wp n)
    (fun _ _ _ _ hq => hq.2) rfl (K.main_wp n σ₀)

end Results

/-! ## Non-vacuity witnesses -/

/-- The counter's location with its first message, `0`, as `main` leaves it before the
spawns. -/
def cntLoc : ALoc :=
  { block := 0, off := 0, len := 4,
    msgs := #[{ id := 0, bytes := Enc.encode (0 : BitVec 32), clock := #[], relClock := #[] }] }

/-- A memory whose block 0 is the counter, `0`, with its atomic location. -/
def cntMem : Mem :=
  { blocks := #[Witness.blk (Enc.encode (0 : BitVec 32))],
    atomics := #[cntLoc] }

theorem cntAt_cntMem : CntAt 0 0 cntMem where
  find := by decide +kernel
  only := fun l hl _ => by simp [cntMem] at hl; subst hl; exact ⟨rfl, rfl⟩
  size := rfl
  chain := fun j h => by simp [cntMem, cntLoc] at h
  val := fun j h => by
    simp [cntMem, cntLoc] at h; subst h; with_unfolding_all rfl
  last := by decide +kernel
  clk := fun j h => by
    simp [cntMem, cntLoc] at h; subst h; exact ⟨0, by decide, by with_unfolding_all rfl⟩
  plain := fun e he => by simp [cntMem] at he
  pw := fun e he => by simp [cntMem] at he

nonvacuity_witness CntAt.val := ⟨0, 0, cntMem, cntAt_cntMem, 0, by decide +kernel, trivial⟩

end Threads.Counter
