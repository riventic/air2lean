import Proofs.Iogroup.CounterInv

/-!
# `groupCounter` over all schedules: the walk of `main` and the results

After `Group.await` the result is 3 under every schedule and every choice of `Group.async` (`groupCounter_spec`), and no
schedule gives an error (`groupCounter_safe`). The protocol and its steps are in `CounterSteps.lean`; the invariant of the loop
that spawns the tasks is generated from them (`CounterInv.lean`).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Iogroup

namespace Iogroup.GroupCounter

/-- The async loop ends after 3 asyncs. -/
def spawnPost (rM : Res) (r : groupCounterExit × groupCounterLocals) (G : ThreadId → Gh) (m : Mem)
    (_ : Nat) : Prop :=
  r.1 = .br12 ∧ m.current = 0 ∧ ∃ k ≤ 3, proto.inv (upd G 0 (gSpawn rM 3 k)) m

theorem loop13_body (rM : Res) (hp : rM.Plain) (io : Io) (s : groupCounterLocals) (G : ThreadId → Gh) (m : Mem)
    (d : Nat) (h : groupCounter.loop13.inv rM s G m d) :
    proto.WP 0 ((groupCounter.loop13 io cPtr gPtr).run s) (fun r G' m' d' =>
      if groupCounter.again13 r.1 then groupCounter.loop13.inv rM r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : groupCounterLocals) => 0) s)
      else spawnPost rM r G' m' d') G m d := by
  obtain ⟨hc, _, k, rfl, hle, hk, hi⟩ := h
  unfold groupCounter.loop13
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine WP.bind ?_
  show proto.WP 0 (ConcM.liftMem Zig.tick >>= fun a => pure (a, s)) _ _ _ _
  refine WP.bind (fits.wp_tick_plain hi hc (fun h => nomatch h) hp fun m' hc' hi' => WP.pure' ?_)
  simp only [StateT.run_get, pure_bind]
  split
  · rename_i hlt
    have hlt' : s.local10.toNat < 3 := by simpa [lt, BitVec.ult] using hlt
    simp only [StateT.run_bind, bind_assoc, pure_bind]
    refine WP.bind (WP.mono ?_ (async_spec hp hlt' hk io hi'))
    rintro r G' m' d' ⟨rfl, hd', hc', k', hk', hi'⟩
    simp only [StateT.run_pure, pure_bind, StateT.run_bind]
    refine WP.bind (WP.callRC (fun e he =>
      (add_one_noErr (a := s.local10) (by have := s.local10.isLt; omega) e he).elim) fun i23 hadd => ?_)
    have h23 := add_one_ok (a := s.local10) hadd (by have := s.local10.isLt; omega)
    simp only [StateT.run_modify, StateT.run_pure, pure_bind]
    refine WP.pure' ?_
    simp only [groupCounter.again13, ↓reduceIte]
    exact ⟨⟨hc', _, k', rfl, by simp only; omega, by simp only; omega, by simp only; rw [h23]; exact hi'⟩, .inl hd'⟩
  · rename_i hge
    have hge' : ¬ s.local10.toNat < 3 := by simpa [lt, BitVec.ult] using hge
    have heq : s.local10.toNat = 3 := by omega
    simp only [StateT.run_pure, pure_bind]
    refine WP.pure' ?_
    simp only [groupCounter.again13, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, hc', k, by omega, heq ▸ hi'⟩

/-- `main`'s join of task `i + 1`, at `joins i k`. -/
theorem wp_join {σ : Type} {s : σ} {rM : Res} {i k : Nat} (u : ThreadId) (hu : u = i + 1)
    (hik : i < k) {G : ThreadId → Gh} {m : Mem} {n : Nat} (hc : m.current = 0)
    (hi : proto.inv (upd G 0 (gJoins rM i k)) m)
    {Q : Unit × σ → (ThreadId → Gh) → Mem → Nat → Prop}
    (h : ∀ k₁, n = k₁ + 1 → ∀ G₁ m', m'.current = 0 →
      ∀ rM', proto.inv (upd G₁ 0 (gJoins rM' (i + 1) k)) m' → Q ((), s) G₁ m' k₁) :
    proto.WP 0 ((joinC u : CM Tgt σ Unit).run s) Q G m n := by
  subst hu
  obtain ⟨-, hgr, -, gt, hr⟩ := task_rec (w := false) hik hi (by rw [upd_self]; rfl)
  refine WP.joinC hr (handleOpen_own hr hc.symm rfl rfl (.inr (hgr _)))
    (by rw [hc]; unfold ThreadId; omega) fun k₁ hk₁ => ⟨_, inv_claim hc hi hr, fun G₁ m₁ hg₁ hi₁ => ?_⟩
  have hX : (G₁ 0).2 = .joins i k true := by rw [hg₁]; rfl
  obtain ⟨hlt, hgr₁, h00, gt₁, hr₁⟩ := task_rec hik hi₁ hX
  have hcyc : Thread.joinCycle m₁ 0 = false :=
    joinCycle_of_free fun r hr => .inl (by rw [h00] at hr; cases hr; rfl)
  refine ⟨fun _ => ⟨Nat.succ_pos _, hlt, ⟨rfl, .inl ⟨i, k, rfl⟩⟩,
    by simp [Thread.joinValid, Mem.isGated, hr₁, hgr₁, hcyc]⟩, fun hfin m' hj => ?_⟩
  obtain ⟨hc', rM', hi'⟩ := inv_join hik hi₁ hg₁ hfin hj
  exact h k₁ hk₁ G₁ m' hc' rM' hi'

/-- `Group.await`'s joins of the tasks `i + 1 … k`, in order. -/
theorem joins_spec {σ : Type} {s : σ} {k : Nat} :
    ∀ (n i : Nat), i + n = k → ∀ {rM : Res} {G : ThreadId → Gh} {m : Mem} {d : Nat}, m.current = 0 →
      proto.inv (upd G 0 (gJoins rM i k)) m →
      ∀ {Q : PUnit × σ → (ThreadId → Gh) → Mem → Nat → Prop},
      (∀ rM' G' m' d', m'.current = 0 → proto.inv (upd G' 0 (gJoins rM' k k)) m' →
        Q (PUnit.unit, s) G' m' d') →
      proto.WP 0 ((forIn (List.range' (i + 1) n) PUnit.unit fun tid (_ : PUnit) =>
        (do joinC tid; pure (ForInStep.yield PUnit.unit) : CM Tgt σ (ForInStep PUnit))).run s)
        Q G m d
  | 0, i, hik, rM, G, m, d, hc, hi, Q, h => by
    simp only [List.range'_zero, List.forIn_nil, StateT.run_pure]
    obtain rfl : i = k := by omega
    exact WP.pure' (h rM G m d hc hi)
  | n + 1, i, hik, rM, G, m, d, hc, hi, Q, h => by
    rw [List.range'_succ]
    simp only [List.forIn_cons, StateT.run_bind, bind_assoc]
    refine WP.bind (wp_join (i + 1) rfl (by omega) hc hi fun k₁ _ G₁ m' hc' rM' hi' => ?_)
    simp only [StateT.run_pure, pure_bind]
    exact joins_spec n (i + 1) (by omega) hc' hi' h

/-- The group after `Group.await`'s take of its `k` tasks: `main` is its awaiter, if it had one. -/
def taken (k : Nat) : Array (Ptr × GroupEntry) := if k = 0 then #[] else #[(gPtr, .awaiter 0)]

/-- `Group.await`'s take of the group's `k` tasks: 1 … k. -/
theorem take_run {G : ThreadId → Gh} {m : Mem} {rM : Res} {k : Nat} (hk : k ≤ 3)
    (hi : proto.inv (upd G 0 (gSpawn rM 3 k)) m) (hc : m.current = 0) :
    ∃ m', ((Thread.groupTake gPtr).run m).run = some (.ok (⟨List.range' 1 k⟩,
        { m' with scOff := m'.scOffIf true, groups := taken k })) ∧
      m'.threads = m.threads ∧ m'.current = 0 ∧ proto.inv (upd G 0 (gSpawn rM 3 k)) m' := by
  have hg := groups_spawn hi
  have ht := grp_tasks hg hk
  have hr : (grp k).filter (·.1 != gPtr) ++
      (if (⟨List.range' 1 k⟩ : Array ThreadId).isEmpty then #[] else #[(gPtr, .awaiter 0)]) =
        taken k := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨m', hrun, hrec, hcell⟩ := Thread.groupTake_run (grp_unawaited hg _) (grpBlk hi)
    (hc.symm ▸ (inv_cell (c := m.current) hi)) (token_spawn hi)
  rw [ht, hc, hg, hr] at hrun
  rw [hc] at hcell
  exact ⟨m', hrun, hrec.threads, hrec.current.trans hc,
    proto_records hi (by rw [hc]; simp [joinedB]) hrec hcell⟩

theorem taken_no_task (k : Nat) (u : ThreadId) : (taken k).any (·.2 == .task u) = false := by
  unfold taken; split <;> simp

/-- After the `k` joins and the end of the await (`Thread.groupDone`): `main` takes the counter back (`FLock.Inv.take`), which holds 3 (`k`
tasks and `3 - k` of its own increments); every thread is joined, and the tasks' read shares of
`io` are back: `main` owns `io` alone (`ReadShared.reclaim`). -/
theorem inv_final {G : ThreadId → Gh} {m₀ : Mem} {rM : Res} {k : Nat} (hc : m₀.current = 0)
    (hi : proto.inv (upd G 0 (gJoins rM k k)) m₀) :
    ∃ m, ((Thread.groupDone gPtr ⟨List.range' 1 k⟩).run m₀).run = some (.ok ((), m)) ∧
    m.threads.size = m₀.threads.size ∧ m.current = 0 ∧
    ∃ own rX r, FOwned (upd own 0 r) rX m ∧
      ((fun r => r = own 0) ⋆ (up (pts (cPtr.add 20) 4 (BitVec.ofNat 32 3)) ⋆
        fun r => r = L.wordR m)) r ∧
      m.threads.size = k + 1 ∧ allConsumed m ∧ m.BlkOk 0 24 8 .stack ∧ m.BlkOk 1 16 1 .stack ∧
      RegionOwned IoR m (m.clocks[0]!) ∧
      ∀ u < m.threads.size, VClock.le (m.clocks[u]!) (m.clocks[0]!) = true := by
  obtain ⟨rX, hiL, hU⟩ := hi
  obtain ⟨h00, hrec, hnone, hph⟩ := hU.shape
  have hX0 : (upd G 0 (gJoins rM k k) 0).2 = .joins k k false := by rw [upd_self]; rfl
  obtain ⟨j, k', -, -, h0, -⟩ | ⟨i, k', w, -, hk3, h0, hsz, -, hjb⟩ := hph
  · exfalso; change (upd G 0 (gJoins rM k k) 0).2 = _ at h0; rw [hX0] at h0; cases h0
  obtain ⟨e1, e2⟩ : i = k ∧ k' = k := by
    change (upd G 0 (gJoins rM k k) 0).2 = _ at h0; rw [hX0] at h0; cases h0; exact ⟨rfl, rfl⟩
  subst i k'
  have hfinu : ∀ u, 1 ≤ u → u ≤ k → (upd G 0 (gJoins rM k k) u).2 = .fin := by
    intro u h1 h3
    obtain ⟨jn, gt, hr, hj, -⟩ := hrec u h1 (by rw [hsz]; unfold ThreadId at *; omega)
    have hjt := (hjb u).mpr ⟨h1, h3⟩
    unfold joinedB at hjt; rw [hr] at hjt
    have : jn = true := by
      cases jn
      · simp at hjt
      · rfl
    exact hj this
  have hF : L.Free (upd G 0 (gJoins rM k k)) := by
    intro u hu
    by_cases h0 : u = 0
    · subst h0; simp only [FLock.pl] at hu; rw [upd_self] at hu; cases hu
    · by_cases h3 : u ≤ k
      · have := (hU.jle u ((hjb u).mpr ⟨Nat.pos_of_ne_zero h0, h3⟩)).1
        simp only [FLock.pl] at hu
        rw [show L.ph (upd G 0 (gJoins rM k k) u) = (upd G 0 (gJoins rM k k) u).1.ph from rfl,
          this] at hu
        cases hu
      · have := (hiL.w.live u (LPh.ne_gone_of_held hu)).1
        rw [hsz] at this; unfold ThreadId at *; omega
  have hall : ∀ u < m₀.threads.size, VClock.le (m₀.clocks[u]!) (m₀.clocks[0]!) = true := fun u hu => by
    by_cases h0 : u = 0
    · subst h0; exact VClock.le_refl _
    · rw [hsz] at hu
      exact (hU.jle u ((hjb u).mpr ⟨Nat.pos_of_ne_zero h0, by unfold ThreadId at *; omega⟩)).2
  -- the end of the await: an access to the group and its new token, both in the protocol's rest
  have hio := hU.io.reclaim (by rw [hsz]; exact Nat.succ_pos _) hall
  have hcell : GroupCell gPtr m₀.current [] m₀ := hc.symm ▸ hU.grp.drain fun u hu => hall u (by
    unfold kids at hu; have := (List.mem_range'_1.mp hu).2; unfold ThreadId at *; omega)
  obtain ⟨m₁, hrun, hrec', -, hle⟩ := Thread.groupDone_run (tids := ⟨List.range' 1 k⟩)
    (grpBlk ⟨rX, hiL, hU⟩) hcell fun he => by
      unfold kids; rw [hsz]; cases k with
      | zero => rfl
      | succ k => cases he
  rw [hc] at hle
  obtain ⟨rG, hG, hsub⟩ := rest_group hU.rest
  have hiL := ((hiL.records hrec' (rest_group_at hU.rest)).groups
    (m₁.groups.filter (· != (gPtr, .awaiter m₁.current))) (so := m₁.scOff)).setGroup none hG hsub
  have hrest := rest_setGroup hU.rest none
  generalize hm : Mem.setGroup { m₁ with groups := _ } gPtr none = m at hrun
  replace hiL : L.Inv _ (rX.setGroup gPtr none) m := hm ▸ hiL
  rw [Mem.setGroup_eq] at hm
  have hth : m.threads = m₀.threads := by rw [← hm]; exact hrec'.threads
  have hcl : m.clocks = m₁.clocks := by rw [← hm]
  have hall₁ : ∀ u < m.threads.size, VClock.le (m.clocks[u]!) (m.clocks[0]!) = true := fun u hu => by
    rw [hcl]; exact hle u (hall u (hth ▸ hu))
  obtain ⟨rL, hR, hsep, ho⟩ := hiL.take (t := 0) hF
    (by rw [upd_self]; exact (by decide : LPh.out ≠ LPh.gone)) hall₁
    (.of_R fun _ => .up _)
  have hR3 : up (pts (cPtr.add 20) 4 (BitVec.ofNat 32 3)) rL := by
    have : R (fun u => (upd G 0 (gJoins rM k k) u).2) rL := hR
    have hc : ∀ u, 1 ≤ u → u ≤ 3 →
        (upd G 0 (gJoins rM k k) u).2.count = if u ≤ k then 1 else 0 := by
      intro u h1 h3
      split
      · rename_i h; rw [hfinu u h1 h]; rfl
      · rename_i h
        rw [show (upd G 0 (gJoins rM k k) u).2 = .none from
          hnone u (by rw [hsz]; unfold ThreadId at *; omega)]; rfl
    have h3 : sum (fun u => (upd G 0 (gJoins rM k k) u).2) = 3 := by
      show (upd G 0 (gJoins rM k k) 0).2.count + (upd G 0 (gJoins rM k k) 1).2.count +
        (upd G 0 (gJoins rM k k) 2).2.count + (upd G 0 (gJoins rM k k) 3).2.count = 3
      rw [hc 1 (by decide) (by decide), hc 2 (by decide) (by decide),
        hc 3 (by decide) (by decide), upd_self]
      show 3 - k + _ + _ + _ = 3
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
    unfold R at this; rw [h3] at this; exact this
  have hcons : allConsumed m₀ := allConsumed_of_recs fun u hu => by
    by_cases hu0 : u = 0
    · subst hu0; exact ⟨_, h00, rfl⟩
    · obtain ⟨jn, gt, hr', -, -⟩ := hrec u (Nat.pos_of_ne_zero hu0) hu
      have hjt := (hjb u).mpr ⟨Nat.pos_of_ne_zero hu0, by rw [hsz] at hu; unfold ThreadId at *; omega⟩
      unfold joinedB at hjt
      rw [hr'] at hjt
      simp only [Option.map_some, Option.getD_some, Bool.and_eq_true] at hjt
      exact ⟨_, hr', by simpa using hjt.2⟩
  refine ⟨m, hrun, congrArg Array.size hth, by rw [← hm]; exact hrec'.current.trans hc, _, _, _, ho,
    sep_mono_right (fun _ h => sep_mono_left (fun r (h : r = rL) => by subst h; exact hR3) h) hsep,
    (congrArg Array.size hth).trans hsz, allConsumed_of_threads hcons hth, blk0 hiL hrest, blk1 hiL hrest,
    fun e he hR => ?_, hall₁⟩
  have he : e ∈ m₁.footprint := by rw [← hm] at he; exact he
  rw [hcl]
  refine VClock.le_trans (hio e ((hrec'.new e he).resolve_right fun ⟨h, _⟩ => ?_) hR)
    (hrec'.clock 0)
  have := group_block (h e.off (Nat.le_refl _) (by have := hR.2.1; omega))
  rw [show e.block = 0 from hR.1] at this; cases this

/-! ## `main` -/

/-- The start: no thread. -/
def G0 : ThreadId → Gh := fun _ => (⟨.gone, rnil, rnil⟩, .none)

theorem enc_io (io : Io) : (Enc.encode io).size = 16 := LawfulEnc.size_encode io

/-- The initial mutex. -/
def mutex0 : Io_Mutex := { state := { raw := Io_Mutex_State.unlocked } }

theorem enc_mutex : Enc.encode mutex0 = Enc.encode (0 : BitVec 32) := by decide +kernel

theorem enc_mutex_size : (Enc.encode mutex0).size = 4 := by
  rw [enc_mutex]; exact LawfulEnc.size_encode _

/-- Before the first spawn, `main` retains its real plain caller part. It gives `io`, both
extents and the immutable Group bytes to the framed rest, and the mutex/counter to the lock. -/
theorem inv_start {m : Mem} {own : ThreadId → Res} {io : Io} {A A' : Nat} {rIO rStable rM rC rW : Res}
    (ho : FOwned (upd own 0 (rsum (rsum rM (rsum rC rW)) (rsum rIO rStable))) rnil m)
    (hown : ∀ u, u ≠ 0 → own u = rnil)
    (hd : FHeap.Disjoint (rsum rM (rsum rC rW)).heap (rsum rIO rStable).heap)
    (hdM : FHeap.Disjoint rM.heap (rsum rC rW).heap) (hdCW : FHeap.Disjoint rC.heap rW.heap)
    (hIO : up (bytesAt cPtr A 24 .stack (Enc.encode io)) rIO)
    (hW : up (bytesAt (cPtr.add 16) A 24 .stack (Enc.encode mutex0)) rW)
    (hC : up (bytesAt ((cPtr.add 16).add 4) A 24 .stack (Enc.encode (0 : BitVec 32))) rC)
    (hM : plain rM) (hdStable : FHeap.Disjoint rIO.heap rStable.heap)
    (hStable : (bext 0 24 .stack ⋆ (bext 1 16 .stack ⋆
      up (bytesAt gPtr A' 16 .stack (Enc.encode group0)))) rStable)
    (hA : A % 8 = 0) (hA'' : A' % 8 = 0) (hth : m.threads = #[{ spawner := 0, joined := true }])
    (hat : m.atomics = #[]) (hq : m.waiters = #[]) (hgr : m.groups = #[]) :
    proto.inv (upd G0 0 (gSpawn rM 0 0)) m := by
  have h1 : m.threads.size = 1 := by rw [hth]; rfl
  have ht : 0 < m.threads.size := by rw [h1]; decide
  -- the word's block and bytes
  have hown0 : (((up (bytesAt (cPtr.add 16) A 24 .stack (Enc.encode mutex0)) ⋆
      bext 0 24 .stack) ⋆ (plain ⋆ (bext 1 16 .stack ⋆ (up (bytesAt gPtr A' 16 .stack (Enc.encode group0)) ⋆
        (up (bytesAt ((cPtr.add 16).add 4) A 24 .stack (Enc.encode (0 : BitVec 32))) ⋆
          up (bytesAt cPtr A 24 .stack (Enc.encode io))))))))
      (upd own 0 (rsum (rsum rM (rsum rC rW)) (rsum rIO rStable)) 0) := by
    rw [upd_self]
    have h : ((plain ⋆
        (up (bytesAt ((cPtr.add 16).add 4) A 24 .stack (Enc.encode (0 : BitVec 32))) ⋆
          up (bytesAt (cPtr.add 16) A 24 .stack (Enc.encode mutex0)))) ⋆
        (up (bytesAt cPtr A 24 .stack (Enc.encode io)) ⋆ (bext 0 24 .stack ⋆
          (bext 1 16 .stack ⋆ up (bytesAt gPtr A' 16 .stack (Enc.encode group0))))))
        (rsum (rsum rM (rsum rC rW)) (rsum rIO rStable)) :=
      ⟨_, _, hd, rfl, ⟨_, _, hdM, rfl, hM, _, _, hdCW, rfl, hC, hW⟩,
        _, _, hdStable, rfl, hIO, hStable⟩
    have e : ((plain ⋆
        (up (bytesAt ((cPtr.add 16).add 4) A 24 .stack (Enc.encode (0 : BitVec 32))) ⋆
          up (bytesAt (cPtr.add 16) A 24 .stack (Enc.encode mutex0)))) ⋆
        (up (bytesAt cPtr A 24 .stack (Enc.encode io)) ⋆ (bext 0 24 .stack ⋆
          (bext 1 16 .stack ⋆ up (bytesAt gPtr A' 16 .stack (Enc.encode group0)))))) =
        ((up (bytesAt (cPtr.add 16) A 24 .stack (Enc.encode mutex0)) ⋆ bext 0 24 .stack) ⋆
        (plain ⋆ (bext 1 16 .stack ⋆ (up (bytesAt gPtr A' 16 .stack (Enc.encode group0)) ⋆
          (up (bytesAt ((cPtr.add 16).add 4) A 24 .stack (Enc.encode (0 : BitVec 32))) ⋆
            up (bytesAt cPtr A 24 .stack (Enc.encode io))))))) := by ac_rfl
    rw [e] at h; exact h
  obtain ⟨blk, hblk, hl, hA', hS', hK', hx⟩ :=
    ho.bytesOf ht (rfl : (cPtr.add 16).block = some 0) (by rw [enc_mutex_size]; decide) hown0
  have h0 : L.U32 m 0 := by
    show (intOfBytes 32 (curBytes m 0 16 4)).run = _
    unfold curBytes; rw [hblk]
    simp only [Option.map_some, Option.getD_some]
    rw [show (16 : Nat) = (cPtr.add 16).off.toNat from rfl,
      show 4 = (Enc.encode mutex0).size from enc_mutex_size.symm, hx, enc_mutex]
    exact intOfBytes_rmw 0
  -- `io` to the rest
  have ho' := ho.give (t := 0) ht (by rw [upd_self]) hd
  rw [upd_upd] at ho'
  have hGu : ∀ u, u ≠ 0 → upd G0 0 (gSpawn rM 0 0) u = G0 u := fun u h => upd_ne _ _ h
  have hjb : ∀ u, joinedB m u = false := by
    intro u; unfold joinedB
    by_cases hu : u = 0
    · subst hu; rfl
    · have : m.threads.size ≤ u := by rw [h1]; unfold ThreadId at *; omega
      simp [hu, Array.getElem?_eq_none this]
  have hkids : kids m = [] := by unfold kids; rw [h1]; rfl
  have hRest : IoRest none (rsum rIO rStable) := ⟨A, _, hA, enc_io io,
    by cases io; exact LawfulEnc.decode_encode _, rIO, rStable, hdStable, rfl, hIO,
    sep_mono_right (fun _ h => sep_mono_right (fun _ h' =>
      ⟨A', hA'', by rw [← encode_group]; exact h'⟩) h) hStable⟩
  refine ⟨rsum (rsum rIO rStable) rnil, FLock.Inv.make (t := 0) (rL := rC) (rW := rW) ho' rfl ht (fun u hu => ?_)
    (by rw [upd_self, upd_self]; rfl) (by rw [upd_self]; exact hdM) hdCW (fun l => ?_) hW.2.1 hW.2.2
    (fun u => ?_) (fun u => ?_) ?_ ⟨blk, hblk, hl, by rw [hS']; decide,
      by show (blk.addr + 16) % 4 = 0; rw [hA']; omega, by rw [hK']; decide,
      by rw [hK']; decide⟩ h0 (by rw [hat]; simp) (LockWord.waiters_empty hq)
    ((allLe_of_one h1 (VClock.le_refl _)).on _), ?_⟩
  · rw [upd_ne _ _ hu, hown u hu]
    unfold FLock.own; rw [hGu u hu]; split <;> simp [G0, FLock.prod, rnil_rsum]
  · rw [up_bytesAt_some hW rfl l, enc_mutex_size]
    refine .trans ?_ L.in_iff.symm
    show _ ↔ l.1 = 0 ∧ 16 ≤ l.2 ∧ l.2 < 16 + 4
    simp [cPtr, Ptr.add]
  · by_cases hu : u = 0
    · subst hu; rw [upd_self]; exact .inl ⟨.inl rfl, ht, rfl⟩
    · rw [hGu u hu]; exact .inr rfl
  · by_cases hu : u = 0
    · subst hu; rw [upd_self]; rfl
    · rw [hGu u hu]; rfl
  · -- the counter holds `0`
    show R _ rC
    have hsum : sum (fun u => (upd G0 0 (gSpawn rM 0 0) u).2) = 0 := by
      show (upd G0 0 (gSpawn rM 0 0) 0).2.count + (upd G0 0 (gSpawn rM 0 0) 1).2.count +
        (upd G0 0 (gSpawn rM 0 0) 2).2.count + (upd G0 0 (gSpawn rM 0 0) 3).2.count = 0
      rw [upd_self, hGu 1 (by decide), hGu 2 (by decide), hGu 3 (by decide)]; rfl
    unfold R; rw [hsum]
    exact ⟨⟨A, 24, .stack, Enc.encode (0 : BitVec 32), by simp [cPtr, Ptr.add]; omega,
      LawfulEnc.size_encode _, LawfulEnc.decode_encode _, hC.1, by decide⟩, hC.2.1, hC.2.2⟩
  · refine ⟨⟨by rw [hth]; rfl, fun u hu1 hu => by rw [h1] at hu; unfold ThreadId at *; omega,
      fun u hu => ?_, .inl ⟨0, 0, Nat.le_refl _, by decide, ?_, h1, by rw [hgr]; simp [grp], hjb⟩⟩,
      fun e he hr => .inr fun u hu => ?_, by rw [rsum_rnil, hkids]; exact hRest,
      fun v hv => (by rw [hjb v] at hv; cases hv), ?_⟩
    · show (upd G0 0 (gSpawn rM 0 0) u).2 = _
      rw [hGu u (by rw [h1] at hu; unfold ThreadId at *; omega)]; rfl
    · show (upd G0 0 (gSpawn rM 0 0) 0).2 = _; rw [upd_self]; rfl
    · -- every access to `io` happened before `main`, which owned it
      have : u = 0 := by rw [h1] at hu; unfold ThreadId at *; omega
      subst this
      have hio : rIO.heap (e.block, e.off) ≠ none :=
        (up_bytesAt_some hIO rfl _).mpr ⟨hr.1, by simp [cPtr], by rw [enc_io]; simp [cPtr]; exact hr.2.2⟩
      refine (ho.owns 0 ht).1 e he (.inl ⟨e.off, Nat.le_refl _, by have := hr.2.1; omega, ?_⟩)
      rw [upd_self]
      exact Res.excl_sep rfl rfl (.inr (Res.excl_of_heap (rsum_heap_ne_l (b := rStable) hio)))
    · rw [hkids]
      refine .of_owns (ho.owns 0 ht).1 (by rw [ho.csize]; exact ht) fun l hl => ?_
      rw [upd_self]
      exact Res.excl_sep rfl rfl (.inr (Res.excl_of_heap (rest_group_at hRest l hl)))

/-- The start memory holds the parts: `main` holds the plain mode (for its stack blocks), no
thread owns anything else, the rest is empty. -/
theorem start (σ : Placement) : FOwned plainOwn rnil { mem0 σ with current := 0 } :=
  FOwned.start0_plain σ

/-- The fresh `Counter`'s bytes in three parts: `io`, the mutex, the counter. -/
theorem split_counter {A : Nat} {r : Res}
    (h : up (bytesAt cPtr A 24 .stack (Array.replicate 24 .undef)) r) :
    (up (bytesAt cPtr A 24 .stack ((Array.replicate 24 Byte.undef).extract 0 16)) ⋆
      (up (bytesAt (cPtr.add 16) A 24 .stack
        (((Array.replicate 24 Byte.undef).extract 16).extract 0 4)) ⋆
       up (bytesAt ((cPtr.add 16).add 4) A 24 .stack
        (((Array.replicate 24 Byte.undef).extract 16).extract 4)))) r :=
  sep_mono_right (fun _ h => up_sep ⟨bytesAt_split h.1 (k := 4) (by simp), h.2⟩)
    (up_sep ⟨bytesAt_split h.1 (k := 16) (by simp), h.2⟩)

/-! The order of `main`'s resources at its stores: the store's bytes next to their block's extent. -/

theorem sep_lcomm {P Q R : FAssn} {r : Res} (h : (P ⋆ (Q ⋆ R)) r) : (Q ⋆ (P ⋆ R)) r :=
  sep_assoc (sep_mono_left (fun _ h => sep_comm h) (sep_assoc' h))

theorem order₁ {I W C b G : FAssn} {r : Res} (h : (((I ⋆ (W ⋆ C)) ⋆ b) ⋆ G) r) :
    ((I ⋆ b) ⋆ ((W ⋆ C) ⋆ G)) r := by
  have e : (((I ⋆ (W ⋆ C)) ⋆ b) ⋆ G) = ((I ⋆ b) ⋆ ((W ⋆ C) ⋆ G)) := by ac_rfl
  rw [e] at h; exact h

theorem order₂ {I W C b G : FAssn} {r : Res} (h : ((I ⋆ b) ⋆ ((W ⋆ C) ⋆ G)) r) :
    ((W ⋆ b) ⋆ (I ⋆ (C ⋆ G))) r := by
  have e : ((I ⋆ b) ⋆ ((W ⋆ C) ⋆ G)) = ((W ⋆ b) ⋆ (I ⋆ (C ⋆ G))) := by ac_rfl
  rw [e] at h; exact h

theorem order₃ {I W C b G : FAssn} {r : Res} (h : ((W ⋆ b) ⋆ (I ⋆ (C ⋆ G))) r) :
    ((C ⋆ b) ⋆ (I ⋆ (W ⋆ G))) r := by
  have e : ((W ⋆ b) ⋆ (I ⋆ (C ⋆ G))) = ((C ⋆ b) ⋆ (I ⋆ (W ⋆ G))) := by ac_rfl
  rw [e] at h; exact h

theorem order₄ {I W C b G : FAssn} {r : Res} (h : ((C ⋆ b) ⋆ (I ⋆ (W ⋆ G))) r) :
    (((C ⋆ b) ⋆ (I ⋆ W)) ⋆ G) r := by
  have e : ((C ⋆ b) ⋆ (I ⋆ (W ⋆ G))) = (((C ⋆ b) ⋆ (I ⋆ W)) ⋆ G) := by ac_rfl
  rw [e] at h; exact h

theorem order₅ {I W C b₀ b₁ G pl : FAssn} {r : Res}
    (h : (((C ⋆ b₀) ⋆ (I ⋆ W)) ⋆ ((G ⋆ b₁) ⋆ pl)) r) :
    ((pl ⋆ (C ⋆ W)) ⋆ (I ⋆ (b₀ ⋆ (b₁ ⋆ G)))) r := by
  have e : (((C ⋆ b₀) ⋆ (I ⋆ W)) ⋆ ((G ⋆ b₁) ⋆ pl)) =
      ((pl ⋆ (C ⋆ W)) ⋆ (I ⋆ (b₀ ⋆ (b₁ ⋆ G)))) := by ac_rfl
  rw [e] at h; exact h

/-- A field pointer of the `Counter` from `main`'s extent of block 0. -/
theorem projOf {m : Mem} {own : ThreadId → Res} {rO : Res} {R : FAssn} (ho : FOwned own rO m)
    (ht : 0 < m.threads.size) (h : (bext 0 24 .stack ⋆ R) (own 0)) {k : Nat} (hk : k ≤ 24) :
    (ptrProject cPtr (·.add k)).run m = pure (cPtr.add k, m) := by
  obtain ⟨blk, hb, -, hsz, -⟩ := ho.blkOf ht h
  exact ptrProject_block_run hb rfl (by decide) (by simp [cPtr, hsz]; omega)

set_option maxHeartbeats 4000000 in
theorem main_spec (σ : Placement) (io : Io) (d : Nat) :
    proto.WP 0 (groupCounter io) QM G0 { mem0 σ with current := 0 } d := by
  unfold groupCounter
  have ht0 : ({ mem0 σ with current := 0 } : Mem).threads = #[{ spawner := 0, joined := true }] :=
    rfl
  -- the `Counter`: block 0
  refine WP.bind (WP.liftMem_fownedS (by fsym : FTTriple plain _ _)
    (start σ) rfl (by rw [ht0]; decide) (by rw [plainOwn_zero]; exact plain_intro)
    fun s1 m₁ r₁ _ hr₁ ho₁ hq₁ hs₁ => ?_)
  obtain ⟨rfl, hm₁e⟩ := alloc_ok hr₁
  obtain ⟨A, b, hq₁⟩ := hq₁
  obtain ⟨⟨hpb, -, -, hA8⟩, hb₁⟩ := sep_lift.mp hq₁
  obtain rfl : b = 0 := by cases hpb; rfl
  rw [show (⟨some ({ mem0 σ with current := 0 } : Mem).blocks.size, 0⟩ : Ptr) = cPtr from rfl]
    at hb₁ ⊢
  -- the `Io.Group`: block 1; `main` retains its real plain resource for the loop and its tasks
  refine WP.bind (WP.liftMem_fownedS ((by fsym [FTriple.allocStack'] : FTTriple plain _ _).frameL
    (R := up (bytesAt cPtr A 24 .stack (Array.replicate 24 .undef)) ⋆ bext 0 24 .stack))
    ho₁ hs₁.current (by rw [hs₁.threads, ht0]; decide)
    (by rw [upd_self]; exact hb₁) fun s8 m₂ r₂ _ hr₂ ho₂ hq₂ hs₂ => ?_)
  simp only [plainOwn, upd_upd] at ho₂
  obtain ⟨rfl, hm₂e⟩ := alloc_ok hr₂
  obtain ⟨A', b', ⟨hpb', -, -, hA8'⟩, hq₂⟩ := sep_ex_ex_lift hq₂
  have hgp : (⟨some m₁.blocks.size, 0⟩ : Ptr) = gPtr := by rw [hm₁e]; rfl
  rw [hgp] at hpb' hq₂ ⊢
  obtain rfl : b' = 1 := by cases hpb'; rfl
  have hc₂ : m₂.current = 0 := hs₂.current.trans hs₁.current
  have ht₂ : m₂.threads = #[{ spawner := 0, joined := true }] := by
    rw [hs₂.threads, hs₁.threads]; rfl
  -- the `Counter`'s three parts
  have F₂ := order₁ (sep_mono_left (fun _ h => sep_mono_left (fun _ h => split_counter h) h) hq₂)
  have hsI : ((Array.replicate 24 Byte.undef).extract 0 16).size = 16 := by simp
  have hsW : (((Array.replicate 24 Byte.undef).extract 16).extract 0 4).size = 4 := by simp
  have hsC : (((Array.replicate 24 Byte.undef).extract 16).extract 4).size = 4 := by simp
  have hsG : (Array.replicate 16 Byte.undef).size = 16 := by simp
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  -- `io`
  refine WP.bind (WP.callMC_fownedS (by fsym [cPtr] : FTTriple _ _ _).frame ho₂ hc₂
    (by rw [ht₂]; decide) F₂ fun _ m₃ r₃ _ hr₃ ho₃ F₃ hs₃ => ?_)
  rw [upd_upd] at ho₃
  have hc₃ : m₃.current = 0 := hs₃.current.trans hc₂
  have ht₃ : m₃.threads = #[{ spawner := 0, joined := true }] := hs₃.threads.trans ht₂
  -- `&counter.mutex` (`ptrProject`, MM-3)
  refine WP.bind (WP.callMC_ptrProject (projOf ho₃ (by rw [ht₃]; decide)
    (by rw [upd_self]; exact sep_lcomm (sep_assoc F₃)) (k := 16) (by decide)) ?_)
  dsimp only
  refine WP.bind (WP.callMC_fownedS
    (by fsym [cPtr, Ptr.add, enc_mutex_size] : FTTriple _ _ _).frame ho₃ hc₃
    (by rw [ht₃]; decide) (order₂ F₃) fun _ m₄ r₄ _ hr₄ ho₄ F₄ hs₄ => ?_)
  rw [upd_upd] at ho₄
  have hc₄ : m₄.current = 0 := hs₄.current.trans hc₃
  have ht₄ : m₄.threads = #[{ spawner := 0, joined := true }] := hs₄.threads.trans ht₃
  -- `&counter.count` (`ptrProject`, MM-3)
  refine WP.bind (WP.callMC_ptrProject (projOf ho₄ (by rw [ht₄]; decide)
    (by rw [upd_self]; exact sep_lcomm (sep_assoc F₄)) (k := 20) (by decide)) ?_)
  dsimp only
  refine WP.bind (WP.callMC_fownedS (by fsym [cPtr, Ptr.add] : FTTriple _ _ _).frame ho₄ hc₄
    (by rw [ht₄]; decide) (order₃ F₄) fun _ m₅ r₅ _ hr₅ ho₅ F₅ hs₅ => ?_)
  rw [upd_upd] at ho₅
  have hc₅ : m₅.current = 0 := hs₅.current.trans hc₄
  have ht₅ : m₅.threads = #[{ spawner := 0, joined := true }] := hs₅.threads.trans ht₄
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  -- the `Io.Group`
  refine WP.bind (WP.callMC_fownedS (by fsym [gPtr, enc_group] : FTTriple _ _ _).frame.frameL
    ho₅ hc₅ (by rw [ht₅]; decide) (order₄ F₅) fun _ m₆ r₆ _ hr₆ ho₆ F₆ hs₆ => ?_)
  rw [upd_upd] at ho₆
  have hc₆ : m₆.current = 0 := hs₆.current.trans hc₅
  have hth₆ : m₆.threads = #[{ spawner := 0, joined := true }] := hs₆.threads.trans ht₅
  have hat₆ : m₆.atomics = #[] := by
    rw [store_atomics hr₆, store_atomics hr₅, store_atomics hr₄, store_atomics hr₃, hm₂e, hm₁e]
    rfl
  have hq₆ : m₆.waiters = #[] := by
    rw [hs₆.waiters, hs₅.waiters, hs₄.waiters, hs₃.waiters, hs₂.waiters, hs₁.waiters]; rfl
  have hgr₆ : m₆.groups = #[] := by
    rw [hs₆.groups, hs₅.groups, hs₄.groups, hs₃.groups, hs₂.groups, hs₁.groups]; rfl
  rw [writeBytes_all (a := (Array.replicate 24 Byte.undef).extract 0 16) (by rw [hsI, enc_io]),
    writeBytes_all (a := ((Array.replicate 24 Byte.undef).extract 16).extract 0 4)
      (by rw [hsW]; exact enc_mutex_size),
    writeBytes_all (a := ((Array.replicate 24 Byte.undef).extract 16).extract 4)
      (by rw [hsC]; exact LawfulEnc.size_encode _),
    writeBytes_all (a := Array.replicate 16 Byte.undef) (by rw [hsG]; exact enc_group)] at F₆
  obtain ⟨_, _, hd, rfl, ⟨rM, _, hdM, rfl, hM, rC, rW, hdCW, rfl, hC, hW⟩,
    rIO, rStable, hdStable, rfl, hIO, hStable⟩ := order₅ F₆
  have hpM : rM.Plain := Res.plain_of hM
  have hi₀ := inv_start (own := fun _ => rnil) ho₆ (fun _ _ => rfl) hd hdM hdCW hIO hW hC hM
    hdStable hStable hA8 hA8'
    hth₆ hat₆ hq₆ hgr₆
  -- the asyncs
  simp only [StateT.run_modify, pure_bind]
  refine WP.bind (WP.mono ?_ (WP.loop _ _ (groupCounter.loop13.inv rM) (fun _ => 0) (spawnPost rM)
    (loop13_body rM hpM io) { c := cPtr, g := gPtr, local10 := 0 } G0 m₆ d
    ⟨hc₆, 0, 0, rfl, by decide, Nat.le_refl _, by simpa using hi₀⟩))
  rintro ⟨e, s'⟩ G₁ m₇ d₁ ⟨rfl, hc₇, k, hk3, hi₇⟩
  -- `Group.await`: a stop, the take of the tasks, then the joins
  simp only [StateT.run_bind]
  unfold groupAwaitC
  simp only [StateT.run_bind]
  refine WP.bind (WP.bind (WP.yieldC fun d₂ _ => ⟨gSpawn rM 3 k, hi₇, fun G₂ m₇' hg₂ hi₂ => ?_⟩))
  have hi₇ : proto.inv (upd G₂ 0 (gSpawn rM 3 k)) { m₇' with current := 0 } := by
    rw [← hg₂, upd_same]
    exact fits.inv_cur 0 hi₂ (by rw [hg₂]; exact (by decide : LPh.out ≠ LPh.gone))
  generalize hm₇ : ({ m₇' with current := 0 } : Mem) = m₇ at hi₇ ⊢
  have hc₇ : m₇.current = 0 := by rw [← hm₇]
  obtain ⟨mT, hrun, hthT, hcT, hiT⟩ := take_run hk3 hi₇ hc₇
  refine WP.bind (WP.callMC_ok hrun (congrArg Array.size hthT) ?_)
  -- `main` is not an `Io` task: no cancelation
  refine WP.bind (WP.callMC (fun e he => by rw [isTask_run] at he; cases he) fun b m₈ hr => ?_)
  rw [isTask_run] at hr
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨hb, rfl⟩ := hr
  obtain rfl : b = false := by rw [← hb]; simp [hcT]
  refine ⟨rfl, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hiA := inv_await hiT (taken_no_task k)
  rw [← Array.forIn_toList]
  simp only [StateT.run_bind]
  refine WP.bind (joins_spec (k := k) (m := { mT with
      scOff := mT.scOffIf true, groups := taken k }) k 0 (by omega) hcT hiA
    fun rJoined G₄ m₁₀ d₄ hc₁₀ hi₁₀ => ?_)
  simp only [StateT.run_pure, pure_bind]
  -- `main` is no longer the group's awaiter, and the counter holds 3
  obtain ⟨mD, hdone, hszD, hc₁₁, own, rX, r, ho, hp, hsz, hja, hbk, hb1, hio, hall⟩ :=
    inv_final hc₁₀ hi₁₀
  refine WP.bind (WP.callMC_ok hdone hszD (WP.callC (WP.errnoReturn ?_)))
  -- the change of `errno` at the end of the await keeps all of that
  replace ho := ho.changeErrno
  replace hbk := hbk.changeErrno nofun
  replace hb1 := hb1.changeErrno nofun
  obtain ⟨_, _, hmD⟩ := mD.changeErrno_eq
  generalize mD.changeErrno = m₁₁ at ho hbk hb1 hmD ⊢
  replace hc₁₁ : m₁₁.current = 0 := by rw [hmD]; exact hc₁₁
  replace hsz : m₁₁.threads.size = k + 1 := by rw [hmD]; exact hsz
  replace hja : allConsumed m₁₁ := by rw [hmD]; exact hja
  replace hio : RegionOwned IoR m₁₁ (m₁₁.clocks[0]!) := by rw [hmD]; exact hio
  replace hall : ∀ u < m₁₁.threads.size, VClock.le (m₁₁.clocks[u]!) (m₁₁.clocks[0]!) = true := by
    rw [hmD]; exact hall
  simp only [StateT.run_bind]
  refine WP.bind (WP.callMC_ptrProject (projC hbk (k := 20) (by decide)) ?_)
  dsimp only
  refine WP.bind (WP.liftM_fowned
    (by fsym : FTTriple (up (pts (cPtr.add 20) 4 (BitVec.ofNat 32 3))) _ _).frame.frameL ho hc₁₁
    (by rw [hsz]; exact Nat.succ_pos _)
    (by rw [upd_self]; exact hp) fun a m₁₂ r' hr ho' hq _ _ => ?_)
  obtain ⟨-, -, -, -, -, ⟨r₃, -, -, -, hq₃, -⟩⟩ := hq
  obtain ⟨rfl, -⟩ := sep_lift.mp hq₃
  obtain ⟨b, blk, o, -, -, -, hm₁₂⟩ := load_ok hr
  simp only [StateT.run_pure]
  refine WP.pure' ?_
  -- the frees
  obtain ⟨blk₀, hblk₀, hl₀, -, -, hkc₀⟩ := hbk
  obtain ⟨blk₁, hblk₁, hl₁, -, -, hkc₁⟩ := hb1
  have hb₁₂ : m₁₂.blocks = m₁₁.blocks := by rw [hm₁₂, Mem.readAt_blocks]
  -- every task is joined: the ends of the blocks race with no access
  have hcl : m₁₂.ClocksLe := by
    rw [hm₁₂]
    exact (Mem.ClocksLe.of_threads ho.csize (by rw [hc₁₁]; exact hall)).readAt _ _ _ _ _
  refine WP.bind (WP.liftMem (fun e he => (free_noErr (by rw [hb₁₂]; exact hblk₁) hl₁
    (hcl.freeRaces _ _) (by rw [hkc₁]; nofun) e he).elim)
    fun _ m₁₃ hfr => ?_)
  obtain ⟨b', blk', hb', -, rfl⟩ := free_ok hfr
  cases hb'
  refine ⟨rfl, ?_⟩
  refine WP.bind (WP.liftMem (fun e he => (free_noErr (b := 0)
    (m := m₁₂.afterFree 1 blk') (by
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]; rw [hb₁₂]; simpa using hblk₀)
    hl₀ (hcl.freeRaces _ _) (by rw [hkc₀]; nofun) e he).elim) fun _ m₁₄ hfr' => ?_)
  obtain ⟨b'', blk'', hb'', hblk'', rfl⟩ := free_ok hfr'
  cases hb''
  refine ⟨rfl, WP.pure' ⟨rfl, fun r hr => ?_, ⟨{ blk'' with live := false }, ?_, rfl⟩, ?_⟩⟩
  · have hth : m₁₂.threads = m₁₁.threads := by rw [hm₁₂, Mem.readAt_threads]
    exact hja r (by simpa [hth] using hr)
  · simp only [Array.set!_eq_setIfInBounds]
    exact Array.getElem?_setIfInBounds_self_of_lt (Array.getElem?_eq_some_iff.mp hblk'').1
  · show RegionOwned IoR m₁₂ (m₁₂.clocks[0]!)
    rw [hm₁₂]
    exact hio.readAt hc₁₁ (by rw [ho.csize, hsz]; exact Nat.succ_pos _) blk b o 4 .read

/-! ## The results -/

/-- **`groupCounter` gives 3 under every schedule** (every oracle `o`, every `fuel`). -/
theorem groupCounter_spec (env : Env) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)} {m : Mem}
    (io : Io) (h : (Sched.run env dispatch fuel o (groupCounter io) (mem0 σ)).run = some (.ok (v, m))) :
    v = .ok 3 := by
  obtain ⟨_, _, hv, -⟩ := proto.run_sound env (fun _ => rfl) dispatch G0 dispatch_spec
    (fun _ _ _ _ _ hq => hq.2.1) rfl (main_spec σ io) h
  exact hv

/-- **No run of `groupCounter` gives an error**: no data race on the counter, no deadlock at the
futex or at `Group.await`, no panic, under every schedule. -/
theorem groupCounter_safe (env : Env) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {e : Error} (io : Io) :
    e ≠ .stackOverflow → (Sched.run env dispatch fuel o (groupCounter io) (mem0 σ)).run ≠ some (.error e) :=
  proto.run_safe env (fun _ => rfl) dispatch G0 rfl dispatch_spec (fun _ _ _ _ hq => hq.2.1) rfl (main_spec σ io)

/-- One schedule completes: under the oracle that always picks option 0, the `Io.Group` counter returns 3 within
fuel 1000, from `mem0` with the translation's spawn policy. The kernel computes the run once the
loops on its path are unfolded by their defining equation (`docs/proof-tools.md`, concrete runs of
programs with loops). -/
theorem groupCounter_completes :
    ∃ σ, Witness.okVal (Sched.run ⟨.any, .available⟩ dispatch 1000 (fun _ => 0) (groupCounter ⟨⟩) (mem0 σ)) = some 3 := by
  refine ⟨.fresh, ?_⟩
  iterate 8 (simp (config := { singlePass := true, unfoldPartialApp := true }) only [zig_run])
  decide +kernel

/-- **Join before free, under every schedule.** Three tasks read-share `io` (bytes 0..16 of block
0, `ZigLean/Conc/Share.lean`'s `ReadShared`); `main` frees the block only with every task joined
and every access to `io` happened before it. The run ends right after the frees, which change no
thread, clock or footprint entry, so the final memory gives these facts at the free. -/
theorem groupCounter_reclaim (env : Env) {σ : Placement} {fuel : Nat} {o : Nat → Nat} {v : Except ErrName (BitVec 32)}
    {m : Mem} (io : Io)
    (h : (Sched.run env dispatch fuel o (groupCounter io) (mem0 σ)).run = some (.ok (v, m))) :
    allConsumed m ∧ Reclaimed m := by
  obtain ⟨_, _, -, hq⟩ := proto.run_sound env (fun _ => rfl) dispatch G0 dispatch_spec
    (fun _ _ _ _ _ hq => hq.2.1) rfl (main_spec σ io) h
  exact hq

end Iogroup.GroupCounter
