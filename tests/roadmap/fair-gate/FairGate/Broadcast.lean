import ZigLean.Conc.Alone
import ZigLean.Sep.Std.IoCond
import ZigLean.Sep.Atomic.AtomicPtr

/-!
# `Io.Condition.broadcast` whose weak CAS always fails

std's `signal` and `broadcast` post with `cmpxchgWeak` in a loop. The model lets a weak CAS fail
although the word holds the expected value (ORD-04), as often as the oracle likes. `Held` is a
memory in which `main` has read the newest state word; a weak CAS on it that takes option 1 fails
and leaves such a memory (`cas_held`). So the loop never ends (`loop_noRet`), for the code of every
translation (`IoCondCode`), and no other thread has a part in it: a premise on the scheduler
does not help.
-/

namespace Zig.FairGate
open Zig Zig.Conc Zig.Conc.Proto Zig.Sched

/-- The answer that an oracle with the value 1 gives to a pick among `n` options. -/
def one (n : Nat) : Nat := if n = 0 then 0 else 1 % n

/-- The word at `p` (offset `o` of block `b`) is atomic location `i` with the newest message `x`,
which holds `e`; `main` runs and has seen `x`. The futex queue holds the threads `ws`. -/
structure Held (p : Ptr) (b o i : Nat) (x : Msg) (e : BitVec 32) (ws : Array ThreadId)
    (m : Mem) : Prop where
  cur : m.current = 0
  acc : ∃ blk, m.accessW p 4 4 = pure (b, blk, o)
  idx : m.atomics.findIdx? (fun l => l.block == b && l.off == o) = some i
  len : (m.atomics[i]!).len = 4
  last : (m.atomics[i]!).msgs.back? = some x
  pos : (m.atomics[i]!).pos x.id = some ((m.atomics[i]!).msgs.size - 1)
  bytes : x.bytes = curBytes m b o 4
  val : (intOfBytes 32 x.bytes).run = some (.ok e)
  plain : PlainLe m b o 4 x.clock
  seen : m.seen.find? (fun (t, j, _) => t == 0 && j == i) = some (0, i, x.id)
  waiters : m.waiters.map (·.1) = ws

variable {p : Ptr} {b o i : Nat} {x : Msg} {e : BitVec 32} {ws : Array ThreadId}
  {m : Mem}

theorem Held.tick (h : Held p b o i x e ws m) (t : Nat) : Held p b o i x e ws { m with ticks := t } :=
  ⟨h.cur, h.acc, h.idx, h.len, h.last, h.pos, h.bytes, h.val, h.plain, h.seen, h.waiters⟩

theorem Held.size (h : Held p b o i x e ws m) : 0 < (m.atomics[i]!).msgs.size := by
  have := h.last
  rcases Nat.eq_zero_or_pos (m.atomics[i]!).msgs.size with h0 | h0
  · rw [Array.eq_empty_of_size_eq_zero h0] at this; simp at this
  · exact h0

theorem Held.get (h : Held p b o i x e ws m) :
    (m.atomics[i]!).msgs[(m.atomics[i]!).msgs.size - 1]! = x := by
  have h1 := h.last
  rw [Array.back?_eq_getElem?] at h1
  rw [getElem!_def, h1]

/-- The accesses of a read: the clock and the race record change, not what `Held` says. -/
theorem Held.record (h : Held p b o i x e ws m) :
    Held p b o i x e ws (m.recordAt b o 4 .atomicRead) := by
  refine ⟨h.cur, ?_, h.idx, h.len, h.last, h.pos, h.bytes, h.val, h.plain.of_fp ?_, h.seen,
    h.waiters⟩
  · obtain ⟨blk, ha⟩ := h.acc
    exact ⟨blk, (accessW_of_blocks (m := m) rfl rfl p 4 4).trans ha⟩
  · intro a ha
    rcases Array.mem_push.mp ha with ha | rfl
    · exact .inl ha
    · exact .inr (plainHit_atomic rfl)

theorem Held.floor (h : Held p b o i x e ws m) :
    floorPos m i = (m.atomics[i]!).msgs.size - 1 := by
  have h1 := floorPos_lt h.size
  have h2 : (m.atomics[i]!).msgs.size - 1 ≤ floorPos m i := by
    unfold floorPos
    simp only [h.cur, h.seen, h.pos, Option.getD_some]
    exact Nat.le_max_right _ _
  omega

/-- The reads of the newest message by a weak CAS: it succeeds, or it fails spuriously. -/
theorem Held.opts (h : Held p b o i x e ws m) (succ : AtomicOrder) (hs : succ.isSc = false) :
    weakCasOpts m i .relaxed e (casOpts m i succ .relaxed e) =
      #[((m.atomics[i]!).msgs.size - 1, false), ((m.atomics[i]!).msgs.size - 1, true)] := by
  have hr := readOpts_floor h.size h.floor
  have hq : casMsgEq m i e ((m.atomics[i]!).msgs.size - 1) = true := by
    unfold casMsgEq; rw [h.get, h.val]; simp
  have hsc : ∀ q, m.scReadOk i .relaxed q = true := fun q => by
    simp [Mem.scReadOk, AtomicOrder.isSc]
  have hss : ∀ q, m.scReadOk i succ q = true := fun q => by simp [Mem.scReadOk, hs]
  have hst : casOpts m i succ .relaxed e = #[(m.atomics[i]!).msgs.size - 1] := by
    unfold casOpts casStrongOpts
    rw [hr]
    simp [ALoc.hasRmwAfter_last, hq, hss]
  rw [weakCasOpts_eq, hst, hr]
  simp [hq, hsc]

theorem Held.load (h : Held p b o i x e ws m) : Held p b o i x e ws (loadM m i .relaxed x) := by
  have hl : loadM m i .relaxed x = (observeM m i x.id).leaveSc (m.weakRead .relaxed x) := rfl
  rw [hl]
  refine ⟨h.cur, ?_, h.idx, h.len, h.last, h.pos, h.bytes, h.val, h.plain, ?_, h.waiters⟩
  · obtain ⟨blk, ha⟩ := h.acc
    exact ⟨blk, (accessW_of_blocks (m := m) rfl rfl p 4 4).trans ha⟩
  · show ((m.seen.filter fun (t, j, _) => !(t == m.current && j == i)).push
      (m.current, i, x.id)).find? _ = _
    rw [h.cur, Array.find?_push]
    have : (m.seen.filter fun (t, j, _) => !(t == 0 && j == i)).find?
        (fun (t, j, _) => t == 0 && j == i) = none := by
      rw [Array.find?_eq_none]
      intro a ha
      have := (Array.mem_filter.mp ha).2
      simp only [Bool.not_eq_true'] at this
      simp only [this, Bool.false_eq_true, not_false_eq_true]
    rw [this]; simp

/-- What a weak CAS on the word prepares: the location and the read of the newest message. -/
theorem Held.prep (h : Held p b o i x e ws m) {b' : BlockId} {blk' : Block} {o' li : Nat} {m' : Mem}
    (ha : m.accessW p (intSize 32) 4 = pure (b', blk', o'))
    (hl : ((locIdx b' o' (intSize 32)).run (m.recordAt b' o' (intSize 32) .atomicRead)).run =
      some (.ok (li, m'))) : li = i ∧ m' = m.recordAt b o 4 .atomicRead := by
  obtain ⟨blk, ha'⟩ := h.acc
  have he := congrArg ExceptT.run (ha'.symm.trans ha)
  obtain ⟨rfl, rfl, rfl⟩ : b = b' ∧ blk = blk' ∧ o = o' := by
    simpa [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] using he
  have hc := h.record
  refine locIdx_found hc.idx hc.len ?_ ?_ hl
  · unfold ALoc.lastBytes; rw [hc.last]; exact hc.bytes
  · unfold ALoc.lastClock; rw [hc.last]; exact hc.plain

/-- **A weak CAS that takes option 1 fails**, whatever it would write, and nothing that matters
changes. -/
theorem cas_held {S : Type} [Packed S 32] {v new : S} (hv : Packed.toBits v = e)
    (hd : (Packed.ofBits? (α := S) e).run = some (.ok v)) (h : Held p b o i x e ws m)
    {succ : AtomicOrder} (hs : succ.isSc = false) {r : Option S} {m' : Mem}
    (hr : ((cmpxchgWeakAs (one (weakCasCount 32 succ .relaxed 4 p (Packed.toBits v) m)) succ .relaxed
      4 p v new).run m).run = some (.ok (r, m'))) :
    r = some v ∧ Held p b o i x e ws m' := by
  subst hv
  unfold cmpxchgWeakAs at hr
  obtain ⟨r₁, m₁, hw, hr⟩ := MemM.bind_ok hr
  have hc := h.record
  have ho := hc.opts succ hs
  have hcnt : weakCasCount 32 succ .relaxed 4 p (Packed.toBits v) m = 2 := by
    have hw' := hw
    unfold cmpxchgWeakAt at hw'
    obtain ⟨⟨li, opts⟩, m₂, hp, -⟩ := MemM.bind_ok hw'
    obtain ⟨b', blk', o', ha, -, hl, rfl⟩ := weakCasPrep_ok hp
    obtain ⟨rfl, rfl⟩ := h.prep ha hl
    unfold weakCasCount optCount
    rw [StateT.run_map, ExceptT.run_map, hp, ho]
    rfl
  rw [hcnt] at hw
  obtain ⟨b', blk', o', li, m₂, pos, sp, old, ha, -, hl, hpos, hold, hcase⟩ := cmpxchgWeakAt_ok hw
  obtain ⟨rfl, rfl⟩ := h.prep ha hl
  rw [ho] at hpos
  obtain ⟨rfl, rfl⟩ : ((m.recordAt b o 4 .atomicRead).atomics[li]!).msgs.size - 1 = pos ∧ true = sp := by
    simpa [one] using hpos
  rw [hc.get] at hold hcase
  rw [hc.val] at hold
  cases hold
  rcases hcase with ⟨-, hf, -⟩ | ⟨-, rfl, rfl⟩
  · cases hf
  · dsimp only at hr
    rw [StateT.run_map, ExceptT.run_map] at hr
    simp only [StateT.lift, StateT.run, bind, ExceptT.bind, ExceptT.mk, ExceptT.run] at hr hd
    rw [hd] at hr
    simp [ExceptT.bindCont, pure, ExceptT.pure, ExceptT.mk] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨rfl, hc.load⟩

/-! ## The loop -/

variable {Tgt ι : Type} {O : IoFutexOps Tgt ι}

/-- One run of the loop's body up to its weak CAS, and what follows a failure. -/
theorem body_run (K : IoCondCode Tgt O) (io : ι) {v : K.S} (hg : gt false (K.wa v) (K.si v) = true)
    (n : Nat) {st : K.σb} (m : Mem) (hst : K.bprev st = v) :
    (K.bbody p io).run st 0 m = .leaf none ∧
    ∃ k, (K.bbody p io).run st (n + 1) m = .sync
        (.pick (weakCasCount 32 .release .relaxed 4 p (Packed.toBits v))) { m with ticks := m.ticks + 1 } k ∧
      ∀ (c : Nat) (m' : Mem), match ((cmpxchgWeakAs c .release .relaxed 4 p v
          (K.pack (K.wa v) (K.wa v))).run m').run with
        | none => k c m' = .leaf none
        | some (.error e) => k c m' = .leaf (some (.error e))
        | some (.ok (some w, m'')) => k c m' = .leaf (some (.ok ((K.brep, K.bsetPrev st w), m'')))
        | some (.ok (none, _)) => True := by
  subst hst
  rw [K.bbody_eq]
  constructor
  · show (if gt false (K.wa (K.bprev st)) (K.si (K.bprev st)) = true then _ else _ : CM Tgt K.σb K.Eb).run
      st 0 { m with ticks := m.ticks + 1 } = _
    rw [ite_eq_left hg]; rfl
  · show ∃ k, (if gt false (K.wa (K.bprev st)) (K.si (K.bprev st)) = true then _ else _ : CM Tgt K.σb K.Eb).run
      st (n + 1) { m with ticks := m.ticks + 1 } = _ ∧ _
    rw [ite_eq_left hg]
    refine ⟨_, rfl, fun c m' => ?_⟩
    dsimp only
    split
    all_goals first
      | trivial
      | rename_i h
        change CoN.bind (CoN.bind (CoN.leaf (ExceptT.run (StateT.run _ _))) _) _ = _
        rw [h]; rfl

/-- `Held` for some newest message. -/
def Newest (p : Ptr) (b o i : Nat) (e : BitVec 32) (ws : Array ThreadId) (m : Mem) : Prop :=
  ∃ x, Held p b o i x e ws m

/-- **`broadcast`'s loop never ends** when its first read shows a waiter without a signal and each
weak CAS takes option 1, under every oracle `a` that is 1 from turn step `N` on: for the code of every
translation. -/
theorem loop_noRet (K : IoCondCode Tgt O) (io : ι) {v : K.S} (hv : Packed.toBits v = e)
    (hd : (Packed.ofBits? (α := K.S) e).run = some (.ok v)) (hg : gt false (K.wa v) (K.si v) = true)
    {a : Nat → Nat} {N : Nat} (ho : ∀ j, N ≤ j → a j = 1) :
    ∀ (n : Nat) (st : K.σb) (m : Mem) (j : Nat), N ≤ j + 1 → K.bprev st = v → Newest p b o i e ws m →
      NoRet (fun _ => True) a 0 (Newest p b o i e ws) j
        (((loop (K.bbody p io) K.bagain).run st : ConcM Tgt _) n m)
  | 0, st, m, _, _, hst, _ => by
    rw [loop.eq_1]
    show NoRet _ _ _ _ _ (CoN.bind ((K.bbody p io).run st 0 m) _)
    rw [(body_run K io hg 0 m hst).1]
    exact .out
  | n + 1, st, m, j, hj, hst, ⟨x, h⟩ => by
    rw [loop.eq_1]
    show NoRet _ _ _ _ _ (CoN.bind ((K.bbody p io).run st (n + 1) m) _)
    obtain ⟨-, k, hk, hc⟩ := body_run K io hg n m hst
    rw [hk]
    have h' := h.tick (m.ticks + 1)
    refine .sync ⟨x, h'⟩ rfl ?_
    rw [show ({ m with ticks := m.ticks + 1, current := 0 } : Mem) = { m with ticks := m.ticks + 1 } by
      rw [← h.cur]]
    generalize ({ m with ticks := m.ticks + 1 } : Mem) = m' at h'
    rw [show answer a (j + 1) (weakCasCount 32 .release .relaxed 4 p (Packed.toBits v) m') =
      one (weakCasCount 32 .release .relaxed 4 p (Packed.toBits v) m') by simp only [answer, one, ho _ hj]]
    have hc := hc (one (weakCasCount 32 .release .relaxed 4 p (Packed.toBits v) m')) m'
    split at hc
    · rw [hc]; exact .out
    · rw [hc]; exact .err trivial
    · rename_i w m'' hr
      obtain ⟨hw, h''⟩ := cas_held hv hd h' rfl hr
      cases hw
      rw [hc]
      show NoRet _ _ _ _ _ ((if K.bagain K.brep = true then loop (K.bbody p io) K.bagain else pure K.brep).run
        (K.bsetPrev st v) n m'')
      rw [K.bagain_rep, ite_eq_left rfl]
      exact loop_noRet K io hv hd hg ho n _ m'' _ (by omega) (K.bprev_set _ _) ⟨x, h''⟩
    · rename_i hr
      obtain ⟨hw, -⟩ := cas_held hv hd h' rfl hr
      cases hw

/-! ## The check of a state -/

/-- `Newest`, computed. -/
def newest (p : Ptr) (b o i : Nat) (e : BitVec 32) (ws : Array ThreadId) (m : Mem) : Bool :=
  m.current == 0 &&
  (match (m.accessW p 4 4).run with | some (.ok (b', _, o')) => b' == b && o' == o | _ => false) &&
  m.atomics.findIdx? (fun l => l.block == b && l.off == o) == some i &&
  (m.atomics[i]!).len == 4 &&
  (match (m.atomics[i]!).msgs.back? with
    | none => false
    | some x => (m.atomics[i]!).pos x.id == some ((m.atomics[i]!).msgs.size - 1) &&
      decide (x.bytes = curBytes m b o 4) &&
      (match (intOfBytes 32 x.bytes).run with | some (.ok v) => v == e | _ => false) &&
      m.footprint.all (fun a => !plainHit b o 4 a || VClock.le a.clock x.clock) &&
      m.seen.find? (fun (t, j, _) => t == 0 && j == i) == some (0, i, x.id)) &&
  m.waiters.map (·.1) == ws

theorem newest_sound (h : newest p b o i e ws m = true) : Newest p b o i e ws m := by
  unfold newest at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hcur, hacc⟩, hidx⟩, hlen⟩, hmsg⟩, hws⟩ := h
  split at hmsg
  · cases hmsg
  · rename_i x hx
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmsg
    obtain ⟨⟨⟨⟨hpos, hbytes⟩, hval⟩, hplain⟩, hseen⟩ := hmsg
    refine ⟨x, hcur, ?_, hidx, hlen, hx, hpos, hbytes, ?_, ?_, hseen, hws⟩
    · split at hacc
      · rename_i b' blk o' ha
        simp only [Bool.and_eq_true, beq_iff_eq] at hacc
        obtain ⟨rfl, rfl⟩ := hacc
        exact ⟨blk, ha⟩
      · cases hacc
    · split at hval
      · rename_i v hv
        rw [hv, eq_of_beq hval]
      · cases hval
    · intro a ha hp
      have := Array.all_eq_true'.mp hplain a ha
      simpa [hp] using this

end Zig.FairGate
