import ZigLean.Conc.Alone
import ZigLean.Sep.Std.IoMutex
import ZigLean.Sep.Sync.IoFutexHand

/-!
# A thread that waits for a taken `Io.Mutex` can go on forever

`lock` of std's `Io.Mutex` repeats an exchange and a futex wait until the exchange finds the mutex free.
A futex wait may return without a wake (THR-05), so the waiter needs nobody to go on, and while no other
thread takes a turn the word stays taken (`Taken`). `lockLoop_noRet`: the loop then has no end, whatever
its fuel, for the code of every translation (`IoMutexCode`), and it gives no error either.
-/

namespace Zig.FairGate
open Zig Zig.Conc Zig.Conc.Proto Zig.Sched Zig.LockWord

variable {W : Word 32 4} {t : ThreadId} {m : Mem}

/-- The word `W` is taken (`1`: `locked_once`; `2`: `contended`), and thread `t` can access it. No
thread is in the futex queue. -/
structure Taken (W : Word 32 4) (t : ThreadId) (m : Mem) : Prop where
  ok : W.Ok m
  val : W.Holds m 1 ∨ W.Holds m 2
  lt : t < m.threads.size
  clocks : m.clocks.size = m.threads.size
  waiters : m.waiters = #[]
  woken : m.woken = #[]

theorem Taken.move (h : Taken W t m) (n : Nat) (c : ThreadId) :
    Taken W t { m with ticks := n, current := c } :=
  ⟨⟨h.ok.blk, h.ok.only, h.ok.loc, h.ok.wfp, h.ok.val, h.ok.plain⟩, h.val, h.lt, h.clocks, h.waiters,
    h.woken⟩

theorem holds_unique {a b : BitVec 32} (ha : W.Holds m a) (hb : W.Holds m b) : a = b := by
  unfold Word.Holds at ha hb
  rw [ha] at hb
  cases hb; rfl

/-- What an RMW leaves of the rest of the memory. -/
theorem rmw_rest {c : Nat} {op : RmwOp} {ord : AtomicOrder} {v old : BitVec 32} {m' : Mem}
    {p : Ptr} (h : ((atomicRmwAt c op false ord 4 p v).run m).run = some (.ok (old, m'))) :
    m'.threads = m.threads ∧ m'.clocks.size = m.clocks.size ∧ m'.waiters = m.waiters ∧
      m'.woken = m.woken ∧ m'.current = m.current := by
  obtain ⟨b, blk, o, li, m₁, pos, -, -, hl, -, -, rfl⟩ := atomicRmwAt_ok h
  obtain ⟨a, s, next, rfl⟩ := locIdx_updates hl
  unfold rmwM observeM insertM acqM Mem.leaveSc Mem.recordAt
  dsimp only
  split <;> split <;> (try split) <;> simp

/-- **The waiter's exchange finds the mutex taken**, and leaves it taken. -/
theorem xchg_taken {S : Type} [Packed S 32] (st : States S) (hS : st.c = 2) (h : Taken W t m)
    (hc : m.current = t) {c : Nat} {ord : AtomicOrder}
    (hcr : c < rmwCount 32 ord 4 W.ptr m ∨ rmwCount 32 ord 4 W.ptr m = 0 ∧ c = 0) :
    ∃ v m', ((atomicRmwAs c .xchg ord 4 W.ptr st.two).run m).run = some (.ok (v, m')) ∧
      v ≠ st.unl ∧ Taken W t m' ∧ W.Holds m' 2 ∧ m'.current = t := by
  have h2 := st.dec2
  rw [hS] at h2
  have hdec : ∀ b m', ((atomicRmwAt c .xchg false ord 4 W.ptr (Packed.toBits st.two)).run m).run =
      some (.ok (b, m')) → ∃ r, (Packed.ofBits? (α := S) b).run = some (.ok r) ∧ r ≠ st.unl := by
    intro b m' hr
    have hb := h.ok.holds_last.mpr (h.ok.rmw_native hc h.lt trivial h.clocks hr).1
    rcases h.val with hv | hv <;> cases holds_unique hv hb
    · exact ⟨_, st.dec1, st.ne01.symm⟩
    · exact ⟨_, h2, st.ne02.symm⟩
  cases hr : ((atomicRmwAs c .xchg ord 4 W.ptr st.two).run m).run with
  | none => exact (atomicRmwAs_run_ne_none _ _ _ _ _ _ _ hr).elim
  | some r =>
    obtain e | ⟨v, m'⟩ := r
    · exact (atomicRmwAs_noErr (h.ok.rmw_noErr (hc ▸ h.lt) trivial h.clocks hcr)
        (fun b m' hr => (hdec b m' hr).imp fun _ h => h.1) e hr).elim
    · obtain ⟨b, hb, hd⟩ := atomicRmwAs_ok hr
      obtain ⟨-, hok, hv, -, -⟩ := h.ok.rmw_native hc h.lt trivial h.clocks hb
      have hv : W.Holds m' 2 := by
        rw [st.bits2, hS] at hv; exact hv
      obtain ⟨h1, h2, h3, h4, h5⟩ := rmw_rest hb
      obtain ⟨r, hr', hne⟩ := hdec b m' hb
      rw [hd] at hr'
      cases hr'
      exact ⟨v, m', rfl, hne, ⟨hok, .inr hv, h1 ▸ h.lt, by rw [h2, h1, h.clocks], h3 ▸ h.waiters,
        h4 ▸ h.woken⟩, hv, h5.trans hc⟩

/-- **The waiter's futex wait would sleep**, and may return without a wake instead. -/
theorem wait_taken (h : Taken W t m) (hc : m.current = t) (hv : W.Holds m 2) {a : Nat → Nat} {i : Nat}
    (ha : a i = 1) : waitReply a i m (Thread.futexWait W.ptr 2 false) = some ((), m, i + 1) := by
  obtain ⟨blk, hb, -, -, hacc, -⟩ := h.ok.access
  have hx := futexWait_run_go (e := 2) (sh := false) (by simp [h.woken]) hacc
    (h.ok.noRace rfl (hc ▸ h.lt) trivial) ((Word.holds_bytes hb).mp hv)
  unfold waitReply
  rw [h.waiters, hx]
  simp [answer, ha, spuriousWake]

/-! ## The loop -/

variable {Tgt : Type} (C : IoMutexCode Tgt IoFutexImpl.hand.ops)

/-- One run of the loop's body up to its exchange, and what follows when that finds the mutex taken: a
stop at the futex, then the loop's repeat. -/
theorem lockBody_run (io : Io) (p : Ptr) (st : C.σ) (m : Mem) (n : Nat) :
    ∃ k, (C.body p io).run st (n + 1) m =
        .sync (.pick (rmwCount 32 .acquire 4 p)) { m with ticks := m.ticks + 1 } k ∧
      ∀ (c : Nat) (m' m'' : Mem) (v : C.S),
        ((atomicRmwAs c .xchg .acquire 4 p C.st.two).run m').run = some (.ok (v, m'')) → v ≠ C.st.unl →
        k c m' = (((do IoFutexImpl.hand.ops.waitC io p C.st.two; pure C.rep) : CM Tgt C.σ C.E).run st n m'') := by
  rw [C.body_eq]
  refine ⟨_, rfl, fun c m' m'' v h hv => ?_⟩
  change CoN.bind (CoN.bind (CoN.leaf (ExceptT.run (StateT.run _ _))) _) _ = _
  rw [h]
  change StateT.run (if (v != C.st.unl) = true then _ else _ : CM Tgt C.σ C.E) st n m'' = _
  rw [ite_eq_left (by simpa using hv)]

/-- **`lock`'s loop never ends** while its thread takes every turn and the mutex is taken, under every
oracle `a` that is 1 from step `N` on (so each futex wait returns without a wake). It ends in no error. -/
theorem lockLoop_noRet (hS : C.st.c = 2) (io : Io) {a : Nat → Nat} {N : Nat}
    (ha : ∀ j, N ≤ j → a j = 1) : ∀ (n : Nat) (st : C.σ) (m : Mem) (j : Nat), N ≤ j → Taken W t m →
      NoRet (fun _ => False) a t (Taken W t) j
        (((loop (C.body W.ptr io) C.again).run st : ConcM Tgt _) n m)
  | 0, st, m, _, _, _ => by
    rw [loop.eq_1]
    show NoRet _ _ _ _ _ (CoN.bind ((C.body W.ptr io).run st 0 m) _)
    rw [C.body_eq]
    exact .out
  | n + 1, st, m, j, hj, h => by
    rw [loop.eq_1]
    show NoRet _ _ _ _ _ (CoN.bind ((C.body W.ptr io).run st (n + 1) m) _)
    obtain ⟨k, hk, hx⟩ := lockBody_run C io W.ptr st m n
    rw [hk]
    refine .sync (h.move (m.ticks + 1) m.current) rfl ?_
    have h' := h.move (m.ticks + 1) t
    dsimp only at h' ⊢
    generalize hm₁ : ({ m with ticks := m.ticks + 1, current := t } : Mem) = m₁ at h' ⊢
    have hc : m₁.current = t := by rw [← hm₁]
    obtain ⟨v, m₂, hr, hv, h₂, h2, hc₂⟩ := xchg_taken C.st hS h' hc (ord := .acquire)
      (c := answer a (j + 1) (rmwCount 32 .acquire 4 W.ptr m₁)) (by
        unfold answer
        split
        · exact .inr ⟨by assumption, rfl⟩
        · exact .inl (Nat.mod_lt _ (by omega)))
    rw [hx _ _ _ _ hr hv]
    match n with
    | 0 => exact .out
    | n + 1 =>
      refine .sync (op := .wait W.ptr ((Packed.toBits C.st.two).setWidth 32) false) h₂ (m' := m₂) (i' := j + 4) (r := ()) ?_ ?_
      · have hb : (Packed.toBits C.st.two).setWidth 32 = (2 : BitVec 32) := by
          rw [C.st.bits2, hS]; rfl
        show waitReply _ _ _ (Thread.futexWait W.ptr ((Packed.toBits C.st.two).setWidth 32) false) = _
        rw [hb]
        have : ({ m₂ with current := t } : Mem) = m₂ := by rw [← hc₂]
        rw [this]
        exact wait_taken h₂ hc₂ h2 (ha _ (by omega))
      · show NoRet _ _ _ _ _ ((if C.again C.rep = true then loop (C.body W.ptr io) C.again
          else pure C.rep : CM Tgt C.σ C.E).run st n m₂)
        rw [C.again_rep, ite_eq_left rfl]
        exact lockLoop_noRet hS io ha n st m₂ _ (by omega) h₂

/-! ## The check of a state -/

/-- The bytes hold a value. -/
def hasVal (bs : Array Byte) : Bool :=
  match (intOfBytes 32 bs).run with | some (.ok _) => true | _ => false

theorem hasVal_sound {bs : Array Byte} (h : hasVal bs = true) :
    ∃ v, (intOfBytes 32 bs).run = some (.ok v) := by
  unfold hasVal at h
  split at h
  · exact ⟨_, by assumption⟩
  · cases h

/-- `AllLe`, computed. -/
def allLe (m : Mem) (c : VClock) : Bool :=
  (List.range m.threads.size).all fun u => VClock.le c m.clocks[u]!

theorem allLe_sound {c : VClock} (h : allLe m c = true) : AllLeOn (fun _ => True) m c :=
  fun u hu _ => List.all_eq_true.mp h u (List.mem_range.mpr hu)

/-- `Taken`, computed. -/
def taken (W : Word 32 4) (t : ThreadId) (m : Mem) : Bool :=
  (match m.blocks[W.b]? with
    | some blk => blk.live && decide (W.o + 4 ≤ blk.bytes.size) && (blk.addr + W.o) % 4 == 0 &&
        blk.kind != .constGlobal && decide (blk.kind.mappedLo ≤ W.o)
    | none => false) &&
  (m.atomics.all fun l => l.block != W.b || decide (W.o + 4 ≤ l.off) || decide (l.off + l.len ≤ W.o) ||
    l.off == W.o) &&
  (match m.atomics.findIdx? (fun l => l.block == W.b && l.off == W.o) with
    | none => false
    | some i =>
      let l := m.atomics[i]!
      l.len == 4 && decide (0 < l.msgs.size) &&
      ((List.range (l.msgs.size - 1)).all fun j =>
        l.msgs[j + 1]!.rmwOf == some l.msgs[j]!.id || allLe m l.msgs[j + 1]!.clock) &&
      decide (ALoc.lastBytes l = curBytes m W.b W.o 4) && (l.msgs.all fun x => hasVal x.bytes) &&
      m.footprint.all fun e => !plainHit W.b W.o 4 e || VClock.le e.clock l.lastClock) &&
  (m.footprint.all fun e => e.block != W.b || decide (W.o + 4 ≤ e.off) || decide (e.off + e.len ≤ W.o) ||
    (e.kind.isAtomic && (List.range m.threads.size).any fun u => VClock.le e.clock m.clocks[u]!) ||
    allLe m e.clock) &&
  (match (intOfBytes 32 (curBytes m W.b W.o 4)).run with
    | some (.ok v) => v == 1 || v == 2
    | _ => false) &&
  decide (t < m.threads.size) && m.clocks.size == m.threads.size && m.waiters.isEmpty && m.woken.isEmpty

theorem taken_sound (h : taken W t m = true) : Taken W t m := by
  unfold taken at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hblk, honly⟩, hloc⟩, hfp⟩, hval⟩, hlt⟩, hcl⟩, hws⟩, hwk⟩ := h
  have hv : W.Holds m 1 ∨ W.Holds m 2 := by
    unfold Word.Holds
    split at hval
    · rename_i v hv
      rw [hv]
      simp only [Bool.or_eq_true, beq_iff_eq] at hval
      exact hval.imp (fun h => by rw [h]) (fun h => by rw [h])
    · cases hval
  split at hloc
  · cases hloc
  rename_i i hi
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hloc
  obtain ⟨⟨⟨⟨⟨hlen, h0⟩, hrounds⟩, hlast⟩, hvals⟩, hplain⟩ := hloc
  have hl : ∀ j l, W.Loc m j l → m.atomics[i]! = l := fun j l hl => (Word.loc_unique (Word.loc_of_find hi) hl).2
  refine ⟨⟨?_, ?_, ?_, ?_, hv.elim (⟨_, ·⟩) (⟨_, ·⟩), ?_⟩, hv, hlt, hcl,
    Array.isEmpty_iff.mp hws, Array.isEmpty_iff.mp hwk⟩
  · split at hblk
    · rename_i blk hb
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at hblk
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hblk
      exact ⟨blk, hb, h1, h2, h3, h4, h5⟩
    · cases hblk
  · intro l hm hb h1 h2
    have h := Array.all_eq_true'.mp honly l hm
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ((h | h) | h) | h
    · exact (h hb).elim
    · omega
    · omega
    · exact h
  · intro j l hloc
    cases hl j l hloc
    refine ⟨hlen, h0, fun j hj => ?_, hlast, fun j hj => hasVal_sound (Array.all_eq_true.mp hvals j hj)⟩
    have h := List.all_eq_true.mp hrounds j (List.mem_range.mpr (by omega))
    rw [Bool.or_eq_true, beq_iff_eq, getElem!_pos (m.atomics[i]!).msgs _ hj,
      getElem!_pos (m.atomics[i]!).msgs j (by omega)] at h
    exact h.imp_right allLe_sound
  · rintro e he ⟨hb, x, h1, h2, h3, h4⟩
    have h := Array.all_eq_true'.mp hfp e he
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.and_eq_true] at h
    rcases h with (((h | h) | h) | ⟨ha, h⟩) | h
    · exact (h hb).elim
    · omega
    · omega
    · obtain ⟨u, hu, h⟩ := List.any_eq_true.mp h
      exact .inl ⟨ha, u, List.mem_range.mp hu, h⟩
    · exact .inr (allLe_sound h)
  · intro j l hloc e he hp
    cases hl j l hloc
    have h := Array.all_eq_true'.mp hplain e he
    simpa [hp] using h

end Zig.FairGate
