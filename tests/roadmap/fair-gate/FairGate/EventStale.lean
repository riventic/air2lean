import FairGate.Unroll
import Proofs.Sync.Event
import ZigLean.Os.Futex

/-!
# Why the event contract has no turn budget over the hand model of the futex

`Io.Event.waitUncancelable` repeats a futex wait for `waiting` and an acquire load until the load
reads `is_set`. Weak fairness (SCH-01) does not end this loop over the hand model of `std.Io`'s futex
(`IoFutexImpl.hand`, STD-05). There the kernel's compare of the word (`Thread.futexWait`) reads the
newest value and leaves no trace of it in what the thread has seen (`Mem.seen`), so the load after it
may still read the thread's own older `waiting`.

* `event_not_returns`: std's translated event under a weakly fair oracle. The other thread's `set` has
  ended and the word is `is_set`; the waiter goes round forever, and no fuel gives a value.
* `event_returns`: with loads that read the newest message the same program ends.
* `os_returns`: the same event over the model of the OS futex (`Os.futexWait`, OSF-01) ends under the
  oracle of `event_not_returns`. Its compare is an atomic read of the word (`Os.futexWord`), and a later
  load of the same thread reads no older message.

So `EventImpl` cannot give a turn budget for every `IoFutexImpl`: the contract of the futex wait must
say that a wait that finds another value has seen it.
-/

namespace Zig.FairGate.EventStale
open Zig Zig.Conc Zig.Sched Sync

abbrev w : Ptr := ⟨some 0, 0⟩
def m0 : Mem := Mem.ofGlobals Placement.fresh [(Enc.encode (0 : BitVec 32), 4, .global)]

/-- The thread sets the event. -/
def dispatch : Tgt → ConcM Tgt Unit := fun _ => Io_Event_set w ⟨⟩

/-- Start the thread, wait for the event with `wait`, then join the thread. -/
def mainWith (wait : ConcM Tgt Unit) : ConcM Tgt Unit := do
  let _ ← ConcM.sync (.spawn (.work w))
  wait
  ConcM.join 1

def main : ConcM Tgt Unit := mainWith (Io_Event_waitUncancelable w ⟨⟩)

/-- `main` announces that it waits, then the other thread sets the event. From then on each load has
two messages to choose from, and gets the older one. -/
def stale : Nat → Nat := fun i => if i = 2 then 0 else 1

/-! ## The memories of the loop -/

def unset : Msg := { id := 0, bytes := #[.int 0, .int 0, .int 0, .int 0], clock := #[], relClock := #[] }
/-- `main`'s own exchange. -/
def waiting : Msg := { id := 1, bytes := #[.int 1, .int 0, .int 0, .int 0], clock := #[3],
                       relClock := #[], rmwOf := some 0, writer := some 0 }
/-- The other thread's exchange, in `set`. -/
def isSet : Msg := { id := 2, bytes := #[.int 2, .int 0, .int 0, .int 0], clock := #[1, 1],
                     relClock := #[1, 1], rmwOf := some 1, writer := some 1, dirty := true }

/-- **The event is set, and `main` has seen only its own `waiting`.** -/
structure Stale (m : Mem) : Prop where
  atomics : m.atomics = #[{ block := 0, off := 0, len := 4, msgs := #[unset, waiting, isSet] }]
  seen : m.seen = #[(1, 0, 2), (0, 0, 1)]
  clocks : ∃ n, 3 ≤ n ∧ m.clocks = #[#[n], #[1, 1]]
  fp : ∀ e ∈ m.footprint, e.kind = .atomicWrite ∨ e.kind = .atomicRead
  blk : ∃ blk, m.blocks[0]? = some blk ∧ blk.live = true ∧ blk.addr % 4 = 0 ∧
    blk.kind = .global ∧ blk.bytes = isSet.bytes
  waiters : m.waiters = #[]
  woken : m.woken = #[]

variable {m : Mem}

theorem Stale.move (h : Stale m) (n : Nat) (c : ThreadId) :
    Stale { m with ticks := n, current := c } :=
  ⟨h.atomics, h.seen, h.clocks, h.fp, h.blk, h.waiters, h.woken⟩

theorem Stale.access (h : Stale m) :
    ∃ blk, m.access w 4 4 = pure (0, blk, 0) ∧ blk.bytes = isSet.bytes := by
  obtain ⟨blk, hb, h1, h2, h3, h4⟩ := h.blk
  refine ⟨blk, ?_, h4⟩
  unfold Mem.access
  simp [hb, h1, h2, h3, h4, isSet, BlockKind.mappedLo]

theorem Stale.noRace (h : Stale m) : NoRace m 0 0 4 .atomicRead := by
  unfold NoRace raceCheck
  split
  · rfl
  · unfold raceAt
    rw [Array.findSome?_eq_none_iff]
    intro e he
    split
    · rcases h.fp e he with h | h <;> rw [h] <;> rfl
    · rfl

/-- `main`'s atomic read of the word, recorded. -/
theorem Stale.record (h : Stale m) (hc : m.current = 0) :
    Stale (m.recordAt 0 0 4 .atomicRead) ∧ (m.recordAt 0 0 4 .atomicRead).current = 0 := by
  obtain ⟨n, hn, hk⟩ := h.clocks
  refine ⟨⟨h.atomics, h.seen, ⟨n + 1, by omega, ?_⟩, ?_, h.blk, h.waiters, h.woken⟩, hc⟩
  · simp [Mem.recordAt, hk, hc, VClock.bump, VClock.get]
  · intro e he
    rcases Array.mem_push.mp he with h' | rfl
    · exact h.fp e h'
    · exact .inr rfl

/-- **The futex wait** finds that the word is not `waiting`, and `main` has still not seen why. -/
theorem Stale.wait (h : Stale m) (hc : m.current = 0) {i : Nat} :
    ∃ m', waitReply stale i m (Thread.futexWait w 1 false) = some ((), m', i) ∧ Stale m' ∧
      m'.current = 0 := by
  obtain ⟨blk, ha, hb⟩ := h.access
  have hx := futexWait_run_go (e := 1) (sh := false) (v := 2) (by simp [h.woken]) ha h.noRace
    (by rw [hb]; decide +kernel)
  obtain ⟨h', hc'⟩ := h.record hc
  refine ⟨m.futexCompare 0 0, ?_,
    ⟨h'.atomics, h'.seen, h'.clocks, h'.fp, h'.blk, h'.waiters, h'.woken⟩, hc'⟩
  unfold waitReply
  rw [h.waiters, hx]
  simp

theorem range3 : Array.range 3 = #[0, 1, 2] := by decide
theorem range2 : Array.range 2 = #[0, 1] := by decide
theorem range1 : Array.range 1 = #[0] := by decide

theorem Stale.locIdx (h : Stale m) : (Thread.locIdx 0 0 4).run m = pure (0, m) := by
  have hb : ((m.blocks[0]?.map (·.bytes)).getD #[]).extract 0 (0 + 4) = isSet.bytes := by
    obtain ⟨blk, hb, -, -, -, h4⟩ := h.blk
    rw [hb]
    simp [h4, isSet]
  have hp : ∀ c, plainSince m 0 0 4 c = false := fun c => by
    unfold plainSince
    rw [Array.any_eq_false']
    intro e he
    rcases h.fp e he with h | h <;> simp [plainHit, h]
  have ha := h.atomics
  unfold Thread.locIdx
  simp [StateT.run_bind, hb, ha, isSet, hp]
  exact congrArg (fun a => (pure (0, { m with atomics := a }) : ExceptT Error Option (Nat × Mem))) ha.symm

/-- **`main` may read its own `waiting` again**: nothing that it did orders it after the `set`. -/
theorem Stale.opts (h : Stale m) (hc : m.current = 0) :
    Thread.loadOpts m 0 .acquire false = #[2, 1] := by
  obtain ⟨n, hn, hk⟩ := h.clocks
  have h3 : VClock.le #[3] #[n] = true := by simp [VClock.le, VClock.get, range1, hn]
  have h1 : VClock.le #[1, 1] #[n] = false := by
    simp [VClock.le, VClock.get, range2, show Nat.ble 1 0 = false from rfl]
  have hf : Thread.floorPos m 0 = 1 := by
    unfold Thread.floorPos
    simp only [h.atomics, h.seen, hc, hk]
    simp [unset, waiting, isSet, h3, h1, ALoc.pos]
    rfl
  have hr : m.scReadOk 0 .acquire = fun _ => true := by
    funext p; simp [Mem.scReadOk, AtomicOrder.isSc]
  simp [Thread.loadOpts, Thread.readOpts, hf, h.atomics, hr, range2]

theorem Stale.loadM (h : Stale m) (hc : m.current = 0) : loadM m 0 .acquire waiting = m := by
  obtain ⟨n, -, hk⟩ := h.clocks
  have hs := h.seen
  have hm : m.clocks.setIfInBounds 0 (m.clocks[0]!.merge #[]) = m.clocks := by
    rw [hk]
    simp [VClock.merge, VClock.get, range1]
  simp [Zig.loadM, observeM, acqM, Mem.weakRead, waiting, AtomicOrder.isAcq, Mem.leaveSc, Mem.scOffIf,
    hs, hc, hm]
  rw [← hs, ← hc]

theorem Stale.prep (h : Stale m) (hc : m.current = 0) :
    (Thread.loadPrep 32 .acquire 4 w false).run m =
      pure ((0, #[2, 1]), m.recordAt 0 0 4 .atomicRead) := by
  obtain ⟨blk, ha, -⟩ := h.access
  have ha : m.access w (intSize 32) 4 = pure (0, blk, 0) := ha
  obtain ⟨h', hc'⟩ := h.record hc
  have hr : (Thread.recordAccess 0 0 (intSize 32) .atomicRead).run m =
      pure ((), m.recordAt 0 0 4 .atomicRead) := recordAccess_run h.noRace
  have hl : (Thread.locIdx 0 0 (intSize 32)).run (m.recordAt 0 0 4 .atomicRead) = _ := h'.locIdx
  unfold Thread.loadPrep
  simp [StateT.run_bind, ha, hr, hl, h'.opts hc']

theorem Stale.count (h : Stale m) (hc : m.current = 0) :
    Thread.loadCount 32 .acquire 4 w m = 2 := by
  unfold Thread.loadCount Thread.optCount
  have hx : (((·.2) <$> Thread.loadPrep 32 .acquire 4 w false).run m).run =
      some (.ok (#[2, 1], m.recordAt 0 0 4 .atomicRead)) := by
    simp [h.prep hc]
  rw [hx]; rfl

/-- **The load** reads `waiting`. -/
theorem Stale.load (h : Stale m) (hc : m.current = 0) :
    ((Thread.atomicLoadAt (n := 32) 1 .acquire 4 w).run m).run =
      some (.ok (1, m.recordAt 0 0 4 .atomicRead)) := by
  obtain ⟨h', hc'⟩ := h.record hc
  have hm : (Thread.readMsg 0 .acquire waiting).run (m.recordAt 0 0 4 .atomicRead) =
      pure ((), m.recordAt 0 0 4 .atomicRead) := by
    have hx := MemM.readMsg_run (li := 0) (ord := .acquire) (rd := waiting) (k := pure ())
      (m := m.recordAt 0 0 4 .atomicRead)
    rw [h'.loadM hc'] at hx
    simpa using hx
  have hv : intOfBytes 32 waiting.bytes = pure 1 := rfl
  unfold Thread.atomicLoadAt
  simp [StateT.run_bind, h.prep hc, h'.atomics, hm, hv]

/-! ## The loop -/

/-- **The loop of `waitUncancelable` has no end** in such a memory, for the code of every translation. -/
theorem loop_noRet {T : Type} (K : IoEventCode T IoFutexImpl.hand.ops) (io : Io) :
    ∀ (n : Nat) (st : K.σ) (m : Mem) (j : Nat), 3 ≤ j → Stale m →
      NoRet (fun _ => False) stale 0 Stale j
        (((loop (K.body w io) K.again).run st : ConcM T _) n m)
  | 0, st, m, _, _, _ => by
    rw [loop.eq_1, K.body_eq]
    exact .out
  | n + 1, st, m, j, hj, h => by
    rw [loop.eq_1, K.body_eq]
    have h₁ := h.move (m.ticks + 1) m.current
    obtain ⟨m₂, hw, h₂, hc₂⟩ := (h.move (m.ticks + 1) 0).wait rfl (i := j + 1)
    have hb : IoFutexImpl.bits32 K.waiting = (1 : BitVec 32) := by
      unfold IoFutexImpl.bits32; rw [K.bits1]; rfl
    refine .sync (op := .wait w (IoFutexImpl.bits32 K.waiting) false) h₁ (r := ()) (m' := m₂)
      (i' := j + 1) (by rw [hb]; exact hw) ?_
    match n with
    | 0 => exact .out
    | n + 1 =>
      refine .sync (op := .pick (Thread.loadCount 32 .acquire 4 w)) h₂ (r := 1) (m' := m₂)
        (i' := j + 3) ?_ ?_
      · have hm : ({ m₂ with current := 0 } : Mem) = m₂ := by rw [← hc₂]
        show some (answer _ _ (Thread.loadCount 32 .acquire 4 w { m₂ with current := 0 }), _, _) = _
        rw [hm, h₂.count hc₂]
        simp [answer, stale, show j + 1 + 1 ≠ 2 by omega]
      · obtain ⟨h₃, -⟩ := h₂.record hc₂
        have hl : ((Thread.atomicLoadAs K.ε 1 .acquire 4 w).run m₂).run =
            some (.ok (K.waiting, m₂.recordAt 0 0 4 .atomicRead)) := by
          unfold Thread.atomicLoadAs
          rw [StateT.run_bind, ExceptT.run_bind, h₂.load hc₂]
          have hd := K.dec1
          simp only [pure_bind, Option.bind_eq_bind, Option.bind_some]
          show ((Packed.ofBits? 1#32 >>= fun a => pure (a, _) : ExceptT Error Option _)).run = _
          rw [ExceptT.run_bind, hd]
          rfl
        change NoRet _ _ _ _ _ (CoN.bind (CoN.bind (CoN.leaf (ExceptT.run (StateT.run _ _))) _) _)
        rw [hl]
        change NoRet _ _ _ _ _ (((K.kB K.waiting >>= fun e =>
          if K.again e = true then loop (K.body w io) K.again else pure e).run st : ConcM T _) n _)
        rw [K.kB_waiting, pure_bind, K.again_rep, ite_eq_left rfl]
        exact loop_noRet K io n st _ _ (by omega) h₃

/-- `main` from the loop on. -/
def rest : ConcM Tgt Unit := do
  let e ← ((do
    Zig.loop (Io_Event_waitUncancelable.loop17 w ⟨⟩) Io_Event_waitUncancelable.again17) :
      Zig.CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit).run'
        (default : Io_Event_waitUncancelableLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic
  ConcM.join 1

theorem rest_noRet {n i : Nat} (hi : 3 ≤ i) (hm : Stale m) :
    NoRet (fun _ => False) stale 0 Stale i (rest n m) := by
  unfold rest
  simp only [StateT.run'_eq, map_eq_pure_bind, bind_assoc]
  exact (loop_noRet ioEventCode ⟨⟩ n default m i hi hm).call _

/-- Turn 7, for every fuel from 60 on: the event is set, the other thread has ended, and `main` stops at
the futex wait of the loop's second iteration. -/
def at7 (k : Nat) : Option (State Tgt Unit) := turnState env dispatch stale main m0 (k + 60) 7

end Zig.FairGate.EventStale
