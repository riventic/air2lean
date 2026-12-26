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

* `event_never`, `event_weakFair`: std's translated event under a weakly fair oracle. The other
  thread's `set` has ended and the word is `is_set`; the waiter goes round forever, and no large fuel
  gives a result.
* `event_returns`: with loads that read the newest message the same program ends.
* `os_returns`: the same program, with the futex wait of the event replaced by the model of the OS futex
  (`Os.futexWait`, OSF-01), ends under the one oracle `stale` of `event_never`. The compare there is an
  atomic read of the word (`Os.futexWord`), and a later load of the same thread reads no older message.
  The wake is still that of the hand model, and nothing is shown for another oracle.
  `waitOver_hand`: the construction that `os_returns` uses, over the hand model, is std's translated wait.

So `EventImpl` has no turn budget over every `IoFutexImpl`. The hand model is to go (STD-05), so a budget
belongs over the OS futex.
-/

namespace Zig.FairGate.EventStale
open Zig Zig.Conc Zig.Conc.Proto Zig.Sched Sync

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

/-- What `main` has seen last, its own `waiting`, comes after what the other thread has seen. -/
def seen : Array (ThreadId × Nat × Nat) := #[(1, 0, 2), (0, 0, 1)]

/-- **The event is set, and `main` has seen only its own `waiting`.** -/
structure Stale (m : Mem) : Prop where
  atomics : m.atomics = #[{ block := 0, off := 0, len := 4, msgs := #[unset, waiting, isSet] }]
  view : m.seen = seen ∨ m.seen = seen.reverse
  clocks : ∃ n, 3 ≤ n ∧ m.clocks = #[#[n], #[1, 1]]
  fp : ∀ e ∈ m.footprint, e.kind = .atomicWrite ∨ e.kind = .atomicRead
  blk : ∃ blk, m.blocks[0]? = some blk ∧ blk.live = true ∧ blk.addr % 4 = 0 ∧
    blk.kind = .global ∧ blk.bytes = isSet.bytes
  waiters : m.waiters = #[]
  woken : m.woken = #[]

variable {m : Mem}

theorem Stale.move (h : Stale m) (n : Nat) (c : ThreadId) :
    Stale { m with ticks := n, current := c } :=
  ⟨h.atomics, h.view, h.clocks, h.fp, h.blk, h.waiters, h.woken⟩

theorem Stale.acc (h : Stale m) :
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
  refine ⟨⟨h.atomics, h.view, ⟨n + 1, by omega, ?_⟩, ?_, h.blk, h.waiters, h.woken⟩, hc⟩
  · simp [Mem.recordAt, hk, hc, VClock.bump, VClock.get]
  · intro e he
    rcases Array.mem_push.mp he with h' | rfl
    · exact h.fp e h'
    · exact .inr rfl

/-- **The futex wait** finds that the word is not `waiting`, and `main` has still not seen why. -/
theorem Stale.wait (h : Stale m) (hc : m.current = 0) (i : Nat) :
    ∃ m', waitReply stale i m (Thread.futexWait w 1 false) = some ((), m', i) ∧ Stale m' ∧
      m'.current = 0 := by
  obtain ⟨blk, ha, hb⟩ := h.acc
  have hv : intOfBytes 32 (blk.bytes.extract 0 (0 + 4)) = pure (2 : BitVec 32) := by rw [hb]; rfl
  have hx := futexWait_run_go (e := 1) (sh := false) (by simp [h.woken]) ha h.noRace hv
  obtain ⟨h', hc'⟩ := h.record hc
  refine ⟨m.futexCompare 0 0, ?_,
    ⟨h'.atomics, h'.view, h'.clocks, h'.fp, h'.blk, h'.waiters, h'.woken⟩, hc'⟩
  unfold waitReply
  rw [h.waiters, hx]
  simp

theorem range3 : Array.range 3 = #[0, 1, 2] := by decide
theorem range2 : Array.range 2 = #[0, 1] := by decide
theorem range1 : Array.range 1 = #[0] := by decide

theorem Stale.loc (h : Stale m) : (locIdx 0 0 4).run m = pure (0, m) := by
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
  unfold locIdx
  simp [StateT.run_bind, hb, ha, isSet, hp]
  exact congrArg (fun a => (pure (0, { m with atomics := a }) : ExceptT Error Option (Nat × Mem))) ha.symm

/-- **`main` may read its own `waiting` again**: nothing that it did orders it after the `set`. -/
theorem Stale.opts (h : Stale m) (hc : m.current = 0) :
    loadOpts m 0 .acquire false = #[2, 1] := by
  obtain ⟨n, hn, hk⟩ := h.clocks
  have h3 : VClock.le #[3] #[n] = true := by simp [VClock.le, VClock.get, range1, hn]
  have h1 : VClock.le #[1, 1] #[n] = false := by
    simp [VClock.le, VClock.get, range2, show Nat.ble 1 0 = false from rfl]
  have h0 : VClock.le #[] #[n] = true := by simp [VClock.le, VClock.get, range1]
  have hf : floorPos m 0 = 1 := by
    unfold floorPos
    rcases h.view with hs | hs <;> simp only [h.atomics, hs, hc, hk] <;>
      simp [seen, unset, waiting, isSet, h0, h3, h1, ALoc.pos] <;> rfl
  have hr : m.scReadOk 0 .acquire = fun _ => true := by
    funext p; simp [Mem.scReadOk, AtomicOrder.isSc]
  simp [loadOpts, readOpts, hf, h.atomics, hr, range2]

/-- `main` reads its own `waiting`: it has seen what it had seen. -/
theorem Stale.reread (h : Stale m) (hc : m.current = 0) :
    loadM m 0 .acquire waiting = { m with seen := seen } := by
  obtain ⟨n, -, hk⟩ := h.clocks
  have hm : m.clocks.setIfInBounds 0 (m.clocks[0]!.merge #[]) = m.clocks := by
    rw [hk]
    simp [VClock.merge, VClock.get, range1]
  rcases h.view with hs | hs <;>
    simp [loadM, observeM, acqM, Mem.weakRead, waiting, AtomicOrder.isAcq, Mem.leaveSc, Mem.scOffIf,
      hs, hc, hm, seen] <;> rw [hs] <;> rfl

theorem Stale.prep (h : Stale m) (hc : m.current = 0) :
    (loadPrep 32 .acquire 4 w false).run m = pure ((0, #[2, 1]), m.recordAt 0 0 4 .atomicRead) := by
  obtain ⟨blk, ha, -⟩ := h.acc
  have ha : m.access w (intSize 32) 4 = pure (0, blk, 0) := ha
  obtain ⟨h', hc'⟩ := h.record hc
  have hr : (recordAccess 0 0 (intSize 32) .atomicRead).run m =
      pure ((), m.recordAt 0 0 4 .atomicRead) := recordAccess_run h.noRace
  have hl : (locIdx 0 0 (intSize 32)).run (m.recordAt 0 0 4 .atomicRead) = _ := h'.loc
  unfold loadPrep
  simp [StateT.run_bind, ha, hr, hl, h'.opts hc']

theorem Stale.count (h : Stale m) (hc : m.current = 0) : loadCount 32 .acquire 4 w m = 2 := by
  unfold loadCount optCount
  have hx : (((·.2) <$> loadPrep 32 .acquire 4 w false).run m).run =
      some (.ok (#[2, 1], m.recordAt 0 0 4 .atomicRead)) := by
    simp [h.prep hc]
  rw [hx]; rfl

/-- **The load** reads `waiting`. -/
theorem Stale.load (h : Stale m) (hc : m.current = 0) :
    ∃ m', ((atomicLoadAt (n := 32) 1 .acquire 4 w).run m).run = some (.ok (1, m')) ∧ Stale m' := by
  obtain ⟨h', hc'⟩ := h.record hc
  have hm : (readMsg 0 .acquire waiting).run (m.recordAt 0 0 4 .atomicRead) =
      pure ((), { m.recordAt 0 0 4 .atomicRead with seen := seen }) := by
    have hx := MemM.readMsg_run (li := 0) (ord := .acquire) (rd := waiting) (k := pure ())
      (m := m.recordAt 0 0 4 .atomicRead)
    rw [h'.reread hc'] at hx
    simpa using hx
  have hv : intOfBytes 32 waiting.bytes = pure 1 := rfl
  refine ⟨{ m.recordAt 0 0 4 .atomicRead with seen := seen }, ?_,
    h'.atomics, .inl rfl, h'.clocks, h'.fp, h'.blk, h'.waiters, h'.woken⟩
  unfold atomicLoadAt
  simp [StateT.run_bind, h.prep hc, h'.atomics, hm, hv]

/-! ## The loop -/

variable {E : Error → Prop}

/-- **The loop of `waitUncancelable` has no end** in such a memory, for the code of every translation. -/
theorem loop_noRet {T : Type} (K : IoEventCode T IoFutexImpl.hand.ops) (io : Io) :
    ∀ (n : Nat) (st : K.σ) (m : Mem) (j : Nat), 3 ≤ j → Stale m →
      NoRet E stale 0 Stale j (((loop (K.body w io) K.again).run st : ConcM T _) n m)
  | 0, st, m, _, _, _ => by
    rw [loop.eq_1, K.body_eq]
    exact .out
  | n + 1, st, m, j, hj, h => by
    rw [loop.eq_1, K.body_eq]
    obtain ⟨m₂, hw, h₂, hc₂⟩ := (h.move (m.ticks + 1) 0).wait rfl (j + 1)
    have hb : IoFutexImpl.bits32 K.waiting = (1 : BitVec 32) := by
      unfold IoFutexImpl.bits32; rw [K.bits1]; rfl
    refine .sync (op := .wait w (IoFutexImpl.bits32 K.waiting) false) (h.move (m.ticks + 1) m.current)
      (r := ()) (m' := m₂) (i' := j + 1) (by rw [hb]; exact hw) ?_
    match n with
    | 0 => exact .out
    | n + 1 =>
      refine .sync (op := .pick (loadCount 32 .acquire 4 w)) h₂ (r := (1 : Nat)) (m' := m₂)
        (i' := j + 1 + 1 + 1) ?_ ?_
      · have hm : ({ m₂ with current := 0 } : Mem) = m₂ := by rw [← hc₂]
        show some (answer _ _ (loadCount 32 .acquire 4 w { m₂ with current := 0 }), _, _) = _
        rw [hm, h₂.count hc₂]
        simp [answer, stale, show j + 1 + 1 ≠ 2 by omega]; rfl
      · obtain ⟨m₃, hr, h₃⟩ := h₂.load hc₂
        have hl : ((atomicLoadAs K.ε 1 .acquire 4 w).run m₂).run = some (.ok (K.waiting, m₃)) := by
          have hd := K.dec1
          unfold atomicLoadAs
          rw [StateT.run_bind, ExceptT.run_bind, hr]
          show ((Packed.ofBits? 1#32 >>= fun a => pure (a, m₃) : ExceptT Error Option _)).run = _
          rw [ExceptT.run_bind, hd]
          rfl
        change NoRet _ _ _ _ _ (CoN.bind (CoN.bind (CoN.bind
          (CoN.leaf ((atomicLoadAs K.ε 1 .acquire 4 w).run m₂).run) _) _) _)
        rw [hl, ← K.body_eq]
        change NoRet _ _ _ _ _ (((K.kB K.waiting >>= fun e =>
          if K.again e = true then loop (K.body w io) K.again else pure e).run st : ConcM T _) n _)
        rw [K.kB_waiting, pure_bind, K.again_rep, ite_eq_left rfl]
        exact loop_noRet K io n st _ _ (by omega) h₃

/-- `main` from the loop on. -/
def rest : ConcM Tgt Unit := do
  (do
    let e ← ((do
      Zig.loop (Io_Event_waitUncancelable.loop17 w ⟨⟩) Io_Event_waitUncancelable.again17) :
        Zig.CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit).run'
          (default : Io_Event_waitUncancelableLocals)
    match e with
    | .ret => pure ()
    | _ => throw .panic : ConcM Tgt Unit)
  ConcM.join 1

theorem rest_noRet {n i : Nat} (hi : 3 ≤ i) (hm : Stale m) : NoRet E stale 0 Stale i (rest n m) := by
  unfold rest
  simp only [StateT.run'_eq, map_eq_pure_bind, bind_assoc]
  exact (loop_noRet ioEventCode ⟨⟩ n default m i hi hm).call _

/-! ## The first turns -/

/-- Turn 5, for every fuel from 60 on: the event is set, the other thread has ended, and `main` stops at
the futex wait of the loop. -/
def at5 (k : Nat) : Option (State Tgt Unit) := turnState env dispatch stale main m0 (k + 60) 5

theorem at5_spec (k : Nat) : (at5 k).isSome = true ∧
    (at5 k).map (fun s => ((s.main, some s.mem), asleep #[] 0 s && decide (3 ≤ s.step) &&
        s.mem.footprint.all fun e => e.kind.isAtomic) ) =
      (at5 k).map (fun s => (stopOf (rest (k + 58) (untick s.mem)), true)) ∧
    (at5 k).map (fun s => (s.mem.atomics, s.mem.seen, s.mem.clocks, s.mem.waiters, s.mem.woken,
        s.mem.blocks[0]?.map fun b => (b.live, b.addr % 4, b.kind, b.bytes))) =
      some (#[{ block := 0, off := 0, len := 4, msgs := #[unset, waiting, isSet] }], seen.reverse,
        #[#[3], #[1, 1]], #[], #[], some (true, 0, .global, isSet.bytes)) := by
  unfold at5 rest
  simp (config := { unfoldPartialApp := true }) only [dispatch, main, mainWith,
    Io_Event_waitUncancelable, Io_Event_waitUncancelable.loop17, Io_Event_set, loop_eq_unroll 1]
  refine ⟨?_, ?_, ?_⟩ <;> run_tac kernelRefl

/-- From turn 5 on `main` never stops, with a value or an error, and nobody else can go on. -/
theorem event_stuck (F : Nat) (hF : 60 ≤ F) :
    ∃ s, turnState env dispatch stale main m0 F 5 = some s ∧ (∀ E, s.Stuck E stale 0 Stale) ∧
      asleep #[] 0 s = true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hF
  obtain ⟨hs, h, hJ⟩ := at5_spec k
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hs
  rw [hs] at h hJ
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true,
    decide_eq_true_eq] at h hJ
  obtain ⟨hx, ⟨hal, hstep⟩, hfp⟩ := h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hJ
  obtain ⟨blk, hb, h6⟩ := Option.map_eq_some_iff.mp h6
  simp only [Prod.mk.injEq] at h6
  have hm : Stale s.mem := ⟨h1, .inr h2, ⟨3, Nat.le_refl _, h3⟩, fun e he => by
    have := Array.all_eq_true'.mp hfp e he
    cases hk : e.kind <;> rw [hk] at this <;> simp_all [AccessKind.isAtomic],
    ⟨blk, hb, h6⟩, h4, h5⟩
  refine ⟨s, hs, fun E => .inl ⟨rfl, ?_⟩, hal⟩
  have hr := rest_noRet (E := E) (n := k + 58) hstep (hm.move (s.mem.ticks - 1) s.mem.current)
  change NoRet _ _ _ _ _ (rest (k + 58) (untick s.mem)) at hr
  generalize rest (k + 58) (untick s.mem) = x at hr hx
  cases hr with
  | out => cases (Prod.mk.inj hx).2
  | err => cases (Prod.mk.inj hx).2
  | sync h1 h2 h3 =>
    obtain ⟨hp, hx⟩ := Prod.mk.inj hx
    cases hx
    exact ⟨_, hp, .sync h1 h2 h3⟩

/-- From turn 5 on `main` runs alone. -/
theorem event_alone (F : Nat) (hF : 60 ≤ F) :
    ∃ s, turnState env dispatch stale main m0 F 5 = some s ∧ Alone stale 0 Stale s :=
  have ⟨s, hs, hr, ha⟩ := event_stuck F hF
  ⟨s, hs, hr _, others_of_asleep ha fun _ h => by simp [h.waiters]⟩

/-- The oracle is weakly fair: from turn 5 on `main` is the only thread that can go on. -/
theorem event_weakFair : WeakFair env dispatch main m0 stale := alone_weakFair event_alone

/-- **The waiter of a set event never returns**: no large fuel gives a result. -/
theorem event_never (F : Nat) (hF : 60 ≤ F) : (run env dispatch F stale main m0).run = none := by
  refine (favored_noValue (t := 0) (J := Stale) (j := 5) (fun F hF => ?_) F hF).eq_none
  obtain ⟨s, hs, hr, -⟩ := event_stuck F hF
  obtain ⟨s', hs', ha⟩ := event_alone F hF
  cases hs.symm.trans hs'
  exact ⟨s, hs, hr _, ha.favored.pick⟩

/-- **SCH-01 alone gives the event no completion** over the hand model. -/
theorem event_not_returns (Q : Unit → Mem → Prop) :
    ¬ Conc.Total.EventuallyReturnsUnder (WeakFair env dispatch main m0) env dispatch main m0 Q :=
  alone_not_returns event_alone Q

/-! ## What ends the loop -/

/-- As `stale` until the event is set, then every load reads the newest message. -/
def fresh : Nat → Nat := fun i => if i = 2 ∨ 7 ≤ i then 0 else 1

/-- With such loads the program ends. -/
theorem event_returns (k : Nat) :
    (run env dispatch (k + 60) fresh main m0).run.map (fun r => r.toOption.map (·.1)) =
      some (some ()) := by
  simp (config := { unfoldPartialApp := true }) only [dispatch, main, mainWith,
    Io_Event_waitUncancelable, Io_Event_waitUncancelable.loop17, Io_Event_set, loop_eq_unroll 2]
  run_tac kernelRefl

/-- The loop of `waitUncancelable` over the futex operations `O`. -/
def loopOver (O : IoFutexOps Tgt Io) (p : Ptr) (io : Io) :
    CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit :=
  Zig.loop (IoEventCode.bodyOf O Io_Event.waiting ioEventCode.kB p io) Io_Event_waitUncancelable.again17

/-- `waitUncancelable` over the futex operations `O`. -/
def waitOver (O : IoFutexOps Tgt Io) : ConcM Tgt Unit :=
  IoEventCode.waitOf Io_Event.unset .waiting ioEventCode.kP .br2 (fun p io e => match e with
    | .br2 => loopOver O p io
    | e => pure e) ioEventCode.fin w (⟨⟩ : Io)

theorem loopOver_hand (p : Ptr) (io : Io) :
    loopOver IoFutexImpl.hand.ops p io = ioEventCode.kL p io .br2 :=
  (congrArg (fun b => Zig.loop b Io_Event_waitUncancelable.again17)
    (ioEventCode.body_eq p io)).symm.trans (ioEventCode.kL_mid p io).symm

/-- Over the hand model it is std's translated wait. -/
theorem waitOver_hand : waitOver IoFutexImpl.hand.ops = Io_Event_waitUncancelable w ⟨⟩ := by
  refine Eq.trans ?_ (ioEventCode.wait_eq w ⟨⟩).symm
  refine congrArg (fun k => IoEventCode.waitOf Io_Event.unset .waiting ioEventCode.kP .br2 k
    ioEventCode.fin w (⟨⟩ : Io)) (funext fun p => funext fun io => funext fun e => ?_)
  cases e
  case br2 => exact loopOver_hand p io
  all_goals rfl

/-- The wait of the OS futex, with the wake of the hand model. -/
def osOps : IoFutexOps Tgt Io :=
  ⟨fun _ p e => discard (Os.futexWait p e false), IoFutexImpl.hand.ops.wake⟩

/-- **With the wait of the OS futex the program ends under `stale`**, the oracle of `event_never`: the
compare is a read of `main`, which then reads no older message. -/
theorem os_returns (k : Nat) :
    (run env dispatch (k + 60) stale (mainWith (waitOver osOps)) m0).run.map
      (fun r => r.toOption.map (·.1)) = some (some ()) := by
  unfold waitOver
  rw [show loopOver osOps = _ from funext fun _ => funext fun _ => loop_eq_unroll 2 _ _]
  run_tac kernelRefl

end Zig.FairGate.EventStale
