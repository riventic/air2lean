import FairGate.Broadcast
import FairGate.Unroll

/-!
# `gatePair` does not complete under every fair schedule

The translated `gatePair` (`examples/sync`) under `order`: both waiters sleep, `main` opens the gate,
and from turn 17 on each weak CAS of its `broadcast` fails (option 1, ORD-04). `main` is then the only
thread that is ready, so `order` is weakly fair (SCH-01), and no fuel gives a value
(`gatePair_not_returns`). The kernel computes the turns up to 17 for every fuel from 60 on; the rest is
`loop_noRet`.
-/

namespace Zig.FairGate
open Zig Zig.Conc Zig.Sched Sync

/-- Both waiters sleep before `main` opens the gate. -/
def order : Nat → Nat := fun i =>
  [0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0].getD i 1

theorem order_one (i : Nat) (h : 31 ≤ i) : order i = 1 := by
  unfold order
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]
  rfl

/-- `broadcast`'s locals after its first load: two waiters, no signal. -/
def st0 : Io_Condition_broadcastLocals := { prev_state := { waiters := 2, signals := 0 } }

/-- `broadcast` from its loop on. -/
def bcastRest (p : Ptr) : ConcM Tgt Unit := do
  let e ← ((do
    match ← ((do
      Zig.loop (Io_Condition_broadcast.loop11 p ⟨⟩) Io_Condition_broadcast.again11) :
        Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit) with
    | .br10 => (do pure .ret)
    | e => pure e) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit).run' st0
  match e with
  | .ret => pure ()
  | _ => throw .panic

/-- `gateOpen` from its broadcast on. -/
def openRest (B : ConcM Tgt Unit) : ConcM Tgt Unit := do
  let e ← ((do
    let _ ← Zig.callC B
    pure .ret) : Zig.CM Tgt gateOpenLocals gateOpenExit).run' (default : gateOpenLocals)
  match e with
  | .ret => pure ()

/-- `gatePair` from `gateOpen` on. -/
def mainRest (g : Ptr) (B : ConcM Tgt Unit) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  let e ← ((do
    let _ ← Zig.callC B
    let _ ← Zig.joinC 1
    let _ ← Zig.joinC 2
    let i36 ← Zig.callMC (Zig.ptrProject g (·.add 28))
    let i37 ← Zig.load (BitVec 32) 4 i36
    let i38 ← pure ((.ok i37) : Except Zig.ErrName (BitVec 32))
    pure (.ret i38)) : Zig.CM Tgt gatePairLocals gatePairExit).run'
      { (default : gatePairLocals) with g := g }
  Zig.free g
  match e with
  | .ret v => pure v
  | _ => throw .panic

/-- The `Gate`, and its condition's state word. -/
def gate : Ptr := ⟨some 0, 0⟩
def cond : Ptr := ⟨some 0, 20⟩

/-- The thread of a tree that stops, and the memory of the stop. -/
def stopOf {β : Type} : {n : Nat} → CoN Tgt (β × Mem) n → TS Tgt β × Option Mem
  | _, .sync op m k => (.paused ⟨_, op, k⟩, some m)
  | _, .leaf _ => (.done, none)

/-- The memory before `main`'s last tick. -/
def untick (m : Mem) : Mem := { m with ticks := m.ticks - 1 }

/-- The thread has a next turn. -/
def isPaused {β : Type} : TS Tgt β → Bool
  | .paused _ => true
  | .done => false

/-- The state at turn 17 of the run with fuel `k + 60`. -/
def at17 (k : Nat) : Option (State Tgt (Except ErrName (BitVec 32))) :=
  turnState env dispatch order (gatePair ⟨⟩) m0 (k + 60) 17

/-- The turn that starts at `broadcast`'s first weak CAS, for every fuel from 60 on: `main` stops
there in the rest of its program, the state word holds two waiters and no signal and `main` has
read it, and both waiters sleep. -/
theorem at17_spec (k : Nat) : (at17 k).isSome = true ∧
    (at17 k).map (fun s => ((s.main, some s.mem), isPaused s.main &&
        newest cond 0 20 2 2 #[1, 2] (untick s.mem) && asleep #[1, 2] 0 s &&
        decide (31 ≤ s.step + 1))) =
      (at17 k).map (fun s =>
        (stopOf (mainRest gate (openRest (bcastRest cond)) (k + 55) (untick s.mem)), true)) := by
  unfold at17 bcastRest
  simp (config := { unfoldPartialApp := true }) only [dispatch, gatePair, gateOpen, gateWaiter,
    gateWaiter.loop6, Io_Condition_waitUncancelable, Io_Condition_waitInner,
    Io_Condition_waitInner.loop23, Io_Condition_waitInner.loop56, Io_Mutex_lockUncancelable,
    Io_Mutex_lockUncancelable.loop23, Io_Mutex_unlock, Io_Condition_broadcast,
    Io_Condition_broadcast.loop11, loop_eq_unroll 1]
  constructor <;> run_tac kernelRefl

/-- What stays true of the memory while the loop runs. -/
abbrev J : Mem → Prop := Newest cond 0 20 2 2 #[1, 2]

theorem rest_noRet {n i : Nat} (hi : 31 ≤ i + 1) {m : Mem} (hm : J m) :
    NoRet order 0 J i (mainRest gate (openRest (bcastRest cond)) n m) := by
  have h := loop_noRet ioCondCode ⟨⟩ (v := { waiters := 2, signals := 0 }) (by decide +kernel)
    (by run_tac kernelRefl) (by decide +kernel) order_one n st0 m i hi rfl hm
  have hb : NoRet order 0 J i (bcastRest cond n m) := by
    unfold bcastRest
    simp only [StateT.run'_eq, StateT.run_bind, map_bind, bind_assoc]
    exact h.call _
  have ho : NoRet order 0 J i (openRest (bcastRest cond) n m) := by
    unfold openRest callC
    simp only [StateT.run'_eq, StateT.run_bind, StateT.run_lift, map_bind, bind_assoc]
    exact hb.call _
  unfold mainRest
  simp only [callC, StateT.run'_eq, StateT.run_bind, StateT.run_lift, map_bind, bind_assoc]
  exact ho.call _

/-- From turn 17 on `main` runs alone in the loop. -/
theorem gate_alone (F : Nat) (hF : 60 ≤ F) :
    ∃ s, turnState env dispatch order (gatePair ⟨⟩) m0 F 17 = some s ∧ Alone order 0 J s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hF
  obtain ⟨hs, h⟩ := at17_spec k
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hs
  rw [hs] at h
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨hm, ⟨⟨hp, hJ⟩, hk⟩, hn⟩ := h
  have hJ := newest_sound hJ
  have hr := rest_noRet (n := k + 55) hn hJ
  refine ⟨s, hs, .inl ⟨rfl, ?_⟩, others_of_asleep hk fun _ ⟨_, h⟩ => h.waiters⟩
  generalize mainRest gate (openRest (bcastRest cond)) (k + 55) (untick s.mem) = x at hr hm
  cases hr with
  | out => exact nomatch congrArg Prod.snd hm
  | err e => exact nomatch congrArg Prod.snd hm
  | sync h1 h2 h3 =>
    simp only [stopOf, Prod.mk.injEq, Option.some.injEq] at hm
    obtain ⟨hm, h⟩ := hm
    exact ⟨_, hm, h ▸ .sync h1 h2 h3⟩

/-- **`gatePair` does not complete under every fair schedule.** `order` is weakly fair, and with
it no fuel gives a value. -/
theorem gatePair_not_returns (Q : Except ErrName (BitVec 32) → Mem → Prop) :
    ¬ Total.EventuallyReturnsUnder (WeakFair env dispatch (gatePair ⟨⟩) m0) env dispatch
      (gatePair ⟨⟩) m0 Q :=
  alone_not_returns gate_alone Q

end Zig.FairGate
