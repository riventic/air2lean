import EventReuse.Timed
import EventReuse.Client
import Proofs.Shared.Budget
import ZigLean.Sep.Fsym.AutoAll

/-!
# A solver that waits on an `Io.Event` between its steps, under a deadline (C04)

`solvePaused` of `event_reuse.zig` reads a monotone clock before every step of a solver, stops at the
first read at or past the deadline, at an answer, or after `cap` rounds, and after a step without an
answer waits on an event with the same deadline. `solvePaused_wp` holds for:
* **every `Io`** whose slot `now` meets the clock's contract (`Budget.Model`, any ghost states) and
  whose futex slots meet `IoFutexImpl` with a wait with a timeout next to a lock, which may read that
  clock in any of its states (`TimedWait`);
* **every solver** whose `step` meets its contract, also a nondeterministic one;
* **every client**: any protocol with the event `E` in which the solver's thread is the only waiter.
  The deadline ends each wait, so the client owes no argument that some thread sets the event.

What it says (`Budget.Post`, `Budget.Run`):
* the verdicts mean what they mean for a solver that does not wait;
* `error.Canceled` comes only from a wait, after at least one round; the rounds are those of a `Run`;
* **a wait decides nothing.** A set, a wake without a set, the deadline and a set that races with the
  deadline all go on to the next round's clock read, and leave the thread at the place `g` where it
  was. `error.Timeout` does not say that the event is not set (`TimedRuns.lean`, `late_set_run`), and
  the solver does not take it for that: only its own clock read ends the budget.

`twicePaused` is a client: `EventRounds`' two rounds, with the budgeted solver before each round's wait.
-/

namespace EventReuse.Paused

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn Zig.Budget EventReuse.Spec
open Zig.Handoff (timed timed_plain)

/-- The nanoseconds of a timestamp. -/
abbrev nanos (t : Io_Timestamp) : Int := t.nanoseconds.toInt

/-- The verdict as `Budget.Post`'s outcome. -/
@[reducible] def outcome : Verdict → Outcome
  | .solved => .solved
  | .expired => .expired
  | .capped => .capped

variable [Ext] {κ σ : Type} (C : Model κ Io_Timestamp) (M : Model σ Bool)

/-- What the solver's thread owns between two rounds: the vtable's slot `now`, the clock in the state `c`
and the solver in the state `x`. -/
def owned (io : EventReuse.Io) (f : Ptr) (c : κ) (x : σ) : FAssn :=
  vtR (io.vtable.add 704) [f] ⋆ C.own c ⋆ M.own x

/-- The clocks of the contract: `awake`, with the range `V`. -/
def clocks (V : Int → Prop) : IoClocks Io_Clock := ⟨(· = .awake), fun _ => V⟩

/-- The clock's state during a wait that starts in `c`: some reads later. -/
def waiting (c : κ) : FAssn := FAssn.ex fun c' => ⟪Reach C.Step c c'⟫ ⋆ C.own c'

/-- The clock of a wait that starts in the clock's state `c`. -/
abbrev timing (V : Int → Prop) (c : κ) : Timing := .of (clocks V) (waiting C c)

/-- `F`'s wait with a timeout next to a lock, whatever state the clock is in when it starts. -/
abbrev TimedWait (F : IoFutexImpl Tgt) (V : Int → Prop) : Type :=
  ∀ c io, F.TimedWord Io_Timeout TEnds (timing C V c).Ok ((timing C V c).clock io)

/-- The vtable's functions for these waits. -/
def pausedEnv {F : IoFutexImpl Tgt} {V : Int → Prop} (hFt : TimedWait C F V) (io : EventReuse.Io) : FAssn :=
  fun r => ∀ c, timedEnv F (hFt c) io r

theorem pausedEnv_futex {C : Model κ Io_Timestamp} {F : IoFutexImpl Tgt} {V : Int → Prop}
    (hFt : TimedWait C F V)
    {io : EventReuse.Io} [h : Nonempty κ] {m : Mem} (hm : m.Knows (pausedEnv C hFt io)) :
    m.Knows (F.Env slots io) := (hm.mono fun _ h' => h' (Classical.choice h)).left

/-- What a call of the solver returns: a verdict with its meaning, or `error.Canceled` from the wait at
the end of a round. -/
inductive Answer (deadline : Int) (c : κ) (x : σ) (cap : Nat) : Except ErrName Verdict → κ → σ → Prop
  | verdict {v c' x'} : Post (Reach C.Step) C.Step M.Step nanos deadline c x cap (outcome v) c' x' →
      Answer deadline c x cap (.ok v) c' x'
  | canceled {n c' x'} : Run (Reach C.Step) C.Step M.Step nanos deadline c x (n + 1) c' x' → n < cap →
      Answer deadline c x cap (.error "Canceled") c' x'

attribute [fsym] Answer.verdict

variable {C M} {V : Int → Prop} {io : EventReuse.Io} {f : Ptr} {sv : Solver}
  -- the clock and the solver, by contract
  (hv : 0 ≤ io.vtable.off)
  (hnow : ∀ c, FnSpec (stepPre C (io.userdata, .awake) c) (stepPost C c)
    fun a => extCall (Ext.call2 f a.1 a.2))
  (hV : ∀ c t c', C.Step c t c' → V (nanos t))
  (hstep : ∀ x, FnSpec (stepPre M sv.ctx x) (stepPost M x) fun a => extCall (Ext.call3 sv.step a))

@[fsym] theorem Answer.of_canceled {deadline : Int} {c c₁ c₂ c' : κ} {x x₁ x' : σ} {cap n : Nat}
    {t : Io_Timestamp} {a : Bool} (h : Run (Reach C.Step) C.Step M.Step nanos deadline c x n c₁ x₁)
    (hn : n < cap) (hr : C.Step c₁ t c₂) (hd : nanos t < deadline) (hs : M.Step x₁ a x')
    (ha : ¬a = true) (hw : Reach C.Step c₂ c') :
    Answer C M deadline c x cap (.error "Canceled") c' x' :=
  .canceled (.succ h hr hs ha hd hw rfl) hn

include hv hnow in
/-- A read of the clock. -/
theorem now_ct (c : κ) (x : σ) : CTriple (owned C M io f c x) (Io_Clock_now .awake io)
    (fun t => FAssn.ex fun c' => ⟪C.Step c t c'⟫ ⋆ owned C M io f c' x) := by
  unfold owned
  fsym [fun c => (hnow c).call (io.userdata, Io_Clock.awake), stepPre, stepPost]

include hstep in
/-- A step of the solver. -/
theorem step_ct (c : κ) (x : σ) : CTriple (owned C M io f c x) (extCall (Ext.call3 sv.step sv.ctx))
    (fun b => FAssn.ex fun x' => ⟪M.Step x b x'⟫ ⋆ owned C M io f c x') := by
  unfold owned
  fsym [fun x => (hstep x).call sv.ctx, stepPre, stepPost]

omit [Ext] in
/-- std's `addDuration`, in range. -/
theorem add_ct (A : FAssn) {s : Io_Timestamp} {b : Io_Duration}
    (h : IoTimeout.Fits (nanos s + b.nanoseconds.toInt)) :
    CTriple (Tgt := Tgt) A (ConcM.liftMem (StateT.lift (Io_Timestamp_addDuration s b)))
      (fun r => FAssn.ex fun _ : Unit => ⟪nanos r = nanos s + b.nanoseconds.toInt⟫ ⋆ A) := by
  have ho := h.add
  fsym [ho.1, ho.2]

omit [Ext] in
/-- The deadline as the wait takes it. -/
theorem withClock_eq (t : Io_Timestamp) (k : Io_Clock) : Io_Timestamp_withClock t k = pure ⟨t, k⟩ := rfl

section Protocol

variable {F : IoFutexImpl Tgt} (hFt : TimedWait C F V) {γ : Type} {L : FLock γ}
  {E : FEvent γ} {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}
  (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none) {t : ThreadId} {g : γ}

omit [Ext] in
include hE hcost in
/-- **A call by contract on the thread's part**, at the place `g` outside the lock's and the event's
code. -/
theorem wp_part {α β : Type} {y : ConcM Tgt α} {A : FAssn} {φ : α → β → Prop} {B : β → FAssn}
    (hy : CTriple A y fun a => FAssn.ex fun b => ⟪φ a b⟫ ⋆ B b) (hgo : L.ph g = .out)
    {G : ThreadId → γ} {m : Mem} {d : Nat} {r : Res} (hr : timed A r) (hc : m.current = t)
    (hi : P.inv (upd G t (L.setPart g r)) m) :
    P.WP t y (fun a G' m' d' => d' ≤ d ∧ m'.current = t ∧
      ∃ b r', φ a b ∧ timed (B b) r' ∧ P.inv (upd G' t (L.setPart g r')) m') G m d := by
  refine hE.wp_callPart hcost hy.frame hi hc (by rw [L.ph_setPart, hgo]; decide)
    (by rw [L.part_setPart]; exact hr) fun a G₁ m₁ r₁ d₁ hd hq hc₁ hi₁ => ?_
  obtain ⟨b, hq⟩ := sep_ex.1 hq
  obtain ⟨hφ, hq⟩ := sep_lift.1 (sep_assoc hq)
  exact ⟨hd, hc₁, b, r₁, hφ, hq, by rwa [L.setPart_setPart] at hi₁⟩

omit [Ext] in
include hV hE hcost in
/-- std's `addDuration` on the thread's part, after the read `s` of the clock. -/
theorem add_wp {budget : Io_Duration}
    (hB : (IoTimeout.duration Io_Clock.awake budget.nanoseconds.toInt).OkLeft (clocks V))
    (hgo : L.ph g = .out) {c c' : κ} {x : σ} {s : Io_Timestamp} (hs : C.Step c s c')
    {G : ThreadId → γ} {m : Mem} {d : Nat} {r : Res} (hr : timed (owned C M io f c' x) r)
    (hc : m.current = t) (hi : P.inv (upd G t (L.setPart g r)) m) :
    P.WP t (ConcM.liftMem (StateT.lift (Io_Timestamp_addDuration s budget))) (fun a G' m' d' =>
      d' ≤ d ∧ m'.current = t ∧ ∃ r', nanos a = nanos s + budget.nanoseconds.toInt ∧
        timed (owned C M io f c' x) r' ∧ P.inv (upd G' t (L.setPart g r')) m') G m d :=
  WP.mono (fun _ _ _ _ ⟨hd, hc, _, r', h⟩ => ⟨hd, hc, r', h⟩)
    (wp_part hE hcost (add_ct _ (hB.2 _ (hV c s c' hs)).1) hgo hr hc hi)

variable (hgx : E.ph g = .out) (hgo : L.ph g = .out) (hwx : ∀ r, E.wx (L.setPart g r))
  (henv : P.Gives (pausedEnv C hFt io))
  -- the event's word, while `t` is at `g`: no other waiter, and `t` knows the `waiting` writes
  (hone : ∀ G m r, P.inv (upd G t (L.setPart g r)) m → (∀ u, u ≠ t → ¬ (E.ph (G u)).Waiting) ∧
    ∀ j < (E.W.hist m).size, FEvent.Cur (E.W.hist m) j →
      (E.W.hist m)[j]!.Val (1 : BitVec 32) → VClock.le (E.W.hist m)[j]!.clock (m.clocks[t]!) = true)
  (hrdy : ∀ c r, timed (clock (clocks V) (waiting C c) io) r → F.ReadyAt L P t r)
  {dl : Io_Timestamp} (hdl : (IoTimeout.deadline Io_Clock.awake (nanos dl)).OkLeft (clocks V))

include hv hnow hV hE hcost hgx hgo hwx henv hone hrdy hdl

/-- **The wait between two rounds**: whatever it returns, the thread is at `g` again with all it had, and
the clock was read some times. -/
theorem pause_wp {G : ThreadId → γ} {m : Mem} {d : Nat} {c : κ} {x : σ} {r : Res}
    (hr : timed (owned C M io f c x) r) (hc : m.current = t)
    (hi : P.inv (upd G t (L.setPart g r)) m) :
    P.WP t (Io_Event_waitTimeout E.W.ptr io (.deadline ⟨dl, .awake⟩)) (fun a G' m' d' =>
      d' < d ∧ m'.current = t ∧ (a = .ok () ∨ a = .error "Canceled" ∨ a = .error "Timeout") ∧
      ∃ c' r', Reach C.Step c c' ∧ timed (owned C M io f c' x) r' ∧
        P.inv (upd G' t (L.setPart g r')) m') G m d := by
  let vt := vtR (io.vtable.add 704) [f]
  -- the clock is the wait's state; the solver's state is the rest of the part
  have h : (vt ⋆ waiting C c ⋆ (vt ⋆ M.own x) ⋆ Res.Plain) r := by
    have hw : ∀ r, C.own c r → waiting C c r := fun _ h => ⟨c, sep_lift.2 ⟨.refl, h⟩⟩
    have h : (((vt ⋆ vt) ⋆ waiting C c ⋆ M.own x) ⋆ Res.Plain) r :=
      sep_mono_left (fun _ h => sep_mono (fun _ => Persistent.vtR.dup) (fun _ => sep_mono_left hw) h) hr
    exact (show (((vt ⋆ vt) ⋆ waiting C c ⋆ M.own x) ⋆ Res.Plain) =
      (vt ⋆ waiting C c ⋆ (vt ⋆ M.own x) ⋆ Res.Plain) by ac_rfl) ▸ h
  obtain ⟨J, K, hK, ⟨rR, rF, hdis, rfl, hR, hF⟩, hback⟩ :=
    clock_open (V := clocks V) (R' := waiting C c) (K' := (vt ⋆ M.own x) ⋆ Res.Plain) hv
      (clockReadOn_of_model (V := fun _ => V) hnow hV c) (fun _ h => timed_plain h) h
  refine WP.mono ?_ ((ioEventTimed F (hFt c)).wait_timeout_wp_resource hE hcost
    rfl t (L.setPart g (rsum rR rF)) ((hE.ph_part _ _).trans hgx) ((L.ph_setPart _ _).trans hgo)
    (hwx _) io (fun _ _ hi => (henv hi).mono fun _ h => h c) _
    ⟨_, rfl, hdl⟩ G m d rR rF hR (hK _ hF) hdis
    (L.part_setPart _ _) (hone _ _ _ hi).1 (hone _ _ _ hi).2 (fun h => (h nofun).elim)
    (fun G₁ m₁ rR' hR' hdis' _ hp hc₁ hi₁ =>
      hrdy c _ ⟨rR', rF, hdis', rfl, hR', hK _ hF⟩ G₁ m₁ hp hc₁ hi₁) hi)
  rintro a G' m' d' ⟨hd, hc', ha, rR', hR', hdis', hi'⟩
  refine ⟨hd, hc', ha.imp And.left (·.imp And.left And.left), ?_⟩
  have h := hback _ ⟨rR', rF, hdis', rfl, hR', hF⟩
  rw [show (J ⋆ waiting C c ⋆ (vt ⋆ M.own x) ⋆ Res.Plain) =
    (waiting C c ⋆ (vt ⋆ M.own x) ⋆ J ⋆ Res.Plain) by ac_rfl] at h
  obtain ⟨r₁, r₂, hd₁, he, ⟨c', hw⟩, h₂⟩ := h
  obtain ⟨hreach, ho⟩ := sep_lift.1 hw
  refine ⟨c', _, hreach, ?_, by rwa [L.setPart_setPart] at hi'⟩
  have h : (C.own c' ⋆ (vt ⋆ M.own x) ⋆ Res.Plain) (rsum rR' rF) :=
    ⟨r₁, r₂, hd₁, he, ho, sep_mono_right (fun _ h => timed_plain h) h₂⟩
  rw [show (C.own c' ⋆ (vt ⋆ M.own x) ⋆ Res.Plain) =
    ((vt ⋆ C.own c' ⋆ M.own x) ⋆ Res.Plain) by ac_rfl] at h
  exact h

include hstep

/-- Between two rounds: a run of `s.i` rounds from the states `c` and `x`, and the thread at `g`. Written
by hand (engine ledger, `p09-budget-loops`): the loop is in no family of `air2lean-invgen`. -/
def LoopInv (C : Model κ Io_Timestamp) (M : Model σ Bool) (io : EventReuse.Io) (f : Ptr)
    (P : Proto Tgt γ) (L : FLock γ) (t : ThreadId) (g : γ) (dl : Io_Timestamp) (cap : BitVec 32)
    (c : κ) (x : σ) (D : Nat) (s : solvePausedLocals) (G : ThreadId → γ) (m : Mem) (d : Nat) : Prop :=
  d ≤ D ∧ m.current = t ∧ s.i.toNat ≤ cap.toNat ∧ ∃ c' x' r,
    Run (Reach C.Step) C.Step M.Step nanos (nanos dl) c x s.i.toNat c' x' ∧
    timed (owned C M io f c' x') r ∧ P.inv (upd G t (L.setPart g r)) m

/-- The loop's end: what the solver returns, and at the cap `capped`. -/
def LoopPost (C : Model κ Io_Timestamp) (M : Model σ Bool) (io : EventReuse.Io) (f : Ptr)
    (P : Proto Tgt γ) (L : FLock γ) (t : ThreadId) (g : γ) (dl : Io_Timestamp) (cap : BitVec 32)
    (c : κ) (x : σ) (D : Nat) (e : solvePausedExit × solvePausedLocals) (G : ThreadId → γ) (m : Mem)
    (d : Nat) : Prop :=
  ∃ a, (e.1 = .ret a ∨ e.1 = .br7 ∧ a = .ok .capped) ∧ d ≤ D ∧ m.current = t ∧ ∃ c' x' r,
    Answer C M (nanos dl) c x cap.toNat a c' x' ∧ timed (owned C M io f c' x') r ∧
      P.inv (upd G t (L.setPart g r)) m

set_option maxHeartbeats 8000000 in
/-- One round. -/
theorem round_wp {cap : BitVec 32} {c : κ} {x : σ} {D : Nat} (s : solvePausedLocals)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (h : LoopInv C M io f P L t g dl cap c x D s G m d) :
    P.WP t ((solvePaused.loop8 io sv E.W.ptr dl cap).run s) (fun e G' m' d' =>
      if solvePaused.again8 e.1 then
        LoopInv C M io f P L t g dl cap c x D e.2 G' m' d' ∧ (d' < d ∨ d' = d ∧ 0 < 0)
      else LoopPost C M io f P L t g dl cap c x D e G' m' d') G m d := by
  obtain ⟨hD, hc, hs, c₁, x₁, r₁, hrun, hr, hi⟩ := h
  -- the loop's tick
  rw [solvePaused.loop8, StateT.run_bind]
  refine WP.bind ?_
  show P.WP t (ConcM.liftMem Zig.tick >>= fun a => pure (a, s)) _ _ _ _
  refine WP.bind (WP.mono (fun _ G₀ m₀ d₀ ⟨hd₀, hc, hi⟩ => WP.pure' ?_)
    (WP.depth (Q := fun _ G₀ m₀ _ => m₀.current = t ∧ P.inv (upd G₀ t (L.setPart g r₁)) m₀)
    (hE.wp_tick_unmetered hi hc (by rw [L.ph_setPart, hgo]; decide)
      (by rw [L.part_setPart]; exact (timed_plain hr).unmetered) fun m₀ hc hi => ⟨hc, hi⟩)))
  fsym [wp_part hE hcost (now_ct hv hnow _ _) hgo, wp_part hE hcost (step_ct hstep _ _) hgo,
    withClock_eq, pause_wp hv hnow hV hFt hE hcost hgx hgo hwx henv hone hrdy hdl]

/-- **`solvePaused`**, in every client (module doc). -/
theorem solvePaused_wp {cap : BitVec 32} {G : ThreadId → γ} {m : Mem} {d : Nat} {c : κ} {x : σ} {r : Res}
    (hr : timed (owned C M io f c x) r) (hc : m.current = t)
    (hi : P.inv (upd G t (L.setPart g r)) m) :
    P.WP t (solvePaused io sv E.W.ptr dl cap) (fun a G' m' d' => d' ≤ d ∧ m'.current = t ∧
      ∃ c' x' r', Answer C M (nanos dl) c x cap.toNat a c' x' ∧ timed (owned C M io f c' x') r' ∧
        P.inv (upd G' t (L.setPart g r')) m') G m d := by
  unfold solvePaused
  fsym [WP.loop _ _ (LoopInv C M io f P L t g dl cap c x d) (fun _ => 0)
    (LoopPost C M io f P L t g dl cap c x d)
    (round_wp hv hnow hV hstep hFt hE hcost hgx hgo hwx henv hone hrdy hdl)]

omit hdl in
set_option maxHeartbeats 8000000 in
/-- **`solvePausedWithin`**, in every client: `solvePaused` with the deadline `budget` after a first read
`now`, which leaves the clock in the state `c₁`. `hB`: that sum, and the time left until it, are in a
timestamp's range at every value of the clock. -/
theorem solvePausedWithin_wp {budget : Io_Duration}
    (hB : (IoTimeout.duration Io_Clock.awake budget.nanoseconds.toInt).OkLeft (clocks V))
    {cap : BitVec 32} {G : ThreadId → γ} {m : Mem} {d : Nat} {c : κ} {x : σ} {r : Res}
    (hr : timed (owned C M io f c x) r) (hc : m.current = t)
    (hi : P.inv (upd G t (L.setPart g r)) m) :
    P.WP t (solvePausedWithin io sv E.W.ptr budget cap) (fun a G' m' d' => d' ≤ d ∧ m'.current = t ∧
      ∃ now c₁ c' x' r', C.Step c now c₁ ∧
        Answer C M (nanos now + budget.nanoseconds.toInt) c₁ x cap.toNat a c' x' ∧
        timed (owned C M io f c' x') r' ∧ P.inv (upd G' t (L.setPart g r')) m') G m d := by
  have hdl : ∀ {c c' : κ} {s dl : Io_Timestamp}, C.Step c s c' →
      nanos dl = nanos s + budget.nanoseconds.toInt →
      (IoTimeout.deadline Io_Clock.awake (nanos dl)).OkLeft (clocks V) :=
    fun hs h => h ▸ ⟨hB.1, (hB.2 _ (hV _ _ _ hs)).2⟩
  unfold solvePausedWithin
  fsym [wp_part hE hcost (now_ct hv hnow _ _) hgo,
    add_wp hV hE hcost hB hgo,
    solvePaused_wp hv hnow hV hstep hFt hE hcost hgx hgo hwx henv hone hrdy]

end Protocol

end EventReuse.Paused
