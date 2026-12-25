import ZigLean.Conc.Fair
import ZigLean.Conc.Total

/-!
# Runs that never return although the schedule is weakly fair

A completion theorem under SCH-01 (`Total.EventuallyReturnsUnder (WeakFair …)`) is false once one
weakly fair oracle gives no value for any large fuel (`not_returns`). This file proves both halves for
every program, from facts about its states. It says nothing about programs that return.

**Any run.** `weakFair_of_late`: only the turns from some turn `j` on, and one window of turns, matter
for `WeakFair`. `never_of_inv`: a set of states that turns do not leave, and in which no turn ends the
run with a value, gives no value. Neither restricts the threads or their ops. `weakFair_of_inv`: in
such a set with one ready thread the oracle is weakly fair.

**One thread goes on.** `Alone o t J s`: from the state `s` on the thread `t` (`main` or any other one)
stops again and again and never returns (`NoRet`), and no other thread is ready while the memory
satisfies `J`. A program supplies `J`, the `NoRet` of the thread's tree (`NoRet.bind`: a call that
never returns is enough) and the threads that sleep (`others_of_asleep`). Then `o` is weakly fair
(`alone_weakFair`) and no fuel gives a value (`alone_never`), so `alone_not_returns`.

**A run that ends.** `Ends.weakFair`: every oracle of a run that ends is weakly fair.

**What `NoRet` leaves out.** `reply` answers the ops after which `t` is still the only thread that is
ready: a yield, a choice, a pick, a futex wait that returns, a wake that finds no waiter. It has no
answer to a wait that sleeps and to a wake that wakes a thread, by design: `t` is then not alone any
more. A spawn, a join and the gate of a deferred task also have none; a loop that needs them, or in
which several threads stay ready, uses `weakFair_of_late` and `never_of_inv`.

Clients: `tests/roadmap/fair-gate` (`Gate.lean`: `gatePair`; `Spin.lean`: a waiter that nobody wakes,
and the same waiter woken, to which the lemmas do not apply) and `tests/roadmap/fair-progress`
(`Futex.lean`, `Stale.lean`).
-/

namespace Zig
namespace Sched

variable {Tgt α β γ : Type} {env : Env} {dispatch : Tgt → ConcM Tgt Unit} {o : Nat → Nat}
  {main : ConcM Tgt α} {m0 : Mem}

/-! ## Any run -/

/-- The turn before turn `j + 1`. -/
theorem stateAt_pred : ∀ {j fuel : Nat} {s s₂ : State Tgt α} {f : Nat},
    stateAt env dispatch o fuel s (j + 1) = some (f, s₂) →
    ∃ t s₁, stateAt env dispatch o fuel s j = some (f + 1, s₁) ∧
      next env dispatch o f s₁ = .inl (t, s₂)
  | _, 0, _, _, _, h => by simp [stateAt] at h
  | 0, fuel + 1, s, s₂, f, h => by
    simp only [stateAt] at h
    split at h
    · rename_i t s' hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨t, s, rfl, hn⟩
    · cases h
  | j + 1, fuel + 1, s, s₂, f, h => by
    simp only [stateAt] at h ⊢
    split at h
    · exact stateAt_pred h
    · cases h

theorem turnState_pred {F j : Nat} {s₂ : State Tgt α}
    (h : turnState env dispatch o main m0 F (j + 1) = some s₂) :
    ∃ f t s₁, turnState env dispatch o main m0 F j = some s₁ ∧
      next env dispatch o f s₁ = .inl (t, s₂) := by
  unfold turnState at h ⊢
  cases hs : start main m0 F with
  | none => rw [hs] at h; cases h
  | some s0 =>
    rw [hs] at h
    simp only [Option.bind_some] at h ⊢
    split at h
    · rename_i f s heq
      cases h
      obtain ⟨t, s₁, h1, hn⟩ := stateAt_pred heq
      exact ⟨f + 1, t, s₁, by rw [h1], hn⟩
    · cases h

/-- **Weak fairness is a property of the late turns.** It is enough that for all large fuels, from
some turn `j` on, a thread that is ready at `W + 1` turns in a row is picked at one of them. -/
theorem weakFair_of_late {j B W : Nat}
    (h : ∀ F, B ≤ F → ∀ t i, j ≤ i →
      (∀ k, i ≤ k → k ≤ i + W → ∃ s, turnState env dispatch o main m0 F k = some s ∧ t ∈ s.ready) →
      ∃ k, i ≤ k ∧ k ≤ i + W ∧ ∃ s, turnState env dispatch o main m0 F k = some s ∧
        s.pick o = some t) :
    WeakFair env dispatch main m0 o := by
  intro t i
  refine ⟨i + j + B + W, fun F hr => ?_⟩
  obtain ⟨s, hs, -⟩ := hr (i + j + B + W) (by omega) (Nat.le_refl _)
  have hF := turnState_lt hs
  obtain ⟨k, h1, h2, h3⟩ := h F (by omega) t (i + j + B) (by omega)
    fun k h1 h2 => hr k (by omega) (by omega)
  exact ⟨k, by omega, by omega, h3⟩

/-- Every pick takes the only thread that is ready. -/
theorem ready_only {s : State Tgt α} {t : ThreadId} (ht : t ∈ s.ready) (h : ∀ u ∈ s.ready, u = t)
    (n : Nat) : s.ready[n % s.ready.size]? = some t := by
  have hlt := Nat.mod_lt n (Array.size_pos_of_mem ht)
  rw [Array.getElem?_eq_getElem hlt, h _ (Array.getElem_mem hlt)]

section

variable {I : State Tgt α → Prop} {j B : Nat}
  -- for every fuel from `B` on, turn `j` starts in `I`
  (hstart : ∀ F, B ≤ F → ∃ s, turnState env dispatch o main m0 F j = some s ∧ I s)
  (hnext : ∀ {f s t s'}, I s → next env dispatch o f s = .inl (t, s') → I s')

include hstart hnext

/-- A set of states that turns do not leave holds the state of every later turn. -/
theorem turnState_inv {F : Nat} (hF : B ≤ F) : ∀ {i : Nat} {s : State Tgt α},
    turnState env dispatch o main m0 F (j + i) = some s → I s
  | 0, s, hs => by
    obtain ⟨s', hs', hi⟩ := hstart F hF
    rw [Nat.add_zero, hs'] at hs
    cases hs; exact hi
  | _ + 1, _, hs => by
    obtain ⟨_, _, _, h1, hn⟩ := turnState_pred hs
    exact hnext (turnState_inv hF h1) hn

/-- **The oracle is weakly fair** when no thread but `t` is ready in that set. -/
theorem weakFair_of_inv {t : ThreadId} (hone : ∀ s, I s → ∀ u ∈ s.ready, u = t) :
    WeakFair env dispatch main m0 o := by
  refine weakFair_of_late (j := j) (B := B) (W := 0) fun F hF u i hi hr => ?_
  obtain ⟨s, hs, hu⟩ := hr i (Nat.le_refl _) (Nat.le_refl _)
  have ho := hone s (turnState_inv hstart hnext hF (i := i - j) (by rwa [show j + (i - j) = i by omega]))
  exact ⟨i, Nat.le_refl _, Nat.le_refl _, s, hs, by rw [ho u hu]; exact ready_only (ho u hu ▸ hu) ho _⟩

/-- **No fuel gives a value** when moreover no turn in that set ends the run with one. -/
theorem never_of_inv
    (hend : ∀ {f s r}, I s → next env dispatch o f s = .inr r → ∀ v, r.1 ≠ some (.ok v))
    (F : Nat) (hF : B ≤ F) (v : α × Mem) :
    (run env dispatch F o main m0).run ≠ some (.ok v) := by
  have hgo : ∀ (f : Nat) {s : State Tgt α}, I s → (go env dispatch o f s).1 ≠ some (.ok v) := by
    intro f
    induction f with
    | zero => intro s _; simp [go]
    | succ f ih =>
      intro s hs
      rw [go_succ]
      cases hn : next env dispatch o f s with
      | inl p => exact ih (hnext hs hn)
      | inr r => exact hend hs hn v
  obtain ⟨s, hs, hi⟩ := hstart F hF
  show (runTrace env dispatch F o main m0).1 ≠ _
  unfold turnState at hs
  cases h0 : start main m0 F with
  | none => rw [h0] at hs; cases hs
  | some s0 =>
    rw [h0] at hs
    simp only [Option.bind_some] at hs
    split at hs
    · rename_i f s' heq
      cases hs
      rw [runTrace_of_start h0, go_of_stateAt heq]
      exact hgo _ hi
    · cases hs

end

/-- **No completion under SCH-01**: one weakly fair oracle that gives no value for any large fuel. -/
theorem not_returns {B : Nat} (hf : WeakFair env dispatch main m0 o)
    (hv : ∀ F, B ≤ F → ∀ v, (run env dispatch F o main m0).run ≠ some (.ok v))
    (Q : α → Mem → Prop) :
    ¬ Conc.Total.EventuallyReturnsUnder (WeakFair env dispatch main m0) env dispatch main m0 Q := by
  intro hr
  obtain ⟨b, hb⟩ := hr o hf
  obtain ⟨v, m', h, -⟩ := hb (b + B) (Nat.le_add_right _ _)
  exact hv _ (Nat.le_add_left _ _) _ h

/-! ## Runs that end -/

/-- With enough fuel the run ends before turn `j`. -/
def Ends (env : Env) (dispatch : Tgt → ConcM Tgt Unit) (o : Nat → Nat) (main : ConcM Tgt α)
    (m0 : Mem) (j B : Nat) : Prop :=
  ∀ F, B ≤ F → turnState env dispatch o main m0 F j = none

/-- **Every oracle of a run that ends is weakly fair**: after its last turn nothing is ready. -/
theorem Ends.weakFair {j B : Nat} (h : Ends env dispatch o main m0 j B) :
    WeakFair env dispatch main m0 o := by
  refine weakFair_of_late (j := j) (B := B) (W := 0) fun F hF t i hi hr => ?_
  have later : ∀ i, turnState env dispatch o main m0 F (j + i) = none := by
    intro i
    induction i with
    | zero => exact h F hF
    | succ i ih =>
      rcases hs : turnState env dispatch o main m0 F (j + (i + 1)) with _ | s
      · rfl
      · obtain ⟨_, _, s₁, h1, -⟩ := turnState_pred (j := j + i) hs
        rw [ih] at h1; cases h1
  obtain ⟨s, hs, -⟩ := hr i (Nat.le_refl _) (Nat.le_refl _)
  rw [show i = j + (i - j) by omega, later] at hs
  cases hs

/-! ## The threads that are ready -/

/-- The op at which thread `u` waits. -/
def State.opOf (s : State Tgt α) (u : ThreadId) : Option (SyncOp Tgt) :=
  if u = 0 then (match s.main with | .paused p => some p.op | .done => none)
  else match s.kids[u - 1]? with
    | some (.paused p) => some p.op
    | _ => none

theorem ready_iff {s : State Tgt α} {u : ThreadId} :
    u ∈ s.ready ↔ ∃ op, s.opOf u = some op ∧ canGo s u op = true := by
  unfold State.ready State.opOf
  rw [Array.mem_append, Array.mem_filterMap]
  constructor
  · rintro (h | ⟨⟨ts, i⟩, hmem, hf⟩)
    · split at h
      · rename_i p hp
        split at h
        · rename_i hc
          obtain rfl := Array.mem_singleton.mp h
          exact ⟨p.op, by simp [hp], hc⟩
        · simp at h
      · simp at h
    · rw [Array.mem_zipIdx_iff_getElem?] at hmem
      cases ts with
      | paused p =>
        dsimp only at hf hmem
        split at hf
        · rename_i hc
          cases hf
          exact ⟨p.op, by simp [hmem], hc⟩
        · cases hf
      | done => cases hf
  · rintro ⟨op, hop, hc⟩
    split at hop
    · rename_i h0
      subst h0
      left
      split at hop
      · rename_i p hp
        cases hop
        rw [hp]
        simp [hc]
      · cases hop
    · rename_i h0
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      right
      split at hop
      · rename_i p hp
        cases hop
        exact ⟨(.paused p, i), Array.mem_zipIdx_iff_getElem?.mpr hp, ite_eq_left hc⟩
      · cases hop

/-- Every thread but `t` sleeps at a futex (then it is one of `ws`) or has ended. -/
def asleep (ws : Array ThreadId) (t : ThreadId) (s : State Tgt α) : Bool :=
  (Array.range (s.kids.size + 1)).all fun u => u == t || match s.opOf u with
    | some (.wait ..) | some (.unfairWait _) => ws.any (· == u)
    | some _ => false
    | none => true

theorem others_of_asleep {J : Mem → Prop} {ws : Array ThreadId} {t : ThreadId} {s : State Tgt α}
    (h : asleep ws t s = true) (hw : ∀ m, J m → m.waiters.map (·.1) = ws) (m : Mem) (hm : J m) :
    ∀ u ∈ ({ s with mem := m } : State Tgt α).ready, u = t := by
  intro u hu
  obtain ⟨op, hop, hc⟩ := ready_iff.mp hu
  have hop : s.opOf u = some op := hop
  have hlt : u < s.kids.size + 1 := by
    unfold State.opOf at hop
    split at hop
    · rename_i h0; subst h0; exact Nat.succ_pos _
    · rename_i h0
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      split at hop
      · rename_i hk
        exact Nat.succ_lt_succ (Array.getElem?_eq_some_iff.mp hk).1
      · cases hop
  have h := Array.all_eq_true'.mp h u (Array.mem_range.mpr hlt)
  rw [hop, Bool.or_eq_true, beq_iff_eq] at h
  refine h.resolve_right fun h => ?_
  rw [← hw m hm, Array.any_map] at h
  cases op
  case wait => simp only [canGo, Bool.not_eq_true'] at hc; exact absurd (h.symm.trans hc) (by decide)
  case unfairWait => simp only [canGo, Bool.not_eq_true'] at hc; exact absurd (h.symm.trans hc) (by decide)
  all_goals cases h

/-! ## One thread goes on -/

/-- The oracle's answer to a choice among `n` options at step `i` (`State.choose`). -/
def answer (o : Nat → Nat) (i n : Nat) : Nat := if n = 0 then 0 else o i % n

/-- The return of the futex wait `x` from the memory `m` at step `i`, when the thread is not in the
queue already: at once, or without a wake (`spuriousWake`). -/
def waitReply (o : Nat → Nat) (i : Nat) (m : Mem) (x : MemM Bool) : Option (Unit × Mem × Nat) :=
  if m.waiters.any (·.1 == m.current) then none
  else match (x.run m).run with
    | some (.ok (false, m')) => some ((), m', i)
    | some (.ok (true, _)) => if answer o i 2 = spuriousWake then some ((), m, i + 1) else none
    | _ => none

theorem waitReply_eq {o : Nat → Nat} {i : Nat} {m : Mem} {x : MemM Bool} {r : Unit × Mem × Nat}
    (h : waitReply o i m x = some r) : m.waiters.any (·.1 == m.current) = false ∧
      ((∃ m', (x.run m).run = some (.ok (false, m')) ∧ r = ((), m', i)) ∨
        ∃ m', (x.run m).run = some (.ok (true, m')) ∧ answer o i 2 = spuriousWake ∧
          r = ((), m, i + 1)) := by
  unfold waitReply at h
  split at h
  · cases h
  rename_i hw
  refine ⟨by simpa using hw, ?_⟩
  split at h
  · rename_i hx; cases h; exact .inl ⟨_, hx, rfl⟩
  · rename_i hx
    split at h
    · rename_i ha; cases h; exact .inr ⟨_, hx, ha, rfl⟩
    · cases h
  · cases h

/-- The return of a futex wake that finds no waiter. -/
def wakeReply (i : Nat) (m : Mem) (p : Ptr) (n : Nat) : Option (Unit × Mem × Nat) :=
  if Nat.min n (((m.keyAt p false).map (Thread.waitersAt m.waiters)).getD 0) = 0 then
    match ((Thread.futexWakePtr p n []).run m).run with
    | some (.ok ((), m')) => some ((), m', i)
    | _ => none
  else none

/-- What a thread that is alone gets when it goes on at `op` with the memory `m`: the response, the
memory and the oracle's next step. `none`: the op is not covered, or the thread is not alone after
it (see the module doc). -/
def reply (o : Nat → Nat) (i : Nat) (m : Mem) : (op : SyncOp Tgt) → Option (op.Resp × Mem × Nat)
  | .yield => some ((), m, i)
  | .choose n => some (answer o i n, m, i + 1)
  | .pick count => some (answer o i (count m), m, i + 1)
  | .wait p e sh => waitReply o i m (Thread.futexWait p e sh)
  | .unfairWait p => waitReply o i m (Thread.unfairWait p)
  | .wake p n => wakeReply i m p n
  | _ => none

/-- The run of thread `t` from step `i` on, alone under `o`, never gives a value: it stops only at
ops with a `reply`, each time with a memory in `J`, and may end in an error. A turn takes one step for
the choice of the thread, before the op's own. -/
inductive NoRet (o : Nat → Nat) (t : ThreadId) (J : Mem → Prop) :
    Nat → {n : Nat} → CoN Tgt β n → Prop
  | out {i n : Nat} : NoRet o t J i (.leaf (n := n) none)
  | err {i n : Nat} (e : Error) : NoRet o t J i (.leaf (n := n) (some (.error e)))
  | sync {i n i' : Nat} {op : SyncOp Tgt} {m m' : Mem} {k : op.Resp → Mem → CoN Tgt β n}
      {r : op.Resp} (hm : J m) (hr : reply o (i + 1) { m with current := t } op = some (r, m', i'))
      (h : NoRet o t J i' (k r m')) : NoRet o t J i (.sync op m k)

variable {t : ThreadId} {J : Mem → Prop}

theorem NoRet.bind {i n : Nat} {x : CoN Tgt β n} (h : NoRet o t J i x)
    (f : β → (k : Nat) → CoN Tgt γ k) : NoRet o t J i (x.bind f) := by
  induction h with
  | out => exact .out
  | err e => exact .err e
  | sync hm hr _ ih => exact .sync hm hr ih

/-- A program that begins with a call never returns when the call does not. -/
theorem NoRet.call {i n : Nat} {m : Mem} {x : ConcM Tgt β} (h : NoRet o t J i (x n m))
    (f : β → ConcM Tgt γ) : NoRet o t J i ((x >>= f) n m) := h.bind _

/-- The state `s`, in which thread `t` runs alone and never returns. -/
structure Alone (o : Nat → Nat) (t : ThreadId) (J : Mem → Prop) (s : State Tgt α) : Prop where
  run : (t = 0 ∧ ∃ p, s.main = .paused p ∧ NoRet o t J s.step (.sync p.op s.mem p.k)) ∨
    ∃ i p, t = i + 1 ∧ s.kids[i]? = some (.paused p) ∧ NoRet o t J s.step (.sync p.op s.mem p.k)
  others : ∀ m, J m → ∀ u ∈ ({ s with mem := m } : State Tgt α).ready, u = t

/-- The thread can go on at an op that has a `reply`. -/
theorem canGo_of_reply {s : State Tgt α} {i : Nat} {op : SyncOp Tgt} {x : op.Resp × Mem × Nat}
    (h : reply o i { s.mem with current := t } op = some x) : canGo s t op = true := by
  cases op
  case wait => exact congrArg (!·) (waitReply_eq h).1
  case unfairWait => exact congrArg (!·) (waitReply_eq h).1
  case join => cases h
  case gate => cases h
  all_goals rfl

/-- The turn of the thread at such an op. -/
theorem turnTrace_of_reply {s : State Tgt α} {f : Nat} {p : Paused Tgt β} {r : p.op.Resp} {m' : Mem}
    {i' : Nat} (h : reply o s.step { s.mem with current := t } p.op = some (r, m', i')) :
    ∃ tr, turnTrace env dispatch f o t s p =
      (settle t { s with mem := m', step := i', trace := tr } (p.k r m'), tr) := by
  obtain ⟨d, op, k⟩ := p
  cases op
  case yield => cases h; exact ⟨_, rfl⟩
  case choose => cases h; exact ⟨_, rfl⟩
  case pick => cases h; exact ⟨_, rfl⟩
  case wait q e sh =>
    simp only [turnTrace, State.onMem]
    rcases (waitReply_eq h).2 with ⟨m₁, hx, hr⟩ | ⟨m₁, hx, ha, hr⟩ <;> cases hr <;> rw [hx]
    · exact ⟨_, rfl⟩
    · unfold answer at ha
      simp only [State.choose, ha, ite_true]
      exact ⟨_, rfl⟩
  case unfairWait q =>
    simp only [turnTrace, State.onMem]
    rcases (waitReply_eq h).2 with ⟨m₁, hx, hr⟩ | ⟨m₁, hx, ha, hr⟩ <;> cases hr <;> rw [hx]
    · exact ⟨_, rfl⟩
    · unfold answer at ha
      simp only [State.choose, ha, ite_true]
      exact ⟨_, rfl⟩
  case wake q n =>
    have h : wakeReply _ _ _ _ = _ := h
    unfold wakeReply at h
    split at h
    · rename_i h0
      simp only [turnTrace, State.chooseWake, h0, List.range_zero, List.map_nil, State.chooseMany,
        State.onMem]
      split at h
      · rename_i m₁ hw
        cases h
        rw [hw]
        exact ⟨_, rfl⟩
      · cases h
    · cases h
  all_goals cases h

/-- Where such a turn ends: at an error or out of fuel, or at the next stop. -/
theorem NoRet.settle {i n : Nat} {x : CoN Tgt (β × Mem) n} (h : NoRet o t J i x) (s : State Tgt α) :
    (∃ e, settle t s x = .error e) ∨ ∃ p m, settle t s x = .ok (.paused p, none, { s with mem := m }) ∧
      NoRet o t J i (.sync p.op m p.k) := by
  cases h with
  | out => exact .inl ⟨_, rfl⟩
  | err e => exact .inl ⟨_, rfl⟩
  | sync hm hr h => exact .inr ⟨⟨_, _, _⟩, _, rfl, .sync hm hr h⟩

theorem outOf_ne_ok (e : Option Error) (v : α × Mem) : outOf e ≠ some (.ok v) := by
  cases e <;> simp [outOf]

section

variable {s : State Tgt α}

theorem Alone.mem_ready (h : Alone o t J s) : t ∈ s.ready ∧ ∀ u ∈ s.ready, u = t := by
  rcases h.run with ⟨rfl, p, hp, hn⟩ | ⟨i, p, rfl, hp, hn⟩ <;> cases hn with
  | sync hm hr _ =>
    exact ⟨ready_iff.mpr ⟨p.op, by simp [State.opOf, hp], canGo_of_reply hr⟩, h.others _ hm⟩

/-- The states that differ from `s` in the stop of `t`, the memory and the oracle's steps. -/
theorem Alone.others_of (h : Alone o t J s) {s' : State Tgt α} (hd : s'.isDone = s.isDone)
    (hop : ∀ u, u ≠ t → s'.opOf u = s.opOf u) (m : Mem) (hm : J m) :
    ∀ u ∈ ({ s' with mem := m } : State Tgt α).ready, u = t := by
  intro u hu
  obtain ⟨op, h1, hc⟩ := ready_iff.mp hu
  refine Classical.byContradiction fun hne => hne (h.others m hm u (ready_iff.mpr ⟨op, ?_, ?_⟩))
  · exact (hop u hne).symm.trans h1
  · have hd : ∀ v, State.isDone { s' with mem := m } v = State.isDone { s with mem := m } v :=
      fun v => congrFun hd v
    cases op <;> first | rfl | exact hc | skip
    simpa only [canGo, hd] using hc

/-- One turn: the thread is alone again, or the run ends without a value. -/
theorem Alone.next (h : Alone o t J s) (f : Nat) :
    (∃ s', next env dispatch o f s = .inl (t, s') ∧ Alone o t J s') ∨
      ∃ r, next env dispatch o f s = .inr r ∧ ∀ v, r.1 ≠ some (.ok v) := by
  have hget := ready_only h.mem_ready.1 h.mem_ready.2 (o s.step)
  have h0 : s.ready.size ≠ 0 := Nat.ne_of_gt (Array.size_pos_of_mem h.mem_ready.1)
  have hget : s.ready[o s.step % s.ready.size]! = t := by rw [getElem!_def, hget]
  have he : s.ready.isEmpty = false := by simpa [Array.isEmpty_iff_size_eq_zero] using h0
  simp only [Sched.next, nextWith, he, State.choose, h0, ite_false, hget, Bool.false_eq_true]
  generalize s.trace.push s.ready.size = tr₀
  clear hget he h0
  have hrun := h.run
  obtain ⟨sm, kids, mem, step, trace⟩ := s
  rcases hrun with ⟨rfl, p, hp, hn⟩ | ⟨i, p, rfl, hp, hn⟩ <;> cases hn with
  | sync _ hr hk =>
    obtain ⟨tr, ht⟩ := turnTrace_of_reply (env := env) (dispatch := dispatch) (f := f)
      (s := { main := sm, kids := kids, mem := mem, step := step + 1, trace := tr₀ }) hr
    dsimp only at hp ht
    first
      | subst hp; simp only [ite_true, ht]
      | simp only [hp, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, ht]
    generalize hs₁ : State.mk _ _ _ _ _ = s₁
    rcases hk.settle s₁ with ⟨e, he⟩ | ⟨q, m, he, hq⟩ <;> rw [he] <;> subst hs₁
    · exact .inr ⟨_, rfl, outOf_ne_ok e⟩
    · refine .inl ⟨_, rfl, ?_, h.others_of ?_ ?_⟩
      · first
          | exact .inl ⟨rfl, q, rfl, hq⟩
          | exact .inr ⟨i, q, rfl, by simp [(Array.getElem?_eq_some_iff.mp hp).1], hq⟩
      · funext u
        first
          | rfl
          | by_cases hu : u - 1 = i
            · obtain ⟨hlt, hk⟩ := Array.getElem?_eq_some_iff.mp hp
              by_cases h0 : u = 0 <;> simp [State.isDone, h0, hu, hlt, hk]
            · simp [State.isDone, Array.getElem?_setIfInBounds_ne (Ne.symm hu)]
      · intro u hu
        first
          | simp [State.opOf, hu]; done
          | by_cases h0 : u = 0
            · simp [State.opOf, h0]
            · have hne : i ≠ u - 1 := fun he =>
                hu (by rw [he]; exact (Nat.succ_pred_eq_of_ne_zero h0).symm)
              simp [State.opOf, h0, Array.getElem?_setIfInBounds_ne hne]

theorem Alone.of_next {f : Nat} {u : ThreadId} {s' : State Tgt α} (h : Alone o t J s)
    (hn : Sched.next env dispatch o f s = .inl (u, s')) : Alone o t J s' := by
  rcases h.next (env := env) (dispatch := dispatch) f with ⟨_, hn', h'⟩ | ⟨_, hn', -⟩ <;>
    rw [hn] at hn' <;> cases hn'
  exact h'

end

section

variable {j B : Nat}
  -- for every fuel from `B` on, turn `j` starts with `t` alone
  (h : ∀ F, B ≤ F → ∃ s, turnState env dispatch o main m0 F j = some s ∧ Alone o t J s)

include h

/-- **The oracle is weakly fair**: from turn `j` on only `t` is ready. -/
theorem alone_weakFair : WeakFair env dispatch main m0 o :=
  weakFair_of_inv h Alone.of_next fun _ ha => ha.mem_ready.2

/-- **No fuel gives a value.** -/
theorem alone_never (F : Nat) (hF : B ≤ F) (v : α × Mem) :
    (run env dispatch F o main m0).run ≠ some (.ok v) := by
  refine never_of_inv h Alone.of_next (fun ha hn => ?_) F hF v
  rcases ha.next (env := env) (dispatch := dispatch) _ with ⟨_, hn', -⟩ | ⟨_, hn', hv⟩ <;>
    rw [hn] at hn' <;> cases hn'
  exact hv

/-- **No completion under SCH-01.** -/
theorem alone_not_returns (Q : α → Mem → Prop) :
    ¬ Conc.Total.EventuallyReturnsUnder (WeakFair env dispatch main m0) env dispatch main m0 Q :=
  not_returns (alone_weakFair h) (alone_never h) Q

end

end Sched
end Zig
