import ZigLean.Conc.Fair
import ZigLean.Conc.Lemmas
import ZigLean.Conc.Total

/-!
# Concurrent termination from the turn cost (`Proto.cost`, `Proto.due`)

A strict protocol proof (the premises of `Proto.run_safe`, with `Proto.QEnd` as the post of a spawned
thread) whose protocol counts turns (`Proto.cost = some cr`, `docs/sep-threads.md` §Termination) gives
a result:

* `Proto.returnsFair`: under every **weakly fair** oracle (premise SCH-01, `Sched.WeakFair`), for all
  large fuels. A turn may be excused while another thread is due, so a thread may wait.
* `Proto.returnsWithin`: when no thread is ever due, under **every** oracle within `cr 1 G0` turns.
* `Proto.eventuallyReturnsUnder` and `Proto.returnsWithin_total` state them as
  `Total.EventuallyReturnsUnder` and `Total.ReturnsWithin`, for a program that never overflows its
  stack.

There is no second judgment: the turn cost is part of the one weakest precondition (`Proto.Safe`'s
charge at each stop, `Proto.Charged`).

**The proof.** `Proto.CInv` ties a state between two turns to the protocol. Its potential is the turn
cost plus what the waiting spawns reserved. `CInv.ready`: a due thread is ready. `CInv.step`: a turn
makes the potential smaller, or the thread that ran was not due and some thread is due
(`Sched.Falls`). `Sched.progress`, which knows no protocol, turns this and the fairness into a
result. The strict protocol gives a thread that can go on (no deadlock, `Proto.ready_ne`), and a
waiting thread has as much depth as turns are left, so a run never stops for want of depth. Turns
count scheduler turns of the model (THR-01), not time.

**What has no proof** (fail closed): a thread that waits while nobody is due (`free_needs_due`), and so
threads that wait for each other (`tests/roadmap/fair-progress`, `spin_unprovable`).
-/

namespace Zig
namespace Sched

variable {Tgt α : Type}

/-- The op and the depth at which thread `u` waits; `none` if it has ended or does not exist. -/
def State.waitsAt (s : State Tgt α) (u : ThreadId) : Option (SyncOp Tgt × Nat) :=
  if u = 0 then (match s.main with | .paused p => some (p.op, p.depth) | .done => none)
  else match s.kids[u - 1]? with
    | some (.paused p) => some (p.op, p.depth)
    | _ => none

theorem ready_of_waitsAt {s : State Tgt α} {u : ThreadId} {op : SyncOp Tgt} {d : Nat}
    (h : s.waitsAt u = some (op, d)) (hc : canGo s u op = true) : u ∈ s.ready := by
  unfold State.waitsAt at h
  split at h
  · rename_i h0
    subst h0
    split at h
    · rename_i p hp; cases h; exact Conc.Proto.ready_of_main hp hc
    · cases h
  · rename_i h0
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    split at h
    · rename_i p hp
      cases h
      exact Conc.Proto.ready_of_kid (by simpa using hp) hc
    · cases h

theorem waitsAt_succ (s : State Tgt α) (i : Nat) :
    s.waitsAt (i + 1) = match s.kids[i]? with
      | some (.paused p) => some (p.op, p.depth)
      | _ => none := by
  simp [State.waitsAt]

/-- One turn, by cases: no thread is ready, or a ready thread `t` waits and runs its turn from
the state after the oracle's choice (which has the same threads and memory). -/
theorem next_cases (env : Env) (dispatch : Tgt → ConcM Tgt Unit) (o : Nat → Nat) (f : Nat)
    (s : State Tgt α) :
    (s.ready = #[] ∧ ∃ r, next env dispatch o f s = .inr r) ∨
    ∃ t ∈ s.ready, ∃ s₁ : State Tgt α, (s₁.main = s.main ∧ s₁.kids = s.kids ∧ s₁.mem = s.mem) ∧
      ((t = 0 ∧ ∃ p, s.main = .paused p ∧ match turn env dispatch f o 0 s₁ p with
          | .error e => ∃ tr, next env dispatch o f s = .inr (outOf e, tr)
          | .ok (_, some v, s') => next env dispatch o f s = .inr (some (.ok (v, s'.mem)), s'.trace)
          | .ok (ts, none, s') => next env dispatch o f s = .inl (0, { s' with main := ts })) ∨
       (∃ i p, t = i + 1 ∧ s.kids[i]? = some (.paused p) ∧
        match turn env dispatch f o (i + 1) s₁ p with
          | .error e => ∃ tr, next env dispatch o f s = .inr (outOf e, tr)
          | .ok (ts, _, s') =>
            next env dispatch o f s = .inl (i + 1, { s' with kids := s'.kids.set! i ts }))) := by
  by_cases hre : s.ready = #[]
  · exact .inl ⟨hre, by simp only [next, nextWith, hre]; exact ⟨_, rfl⟩⟩
  right
  have hpos : 0 < s.ready.size := by
    rcases Nat.eq_zero_or_pos s.ready.size with h | h
    · exact absurd (Array.eq_empty_of_size_eq_zero h) hre
    · exact h
  have hemp : s.ready.isEmpty = false := by
    rw [Bool.eq_false_iff]; intro h; exact hre (Array.isEmpty_iff.mp h)
  have hmem : s.ready[o s.step % s.ready.size]! ∈ s.ready := by
    rw [getElem!_pos s.ready _ (Nat.mod_lt _ hpos)]; exact Array.getElem_mem _
  refine ⟨_, hmem, { s with step := s.step + 1, trace := s.trace.push s.ready.size }, ⟨rfl, rfl, rfl⟩, ?_⟩
  simp only [next, nextWith, hemp, Bool.false_eq_true, State.choose, Nat.pos_iff_ne_zero.mp hpos,
    ↓reduceIte, turn]
  rcases Conc.Proto.mem_ready hmem with ⟨h0, p, hp, -⟩ | ⟨i, p, hi, hp, -⟩
  · refine .inl ⟨h0, p, hp, ?_⟩
    simp only [h0, hp, ↓reduceIte]
    split <;> rename_i he <;> simp only [he]
    exact ⟨_, rfl⟩
  · refine .inr ⟨i, p, hi, hp, ?_⟩
    simp only [hi, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hp]
    split <;> rename_i he <;> simp only [he]
    exact ⟨_, rfl⟩

end Sched

namespace Conc
namespace Proto

variable {Tgt γ : Type} {P : Proto Tgt γ}

/-! ## Sums -/

/-- The sum `f 0 + … + f (n - 1)`. -/
def rsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => rsum f n + f n

theorem rsum_congr {f g : Nat → Nat} : ∀ {n}, (∀ j < n, f j = g j) → rsum f n = rsum g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [rsum]
    rw [rsum_congr fun j hj => h j (by omega), h n (by omega)]

theorem rsum_upd {f : Nat → Nat} {i v : Nat} :
    ∀ {n}, i < n → rsum (upd f i v) n + f i = rsum f n + v
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    simp only [rsum]
    by_cases hi : i = n
    · subst hi
      have : rsum (upd f i v) i = rsum f i := rsum_congr fun j hj => upd_ne _ _ (Nat.ne_of_lt hj)
      rw [this, upd_self]; omega
    · have ih : rsum (upd f i v) n + f i = rsum f n + v := rsum_upd (by omega)
      rw [upd_ne _ _ (Ne.symm hi)]; omega

/-! ## A turn has a result -/

theorem join_some (tid : ThreadId) (m : Mem) : ((Thread.join tid).run m).run ≠ none := by
  rw [join_run_eq]
  split
  · simp
  · split <;> simp

theorem forkGated_some (m : Mem) : (Thread.forkGated.run m).run ≠ none := by
  unfold Thread.forkGated Thread.forkWith
  simp [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    ExceptT.run, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure,
    StateT.pure, set, StateT.set]

/-- A tree that keeps a protocol that counts turns in strict mode (`¬ P.Partial`), at a depth of
at least one, settles to a stop, an end or an error: never to "no result". -/
theorem settle_ne_none {α β : Type} {t : ThreadId} {Q : β → (ThreadId → γ) → Mem → Nat → Prop}
    {s : Sched.State Tgt α} {n N : Nat} {G : ThreadId → γ} {tree : CoN Tgt (β × Mem) n}
    (hnp : ¬ P.Partial) (hs : P.Safe t Q N G tree) (hn : 1 ≤ n) :
    Sched.settle t s tree ≠ .error none := by
  cases tree with
  | leaf r =>
    rcases r with _ | _ | ⟨b, m⟩
    · simp only [Safe] at hs
      rcases hs with h | h
      · exact absurd h hnp
      · omega
    · simp [Sched.settle]
    · simp only [Sched.settle]
      split <;> simp
  | sync op m k => simp [Sched.settle]

/-- In a protocol that counts turns in strict mode, a turn of a thread with depth left has a
result (`Sched.turn` is not "no result"). -/
theorem turn_ne_none {α β : Type} (env : Env) (henv : env.spawn = .fallible → P.spawnFails = true)
    (dispatch : Tgt → ConcM Tgt Unit) (fuel : Nat) (o : Nat → Nat)
    (hstr : P.strict = true) (hnp : ¬ P.Partial) {t : ThreadId}
    {Q : β → (ThreadId → γ) → Mem → Nat → Prop}
    {s : Sched.State Tgt α} {G : ThreadId → γ} {p : Sched.Paused Tgt β}
    (hinv : P.inv G s.mem) (hp : P.PausedOk t Q (G t) p) (ht : t < s.mem.threads.size)
    (hd1 : 1 ≤ p.depth)
    (hgo : Sched.canGo s t p.op = true) (hdone : ∀ u, s.isDone u = true → P.fin (G u)) :
    Sched.turn env dispatch fuel o t s p ≠ .error none := by
  obtain ⟨d, op, k⟩ := p
  have hstep := hp G s.mem rfl hinv ht
  cases op with
  | yield =>
    simp only [Sched.turn, Sched.turnTrace]; exact settle_ne_none hnp hstep hd1
  | choose n =>
    simp only [Sched.turn, Sched.turnTrace, Sched.State.choose]
    exact settle_ne_none hnp (hstep _ (choice_lt _ _)) hd1
  | pick count =>
    simp only [Sched.turn, Sched.turnTrace, Sched.State.choose]
    exact settle_ne_none hnp (hstep _ (choice_lt _ _)) hd1
  | asyncChoice =>
    simp only [Sched.turn, Sched.turnTrace]
    generalize hso : Sched.State.asyncChoice env { s with mem := { s.mem with current := t } } o = so
    obtain ⟨c, s₀⟩ := so
    obtain ⟨⟨st, tr, rfl⟩, hc3⟩ := asyncChoice_eq hso
    exact settle_ne_none hnp (hstep c hc3) hd1
  | wake ptr n =>
    simp only [Sched.turn, Sched.turnTrace]
    generalize hso : Sched.State.chooseWake { s with mem := { s.mem with current := t } } o ptr n = so
    obtain ⟨cs, s₀⟩ := so
    obtain ⟨st, tr, rfl⟩ := chooseWake_eq hso
    obtain ⟨m₁, hw, -⟩ := futexWake_ok ptr n cs { s.mem with current := t }
    simp only [Sched.State.onMem, bind, Except.bind, hw]
    exact settle_ne_none hnp (hstep cs m₁ hw) hd1
  | gate =>
    simp only [Sched.turn, Sched.turnTrace]
    exact settle_ne_none hnp hstep.2 hd1
  | spawnGated tgt =>
    obtain ⟨g₀, hg₀, hj₀, hk⟩ := hstep
    simp only [Sched.turn, Sched.turnTrace, Sched.State.onMem, bind, Except.bind]
    match hf : (Thread.forkGated.run { s.mem with current := t }).run with
    | none => exact absurd hf (forkGated_some _)
    | some (.error _) => simp
    | some (.ok (child, m₁)) => exact settle_ne_none hnp (hk _ _ hf) hd1
  | wait ptr e sh =>
    have hq0 : ({ s.mem with current := t } : Mem).waiters.any (·.1 == t) = false := by
      simpa [Sched.canGo] using hgo
    obtain ⟨hex, -, hK⟩ := hstep.2 hq0
    obtain ⟨b, m₁, hw⟩ := hex hstr
    have hK := hK b m₁ hw
    simp only [Sched.turn, Sched.turnTrace, Sched.State.onMem, hw]
    cases b with
    | true =>
      simp only [Sched.State.choose, ↓reduceIte, two_ne_zero_nat] at hK ⊢
      split
      · exact settle_ne_none hnp hK.2 hd1
      · simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hK
      exact settle_ne_none hnp hK hd1
  | unfairWait ptr =>
    have hq0 : ({ s.mem with current := t } : Mem).waiters.any (·.1 == t) = false := by
      simpa [Sched.canGo] using hgo
    obtain ⟨hex, -, hK⟩ := hstep.2 hq0
    obtain ⟨b, m₁, hw⟩ := hex hstr
    have hK := hK b m₁ hw
    simp only [Sched.turn, Sched.turnTrace, Sched.State.onMem, hw]
    cases b with
    | true =>
      simp only [Sched.State.choose, ↓reduceIte, two_ne_zero_nat] at hK ⊢
      split
      · exact settle_ne_none hnp hK.2 hd1
      · simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hK
      exact settle_ne_none hnp hK hd1
  | spawn tgt =>
    obtain ⟨hfail, g₀, hg₀, hk⟩ := hstep
    simp only [Sched.turn, Sched.turnTrace]
    generalize hso : Sched.State.spawnOutcome env { s with mem := { s.mem with current := t } } o = so
    obtain ⟨c, s₀⟩ := so
    obtain ⟨⟨st, tr, rfl⟩, hcf⟩ := spawnOutcome_eq hso
    simp only
    split
    · simp only [Sched.State.onMem, bind, Except.bind]
      have hf : (Thread.fork.run { s.mem with current := t }).run = some (.ok (_, _)) :=
        fork_run _
      rw [hf]
      exact settle_ne_none hnp (hk _ _ hf) hd1
    · rename_i hc
      exact settle_ne_none hnp (hfail (henv (hcf hc)) _) hd1
  | join tid =>
    simp only [Sched.turn, Sched.turnTrace, Sched.State.onMem, bind, Except.bind]
    match hj : ((Thread.join tid).run { s.mem with current := t }).run with
    | none => exact absurd hj (join_some tid _)
    | some (.error _) => simp
    | some (.ok ((), m₁)) =>
      simp only
      have hv : Thread.joinValid s.mem t tid = true := join_valid hj
      have hf : P.fin (G tid) := hdone tid (by simpa [Sched.canGo, hv] using hgo)
      exact settle_ne_none hnp ((hstep.2 hf).2 m₁ hj) hd1

/-! ## One turn of the scheduler -/

/-- The kids after a turn, by index. -/
theorem kids_split {K : ThreadId → Unit → (ThreadId → γ) → Mem → Nat → Prop}
    {kids kids₂ : Array (Sched.TS Tgt Unit)} {G G₂ : ThreadId → γ} {pop : SyncOp Tgt} {f : Nat}
    (h : kids₂ = kids ∧ G₂ = G ∨ ∃ nk, kids₂ = kids.push nk ∧
      P.KidOk K (kids.size + 1) (G₂ (kids.size + 1)) nk ∧
      G₂ = upd G (kids.size + 1) (G₂ (kids.size + 1)) ∧
      ∃ tgt, ((pop = .spawn tgt ∧ ∃ k₀, nk = .paused ⟨f, .yield, k₀⟩) ∨
        (pop = .spawnGated tgt ∧ ∃ k₀, nk = .paused ⟨f, .gate, k₀⟩)) ∧
        P.init tgt (G₂ (kids.size + 1))) :
    (∀ j < kids.size, kids₂[j]? = kids[j]?) ∧
    (kids₂.size = kids.size ∧ G₂ = G ∨ kids₂.size = kids.size + 1 ∧
      G₂ = upd G (kids.size + 1) (G₂ (kids.size + 1)) ∧
      ∃ (tgt : Tgt) (cop : SyncOp Tgt) (k₀ : cop.Resp → Mem → CoN Tgt (Unit × Mem) f),
        P.init tgt (G₂ (kids.size + 1)) ∧ kids₂[kids.size]? = some (.paused ⟨f, cop, k₀⟩) ∧
        (pop = .spawn tgt ∧ cop = .yield ∨ pop = .spawnGated tgt ∧ cop = .gate)) := by
  rcases h with ⟨rfl, hG⟩ | ⟨nk, rfl, -, hG, tgt, hsp, hin⟩
  · exact ⟨fun _ _ => rfl, .inl ⟨rfl, hG⟩⟩
  · refine ⟨fun j hj => by rw [Array.getElem?_push]; simp [Nat.ne_of_lt hj], .inr ⟨by simp, hG, tgt, ?_⟩⟩
    rcases hsp with ⟨h, k₀, rfl⟩ | ⟨h, k₀, rfl⟩
    · exact ⟨.yield, k₀, hin, by simp, .inl ⟨h, rfl⟩⟩
    · exact ⟨.gate, k₀, hin, by simp, .inr ⟨h, rfl⟩⟩

variable (P) in
/-- What a turn of thread `t` with `f` turns left after it does to a state that keeps the
protocol (`next_ok`). -/
def NextPost {α : Type} (QM : α → (ThreadId → γ) → Mem → Nat → Prop) (f : Nat)
    (s : Sched.State Tgt α) (G : ThreadId → γ) (t : ThreadId) (s' : Sched.State Tgt α) : Prop :=
  ∃ G₂ g op d, s.waitsAt t = some (op, d) ∧ t < s.mem.threads.size ∧ P.SInv P.QEnd QM s' (upd G₂ t g) ∧
    (∀ u < s.mem.threads.size, u ≠ t → s'.waitsAt u = s.waitsAt u) ∧
    (s'.mem.threads.size = s.mem.threads.size ∧ G₂ = G ∨
      s'.mem.threads.size = s.mem.threads.size + 1 ∧
        G₂ = upd G s.mem.threads.size (G₂ s.mem.threads.size) ∧
        ∃ tgt cop, P.init tgt (G₂ s.mem.threads.size) ∧
          s'.waitsAt s.mem.threads.size = some (cop, f) ∧
          (op = .spawn tgt ∧ cop = .yield ∨ op = .spawnGated tgt ∧ cop = .gate)) ∧
    ((∃ op' d', s'.waitsAt t = some (op', d') ∧ P.Charged t op' s'.mem.threads.size G₂ g ∧
        d' + 1 = d) ∨
     (s'.waitsAt t = some (op, d) ∧ g = G₂ t ∧ op.sleeps = true ∧
        s'.mem.threads.size = s.mem.threads.size ∧ s'.mem.waiters.any (·.1 == t) = true) ∨
     (s'.waitsAt t = none ∧ P.EndCharged t s'.mem.threads.size G₂ g))

theorem next_ok {α : Type} (env : Env) (henv : env.spawn = .fallible → P.spawnFails = true)
    (dispatch : Tgt → ConcM Tgt Unit) (o : Nat → Nat) (hstr : P.strict = true)
    (hnp : ¬ P.Partial) {QM : α → (ThreadId → γ) → Mem → Nat → Prop}
    (hdisp : ∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (dispatch tgt) (P.QEnd u) G { m with current := u } n)
    {f : Nat} {s : Sched.State Tgt α} {G : ThreadId → γ} (hs : P.SInv P.QEnd QM s G)
    (hd : ∀ u op d, s.waitsAt u = some (op, d) → 1 ≤ d) :
    match Sched.next env dispatch o f s with
    | .inr r => r.1 ≠ none
    | .inl (t, s') => P.NextPost QM f s G t s' := by
  rcases Sched.next_cases env dispatch o f s with ⟨hre, -⟩ | ⟨t, hmem, s₁, ⟨hm₁, hk₁, hme₁⟩, hc⟩
  · exact (ready_ne hstr hs hre).elim
  have hS₁ : P.SInv P.QEnd QM s₁ G :=
    ⟨hme₁ ▸ hs.inv, by rw [hme₁, hk₁]; exact hs.size, by rw [hm₁]; exact hs.main,
      by rw [hk₁]; exact hs.kids⟩
  have hgo₁ : ∀ t (op : SyncOp Tgt), Sched.canGo s t op = true → Sched.canGo s₁ t op = true := by
    intro t op h
    cases op <;> simpa [Sched.canGo, Sched.State.isDone, hm₁, hk₁, hme₁] using h
  have hsz := hs.size
  rcases hc with ⟨rfl, p₀, hp₀, hc⟩ | ⟨i, p₀, rfl, hp₀, hc⟩
  · -- `main`'s turn
    have hgo : Sched.canGo s₁ 0 p₀.op = true := by
      rcases mem_ready hmem with ⟨-, p, hp, hgo⟩ | ⟨i, _, hi, -⟩
      · rw [hp₀] at hp; cases hp; exact hgo₁ _ _ hgo
      · exact absurd hi.symm (Nat.succ_ne_zero i)
    obtain ⟨p, hp, hok⟩ := hS₁.main
    rw [hm₁, hp₀] at hp; cases hp
    have hw₀ : s.waitsAt 0 = some (p₀.op, p₀.depth) := by simp [Sched.State.waitsAt, hp₀]
    have hlt : 0 < s₁.mem.threads.size := hS₁.lt_size (Nat.succ_pos _)
    have hnn := turn_ne_none env henv dispatch f o hstr hnp hS₁.inv hok hlt (hd _ _ _ hw₀) hgo hS₁.done
    match ht : Sched.turn env dispatch f o 0 s₁ p₀ with
    | .error none => exact absurd ht hnn
    | .error (some e) =>
      rw [ht] at hc; obtain ⟨tr, hc⟩ := hc; rw [hc]; simp [Sched.outOf]
    | .ok (ts, some v, s₂) => rw [ht] at hc; rw [hc]; simp
    | .ok (ts, none, s₂) =>
      rw [ht] at hc; rw [hc]
      obtain ⟨G₂, hagree, hmain, hsize, hkids, hr⟩ := turn_ok env henv dispatch f o hdisp
        hS₁.inv hS₁.size hok hlt hgo hS₁.done ht
      rcases hr with ⟨-, p', g, rfl, hi, hpk, hch⟩ | ⟨b, d, -, hov, -⟩
      rotate_left
      · cases hov
      have hkids' := kids_split hkids
      have hother : ∀ u < s.mem.threads.size, u ≠ 0 →
          Sched.State.waitsAt ({ s₂ with main := Sched.TS.paused p' } : Sched.State Tgt α) u = s.waitsAt u := by
        intro u hu hne
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
        rw [Nat.succ_eq_add_one, Sched.waitsAt_succ, Sched.waitsAt_succ]
        have hkj := hkids'.1 j (by rw [hk₁]; unfold ThreadId at *; omega)
        rw [hk₁] at hkj
        have hkj : ({ s₂ with main := .paused p' } : Sched.State Tgt α).kids[j]? = s.kids[j]? := hkj
        rw [hkj]
      refine ⟨G₂, g, _, _, hw₀, by rw [← hme₁]; exact hlt,
        ⟨hi, hsize, ⟨p', rfl, by rw [upd_self]; exact hpk⟩, fun i hi' =>
          kids_after hS₁.kids hagree (hkids.imp_left And.left) (fun u hu => upd_ne G₂ g hu) i hi' (by omega)⟩,
        hother, ?_, ?_⟩
      · rcases hkids'.2 with ⟨h1, h2⟩ | ⟨h1, h2, tgt, cop, k₀, h3, h4, h5⟩
        · exact .inl ⟨by show s₂.mem.threads.size = _; rw [hsize, h1, hk₁, hsz], h2⟩
        · have hN : s₁.kids.size + 1 = s.mem.threads.size := by rw [hk₁, hsz]
          rw [hN] at h2 h3
          refine .inr ⟨by show s₂.mem.threads.size = _; rw [hsize, h1, hk₁, hsz], h2, tgt, cop, h3, ?_, h5⟩
          rw [← hN, Sched.waitsAt_succ]
          have h4 : ({ s₂ with main := .paused p' } : Sched.State Tgt α).kids[s₁.kids.size]? =
              some (.paused ⟨f, cop, k₀⟩) := h4
          rw [h4]
      · rcases hch with ⟨hch, hdd⟩ | ⟨rfl, rfl, hkk, hsl, hq⟩
        · exact .inl ⟨p'.op, p'.depth, by simp [Sched.State.waitsAt], hch, hdd⟩
        · exact .inr (.inl ⟨by simp [Sched.State.waitsAt], rfl, hsl,
            by show s₂.mem.threads.size = _; rw [hsize, hkk, hk₁, hsz], hq⟩)
  · -- a kid's turn
    have hgo : Sched.canGo s₁ (i + 1) p₀.op = true := by
      rcases mem_ready hmem with ⟨h0, -⟩ | ⟨j, p', hj, hp, hgo⟩
      · exact absurd h0 (Nat.succ_ne_zero i)
      · obtain rfl : i = j := by simpa using hj
        rw [hp₀] at hp; cases hp; exact hgo₁ _ _ hgo
    have hk := hp₀
    rw [← hk₁, Array.getElem?_eq_some_iff] at hk
    obtain ⟨hlt, he⟩ := hk
    have hok := hS₁.kids i hlt
    rw [he] at hok
    have hw₀ : s.waitsAt (i + 1) = some (p₀.op, p₀.depth) := by rw [Sched.waitsAt_succ, hp₀]
    have hltm : i + 1 < s₁.mem.threads.size := hS₁.lt_size (Nat.succ_lt_succ hlt)
    have hnn := turn_ne_none (s := s₁) env henv dispatch f o hstr hnp hS₁.inv hok hltm (hd _ _ _ hw₀) hgo
      hS₁.done
    match ht : Sched.turn env dispatch f o (i + 1) s₁ p₀ with
    | .error none => exact absurd ht hnn
    | .error (some e) =>
      rw [ht] at hc; obtain ⟨tr, hc⟩ := hc; rw [hc]; simp [Sched.outOf]
    | .ok (ts, ov, s₂) =>
      rw [ht] at hc; rw [hc]
      obtain ⟨G₂, hagree, hmain, hsize, hkids, hr⟩ := turn_ok (s := s₁) env henv dispatch f o hdisp
        hS₁.inv hS₁.size hok hltm hgo hS₁.done ht
      have hkids' := kids_split hkids
      obtain ⟨p₁, hp₁, hok₁⟩ := hS₁.main
      have hszk : s₁.kids.size ≤ s₂.kids.size := by
        rcases hkids'.2 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
      have hSI : ∀ g, P.inv (upd G₂ (i + 1) g) s₂.mem → P.KidOk P.QEnd (i + 1) g ts →
          P.SInv P.QEnd QM { s₂ with kids := s₂.kids.set! i ts } (upd G₂ (i + 1) g) := by
        intro g hi hts
        refine ⟨hi, by simp [hsize], ⟨p₁, hmain ▸ hp₁, by
          rw [upd_ne G₂ g (show (0 : Nat) ≠ i + 1 by omega), hagree 0 (Nat.succ_pos _)]
          exact hok₁⟩, fun j hj => ?_⟩
        simp only [Array.set!, Array.size_setIfInBounds] at hj ⊢
        rw [Array.getElem_setIfInBounds hj]
        split
        · rename_i hij; subst hij; rw [upd_self]; exact hts
        · exact kids_after hS₁.kids hagree (hkids.imp_left And.left) (fun u hu => upd_ne G₂ g hu) j hj
            (by omega)
      have hself : ∀ x : Sched.TS Tgt Unit, ts = x →
          ({ s₂ with kids := s₂.kids.set! i ts } : Sched.State Tgt α).waitsAt (i + 1) =
            (match x with | .paused p => some (p.op, p.depth) | .done => none) := by
        rintro x rfl
        rw [Sched.waitsAt_succ]
        simp only [Array.set!, Array.getElem?_setIfInBounds, ↓reduceIte,
          ite_eq_left (Nat.lt_of_lt_of_le hlt hszk)]
        cases ts <;> rfl
      have hoth : ∀ j, j ≠ i → ({ s₂ with kids := s₂.kids.set! i ts } : Sched.State Tgt α).waitsAt (j + 1) =
          s₂.waitsAt (j + 1) := by
        intro j hj
        rw [Sched.waitsAt_succ, Sched.waitsAt_succ]
        simp only [Array.set!, Array.getElem?_setIfInBounds, ite_eq_right (Ne.symm hj)]
      have hother : ∀ u < s.mem.threads.size, u ≠ i + 1 →
          ({ s₂ with kids := s₂.kids.set! i ts } : Sched.State Tgt α).waitsAt u = s.waitsAt u := by
        intro u hu hne
        by_cases h0 : u = 0
        · subst h0; simp [Sched.State.waitsAt, hmain, hm₁]
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        rw [Nat.succ_eq_add_one, hoth j (fun h => hne (by rw [h])), Sched.waitsAt_succ,
          Sched.waitsAt_succ, hkids'.1 j (by rw [hk₁]; unfold ThreadId at *; omega), hk₁]
      have hgrow : ({ s₂ with kids := s₂.kids.set! i ts } : Sched.State Tgt α).mem.threads.size =
            s.mem.threads.size ∧ G₂ = G ∨
          ({ s₂ with kids := s₂.kids.set! i ts } : Sched.State Tgt α).mem.threads.size =
            s.mem.threads.size + 1 ∧
          G₂ = upd G s.mem.threads.size (G₂ s.mem.threads.size) ∧
          ∃ tgt cop, P.init tgt (G₂ s.mem.threads.size) ∧
            ({ s₂ with kids := s₂.kids.set! i ts } : Sched.State Tgt α).waitsAt s.mem.threads.size =
              some (cop, f) ∧
            (p₀.op = .spawn tgt ∧ cop = .yield ∨ p₀.op = .spawnGated tgt ∧ cop = .gate) := by
        rcases hkids'.2 with ⟨h1, h2⟩ | ⟨h1, h2, tgt, cop, k₀, h3, h4, h5⟩
        · exact .inl ⟨by show s₂.mem.threads.size = _; rw [hsize, h1, hk₁, hsz], h2⟩
        · have hN : s₁.kids.size + 1 = s.mem.threads.size := by rw [hk₁, hsz]
          rw [hN] at h2 h3
          refine .inr ⟨by show s₂.mem.threads.size = _; rw [hsize, h1, hk₁, hsz], h2, tgt, cop, h3, ?_, h5⟩
          rw [← hN, hoth _ (Nat.ne_of_gt hlt), Sched.waitsAt_succ, h4]
      rcases hr with ⟨-, p', g, rfl, hi, hpk, hch⟩ | ⟨b, d, rfl, -, g, hi, hfin, hend⟩
      · refine ⟨G₂, g, _, _, hw₀, by rw [← hme₁]; exact hltm, hSI g hi hpk, hother, hgrow, ?_⟩
        rcases hch with ⟨hch, hdd⟩ | ⟨rfl, rfl, hkk, hsl, hq⟩
        · exact .inl ⟨p'.op, p'.depth, hself _ rfl, hch, hdd⟩
        · exact .inr (.inl ⟨hself _ rfl, rfl, hsl,
            by show s₂.mem.threads.size = _; rw [hsize, hkk, hk₁, hsz], hq⟩)
      · exact ⟨G₂, g, _, _, hw₀, by rw [← hme₁]; exact hltm, hSI g hi hfin, hother, hgrow,
          .inr (.inr ⟨hself _ rfl, hend⟩)⟩

/-! ## The potential -/

variable (P) in
/-- Between two turns, with `f` turns left of `F`: the protocol holds, every waiting thread owes
its `StopOk` and has depth for the turns that are left, the potential `a` is the turn cost and the
reservations of the waiting spawns, and `D` is the set of due threads. -/
def CInv {α : Type} (cr : Nat → (ThreadId → γ) → Nat) (QM : α → (ThreadId → γ) → Mem → Nat → Prop)
    (F f a : Nat) (D : ThreadId → Prop) (s : Sched.State Tgt α) : Prop :=
  ∃ G r, P.SInv P.QEnd QM s G ∧
    (∀ u op d, s.waitsAt u = some (op, d) → P.StopOk cr u op (G u) (r u) ∧ f ≤ d + 1) ∧
    s.mem.threads.size + f ≤ F + 1 ∧ 1 ≤ cr s.mem.threads.size G ∧
    a = cr s.mem.threads.size G + rsum r s.mem.threads.size ∧
    D = fun u => u < s.mem.threads.size ∧ P.Due G u

theorem SInv.waits_lt {α : Type} {QM : α → (ThreadId → γ) → Mem → Nat → Prop}
    {s : Sched.State Tgt α} {G : ThreadId → γ} (hs : P.SInv P.QEnd QM s G) {u : ThreadId}
    {x : SyncOp Tgt × Nat} (h : s.waitsAt u = some x) : u < s.mem.threads.size := by
  have hsz := hs.size
  by_cases h0 : u = 0
  · subst h0; unfold ThreadId at *; omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  rw [Nat.succ_eq_add_one, Sched.waitsAt_succ] at h
  split at h
  · rename_i hk
    rw [Array.getElem?_eq_some_iff] at hk
    obtain ⟨hlt, -⟩ := hk
    unfold ThreadId at *; omega
  · cases h

theorem SInv.isDone_of {α : Type} {QM : α → (ThreadId → γ) → Mem → Nat → Prop}
    {s : Sched.State Tgt α} {G : ThreadId → γ} (hs : P.SInv P.QEnd QM s G) {u : ThreadId}
    (hu : u < s.mem.threads.size) (h : s.waitsAt u = none) : s.isDone u = true := by
  have hsz := hs.size
  by_cases h0 : u = 0
  · subst h0
    obtain ⟨p, hp, -⟩ := hs.main
    simp [Sched.State.waitsAt, hp] at h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hj : j < s.kids.size := by unfold ThreadId at *; omega
  rw [Nat.succ_eq_add_one, Sched.waitsAt_succ, Array.getElem?_eq_getElem hj] at h
  simp only [Sched.State.isDone, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one,
    Array.getElem?_eq_getElem hj]
  cases hk : s.kids[j] with
  | paused p => rw [hk] at h; simp at h
  | done => rfl

/-- A due thread can go on. -/
theorem CInv.ready {α : Type} {cr : Nat → (ThreadId → γ) → Nat}
    {QM : α → (ThreadId → γ) → Mem → Nat → Prop} (hstr : P.strict = true)
    {F f a : Nat} {D : ThreadId → Prop} {s : Sched.State Tgt α} (h : P.CInv cr QM F f a D s)
    {u : ThreadId} (hu : D u) : u ∈ s.ready ∧ u + f ≤ F := by
  obtain ⟨G, r, hs, hw, hF, -, -, rfl⟩ := h
  obtain ⟨hlt, hdue⟩ := hu
  refine ⟨?_, by unfold ThreadId at *; omega⟩
  cases hwu : s.waitsAt u with
  | none => exact absurd (hs.done u (hs.isDone_of hlt hwu)) hdue.2
  | some x =>
    obtain ⟨op, d⟩ := x
    refine Sched.ready_of_waitsAt hwu ?_
    obtain ⟨⟨-, hok⟩, -⟩ := hw u op d hwu
    cases op with
    | join tid =>
      have hf := hok G _ rfl hs.inv hdue
      have hlt' : tid < s.mem.threads.size := by
        by_cases h0 : u = 0
        · subst h0
          obtain ⟨p, hp, hpk⟩ := hs.main
          have := paused_info hstr hpk rfl hs.inv hlt
          simp only [Sched.State.waitsAt, hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hwu
          exact (this.1 tid hwu.1).2.1
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
          rw [Nat.succ_eq_add_one, Sched.waitsAt_succ] at hwu
          split at hwu
          · rename_i p hk
            rw [Array.getElem?_eq_some_iff] at hk
            obtain ⟨hj, hk⟩ := hk
            have hpk := hs.kids j hj
            rw [hk] at hpk
            have := paused_info hstr hpk rfl hs.inv hlt
            simp only [Option.some.injEq, Prod.mk.injEq] at hwu
            exact (this.1 tid hwu.1).2.1
          · cases hwu
      have hn : s.waitsAt tid = none := by
        cases hwt : s.waitsAt tid with
        | none => rfl
        | some y => exact absurd hf (hw tid y.1 y.2 hwt).1.1
      simp [Sched.canGo, hs.isDone_of hlt' hn]
    | wait =>
      cases hq : s.mem.waiters.any (·.1 == u)
      · simp [Sched.canGo, hq]
      · exact absurd hdue (hok G _ rfl hs.inv hq).1
    | unfairWait =>
      cases hq : s.mem.waiters.any (·.1 == u)
      · simp [Sched.canGo, hq]
      · exact absurd hdue (hok G _ rfl hs.inv hq).1
    | gate =>
      cases hq : s.mem.isGated u
      · simp [Sched.canGo, hq]
      · exact absurd hdue (hok G _ rfl hs.inv hq)
    | yield | choose | pick | spawn | asyncChoice | spawnGated | wake => rfl

/-- One turn from `CInv`: the potential falls, or the thread was not due and some thread is due
(`Sched.Falls`), or the run has a result. -/
theorem CInv.step {α : Type} (env : Env) (henv : env.spawn = .fallible → P.spawnFails = true)
    (dispatch : Tgt → ConcM Tgt Unit) (o : Nat → Nat) {cr : Nat → (ThreadId → γ) → Nat}
    (hcost : P.cost = some cr) (hstr : P.strict = true)
    {QM : α → (ThreadId → γ) → Mem → Nat → Prop}
    (hdisp : ∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (dispatch tgt) (P.QEnd u) G { m with current := u } n)
    {F f a : Nat} {D : ThreadId → Prop} {s : Sched.State Tgt α} (h : P.CInv cr QM F (f + 1) a D s)
    (hf : 1 ≤ f) :
    match Sched.next env dispatch o f s with
    | .inl (t, s') => ∃ a' D', P.CInv cr QM F f a' D' s' ∧ Sched.Falls t a D a' D'
    | .inr r => r.1 ≠ none := by
  have hnp : ¬ P.Partial := by
    rintro (h | h)
    · rw [hstr] at h; cases h
    · rw [hcost] at h; cases h
  obtain ⟨G, r, hs, hw, hF, h1, rfl, rfl⟩ := h
  have hn := next_ok env henv dispatch o hstr hnp hdisp (f := f) hs fun u op d hu => by
    have := (hw u op d hu).2; omega
  cases hx : Sched.next env dispatch o f s with
  | inr r => rw [hx] at hn; exact hn
  | inl x =>
  obtain ⟨t, s'⟩ := x
  rw [hx] at hn
  obtain ⟨G₂, g, op, d, hwt, htN, hs', hoth, hgrow, hch⟩ := hn
  obtain ⟨⟨hnf, hop⟩, hfd⟩ := hw t op d hwt
  generalize hNe : s.mem.threads.size = N at *
  generalize hNe' : s'.mem.threads.size = N' at *
  -- the ghost values with the new thread: its cost is covered by the reservation, and every due
  -- thread stays due
  have hG₂ : cr N' G₂ ≤ cr N G + (if N' = N then 0 else r t) ∧ (∀ u < N, P.Due G u → P.Due G₂ u) ∧
      N ≤ N' ∧ N' ≤ N + 1 ∧ ∀ u < N, G₂ u = G u := by
    rcases hgrow with ⟨rfl, rfl⟩ | ⟨rfl, he, tgt, cop, hin, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    · exact ⟨by simp, fun _ _ h => h, Nat.le_refl _, by omega, fun _ _ => rfl⟩
    · have := (hop _ hin).2 G s.mem rfl hs.inv
      rw [hNe, ← he] at this
      exact ⟨by rw [ite_eq_right (by omega)]; exact this.1, this.2, by omega, Nat.le_refl _,
        fun u hu => by rw [he]; exact upd_ne _ _ (Nat.ne_of_lt hu)⟩
    · have := (hop.1 _ hin).2 G s.mem rfl hs.inv
      rw [hNe, ← he] at this
      exact ⟨by rw [ite_eq_right (by omega)]; exact this.1, this.2, by omega, Nat.le_refl _,
        fun u hu => by rw [he]; exact upd_ne _ _ (Nat.ne_of_lt hu)⟩
  obtain ⟨hcr, hkeep, hle, hle', hag⟩ := hG₂
  -- the reservations: thread `t`'s becomes `k'`, a new thread has none
  have hres : ∀ k', rsum (upd (fun u => if u < N then r u else 0) t k') N' + r t = rsum r N + k' := by
    intro k'
    have h0 : rsum (fun u => if u < N then r u else 0) N = rsum r N :=
      rsum_congr fun j hj => by simp [hj]
    have h2 := rsum_upd (f := fun u => if u < N then r u else 0) (v := k') htN
    simp only [htN, ↓reduceIte, h0] at h2
    rcases Nat.lt_or_eq_of_le hle' with h | rfl
    · obtain rfl : N' = N := by omega
      exact h2
    · simp only [rsum]
      rw [upd_ne _ _ (Ne.symm (Nat.ne_of_lt htN))]
      simpa using h2
  -- what every thread owes in the new state
  have hstops : ∀ k', (∀ op' d', s'.waitsAt t = some (op', d') → P.StopOk cr t op' g k' ∧ f ≤ d' + 1) →
      ∀ u op' d', s'.waitsAt u = some (op', d') →
        P.StopOk cr u op' (upd G₂ t g u) (upd (fun u => if u < N then r u else 0) t k' u) ∧
          f ≤ d' + 1 := by
    intro k' ht u op' d' hu
    by_cases hut : u = t
    · subst hut; rw [upd_self, upd_self]; exact ht _ _ hu
    rw [upd_ne _ _ hut, upd_ne _ _ hut]
    have hlt := hs'.waits_lt hu
    rw [hNe'] at hlt
    by_cases huN : u < N
    · rw [hoth u huN hut] at hu
      obtain ⟨h1, h2⟩ := hw u op' d' hu
      rw [hag u huN]
      simp only [huN, ↓reduceIte]
      exact ⟨h1, by omega⟩
    · rcases hgrow with ⟨h1, -⟩ | ⟨h1, he, tgt, cop, hin, hwn, hc⟩
      · rw [h1] at hlt; exact absurd hlt huN
      rw [h1] at hlt
      obtain rfl : u = N := Nat.le_antisymm (Nat.le_of_lt_succ hlt) (Nat.le_of_not_lt huN)
      rw [hwn] at hu
      cases hu
      refine ⟨?_, by omega⟩
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(hop _ hin).1, trivial⟩
      · exact ⟨(hop.1 _ hin).1, fun G m => hop.2 _ hin u G m⟩
  have hF' : N' + f ≤ F + 1 := by omega
  rcases hch with ⟨op', d', hwt', hch, hdd⟩ | ⟨hwt', rfl, hsl, hNN, hq⟩ | ⟨hwt', hend⟩
  · -- the thread stops again
    obtain ⟨k', hok, h1', hpay⟩ := hch cr hcost
    refine ⟨_, _, ⟨upd G₂ t g, upd (fun u => if u < N then r u else 0) t k', hs',
      hstops k' fun op'' d'' h => by
        rw [hwt'] at h; cases h; exact ⟨hok, by omega⟩, by rw [hNe']; exact hF', by rw [hNe']; exact h1',
      rfl, rfl⟩, ?_⟩
    have := hres k'
    rw [hNe']
    have hif : (if N' = N then 0 else r t) ≤ r t := by split <;> omega
    rcases hpay with hpay | ⟨hpay, hnd, hstay, hex⟩
    · left; omega
    · rcases Nat.lt_or_ge (cr N' (upd G₂ t g) +
        rsum (upd (fun u => if u < N then r u else 0) t k') N') (cr N G + rsum r N) with h | h
      · exact .inl h
      · exact .inr ⟨by omega, fun hd => hnd (hkeep t htN hd.2),
          fun u hu => ⟨by omega, hstay u (by omega) (hkeep u hu.1 hu.2)⟩, hex⟩
  · -- the thread sleeps
    rcases hgrow with ⟨-, rfl⟩ | ⟨h, -⟩
    rotate_left
    · omega
    obtain rfl : N' = N := hNN
    rw [upd_same] at hs'
    have hslp : ¬ P.Due G₂ t ∧ ∃ u < N', P.Due G₂ u := by
      cases op <;> simp only [SyncOp.sleeps, Bool.false_eq_true] at hsl
      all_goals
        have := hop G₂ s'.mem rfl hs'.inv hq
        rwa [hNe'] at this
    refine ⟨_, _, ⟨G₂, r, hs', fun u op' d' hu => ?_, by rw [hNe']; exact hF', by rw [hNe']; exact h1,
      rfl, rfl⟩, .inr ⟨by rw [hNe'], fun hd => hslp.1 hd.2, fun u hu => by rw [hNe']; exact hu, by
        rw [hNe']; exact hslp.2⟩⟩
    by_cases hut : u = t
    · subst hut; rw [hwt'] at hu; cases hu; exact ⟨⟨hnf, hop⟩, by omega⟩
    · have hlt := hs'.waits_lt hu
      rw [hNe'] at hlt
      rw [hoth u hlt hut] at hu
      obtain ⟨h1, h2⟩ := hw u op' d' hu
      exact ⟨h1, by omega⟩
  · -- the thread ends
    obtain ⟨h1', hend⟩ := hend cr hcost
    refine ⟨_, _, ⟨upd G₂ t g, upd (fun u => if u < N then r u else 0) t 0, hs',
      hstops 0 (fun op'' d'' h => by rw [hwt'] at h; cases h),
      by rw [hNe']; exact hF', by rw [hNe']; exact h1', rfl, rfl⟩, .inl ?_⟩
    have := hres 0
    rw [hNe']
    have hif : (if N' = N then 0 else r t) ≤ r t := by split <;> omega
    omega

/-- The start: `main` runs to its first stop within its turn cost, or the run has a result. -/
theorem CInv.start {α : Type} (env : Env) (dispatch : Tgt → ConcM Tgt Unit) (o : Nat → Nat)
    {main : ConcM Tgt α} {m0 : Mem}
    {QM : α → (ThreadId → γ) → Mem → Nat → Prop} (G0 : ThreadId → γ)
    {cr : Nat → (ThreadId → γ) → Nat}
    (hcost : P.cost = some cr) (hstr : P.strict = true) (hsize : m0.threads.size = 1)
    (hmain : ∀ n, P.WP 0 main QM G0 { m0 with current := 0 } n) (F : Nat) (hF : 1 ≤ F) :
    match Sched.start main m0 F with
    | some s => ∃ a D, (a ≤ cr 1 G0 ∧ (a + 1 ≤ cr 1 G0 ∨ ∃ u, D u)) ∧ P.CInv cr QM F F a D s
    | none => (Sched.runTrace env dispatch F o main m0).1 ≠ none := by
  have hnp : ¬ P.Partial := by
    rintro (h | h)
    · rw [hstr] at h; cases h
    · rw [hcost] at h; cases h
  have hsafe : P.Safe 0 QM 1 G0 (main F { m0 with current := 0 }) := by
    have := hmain F; unfold WP at this
    rwa [show ({ m0 with current := 0 } : Mem).threads.size = 1 from hsize] at this
  have hnn := settle_ne_none
    (s := (Sched.State.mk .done #[] { m0 with current := 0 } 0 #[] : Sched.State Tgt α))
    hnp hsafe hF
  simp only [Sched.start, Sched.runTrace, Sched.startWith]
  match hs : Sched.settle 0
      (Sched.State.mk .done #[] { m0 with current := 0 } 0 #[] : Sched.State Tgt α)
      (main F { m0 with current := 0 }) with
  | .error none => exact absurd hs hnn
  | .error (some e) => simp [Sched.outOf]
  | .ok (ts, some v, s₁) => simp
  | .ok (ts, none, s₁) =>
    obtain ⟨e, hN, hr⟩ := settle_ok hsafe hs
    rcases hr with ⟨-, p, g, rfl, hi, hpk, hch, hd⟩ | ⟨b, d, -, hov, -⟩
    rotate_left
    · cases hov
    have hk0 : s₁.kids.size = 0 := by rw [e]; rfl
    obtain ⟨k, hok, h1, hpay⟩ := hch cr hcost
    rw [hN] at h1 hpay
    have hS : P.SInv P.QEnd QM { s₁ with main := .paused p } (upd G0 0 g) :=
      ⟨hi, by show s₁.mem.threads.size = s₁.kids.size + 1; rw [hN, hk0],
        ⟨p, rfl, by rw [upd_self]; exact hpk⟩, fun i hi => absurd hi (by simp [hk0])⟩
    have hN' : ({ s₁ with main := .paused p } : Sched.State Tgt α).mem.threads.size = 1 := hN
    refine ⟨_, _, ⟨?_, ?_⟩, upd G0 0 g, fun _ => k, hS, fun u op d' hu => ?_, by rw [hN']; omega,
      by rw [hN']; exact h1, rfl, rfl⟩
    · rw [hN']; simp only [rsum]; rcases hpay with h | ⟨h, -⟩ <;> omega
    · rw [hN']; simp only [rsum]
      rcases hpay with h | ⟨-, -, -, h⟩
      · left; omega
      · exact .inr h
    · have := hS.waits_lt hu
      rw [hN'] at this
      obtain rfl : u = 0 := by unfold ThreadId at *; omega
      simp only [Sched.State.waitsAt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      rw [upd_self]
      exact ⟨hok, by omega⟩

/-! ## Adequacy -/

/-- What a run that has a result gives (`run_spec`): `main`'s value with `QM`, or a stack
overflow (premise STK-01). -/
theorem result_of {α : Type} (env : Env) (henv : env.spawn = .fallible → P.spawnFails = true)
    (dispatch : Tgt → ConcM Tgt Unit) {main : ConcM Tgt α} {m0 : Mem}
    {QM : α → (ThreadId → γ) → Mem → Nat → Prop} (G0 : ThreadId → γ) (hstr : P.strict = true)
    (hdisp : ∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (dispatch tgt) (P.QEnd u) G { m with current := u } n)
    (hQM : ∀ v G m d, QM v G m d → allConsumed m) (hsize : m0.threads.size = 1)
    (hmain : ∀ n, P.WP 0 main QM G0 { m0 with current := 0 } n) {fuel : Nat} {o : Nat → Nat}
    (h : (Sched.run env dispatch fuel o main m0).run ≠ none) :
    ∃ r, (Sched.run env dispatch fuel o main m0).run = some r ∧
      ((∃ v m', r = .ok (v, m') ∧ ∃ G d, QM v G m' d) ∨ r = .error .stackOverflow) := by
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨hok, herr⟩ := run_spec env henv dispatch G0 (fun tgt g h u G m n h1 h2 h3 =>
    WP.mono (fun _ _ _ _ h => h.kid) (hdisp tgt g h u G m n h1 h2 h3)) (fun _ => hQM) hsize hmain hr
  refine ⟨r, hr, ?_⟩
  rcases r with e | ⟨v, m⟩
  · by_cases he : e = .stackOverflow
    · exact .inr (by rw [he])
    · exact absurd rfl (herr hstr e he)
  · exact .inl ⟨v, m, rfl, hok v m rfl⟩

/-- **Termination under weak fairness (SCH-01).** A strict protocol proof whose protocol counts
turns, with excused turns only while another thread is due: every weakly fair oracle has a bound
from which on every fuel gives a result, and that result is `main`'s value with `QM`, or a stack
overflow (premise STK-01). -/
theorem returnsFair {α : Type} (env : Env) (henv : env.spawn = .fallible → P.spawnFails = true)
    (dispatch : Tgt → ConcM Tgt Unit) {main : ConcM Tgt α} {m0 : Mem}
    {QM : α → (ThreadId → γ) → Mem → Nat → Prop} (G0 : ThreadId → γ)
    {cr : Nat → (ThreadId → γ) → Nat} (hcost : P.cost = some cr) (hstr : P.strict = true)
    (hdisp : ∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (dispatch tgt) (P.QEnd u) G { m with current := u } n)
    (hQM : ∀ v G m d, QM v G m d → allConsumed m) (hsize : m0.threads.size = 1)
    (hmain : ∀ n, P.WP 0 main QM G0 { m0 with current := 0 } n) :
    ∀ o, Sched.WeakFair env dispatch main m0 o → ∃ bound, ∀ fuel, bound ≤ fuel →
      ∃ r, (Sched.run env dispatch fuel o main m0).run = some r ∧
        ((∃ v m', r = .ok (v, m') ∧ ∃ G d, QM v G m' d) ∨ r = .error .stackOverflow) := by
  intro o hfair
  obtain ⟨B, hB⟩ := Sched.progress hfair (P.CInv cr QM) (cr 1 G0)
    (fun F hF => by
      have := CInv.start env dispatch o G0 hcost hstr hsize hmain F hF
      cases hs : Sched.start main m0 F with
      | none => rw [hs] at this; exact this
      | some s => rw [hs] at this; obtain ⟨a, D, h1, h2⟩ := this; exact ⟨a, D, h1.1, h2⟩)
    (fun h hu => h.ready hstr hu) (fun h hf => h.step env henv dispatch o hcost hstr hdisp hf)
  exact ⟨B, fun fuel hf => result_of env henv dispatch G0 hstr hdisp hQM hsize hmain (hB fuel hf)⟩

/-- `returnsFair` as `EventuallyReturnsUnder`, for a program that never overflows its stack. -/
theorem eventuallyReturnsUnder {α : Type} (env : Env)
    (henv : env.spawn = .fallible → P.spawnFails = true)
    (dispatch : Tgt → ConcM Tgt Unit) {main : ConcM Tgt α} {m0 : Mem}
    {QM : α → (ThreadId → γ) → Mem → Nat → Prop} (G0 : ThreadId → γ)
    {cr : Nat → (ThreadId → γ) → Nat} (hcost : P.cost = some cr) (hstr : P.strict = true)
    (hdisp : ∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (dispatch tgt) (P.QEnd u) G { m with current := u } n)
    (hQM : ∀ v G m d, QM v G m d → allConsumed m) (hsize : m0.threads.size = 1)
    (hmain : ∀ n, P.WP 0 main QM G0 { m0 with current := 0 } n)
    (hso : ∀ o fuel, (Sched.run env dispatch fuel o main m0).run ≠ some (.error .stackOverflow)) :
    Conc.Total.EventuallyReturnsUnder (Sched.WeakFair env dispatch main m0) env dispatch main m0
      (fun v m' => ∃ G d, QM v G m' d) := by
  intro o hfair
  obtain ⟨B, hB⟩ := returnsFair env henv dispatch G0 hcost hstr hdisp hQM hsize hmain o hfair
  refine ⟨B, fun fuel hf => ?_⟩
  obtain ⟨r, hr, ⟨v, m', rfl, hq⟩ | rfl⟩ := hB fuel hf
  · exact ⟨v, m', hr, hq⟩
  · exact absurd hr (hso o fuel)

/-- **Termination under every schedule.** With no due thread every turn pays, so every oracle gives
a result within the turn cost at the start: `main`'s value with `QM`, or a stack overflow (premise
STK-01). No fairness premise. Neither `cr 1 G0 - 1` turns (`returnsWithin_sharp_false`) nor
`m0.NoStack` without the overflow (`returnsWithin_noStack_false`) suffices. -/
theorem returnsWithin {α : Type} (env : Env) (henv : env.spawn = .fallible → P.spawnFails = true)
    (dispatch : Tgt → ConcM Tgt Unit) {main : ConcM Tgt α} {m0 : Mem}
    {QM : α → (ThreadId → γ) → Mem → Nat → Prop} (G0 : ThreadId → γ)
    {cr : Nat → (ThreadId → γ) → Nat} (hcost : P.cost = some cr) (hdue : ∀ G u, ¬ P.due G u)
    (hstr : P.strict = true)
    (hdisp : ∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (dispatch tgt) (P.QEnd u) G { m with current := u } n)
    (hQM : ∀ v G m d, QM v G m d → allConsumed m) (hsize : m0.threads.size = 1)
    (hmain : ∀ n, P.WP 0 main QM G0 { m0 with current := 0 } n) (hB : 1 ≤ cr 1 G0) :
    ∀ o fuel, cr 1 G0 ≤ fuel → ∃ r, (Sched.run env dispatch fuel o main m0).run = some r ∧
      ((∃ v m', r = .ok (v, m') ∧ ∃ G d, QM v G m' d) ∨ r = .error .stackOverflow) := by
  intro o fuel hf
  refine result_of env henv dispatch G0 hstr hdisp hQM hsize hmain ?_
  have hnd : ∀ {F f a D} {s : Sched.State Tgt α}, P.CInv cr QM F f a D s → ∀ u, ¬ D u := by
    rintro F f a D s ⟨G, r, -, -, -, -, -, rfl⟩ u ⟨-, h, -⟩
    exact hdue G u h
  have hgo : ∀ f a D (s : Sched.State Tgt α), P.CInv cr QM fuel f a D s → a + 1 ≤ f →
      (Sched.go env dispatch o f s).1 ≠ none := by
    intro f
    induction f with
    | zero => intro a D s _ h; omega
    | succ f ih =>
      intro a D s hI ha
      have ha1 : 1 ≤ a := by obtain ⟨G, r, -, -, -, h1, rfl, -⟩ := hI; omega
      have h := hI.step env henv dispatch o hcost hstr hdisp (by omega)
      rw [Sched.go_succ]
      cases hn : Sched.next env dispatch o f s with
      | inr r => rw [hn] at h; exact h
      | inl x =>
        obtain ⟨t, s'⟩ := x
        rw [hn] at h
        obtain ⟨a', D', hI', hlt | ⟨-, -, -, u, hu⟩⟩ := h
        · exact ih a' D' s' hI' (by omega)
        · exact absurd hu (hnd hI' u)
  have h := CInv.start env dispatch o G0 hcost hstr hsize hmain fuel (by omega)
  show (Sched.runTrace env dispatch fuel o main m0).1 ≠ none
  cases hs : Sched.start main m0 fuel with
  | none => rw [hs] at h; exact h
  | some s =>
    rw [hs] at h
    obtain ⟨a, D, ⟨-, h1 | ⟨u, hu⟩⟩, hI⟩ := h
    · rw [Sched.runTrace_of_start hs]
      exact hgo fuel a D s hI (by omega)
    · exact absurd hu (hnd hI u)

/-- `returnsWithin` as `ReturnsWithin`, for a program that never overflows its stack. -/
theorem returnsWithin_total {α : Type} (env : Env)
    (henv : env.spawn = .fallible → P.spawnFails = true)
    (dispatch : Tgt → ConcM Tgt Unit) {main : ConcM Tgt α} {m0 : Mem}
    {QM : α → (ThreadId → γ) → Mem → Nat → Prop} (G0 : ThreadId → γ)
    {cr : Nat → (ThreadId → γ) → Nat} (hcost : P.cost = some cr) (hdue : ∀ G u, ¬ P.due G u)
    (hstr : P.strict = true)
    (hdisp : ∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (dispatch tgt) (P.QEnd u) G { m with current := u } n)
    (hQM : ∀ v G m d, QM v G m d → allConsumed m) (hsize : m0.threads.size = 1)
    (hmain : ∀ n, P.WP 0 main QM G0 { m0 with current := 0 } n) (hB : 1 ≤ cr 1 G0)
    (hso : ∀ o fuel, (Sched.run env dispatch fuel o main m0).run ≠ some (.error .stackOverflow)) :
    Conc.Total.ReturnsWithin (cr 1 G0) env dispatch main m0 (fun v m' => ∃ G d, QM v G m' d) := by
  intro o fuel hf
  obtain ⟨r, hr, ⟨v, m', rfl, hq⟩ | rfl⟩ :=
    returnsWithin env henv dispatch G0 hcost hdue hstr hdisp hQM hsize hmain hB o fuel hf
  · exact ⟨v, m', hr, hq⟩
  · exact absurd hr (hso o fuel)

/-! ## Levels exclude cyclic waiting -/

/-- **A due thread from levels.** Every thread that has not ended is due, or waits for a thread
that has not ended and has a lower level. Then a program with a thread that has not ended has a
due thread. -/
theorem due_of_levels {G : ThreadId → γ} {N : Nat} (lvl : ThreadId → Nat)
    (h : ∀ u < N, ¬ P.fin (G u) → P.due G u ∨ ∃ v < N, ¬ P.fin (G v) ∧ lvl v < lvl u) :
    ∀ u < N, ¬ P.fin (G u) → ∃ v < N, P.Due G v := by
  suffices ∀ l u, lvl u = l → u < N → ¬ P.fin (G u) → ∃ v < N, P.Due G v from
    fun u hu hf => this _ u rfl hu hf
  intro l
  induction l using Nat.strongRecOn with
  | _ l ih =>
    intro u hl hu hf
    rcases h u hu hf with hd | ⟨v, hv, hfv, hlt⟩
    · exact ⟨u, hu, hd, hf⟩
    · exact ih (lvl v) (hl ▸ hlt) v rfl hv hfv

/-- **No free stop without a due thread** (fail closed): a stop that does not make the turn cost
smaller leaves some thread due. -/
theorem free_needs_due {cr : Nat → (ThreadId → γ) → Nat} (hcost : P.cost = some cr) {t : ThreadId}
    {op : SyncOp Tgt} {N : Nat} {G : ThreadId → γ} {g : γ} (h : P.Charged t op N G g)
    (hfree : cr N G ≤ cr N (upd G t g)) : ∃ u < N, P.Due (upd G t g) u := by
  obtain ⟨k, -, -, h | ⟨-, -, -, h⟩⟩ := h cr hcost
  · omega
  · exact h

/-! ## The bound and the stack-overflow outcome are tight

`returnsWithin`'s conclusion is not `Total.ReturnsWithin (cr 1 G0 - 1)` for two reasons, each
with a kernel-checked counterexample that meets every hypothesis of `returnsWithin`:

* **`cr 1 G0 - 1` turns are not enough** (`returnsWithin_sharp_false`). A `main` that starts with the
  cost `c` makes at most `c - 1` stops, but it needs depth `c`, not `c - 1`: the segment after its
  last stop must run at a depth of at least one, where `Safe` (strict, with a cost) forbids "no
  result". `main` runs at depth `fuel`, so `fuel = c - 1` leaves that segment at depth `0`, where a
  `ConcM` may have no result (`ConcM` is any function of the depth). A program whose depth is
  only spent by its stops (`countdown`) needs one turn less, but nothing in `Proto.WP` says so.
* **`m0.NoStack` does not exclude `.stackOverflow`** (`returnsWithin_noStack_false`). Without a
  stack budget `enterFrame` changes nothing, but `alloc` still throws `.stackOverflow` when the
  address space has no room (`Mem.allocOk`, premise STK-01), and `Safe`'s error leaf admits
  `.stackOverflow` in every mode. So no scheduler lemma derives "no `.stackOverflow`" from
  `m0.NoStack`.
-/

/-- The protocol of the counterexamples: strict, the turn cost is always 1 (so no stop has a proof),
no spawn. -/
def cxProto : Proto Unit Unit where
  inv _ _ := True
  init _ _ := False
  fin _ := True
  strict := true
  spawnFails := true
  cost := some fun _ _ => 1

/-- A `main` without stops that has no result at depth `0` and returns at every other depth. -/
def cxShallow : ConcM Unit Unit := fun n m =>
  if n = 0 then .leaf none else .leaf (some (.ok ((), m)))

/-- `cxShallow` keeps `cxProto` at every depth. -/
theorem cxShallow_wp (n : Nat) : cxProto.WP 0 cxShallow (fun _ _ m _ => allConsumed m)
    (fun _ => ()) { ({} : Mem) with current := 0 } n := by
  cases n <;> simp [WP, cxShallow, Safe, allConsumed]

/-- **`cr 1 G0 - 1` turns do not suffice** (kernel-checked): the sharper `returnsWithin`, with
`cr 1 G0 - 1 ≤ fuel` and only "some result" as its conclusion, is false. `cxShallow` under
`cxProto` (the cost 1) meets every hypothesis, and its run with `0` turns has no result. -/
theorem returnsWithin_sharp_false : ¬ ∀ {α : Type} (P : Proto Unit Unit) (env : Env)
    (dispatch : Unit → ConcM Unit Unit) (main : ConcM Unit α) (m0 : Mem)
    (QM : α → (ThreadId → Unit) → Mem → Nat → Prop) (G0 : ThreadId → Unit)
    (cr : Nat → (ThreadId → Unit) → Nat),
    (env.spawn = .fallible → P.spawnFails = true) → P.cost = some cr → (∀ G u, ¬ P.due G u) →
    P.strict = true →
    (∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (dispatch tgt) (P.QEnd u) G { m with current := u } n) →
    (∀ v G m d, QM v G m d → allConsumed m) → m0.threads.size = 1 →
    (∀ n, P.WP 0 main QM G0 { m0 with current := 0 } n) → 1 ≤ cr 1 G0 →
    ∀ o fuel, cr 1 G0 - 1 ≤ fuel →
      ∃ r, (Sched.run env dispatch fuel o main m0).run = some r := by
  intro h
  obtain ⟨r, hr⟩ := h cxProto ⟨.any, .available⟩ (fun _ => pure ()) cxShallow {}
    (fun _ _ m _ => allConsumed m) (fun _ => ()) (fun _ _ => 1) (fun _ => rfl) rfl
    (fun _ _ h => h) rfl
    (fun _ _ hi => (hi : False).elim) (fun _ _ _ _ hq => hq) rfl cxShallow_wp (Nat.le_refl 1)
    (fun _ => 0) 0 (Nat.le_refl 0)
  cases hr

/-- A `main` that makes a stack block larger than `m0`'s address space. -/
def cxOverflow (m0 : Mem) : ConcM Unit Ptr :=
  ConcM.liftMem (alloc .stack (m0.place.addrLimit + 1) 1)

/-- Every run of `cxOverflow m0` from a memory without stack budgets (`hns` is `Mem.NoStack`,
`Core/MemAuth`, unfolded: this module does not import the full-state logic) keeps `cxProto`
and, under every environment, dispatch, fuel and oracle, ends in `.stackOverflow`. -/
theorem noStack_overflows (m0 : Mem) (hns : ∀ t, (m0.stackOf t).budget = none) :
    (∀ n, cxProto.WP 0 (cxOverflow m0) (fun _ _ m _ => allConsumed m) (fun _ => ())
      { m0 with current := 0 } n) ∧
    ∀ env (dispatch : Unit → ConcM Unit Unit) fuel o,
      (Sched.run env dispatch fuel o (cxOverflow m0) m0).run = some (.error .stackOverflow) := by
  have hb : (({ m0 with current := 0 } : Mem).stackOf
      ({ m0 with current := 0 } : Mem).current).budget = none := hns 0
  have hroom : ({ m0 with current := 0 } : Mem).allocOk .stack (m0.place.addrLimit + 1) 1 =
      false := by
    simp only [Mem.allocOk, Mem.stackBudget?, hb, decide_eq_false_iff_not]
    omega
  have h := alloc_run_noRoom _ hroom
  refine ⟨fun n => WP.liftMem' (fun e he => ?_) (fun a m' hm => ?_) (fun hn => ?_), ?_⟩
  · rw [h] at he; cases he; exact .inr rfl
  · rw [h] at hm; cases hm
  · rw [h] at hn; cases hn
  · intro env dispatch fuel o
    have h' : (alloc .stack (m0.place.addrLimit + 1) 1).run { m0 with current := 0 } =
        ExceptT.mk (some (.error .stackOverflow)) := h
    show (Sched.runTrace env dispatch fuel o (cxOverflow m0) m0).1 = _
    simp only [Sched.runTrace, Sched.startWith, cxOverflow, ConcM.liftMem, h', ExceptT.mk, Sched.settle,
      Sched.outOf]

/-- **`m0.NoStack` does not exclude a stack overflow** (kernel-checked): `returnsWithin` with a
memory without stack budgets and the outcome `.stackOverflow` excluded is false, for every bound.
`cxOverflow {}` under `cxProto` meets every hypothesis, and every run of it overflows. -/
theorem returnsWithin_noStack_false : ¬ ∀ {α : Type} (P : Proto Unit Unit) (env : Env)
    (dispatch : Unit → ConcM Unit Unit) (main : ConcM Unit α) (m0 : Mem)
    (QM : α → (ThreadId → Unit) → Mem → Nat → Prop) (G0 : ThreadId → Unit)
    (cr : Nat → (ThreadId → Unit) → Nat),
    (∀ t, (m0.stackOf t).budget = none) →
    (env.spawn = .fallible → P.spawnFails = true) → P.cost = some cr → (∀ G u, ¬ P.due G u) →
    P.strict = true →
    (∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (dispatch tgt) (P.QEnd u) G { m with current := u } n) →
    (∀ v G m d, QM v G m d → allConsumed m) → m0.threads.size = 1 →
    (∀ n, P.WP 0 main QM G0 { m0 with current := 0 } n) → 1 ≤ cr 1 G0 →
    ∀ o fuel, cr 1 G0 ≤ fuel →
      ∃ r, (Sched.run env dispatch fuel o main m0).run = some r ∧ r ≠ .error .stackOverflow := by
  intro h
  have hns : ∀ t, (({} : Mem).stackOf t).budget = none := fun t => by
    simp [Mem.stackOf] <;> rfl
  obtain ⟨r, hr, hne⟩ := h cxProto ⟨.any, .available⟩ (fun _ => pure ()) (cxOverflow {}) {}
    (fun _ _ m _ => allConsumed m) (fun _ => ()) (fun _ _ => 1) hns (fun _ => rfl) rfl
    (fun _ _ h => h) rfl
    (fun _ _ hi => (hi : False).elim) (fun _ _ _ _ hq => hq) rfl (noStack_overflows {} hns).1
    (Nat.le_refl 1) (fun _ => 0) 1 (Nat.le_refl 1)
  rw [(noStack_overflows {} hns).2] at hr
  cases hr
  exact hne rfl

end Proto
end Conc
end Zig
