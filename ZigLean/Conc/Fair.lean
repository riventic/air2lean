import ZigLean.Conc.Sched

/-!
# Weak fairness of the scheduler (SCH-01)

`WeakFair env dispatch main m0 o` is the scheduler premise SCH-01 (`docs/premises.md`,
`docs/research/C13.md`): over the run's trace, a thread that is ready at every turn from some
turn on is picked at some later turn. It is a predicate on a schedule (an oracle `o`) and the
run it makes, never a property of the model: every oracle stays a legal schedule, and a
progress theorem takes it as the `Fair` argument of `Total.EventuallyReturnsUnder`.

**The trace.** The oracle picks the index `o step % ready.size` into a ready array whose order
depends on the state, so "`o` eventually picks thread `t`" is not a property of `o` alone; the
predicate reads the states of `Sched.go`. `next` is one turn of `go` (`go_succ` proves that `go`
is `next` repeated), `turnState … F j` is the state before turn `j` of the run with fuel `F`
when that turn happens, and `State.pick` is the thread the oracle picks there.

**Fuel.** The run with fuel `F` is a finite prefix, and the trees of its threads are cut at a
depth taken from `F`, so the trace depends on `F`. `WeakFair` asks for one window per thread and
turn that serves every fuel: `∀ t i, ∃ J, ∀ F`, if `t` is ready at every turn `i … J` of the
`F`-run, it is picked at one of them. On runs that agree on their common turns this is the
infinite-trace statement (take `J` the first turn from `i` on at which `t` is not ready or is
picked). The two other readings fail:

- `∀ F, ∃ J` (a window per fuel) holds for every oracle (`perFuel_vacuous`: past the end of a
  finite run nothing is ready), so it would admit `IdleLoop.Client.favorWorker`, which starves
  the idle-loop client for every fuel (`idle_starves`).
- "fair within every fuel-`F` prefix" excludes every oracle that leaves a ready thread out at the
  last turn of some prefix, the round-robin oracle too (`prefix_excludes_roundRobin`).

The uniform window is also what an adequacy proof of `EventuallyReturnsUnder` needs: its
conclusion has one bound for all large fuels (`∃ bound, ∀ fuel ≥ bound`).

**THR-09.** `Cooperative o` (`∃ N, ∀ j ≥ N, o j = 0`,
`tests/roadmap/idle-loops/IdleLoop/Theorems.lean`) and `WeakFair` are independent:
`zero_not_weakFair` (the lowest ready thread spins and the other one is never picked) and
`roundRobin_weakFair` with `roundRobin_not_cooperative`, both over `spinMain`, which spawns a
thread and then yields forever, as does the thread.
-/

namespace Zig
namespace Sched

variable {Tgt α : Type}

/-! ## The turns of a run -/

/-- One turn of `go` with `fuel` turns left after it: the picked thread and the state after its
turn (`.inl`), or the result of the run (`.inr`). -/
def next (env : Env) (dispatch : Tgt → ConcM Tgt Unit) (o : Nat → Nat) (fuel : Nat)
    (s : State Tgt α) : (ThreadId × State Tgt α) ⊕ (Out α × Array Nat) :=
  let ready := s.ready
  if ready.isEmpty then
    .inr (if s.anyRunning then some (.error .deadlock) else none, s.trace)
  else
  let (i, s) := s.choose o ready.size
  let t := ready[i]!
  if t = 0 then
    match s.main with
    | .done => .inr (none, s.trace)
    | .paused p =>
      let result := turnTrace env dispatch fuel o 0 s p
      match result.1 with
      | .error e => .inr (outOf e, result.2)
      | .ok (_, some v, s) => .inr (some (.ok (v, s.mem)), s.trace)
      | .ok (ts, none, s) => .inl (0, { s with main := ts })
  else
    match s.kids[t - 1]? with
    | some (.paused p) =>
      let result := turnTrace env dispatch fuel o t s p
      match result.1 with
      | .error e => .inr (outOf e, result.2)
      | .ok (ts, _, s) => .inl (t, { s with kids := s.kids.set! (t - 1) ts })
    | _ => .inr (none, s.trace)

/-- `go` is `next` repeated. -/
theorem go_succ (env : Env) (dispatch : Tgt → ConcM Tgt Unit) (o : Nat → Nat) (fuel : Nat)
    (s : State Tgt α) :
    go env dispatch o (fuel + 1) s =
      match next env dispatch o fuel s with
      | .inl (_, s') => go env dispatch o fuel s'
      | .inr r => r := by
  simp only [go, next]
  repeat' (first | rfl | (split <;> (try (rename_i heq; simp only [heq]))))

/-- The state of a run before its first turn (`runTrace`); `none` when `main` ends or fails
before its first sync op. -/
def start (main : ConcM Tgt α) (m0 : Mem) (fuel : Nat) : Option (State Tgt α) :=
  let s0 : State Tgt α := { main := .done, kids := #[], mem := { m0 with current := 0 },
                            step := 0, trace := #[] }
  match settle 0 s0 (main fuel s0.mem) with
  | .ok (ts, none, s) => some { s with main := ts }
  | _ => none

theorem runTrace_of_start {env : Env} {dispatch : Tgt → ConcM Tgt Unit} {fuel : Nat}
    {o : Nat → Nat} {main : ConcM Tgt α} {m0 : Mem} {s : State Tgt α}
    (h : start main m0 fuel = some s) :
    runTrace env dispatch fuel o main m0 = go env dispatch o fuel s := by
  simp only [start] at h
  simp only [runTrace]
  split at h
  · rename_i heq
    rw [heq]
    cases h
    rfl
  · cases h

/-- The fuel left and the state before turn `j` of `go` from `s` with fuel `fuel`; `none` once
the run has ended. -/
def stateAt (env : Env) (dispatch : Tgt → ConcM Tgt Unit) (o : Nat → Nat) :
    Nat → State Tgt α → Nat → Option (Nat × State Tgt α)
  | fuel, s, 0 => some (fuel, s)
  | 0, _, _ + 1 => none
  | fuel + 1, s, j + 1 =>
    match next env dispatch o fuel s with
    | .inl (_, s') => stateAt env dispatch o fuel s' j
    | .inr _ => none

theorem stateAt_fuel {env : Env} {dispatch : Tgt → ConcM Tgt Unit} {o : Nat → Nat} :
    ∀ {fuel : Nat} {s : State Tgt α} {j f : Nat} {s' : State Tgt α},
      stateAt env dispatch o fuel s j = some (f, s') → f + j = fuel
  | fuel, s, 0, f, s', h => by simp [stateAt] at h; omega
  | 0, s, j + 1, f, s', h => by simp [stateAt] at h
  | fuel + 1, s, j + 1, f, s', h => by
    simp only [stateAt] at h
    split at h
    · have := stateAt_fuel h; omega
    · cases h

/-- The state before turn `j` of the run of `main` from `m0` with fuel `F`, when that turn
happens (fuel is left). -/
def turnState (env : Env) (dispatch : Tgt → ConcM Tgt Unit) (o : Nat → Nat)
    (main : ConcM Tgt α) (m0 : Mem) (F j : Nat) : Option (State Tgt α) :=
  match (start main m0 F).bind (fun s => stateAt env dispatch o F s j) with
  | some (_ + 1, s) => some s
  | _ => none

/-- A turn of the run with fuel `F` is one of its first `F`. -/
theorem turnState_lt {env : Env} {dispatch : Tgt → ConcM Tgt Unit} {o : Nat → Nat}
    {main : ConcM Tgt α} {m0 : Mem} {F j : Nat} {s : State Tgt α}
    (h : turnState env dispatch o main m0 F j = some s) : j < F := by
  simp only [turnState] at h
  split at h
  · rename_i f s₁ heq
    cases hs : start main m0 F with
    | none => rw [hs] at heq; cases heq
    | some s0 =>
      rw [hs] at heq
      have := stateAt_fuel heq
      omega
  · cases h

/-- The thread that the oracle picks in `s` (`go`'s `ready[o step % ready.size]`); `none` when
no thread can go on. -/
def State.pick (s : State Tgt α) (o : Nat → Nat) : Option ThreadId :=
  s.ready[o s.step % s.ready.size]?

/-! ## Weak fairness -/

/-- **SCH-01, weak fairness of the scheduler.** For every thread `t` and turn `i` there is a turn
`J` such that in the run with any fuel, if `t` is ready at every turn from `i` to `J`, it is
picked at one of them. One window serves every fuel (see the module doc). -/
def WeakFair (env : Env) (dispatch : Tgt → ConcM Tgt Unit) (main : ConcM Tgt α) (m0 : Mem)
    (o : Nat → Nat) : Prop :=
  ∀ t i, ∃ J, ∀ F,
    (∀ j, i ≤ j → j ≤ J → ∃ s, turnState env dispatch o main m0 F j = some s ∧ t ∈ s.ready) →
    ∃ j, i ≤ j ∧ j ≤ J ∧ ∃ s, turnState env dispatch o main m0 F j = some s ∧ s.pick o = some t

/-- A window per fuel (`∀ F, ∃ J`) is no premise: every oracle has one, because nothing is ready
after the last turn of a finite run. -/
theorem perFuel_vacuous (env : Env) (dispatch : Tgt → ConcM Tgt Unit) (main : ConcM Tgt α)
    (m0 : Mem) (o : Nat → Nat) :
    ∀ F t i, ∃ J,
      (∀ j, i ≤ j → j ≤ J → ∃ s, turnState env dispatch o main m0 F j = some s ∧ t ∈ s.ready) →
      ∃ j, i ≤ j ∧ j ≤ J ∧ ∃ s, turnState env dispatch o main m0 F j = some s ∧
        s.pick o = some t := by
  intro F t i
  refine ⟨i + F, fun h => ?_⟩
  obtain ⟨s, hs, -⟩ := h (i + F) (by omega) (Nat.le_refl _)
  have := turnState_lt hs
  omega

/-! ## Two threads that spin -/

/-- A thread that yields forever. -/
def spin : (n : Nat) → Mem → CoN Unit (Unit × Mem) n
  | 0, _ => .leaf none
  | n + 1, m => .sync .yield m fun _ m' => spin n m'

/-- `main` spawns a thread that runs `spin`, then spins itself. -/
def spinMain : (n : Nat) → Mem → CoN Unit (Unit × Mem) n
  | 0, _ => .leaf none
  | n + 1, m => .sync (.spawn ()) m fun _ m' => spin n m'

/-- The environment and dispatcher of the spinning program. -/
abbrev spinEnv : Env := ⟨.any, .available⟩

abbrev spinDispatch : Unit → ConcM Unit Unit := fun _ => spin

/-- Both threads wait at a yield. -/
def spinState (a b : Nat) (M : Mem) (st : Nat) (tr : Array Nat) : State Unit Unit :=
  { main := .paused ⟨a, .yield, fun _ m => spin a m⟩,
    kids := #[.paused ⟨b, .yield, fun _ m => spin b m⟩], mem := M, step := st, trace := tr }

theorem spinState_ready (a b : Nat) (M : Mem) (st : Nat) (tr : Array Nat) :
    (spinState a b M st tr).ready = #[0, 1] := rfl

theorem spinState_pick (a b : Nat) (M : Mem) (st : Nat) (tr : Array Nat) (o : Nat → Nat) :
    (spinState a b M st tr).pick o = some (o st % 2) := by
  show (#[0, 1] : Array ThreadId)[o st % 2]? = some (o st % 2)
  rcases Nat.mod_two_eq_zero_or_one (o st) with h | h <;> rw [h] <;> rfl

/-- A turn from `spinState` with fuel left after it: the picked thread yields and waits again. -/
theorem next_spin (o : Nat → Nat) (g a b : Nat) (M : Mem) (st : Nat) (tr : Array Nat)
    (ha : g ≤ a) (hb : g ≤ b) (hg : 1 ≤ g) :
    ∃ a' b' M', g ≤ a' + 1 ∧ g ≤ b' + 1 ∧
      next spinEnv spinDispatch o g (spinState a b M st tr) =
        .inl (o st % 2, spinState a' b' M' (st + 1) (tr.push 2)) := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one (o st) with h | h
  · exact ⟨a, b + 1, { M with current := 0 }, by omega, by omega, by
      simp [next, spinState, State.ready, State.choose, canGo, turnTrace, settle, spin, h]⟩
  · exact ⟨a + 1, b, { M with current := 1 }, by omega, by omega, by
      simp [next, spinState, State.ready, State.choose, canGo, turnTrace, settle, spin, h]⟩

theorem stateAt_spin (o : Nat → Nat) :
    ∀ j g a b M st tr, j < g → g ≤ a + 1 → g ≤ b + 1 →
      ∃ a' b' M' tr', stateAt spinEnv spinDispatch o g (spinState a b M st tr) j =
        some (g - j, spinState a' b' M' (st + j) tr') := by
  intro j
  induction j with
  | zero => intro g a b M st tr _ _ _; exact ⟨a, b, M, tr, by simp [stateAt]⟩
  | succ j ih =>
    intro g a b M st tr hj ha hb
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    obtain ⟨a', b', M', ha', hb', hn⟩ := next_spin o g a b M st tr (by omega) (by omega) (by omega)
    obtain ⟨a'', b'', M'', tr'', h⟩ := ih g a' b' M' (st + 1) (tr.push 2) (by omega) ha' hb'
    refine ⟨a'', b'', M'', tr'', ?_⟩
    simp only [stateAt, hn]
    rw [h, show g + 1 - (j + 1) = g - j by omega, show st + (j + 1) = st + 1 + j by omega]

/-- A run that is at `s₁` after its first turn is at `s₁`'s turn `k` at its turn `k + 1`. -/
theorem stateAt_succ {env : Env} {dispatch : Tgt → ConcM Tgt Unit} {o : Nat → Nat}
    {fuel f : Nat} {s s₁ : State Tgt α}
    (h : stateAt env dispatch o fuel s 1 = some (f, s₁)) (k : Nat) :
    stateAt env dispatch o fuel s (k + 1) = stateAt env dispatch o f s₁ k := by
  cases fuel with
  | zero => simp [stateAt] at h
  | succ fuel =>
    simp only [stateAt] at h ⊢
    cases hn : next env dispatch o fuel s with
    | inl p =>
      obtain ⟨t, s'⟩ := p
      rw [hn] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | inr r => rw [hn] at h; cases h

/-- The state before the first turn: `main` waits at its spawn. -/
theorem start_spin (n : Nat) :
    start (spinMain : ConcM Unit Unit) {} (n + 1) =
      some { main := .paused ⟨n, .spawn (), fun _ m' => spin n m'⟩, kids := #[],
             mem := { ({} : Mem) with current := 0 }, step := 0, trace := #[] } := rfl

/-- After the first turn both threads spin. -/
theorem stateAt_one (o : Nat → Nat) (n : Nat) :
    ∃ M tr, stateAt spinEnv spinDispatch o (n + 2)
      { main := .paused ⟨n + 1, .spawn (), fun _ m' => spin (n + 1) m'⟩, kids := #[],
        mem := { ({} : Mem) with current := 0 }, step := 0, trace := #[] } 1 =
      some (n + 1, spinState n (n + 1) M 1 tr) := by
  refine ⟨{ ({} : Mem) with
      current := 0
      clocks := ((({} : Mem).clocks.set! 0 (VClock.bump ((({} : Mem).clocks)[0]!) 0)).push
        (VClock.bump ((({} : Mem).clocks)[0]!) 0))
      threads := ({} : Mem).threads.push { spawner := 0, joined := false, gated := false } },
    #[1], ?_⟩
  have hr : State.ready (α := Unit)
      { main := .paused ⟨n + 1, .spawn (), fun _ m' => spin (n + 1) m'⟩, kids := #[],
        mem := { ({} : Mem) with current := 0 }, step := 0, trace := #[] } = #[0] := rfl
  simp only [stateAt, next, hr]
  simp [State.choose, turnTrace, State.spawnOutcome, State.onMem, Thread.fork, Thread.forkWith,
    settle, spin, spinState, Nat.mod_one]
  all_goals rfl

/-- Every turn `j` with `1 ≤ j < F` of the run with fuel `F` starts in `spinState` with step `j`. -/
theorem turnState_spin (o : Nat → Nat) {F j : Nat} (hj : 1 ≤ j) (hF : j < F) :
    ∃ a b M tr, turnState spinEnv spinDispatch o (spinMain : ConcM Unit Unit) {} F j =
      some (spinState a b M j tr) := by
  obtain ⟨n, rfl⟩ : ∃ n, F = n + 2 := ⟨F - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨M, tr, h1⟩ := stateAt_one o n
  obtain ⟨a, b, M', tr', h⟩ := stateAt_spin o k (n + 1) n (n + 1) M 1 tr (by omega) (by omega) (by omega)
  refine ⟨a, b, M', tr', ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, n + 1 - k = d + 1 := ⟨n - k, by omega⟩
  simp only [turnState, start_spin, Option.bind_some, stateAt_succ h1 k, h, hd,
    Nat.add_comm 1 k]

theorem turnState_spin_zero (o : Nat → Nat) (n : Nat) :
    ∃ s, turnState spinEnv spinDispatch o (spinMain : ConcM Unit Unit) {} (n + 1) 0 = some s ∧
      s.ready = #[0] ∧ s.pick o = some 0 :=
  ⟨{ main := .paused ⟨n, .spawn (), fun _ m' => spin n m'⟩, kids := #[],
     mem := { ({} : Mem) with current := 0 }, step := 0, trace := #[] }, rfl, rfl, by
    show (#[0] : Array ThreadId)[o 0 % 1]? = some 0
    rw [Nat.mod_one]; rfl⟩

/-! ## `Cooperative` (THR-09) and `WeakFair` are independent -/

/-- The oracle that always takes option 0: `Cooperative` (THR-09) with `N = 0`. Under it `main`,
the lowest ready thread, runs every turn and the spawned thread, ready at every turn from
turn 1 on, is never picked. -/
theorem zero_not_weakFair : ¬ WeakFair spinEnv spinDispatch (spinMain : ConcM Unit Unit) {} (fun _ => 0) := by
  intro h
  obtain ⟨J, hJ⟩ := h 1 1
  have hready : ∀ j, 1 ≤ j → j ≤ J → ∃ s, turnState spinEnv spinDispatch (fun _ => 0)
      (spinMain : ConcM Unit Unit) {} (J + 1) j = some s ∧ 1 ∈ s.ready := by
    intro j h1 hjJ
    obtain ⟨a, b, M, tr, hs⟩ := turnState_spin (fun _ => 0) h1 (by omega : j < J + 1)
    exact ⟨_, hs, by rw [spinState_ready]; simp⟩
  obtain ⟨j, h1, hjJ, s, hs, hp⟩ := hJ (J + 1) hready
  obtain ⟨a, b, M, tr, hs'⟩ := turnState_spin (fun _ => 0) h1 (by omega : j < J + 1)
  rw [hs] at hs'
  cases hs'
  rw [spinState_pick] at hp
  cases hp

/-- The round-robin oracle: its index alternates the two threads. -/
def roundRobin : Nat → Nat := fun j => j

theorem roundRobin_not_cooperative : ¬ ∃ N, ∀ j, N ≤ j → roundRobin j = 0 := by
  rintro ⟨N, hN⟩
  have := hN (N + 1) (by omega)
  simp [roundRobin] at this

/-- Round robin is weakly fair for the spinning program: a ready thread is picked within two
turns. -/
theorem roundRobin_weakFair : WeakFair spinEnv spinDispatch (spinMain : ConcM Unit Unit) {} roundRobin := by
  intro t i
  refine ⟨i + 1, fun F h => ?_⟩
  obtain ⟨s₁, hs₁, -⟩ := h (i + 1) (by omega) (Nat.le_refl _)
  have hF := turnState_lt hs₁
  cases i with
  | zero =>
    obtain ⟨n, rfl⟩ : ∃ n, F = n + 1 := ⟨F - 1, by omega⟩
    obtain ⟨s, hs, hr, hp⟩ := turnState_spin_zero roundRobin n
    obtain ⟨s', hs', ht⟩ := h 0 (Nat.le_refl _) (by omega)
    rw [hs] at hs'
    cases hs'
    rw [hr] at ht
    have : t = 0 := by simpa using ht
    subst this
    exact ⟨0, Nat.le_refl _, by omega, s, hs, hp⟩
  | succ i =>
    obtain ⟨s, hs, ht⟩ := h (i + 1) (Nat.le_refl _) (by omega)
    obtain ⟨a, b, M, tr, hs'⟩ := turnState_spin roundRobin (F := F) (j := i + 1) (by omega) (by omega)
    obtain ⟨a₂, b₂, M₂, tr₂, hs₂⟩ := turnState_spin roundRobin (j := i + 2) (by omega) hF
    rw [hs] at hs'
    cases hs'
    rw [spinState_ready] at ht
    have ht2 : t = 0 ∨ t = 1 := by simp at ht; omega
    rcases Nat.mod_two_eq_zero_or_one (i + 1) with hm | hm
    · rcases ht2 with rfl | rfl
      · exact ⟨i + 1, Nat.le_refl _, by omega, _, hs, by rw [spinState_pick]; simp [roundRobin, hm]⟩
      · exact ⟨i + 2, by omega, Nat.le_refl _, _, hs₂, by
          rw [spinState_pick]; simp [roundRobin]; omega⟩
    · rcases ht2 with rfl | rfl
      · exact ⟨i + 2, by omega, Nat.le_refl _, _, hs₂, by
          rw [spinState_pick]; simp [roundRobin]; omega⟩
      · exact ⟨i + 1, Nat.le_refl _, by omega, _, hs, by rw [spinState_pick]; simp [roundRobin, hm]⟩

/-- Fairness within every fuel-`F` prefix excludes round robin, although it is weakly fair: in
the run with fuel `3`, thread 1 is ready at the last turn (turn 2) and not picked there. -/
theorem prefix_excludes_roundRobin :
    ¬ ∀ F t i, (∃ s, turnState spinEnv spinDispatch roundRobin (spinMain : ConcM Unit Unit) {} F i = some s) →
      (∀ j, i ≤ j → ∀ s, turnState spinEnv spinDispatch roundRobin (spinMain : ConcM Unit Unit) {} F j = some s →
        t ∈ s.ready) →
      ∃ j, i ≤ j ∧ ∃ s, turnState spinEnv spinDispatch roundRobin (spinMain : ConcM Unit Unit) {} F j = some s ∧
        s.pick roundRobin = some t := by
  intro h
  obtain ⟨a, b, M, tr, h2⟩ := turnState_spin roundRobin (F := 3) (j := 2) (by omega) (by omega)
  obtain ⟨j, hj, s, hs, hp⟩ := h 3 1 2 ⟨_, h2⟩ (fun j hj s hs => by
    have := turnState_lt hs
    obtain rfl : j = 2 := by omega
    rw [h2] at hs; cases hs; rw [spinState_ready]; simp)
  have := turnState_lt hs
  obtain rfl : j = 2 := by omega
  rw [h2] at hs
  cases hs
  rw [spinState_pick] at hp
  simp [roundRobin] at hp

end Sched
end Zig
