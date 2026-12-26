import ZigLean.Conc.Sched
import ZigLean.Conc.Call

/-!
# Proofs over all schedules

A spec of a concurrent function holds for every schedule: for every oracle `o` and every `fuel`,
if `Sched.run env dispatch fuel o main m0` gives a result, the result satisfies the spec
(`Conc.run_sound`). This file is the program logic for such a spec: rely–guarantee with a global
invariant and ghost values.

- **Protocol** (`Proto`). Each thread has a ghost value (`γ`), a value that only the proof sees:
  what the thread did so far (for example, how many increments). The invariant `inv G m` is on
  the ghost values `G` of all threads and the memory; it holds at every stop of every thread. A
  new thread with the target `tgt` starts with a ghost value `g` with `init tgt g`, which its
  spawner picks (so it can give the new thread a part of what it owns); `fin g` holds of the
  ghost value of a thread that has ended.
- **One thread** (`Safe`). A thread's run is a tree (`CoN`). At each stop the thread picks its
  new ghost value and shows the invariant. When it goes on, it knows only the invariant, its
  own ghost value and that it exists (`t < m.threads.size`: the scheduler resumes only a thread
  it has): the other threads can have done anything that keeps the invariant (the rely),
  and each thread keeps it (the guarantee). A thread does not change the ghost value of another
  thread, and a run between two stops keeps the number of threads.
- **Join.** A `join` of thread `u` goes on only after `u` ended, so the thread learns `fin (G u)`.
- **Two results** (`run_spec`). Every `ok` result of a run satisfies `main`'s post
  (`run_sound`), and an error is one at which the native program stops (`run_native`,
  `Error.nativeStops`: a panic, illegal behaviour, a trap, a deadlock, a stack overflow): a
  partial proof must still show that no run ends in `.unspecified` or `.unsupportedTimer`, after
  which the native program goes on (audit soundness-2026-10-14 S4). In strict mode (`Proto.strict`) no
  run gives an error (`run_safe`): no error leaf, every join is of a thread of a higher rank
  (`Proto.rank`, by default a later thread) that exists and
  was not joined, and a thread that sleeps at a futex is not the last one (`Live`). So there is
  no deadlock (`ready_ne`). No result (out of fuel) is still allowed.
- **Futex.** The futex queue is in the memory (`Mem.waiters`, `Mem.woken`), so the invariant can
  name it. A wait that sleeps keeps the invariant with the thread's ghost value; the thread goes
  on when a wake woke it. A wait that would sleep may instead return spuriously
  (`Sched.spuriousWake`), so its continuation must also hold from the memory before the wait.

- **Turn cost** (`Proto.cost`, opt-in). `some cr` is a number that the ghost values of all threads
  determine. Each turn makes it smaller, or is excused while another thread is due (`Proto.due`,
  `Proto.Charged`). In strict mode a run may then have no result only when its depth ran out
  (`Proto.Partial`). `ZigLean/Conc/Returns.lean` concludes termination: under every weakly fair
  schedule (`Proto.returnsFair`), or, with no due thread, within `cr` turns under every schedule
  (`Proto.returnsWithin`). With `none` (the default) `Safe` is the partial-correctness one
  (`Safe.sync_none`); the rules below take `P.cost = none` by `rfl` for a concrete protocol.

The rules for generated code are on `WP` (the weakest precondition of a `ConcM` run): `pure`,
`bind`, a step in `MemM` (`WP.liftMem`), a sync op (`WP.sync`), and a loop (`WP.loop`). The post
gets the depth that is left: a loop repeat that passes a sync op has a smaller depth, so a loop
with no measure (a spin-wait) is proved by induction on the depth.
-/

namespace Zig
namespace Conc

/-- The protocol of a proof over all schedules (see the module doc). -/
structure Proto (Tgt γ : Type) where
  /-- Holds at every stop of every thread, of the ghost values and the memory. -/
  inv : (ThreadId → γ) → Mem → Prop
  /-- The ghost values that a new thread with the target `tgt` can start with; the spawner picks
  one. None: the proof does not allow a spawn of `tgt`. -/
  init : Tgt → γ → Prop
  /-- Holds of the ghost value of a thread that has ended. -/
  fin : γ → Prop
  /-- `true`: no run gives an error (`run_safe`): no error leaf, every join is of a higher-rank thread
  that has not been joined, and a futex wait keeps `Live` (so no deadlock). `false`: partial
  correctness (`run_sound`). -/
  strict : Bool := false
  /-- Holds of the ghost value of a thread that waits at a join (strict mode). `Live` uses it. -/
  joins : γ → Prop := fun _ => True
  /-- The join order (strict mode): a thread joins only a thread of a higher rank, so a chain of
  joins ends (`ready_ne`). The default is the thread id: a thread joins a later thread. The holder of
  a handle that moved may be a later thread than its target (C07); its proof picks a rank, over the
  ghost state, in which every join goes up. -/
  rank : (ThreadId → γ) → Mem → ThreadId → Nat := fun _ _ t => t
  /-- The proof covers failed thread assignments (`SpawnPolicy.fallible` environments): a `spawn`
  may return any error. `false`: it holds for `available` environments only (`run_sound`). -/
  spawnFails : Bool := false
  /-- **Turn cost** (`docs/sep-threads.md` §Termination): `some cr` reads the turn cost `cr N G` of
  a program of `N` threads with the ghost values `G`; each turn pays or is excused
  (`Proto.Charged`). One thread can pay for another, as an unlock does for the thread that it
  wakes. `none`: no charge (`Safe` is exactly the partial-correctness one, `Safe.sync_none`). -/
  cost : Option (Nat → (ThreadId → γ) → Nat) := none
  /-- **The threads that must act** (`docs/research/C13.md` §Wait tokens): with a turn cost, a turn
  may stay unpaid only while another thread `u` is due (`due G u`): `u` can go on, and its next
  turn that leaves its stop pays (`Proto.Charged`). Default: no thread, so every turn pays. -/
  due : (ThreadId → γ) → ThreadId → Prop := fun _ _ => False

variable {Tgt γ : Type}

/-- The ghost values `G` with `g` for thread `t`. -/
def upd (G : ThreadId → γ) (t : ThreadId) (g : γ) : ThreadId → γ :=
  fun u => if u = t then g else G u

@[simp] theorem upd_self (G : ThreadId → γ) (t : ThreadId) (g : γ) : upd G t g t = g := by
  simp [upd]

theorem upd_ne (G : ThreadId → γ) {t u : ThreadId} (g : γ) (h : u ≠ t) : upd G t g u = G u := by
  simp [upd, h]

/-- `main` (thread 0) and its first child (thread 1): an update of one keeps the other. -/
theorem upd0_1 (G : ThreadId → γ) (g : γ) : upd G 0 g 1 = G 1 := upd_ne _ _ (by decide)
theorem upd1_0 (G : ThreadId → γ) (g : γ) : upd G 1 g 0 = G 0 := upd_ne _ _ (by decide)

/-- The second components of ghost values that are pairs (a lock's part and the rest of a
protocol's ghost value, `FLock.prod`): `upd` of them is `upd` of the second components. -/
theorem upd_snd {β δ : Type} (G : ThreadId → β × δ) (t : ThreadId) (g : β × δ) :
    (fun u => (upd G t g u).2) = upd (fun u => (G u).2) t g.2 := by
  funext u; unfold upd; split <;> rfl

/-- A change of one thread's ghost value that keeps `f` of it keeps `f` of every thread's (the
counts and views over the threads: `tsum_upd`'s other points, a client's parts). -/
theorem upd_map {α : Type} (f : γ → α) (G : ThreadId → γ) (t : ThreadId) {g g' : γ}
    (h : f g' = f g) : (fun u => f (upd G t g' u)) = fun u => f (upd G t g u) := by
  funext u; unfold upd; split
  · exact h
  · rfl

/-- `upd_snd` at a thread. -/
theorem upd_snd_apply {β δ : Type} (G : ThreadId → β × δ) (t u : ThreadId) (g : β × δ) :
    (upd G t g u).2 = upd (fun u => (G u).2) t g.2 u := by
  unfold upd; split <;> rfl

namespace Proto

variable (P : Proto Tgt γ)

/-- Strict mode, the deadlock rule of a futex wait: if thread `t` sleeps at a futex, then not
every thread has ended (`fin`), sleeps at a futex, or waits at a join or at the release of a
deferred task (`joins`; `SyncOp.gate`). -/
def Live (t : ThreadId) (G : ThreadId → γ) (m : Mem) : Prop :=
  m.waiters.any (·.1 == t) = true →
    (∀ u < m.threads.size, P.fin (G u) ∨ m.waiters.any (·.1 == u) = true ∨ P.joins (G u)) → False

/-- Thread `t` goes on at `op`, with the ghost values `G` and the memory `m` at that time: `K`
holds of each response and the memory after the scheduler's part of the op
(`Sched.turn`). A futex wait begins with the thread not in the queue; one that sleeps keeps the
invariant, and `K` also holds of a spurious return in its place (`Sched.spuriousWake`): the
memory before the wait. A wait that throws throws an error at which the native program stops
(`Error.nativeStops`): the compare of the futex word is not `.unspecified`. In strict mode a join
handle is valid already while its target runs, because the scheduler rejects invalid handles
without waiting for `fin`. -/
def Step (t : ThreadId) (op : SyncOp Tgt) (G : ThreadId → γ) (m : Mem)
    (K : op.Resp → (ThreadId → γ) → Mem → Prop) : Prop :=
  match op, K with
  | .yield, K => K () G { m with current := t }
  | .choose n, K => ∀ c, (c < n ∨ n = 0 ∧ c = 0) → K c G { m with current := t }
  | .pick count, K => ∀ c, (c < count { m with current := t } ∨
      count { m with current := t } = 0 ∧ c = 0) → K c G { m with current := t }
  | .spawn tgt, K => (P.spawnFails = true → ∀ e, K (.error e) G { m with current := t }) ∧
      ∃ g, P.init tgt g ∧ ∀ child m',
      (Thread.fork.run { m with current := t }).run = some (.ok (child, m')) →
      K (.ok child) (upd G child g) m'
  | .asyncChoice, K => ∀ c : Nat, c < 3 → K c G { m with current := t }
  | .spawnGated tgt, K => ∃ g, P.init tgt g ∧ (P.strict = true → P.joins g) ∧ ∀ child m',
      (Thread.forkGated.run { m with current := t }).run = some (.ok (child, m')) →
      K child (upd G child g) m'
  | .gate, K => (P.strict = true → 0 < t ∧ P.joins (G t)) ∧ K () G { m with current := t }
  | .join tid, K => (P.strict = true → P.rank G m t < P.rank G m tid ∧ tid < m.threads.size ∧ P.joins (G t) ∧
      Thread.joinValid m t tid = true) ∧
      (P.fin (G tid) →
      (P.strict = true → ∃ m', ((Thread.join tid).run { m with current := t }).run =
        some (.ok ((), m'))) ∧ ∀ m',
      ((Thread.join tid).run { m with current := t }).run = some (.ok ((), m')) → K () G m')
  | .wait p e sh, K => (P.strict = true → P.Live t G m) ∧ (m.waiters.any (·.1 == t) = false →
      (P.strict = true → ∃ b m',
        ((Thread.futexWait p e sh).run { m with current := t }).run = some (.ok (b, m'))) ∧
      (∀ e', ((Thread.futexWait p e sh).run { m with current := t }).run = some (.error e') →
        e'.nativeStops) ∧
      ∀ b m', ((Thread.futexWait p e sh).run { m with current := t }).run = some (.ok (b, m')) →
        if b then P.inv G m' ∧ K () G { m with current := t } else K () G m')
  | .wake p n, K => ∀ cs m',
      ((Thread.futexWakePtr p n cs).run { m with current := t }).run = some (.ok ((), m')) → K () G m'
  | .unfairWait p, K => (P.strict = true → P.Live t G m) ∧ (m.waiters.any (·.1 == t) = false →
      (P.strict = true → ∃ b m',
        ((Thread.unfairWait p).run { m with current := t }).run = some (.ok (b, m'))) ∧
      (∀ e', ((Thread.unfairWait p).run { m with current := t }).run = some (.error e') →
        e'.nativeStops) ∧
      ∀ b m', ((Thread.unfairWait p).run { m with current := t }).run = some (.ok (b, m')) →
        if b then P.inv G m' ∧ K () G { m with current := t } else K () G m')

/-- Thread `u` has not ended and is due (`Proto.due`). -/
def Due (G : ThreadId → γ) (u : ThreadId) : Prop := P.due G u ∧ ¬ P.fin (G u)

/-- The reservation `k` of a stop at a spawn of `tgt` with the ghost value `g`: whatever the other
threads do before the turn that spawns, the new thread adds at most `k` to the turn cost, it has
not ended, and every due thread stays due. -/
def Reserves (cr : Nat → (ThreadId → γ) → Nat) (t : ThreadId) (tgt : Tgt) (g : γ) (k : Nat) : Prop :=
  ∀ g₀, P.init tgt g₀ → ¬ P.fin g₀ ∧ ∀ G m, G t = g → P.inv G m →
    cr (m.threads.size + 1) (upd G m.threads.size g₀) ≤ cr m.threads.size G + k ∧
    ∀ u < m.threads.size, P.Due G u → P.Due (upd G m.threads.size g₀) u

/-- Thread `t`, resumed at the futex wait `op` with the memory `m`, falls asleep: `m'` is the memory
after it. -/
def Sleeps (t : ThreadId) (op : SyncOp Tgt) (m m' : Mem) : Prop :=
  match op with
  | .wait p e sh => ((Thread.futexWait p e sh).run { m with current := t }).run = some (.ok (true, m'))
  | .unfairWait p => ((Thread.unfairWait p).run { m with current := t }).run = some (.ok (true, m'))
  | _ => False

/-- What a stop of thread `t` at `op` with the ghost value `g` owes while it waits there, whatever
the other threads do. A due thread can go on: it waits at a join only of an ended thread and it
does not sleep. A turn in which a thread falls asleep at a futex pays nothing, so some thread is due
then; a thread that sleeps takes no turn, so nobody need be due for it later. `k`: the reservation
at a spawn. -/
def StopOk (cr : Nat → (ThreadId → γ) → Nat) (t : ThreadId) (op : SyncOp Tgt) (g : γ) (k : Nat) :
    Prop :=
  ¬ P.fin g ∧ match op with
    | .spawn tgt => P.Reserves cr t tgt g k
    | .spawnGated tgt => P.Reserves cr t tgt g k ∧ ∀ g₀, P.init tgt g₀ → ∀ u G m, G u = g₀ →
        P.inv G m → m.isGated u = true → ¬ P.Due G u
    | .gate => ∀ G m, G t = g → P.inv G m → m.isGated t = true → ¬ P.Due G t
    | .join tid => ∀ G m, G t = g → P.inv G m → P.Due G t → P.fin (G tid)
    | .wait .. | .unfairWait _ =>
        (∀ G m, G t = g → P.inv G m → m.waiters.any (·.1 == t) = true → ¬ P.Due G t) ∧
        ∀ G m m', G t = g → P.inv G m → P.inv G m' → Sleeps t op m m' →
          m'.waiters.any (·.1 == t) = true → ∃ u < m'.threads.size, P.Due G u
    | _ => True

/-- A turn of thread `t` may stay unpaid: `t` was not due, no due thread stops being due, and some
thread is due after it. -/
def Excused (t : ThreadId) (N : Nat) (G G' : ThreadId → γ) : Prop :=
  ¬ P.Due G t ∧ (∀ u < N, P.Due G u → P.Due G' u) ∧ ∃ u < N, P.Due G' u

/-- Thread `t`, resumed with the ghost values `G`, stops at `op` with the ghost value `g`, in a
program of `N` threads (when the protocol counts turns, `Proto.cost`): the turn costs one, or it
is `Excused`; it reserves what a spawn needs, and at least one turn is left. -/
def Charged (t : ThreadId) (op : SyncOp Tgt) (N : Nat) (G : ThreadId → γ) (g : γ) : Prop :=
  ∀ cr, P.cost = some cr → ∃ k, P.StopOk cr t op g k ∧ 1 ≤ cr N (upd G t g) ∧
    (cr N (upd G t g) + k + 1 ≤ cr N G ∨
     cr N (upd G t g) + k ≤ cr N G ∧ P.Excused t N G (upd G t g))

/-- Thread `t` ends its last turn with the ghost value `g`: the turn costs one. -/
def EndCharged (t : ThreadId) (N : Nat) (G : ThreadId → γ) (g : γ) : Prop :=
  ∀ cr, P.cost = some cr → 1 ≤ cr N (upd G t g) ∧ cr N (upd G t g) + 1 ≤ cr N G

/-- The protocol claims no termination: partial correctness (`strict = false`) or no turn cost.
Then a run with no result ("no result": a `MemM` step that does not return, or the depth ran out)
satisfies `Safe`; a protocol that counts turns in strict mode allows "no result" only when the
depth ran out. -/
def Partial : Prop := P.strict = false ∨ P.cost = none

/-- An error a thread's run may end with: `.stackOverflow` (premise STK-01), or, in partial
correctness, an error at which the native program stops (`Error.nativeStops`). Never
`.unspecified` or `.unsupportedTimer`, after which the native program goes on (audit
soundness-2026-10-14 S4). `Safe`'s error leaf is exactly this. -/
def ErrOk (e : Error) : Prop := P.strict = false ∧ e.nativeStops ∨ e = .stackOverflow

variable {P} in
/-- In partial correctness a step whose every error stops the native program (`h`, a fact about
the step's outcomes) meets the error premise of `WP.liftMem`, `WP.liftM` and `WP.callMC`. -/
theorem ErrOk.of_run (hs : P.strict = false) {α : Type} {x : MemM α} {m : Mem}
    (h : ∀ e, (x.run m).run = some (.error e) → e.nativeStops) :
    ∀ e, (x.run m).run = some (.error e) → P.ErrOk e := fun e he => .inl ⟨hs, h e he⟩

/-- A step that returns from `m` throws nothing there (its run is deterministic): for the error
premise of `Step.wait` when a rule shows that the wait returns. -/
theorem noErr_of_ok {α : Type} {x : MemM α} {m : Mem} {φ : Prop}
    (h : ∃ a m', (x.run m).run = some (.ok (a, m'))) {e : Error}
    (he : (x.run m).run = some (.error e)) : φ := by
  obtain ⟨a, m', h⟩ := h; rw [h] at he; cases he

variable {P} in
/-- `.illegal` is allowed in partial correctness. -/
theorem ErrOk.illegal (hs : P.strict = false) : P.ErrOk .illegal := .inl ⟨hs, rfl⟩

variable {P} in
theorem Charged.of_none {t : ThreadId} {op : SyncOp Tgt} {N : Nat} {G : ThreadId → γ} {g : γ}
    (h : P.cost = none) : P.Charged t op N G g := fun _ hc => by rw [h] at hc; cases hc

variable {P} in
/-- **A stop without a turn cost is a charged one**: the premise of a rule for a protocol with
`cost = none` gives the premise of its general form (`WP.syncC`, `WP.pickC_charged`, …). -/
theorem Charged.free {t : ThreadId} {op : SyncOp Tgt} {N n : Nat} {G : ThreadId → γ} {I : γ → Prop}
    {R : Nat → γ → Prop} (hcost : P.cost = none) (h : ∀ k, n = k + 1 → ∃ g, I g ∧ R k g) :
    ∀ k, n = k + 1 → ∃ g, I g ∧ P.Charged t op N G g ∧ R k g :=
  fun k hk => let ⟨g, hi, hr⟩ := h k hk; ⟨g, hi, .of_none hcost, hr⟩

theorem Step.mono {t : ThreadId} {op : SyncOp Tgt} {G : ThreadId → γ} {m : Mem}
    {K K' : op.Resp → (ThreadId → γ) → Mem → Prop} (h : ∀ r G m, K r G m → K' r G m)
    (hs : P.Step t op G m K) : P.Step t op G m K' := by
  cases op with
  | yield => exact h _ _ _ hs
  | wake => exact fun cs m' hr => h _ _ _ (hs cs m' hr)
  | wait | unfairWait =>
    refine ⟨hs.1, fun hq => ⟨(hs.2 hq).1, (hs.2 hq).2.1, fun b m' hr => ?_⟩⟩
    have := (hs.2 hq).2.2 b m' hr
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at this ⊢
    · exact h _ _ _ this
    · exact ⟨this.1, h _ _ _ this.2⟩
  | choose | pick => exact fun c hc => h _ _ _ (hs c hc)
  | spawn tgt =>
    obtain ⟨hf, g, hg, hk⟩ := hs
    exact ⟨fun hp e => h _ _ _ (hf hp e), g, hg, fun c m' hr => h _ _ _ (hk c m' hr)⟩
  | asyncChoice => exact fun c hc => h _ _ _ (hs c hc)
  | spawnGated tgt =>
    obtain ⟨g, hg, hj, hk⟩ := hs
    exact ⟨g, hg, hj, fun c m' hr => h _ _ _ (hk c m' hr)⟩
  | gate => exact ⟨hs.1, h _ _ _ hs.2⟩
  | join tid => exact ⟨hs.1, fun hf => ⟨(hs.2 hf).1, fun m' hr => h _ _ _ ((hs.2 hf).2 m' hr)⟩⟩

/-- Thread `t`'s run `x`, which began with `N` threads and the ghost values `G`, keeps the
protocol, and each result `b` at the memory `m` and the depth `d` that is left satisfies
`Q b G m d`. At a stop the thread goes on only as a thread that exists: the scheduler resumes
only a thread of `m₁.threads` (the threads never shrink), so the resumption also knows
`t < m₁.threads.size` (`go_spec` discharges it from `SInv.size`). -/
def Safe {β : Type} (t : ThreadId) (Q : β → (ThreadId → γ) → Mem → Nat → Prop) :
    {n : Nat} → Nat → (ThreadId → γ) → CoN Tgt (β × Mem) n → Prop
  | n, _, _, .leaf none => P.Partial ∨ n = 0
  | _, _, _, .leaf (some (.error e)) => P.strict = false ∧ e.nativeStops ∨ e = .stackOverflow
  | n, N, G, .leaf (some (.ok (b, m))) => m.threads.size = N ∧ Q b G m n
  | _, N, G, .sync op m k => m.threads.size = N ∧ ∃ g, P.inv (upd G t g) m ∧ P.Charged t op N G g ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → t < m₁.threads.size →
        P.Step t op G₁ m₁ fun r G₂ m₂ => Safe t Q m₂.threads.size G₂ (k r m₂)

variable {P}

theorem Safe.mono {β : Type} {t : ThreadId} {Q Q' : β → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ b G m d, Q b G m d → Q' b G m d) {n N G} (x : CoN Tgt (β × Mem) n) :
    P.Safe t Q N G x → P.Safe t Q' N G x := by
  induction x generalizing N G with
  | leaf r =>
    rcases r with _ | _ | ⟨b, m⟩ <;> simp only [Safe] <;> try exact id
    exact fun ⟨hN, hq⟩ => ⟨hN, h _ _ _ _ hq⟩
  | sync op m k ih =>
    simp only [Safe]
    exact fun ⟨hN, g, hi, hch, hk⟩ => ⟨hN, g, hi, hch, fun G₁ m₁ hg hi₁ ht =>
      Step.mono P (fun r G₂ m₂ hs => ih r m₂ hs) (hk G₁ m₁ hg hi₁ ht)⟩

/-- **Without a turn cost `Safe` is the partial-correctness one**: at a stop the thread shows
the invariant with its new ghost value, and nothing more. -/
theorem Safe.sync_none {β : Type} {t : ThreadId} {Q : β → (ThreadId → γ) → Mem → Nat → Prop}
    (hc : P.cost = none) {n N G} {op : SyncOp Tgt} {m : Mem}
    {k : op.Resp → Mem → CoN Tgt (β × Mem) n} :
    P.Safe t Q N G (.sync op m k) ↔ m.threads.size = N ∧ ∃ g, P.inv (upd G t g) m ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → t < m₁.threads.size →
        P.Step t op G₁ m₁ fun r G₂ m₂ => P.Safe t Q m₂.threads.size G₂ (k r m₂) := by
  simp only [Safe]
  exact ⟨fun ⟨hN, g, hi, _, hk⟩ => ⟨hN, g, hi, hk⟩,
    fun ⟨hN, g, hi, hk⟩ => ⟨hN, g, hi, Charged.of_none hc, hk⟩⟩

/-- Sequencing: the rest `f` of a result runs with the depth that is left. -/
theorem Safe.bind {α β : Type} {t : ThreadId} {Q : β → (ThreadId → γ) → Mem → Nat → Prop}
    {f : α → (k : Nat) → Mem → CoN Tgt (β × Mem) k} {n N G} (x : CoN Tgt (α × Mem) n) :
    P.Safe t (fun a G m d => P.Safe t Q m.threads.size G (f a d m)) N G x →
    P.Safe t Q N G (x.bind fun (a, m) k => f a k m) := by
  induction x generalizing N G with
  | leaf r =>
    rcases r with _ | _ | ⟨a, m⟩ <;> simp only [Safe, CoN.bind] <;> try exact id
    exact fun ⟨hN, hq⟩ => hN ▸ hq
  | sync op m k ih =>
    simp only [Safe, CoN.bind]
    exact fun ⟨hN, g, hi, hch, hk⟩ => ⟨hN, g, hi, hch, fun G₁ m₁ hg hi₁ ht =>
      Step.mono P (fun r G₂ m₂ hs => ih r m₂ hs) (hk G₁ m₁ hg hi₁ ht)⟩

/-! ## The weakest precondition of a run -/

variable (P) in
/-- `x` run by thread `t` from the memory `m` with depth `n` and the ghost values `G` keeps the
protocol, and each result satisfies `Q`. Irreducible: a walk reasons about it only through its
rules (`WP.bind`, `WP.liftMem`, `WP.sync`, ...), and unification never unfolds it into the run of a
generated function; a proof that needs the run says `unfold WP`. -/
@[irreducible] def WP {α : Type} (t : ThreadId) (x : ConcM Tgt α) (Q : α → (ThreadId → γ) → Mem → Nat → Prop)
    (G : ThreadId → γ) (m : Mem) (n : Nat) : Prop :=
  P.Safe t Q m.threads.size G (x n m)

namespace WP

variable {α β : Type} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat}

theorem mono {x : ConcM Tgt α} {Q Q' : α → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ a G m d, Q a G m d → Q' a G m d) (hx : P.WP t x Q G m n) : P.WP t x Q' G m n := by
  unfold WP at *; exact Safe.mono h _ hx

theorem pure' {a : α} {Q : α → (ThreadId → γ) → Mem → Nat → Prop} (h : Q a G m n) :
    P.WP t (pure a : ConcM Tgt α) Q G m n := by
  unfold WP
  show P.Safe t Q m.threads.size G (.leaf (some (.ok (a, m))))
  simp only [Safe, true_and]; exact h

theorem bind {x : ConcM Tgt α} {f : α → ConcM Tgt β} {Q : β → (ThreadId → γ) → Mem → Nat → Prop}
    (h : P.WP t x (fun a G m d => P.WP t (f a) Q G m d) G m n) : P.WP t (x >>= f) Q G m n := by
  unfold WP at *; exact Safe.bind (f := fun a k m => f a k m) (x n m) h

/-- A step in `MemM`: no stop. It keeps the number of threads. It throws only `.stackOverflow`
(premise STK-01) or, in partial correctness, an error at which the native program stops
(`herr`, `Error.nativeStops`). -/
theorem liftMem' {x : MemM α} {Q : α → (ThreadId → γ) → Mem → Nat → Prop}
    (herr : ∀ e, (x.run m).run = some (.error e) →
      P.strict = false ∧ e.nativeStops ∨ e = .stackOverflow)
    (h : ∀ a m', (x.run m).run = some (.ok (a, m')) →
      m'.threads.size = m.threads.size ∧ Q a G m' n)
    (hnone : (x.run m).run = none → P.Partial := by
      intro
      first
        | exact .inl rfl
        | exact .inr rfl
        | assumption
        | exact .inl (by assumption)
        | exact .inr (by assumption)) :
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m n := by
  unfold WP
  show P.Safe t Q m.threads.size G (.leaf (x.run m))
  match hx : (x.run m).run with
  | none =>
    rw [show x.run m = ExceptT.mk none from hx]; simp only [ExceptT.mk, Safe]; exact .inl (hnone hx)
  | some (.error e) =>
    rw [show x.run m = ExceptT.mk (some (.error e)) from hx]; simp only [ExceptT.mk, Safe]
    exact herr e hx
  | some (.ok (a, m')) =>
    rw [show x.run m = ExceptT.mk (some (.ok (a, m'))) from hx]
    simp only [ExceptT.mk, Safe]; exact h a m' hx

/-- A step in `MemM`: no stop. It keeps the number of threads. It throws only errors the
protocol allows (`herr`, `ErrOk`; `liftMem'` with the premise named). -/
theorem liftMem {x : MemM α} {Q : α → (ThreadId → γ) → Mem → Nat → Prop}
    (herr : ∀ e, (x.run m).run = some (.error e) → P.ErrOk e)
    (h : ∀ a m', (x.run m).run = some (.ok (a, m')) →
      m'.threads.size = m.threads.size ∧ Q a G m' n)
    (hnone : (x.run m).run = none → P.Partial := by
      intro
      first
        | exact .inl rfl
        | exact .inr rfl
        | assumption
        | exact .inl (by assumption)
        | exact .inr (by assumption)) :
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m n :=
  liftMem' herr h hnone

/-- A sync op that pays for its turn (`Proto.Charged`; for a protocol that counts turns): the
thread stops with the ghost value `g` and the invariant; `Q` holds of each response when it goes
on, as a thread that exists (`t < m₁.threads.size`). At depth `0` there is no result. -/
theorem syncC {op : SyncOp Tgt} {Q : op.Resp → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧ P.Charged t op m.threads.size G g ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → t < m₁.threads.size →
        P.Step t op G₁ m₁ fun r G₂ m₂ => Q r G₂ m₂ k) :
    P.WP t (ConcM.sync op) Q G m n := by
  unfold WP
  match n, h with
  | 0, _ => simp [ConcM.sync, Safe]
  | k + 1, h =>
    obtain ⟨g, hi, hch, hk⟩ := h k rfl
    simp only [ConcM.sync, Safe, true_and]
    exact ⟨g, hi, hch, fun G₁ m₁ hg hi₁ ht =>
      Step.mono P (fun _ _ _ hq => hq) (hk G₁ m₁ hg hi₁ ht)⟩

/-- A sync op of a protocol that does not count turns (`Proto.cost = none`): the thread stops
with the ghost value `g` and the invariant; `Q` holds of each response when it goes on, as a
thread that exists (`t < m₁.threads.size`). -/
theorem sync {op : SyncOp Tgt} {Q : op.Resp → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      t < m₁.threads.size → P.Step t op G₁ m₁ fun r G₂ m₂ => Q r G₂ m₂ k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (ConcM.sync op) Q G m n :=
  syncC (Charged.free hcost h)

/-- A stop where another thread can run first (`ConcM.yield`). -/
theorem yield_charged {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧ P.Charged t .yield m.threads.size G g ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → Q () G₁ { m₁ with current := t } k) :
    P.WP t (ConcM.yield : ConcM Tgt Unit) Q G m n := by
  refine syncC fun k hk => ?_
  obtain ⟨g, hi, hch, hc⟩ := h k hk
  exact ⟨g, hi, hch, fun G₁ m₁ hg hi₁ _ => hc G₁ m₁ hg hi₁⟩

/-- `WP.yield_charged` without a turn cost. -/
theorem yield {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → Q () G₁ { m₁ with current := t } k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (ConcM.yield : ConcM Tgt Unit) Q G m n :=
  yield_charged (Charged.free hcost h)

/-- `WP.yield_charged` for the lifted stop (`Zig.yieldC`). -/
theorem yieldC_charged {σ : Type} {s : σ} {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧ P.Charged t .yield m.threads.size G g ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → Q ((), s) G₁ { m₁ with current := t } k) :
    P.WP t ((Zig.yieldC : CM Tgt σ Unit).run s) Q G m n := by
  show P.WP t (ConcM.yield >>= fun a => pure (a, s)) Q G m n
  exact bind (yield_charged fun k hk => let ⟨g, hi, hch, hc⟩ := h k hk
    ⟨g, hi, hch, fun G₁ m₁ hg hi₁ => pure' (hc G₁ m₁ hg hi₁)⟩)

/-- `WP.yieldC_charged` without a turn cost. -/
theorem yieldC {σ : Type} {s : σ} {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → Q ((), s) G₁ { m₁ with current := t } k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((Zig.yieldC : CM Tgt σ Unit).run s) Q G m n :=
  yieldC_charged (Charged.free hcost h)

/-- A loop (`Zig.loop`) with the invariant `inv` on the locals, the ghost values, the memory
and the depth. Each repeat passes a sync op (the depth gets smaller) or makes the measure `meas`
smaller. -/
theorem loop {σ ε : Type} (body : CM Tgt σ ε) (again : ε → Bool)
    (inv : σ → (ThreadId → γ) → Mem → Nat → Prop) (meas : σ → Nat)
    (post : ε × σ → (ThreadId → γ) → Mem → Nat → Prop)
    (step : ∀ s G m n, inv s G m n → P.WP t (body.run s) (fun r G' m' d =>
      if again r.1 then inv r.2 G' m' d ∧ (d < n ∨ d = n ∧ meas r.2 < meas s)
      else post r G' m' d) G m n) :
    ∀ s G m n, inv s G m n → P.WP t ((Zig.loop body again).run s) post G m n := by
  intro s G m n
  induction n using Nat.strongRecOn generalizing s G m with
  | _ n ihn =>
  induction hk : meas s using Nat.strongRecOn generalizing s G m with
  | _ k ihk =>
  intro hi
  rw [Zig.loop.eq_1, StateT.run_bind]
  apply WP.bind
  refine WP.mono ?_ (step s G m n hi)
  rintro ⟨e, s'⟩ G' m' d hq
  cases ha : again e
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hq ⊢
    exact WP.pure' hq
  · simp only [ha, ↓reduceIte] at hq ⊢
    obtain ⟨hi', hd | ⟨rfl, hm⟩⟩ := hq
    · exact ihn d hd s' G' m' hi'
    · exact ihk (meas s') (hk ▸ hm) s' G' m' rfl hi'

end WP

/-! ## Soundness: the scheduler keeps the protocol -/

/-- Every handle is consumed by a join: no thread is left, and none was detached (or exited without
a join, `Os.markExited`), so no thread runs after `main`'s end (`MainEnd`). -/
def allConsumed (m : Mem) : Prop := ∀ r ∈ m.threads, (r.joined && !r.released) = true

/-- `allConsumed` reads only the threads (a step that keeps them keeps it). -/
theorem allConsumed_of_threads {m m' : Mem} (h : allConsumed m)
    (hth : m'.threads = m.threads) : allConsumed m' := fun r hr => h r (hth ▸ hr)

variable (P) in
/-- The end of a spawned thread `t`: the invariant with its last ghost value, which satisfies
`fin`. It may leave handles that other threads hold. -/
def QKid (t : ThreadId) : Unit → (ThreadId → γ) → Mem → Nat → Prop :=
  fun _ G m _ => ∃ g, P.inv (upd G t g) m ∧ P.fin g

variable (P) in
/-- The end of a spawned thread of a protocol that counts turns: `QKid`, and the last turn costs
one (`Proto.EndCharged`). -/
def QEnd (t : ThreadId) : Unit → (ThreadId → γ) → Mem → Nat → Prop :=
  fun _ G m _ => ∃ g, P.inv (upd G t g) m ∧ P.fin g ∧ P.EndCharged t m.threads.size G g

theorem QEnd.kid {t : ThreadId} {G : ThreadId → γ} {m : Mem} {d : Nat} (h : P.QEnd t () G m d) :
    P.QKid t () G m d := let ⟨g, hi, hf, _⟩ := h; ⟨g, hi, hf⟩

variable (P) in
/-- Thread `t`, which waits at `p` with the ghost value `g`, keeps the protocol when it goes on
(knowing, as at `Safe`'s stop, that it exists: `t < m₁.threads.size`). -/
def PausedOk {β : Type} (t : ThreadId) (Q : β → (ThreadId → γ) → Mem → Nat → Prop) (g : γ)
    (p : Sched.Paused Tgt β) : Prop :=
  ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → t < m₁.threads.size →
    P.Step t p.op G₁ m₁ fun r G₂ m₂ => P.Safe t Q m₂.threads.size G₂ (p.k r m₂)

variable (P) in
/-- A spawned thread: it waits and keeps the protocol, or it has ended. `K u` is the post of a
spawned thread `u`: `QKid`, or `QEnd` for termination. -/
def KidOk (K : ThreadId → Unit → (ThreadId → γ) → Mem → Nat → Prop) (t : ThreadId) (g : γ) :
    Sched.TS Tgt Unit → Prop
  | .paused p => P.PausedOk t (K t) g p
  | .done => P.fin g

variable {K : ThreadId → Unit → (ThreadId → γ) → Mem → Nat → Prop}

theorem upd_same (G : ThreadId → γ) (t : ThreadId) : upd G t (G t) = G := by
  funext u; by_cases h : u = t <;> simp [upd, h]

theorem upd_upd (G : ThreadId → γ) (t : ThreadId) (a b : γ) : upd (upd G t a) t b = upd G t b := by
  funext u; by_cases h : u = t <;> simp [upd, h]

variable (P) in
/-- What `main`'s end needs: every thread was joined, or the threads that are left keep the
protocol while they run on (`Sched.tail`): the invariant holds with a last ghost value of `main`
that satisfies `fin`, as at a spawned thread's end (`QKid`). In strict mode no handle is left for good
(`Sched.State.leaks`): each is consumed, or a detached thread still runs. -/
def MainEnd (G : ThreadId → γ) (m : Mem) : Prop :=
  allConsumed m ∨ (∃ g, P.inv (upd G 0 g) m ∧ P.fin g) ∧ (P.strict = true →
    (∀ r ∈ m.threads, r.joined = true) ∨
      ∃ (u : Nat) (r : ThreadRec), m.threads[u + 1]? = some r ∧ r.released = true ∧ ¬ P.fin (G (u + 1)))

theorem not_unjoined {m : Mem} (h : ∀ r ∈ m.threads, r.joined = true) : m.unjoined = false := by
  unfold Mem.unjoined; rw [Array.any_eq_false]
  intro i hi; simp [h _ (Array.getElem_mem hi)]

/-- With every thread joined no thread is detached, so nothing runs after `main`'s end. -/
theorem allConsumed.no_detached {α : Type} {s : Sched.State Tgt α} {m : Mem} (h : allConsumed m) :
    s.detachedRuns m = false := by
  unfold Sched.State.detachedRuns; rw [Array.any_eq_false]
  intro i _
  generalize s.kids.zipIdx[i] = x
  obtain ⟨ts, j⟩ := x
  cases ts with
  | paused p =>
    cases hr : m.threads[j + 1]? with
    | none => simp [hr]
    | some r =>
      have := h r (Array.mem_of_getElem? hr)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      simp [hr, this.2]
  | done => simp

/-- In strict mode `main`'s end leaves no handle for good, if a kid that has ended has `fin`. -/
theorem MainEnd.no_leak {α : Type} {s : Sched.State Tgt α} {G : ThreadId → γ} {m : Mem}
    (h : P.MainEnd G m) (hstr : P.strict = true) (hsz : m.threads.size ≤ s.kids.size + 1)
    (hd : ∀ i, s.kids[i]? = some .done → P.fin (G (i + 1))) : s.leaks m = false := by
  unfold Sched.State.leaks
  rcases h with h | ⟨-, h⟩
  · simp [not_unjoined fun r hr => (Bool.and_eq_true_iff.mp (h r hr)).1]
  rcases h hstr with h | ⟨u, r, hr, hrel, hf⟩
  · simp [not_unjoined h]
  have hu : u < s.kids.size := by
    have := (Array.getElem?_eq_some_iff.mp hr).1; omega
  have hruns : s.detachedRuns m = true := by
    unfold Sched.State.detachedRuns
    refine Array.any_eq_true.mpr ⟨u, by simpa using hu, ?_⟩
    cases hk : s.kids[u] with
    | done => exact absurd (hd u (by rw [Array.getElem?_eq_getElem hu, hk])) hf
    | paused p => simp [hk, hr, hrel]
  simp [hruns]

theorem fork_ok {m m' : Mem} {c : ThreadId}
    (h : (Thread.fork.run m).run = some (.ok (c, m'))) :
    c = m.threads.size ∧ m'.threads.size = m.threads.size + 1 := by
  simp [Thread.fork, Thread.forkWith, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, set, StateT.set, pure, StateT.pure, ExceptT.pure, ExceptT.mk, ExceptT.run,
    ExceptT.bind, ExceptT.bindCont, Option.bind] at h
  obtain ⟨rfl, rfl⟩ := h
  simp

theorem forkGated_ok {m m' : Mem} {c : ThreadId}
    (h : (Thread.forkGated.run m).run = some (.ok (c, m'))) :
    c = m.threads.size ∧ m'.threads.size = m.threads.size + 1 := by
  simp [Thread.forkGated, Thread.forkWith, StateT.run, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, set, StateT.set, pure, StateT.pure, ExceptT.pure, ExceptT.mk,
    ExceptT.run, ExceptT.bind, ExceptT.bindCont, Option.bind] at h
  obtain ⟨rfl, rfl⟩ := h
  simp

theorem run_get_bind' {β : Type} {m : Mem} (f : Mem → MemM β) :
    ((get >>= f : MemM β).run m).run = ((f m).run m).run := rfl

/-- The run of a join: the clock edge and the record, or `.illegal` for a join that is not valid. -/
theorem join_run_eq (m : Mem) (tid : ThreadId) :
    ((Thread.join tid).run m).run = match m.threads[tid]? with
      | none => some (.error .illegal)
      | some rec => if Thread.joinValid m m.current tid = true then some (.ok ((), { m with
          clocks := m.clocks.set! m.current
            (VClock.merge (VClock.bump (m.clocks[m.current]!) m.current) (m.clocks[tid]!))
          threads := m.threads.set! tid { rec with joined := true }
          scOff := m.scOffIf (!m.onSc tid) })) else some (.error .illegal) := by
  unfold Thread.join
  rw [run_get_bind']
  cases hr : m.threads[tid]? with
  | none => rfl
  | some rec =>
    cases hv : Thread.joinValid m m.current tid <;> simp only [hv] <;> rfl

theorem join_ok {m m' : Mem} {tid : ThreadId}
    (h : ((Thread.join tid).run m).run = some (.ok ((), m'))) :
    m'.threads.size = m.threads.size := by
  rw [join_run_eq] at h
  split at h
  · cases h
  · split at h
    · cases h; simp
    · cases h

/-- A join throws only `.illegal` (an invalid handle). -/
theorem join_err {m : Mem} {tid : ThreadId} {e : Error}
    (h : ((Thread.join tid).run m).run = some (.error e)) : e = .illegal := by
  rw [join_run_eq] at h
  split at h
  · cases h; rfl
  · split at h <;> cases h; rfl

/-- A successful join passed the same handle validation used by scheduler readiness. -/
theorem join_valid {m m' : Mem} {tid : ThreadId}
    (h : ((Thread.join tid).run m).run = some (.ok ((), m'))) :
    Thread.joinValid m m.current tid = true := by
  rw [join_run_eq] at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

/-- A valid join does not throw. -/
theorem join_of_valid {m : Mem} {tid : ThreadId} (h : Thread.joinValid m m.current tid = true) :
    ∃ m', ((Thread.join tid).run m).run = some (.ok ((), m')) := by
  rw [join_run_eq]
  cases hr : m.threads[tid]? with
  | none => simp [Thread.joinValid, hr] at h
  | some rec => exact ⟨_, ite_eq_left h⟩

/-! ## What a step in `MemM` did, from its result -/

namespace MemM

variable {α β : Type}

theorem bind_ok {x : MemM α} {f : α → MemM β} {m m'' : Mem} {b : β}
    (h : ((x >>= f).run m).run = some (.ok (b, m''))) :
    ∃ a m', (x.run m).run = some (.ok (a, m')) ∧ ((f a).run m').run = some (.ok (b, m'')) := by
  rw [StateT.run_bind, ExceptT.run_bind] at h
  match hx : (x.run m).run, h with
  | none, h => simp at h
  | some (.error _), h => simp [pure] at h
  | some (.ok (a, m')), h => exact ⟨a, m', rfl, by simpa [hx] using h⟩

theorem lift_ok {r : Result α} {m m' : Mem} {a : α}
    (h : ((StateT.lift r : MemM α).run m).run = some (.ok (a, m'))) :
    r.run = some (.ok a) ∧ m' = m := by
  simp only [StateT.run, StateT.lift, ExceptT.run_bind] at h
  match hr : r.run, h with
  | none, h => simp at h
  | some (.error _), h => simp [pure] at h
  | some (.ok a'), h =>
    simp [pure, ExceptT.pure, ExceptT.mk] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩

theorem get_ok {m m' : Mem} {a : Mem} (h : ((get : MemM Mem).run m).run = some (.ok (a, m'))) :
    a = m ∧ m' = m := by
  simp [get, getThe, MonadStateOf.get, StateT.get, StateT.run, pure, ExceptT.pure,
    ExceptT.mk, ExceptT.run] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem pure_ok {x : α} {m m' : Mem} {a : α}
    (h : ((pure x : MemM α).run m).run = some (.ok (a, m'))) : a = x ∧ m' = m := by
  simp [StateT.run, pure, StateT.pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem throw_ok {e : Error} {m m' : Mem} {a : α}
    (h : ((throw e : MemM α).run m).run = some (.ok (a, m'))) : False := by
  simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, ExceptT.run,
    ExceptT.mk, bind, ExceptT.bind, ExceptT.bindCont] at h

theorem set_ok {x : Mem} {m m' : Mem} {a : PUnit}
    (h : ((set x : MemM PUnit).run m).run = some (.ok (a, m'))) : m' = x := by
  simp [set, StateT.set, StateT.run, pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at h
  exact h.symm

end MemM

/-- A futex wake does not throw, and keeps the threads. -/
theorem futexWake_ok (p : Ptr) (n : Nat) (cs : List Nat) (m : Mem) :
    ∃ m', ((Thread.futexWakePtr p n cs).run m).run = some (.ok ((), m')) ∧
      m'.threads = m.threads :=
  ⟨_, rfl, by dsimp only; split <;> rfl⟩

/-- The oracle's choices change only the oracle position. -/
theorem chooseMany_eq {α : Type} {s s' : Sched.State Tgt α} {o : Nat → Nat} :
    ∀ {counts : List Nat} {cs : List Nat}, s.chooseMany o counts = (cs, s') →
      ∃ st tr, s' = { s with step := st, trace := tr }
  | [], cs, h => by
    simp only [Sched.State.chooseMany, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact ⟨s.step, s.trace, rfl⟩
  | c :: counts, cs, h => by
    simp only [Sched.State.chooseMany] at h
    generalize hx : (s.choose o c) = x at h
    obtain ⟨x, s₁⟩ := x
    generalize hy : s₁.chooseMany o counts = y at h
    obtain ⟨xs, s₂⟩ := y
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨st, tr, rfl⟩ := chooseMany_eq hy
    simp only [Sched.State.choose, Prod.mk.injEq] at hx
    obtain ⟨-, rfl⟩ := hx
    exact ⟨st, tr, rfl⟩

theorem chooseWake_eq {α : Type} {s s' : Sched.State Tgt α} {o : Nat → Nat} {p : Ptr} {n : Nat}
    {cs : List Nat} (h : s.chooseWake o p n = (cs, s')) :
    ∃ st tr, s' = { s with step := st, trace := tr } := chooseMany_eq h

/-- A recorded access keeps the threads and the current thread. -/
theorem recordAccess_keeps {b o l : Nat} {k : AccessKind} {m m' : Mem} {x : Unit}
    (h : ((recordAccess b o l k).run m).run = some (.ok (x, m'))) :
    m'.threads = m.threads ∧ m'.current = m.current ∧ m'.waiters = m.waiters := by
  unfold recordAccess at h
  obtain ⟨a, m₁, hg, h₁⟩ := MemM.bind_ok h
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  dsimp only at h₁
  -- Without a case split when the race check reduces (`scripts/mutate.sh` mutation (l) replaces
  -- it by `none`), so the runtime mutant still builds.
  first
  | (split at h₁ <;>
      first
      | exact (MemM.throw_ok h₁).elim
      | (have := MemM.set_ok h₁; subst this; exact ⟨rfl, rfl, rfl⟩))
  | (have := MemM.set_ok h₁; subst this; exact ⟨rfl, rfl, rfl⟩)

/-- What a futex wait did: a woken thread goes on (it leaves `woken`); else the kernel read the
`u32` `v` at `p` with a recorded atomic read (memory `m₁`), and the thread sleeps (it joins
`waiters`) if `v = e`. -/
theorem futexWait_ok {p : Ptr} {e : BitVec 32} {sh : Bool} {m m' : Mem} {b : Bool}
    (h : ((Thread.futexWait p e sh).run m).run = some (.ok (b, m'))) :
    (m.woken.contains m.current = true ∧ b = false ∧
      m' = { m with woken := m.woken.erase m.current }) ∨
    (m.woken.contains m.current = false ∧ ∃ bid blk o v m₁, m.access p 4 4 = pure (bid, blk, o) ∧
      ((recordAccess bid o 4 .atomicRead).run m).run = some (.ok ((), m₁)) ∧
      (intOfBytes 32 (blk.bytes.extract o (o + 4))).run = some (.ok v) ∧
      ((v = e ∧ b = true ∧ m' = { m₁.kernelCompare bid o with
          waiters := m₁.waiters.push (m₁.current, blk.key o sh) }) ∨
       (v ≠ e ∧ b = false ∧ m' = m₁.kernelCompare bid o))) := by
  unfold Thread.futexWait at h
  obtain ⟨a, m₀, hg, h₁⟩ := MemM.bind_ok h
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  split at h₁
  · rename_i hw
    obtain ⟨_, m₂, hs, hp⟩ := MemM.bind_ok h₁
    obtain ⟨rfl, rfl⟩ := MemM.pure_ok hp
    exact .inl ⟨hw, rfl, MemM.set_ok hs⟩
  · rename_i hw
    refine .inr ⟨by simpa using hw, ?_⟩
    obtain ⟨⟨bid, blk, o⟩, m₂, hx, h₂⟩ := MemM.bind_ok h₁
    obtain ⟨hx', rfl⟩ := MemM.lift_ok (r := m₀.access p 4 4) hx
    obtain ⟨_, m₁, hr, h₃⟩ := MemM.bind_ok h₂
    obtain ⟨a', m₃, hg', h₃'⟩ := MemM.bind_ok h₃
    obtain ⟨ha', hm₃⟩ := MemM.get_ok hg'
    subst a' m₃
    obtain ⟨_, m₃, hs', h₄⟩ := MemM.bind_ok h₃'
    obtain rfl := MemM.set_ok hs'
    obtain ⟨v, m₄, hv, h₅⟩ := MemM.bind_ok h₄
    obtain ⟨hv', rfl⟩ := MemM.lift_ok hv
    refine ⟨bid, blk, o, v, _, hx', hr, hv', ?_⟩
    split at h₅
    · rename_i he
      obtain ⟨_, m₅, hs, hp⟩ := MemM.bind_ok h₅
      obtain ⟨rfl, rfl⟩ := MemM.pure_ok hp
      exact .inl ⟨he, rfl, MemM.set_ok hs⟩
    · rename_i he
      obtain ⟨rfl, rfl⟩ := MemM.pure_ok h₅
      exact .inr ⟨he, rfl, rfl⟩

/-- A futex wait keeps the threads. -/
theorem futexWait_threads {p : Ptr} {e : BitVec 32} {sh : Bool} {m m' : Mem} {b : Bool}
    (h : ((Thread.futexWait p e sh).run m).run = some (.ok (b, m'))) : m'.threads = m.threads := by
  rcases futexWait_ok h with ⟨-, -, rfl⟩ | ⟨-, _, _, _, _, m₁, -, hr, -, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩
  · rfl
  · exact (recordAccess_keeps hr).1
  · exact (recordAccess_keeps hr).1

/-- A wait that sleeps puts its own thread in the queue. -/
theorem futexWait_sleeps {p : Ptr} {e : BitVec 32} {sh : Bool} {m m' : Mem}
    (h : ((Thread.futexWait p e sh).run m).run = some (.ok (true, m'))) :
    m'.waiters.any (·.1 == m.current) = true := by
  rcases futexWait_ok h with ⟨-, hb, -⟩ | ⟨-, _, _, _, _, m₁, -, hr, -, ⟨-, -, rfl⟩ | ⟨-, hb, -⟩⟩
  · cases hb
  · have hc : m₁.current = m.current := (recordAccess_keeps hr).2.1
    simp [hc]
  · cases hb

/-- What the sleep of `os_unfair_lock_lock` did (`futexWait_ok`): a woken thread goes on; else
the kernel read the word's bytes with a recorded atomic read (memory `m₁`), and the thread
sleeps if they are the lock's handle bytes (`unfairHeld`). -/
theorem unfairWait_ok {p : Ptr} {m m' : Mem} {b : Bool}
    (h : ((Thread.unfairWait p).run m).run = some (.ok (b, m'))) :
    (m.woken.contains m.current = true ∧ b = false ∧
      m' = { m with woken := m.woken.erase m.current }) ∨
    (m.woken.contains m.current = false ∧ ∃ bid blk o m₁, m.access p 4 4 = pure (bid, blk, o) ∧
      ((recordAccess bid o 4 .atomicRead).run m).run = some (.ok ((), m₁)) ∧
      ((blk.bytes.extract o (o + 4) = unfairHeld ∧ b = true ∧ m' = { m₁.kernelCompare bid o with
          waiters := m₁.waiters.push (m₁.current, blk.key o false) }) ∨
       (blk.bytes.extract o (o + 4) ≠ unfairHeld ∧ b = false ∧ m' = m₁.kernelCompare bid o))) := by
  unfold Thread.unfairWait at h
  obtain ⟨a, m₀, hg, h₁⟩ := MemM.bind_ok h
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  split at h₁
  · rename_i hw
    obtain ⟨_, m₂, hs, hp⟩ := MemM.bind_ok h₁
    obtain ⟨rfl, rfl⟩ := MemM.pure_ok hp
    exact .inl ⟨hw, rfl, MemM.set_ok hs⟩
  · rename_i hw
    refine .inr ⟨by simpa using hw, ?_⟩
    obtain ⟨⟨bid, blk, o⟩, m₂, hx, h₂⟩ := MemM.bind_ok h₁
    obtain ⟨hx', rfl⟩ := MemM.lift_ok (r := m₀.access p 4 4) hx
    obtain ⟨_, m₁, hr, h₃⟩ := MemM.bind_ok h₂
    obtain ⟨a', m₃, hg', h₃'⟩ := MemM.bind_ok h₃
    obtain ⟨ha', hm₃⟩ := MemM.get_ok hg'
    subst a' m₃
    obtain ⟨_, m₃, hs', h₄⟩ := MemM.bind_ok h₃'
    obtain rfl := MemM.set_ok hs'
    refine ⟨bid, blk, o, _, hx', hr, ?_⟩
    split at h₄
    · rename_i he
      obtain ⟨_, m₅, hs, hp⟩ := MemM.bind_ok h₄
      obtain ⟨rfl, rfl⟩ := MemM.pure_ok hp
      exact .inl ⟨by simpa using he, rfl, MemM.set_ok hs⟩
    · rename_i he
      obtain ⟨rfl, rfl⟩ := MemM.pure_ok h₄
      exact .inr ⟨by simpa using he, rfl, rfl⟩

/-- A wait that sleeps puts its own thread in the queue. -/
theorem unfairWait_sleeps {p : Ptr} {m m' : Mem}
    (h : ((Thread.unfairWait p).run m).run = some (.ok (true, m'))) :
    m'.waiters.any (·.1 == m.current) = true := by
  rcases unfairWait_ok h with ⟨-, hb, -⟩ | ⟨-, _, _, _, m₁, -, hr, ⟨-, -, rfl⟩ | ⟨-, hb, -⟩⟩
  · cases hb
  · have hc : m₁.current = m.current := (recordAccess_keeps hr).2.1
    simp [hc]
  · cases hb

/-- The sleep of `os_unfair_lock_lock` keeps the threads. -/
theorem unfairWait_threads {p : Ptr} {m m' : Mem} {b : Bool}
    (h : ((Thread.unfairWait p).run m).run = some (.ok (b, m'))) : m'.threads = m.threads := by
  rcases unfairWait_ok h with ⟨-, -, rfl⟩ | ⟨-, _, _, _, m₁, -, hr, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩
  · rfl
  · exact (recordAccess_keeps hr).1
  · exact (recordAccess_keeps hr).1

/-- A thread's run reached `tree` (`Sched.settle`): it stops at a sync op, with a new ghost
value and the invariant, or it ends. -/
theorem settle_ok {α β : Type} {t : ThreadId} {Q : β → (ThreadId → γ) → Mem → Nat → Prop}
    {s : Sched.State Tgt α} {n N : Nat} {G : ThreadId → γ} {tree : CoN Tgt (β × Mem) n}
    {ts : Sched.TS Tgt β} {ov : Option β} {s' : Sched.State Tgt α}
    (hs : P.Safe t Q N G tree) (h : Sched.settle t s tree = .ok (ts, ov, s')) :
    s' = { s with mem := s'.mem } ∧ s'.mem.threads.size = N ∧
    ((ov = none ∧ ∃ p g, ts = .paused p ∧ P.inv (upd G t g) s'.mem ∧ P.PausedOk t Q g p ∧
       P.Charged t p.op s'.mem.threads.size G g ∧ p.depth + 1 = n) ∨
     (∃ b d, ts = .done ∧ ov = some b ∧ Q b G s'.mem d)) := by
  cases tree with
  | leaf r =>
    rcases r with _ | _ | ⟨b, m⟩
    · simp [Sched.settle] at h
    · simp [Sched.settle] at h
    · simp only [Safe] at hs
      obtain ⟨hN, hq⟩ := hs
      simp only [Sched.settle] at h
      split at h
      · simp at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨rfl, hN, .inr ⟨b, _, rfl, rfl, hq⟩⟩
  | sync op m k =>
    simp only [Safe] at hs
    obtain ⟨hN, g, hi, hch, hk⟩ := hs
    simp only [Sched.settle, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, hN, .inl ⟨rfl, _, g, rfl, hi, hk, hN ▸ hch, rfl⟩⟩

/-- An error of `settle` is one the protocol allows (`ErrOk`), if each kid that has ended has `fin`
and an end of `main` (thread 0) satisfies `MainEnd`. -/
theorem settle_err {α β : Type} {t : ThreadId} {Q : β → (ThreadId → γ) → Mem → Nat → Prop}
    {s : Sched.State Tgt α} {n N : Nat} {G : ThreadId → γ} {tree : CoN Tgt (β × Mem) n}
    (hs : P.Safe t Q N G tree) (hQ : t = 0 → ∀ b G m d, Q b G m d → P.MainEnd G m)
    (hN : N ≤ s.kids.size + 1)
    (hd : ∀ i, s.kids[i]? = some .done → P.fin (G (i + 1))) {e : Error}
    (h : Sched.settle t s tree = .error (some e)) : P.ErrOk e := by
  cases tree with
  | leaf r =>
    rcases r with _ | ⟨e'⟩ | ⟨b, m⟩
    · simp [Sched.settle] at h
    · simp only [Sched.settle, Except.error.injEq, Option.some.injEq] at h
      subst h; simp only [Safe] at hs; exact hs
    · simp only [Safe] at hs
      simp only [Sched.settle] at h
      split at h
      · rename_i hc
        simp only [Except.error.injEq, Option.some.injEq] at h; subst h
        cases hstr : P.strict
        · exact .inl ⟨hstr, rfl⟩
        · rw [(hQ hc.1 _ _ _ _ hs.2).no_leak hstr (by rw [hs.1]; exact hN) hd] at hc; cases hc.2
      · simp at h
  | sync op m k => simp [Sched.settle] at h

variable (P) in
/-- What a turn of thread `t` from its stop `p` gives (`turn_ok`): new ghost values `G₂` that
agree with `G` on the threads so far, the same `main`, the same kids or one new kid that keeps the
protocol, and the thread waits at its next op with a new ghost value and the invariant, or it has
ended with `Q`. The next stop paid for the turn (`Proto.Charged`) and is one level deeper, unless
the thread fell asleep again at the futex wait it stopped at. -/
def TurnPost {α β : Type} (K : ThreadId → Unit → (ThreadId → γ) → Mem → Nat → Prop)
    (t : ThreadId) (Q : β → (ThreadId → γ) → Mem → Nat → Prop)
    (s : Sched.State Tgt α) (G : ThreadId → γ) (p : Sched.Paused Tgt β) (fuel : Nat)
    (ts : Sched.TS Tgt β) (ov : Option β) (s' : Sched.State Tgt α) : Prop :=
  ∃ G₂, (∀ u, u < s.kids.size + 1 → G₂ u = G u) ∧ s'.main = s.main ∧
    s'.mem.threads.size = s'.kids.size + 1 ∧
    (s'.kids = s.kids ∧ G₂ = G ∨ ∃ nk, s'.kids = s.kids.push nk ∧
      P.KidOk K (s.kids.size + 1) (G₂ (s.kids.size + 1)) nk ∧
      G₂ = upd G (s.kids.size + 1) (G₂ (s.kids.size + 1)) ∧
      ∃ tgt, ((p.op = .spawn tgt ∧ ∃ k₀, nk = .paused ⟨fuel, .yield, k₀⟩) ∨
        (p.op = .spawnGated tgt ∧ ∃ k₀, nk = .paused ⟨fuel, .gate, k₀⟩)) ∧ P.init tgt (G₂ (s.kids.size + 1))) ∧
    ((ov = none ∧ ∃ p' g, ts = .paused p' ∧ P.inv (upd G₂ t g) s'.mem ∧ P.PausedOk t Q g p' ∧
       ((P.Charged t p'.op s'.mem.threads.size G₂ g ∧ p'.depth + 1 = p.depth) ∨
        (p' = p ∧ g = G₂ t ∧ s'.kids = s.kids ∧ Sleeps t p.op s.mem s'.mem ∧
          s'.mem.waiters.any (·.1 == t) = true))) ∨
     (∃ b d, ts = .done ∧ ov = some b ∧ Q b G₂ s'.mem d))

/-- `settle` with no new kid. -/
theorem settle_turnPost {α β : Type} {t : ThreadId} {Q : β → (ThreadId → γ) → Mem → Nat → Prop}
    {s s₁ : Sched.State Tgt α} {G : ThreadId → γ} {p : Sched.Paused Tgt β} {fuel : Nat}
    {tree : CoN Tgt (β × Mem) p.depth}
    {ts : Sched.TS Tgt β} {ov : Option β} {s' : Sched.State Tgt α}
    (h : Sched.settle t s₁ tree = .ok (ts, ov, s')) (hsafe : P.Safe t Q s₁.mem.threads.size G tree)
    (hsz : s.mem.threads.size = s.kids.size + 1) (hm : s₁.main = s.main) (hk : s₁.kids = s.kids)
    (hs : s₁.mem.threads.size = s.mem.threads.size) :
    P.TurnPost K t Q s G p fuel ts ov s' := by
  obtain ⟨e, hN, hr⟩ := settle_ok hsafe h
  refine ⟨G, fun _ _ => rfl, ?_, ?_, .inl ⟨?_, rfl⟩, ?_⟩
  rotate_right
  · rcases hr with ⟨hov, p', g, hts, hi, hpk, hch, hd⟩ | hr
    · exact .inl ⟨hov, p', g, hts, hi, hpk, .inl ⟨hch, hd⟩⟩
    · exact .inr hr
  · rw [e]; exact hm
  · rw [e]; show s'.mem.threads.size = s₁.kids.size + 1; rw [hN, hs, hsz, hk]
  · rw [e]; exact hk

/-- The environment's assignment outcome changes only the oracle position; a failure (`c ≠ 0`)
needs a `fallible` environment. -/
theorem spawnOutcome_eq {α : Type} {env : Env} {s s' : Sched.State Tgt α} {o : Nat → Nat} {c : Nat}
    (h : s.spawnOutcome env o = (c, s')) :
    (∃ st tr, s' = { s with step := st, trace := tr }) ∧ (c ≠ 0 → env.spawn = .fallible) := by
  unfold Sched.State.spawnOutcome at h
  split at h
  · cases h; exact ⟨⟨s.step, s.trace, rfl⟩, fun hc => absurd rfl hc⟩
  · rename_i he
    simp only [Sched.State.choose, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨⟨_, _, rfl⟩, fun _ => he⟩

/-- An option of `asyncOptions` is one of the three executions. -/
theorem asyncOptions_lt {io : AsyncEnv} {m : Mem} {c : Nat} (h : c ∈ asyncOptions io m) : c < 3 := by
  unfold asyncOptions at h
  split at h
  · simp at h; omega
  · split at h <;> simp at h <;> omega

/-- The environment's `Group.async` choice changes only the oracle position and is `< 3`. -/
theorem asyncChoice_eq {α : Type} {env : Env} {s s' : Sched.State Tgt α} {o : Nat → Nat} {c : Nat}
    (h : s.asyncChoice env o = (c, s')) :
    (∃ st tr, s' = { s with step := st, trace := tr }) ∧ c < 3 := by
  unfold Sched.State.asyncChoice at h
  simp only [Sched.State.choose, Prod.mk.injEq] at h
  obtain ⟨hc, rfl⟩ := h
  refine ⟨⟨_, _, rfl⟩, ?_⟩
  rw [← hc]
  cases hx : (asyncOptions env.io s.mem)[(if (asyncOptions env.io s.mem).size = 0 then 0
      else o s.step % (asyncOptions env.io s.mem).size)]? with
  | none => decide
  | some x => exact asyncOptions_lt (Array.mem_of_getElem? hx)

/-- The choice of the oracle among `n` options (`Sched.State.choose`) is one of them. -/
theorem choice_lt (n k : Nat) : (if n = 0 then 0 else k % n) < n ∨
    n = 0 ∧ (if n = 0 then 0 else k % n) = 0 := by
  by_cases h : n = 0
  · exact .inr ⟨h, by simp [h]⟩
  · exact .inl (by simp only [h, ↓reduceIte]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero h))

theorem two_ne_zero_nat : ((2 : Nat) = 0) = False := by decide

/-- One turn of thread `t` keeps the protocol. -/
theorem turn_ok {α β : Type} (env : Env) (henv : env.spawn = .fallible → P.spawnFails = true)
    (dispatch : Tgt → ConcM Tgt Unit) (fuel : Nat) (o : Nat → Nat)
    {t : ThreadId} {Q : β → (ThreadId → γ) → Mem → Nat → Prop} {s : Sched.State Tgt α}
    {G : ThreadId → γ} {p : Sched.Paused Tgt β} {ts : Sched.TS Tgt β} {ov : Option β}
    {s' : Sched.State Tgt α}
    (hdisp : ∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (dispatch tgt) (K u) G { m with current := u } n)
    (hinv : P.inv G s.mem) (hsz : s.mem.threads.size = s.kids.size + 1)
    (hp : P.PausedOk t Q (G t) p) (ht : t < s.mem.threads.size)
    (hgo : Sched.canGo s t p.op = true) (hdone : ∀ u, s.isDone u = true → P.fin (G u))
    (h : Sched.turn env dispatch fuel o t s p = .ok (ts, ov, s')) :
    P.TurnPost K t Q s G p fuel ts ov s' := by
  obtain ⟨d, op, k⟩ := p
  have hstep := hp G s.mem rfl hinv ht
  cases op with
  | yield =>
    simp only [Sched.turn, Sched.turnTrace] at h
    exact settle_turnPost h hstep hsz rfl rfl rfl
  | choose n =>
    simp only [Sched.turn, Sched.turnTrace, Sched.State.choose] at h
    exact settle_turnPost h (hstep _ (choice_lt _ _)) hsz rfl rfl rfl
  | pick count =>
    simp only [Sched.turn, Sched.turnTrace, Sched.State.choose] at h
    exact settle_turnPost h (hstep _ (choice_lt _ _)) hsz rfl rfl rfl
  | wake ptr n =>
    simp only [Sched.turn, Sched.turnTrace] at h
    generalize hso : Sched.State.chooseWake { s with mem := { s.mem with current := t } } o ptr n = so
      at h
    obtain ⟨cs, s₀⟩ := so
    obtain ⟨st, tr, rfl⟩ := chooseWake_eq hso
    obtain ⟨m₁, hw, hth⟩ := futexWake_ok ptr n cs { s.mem with current := t }
    simp only [Sched.State.onMem, bind, Except.bind, hw] at h
    exact settle_turnPost h (hstep cs m₁ hw) hsz rfl rfl (congrArg Array.size hth)
  | wait ptr e sh =>
    simp only [Sched.turn, Sched.turnTrace, Sched.State.onMem] at h
    match hw : ((Thread.futexWait ptr e sh).run { s.mem with current := t }).run with
    | none => simp [hw] at h
    | some (.error _) => simp [hw] at h
    | some (.ok (b, m₁)) =>
      simp only [hw] at h
      have hq0 : ({ s.mem with current := t } : Mem).waiters.any (·.1 == t) = false := by
        simpa [Sched.canGo] using hgo
      have hK := (hstep.2 hq0).2.2 b m₁ hw
      have hth : m₁.threads.size = s.mem.threads.size := by rw [futexWait_threads hw]
      cases b with
      | true =>
        simp only [↓reduceIte, Sched.State.choose, two_ne_zero_nat] at h hK
        split at h
        · exact settle_turnPost h hK.2 hsz rfl rfl rfl
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨G, fun _ _ => rfl, rfl, by rw [hth, hsz], .inl ⟨rfl, rfl⟩,
            .inl ⟨rfl, _, G t, rfl, by rw [upd_same]; exact hK.1, hp,
              .inr ⟨rfl, rfl, rfl, hw, futexWait_sleeps hw⟩⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h hK
        exact settle_turnPost h hK hsz rfl rfl hth
  | unfairWait ptr =>
    simp only [Sched.turn, Sched.turnTrace, Sched.State.onMem] at h
    match hw : ((Thread.unfairWait ptr).run { s.mem with current := t }).run with
    | none => simp [hw] at h
    | some (.error _) => simp [hw] at h
    | some (.ok (b, m₁)) =>
      simp only [hw] at h
      have hq0 : ({ s.mem with current := t } : Mem).waiters.any (·.1 == t) = false := by
        simpa [Sched.canGo] using hgo
      have hK := (hstep.2 hq0).2.2 b m₁ hw
      have hth : m₁.threads.size = s.mem.threads.size := by rw [unfairWait_threads hw]
      cases b with
      | true =>
        simp only [↓reduceIte, Sched.State.choose, two_ne_zero_nat] at h hK
        split at h
        · exact settle_turnPost h hK.2 hsz rfl rfl rfl
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨G, fun _ _ => rfl, rfl, by rw [hth, hsz], .inl ⟨rfl, rfl⟩,
            .inl ⟨rfl, _, G t, rfl, by rw [upd_same]; exact hK.1, hp,
              .inr ⟨rfl, rfl, rfl, hw, unfairWait_sleeps hw⟩⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h hK
        exact settle_turnPost h hK hsz rfl rfl hth
  | asyncChoice =>
    simp only [Sched.turn, Sched.turnTrace] at h
    generalize hso : Sched.State.asyncChoice env { s with mem := { s.mem with current := t } } o = so
      at h
    obtain ⟨c, s₀⟩ := so
    obtain ⟨⟨st, tr, rfl⟩, hc3⟩ := asyncChoice_eq hso
    exact settle_turnPost h (hstep c hc3) hsz rfl rfl rfl
  | spawn tgt =>
    obtain ⟨hfail, g₀, hg₀, hk⟩ := hstep
    simp only [Sched.turn, Sched.turnTrace] at h
    generalize hso : Sched.State.spawnOutcome env { s with mem := { s.mem with current := t } } o = so
      at h
    obtain ⟨c, s₀⟩ := so
    obtain ⟨⟨st, tr, rfl⟩, hcf⟩ := spawnOutcome_eq hso
    simp only at h
    split at h
    rotate_left
    · rename_i hc
      exact settle_turnPost h (hfail (henv (hcf hc)) _) hsz rfl rfl rfl
    simp only [Sched.State.onMem, bind, Except.bind] at h
    match hf : (Thread.fork.run { s.mem with current := t }).run with
    | none => simp [hf] at h
    | some (.error _) => simp [hf] at h
    | some (.ok (child, m₁)) =>
      simp only [hf] at h
      obtain ⟨hc, hs₁⟩ := fork_ok hf
      have hsafe := hk child m₁ hf
      obtain ⟨e, hN, hr⟩ := settle_ok hsafe h
      have hne : ∀ u, u < s.kids.size + 1 → u ≠ child := by
        intro u hu; rw [hc]; simp only at hsz ⊢; omega
      refine ⟨upd G child g₀, fun u hu => upd_ne G g₀ (hne u hu), ?_, ?_,
        .inr ⟨.paused ⟨fuel, .yield, fun _ m => dispatch tgt fuel m⟩, ?_, ?_, ?_, tgt,
          .inl ⟨rfl, _, rfl⟩, ?_⟩, ?_⟩
      · rw [e]
      · rw [e]; simp only [Array.size_push]; rw [hN, hs₁]; simp only at hsz ⊢; omega
      · rw [e]
      · have : s.kids.size + 1 = child := by rw [hc]; simp only at hsz ⊢; omega
        rw [this, upd_self]
        intro G₁ m₁' hg hi _
        have hw := hdisp tgt g₀ hg₀ child G₁ m₁' fuel (by rw [← this]; exact Nat.succ_pos _) hg hi
        unfold WP at hw; exact hw
      · have : s.kids.size + 1 = child := by rw [hc]; simp only at hsz ⊢; omega
        rw [this, upd_self]
      · have : s.kids.size + 1 = child := by rw [hc]; simp only at hsz ⊢; omega
        rw [this, upd_self]; exact hg₀
      · rcases hr with ⟨hov, p', g, hts, hi, hpk, hch, hd⟩ | hr
        · exact .inl ⟨hov, p', g, hts, hi, hpk, .inl ⟨hch, hd⟩⟩
        · exact .inr hr
  | spawnGated tgt =>
    obtain ⟨g₀, hg₀, hj₀, hk⟩ := hstep
    simp only [Sched.turn, Sched.turnTrace, Sched.State.onMem, bind, Except.bind] at h
    match hf : (Thread.forkGated.run { s.mem with current := t }).run with
    | none => simp [hf] at h
    | some (.error _) => simp [hf] at h
    | some (.ok (child, m₁)) =>
      simp only [hf] at h
      obtain ⟨hc, hs₁⟩ := forkGated_ok hf
      have hsafe := hk child m₁ hf
      obtain ⟨e, hN, hr⟩ := settle_ok hsafe h
      have hne : ∀ u, u < s.kids.size + 1 → u ≠ child := by
        intro u hu; rw [hc]; simp only at hsz ⊢; omega
      refine ⟨upd G child g₀, fun u hu => upd_ne G g₀ (hne u hu), ?_, ?_,
        .inr ⟨.paused ⟨fuel, .gate, fun _ m => dispatch tgt fuel m⟩, ?_, ?_, ?_, tgt,
          .inr ⟨rfl, _, rfl⟩, ?_⟩, ?_⟩
      · rw [e]
      · rw [e]; simp only [Array.size_push]; rw [hN, hs₁]; simp only at hsz ⊢; omega
      · rw [e]
      · have : s.kids.size + 1 = child := by rw [hc]; simp only at hsz ⊢; omega
        rw [this, upd_self]
        intro G₁ m₁' hg hi _
        refine ⟨fun hstr => ⟨by rw [← this]; exact Nat.succ_pos _, hg ▸ hj₀ hstr⟩, ?_⟩
        have hw := hdisp tgt g₀ hg₀ child G₁ m₁' fuel (by rw [← this]; exact Nat.succ_pos _) hg hi
        unfold WP at hw; exact hw
      · have : s.kids.size + 1 = child := by rw [hc]; simp only at hsz ⊢; omega
        rw [this, upd_self]
      · have : s.kids.size + 1 = child := by rw [hc]; simp only at hsz ⊢; omega
        rw [this, upd_self]; exact hg₀
      · rcases hr with ⟨hov, p', g, hts, hi, hpk, hch, hd⟩ | hr
        · exact .inl ⟨hov, p', g, hts, hi, hpk, .inl ⟨hch, hd⟩⟩
        · exact .inr hr
  | gate =>
    simp only [Sched.turn, Sched.turnTrace] at h
    exact settle_turnPost h hstep.2 hsz rfl rfl rfl
  | join tid =>
    simp only [Sched.turn, Sched.turnTrace, Sched.State.onMem, bind, Except.bind] at h
    match hj : ((Thread.join tid).run { s.mem with current := t }).run with
    | none => simp [hj] at h
    | some (.error _) => simp [hj] at h
    | some (.ok ((), m₁)) =>
      simp only [hj] at h
      have hv : Thread.joinValid s.mem t tid = true := join_valid hj
      have hf : P.fin (G tid) := hdone tid (by simpa [Sched.canGo, hv] using hgo)
      exact settle_turnPost h ((hstep.2 hf).2 m₁ hj) hsz rfl rfl (join_ok hj : _)


/-- An error of a turn is one the protocol allows (`ErrOk`): in strict mode only
`.stackOverflow`, in partial correctness also an error at which the native program stops. -/
theorem turn_err {α β : Type} (env : Env) (henv : env.spawn = .fallible → P.spawnFails = true)
    (dispatch : Tgt → ConcM Tgt Unit) (fuel : Nat) (o : Nat → Nat)
    {t : ThreadId} {Q : β → (ThreadId → γ) → Mem → Nat → Prop} {s : Sched.State Tgt α}
    {G : ThreadId → γ} {p : Sched.Paused Tgt β}
    (hinv : P.inv G s.mem) (hsz : s.mem.threads.size = s.kids.size + 1)
    (hp : P.PausedOk t Q (G t) p) (ht : t < s.mem.threads.size)
    (hQ : t = 0 → ∀ b G m d, Q b G m d → P.MainEnd G m)
    (hgo : Sched.canGo s t p.op = true) (hdone : ∀ u, s.isDone u = true → P.fin (G u))
    {e : Error} (h : Sched.turn env dispatch fuel o t s p = .error (some e)) : P.ErrOk e := by
  obtain ⟨d, op, k⟩ := p
  have hstep := hp G s.mem rfl hinv ht
  have hd : ∀ i, s.kids[i]? = some .done → P.fin (G (i + 1)) := fun i hi =>
    hdone _ (by simp [Sched.State.isDone, hi])
  -- the thread's run after an op that adds no thread, and after a spawn
  have err : ∀ {s₁ : Sched.State Tgt α} {N : Nat} {tree : CoN Tgt (β × Mem) d},
      P.Safe t Q N G tree → Sched.settle t s₁ tree = .error (some e) → s₁.kids = s.kids →
      N = s.mem.threads.size → P.ErrOk e := fun hs h hk hN =>
    settle_err hs hQ (by rw [hk, hN, hsz]; exact Nat.le_refl _) (by rw [hk]; exact hd) h
  have errNew : ∀ {s₁ : Sched.State Tgt α} {child N : Nat} {g : γ} {q : Sched.Paused Tgt Unit}
      {tree : CoN Tgt (β × Mem) d}, P.Safe t Q N (upd G child g) tree →
      Sched.settle t s₁ tree = .error (some e) → s₁.kids = s.kids.push (.paused q) →
      child = s.mem.threads.size ∧ N = s.mem.threads.size + 1 →
      P.ErrOk e := fun {_ child _ _ _ _} hs h hk hN => by
    refine settle_err hs hQ (by rw [hk, hN.2, hsz, Array.size_push]; exact Nat.le_refl _)
      (fun i hi => ?_) h
    rw [hk, Array.getElem?_push] at hi
    split at hi
    · cases hi
    · have hlt := (Array.getElem?_eq_some_iff.mp hi).1
      rw [upd_ne G _ (show i + 1 ≠ child by
        rw [hN.1, hsz]; exact Nat.ne_of_lt (Nat.succ_lt_succ hlt))]; exact hd i hi
  cases op with
  | yield =>
    simp only [Sched.turn, Sched.turnTrace] at h
    exact err hstep h rfl rfl
  | choose n =>
    simp only [Sched.turn, Sched.turnTrace, Sched.State.choose] at h
    exact err (hstep _ (choice_lt _ _)) h rfl rfl
  | pick count =>
    simp only [Sched.turn, Sched.turnTrace, Sched.State.choose] at h
    exact err (hstep _ (choice_lt _ _)) h rfl rfl
  | wake ptr n =>
    simp only [Sched.turn, Sched.turnTrace] at h
    generalize hso : Sched.State.chooseWake { s with mem := { s.mem with current := t } } o ptr n = so
      at h
    obtain ⟨cs, s₀⟩ := so
    obtain ⟨st, tr, rfl⟩ := chooseWake_eq hso
    obtain ⟨m₁, hw, hth⟩ := futexWake_ok ptr n cs { s.mem with current := t }
    simp only [Sched.State.onMem, bind, Except.bind, hw] at h
    exact err (hstep cs m₁ hw) h rfl (congrArg Array.size hth)
  | wait ptr e' sh =>
    have hq0 : ({ s.mem with current := t } : Mem).waiters.any (·.1 == t) = false := by
      simpa [Sched.canGo] using hgo
    simp only [Sched.turn, Sched.turnTrace, Sched.State.onMem] at h
    match hw : ((Thread.futexWait ptr e' sh).run { s.mem with current := t }).run with
    | none => simp [hw] at h
    | some (.error e₁) =>
      simp only [hw, Except.error.injEq, Option.some.injEq] at h
      subst h
      cases hstr : P.strict
      · exact .inl ⟨hstr, (hstep.2 hq0).2.1 _ hw⟩
      · obtain ⟨b, m₁, hw'⟩ := (hstep.2 hq0).1 hstr
        rw [hw] at hw'; cases hw'
    | some (.ok (b, m₁)) =>
      have hK := (hstep.2 hq0).2.2 b m₁ hw
      simp only [hw] at h
      cases b with
      | true =>
        simp only [↓reduceIte, Sched.State.choose, two_ne_zero_nat] at h hK
        split at h
        · exact err hK.2 h rfl rfl
        · simp at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h hK
        exact err hK h rfl (by have e := congrArg Array.size (futexWait_threads hw); exact e)
  | unfairWait ptr =>
    have hq0 : ({ s.mem with current := t } : Mem).waiters.any (·.1 == t) = false := by
      simpa [Sched.canGo] using hgo
    simp only [Sched.turn, Sched.turnTrace, Sched.State.onMem] at h
    match hw : ((Thread.unfairWait ptr).run { s.mem with current := t }).run with
    | none => simp [hw] at h
    | some (.error e₁) =>
      simp only [hw, Except.error.injEq, Option.some.injEq] at h
      subst h
      cases hstr : P.strict
      · exact .inl ⟨hstr, (hstep.2 hq0).2.1 _ hw⟩
      · obtain ⟨b, m₁, hw'⟩ := (hstep.2 hq0).1 hstr
        rw [hw] at hw'; cases hw'
    | some (.ok (b, m₁)) =>
      have hK := (hstep.2 hq0).2.2 b m₁ hw
      simp only [hw] at h
      cases b with
      | true =>
        simp only [↓reduceIte, Sched.State.choose, two_ne_zero_nat] at h hK
        split at h
        · exact err hK.2 h rfl rfl
        · simp at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h hK
        exact err hK h rfl (by have e := congrArg Array.size (unfairWait_threads hw); exact e)
  | asyncChoice =>
    simp only [Sched.turn, Sched.turnTrace] at h
    generalize hso : Sched.State.asyncChoice env { s with mem := { s.mem with current := t } } o = so
      at h
    obtain ⟨c, s₀⟩ := so
    obtain ⟨⟨st, tr, rfl⟩, hc3⟩ := asyncChoice_eq hso
    exact err (hstep c hc3) h rfl rfl
  | spawn tgt =>
    obtain ⟨hfail, g₀, hg₀, hk⟩ := hstep
    simp only [Sched.turn, Sched.turnTrace] at h
    generalize hso : Sched.State.spawnOutcome env { s with mem := { s.mem with current := t } } o = so
      at h
    obtain ⟨c, s₀⟩ := so
    obtain ⟨⟨st, tr, rfl⟩, hcf⟩ := spawnOutcome_eq hso
    simp only at h
    split at h
    rotate_left
    · rename_i hc
      exact err (hfail (henv (hcf hc)) _) h rfl rfl
    simp only [Sched.State.onMem, bind, Except.bind] at h
    match hf : (Thread.fork.run { s.mem with current := t }).run with
    | none =>
      simp [Thread.fork, Thread.forkWith, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
        StateT.get, set, StateT.set, pure, StateT.pure, ExceptT.pure, ExceptT.mk, ExceptT.run,
        ExceptT.bind, ExceptT.bindCont, Option.bind] at hf
    | some (.error _) =>
      simp [Thread.fork, Thread.forkWith, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
        StateT.get, set, StateT.set, pure, StateT.pure, ExceptT.pure, ExceptT.mk, ExceptT.run,
        ExceptT.bind, ExceptT.bindCont, Option.bind] at hf
    | some (.ok (child, m₁)) =>
      simp only [hf] at h
      exact errNew (hk child m₁ hf) h rfl (by have e := fork_ok hf; exact e)
  | spawnGated tgt =>
    obtain ⟨g₀, hg₀, -, hk⟩ := hstep
    simp only [Sched.turn, Sched.turnTrace, Sched.State.onMem, bind, Except.bind] at h
    match hf : (Thread.forkGated.run { s.mem with current := t }).run with
    | none =>
      simp [Thread.forkGated, Thread.forkWith, StateT.run, bind, StateT.bind, get, getThe,
        MonadStateOf.get, StateT.get, set, StateT.set, pure, StateT.pure, ExceptT.pure,
        ExceptT.mk, ExceptT.run, ExceptT.bind, ExceptT.bindCont, Option.bind] at hf
    | some (.error _) =>
      simp [Thread.forkGated, Thread.forkWith, StateT.run, bind, StateT.bind, get, getThe,
        MonadStateOf.get, StateT.get, set, StateT.set, pure, StateT.pure, ExceptT.pure,
        ExceptT.mk, ExceptT.run, ExceptT.bind, ExceptT.bindCont, Option.bind] at hf
    | some (.ok (child, m₁)) =>
      simp only [hf] at h
      exact errNew (hk child m₁ hf) h rfl (by have e := forkGated_ok hf; exact e)
  | gate =>
    simp only [Sched.turn, Sched.turnTrace] at h
    exact err hstep.2 h rfl rfl
  | join tid =>
    simp only [Sched.turn, Sched.turnTrace, Sched.State.onMem, bind, Except.bind] at h
    match hj : ((Thread.join tid).run { s.mem with current := t }).run with
    | none => simp [hj] at h
    | some (.error e₁) =>
      simp only [hj, Except.error.injEq, Option.some.injEq] at h
      subst h
      cases hstr : P.strict
      · exact .inl ⟨hstr, by rw [join_err hj]; rfl⟩
      · have hv := (hstep.1 hstr).2.2.2
        have hf : P.fin (G tid) := hdone tid (by simpa [Sched.canGo, hv] using hgo)
        obtain ⟨m₁, hj'⟩ := (hstep.2 hf).1 hstr
        rw [hj] at hj'; cases hj'
    | some (.ok ((), m₁)) =>
      simp only [hj] at h
      have hv : Thread.joinValid s.mem t tid = true := join_valid hj
      have hf : P.fin (G tid) := hdone tid (by simpa [Sched.canGo, hv] using hgo)
      exact err ((hstep.2 hf).2 m₁ hj) h rfl (by have e := join_ok hj; exact e)

variable (P) in
/-- The state between two turns keeps the protocol with the ghost values `G`: the invariant
holds, the kids are threads `1 … kids.size`, `main` waits and keeps the protocol with the
post `QM`, and each kid keeps it or has ended. -/
structure SInv {α : Type} (K : ThreadId → Unit → (ThreadId → γ) → Mem → Nat → Prop)
    (QM : α → (ThreadId → γ) → Mem → Nat → Prop) (s : Sched.State Tgt α) (G : ThreadId → γ) :
    Prop where
  inv : P.inv G s.mem
  size : s.mem.threads.size = s.kids.size + 1
  main : ∃ p, s.main = .paused p ∧ P.PausedOk 0 QM (G 0) p
  kids : ∀ i (h : i < s.kids.size), P.KidOk K (i + 1) (G (i + 1)) s.kids[i]

/-- A thread in `ready` waits and can go on. -/
theorem mem_ready {α : Type} {s : Sched.State Tgt α} {t : ThreadId} (h : t ∈ s.ready) :
    (t = 0 ∧ ∃ p, s.main = .paused p ∧ Sched.canGo s 0 p.op = true) ∨
    (∃ i p, t = i + 1 ∧ s.kids[i]? = some (.paused p) ∧ Sched.canGo s t p.op = true) := by
  unfold Sched.State.ready at h
  rw [Array.mem_append] at h
  rcases h with h | h
  · left
    split at h
    · rename_i p hp
      split at h
      · rename_i hc
        simp only [Array.mem_singleton] at h
        exact ⟨h, p, hp, hc⟩
      · simp at h
    · simp at h
  · right
    rw [Array.mem_filterMap] at h
    obtain ⟨⟨ts, i⟩, hmem, hf⟩ := h
    rw [Array.mem_zipIdx_iff_getElem?] at hmem
    cases ts with
    | paused p =>
      simp only at hf
      split at hf
      · rename_i hc
        simp only [Option.some.injEq] at hf
        subst hf
        exact ⟨i, p, rfl, hmem, hc⟩
      · simp at hf
    | done => simp at hf

/-- Every thread the scheduler resumes exists: `main` is thread `0` and kid `i` is thread
`i + 1`, below `kids.size + 1` (`SInv.size`). -/
theorem SInv.lt_size {α : Type} {QM : α → (ThreadId → γ) → Mem → Nat → Prop}
    {s : Sched.State Tgt α} {G : ThreadId → γ} (hs : P.SInv K QM s G) {u : ThreadId}
    (h : u < s.kids.size + 1) : u < s.mem.threads.size :=
  hs.size ▸ h

variable (P) in
/-- The part of `SInv` that also holds after `main`'s end (`Sched.tail`): `main` may have ended,
with a ghost value that satisfies `fin`. -/
structure KInv {α : Type} (K : ThreadId → Unit → (ThreadId → γ) → Mem → Nat → Prop)
    (s : Sched.State Tgt α) (G : ThreadId → γ) : Prop where
  inv : P.inv G s.mem
  size : s.mem.threads.size = s.kids.size + 1
  main : s.main = .done → P.fin (G 0)
  kids : ∀ i (h : i < s.kids.size), P.KidOk K (i + 1) (G (i + 1)) s.kids[i]

theorem SInv.kinv {α : Type} {QM : α → (ThreadId → γ) → Mem → Nat → Prop}
    {s : Sched.State Tgt α} {G : ThreadId → γ} (hs : P.SInv K QM s G) : P.KInv K s G :=
  ⟨hs.inv, hs.size, fun h => (by obtain ⟨p, hp, -⟩ := hs.main; rw [hp] at h; cases h), hs.kids⟩

theorem KInv.done {α : Type} {s : Sched.State Tgt α} {G : ThreadId → γ} (hs : P.KInv K s G) :
    ∀ u, s.isDone u = true → P.fin (G u) := by
  intro u hu
  unfold Sched.State.isDone at hu
  split at hu
  · rename_i hu0
    subst hu0
    split at hu
    · rename_i hm; exact hs.main hm
    · simp at hu
  · rename_i hu0
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu0
    split at hu
    · rename_i hk
      simp only [Nat.succ_sub_one] at hk
      rw [Array.getElem?_eq_some_iff] at hk
      obtain ⟨hlt, he⟩ := hk
      have := hs.kids j hlt
      rw [he] at this
      exact this
    · simp at hu

theorem SInv.done {α : Type} {QM : α → (ThreadId → γ) → Mem → Nat → Prop}
    {s : Sched.State Tgt α} {G : ThreadId → γ} (hs : P.SInv K QM s G) :
    ∀ u, s.isDone u = true → P.fin (G u) := hs.kinv.done

/-- The kids after a turn of thread `t` keep the protocol, except thread `t` itself. -/
theorem kids_after {kids kids₂ : Array (Sched.TS Tgt Unit)} {G G₂ G' : ThreadId → γ}
    {t : ThreadId} {R : Sched.TS Tgt Unit → Prop}
    (hk : ∀ i (h : i < kids.size), P.KidOk K (i + 1) (G (i + 1)) kids[i])
    (hagree : ∀ u, u < kids.size + 1 → G₂ u = G u)
    (hkids : kids₂ = kids ∨ ∃ nk, kids₂ = kids.push nk ∧
      P.KidOk K (kids.size + 1) (G₂ (kids.size + 1)) nk ∧ R nk)
    (hG' : ∀ u, u ≠ t → G' u = G₂ u) :
    ∀ i (h : i < kids₂.size), i + 1 ≠ t → P.KidOk K (i + 1) (G' (i + 1)) kids₂[i] := by
  intro i hi hne
  rw [hG' _ hne]
  rcases hkids with rfl | ⟨nk, rfl, hnk, -⟩
  · rw [hagree _ (by omega)]; exact hk i hi
  · rw [Array.getElem_push]
    split
    · rename_i hlt; rw [hagree _ (by omega)]; exact hk i hlt
    · rename_i hlt
      simp only [Array.size_push] at hi
      have : i = kids.size := by omega
      subst this; exact hnk

/-- An error of a kid's turn is one the protocol allows. -/
theorem KInv.turn_err {α : Type} (env : Env) (henv : env.spawn = .fallible → P.spawnFails = true)
    (dispatch : Tgt → ConcM Tgt Unit) (fuel : Nat) (o : Nat → Nat) {s : Sched.State Tgt α}
    {G : ThreadId → γ} (hs : P.KInv K s G) {i : Nat} {p : Sched.Paused Tgt Unit}
    (hk : s.kids[i]? = some (.paused p)) (hgo : Sched.canGo s (i + 1) p.op = true) {e : Error}
    (h : Sched.turn env dispatch fuel o (i + 1) s p = .error (some e)) : P.ErrOk e := by
  obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.mp hk
  have hok := hs.kids i hlt
  rw [he] at hok
  exact Proto.turn_err env henv dispatch fuel o hs.inv hs.size hok
    (hs.size ▸ Nat.succ_lt_succ hlt) (fun h0 => absurd h0 (Nat.succ_ne_zero _)) hgo hs.done h

/-- A kid's turn keeps the protocol, `main` and its ghost value. -/
theorem KInv.turn_ok {α : Type} (env : Env) (henv : env.spawn = .fallible → P.spawnFails = true)
    (dispatch : Tgt → ConcM Tgt Unit) (fuel : Nat) (o : Nat → Nat)
    (hdisp : ∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (dispatch tgt) (K u) G { m with current := u } n)
    (hK : ∀ u G m d, K u () G m d → P.QKid u () G m d)
    {s : Sched.State Tgt α} {G : ThreadId → γ} (hs : P.KInv K s G) {i : Nat}
    {p : Sched.Paused Tgt Unit} (hk : s.kids[i]? = some (.paused p))
    (hgo : Sched.canGo s (i + 1) p.op = true) {ts : Sched.TS Tgt Unit} {ov : Option Unit}
    {s₂ : Sched.State Tgt α}
    (h : Sched.turn env dispatch fuel o (i + 1) s p = .ok (ts, ov, s₂)) :
    s₂.main = s.main ∧ ∃ G', G' 0 = G 0 ∧ P.KInv K { s₂ with kids := s₂.kids.set! i ts } G' := by
  obtain ⟨hlt, he⟩ := Array.getElem?_eq_some_iff.mp hk
  have hok := hs.kids i hlt
  rw [he] at hok
  obtain ⟨G₂, hagree, hmain, hsize, hkids, hr⟩ := Proto.turn_ok env henv dispatch fuel o hdisp
    hs.inv hs.size hok (hs.size ▸ Nat.succ_lt_succ hlt) hgo hs.done h
  have hG0 : ∀ g, upd G₂ (i + 1) g 0 = G 0 := fun g => by
    rw [upd_ne G₂ g (show (0 : Nat) ≠ i + 1 by omega), hagree 0 (Nat.succ_pos _)]
  have hkids' : ∀ g (ts' : Sched.TS Tgt Unit), P.KidOk K (i + 1) g ts' →
      ∀ j (h : j < (s₂.kids.set! i ts').size),
        P.KidOk K (j + 1) (upd G₂ (i + 1) g (j + 1)) (s₂.kids.set! i ts')[j] := by
    intro g ts' hts j hj
    simp only [Array.set!, Array.size_setIfInBounds] at hj ⊢
    rw [Array.getElem_setIfInBounds hj]
    split
    · rename_i hij; subst hij; rw [upd_self]; exact hts
    · rename_i hij
      exact kids_after hs.kids hagree (hkids.imp_left And.left) (fun u hu => upd_ne G₂ g hu) j hj (by omega)
  have key : ∀ g (ts' : Sched.TS Tgt Unit), P.inv (upd G₂ (i + 1) g) s₂.mem → P.KidOk K (i + 1) g ts' →
      ∃ G', G' 0 = G 0 ∧ P.KInv K { s₂ with kids := s₂.kids.set! i ts' } G' := fun g ts' hi hts =>
    ⟨upd G₂ (i + 1) g, hG0 g, hi, by simp [hsize], fun hm => by rw [hG0]; exact hs.main (hmain ▸ hm),
      hkids' g ts' hts⟩
  refine ⟨hmain, ?_⟩
  rcases hr with ⟨-, p', g, rfl, hi, hpk, -⟩ | ⟨b, d, rfl, -, hq⟩
  · exact key g _ hi hpk
  · obtain ⟨g, hi, hfin⟩ := hK _ _ _ _ hq
    exact key g .done hi hfin

/-- The turns after `main`'s end keep its result, or end in an error that the protocol allows. -/
theorem tail_spec {α : Type} (env : Env) (henv : env.spawn = .fallible → P.spawnFails = true)
    (dispatch : Tgt → ConcM Tgt Unit) (o : Nat → Nat) (r₀ : α × Mem)
    (hdisp : ∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (dispatch tgt) (K u) G { m with current := u } n)
    (hK : ∀ u G m d, K u () G m d → P.QKid u () G m d) :
    ∀ (fuel : Nat) (s : Sched.State Tgt α) (G : ThreadId → γ), s.main = .done → P.KInv K s G →
      ∀ {e}, (Sched.tail env dispatch o r₀ fuel s).1 = some (.error e) → P.ErrOk e := by
  intro fuel
  induction fuel with
  | zero => intro s G _ _ e h; simp [Sched.tail] at h
  | succ fuel ih =>
    intro s G hm hs e h
    simp only [Sched.tail, Sched.State.choose, Nat.add_one_ne_zero, ↓reduceIte] at h
    split at h
    · simp at h
    split at h
    · simp at h
    rename_i hi0
    have hmem : s.ready[o s.step % (s.ready.size + 1) - 1]! ∈ s.ready := by
      have := Nat.mod_lt (o s.step) (show 0 < s.ready.size + 1 by omega)
      rw [getElem!_pos s.ready _ (by omega)]; exact Array.getElem_mem _
    generalize s.ready[o s.step % (s.ready.size + 1) - 1]! = t at h hmem
    -- The state after the choice: only `step` and `trace` differ.
    generalize hs₁ : ({ s with step := s.step + 1, trace := s.trace.push (s.ready.size + 1) } :
      Sched.State Tgt α) = s₁ at h
    have hS₁ : P.KInv K s₁ G := by rw [← hs₁]; exact ⟨hs.inv, hs.size, hs.main, hs.kids⟩
    have hm₁ : s₁.main = .done := by rw [← hs₁]; exact hm
    split at h
    · rename_i p hk
      rcases mem_ready hmem with ⟨-, p', hp', -⟩ | ⟨i, p', rfl, hi, hgo⟩
      · rw [hm] at hp'; cases hp'
      simp only [Nat.add_sub_cancel] at hk h
      rw [hk] at hi; cases hi
      have hk₁ : s₁.kids[i]? = some (.paused p) := by rw [← hs₁]; exact hk
      have hgo₁ : Sched.canGo s₁ (i + 1) p.op = true := by rw [← hs₁]; exact hgo
      split at h
      · simp at h
      · rename_i e' he
        simp only [Option.some.injEq, Except.error.injEq] at h
        subst h
        exact hS₁.turn_err env henv dispatch fuel o hk₁ hgo₁ he
      · rename_i ts ov s₂ ht
        obtain ⟨hmain, G', -, hS⟩ := hS₁.turn_ok env henv dispatch fuel o hdisp hK hk₁ hgo₁ ht
        exact ih { s₂ with kids := s₂.kids.set! i ts } G' (hmain.trans hm₁) hS h
    · simp at h

/-- A run's `ok` result keeps the value and the memory of `main`'s end. -/
theorem tail_ok {α : Type} (env : Env) (dispatch : Tgt → ConcM Tgt Unit) (o : Nat → Nat)
    (r₀ : α × Mem) : ∀ (fuel : Nat) (s : Sched.State Tgt α) {r},
      (Sched.tail env dispatch o r₀ fuel s).1 = some (.ok r) → r = r₀ := by
  intro fuel
  induction fuel with
  | zero => intro s r h; simpa [Sched.tail, eq_comm] using h
  | succ fuel ih =>
    intro s r h
    simp only [Sched.tail] at h
    repeat' split at h
    all_goals first
      | exact ih _ h
      | simpa [eq_comm] using h

/-- The turns after `main`'s end always have a result. -/
theorem mainEnds_ne_none {α : Type} (env : Env) (dispatch : Tgt → ConcM Tgt Unit) (o : Nat → Nat)
    (fuel : Nat) (v : α) (s : Sched.State Tgt α) :
    (Sched.mainEnds env dispatch o fuel v s).1 ≠ none := by
  have tail : ∀ (r₀ : α × Mem) (fuel : Nat) (s : Sched.State Tgt α),
      (Sched.tail env dispatch o r₀ fuel s).1 ≠ none := by
    intro r₀ fuel
    induction fuel with
    | zero => intro s; simp [Sched.tail]
    | succ fuel ih =>
      intro s
      simp only [Sched.tail]
      repeat' split
      all_goals first
        | exact ih _
        | simp
  unfold Sched.mainEnds
  split
  · exact tail _ _ _
  · simp

variable (P) in
/-- A result of a run: an `ok` result satisfies `QM`; if `main`'s end satisfies `MainEnd`, an error
is one the protocol allows (`ErrOk`): in strict mode only `.stackOverflow`, in partial correctness
also another error at which the native program stops, never `.unspecified` or
`.unsupportedTimer`. -/
def ResOk {α : Type} (QM : α → (ThreadId → γ) → Mem → Nat → Prop) (r : Except Error (α × Mem)) :
    Prop :=
  (∀ v m, r = .ok (v, m) → ∃ G d, QM v G m d) ∧
    ((∀ v G m d, QM v G m d → P.MainEnd G m) → ∀ e, r = .error e → P.ErrOk e)

theorem ResOk.ok {α : Type} {QM : α → (ThreadId → γ) → Mem → Nat → Prop} {v : α}
    {G : ThreadId → γ} {m : Mem} {d : Nat} (h : QM v G m d) : P.ResOk QM (.ok (v, m)) :=
  ⟨fun _ _ he => (by cases he; exact ⟨G, d, h⟩), fun _ _ he => by cases he⟩

theorem ResOk.error {α : Type} {QM : α → (ThreadId → γ) → Mem → Nat → Prop} {e : Error}
    (h : (∀ v G m d, QM v G m d → P.MainEnd G m) → P.ErrOk e) : P.ResOk QM (.error e) :=
  ⟨fun _ _ he => (by cases he), fun hQM _ he => by cases he; exact h hQM⟩

/-- `main`'s end, with the turns of the threads that are left. -/
theorem mainEnds_spec {α : Type} (env : Env) (henv : env.spawn = .fallible → P.spawnFails = true)
    (dispatch : Tgt → ConcM Tgt Unit) (o : Nat → Nat)
    {QM : α → (ThreadId → γ) → Mem → Nat → Prop}
    (hdisp : ∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (dispatch tgt) (K u) G { m with current := u } n)
    (hK : ∀ u G m d, K u () G m d → P.QKid u () G m d)
    {fuel : Nat} {s : Sched.State Tgt α} {G : ThreadId → γ} {v : α} {d : Nat}
    (hq : QM v G s.mem d) (hsz : s.mem.threads.size = s.kids.size + 1)
    (hkids : ∀ i (h : i < s.kids.size), P.KidOk K (i + 1) (G (i + 1)) s.kids[i])
    {r : Except Error (α × Mem)} (h : (Sched.mainEnds env dispatch o fuel v s).1 = some r) :
    P.ResOk QM r := by
  unfold Sched.mainEnds at h
  split at h
  · rename_i hrun
    match r, h with
    | .ok r, h => cases tail_ok env dispatch o _ fuel _ h; exact .ok hq
    | .error e, h =>
      refine .error fun hQM => ?_
      rcases hQM v G s.mem d hq with hc | ⟨⟨g, hi, hfin⟩, -⟩
      · rw [hc.no_detached] at hrun; cases hrun
      · exact tail_spec env henv dispatch o _ hdisp hK fuel { s with main := .done } (upd G 0 g) rfl
          ⟨hi, hsz, fun _ => by rw [upd_self]; exact hfin, fun i hi' => by
            rw [upd_ne G g (Nat.succ_ne_zero i)]; exact hkids i hi'⟩ h
  · cases h; exact .ok hq

/-- A valid join handle is not a gated deferred task. -/
theorem gated_of_joinValid {m : Mem} {t tid : ThreadId} (h : Thread.joinValid m t tid = true) :
    m.isGated tid = false := by
  unfold Thread.joinValid at h
  split at h
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1.2
  · cases h

/-- In strict mode a thread that waits at a join waits for a later thread that is not gated, and
`joins` holds of its ghost value; a thread at a futex wait keeps `Live`; a deferred task at its
`gate` is not `main` and `joins` holds of its ghost value. -/
theorem paused_info {β : Type} {t : ThreadId} {Q : β → (ThreadId → γ) → Mem → Nat → Prop} {g : γ}
    {p : Sched.Paused Tgt β} {G : ThreadId → γ} {m : Mem} (hstr : P.strict = true)
    (hp : P.PausedOk t Q g p) (hg : G t = g) (hi : P.inv G m) (ht : t < m.threads.size) :
    (∀ tid, p.op = .join tid → P.rank G m t < P.rank G m tid ∧ tid < m.threads.size ∧ P.joins (G t) ∧
      m.isGated tid = false) ∧
      (p.op.sleeps = true → P.Live t G m) ∧ (p.op = .gate → 0 < t ∧ P.joins (G t)) := by
  obtain ⟨d, op, k⟩ := p
  have hs := hp G m hg hi ht
  cases op with
  | join tid' =>
    exact ⟨fun tid h => (by cases h; exact ⟨(hs.1 hstr).1, (hs.1 hstr).2.1,
      (hs.1 hstr).2.2.1, gated_of_joinValid (hs.1 hstr).2.2.2⟩), fun h => (by cases h),
      fun h => (by cases h)⟩
  | wait | unfairWait =>
    exact ⟨fun _ h => (by cases h), fun _ => hs.1 hstr, fun h => (by cases h)⟩
  | gate => exact ⟨fun _ h => (by cases h), fun h => (by cases h), fun _ => hs.1 hstr⟩
  | yield | choose | pick | spawn | asyncChoice | spawnGated | wake =>
    exact ⟨fun _ h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩

/-- A waiting thread that can go on is in `ready`. -/
theorem ready_of_main {α : Type} {s : Sched.State Tgt α} {p : Sched.Paused Tgt α}
    (hp : s.main = .paused p) (hc : Sched.canGo s 0 p.op = true) : 0 ∈ s.ready := by
  unfold Sched.State.ready
  rw [Array.mem_append]; left
  simp [hp, hc]

theorem ready_of_kid {α : Type} {s : Sched.State Tgt α} {i : Nat} {p : Sched.Paused Tgt Unit}
    (hp : s.kids[i]? = some (.paused p)) (hc : Sched.canGo s (i + 1) p.op = true) :
    i + 1 ∈ s.ready := by
  unfold Sched.State.ready
  rw [Array.mem_append]; right
  rw [Array.mem_filterMap]
  refine ⟨(.paused p, i), Array.mem_zipIdx_iff_getElem?.mpr hp, ?_⟩
  simp [hc]

/-- In strict mode a thread that cannot go on waits at a join of a later thread that has not
ended and is not gated, or sleeps at a futex and keeps `Live`, or is a gated deferred task (not
`main`) whose ghost value satisfies `joins`. -/
theorem stuck_info {α β : Type} {s : Sched.State Tgt α} {t : ThreadId}
    {Q : β → (ThreadId → γ) → Mem → Nat → Prop} {p : Sched.Paused Tgt β} {G : ThreadId → γ}
    (hstr : P.strict = true) (hp : P.PausedOk t Q (G t) p) (hi : P.inv G s.mem)
    (ht : t < s.mem.threads.size) (hc : Sched.canGo s t p.op = false) :
    (∃ tid, P.rank G s.mem t < P.rank G s.mem tid ∧ tid < s.mem.threads.size ∧ P.joins (G t) ∧ s.isDone tid = false ∧
      s.mem.isGated tid = false) ∨
      (s.mem.waiters.any (·.1 == t) = true ∧ P.Live t G s.mem) ∨
      (s.mem.isGated t = true ∧ 0 < t ∧ P.joins (G t)) := by
  obtain ⟨hj, hw, hg⟩ := paused_info hstr hp rfl hi ht
  obtain ⟨d, op, k⟩ := p
  cases op with
  | join tid =>
    obtain ⟨h1, h2, h3, h4⟩ := hj tid rfl
    exact .inl ⟨tid, h1, h2, h3, by
      simp only [Sched.canGo, Bool.or_eq_false_iff, Bool.not_eq_false'] at hc
      exact hc.2, h4⟩
  | wait | unfairWait =>
    simp only [Sched.canGo, Bool.not_eq_false'] at hc
    exact .inr (.inl ⟨hc, hw rfl⟩)
  | gate =>
    simp only [Sched.canGo, Bool.not_eq_false'] at hc
    exact .inr (.inr ⟨hc, hg rfl⟩)
  | yield | choose | pick | spawn | asyncChoice | spawnGated | wake => simp [Sched.canGo] at hc

variable (P) in
/-- The ranks of the first `N` threads are bounded. -/
theorem rank_bound (G : ThreadId → γ) (m : Mem) (N : Nat) : ∃ M, ∀ u < N, P.rank G m u < M := by
  induction N with
  | zero => exact ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨Nat.max M (P.rank G m N + 1), fun u hu => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with h | rfl
    · exact Nat.lt_of_lt_of_le (hM u h) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)

/-- **No deadlock.** In strict mode a state that keeps the protocol has a thread that can go on.
A thread that cannot go on waits at a join of a thread of a higher rank (`Proto.rank`) that has
not ended, so it waits too; the ranks go up, so this ends at a thread that sleeps at a futex. Then every thread
has ended, sleeps, or waits at a join, which its `Live` excludes. -/
theorem ready_ne {α : Type} {QM : α → (ThreadId → γ) → Mem → Nat → Prop}
    {s : Sched.State Tgt α} {G : ThreadId → γ} (hstr : P.strict = true) (hs : P.SInv K QM s G)
    (hre : s.ready = #[]) : False := by
  have hsz := hs.size
  have hst : ∀ t, t < s.mem.threads.size → s.isDone t = false →
      (∃ tid, P.rank G s.mem t < P.rank G s.mem tid ∧ tid < s.mem.threads.size ∧ P.joins (G t) ∧ s.isDone tid = false ∧
        s.mem.isGated tid = false) ∨
        (s.mem.waiters.any (·.1 == t) = true ∧ P.Live t G s.mem) ∨
        (s.mem.isGated t = true ∧ 0 < t ∧ P.joins (G t)) := by
    intro t ht hnd
    by_cases h0 : t = 0
    · subst h0
      obtain ⟨p, hp, hok⟩ := hs.main
      apply stuck_info hstr hok hs.inv ht
      cases hc : Sched.canGo s 0 p.op
      · rfl
      · have := ready_of_main hp hc; rw [hre] at this; simp at this
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hi : i < s.kids.size := by unfold ThreadId at *; omega
      have hok := hs.kids i hi
      unfold Sched.State.isDone at hnd
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one] at hnd
      rw [Array.getElem?_eq_getElem hi] at hnd
      generalize hk : s.kids[i] = ts at hnd hok
      cases ts with
      | done => simp at hnd
      | paused p =>
        have hp : s.kids[i]? = some (.paused p) := by rw [Array.getElem?_eq_getElem hi, hk]
        apply stuck_info hstr hok hs.inv ht
        cases hc : Sched.canGo s (i + 1) p.op
        · rfl
        · have := ready_of_kid hp hc; rw [hre] at this; simp at this
  have hall : ∀ u < s.mem.threads.size, P.fin (G u) ∨ s.mem.waiters.any (·.1 == u) = true ∨
      P.joins (G u) := by
    intro u hu
    cases hd : s.isDone u
    · rcases hst u hu hd with ⟨_, _, _, hj, _⟩ | ⟨hw, _⟩ | ⟨-, -, hj⟩
      · exact .inr (.inr hj)
      · exact .inr (.inl hw)
      · exact .inr (.inr hj)
    · exact .inl (hs.done u hd)
  -- Follow the joins from `main`: each target is not gated, so the chain ends at a futex sleeper.
  obtain ⟨M, hM⟩ := rank_bound P G s.mem s.mem.threads.size
  have hup : ∀ d t, M - P.rank G s.mem t = d → t < s.mem.threads.size →
      s.isDone t = false → (t = 0 ∨ s.mem.isGated t = false) → False := by
    intro d
    induction d using Nat.strongRecOn with
    | _ d ih =>
      intro t hd ht hnd hng
      rcases hst t ht hnd with ⟨tid, h1, h2, -, h3, h4⟩ | ⟨hw, hl⟩ | ⟨hg, h0, -⟩
      · have := hM tid h2
        exact ih (M - P.rank G s.mem tid) (by omega) tid rfl h2 h3 (.inr h4)
      · exact hl hw hall
      · rcases hng with rfl | hng
        · exact absurd h0 (Nat.lt_irrefl 0)
        · rw [hg] at hng; cases hng
  obtain ⟨p, hp, -⟩ := hs.main
  exact hup _ 0 rfl (by rw [hsz]; exact Nat.succ_pos _) (by simp [Sched.State.isDone, hp]) (.inl rfl)

/-- Up to `fuel` turns from a state that keeps the protocol: a result is `ResOk`. -/
theorem go_spec {α : Type} (env : Env) (henv : env.spawn = .fallible → P.spawnFails = true)
    (dispatch : Tgt → ConcM Tgt Unit) (o : Nat → Nat)
    {QM : α → (ThreadId → γ) → Mem → Nat → Prop}
    (hdisp : ∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (dispatch tgt) (K u) G { m with current := u } n)
    (hK : ∀ u G m d, K u () G m d → P.QKid u () G m d) :
    ∀ (fuel : Nat) (s : Sched.State Tgt α) (G : ThreadId → γ), P.SInv K QM s G →
      ∀ {r}, (Sched.go env dispatch o fuel s).1 = some r → P.ResOk QM r := by
  intro fuel
  induction fuel with
  | zero => intro s G _ r h; simp [Sched.go] at h
  | succ fuel ih =>
    intro s G hs r h
    simp only [Sched.go, Sched.nextWith, Sched.State.choose] at h
    split at h
    · rename_i hemp
      have hrun : s.anyRunning = true := by
        obtain ⟨p, hp, -⟩ := hs.main; simp [Sched.State.anyRunning, hp]
      simp only [hrun, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine .error fun _ => ?_
      cases hstr : P.strict
      · exact .inl ⟨hstr, rfl⟩
      · exact (ready_ne hstr hs (Array.isEmpty_iff.mp hemp)).elim
    · rename_i hne
      have hpos : 0 < s.ready.size := by
        rw [Array.isEmpty_iff_size_eq_zero] at hne; omega
      simp only [Nat.pos_iff_ne_zero.mp hpos, ite_false] at h
      have hmem : s.ready[o s.step % s.ready.size]! ∈ s.ready := by
        rw [getElem!_pos s.ready _ (Nat.mod_lt _ hpos)]; exact Array.getElem_mem _
      generalize s.ready[o s.step % s.ready.size]! = t at h hmem
      -- The state after the choice: only `step` and `trace` differ.
      generalize hs₁ : ({ s with step := s.step + 1, trace := s.trace.push s.ready.size } :
        Sched.State Tgt α) = s₁ at h
      have hS₁ : P.SInv K QM s₁ G := by rw [← hs₁]; exact ⟨hs.inv, hs.size, hs.main, hs.kids⟩
      have hm₁ : s₁.main = s.main := by rw [← hs₁]
      have hk₁ : s₁.kids = s.kids := by rw [← hs₁]
      have hgo₁ : ∀ t (op : SyncOp Tgt), Sched.canGo s t op = true → Sched.canGo s₁ t op = true := by
        intro t op h; rw [← hs₁]; exact h
      split at h
      · -- `main`'s turn
        rename_i ht0
        subst ht0
        obtain ⟨p₀, hp₀, hok⟩ := hs.main
        rw [hp₀] at h
        have hgo : Sched.canGo s₁ 0 p₀.op = true := by
          rcases mem_ready hmem with ⟨-, p, hp, hgo⟩ | ⟨i, _, hi, -⟩
          · rw [hp₀] at hp; cases hp; exact hgo₁ _ _ hgo
          · exact absurd hi.symm (Nat.succ_ne_zero i)
        simp only at h
        split at h
        · rename_i e he
          cases e with
          | none => simp [Sched.outOf] at h
          | some e' =>
            simp only [Sched.outOf, Option.some.injEq] at h
            subst h
            exact .error fun hQM => turn_err env henv dispatch fuel o hS₁.inv hS₁.size hok
              (hS₁.lt_size (Nat.succ_pos _)) (fun _ => hQM) hgo hS₁.done he
        · rename_i ts v' s₂ ht
          obtain ⟨G₂, hagree, -, hsize, hkids, hr⟩ := turn_ok env henv dispatch fuel o hdisp
            hS₁.inv hS₁.size hok (hS₁.lt_size (Nat.succ_pos _)) hgo hS₁.done ht
          rcases hr with ⟨hov, -⟩ | ⟨b, d, -, hov, hq⟩
          · cases hov
          · cases hov
            exact mainEnds_spec env henv dispatch o hdisp hK hq hsize (fun i hi' =>
              kids_after (t := 0) hS₁.kids hagree (hkids.imp_left And.left) (fun _ _ => rfl) i hi'
                (Nat.succ_ne_zero i)) h
        · rename_i ts s₂ ht
          obtain ⟨G₂, hagree, hmain, hsize, hkids, hr⟩ := turn_ok env henv dispatch fuel o hdisp
            hS₁.inv hS₁.size hok (hS₁.lt_size (Nat.succ_pos _)) hgo hS₁.done ht
          rcases hr with ⟨-, p', g, rfl, hi, hpk, -⟩ | ⟨b, d, -, hov, -⟩
          · refine ih { s₂ with main := .paused p' } (upd G₂ 0 g)
              ⟨hi, hsize, ⟨p', rfl, by rw [upd_self]; exact hpk⟩, ?_⟩ h
            intro i hi'
            exact kids_after hS₁.kids hagree (hkids.imp_left And.left) (fun u hu => upd_ne G₂ g hu) i hi' (by omega)
          · cases hov
      · -- a kid's turn
        rename_i ht0
        split at h
        · rename_i p hk
          rcases mem_ready hmem with ⟨h0, -⟩ | ⟨i, p', rfl, hi, hgo⟩
          · exact absurd h0 ht0
          simp only [Nat.add_sub_cancel] at hk
          rw [hk] at hi; cases hi
          rw [← hk₁] at hk
          split at h
          · rename_i e he
            cases e with
            | none => simp [Sched.outOf] at h
            | some e' =>
              simp only [Sched.outOf, Option.some.injEq] at h
              subst h
              exact .error fun _ => hS₁.kinv.turn_err env henv dispatch fuel o hk (hgo₁ _ _ hgo) he
          · rename_i ts ov s₂ ht
            obtain ⟨hmain, G', hG0, hS⟩ := hS₁.kinv.turn_ok env henv dispatch fuel o hdisp hK hk
              (hgo₁ _ _ hgo) ht
            obtain ⟨p₀, hp₀, hok₀⟩ := hS₁.main
            exact ih { s₂ with kids := s₂.kids.set! i ts } G'
              ⟨hS.inv, hS.size, ⟨p₀, hmain ▸ hp₀, by rw [hG0]; exact hok₀⟩, hS.kids⟩ h
        · simp at h

/-- An `available` environment: no thread assignment fails, so every proof covers it. -/
theorem of_available {env : Env} (h : env.spawn = .available) :
    env.spawn = .fallible → P.spawnFails = true := fun h' => by rw [h] at h'; cases h'

/-- **Soundness, with the errors.** Every result of a run, under every schedule `o` and every
`fuel`, is `ResOk`: an `ok` result satisfies `QM`, and if `main`'s end satisfies `MainEnd`, an error is
one the protocol allows (`ErrOk`). -/
theorem run_specE {α : Type} (env : Env) (henv : env.spawn = .fallible → P.spawnFails = true)
    (dispatch : Tgt → ConcM Tgt Unit) {main : ConcM Tgt α} {m0 : Mem}
    {QM : α → (ThreadId → γ) → Mem → Nat → Prop} (G0 : ThreadId → γ)
    (hdisp : ∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (dispatch tgt) (P.QKid u) G { m with current := u } n)
    (hsize : m0.threads.size = 1)
    (hmain : ∀ n, P.WP 0 main QM G0 { m0 with current := 0 } n)
    {fuel : Nat} {o : Nat → Nat} {r : Except Error (α × Mem)}
    (h : (Sched.run env dispatch fuel o main m0).run = some r) : P.ResOk QM r := by
  simp only [Sched.run, Sched.runTrace, Sched.startWith, ExceptT.run, ExceptT.mk] at h
  have hsafe : P.Safe 0 QM 1 G0 (main fuel { m0 with current := 0 }) := by
    have := hmain fuel; unfold WP at this; rwa [show ({ m0 with current := 0 } : Mem).threads.size = 1
      from hsize] at this
  split at h
  · rename_i e he
    cases e with
    | none => simp [Sched.outOf] at h
    | some e' =>
      simp only [Sched.outOf, Option.some.injEq] at h
      subst h
      exact .error fun hQM => settle_err hsafe (fun _ => hQM) (Nat.le_refl _)
        (fun i hi => by simp at hi) he
  · rename_i ts v' s₁ hs
    obtain ⟨-, -, hr⟩ := settle_ok hsafe hs
    simp only [Option.some.injEq] at h
    subst h
    rcases hr with ⟨hov, -⟩ | ⟨b, d, -, hov, hq⟩
    · cases hov
    · cases hov; exact .ok hq
  · rename_i ts s₁ hs
    obtain ⟨e, hN, hr⟩ := settle_ok hsafe hs
    rcases hr with ⟨-, p, g, rfl, hi, hpk, -⟩ | ⟨b, d, -, hov, -⟩
    · refine go_spec env henv dispatch o hdisp (fun _ _ _ _ h => h) fuel { s₁ with main := .paused p } (upd G0 0 g)
        ⟨hi, ?_, ⟨p, rfl, by rw [upd_self]; exact hpk⟩, ?_⟩ h
      · show s₁.mem.threads.size = s₁.kids.size + 1
        rw [hN, e]; rfl
      · intro i hi
        have : s₁.kids.size = 0 := by rw [e]; rfl
        simp only [this] at hi; omega
    · cases hov

variable (P) in
/-- A result of a run: an `ok` result satisfies `QM`; in strict mode it is not an error. -/
def Good {α : Type} (QM : α → (ThreadId → γ) → Mem → Nat → Prop) (r : Except Error (α × Mem)) :
    Prop :=
  (∀ v m, r = .ok (v, m) → ∃ G d, QM v G m d) ∧
    (P.strict = true → ∀ e, e ≠ .stackOverflow → r ≠ .error e)

/-- **Soundness.** If `main` keeps the protocol from the start with the post `QM`, and each
spawn target that the protocol allows keeps it with the post `QKid`, then every result of a
run, under every schedule `o` and every `fuel`, is `Good`: an `ok` result satisfies `QM`, and in
strict mode no run gives an error (no data race, no deadlock, no panic), nor does a thread that
runs on after `main`'s end (`MainEnd`). -/
theorem run_spec_end {α : Type} (env : Env) (henv : env.spawn = .fallible → P.spawnFails = true)
    (dispatch : Tgt → ConcM Tgt Unit) {main : ConcM Tgt α} {m0 : Mem}
    {QM : α → (ThreadId → γ) → Mem → Nat → Prop} (G0 : ThreadId → γ)
    (hdisp : ∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (dispatch tgt) (P.QKid u) G { m with current := u } n)
    (hQM : P.strict = true → ∀ v G m d, QM v G m d → P.MainEnd G m)
    (hsize : m0.threads.size = 1)
    (hmain : ∀ n, P.WP 0 main QM G0 { m0 with current := 0 } n)
    {fuel : Nat} {o : Nat → Nat} {r : Except Error (α × Mem)}
    (h : (Sched.run env dispatch fuel o main m0).run = some r) : P.Good QM r := by
  obtain ⟨hok, herr⟩ := run_specE env henv dispatch G0 hdisp hsize hmain h
  refine ⟨hok, fun hstr e hne he => ?_⟩
  rcases herr (hQM hstr) e he with ⟨hf, -⟩ | hso
  · rw [hstr] at hf; cases hf
  · exact hne hso

/-- `run_spec_end` for a `main` that leaves no thread behind (`allConsumed`). -/
theorem run_spec {α : Type} (env : Env) (henv : env.spawn = .fallible → P.spawnFails = true)
    (dispatch : Tgt → ConcM Tgt Unit) {main : ConcM Tgt α} {m0 : Mem}
    {QM : α → (ThreadId → γ) → Mem → Nat → Prop} (G0 : ThreadId → γ)
    (hdisp : ∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (dispatch tgt) (P.QKid u) G { m with current := u } n)
    (hQM : P.strict = true → ∀ v G m d, QM v G m d → allConsumed m)
    (hsize : m0.threads.size = 1)
    (hmain : ∀ n, P.WP 0 main QM G0 { m0 with current := 0 } n)
    {fuel : Nat} {o : Nat → Nat} {r : Except Error (α × Mem)}
    (h : (Sched.run env dispatch fuel o main m0).run = some r) : P.Good QM r :=
  run_spec_end env henv dispatch G0 hdisp (fun hstr v G m d hq => .inl (hQM hstr v G m d hq))
    hsize hmain h

/-- Partial correctness: every `ok` result of a run satisfies `QM`. -/
theorem run_sound {α : Type} (env : Env) (henv : env.spawn = .fallible → P.spawnFails = true)
    (dispatch : Tgt → ConcM Tgt Unit) {main : ConcM Tgt α} {m0 : Mem}
    {QM : α → (ThreadId → γ) → Mem → Nat → Prop} (G0 : ThreadId → γ)
    (hdisp : ∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (dispatch tgt) (P.QKid u) G { m with current := u } n)
    (hQM : P.strict = true → ∀ v G m d, QM v G m d → allConsumed m)
    (hsize : m0.threads.size = 1)
    (hmain : ∀ n, P.WP 0 main QM G0 { m0 with current := 0 } n)
    {fuel : Nat} {o : Nat → Nat} {v : α} {m : Mem}
    (h : (Sched.run env dispatch fuel o main m0).run = some (.ok (v, m))) :
    ∃ G d, QM v G m d :=
  (run_spec env henv dispatch G0 hdisp hQM hsize hmain h).1 v m rfl

/-- **No error.** In strict mode no run, under any schedule, gives an error other than
`.stackOverflow` (a stack block without room in the address space, or a frame over the stack
budget: premise STK-01, which every partial statement reads as non-termination). -/
theorem run_safe {α : Type} (env : Env) (henv : env.spawn = .fallible → P.spawnFails = true)
    (dispatch : Tgt → ConcM Tgt Unit) {main : ConcM Tgt α} {m0 : Mem}
    {QM : α → (ThreadId → γ) → Mem → Nat → Prop} (G0 : ThreadId → γ) (hstr : P.strict = true)
    (hdisp : ∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (dispatch tgt) (P.QKid u) G { m with current := u } n)
    (hQM : ∀ v G m d, QM v G m d → allConsumed m)
    (hsize : m0.threads.size = 1)
    (hmain : ∀ n, P.WP 0 main QM G0 { m0 with current := 0 } n)
    {fuel : Nat} {o : Nat → Nat} {e : Error} (he : e ≠ .stackOverflow) :
    (Sched.run env dispatch fuel o main m0).run ≠ some (.error e) := fun h =>
  (run_spec env henv dispatch G0 hdisp (fun _ => hQM) hsize hmain h).2 hstr e he rfl

/-- **Only native stops.** In every mode a run, under any schedule, ends in an error only where
the native program stops too (`Error.nativeStops`: a safety panic, illegal behaviour, a trap, a
deadlock, a stack overflow under premise STK-01): never `.unspecified` or `.unsupportedTimer`,
after which the native program goes on. With `run_sound` this is the full reading of a partial
result: every run that returns satisfies `QM`, and every other run stops natively or does not
end (audit soundness-2026-10-14 S4). -/
theorem run_native {α : Type} (env : Env) (henv : env.spawn = .fallible → P.spawnFails = true)
    (dispatch : Tgt → ConcM Tgt Unit) {main : ConcM Tgt α} {m0 : Mem}
    {QM : α → (ThreadId → γ) → Mem → Nat → Prop} (G0 : ThreadId → γ)
    (hdisp : ∀ tgt g, P.init tgt g → ∀ u G m n, 0 < u → G u = g → P.inv G m →
      P.WP u (dispatch tgt) (P.QKid u) G { m with current := u } n)
    (hQM : ∀ v G m d, QM v G m d → P.MainEnd G m)
    (hsize : m0.threads.size = 1)
    (hmain : ∀ n, P.WP 0 main QM G0 { m0 with current := 0 } n)
    {fuel : Nat} {o : Nat → Nat} {e : Error}
    (h : (Sched.run env dispatch fuel o main m0).run = some (.error e)) : e.nativeStops := by
  rcases (run_specE env henv dispatch G0 hdisp hsize hmain h).2 hQM e rfl with ⟨-, hn⟩ | rfl
  · exact hn
  · rfl

end Proto
end Conc
end Zig
