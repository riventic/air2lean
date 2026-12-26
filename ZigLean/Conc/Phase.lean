import ZigLean.Conc.Lemmas

/-!
# Two protocols one after the other

A program that makes a sync object after its first threads ended has no state of that object's
protocol before: a lock's invariant speaks about the lock's word at every stop. `phased P₁ P₂` is a
protocol for the whole program. It holds `P₁` until `main` has joined every thread that it spawned so
far, and `P₂` from then on. The proofs of the two parts do not know each other:

- **A run under `P₁`** is a run under `phased P₁ P₂` (`WP.phase₁`), and so is one under `P₂`
  (`WP.phase₂`), for every thread and every code. The post says also what `main` needs for the switch
  (`Early`, `Late`).
- **A join in the first phase** (`WP.phaseJoin`) records that the thread has ended.
- **The switch** (`Early.late`): when `main` has joined all its threads, it goes on under `P₂`, whose
  ghost values start with `gE` at each thread that has ended and with `gN` at every other. `main` shows
  `P₂`'s invariant for them at its next stop.
- **A thread that starts in either phase** (`phased_kid`): from the two protocols' own runs of the
  spawn targets.

Nothing here is about a lock: `P₁` and `P₂` are any two protocols with the same mode (`strict`), spawn
policy and join order, which reads no ghost value (`hr`), without a turn cost.
-/

namespace Zig.Conc

/-- A thread's ghost value: there is no such thread, it runs in the first phase, it ended there, or it
runs in the second phase. `S`: threads that it knows to have ended (`main` joined them). -/
inductive Phased (γ₁ γ₂ : Type) where
  | none
  | old (g : γ₁) (S : List ThreadId)
  | done (g : γ₁)
  | new (g : γ₂)

namespace Phased

variable {γ₁ γ₂ : Type}

/-- It runs in the first phase. -/
def isOld : Phased γ₁ γ₂ → Prop
  | .old .. => True
  | _ => False

/-- It ended in the first phase. -/
def isDone : Phased γ₁ γ₂ → Prop
  | .done _ => True
  | _ => False

/-- The ghost value in the second phase: `gE` for a thread that ended before it. -/
def late (gN gE : γ₂) : Phased γ₁ γ₂ → γ₂
  | .none | .old .. => gN
  | .done _ => gE
  | .new g => g

end Phased

namespace Proto

variable {Tgt γ₁ γ₂ α σ : Type} (P₁ : Proto Tgt γ₁) (P₂ : Proto Tgt γ₂) (gN gE : γ₂)

/-- **The first phase** with `n` threads: the ghost values `G₁` of `P₁`. -/
def Early (G : ThreadId → Phased γ₁ γ₂) (G₁ : ThreadId → γ₁) (n : Nat) : Prop :=
  (∀ u : ThreadId, n ≤ u → G u = .none) ∧ ∀ u, match G u with
    | .none => True
    | .old g S => G₁ u = g ∧ ∀ v ∈ S, (G v).isDone
    | .done g => G₁ u = g ∧ P₁.fin g
    | .new _ => False

/-- **The two protocols one after the other** (module doc). -/
def phased : Proto Tgt (Phased γ₁ γ₂) where
  inv G m := (∃ G₁, Early P₁ G G₁ m.threads.size ∧ P₁.inv G₁ m) ∨
    ((∀ u, ¬ (G u).isOld) ∧ P₂.inv (fun u => (G u).late gN gE) m)
  init tgt
    | .old g S => S = [] ∧ P₁.init tgt g
    | .new g => P₂.init tgt g
    | _ => False
  fin
    | .done g => P₁.fin g
    | .new g => P₂.fin g
    | _ => False
  strict := P₂.strict
  joins
    | .old g _ => P₁.joins g
    | .new g => P₂.joins g
    | _ => False
  rank G := P₂.rank fun u => (G u).late gN gE
  spawnFails := P₂.spawnFails

variable {P₁ P₂ gN gE} {G : ThreadId → Phased γ₁ γ₂} {G₁ : ThreadId → γ₁} {t : ThreadId}
  {S : List ThreadId} {m : Mem} {n : Nat}

/-! ## The first phase -/

namespace Early

/-- A step of `t` to the ghost value `g`. -/
theorem upd (h : Early P₁ G G₁ n) {g₀ : γ₁} (ht : G t = .old g₀ S) (g : γ₁) :
    Early P₁ (Conc.upd G t (.old g S)) (Conc.upd G₁ t g) n := by
  have hS : ∀ (v : ThreadId) (S' : List ThreadId), (∀ w ∈ S', (G w).isDone) → v ∈ S' →
      (Conc.upd G t (.old g S) v).isDone := fun v S' hd hv => by
    have := hd v hv
    rwa [upd_ne _ _ (fun e => by rw [e, ht] at this; exact this)]
  refine ⟨fun u hu => ?_, fun u => ?_⟩
  · rw [upd_ne _ _ (fun e => by have := h.1 u hu; rw [e, ht] at this; cases this)]; exact h.1 u hu
  · have hu := h.2 u
    by_cases e : u = t
    · subst e
      rw [ht] at hu
      rw [upd_self, upd_self]
      exact ⟨rfl, fun v hv => hS v S hu.2 hv⟩
    · rw [upd_ne _ _ e, upd_ne _ _ e]
      revert hu
      cases G u with
      | old g' S' => exact fun ⟨h1, h2⟩ => ⟨h1, fun v hv => hS v S' h2 hv⟩
      | none => exact id
      | done => exact id
      | new => exact id

/-- `t` ends with the ghost value `g`. -/
theorem finish (h : Early P₁ G G₁ n) {g₀ : γ₁} (ht : G t = .old g₀ S) {g : γ₁} (hg : P₁.fin g) :
    Early P₁ (Conc.upd G t (.done g)) (Conc.upd G₁ t g) n := by
  have hd : ∀ v, (G v).isDone → (Conc.upd G t (.done g) v).isDone := fun v hv => by
    by_cases e : v = t
    · subst e; rw [upd_self]; trivial
    · rwa [upd_ne _ _ e]
  refine ⟨fun u hu => ?_, fun u => ?_⟩
  · rw [upd_ne _ _ (fun e => by have := h.1 u hu; rw [e, ht] at this; cases this)]; exact h.1 u hu
  · have hu := h.2 u
    by_cases e : u = t
    · subst e; rw [upd_self, upd_self]; exact ⟨rfl, hg⟩
    · rw [upd_ne _ _ e, upd_ne _ _ e]
      revert hu
      cases G u with
      | old => exact fun ⟨h1, h2⟩ => ⟨h1, fun v hv => hd v (h2 v hv)⟩
      | none => exact id
      | done => exact id
      | new => exact id

/-- A new thread starts with the ghost value `g`. -/
theorem fork (h : Early P₁ G G₁ n) (g : γ₁) :
    Early P₁ (Conc.upd G n (.old g [])) (Conc.upd G₁ n g) (n + 1) := by
  have hn : G n = .none := h.1 n (Nat.le_refl _)
  refine ⟨fun u hu => ?_, fun u => ?_⟩
  · rw [upd_ne _ _ (Nat.ne_of_gt hu)]; exact h.1 u (Nat.le_of_succ_le hu)
  · have hu := h.2 u
    by_cases e : u = n
    · subst e; rw [upd_self, upd_self]; exact ⟨rfl, nofun⟩
    · rw [upd_ne _ _ e, upd_ne _ _ e]
      revert hu
      cases G u with
      | old => exact fun ⟨h1, h2⟩ => ⟨h1, fun v hv => by
          have := h2 v hv
          rwa [upd_ne _ _ (fun e => by rw [e, hn] at this; exact this)]⟩
      | none => exact id
      | done => exact id
      | new => exact id

/-- A thread knows that `u` has ended. -/
theorem know (h : Early P₁ G G₁ n) {g₀ : γ₁} (ht : G t = .old g₀ S) {u : ThreadId}
    (hu : (G u).isDone) : Early P₁ (Conc.upd G t (.old g₀ (u :: S))) G₁ n := by
  have hd : ∀ v, (G v).isDone → (Conc.upd G t (.old g₀ (u :: S)) v).isDone := fun v hv => by
    rwa [upd_ne _ _ (fun e => by rw [e, ht] at hv; exact hv)]
  refine ⟨fun v hv => ?_, fun v => ?_⟩
  · rw [upd_ne _ _ (fun e => by have := h.1 v hv; rw [e, ht] at this; cases this)]; exact h.1 v hv
  · have hv := h.2 v
    by_cases e : v = t
    · subst e
      rw [ht] at hv; rw [upd_self]
      exact ⟨hv.1, fun w hw => hd w (by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hu
        · exact hv.2 w hw)⟩
    · rw [upd_ne _ _ e]
      revert hv
      cases G v with
      | old => exact fun ⟨h1, h2⟩ => ⟨h1, fun w hw => hd w (h2 w hw)⟩
      | none => exact id
      | done => exact id
      | new => exact id

/-- **The switch**: `main` has joined every thread but itself, so no other thread runs in the first
phase, and the ghost values of the second phase are `gE` at the threads that ended and `gN` else. -/
theorem late {g₀ : γ₁} (h : Early P₁ (Conc.upd G 0 (.old g₀ S)) G₁ n)
    (hall : ∀ u : ThreadId, u ≠ 0 → u < n → u ∈ S) :
    (∀ u, u ≠ 0 → ¬ (G u).isOld) ∧
      ∀ g : γ₂, Conc.upd (fun u => (G u).late gN gE) 0 g =
        Conc.upd (fun u => if u < n then gE else gN) 0 g := by
  have key : ∀ u, u ≠ 0 → if u < n then (G u).isDone else G u = .none := fun u hu => by
    split
    · have h0 := h.2 0
      rw [upd_self] at h0
      have := h0.2 u (hall u hu ‹_›)
      rwa [upd_ne _ _ hu] at this
    · have := h.1 u (Nat.le_of_not_lt ‹_›)
      rwa [upd_ne _ _ hu] at this
  refine ⟨fun u hu ho => ?_, fun g => funext fun u => ?_⟩
  · have := key u hu
    split at this
    · revert this ho; cases G u <;> exact fun h h' => by first | exact h | exact h'
    · rw [this] at ho; exact ho
  · by_cases hu : u = 0
    · subst hu; rw [upd_self, upd_self]
    · rw [upd_ne _ _ hu, upd_ne _ _ hu]
      have := key u hu
      split at this
      · rw [ite_eq_left ‹_›]; revert this; cases G u <;> first | exact False.elim | exact fun _ => rfl
      · rw [ite_eq_right ‹_›, this]; rfl

end Early

section First

variable (hs : P₁.strict = P₂.strict) (hr : ∀ G₁ G₂ m, P₁.rank G₁ m = P₂.rank G₂ m)
  (hf : P₁.spawnFails = P₂.spawnFails)

/-- `P₁`'s deadlock rule at a sleep. -/
theorem Early.live (h : Early P₁ G G₁ m.threads.size) (hl : P₁.Live t G₁ m) :
    (phased P₁ P₂ gN gE).Live t G m := fun hw hall => hl hw fun u hu => by
  have h1 := h.2 u
  have h2 := hall u hu
  revert h1 h2
  cases G u with
  | none => intro _ h; rcases h with h | h | h
            · exact h.elim
            · exact .inr (.inl h)
            · exact h.elim
  | old => intro h1 h; rw [h1.1]; rcases h with h | h
           · exact h.elim
           · exact .inr h
  | done => intro h1 _; rw [h1.1]; exact .inl h1.2
  | new => intro h1; exact h1.elim

include hs hr hf

/-- `P₁`'s step of a thread that runs in the first phase. -/
theorem Early.step {op : SyncOp Tgt} (h : Early P₁ G G₁ m.threads.size) {g₀ : γ₁}
    (ht : G t = .old g₀ S)
    {K₁ : op.Resp → (ThreadId → γ₁) → Mem → Prop}
    {K : op.Resp → (ThreadId → Phased γ₁ γ₂) → Mem → Prop}
    (hK : ∀ r G' G₁' m', Early P₁ G' G₁' m'.threads.size → (∃ g, G' t = .old g S) →
      K₁ r G₁' m' → K r G' m')
    (hst : P₁.Step t op G₁ m K₁) : (phased P₁ P₂ gN gE).Step t op G m K := by
  have hg : G₁ t = g₀ := by have := h.2 t; rw [ht] at this; exact this.1
  have hj : P₁.joins (G₁ t) → (phased P₁ P₂ gN gE).joins (G t) := fun h => by
    rw [ht]; rw [hg] at h; exact h
  have hc : ∀ {c : ThreadId} {m' : Mem}, c = m.threads.size → m'.threads.size = m.threads.size + 1 → ∀ g,
      Early P₁ (Conc.upd G c (.old g [])) (Conc.upd G₁ c g) m'.threads.size ∧
        ∃ g', Conc.upd G c (.old g []) t = .old g' S := fun {c m'} e hm g => by
    subst e
    refine ⟨by rw [hm]; exact h.fork g, g₀, ?_⟩
    rw [upd_ne _ _ (fun e => by have := h.1 t (Nat.le_of_eq e.symm); rw [ht] at this; cases this)]
    exact ht
  cases op with
  | yield => exact hK _ _ _ _ h ⟨_, ht⟩ hst
  | wake p k =>
    intro cs m' hr'
    obtain ⟨m₁, e, hth⟩ := futexWake_ok p k cs { m with current := t }
    have e' : m' = m₁ := congrArg Prod.snd (Except.ok.inj (Option.some.inj (hr'.symm.trans e)))
    exact hK _ _ _ _ (by rw [e', hth]; exact h) ⟨_, ht⟩ (hst cs m' hr')
  | choose | pick => exact fun c hc => hK _ _ _ _ h ⟨_, ht⟩ (hst c hc)
  | asyncChoice => exact fun c hc => hK _ _ _ _ h ⟨_, ht⟩ (hst c hc)
  | wait | unfairWait =>
    refine ⟨fun hs' => h.live (hst.1 (hs.trans hs')), fun hq =>
      ⟨fun hs' => (hst.2 hq).1 (hs.trans hs'), (hst.2 hq).2.1, fun b m' hr' => ?_⟩⟩
    have hth : m'.threads = m.threads := by
      with_reducible
        first | exact (futexWait_threads hr').trans rfl | exact (unfairWait_threads hr').trans rfl
    have hE : Early P₁ G G₁ m'.threads.size := by rw [hth]; exact h
    have := (hst.2 hq).2.2 b m' hr'
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at this ⊢
    · exact hK _ _ _ _ hE ⟨_, ht⟩ this
    · exact ⟨.inl ⟨_, hE, this.1⟩, hK _ _ _ _ h ⟨_, ht⟩ this.2⟩
  | spawn tgt =>
    obtain ⟨hf', g, hg, hk⟩ := hst
    exact ⟨fun hp e => hK _ _ _ _ h ⟨_, ht⟩ (hf' (hf.trans hp) e), .old g [], ⟨rfl, hg⟩,
      fun c m' hr' => let ⟨h1, h2⟩ := hc (fork_ok hr').1 (fork_ok hr').2 g
        hK _ _ _ _ h1 h2 (hk c m' hr')⟩
  | spawnGated tgt =>
    obtain ⟨g, hg, hj', hk⟩ := hst
    exact ⟨.old g [], ⟨rfl, hg⟩, fun hs' => hj' (hs.trans hs'),
      fun c m' hr' => let ⟨h1, h2⟩ := hc (forkGated_ok hr').1 (forkGated_ok hr').2 g
        hK _ _ _ _ h1 h2 (hk c m' hr')⟩
  | gate => exact ⟨fun hs' => ⟨(hst.1 (hs.trans hs')).1, hj (hst.1 (hs.trans hs')).2⟩,
      hK _ _ _ _ h ⟨_, ht⟩ hst.2⟩
  | join tid =>
    refine ⟨fun hs' => ?_, fun hfin => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hst.1 (hs.trans hs')
      exact ⟨by rw [hr _ fun u => (G u).late gN gE] at h1; exact h1, h2, hj h3, h4⟩
    · have hd : P₁.fin (G₁ tid) := by
        have h1 := h.2 tid
        revert h1 hfin
        cases G tid with
        | done => exact fun _ h => by rw [h.1]; exact h.2
        | new => exact fun _ h => h.elim
        | none => exact fun h => h.elim
        | old => exact fun h => h.elim
      exact ⟨fun hs' => (hst.2 hd).1 (hs.trans hs'), fun m' hr' => hK _ _ _ _
        (by rw [join_ok hr']; exact h) ⟨_, ht⟩ ((hst.2 hd).2 m' hr')⟩

/-- **A run under `P₁`** in the first phase. -/
theorem Safe.phase₁ {Q : α → (ThreadId → γ₁) → Mem → Nat → Prop} (hcost : P₁.cost = none) {n N : Nat}
    (x : CoN Tgt (α × Mem) n) (h : ∃ g, Early P₁ (Conc.upd G t (.old g S)) G₁ N)
    (hx : P₁.Safe t Q N G₁ x) :
    (phased P₁ P₂ gN gE).Safe t (fun a G' m' d => ∃ G₁',
      (∃ g, Early P₁ (Conc.upd G' t (.old g S)) G₁' m'.threads.size) ∧ Q a G₁' m' d) N G x := by
  induction x generalizing G G₁ N with
  | leaf r =>
    rcases r with _ | _ | ⟨b, m⟩ <;> simp only [Safe] at hx ⊢
    · exact .inl (.inr rfl)
    · rwa [hs] at hx
    · exact ⟨hx.1, _, by rw [hx.1]; exact h, hx.2⟩
  | sync op m k ih =>
    rw [Safe.sync_none hcost] at hx
    rw [Safe.sync_none rfl]
    obtain ⟨hN, g, hi, hk⟩ := hx
    obtain ⟨g₀, h⟩ := h
    have h' := h.upd (upd_self _ _ _) g
    rw [upd_upd] at h'
    refine ⟨hN, .old g S, .inl ⟨_, by rw [hN]; exact h', hi⟩, fun G' m' hg hi' hsz => ?_⟩
    rcases hi' with ⟨G₁', hE, hi'⟩ | ⟨hno, -⟩
    · have hg' : G₁' t = g := by have := hE.2 t; rw [hg] at this; exact this.1
      exact hE.step hs hr hf hg
        (fun r G₂ G₂' m₂ h1 ⟨g₂, h2⟩ h3 => ih r m₂ ⟨g₂, by rw [← h2, upd_same]; exact h1⟩ h3)
        (hk G₁' m' hg' hi' hsz)
    · exact absurd (by rw [hg]; trivial) (hno t)

/-- **A run under `P₁`** in the first phase (module doc). -/
theorem WP.phase₁ {x : ConcM Tgt α} {Q : α → (ThreadId → γ₁) → Mem → Nat → Prop} {n : Nat}
    (hcost : P₁.cost = none) (h : ∃ g, Early P₁ (Conc.upd G t (.old g S)) G₁ m.threads.size)
    (hx : P₁.WP t x Q G₁ m n) :
    (phased P₁ P₂ gN gE).WP t x (fun a G' m' d => ∃ G₁',
      (∃ g, Early P₁ (Conc.upd G' t (.old g S)) G₁' m'.threads.size) ∧ Q a G₁' m' d) G m n := by
  unfold WP at hx ⊢; exact Safe.phase₁ hs hr hf hcost _ h hx

omit hs hr hf in
/-- What a join under `P₁` shows: at the call and at the stop (`WP.joinC_run`). -/
theorem WP.of_joinC {u : ThreadId} {s : σ} {Q : Unit × σ → (ThreadId → γ₁) → Mem → Nat → Prop}
    {n : Nat} (hcost : P₁.cost = none) (hx : P₁.WP t ((Zig.joinC u : CM Tgt σ Unit).run s) Q G₁ m n) :
    (∀ e, ((Thread.claim u).run m).run = some (.error e) → P₁.ErrOk e) ∧
      ∀ rec, m.threads[u]? = some rec → Thread.handleOpen m u = true → u ≠ m.current →
      ∀ k, n = k + 1 → ∃ g, P₁.inv (Conc.upd G₁ t g) (m.claimed u rec) ∧
        ∀ G₂ m₂, G₂ t = g → P₁.inv G₂ m₂ → t < m₂.threads.size →
          P₁.Step t (.join u) G₂ m₂ fun _ G₃ m₃ => Q ((), s) G₃ m₃ k := by
  unfold WP at hx
  change P₁.Safe t Q m.threads.size G₁
    (((CoN.leaf (Tgt := Tgt) ((Thread.claim u).run m)).bind fun (_, m') k =>
      ConcM.sync (Tgt := Tgt) (.join u) k m').bind fun (a, m') _ => .leaf (some (.ok ((a, s), m')))) at hx
  refine ⟨fun e he => ?_, fun rec hr h0 hne k hk => ?_⟩
  · rw [show (Thread.claim u).run m = some (.error e) from he] at hx
    change P₁.Safe t Q m.threads.size G₁ (.leaf (some (.error e))) at hx
    simp only [Safe] at hx; exact hx
  · subst hk
    rw [show (Thread.claim u).run m = some (.ok ((), m.claimed u rec)) from claim_run hr h0 hne] at hx
    change P₁.Safe t Q m.threads.size G₁
      (.sync (.join u) (m.claimed u rec) fun _ m' => .leaf (some (.ok (((), s), m')))) at hx
    rw [Safe.sync_none hcost] at hx
    obtain ⟨-, g, hi, hx⟩ := hx
    exact ⟨g, hi, fun G₂ m₂ hg hi₂ hsz => Step.mono P₁ (fun _ _ _ h => by
      simp only [Safe] at h; exact h.2) (hx G₂ m₂ hg hi₂ hsz)⟩

/-- **A join in the first phase**: the thread `u` has ended, and `t` knows it (`u` joins `S`). -/
theorem WP.phaseJoin {u : ThreadId} {s : σ} {Q : Unit × σ → (ThreadId → γ₁) → Mem → Nat → Prop}
    {n : Nat} (hcost : P₁.cost = none)
    (h : ∃ g, Early P₁ (Conc.upd G t (.old g S)) G₁ m.threads.size)
    (hx : P₁.WP t ((Zig.joinC u : CM Tgt σ Unit).run s) Q G₁ m n) :
    (phased P₁ P₂ gN gE).WP t ((Zig.joinC u : CM Tgt σ Unit).run s) (fun a G' m' d => ∃ G₁',
      (∃ g, Early P₁ (Conc.upd G' t (.old g (u :: S))) G₁' m'.threads.size) ∧ Q a G₁' m' d)
      G m n := by
  obtain ⟨herr, hx⟩ := WP.of_joinC hcost hx
  refine WP.joinC_run (fun e he => ?_) fun rec hrec h0 hne k hk => ?_
  · rcases herr e he with ⟨h1, h2⟩ | h
    · exact .inl ⟨hs.symm.trans h1, h2⟩
    · exact .inr h
  obtain ⟨g, hi, hx⟩ := hx rec hrec h0 hne k hk
  obtain ⟨g₀, h⟩ := h
  have h' := h.upd (upd_self _ _ _) g
  rw [upd_upd] at h'
  refine ⟨.old g S, .inl ⟨_, by rw [show (m.claimed u rec).threads.size = m.threads.size by simp]; exact h', hi⟩, fun G' m' hg hi' => ?_⟩
  rcases hi' with ⟨G₁', hE, hi'⟩ | ⟨hno, -⟩
  · have hg' : G₁' t = g := by have := hE.2 t; rw [hg] at this; exact this.1
    have hsz : t < m'.threads.size := Nat.lt_of_not_le fun hle => by
      have := hE.1 t hle; rw [hg] at this; cases this
    have hst := hE.step (P₂ := P₂) (gN := gN) (gE := gE) (op := .join u) hs hr hf hg
      (K := fun r G₂ m₂ => ∃ G₂', Early P₁ G₂ G₂' m₂.threads.size ∧ (∃ g, G₂ t = .old g S) ∧
        Q (r, s) G₂' m₂ k)
      (fun r G₂ G₂' m₂ h1 h2 h3 => ⟨G₂', h1, h2, h3⟩)
      (hx G₁' m' hg' hi' hsz)
    refine ⟨fun hs' => ?_, fun hfin m₂ hr' => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hst.1 hs'
      exact ⟨h1, h2, by rw [hg] at h3; exact h3, h4⟩
    · obtain ⟨G₂', h1, ⟨g₂, h2⟩, h3⟩ := (hst.2 hfin).2 m₂ hr'
      refine ⟨G₂', ⟨g₂, h1.know h2 ?_⟩, h3⟩
      have h4 := hE.2 u
      revert h4 hfin
      cases G' u with
      | done => exact fun _ _ => trivial
      | new => exact fun _ h => h.elim
      | none => exact fun h => h.elim
      | old => exact fun h => h.elim
  · exact absurd (by rw [hg]; trivial) (hno t)

end First

/-! ## The second phase -/

section Second

variable (hE : P₂.fin gE)
include hE

/-- `P₂`'s step of a thread that runs in the second phase. -/
theorem step_late {op : SyncOp Tgt} (h : ∀ u, ¬ (G u).isOld) {g : γ₂} (ht : G t = .new g)
    {K₂ : op.Resp → (ThreadId → γ₂) → Mem → Prop}
    {K : op.Resp → (ThreadId → Phased γ₁ γ₂) → Mem → Prop}
    (hK : ∀ r G' m', (∀ u, ¬ (G' u).isOld) → K₂ r (fun u => (G' u).late gN gE) m' → K r G' m')
    (hst : P₂.Step t op (fun u => (G u).late gN gE) m K₂) :
    (phased P₁ P₂ gN gE).Step t op G m K := by
  have hj : P₂.joins ((G t).late gN gE) → (phased P₁ P₂ gN gE).joins (G t) := by rw [ht]; exact id
  have hl : P₂.Live t (fun u => (G u).late gN gE) m → (phased P₁ P₂ gN gE).Live t G m :=
    fun hl hw hall => hl hw fun u hu => by
      have h1 := h u
      have h2 := hall u hu
      show P₂.fin ((G u).late gN gE) ∨ _ ∨ P₂.joins ((G u).late gN gE)
      revert h1 h2
      cases G u with
      | none => intro _ h; rcases h with h | h | h
                · exact h.elim
                · exact .inr (.inl h)
                · exact h.elim
      | old => exact fun h => absurd trivial h
      | done => exact fun _ _ => .inl hE
      | new => exact fun _ h => h
  have hc : ∀ c g₀, (∀ u, ¬ (Conc.upd G c (.new g₀) u).isOld) ∧
      (fun u => (Conc.upd G c (.new g₀) u).late gN gE) =
        Conc.upd (fun u => (G u).late gN gE) c g₀ := fun c g₀ =>
    ⟨fun u => by
      by_cases e : u = c
      · subst e; rw [upd_self]; exact id
      · rw [upd_ne _ _ e]; exact h u,
     funext fun u => by
      by_cases e : u = c
      · subst e; rw [upd_self, upd_self]; rfl
      · rw [upd_ne _ _ e, upd_ne _ _ e]⟩
  cases op with
  | yield => exact hK _ _ _ h hst
  | wake => exact fun cs m' hr' => hK _ _ _ h (hst cs m' hr')
  | choose | pick => exact fun c hc => hK _ _ _ h (hst c hc)
  | asyncChoice => exact fun c hc => hK _ _ _ h (hst c hc)
  | wait | unfairWait =>
    refine ⟨fun hs' => hl (hst.1 hs'), fun hq =>
      ⟨(hst.2 hq).1, (hst.2 hq).2.1, fun b m' hr' => ?_⟩⟩
    have := (hst.2 hq).2.2 b m' hr'
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at this ⊢
    · exact hK _ _ _ h this
    · exact ⟨.inr ⟨h, this.1⟩, hK _ _ _ h this.2⟩
  | spawn tgt =>
    obtain ⟨hf', g, hg, hk⟩ := hst
    exact ⟨fun hp e => hK _ _ _ h (hf' hp e), .new g, hg,
      fun c m' hr' => hK _ _ _ (hc c g).1 (by rw [(hc c g).2]; exact hk c m' hr')⟩
  | spawnGated tgt =>
    obtain ⟨g, hg, hj', hk⟩ := hst
    exact ⟨.new g, hg, hj',
      fun c m' hr' => hK _ _ _ (hc c g).1 (by rw [(hc c g).2]; exact hk c m' hr')⟩
  | gate => exact ⟨fun hs' => ⟨(hst.1 hs').1, hj (hst.1 hs').2⟩, hK _ _ _ h hst.2⟩
  | join tid =>
    refine ⟨fun hs' => ?_, fun hfin => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hst.1 hs'
      exact ⟨h1, h2, hj h3, h4⟩
    · have hd : P₂.fin ((G tid).late gN gE) := by
        revert hfin
        cases G tid with
        | done => exact fun _ => hE
        | new => exact id
        | none => exact False.elim
        | old => exact False.elim
      exact ⟨(hst.2 hd).1, fun m' hr' => hK _ _ _ h ((hst.2 hd).2 m' hr')⟩

/-- **A run under `P₂`** in the second phase. -/
theorem Safe.phase₂ {Q : α → (ThreadId → γ₂) → Mem → Nat → Prop} (hcost : P₂.cost = none) {n N : Nat}
    (x : CoN Tgt (α × Mem) n) (h : ∀ u, u ≠ t → ¬ (G u).isOld)
    (hx : P₂.Safe t Q N (fun u => (G u).late gN gE) x) :
    (phased P₁ P₂ gN gE).Safe t (fun a G' m' d => (∀ u, u ≠ t → ¬ (G' u).isOld) ∧
      Q a (fun u => (G' u).late gN gE) m' d) N G x := by
  induction x generalizing G N with
  | leaf r =>
    rcases r with _ | _ | ⟨b, m⟩ <;> simp only [Safe] at hx ⊢
    · exact .inl (.inr rfl)
    · exact hx
    · exact ⟨hx.1, h, hx.2⟩
  | sync op m k ih =>
    rw [Safe.sync_none hcost] at hx
    rw [Safe.sync_none rfl]
    obtain ⟨hN, g, hi, hk⟩ := hx
    refine ⟨hN, .new g, .inr ⟨fun u => ?_, ?_⟩, fun G' m' hg hi' hsz => ?_⟩
    · by_cases e : u = t
      · subst e; rw [upd_self]; exact id
      · rw [upd_ne _ _ e]; exact h u e
    · have : (fun u => (Conc.upd G t (.new g) u).late gN gE) =
          Conc.upd (fun u => (G u).late gN gE) t g := funext fun u => by
        by_cases e : u = t
        · subst e; rw [upd_self, upd_self]; rfl
        · rw [upd_ne _ _ e, upd_ne _ _ e]
      rw [this]; exact hi
    · rcases hi' with ⟨G₁', hE', -⟩ | ⟨hno, hi'⟩
      · have := hE'.2 t; rw [hg] at this; exact this.elim
      · exact step_late hE hno hg (fun r G₂ m₂ h1 h2 => ih r m₂ (fun u _ => h1 u) h2)
          (hk _ m' (by show (G' t).late gN gE = g; rw [hg]; rfl) hi' hsz)

/-- **A run under `P₂`** in the second phase (module doc): no other thread runs in the first one. -/
theorem WP.phase₂ {x : ConcM Tgt α} {Q : α → (ThreadId → γ₂) → Mem → Nat → Prop} {n : Nat}
    (hcost : P₂.cost = none) (h : ∀ u, u ≠ t → ¬ (G u).isOld)
    (hx : P₂.WP t x Q (fun u => (G u).late gN gE) m n) :
    (phased P₁ P₂ gN gE).WP t x (fun a G' m' d => (∀ u, u ≠ t → ¬ (G' u).isOld) ∧
      Q a (fun u => (G' u).late gN gE) m' d) G m n := by
  unfold WP at hx ⊢; exact Safe.phase₂ hE hcost _ h hx

end Second

/-- **A thread that starts in either phase**: from the runs of the spawn targets under `P₁` and under
`P₂` (the premise of `run_sound` and `run_safe`). -/
theorem phased_kid {dispatch : Tgt → ConcM Tgt Unit} (hs : P₁.strict = P₂.strict)
    (hr : ∀ G₁ G₂ m, P₁.rank G₁ m = P₂.rank G₂ m) (hf : P₁.spawnFails = P₂.spawnFails)
    (hE : P₂.fin gE)
    (hc₁ : P₁.cost = none) (hc₂ : P₂.cost = none)
    (h₁ : ∀ tgt g, P₁.init tgt g → ∀ u G m n, 0 < u → G u = g → P₁.inv G m →
      P₁.WP u (dispatch tgt) (P₁.QKid u) G { m with current := u } n)
    (h₂ : ∀ tgt g, P₂.init tgt g → ∀ u G m n, 0 < u → G u = g → P₂.inv G m →
      P₂.WP u (dispatch tgt) (P₂.QKid u) G { m with current := u } n)
    (tgt : Tgt) (g : Phased γ₁ γ₂) (hg : (phased P₁ P₂ gN gE).init tgt g) (u : ThreadId)
    (G : ThreadId → Phased γ₁ γ₂) (m : Mem) (n : Nat) (hu : 0 < u) (hgu : G u = g)
    (hi : (phased P₁ P₂ gN gE).inv G m) :
    (phased P₁ P₂ gN gE).WP u (dispatch tgt) ((phased P₁ P₂ gN gE).QKid u) G
      { m with current := u } n := by
  cases g with
  | none => exact hg.elim
  | done => exact hg.elim
  | old g S =>
    obtain ⟨rfl, hg⟩ := hg
    rcases hi with ⟨G₁, hE', hi⟩ | ⟨hno, -⟩
    · have hg' : G₁ u = g := by have := hE'.2 u; rw [hgu] at this; exact this.1
      refine WP.mono ?_ (WP.phase₁ hs hr hf hc₁
        ⟨g, by rw [← hgu, upd_same]; exact hE'⟩ (h₁ tgt g hg u G₁ m n hu hg' hi))
      rintro _ G' m' _ ⟨G₁', ⟨_, h1⟩, g', hi', hf'⟩
      have h2 := h1.finish (upd_self _ _ _) hf'
      rw [upd_upd] at h2
      exact ⟨.done g', .inl ⟨_, h2, hi'⟩, hf'⟩
    · exact absurd (by rw [hgu]; trivial) (hno u)
  | new g =>
    rcases hi with ⟨G₁, hE', -⟩ | ⟨hno, hi⟩
    · have := hE'.2 u; rw [hgu] at this; exact this.elim
    · refine WP.mono ?_ (WP.phase₂ hE hc₂ (fun v _ => hno v)
        (h₂ tgt g hg u _ m n hu (by show (G u).late gN gE = g; rw [hgu]; rfl) hi))
      rintro _ G' m' _ ⟨h1, g', hi', hf'⟩
      refine ⟨.new g', .inr ⟨fun v => ?_, ?_⟩, hf'⟩
      · by_cases e : v = u
        · subst e; rw [upd_self]; exact id
        · rw [upd_ne _ _ e]; exact h1 v e
      · have : (fun v => (Conc.upd G' u (.new g') v).late gN gE) =
            Conc.upd (fun v => (G' v).late gN gE) u g' := funext fun v => by
          by_cases e : v = u
          · subst e; rw [upd_self, upd_self]; rfl
          · rw [upd_ne _ _ e, upd_ne _ _ e]
        rw [this]; exact hi'

end Proto

end Zig.Conc
