import ZigLean.Conc.Detach
import ZigLean.Sep.Fsym.AutoWP
import ZigLean.Sep.Sync.JoinTree
import ZigLean.Sep.Sync.ScWords
import ZigLean.Sep.Thread.ThreadTls

/-!
# Fork, join and detach over owned parts

A program whose threads own their parts and only spawn, join and detach: it shares no word that a
thread writes, no lock and no futex. The protocol is stated once, for every such program, any number
of threads and any tree of spawns. It is `ScWords` without a word (`forkJoin`): the threads' parts are
apart (`FOwned`), and read shares may be split among threads at a spawn and gathered again at a join
(`Mem.Held`).

- **A contract per spawn target**, `C tgt B K`: a child that runs `tgt` starts with a part that
  satisfies `B` and ends with one that satisfies `K`. A target may have many (one for each argument,
  value and fraction).
- **A thread's state** (`FJ`, `ZigLean/Sep/Sync/JoinTree.lean`): it runs, with the promise `K` it ends
  with and its children, or it has ended. `FJ.Rel` relates the states to the thread table.
- **The rules**, for every contract `C`: `wp_step` (a thread's own code: a thread triple on its part;
  `wp_free` for a free), `wp_call` (a call of a concurrent function by its contract), `wp_spawn` (it
  splits its part, `EUpd`, and gives the child's half), `wp_join`
  (it gets the child's promise), and `wp_spawn_upd`/`wp_join_upd`, which also turn a part into read
  shares before a spawn or back after a join (`EUpd.pts_halves`, `EUpd.halves_pts`). The caller passes
  them to `fsym` with the contract of each spawn; the planner finds the parts.
- **The right to join as a resource** (C07, `Rights`): with a ledger, `wp_spawn_right` puts the right
  into the spawner's part as `joinRight γ c k`, where it is an assertion like any other: in a spawn's
  capture, beside the handle's bytes in memory, in a promise. Whoever holds it joins with
  `wp_join_right`, which gives the promise that the name `k` stands for, or detaches with `wp_detach`.
  Both spend it, so there is no second join and no join after a detach, and both leave the receipt
  `joinDone γ c`. A thread ends when it has the receipt of each right that it gave away.
- **The results over every schedule**, `results` and `results_start` (a program without globals), and
  with a ledger `results_rights` and `results_start_rights` (any globals): a run that returns gives a value with
  `main`'s post, and no run gives an error (no data race, no deadlock, no panic, no thread left without
  a join or a detach), from the targets' contracts (`kid_of_triple`) and `main`'s walk.

A program that also shares `seq_cst` words is `ScWords`; one with a lock is `FLock`.
-/

namespace Zig

open FAssn Conc Conc.Proto

namespace ForkJoin

/-- **The join rights of a program** (module doc). -/
structure Rights (Tgt : Type) where
  /-- The ledger of the rights; none: every handle stays with the thread that spawned it. -/
  γ : Option Nat := none
  /-- What a right's name stands for: the promise and the place of the thread that it is for. -/
  prom : Nat → FAssn × JoinAt := fun _ => (emp, {})
  /-- The places at which a target may be spawned. -/
  place : Tgt → JoinAt → Prop := fun _ a => a = {}

/-- The protocol's rest: the ledger's authority. -/
noncomputable def rest : Option Nat → GMap → Res
  | none, _ => rnil
  | some γ, M => authRes γ M

/-- **The receipts of the rights that a thread gave away.** -/
def dones : Option Nat → List ThreadId → FAssn
  | _, [] => emp
  | none, _ :: _ => fun _ => False
  | some γ, u :: us => joinDone γ u ⋆ dones (some γ) us

end ForkJoin

/-- **The threads' parts without a shared word**: `ScWords` with no word, the ledger of the join rights
beside the parts, and `FJ.Rel` between the threads' states, the ledger and the thread table. -/
def forkJoin (γ : Option Nat) (prom : Nat → FAssn × JoinAt) (M : GMap) : ScWords Empty FJ where
  bits := nofun
  bytes := nofun
  W := nofun
  apart := nofun
  R Y _ T := FJ.Rel prom M Y T
  live x := ∃ K ks w a gv, x = .run K ks w a gv
  live_ok := fun {_ _ _ u} h ⟨_, _, _, _, _, hu⟩ => ⟨h.lt u (by rw [hu]; nofun), fun h0 => by
    obtain ⟨r, hr, hc⟩ := h.live u _ _ _ _ _ hu h0
    rw [hr]
    cases hj : r.joined with
    | false => simp [hj]
    | true => simp [hj, hc hj]⟩
  Y := fun r => r = ForkJoin.rest γ M

namespace ForkJoin

variable {Tgt σ α : Type} {C : Tgt → FAssn → FAssn → Prop} {J : Rights Tgt}
  {G G' : ThreadId → Res × FJ} {m m' : Mem} {t u : ThreadId} {r : Res} {n : Nat} {s : σ} {K R : FAssn}
  {ks : List (ThreadId × FAssn)} {a : JoinAt} {gv : List ThreadId} {M : GMap} {x x' : FJ}

/-- **The protocol of the contracts `C`** (module doc), in strict mode: a child starts with a part that
its contract's `B` describes and ends with one that its promise describes. Each join right is in the
part of a thread that may use it (`RightsCov`). -/
noncomputable def proto (C : Tgt → FAssn → FAssn → Prop) (J : Rights Tgt := {}) :
    Proto Tgt (Res × FJ) where
  inv G m := ∃ M, (forkJoin J.γ J.prom M).Inv G m ∧
    (∀ γ, J.γ = some γ → RightsCov γ M (ScWords.own G m) m) ∧ m.born.size = m.threads.size
  init tgt g := ∃ B K a, C tgt B K ∧ J.place tgt a ∧ B g.1 ∧ g.2 = .run K [] none a
  fin g := ∃ K a, g.2 = .fin K a ∧ K g.1
  strict := true
  joins g := ∃ K ks w a gv, g.2 = .run K ks w a gv
  rank G m := FJ.rank (fun u => (G u).2) m.threads.size

/-- Beside `ScWords`' invariant, the join rights and the spawns' clocks: they name no block. -/
instance : (proto C J).ErrnoStable where
  keeps t G m _ hi := by
    obtain ⟨M, hi, hr, hb⟩ := hi
    have hi := (hi.stop t).changeErrnoOf t
    rw [← Mem.changeErrnoOf_self]
    show (proto C J).inv G (({ m with current := t } : Mem).changeErrnoOf t)
    obtain ⟨_, _, e⟩ := ({ m with current := t } : Mem).changeErrnoOf_eq t
    rw [e] at hi ⊢
    exact ⟨M, hi, hr, hb⟩

/-- The states of no thread. -/
def G0 : ThreadId → Res × FJ := fun _ => (rnil, .none)

/-! ## The invariant without words -/

section
variable {γ : Option Nat} {prom : Nat → FAssn × JoinAt}

theorem cells : cellsAt (forkJoin γ prom M).In m = rnil := by
  unfold cellsAt rnil; congr 1; funext l; exact ite_eq_right fun ⟨i, _⟩ => i.elim

theorem inv_iff : (forkJoin γ prom M).Inv G m ↔
    FOwned (ScWords.own G m) (rest γ M) m ∧ m.Held (ScWords.own G m) (rest γ M) ∧ m.JoinedLe ∧
      FJ.Rel prom M (fun u => (G u).2) m.threads := by
  constructor
  · intro hi
    obtain ⟨rY, hY, -, ho, hh⟩ := hi.parts
    obtain ⟨_, -, hR⟩ := hi.rel
    obtain rfl : rY = rest γ M := hY
    rw [cells, rnil_rsum] at ho hh
    exact ⟨ho, hh, hi.joined, hR⟩
  · rintro ⟨ho, hh, hj, hR⟩
    exact ⟨⟨_, rfl, fun _ ⟨i, _⟩ => i.elim, by rw [cells, rnil_rsum]; exact ho,
      by rw [cells, rnil_rsum]; exact hh⟩, nofun, nofun, hj, nofun, nofun, hR⟩

/-- No ledger cell is a byte. -/
theorem rest_owned {M' : GMap} : (rest γ M').owned = (rest γ M).owned := by
  cases γ <;> rfl

end

/-- The ledger beside the parts, as `ZigLean/Sep/Thread/JoinRight.lean` states it. -/
theorem led {own : ThreadId → Res} {γ : Nat} (ho : FOwned own (rest (some γ) M) m) :
    FOwned own (rsum rnil (authRes γ M)) m := by rw [rnil_rsum]; exact ho

theorem unled {own : ThreadId → Res} {γ : Nat} (ho : FOwned own (rsum rnil (authRes γ M)) m) :
    FOwned own (rest (some γ) M) m := by rw [rnil_rsum] at ho; exact ho

/-- A thread with a token has its part. -/
theorem of_tok {γ v i : Nat} {g : GRegion} (h : 0 < (ScWords.own G m v).tok γ i g) :
    (v < m.threads.size ∧ joinedB m v = false) ∧ 0 < (G v).1.tok γ i g := by
  unfold ScWords.own at h
  split at h
  · exact ⟨by assumption, h⟩
  · exact absurd h (Nat.lt_irrefl 0)

/-- The rights after a step that moves them to threads that happen after their holders. -/
theorem rightsOk {γ : Nat} (hk : RightsOk γ (ScWords.own G m) m)
    (hb : ∀ (u : Nat) b, m.born[u]? = some b → m'.born[u]? = some b)
    (h : ∀ (v i : Nat) g, v < m'.threads.size → joinedB m' v = false → 0 < (G' v).1.tok γ i g →
      ∃ w : Nat, (w < m.threads.size ∧ joinedB m w = false) ∧ 0 < (G w).1.tok γ i g ∧
        VClock.le (m.clocks[w]!) (m'.clocks[v]!) = true) :
    RightsOk γ (ScWords.own G' m') m' :=
  hk.mono hb fun v i g hv _ => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := of_tok hv
    obtain ⟨w, hw, h4, h5⟩ := h v i g h1 h2 h3
    exact ⟨w, by rw [ScWords.own_live hw]; exact h4, h5⟩

/-- **The invariant**, when each right is with a thread that may use it: the ledger forgets the tokens
that are gone. -/
theorem inv_mk (hi : (forkJoin J.γ J.prom M).Inv G m)
    (hk : ∀ γ, J.γ = some γ → RightsOk γ (ScWords.own G m) m) (hb : m.born.size = m.threads.size) :
    (proto C J).inv G m := by
  obtain ⟨ho, hh, hj, hR⟩ := inv_iff.mp hi
  cases hγ : J.γ with
  | none => exact ⟨M, hi, fun γ h => (by rw [hγ] at h; cases h), hb⟩
  | some γ =>
    rw [hγ] at ho hh
    obtain ⟨M', hM, ho', hc⟩ := RightsCov.refit (led ho) (fun _ _ => rfl) (hk γ hγ)
    exact ⟨M', inv_iff.mpr ⟨by rw [hγ]; exact unled ho',
      by rw [hγ]; exact hh.congr (fun _ => rfl) rest_owned, hj, hR.mono hM⟩,
      fun γ' h => by rw [hγ] at h; cases h; exact hc, hb⟩

/-- In the invariant each right is with a thread that may use it. -/
theorem ok_of (hi : (forkJoin J.γ J.prom M).Inv G m)
    (hc : ∀ γ, J.γ = some γ → RightsCov γ M (ScWords.own G m) m) (γ : Nat) (hγ : J.γ = some γ) :
    RightsOk γ (ScWords.own G m) m := by
  have ho := (inv_iff.mp hi).1
  rw [hγ] at ho
  exact (hc γ hγ).ok (led ho)

/-- Thread `t`, which runs, exists and has its part. -/
theorem live_run (hi : (forkJoin J.γ J.prom M).Inv G m) (hy : (G t).2 = .run K ks none a gv) :
    t < m.threads.size ∧ joinedB m t = false := hi.live ⟨_, _, _, _, _, hy⟩

theorem live_of {w : Option (ThreadId × FAssn)} :
    (forkJoin J.γ J.prom M).live (.run K ks w a gv) := ⟨_, _, _, _, _, rfl⟩

/-- **The invariant after a step of `t`'s own**, which keeps the threads. -/
theorem kept {r' : Res} (hi : (forkJoin J.γ J.prom M).Inv (upd G t (r, x)) m)
    (hc : ∀ γ, J.γ = some γ → RightsCov γ M (ScWords.own (upd G t (r, x)) m) m)
    (hbs : m.born.size = m.threads.size) (ht : t < m.threads.size ∧ joinedB m t = false)
    (hi' : (forkJoin J.γ J.prom M).Inv (upd G t (r', x')) m') (hth : m'.threads = m.threads)
    (hb : m'.born = m.born) (hg : ∀ v : Nat, VClock.le (m.clocks[v]!) (m'.clocks[v]!) = true) :
    (proto C J).inv (upd G t (r', x')) m' := by
  refine inv_mk hi' (fun γ hγ => ?_) (by rw [hb, hbs, hth])
  have e : ScWords.own (upd G t (r', x')) m' = upd (ScWords.own (upd G t (r, x)) m) t r' := by
    rw [ScWords.own_congr hth, ScWords.own_upd ht, ScWords.own_upd ht, upd_upd]
  have ho := (inv_iff.mp hi).1
  have ho' := (inv_iff.mp hi').1
  rw [hγ] at ho ho'
  rw [e] at ho' ⊢
  exact (hc γ hγ).step (led ho) (led ho') hb hg

/-- The threads' states fit the ledger and the thread table. -/
theorem rel (hi : (proto C J).inv G m) : ∃ M, FJ.Rel J.prom M (fun u => (G u).2) m.threads :=
  let ⟨M, hi, _⟩ := hi; ⟨M, (inv_iff.mp hi).2.2.2⟩

/-- A stop: the invariant reads no current thread. -/
theorem stop (hi : (proto C J).inv G m) (u : ThreadId) : (proto C J).inv G { m with current := u } :=
  let ⟨M, hi, hc, hb⟩ := hi; ⟨M, hi.stop u, hc, hb⟩

/-- **The start**: the one thread has the part `r`, and the ledger is empty. -/
theorem start_rest {γ : Option Nat} (hγ : J.γ = γ)
    (ho : FOwned (upd (fun _ => rnil) 0 r) (rest γ GMap.empty) m)
    (hth : m.threads = #[{ spawner := 0, joined := true }]) (hb : m.born.size = 1) :
    (proto C J).inv (upd G0 0 (r, .run K [] none a)) m := by
  subst hγ
  have ht : 0 < m.threads.size := by rw [hth]; decide
  have e : ScWords.own (upd G0 0 (r, .run K [] none a)) m = upd (fun _ => rnil) 0 r :=
    Words.own_one ht
  refine inv_mk (M := GMap.empty) (inv_iff.mpr ⟨by rw [e]; exact ho, ?_, ?_, ?_⟩) ?_
    (by rw [hb, hth]; rfl)
  · rw [e]; exact .of_alone (t := 0) ho fun u hu => upd_ne _ _ hu
  · intro u r hr hu _ _
    have := (Array.getElem?_eq_some_iff.mp hr).1
    rw [hth] at this; exact absurd (Nat.lt_one_iff.mp this) hu
  · rw [upd_snd, hth]; exact .start
  · intro γ hγ v i g hv
    rw [e] at hv; rw [hγ] at ho
    cases (led ho).tok_mem hv

/-! ## The rules -/

/-- `wp_step_threads` of a thread triple on `t`'s part and the token `cur t`. -/
theorem wp_step_threadsCur {e : MemM α} {Pa : FAssn} {Qa : α → FAssn}
    {Q : α → (ThreadId → Res × FJ) → Mem → Nat → Prop}
    (ht : FTTriple (Pa ⋆ cur t) e (fun a => Qa a ⋆ cur t))
    (hi : (proto C J).inv (upd G t (r, .run K ks none a gv)) m) (hc : m.current = t) (hp : Pa r)
    (h : ∀ v m' r', (e.run m).run = some (.ok (v, m')) →
      (proto C J).inv (upd G t (r', .run K ks none a gv)) m' → Qa v r' → m'.current = t →
      m'.threads = m.threads → Q v G m' n) :
    (proto C J).WP t (ConcM.liftMem e : ConcM Tgt α) Q G m n := by
  obtain ⟨_, hi, hcov, hbs⟩ := hi
  exact hi.step_wpCur rfl live_of hc ht hp nofun fun v m' r' hr hq hc' hth hb hg hi' =>
    h v m' r' hr (kept hi hcov hbs (live_run hi (by rw [upd_self])) hi' hth hb hg) hq hc' hth

/-- `wp_step`, and the step keeps the thread table. -/
theorem wp_step_threads {e : MemM α} {Pa : FAssn} {Qa : α → FAssn}
    {Q : α → (ThreadId → Res × FJ) → Mem → Nat → Prop} (ht : FTTriple Pa e Qa)
    (hi : (proto C J).inv (upd G t (r, .run K ks none a gv)) m) (hc : m.current = t) (hp : Pa r)
    (h : ∀ v m' r', (e.run m).run = some (.ok (v, m')) →
      (proto C J).inv (upd G t (r', .run K ks none a gv)) m' → Qa v r' → m'.current = t →
      m'.threads = m.threads → Q v G m' n) :
    (proto C J).WP t (ConcM.liftMem e : ConcM Tgt α) Q G m n :=
  wp_step_threadsCur ht.frame hi hc hp h

/-- **A step of a thread's own code**: a thread triple on its part. -/
theorem wp_step {e : MemM α} {Pa : FAssn} {Qa : α → FAssn}
    {Q : α → (ThreadId → Res × FJ) → Mem → Nat → Prop} (ht : FTTriple Pa e Qa)
    (hi : (proto C J).inv (upd G t (r, .run K ks none a gv)) m) (hc : m.current = t) (hp : Pa r)
    (h : ∀ v m' r', (e.run m).run = some (.ok (v, m')) →
      (proto C J).inv (upd G t (r', .run K ks none a gv)) m' → Qa v r' → m'.current = t → Q v G m' n) :
    (proto C J).WP t (ConcM.liftMem e : ConcM Tgt α) Q G m n :=
  wp_step_threads ht hi hc hp fun v m' r' hr hi' hq hc' _ => h v m' r' hr hi' hq hc'

/-- `wp_step` of a `free`: the caller's rule for this command, which `fsym` tries before the raw
`WP.liftMem_free` (`Mem.Freeable`, no part). -/
theorem wp_free {p : Ptr} {Pa : FAssn} {Qa : Unit → FAssn}
    {Q : Unit → (ThreadId → Res × FJ) → Mem → Nat → Prop} (ht : FTTriple Pa (free p) Qa)
    (hi : (proto C J).inv (upd G t (r, .run K ks none a gv)) m) (hc : m.current = t) (hp : Pa r)
    (h : ∀ m' r', ((free p).run m).run = some (.ok ((), m')) →
      (proto C J).inv (upd G t (r', .run K ks none a gv)) m' → Qa () r' → m'.current = t →
        Q () G m' n) :
    (proto C J).WP t (ConcM.liftMem (free p) : ConcM Tgt Unit) Q G m n :=
  wp_step ht hi hc hp fun _ => h

/-- **A call of a concurrent function** in `t`'s state, by a triple of its part and the token `cur t`
(`Words.call_wpCur`). -/
theorem call_atCur {x : ConcM Tgt α} {Pa : FAssn} {Qa : α → FAssn}
    {Q : α → (ThreadId → Res × FJ) → Mem → Nat → Prop}
    (hx : CTriple (Pa ⋆ cur t) x (fun a => Qa a ⋆ cur t))
    (hi : (proto C J).inv (upd G t (r, .run K ks none a gv)) m) (hc : m.current = t) (hp : Pa r)
    (h : ∀ v G₁ m' r' k, k ≤ n → Qa v r' → m'.current = t →
      (proto C J).inv (upd G₁ t (r', .run K ks none a gv)) m' → Q v G₁ m' k) :
    (proto C J).WP t x Q G m n :=
  Words.call_wpCur (P := proto C J) rfl
    (fun _ _ ⟨_, hi, _⟩ hx =>
      let ⟨_, _, hr⟩ := hi.rest
      ⟨hi.live (by rw [hx]; exact live_of), _, _, _, _, _, hr⟩) (fun _ _ hi => stop hi t)
    (fun ht _ _ _ hi hc hp => wp_step_threadsCur ht hi hc hp fun _ _ r' _ hi' hq hc' _ =>
      ⟨r', hq, hc', hi'⟩) hx hi hc hp h

/-- `call_atCur` of a contract that does not name the running thread. -/
theorem call_at {x : ConcM Tgt α} {Pa : FAssn} {Qa : α → FAssn}
    {Q : α → (ThreadId → Res × FJ) → Mem → Nat → Prop} (hx : CTriple Pa x Qa)
    (hi : (proto C J).inv (upd G t (r, .run K ks none a gv)) m) (hc : m.current = t) (hp : Pa r)
    (h : ∀ v G₁ m' r' k, k ≤ n → Qa v r' → m'.current = t →
      (proto C J).inv (upd G₁ t (r', .run K ks none a gv)) m' → Q v G₁ m' k) :
    (proto C J).WP t x Q G m n :=
  call_atCur hx.frame hi hc hp h

/-- **A call of a concurrent function** by its contract on a part `B` of the thread's and the token
`cur t` (`call_atCur`), beside what the thread keeps, `A` (`hu`: what the planner of `fsym`
leaves): the other threads may run at each of the call's stops. -/
theorem wp_callCur {x : ConcM Tgt α} {Pa A B : FAssn} {Qa : α → FAssn}
    {Q : α → (ThreadId → Res × FJ) → Mem → Nat → Prop}
    (hx : CTriple (B ⋆ cur t) x (fun a => Qa a ⋆ cur t))
    (hi : (proto C J).inv (upd G t (r, .run K ks none a gv)) m) (hc : m.current = t) (hp : Pa r)
    (hu : EUpd Pa (B ⋆ A))
    (h : ∀ v k G₁ m' r', k ≤ n → (proto C J).inv (upd G₁ t (r', .run K ks none a gv)) m' → (Qa v ⋆ A) r' →
      m'.current = t → Q v G₁ m' k) : (proto C J).WP t x Q G m n :=
  call_atCur (CTriple.eupd hu.frame ((hx.frame (R := A)).conseq (fun _ h => ac_cast h (by ac_rfl))
      fun _ _ h => ac_cast h (by ac_rfl))) hi hc hp fun v G₁ m' r' k hk hq hc' hi' => h v k G₁ m' r' hk hi' hq hc'

/-- `wp_callCur` of a contract that does not name the running thread. -/
theorem wp_call {x : ConcM Tgt α} {Pa A B : FAssn} {Qa : α → FAssn}
    {Q : α → (ThreadId → Res × FJ) → Mem → Nat → Prop} (hx : CTriple B x Qa)
    (hi : (proto C J).inv (upd G t (r, .run K ks none a gv)) m) (hc : m.current = t) (hp : Pa r)
    (hu : EUpd Pa (B ⋆ A))
    (h : ∀ v k G₁ m' r', k ≤ n → (proto C J).inv (upd G₁ t (r', .run K ks none a gv)) m' → (Qa v ⋆ A) r' →
      m'.current = t → Q v G₁ m' k) : (proto C J).WP t x Q G m n :=
  wp_callCur hx.frame hi hc hp hu h

/-- **A view shift on `t`'s part** (`EUpd`), without a step. -/
theorem eupd {Pa Qa : FAssn} (hi : (proto C J).inv (upd G t (r, .run K ks none a gv)) m)
    (hp : Pa r) (hu : EUpd Pa Qa) :
    ∃ r', Qa r' ∧ (proto C J).inv (upd G t (r', .run K ks none a gv)) m := by
  obtain ⟨_, hi, hcov, hbs⟩ := stop hi t
  obtain ⟨r', hq, hi'⟩ := hi.eupd live_of rfl hp hu
  exact ⟨r', hq, stop (kept hi hcov hbs (live_run hi (by rw [upd_self])) hi' rfl rfl
    fun _ => VClock.le_refl _) m.current⟩

/-! ### The tokens -/

/-- `t`'s part changes by ledger cells: the bytes that are held stay. -/
theorem held_ledger {γ : Option Nat} {M' : GMap} {r' : Res}
    (hh : m.Held (ScWords.own (upd G t (r, x)) m) (rest γ M)) (h : r'.owned = r.owned) :
    m.Held (ScWords.own (upd G t (r', x')) m) (rest γ M') :=
  hh.congr (fun v => by
    unfold ScWords.own
    split
    · by_cases e : v = t
      · subst e; rw [upd_self, upd_self]; exact h
      · rw [upd_ne _ _ e, upd_ne _ _ e]
    · rfl) rest_owned

/-- **A new token** for `u` in `t`'s part. A right needs the spawn of `u` before `t`'s clock (`hb`). -/
theorem issued {γ : Nat} (hγ : J.γ = some γ)
    (hi : (forkJoin J.γ J.prom M).Inv (upd G t (r, x)) m)
    (hk : RightsOk γ (ScWords.own (upd G t (r, x)) m) m) (ht : t < m.threads.size ∧ joinedB m t = false)
    (hM : M u = none) (g : GRegion) (hb : g ≠ JoinRight.doneCode → m.BornLe u t)
    (hR : FJ.Rel J.prom (M.set u (some g)) (upd (fun v => (G v).2) t x) m.threads) :
    (forkJoin J.γ J.prom (M.set u (some g))).Inv (upd G t (rsum r (tokRes γ u g), x)) m ∧
      RightsOk γ (ScWords.own (upd G t (rsum r (tokRes γ u g), x)) m) m := by
  obtain ⟨ho, hh, hj, -⟩ := inv_iff.mp hi
  have hot : ScWords.own (upd G t (r, x)) m t = r := by rw [ScWords.own_live ht, upd_self]
  have e : ScWords.own (upd G t (rsum r (tokRes γ u g), x)) m =
      upd (ScWords.own (upd G t (r, x)) m) t (rsum r (tokRes γ u g)) := by
    rw [ScWords.own_upd ht, ScWords.own_upd ht, upd_upd]
  have hr : (rsum r (tokRes γ u g)).owned = r.owned := (Res.owned_ledger r γ _).1
  refine ⟨inv_iff.mpr ⟨?_, held_ledger hh hr, hj, by rw [upd_snd]; exact hR⟩, fun v i g' hv hne => ?_⟩
  · rw [hγ] at ho ⊢
    have := (led ho).issue (fun _ _ => rfl) ht.1 hM g
    rw [hot, ← e] at this; exact unled this
  · rw [e] at hv
    by_cases h : v = t
    · subst h
      rw [upd_self, Res.tok_rsum, Res.tok_tokRes] at hv
      by_cases hc : (i, g') = (u, g)
      · cases hc; exact hb hne
      · rw [ite_eq_right hc] at hv; exact hk v i g' (by rw [hot]; exact hv) hne
    · rw [upd_ne _ _ h] at hv; exact hk v i g' hv hne

/-- **A token is spent.** -/
theorem spent {γ : Nat} {g : GRegion} (hγ : J.γ = some γ)
    (hi : (forkJoin J.γ J.prom M).Inv (upd G t (rsum r (tokRes γ u g), x)) m)
    (hk : RightsOk γ (ScWords.own (upd G t (rsum r (tokRes γ u g), x)) m) m)
    (ht : t < m.threads.size ∧ joinedB m t = false) :
    M u = some g ∧ (forkJoin J.γ J.prom (M.set u none)).Inv (upd G t (r, x)) m ∧
      RightsOk γ (ScWords.own (upd G t (r, x)) m) m := by
  obtain ⟨ho, hh, hj, hR⟩ := inv_iff.mp hi
  have hot : ScWords.own (upd G t (rsum r (tokRes γ u g), x)) m t = rsum r (tokRes γ u g) := by
    rw [ScWords.own_live ht, upd_self]
  have e : ScWords.own (upd G t (r, x)) m =
      upd (ScWords.own (upd G t (rsum r (tokRes γ u g), x)) m) t r := by
    rw [ScWords.own_upd ht, ScWords.own_upd ht, upd_upd]
  have hr : r.owned = (rsum r (tokRes γ u g)).owned := (Res.owned_ledger r γ _).1.symm
  rw [hγ] at ho
  refine ⟨(led ho).tok_mem (v := t) (by rw [hot, Res.tok_rsum, Res.tok_tokRes]; simp),
    inv_iff.mpr ⟨?_, held_ledger hh hr, hj, ?_⟩, fun v i g' hv hne => ?_⟩
  · have := (led ho).spend (fun _ _ => rfl) ht.1 hot
    rw [← e] at this; rw [hγ]; exact unled this
  · rw [upd_snd] at hR ⊢
    refine hR.mono fun i => ?_
    by_cases h : i = u
    · subst h; exact .inl (GMap.set_same ..)
    · exact .inr (GMap.set_ne _ _ h)
  · rw [e] at hv
    by_cases h : v = t
    · subst h
      rw [upd_self] at hv
      exact hk v i g' (by rw [hot, Res.tok_rsum]; omega) hne
    · rw [upd_ne _ _ h] at hv; exact hk v i g' hv hne

/-! ### The spawn -/

/-- The invariant after a fork: `t` keeps `r₁` and the child `c` starts with `r₂`. -/
theorem forked {c : ThreadId} {r₁ r₂ : Res} {x₀ x₁ : FJ} (hi : (forkJoin J.γ J.prom M).Inv G m)
    (hk : ∀ γ, J.γ = some γ → RightsOk γ (ScWords.own G m) m) (hbs : m.born.size = m.threads.size)
    (hg : G t = (rsum r₁ r₂, .run K ks none a gv)) (hd : FHeap.Disjoint r₁.heap r₂.heap)
    (hf : (Thread.fork.run { m with current := t }).run = some (.ok (c, m')))
    (hR : FJ.Rel J.prom M (upd (upd (fun v => (G v).2) m.threads.size x₀) t x₁)
      (m.threads.push { spawner := t, joined := false })) :
    (forkJoin J.γ J.prom M).Inv (upd (upd G c (r₂, x₀)) t (r₁, x₁)) m' ∧
      (∀ γ, J.γ = some γ → RightsOk γ (ScWords.own (upd (upd G c (r₂, x₀)) t (r₁, x₁)) m') m') ∧
      m'.born.size = m'.threads.size := by
  have ht := live_run hi (by rw [hg])
  obtain ⟨hc, hm⟩ := fork_eq hf
  have hsz : m'.threads.size = m.threads.size + 1 := by rw [hm]; simp
  have hcl := (fork_mem_clocks (gt := false) ht.1 hi.csize hf).1
  refine ⟨hi.spawn x₀ x₁ ⟨_, _, _, _, _, rfl⟩ hg hd hf fun _ _ => hR, fun γ hγ => ?_,
    by rw [hm]; simp [hbs]⟩
  refine rightsOk (hk γ hγ) (fun u b hb => ?_) fun v i g hv hgo htok => ?_
  · rw [hm]
    show (m.born.push _)[u]? = some b
    have := (Array.getElem?_eq_some_iff.mp hb).1
    rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt this)]; exact hb
  · by_cases h : v = t
    · subst h
      rw [upd_self] at htok
      exact ⟨v, ht, by rw [hg]; exact Nat.lt_of_lt_of_le htok (Nat.le_add_right ..), hcl v⟩
    · rw [upd_ne _ _ h] at htok
      by_cases h' : v = c
      · subst h'
        rw [upd_self] at htok
        exact ⟨t, ht, by rw [hg]; exact Nat.lt_of_lt_of_le htok (Nat.le_add_left ..),
          Detach.fork_covers (gt := false) hi.csize (VClock.le_refl _) hf⟩
      · rw [upd_ne _ _ h'] at htok
        rw [hsz] at hv
        refine ⟨v, ⟨Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hv) (hc ▸ h'), ?_⟩, htok, hcl v⟩
        rw [joinedB_fork (gt := false) hf] at hgo; exact hgo

/-- The spawn's stop, with `t`'s part split. -/
theorem split_at {G₁ : ThreadId → Res × FJ} {m₁ : Mem} {Pa A B : FAssn}
    (hg : G₁ t = (r, .run K ks none a gv)) (hi : (proto C J).inv G₁ m₁) (hp : Pa r)
    (hu : EUpd Pa (B ⋆ A)) : ∃ M r₁ r₂, A r₁ ∧ B r₂ ∧ FHeap.Disjoint r₁.heap r₂.heap ∧
      (forkJoin J.γ J.prom M).Inv (upd G₁ t (rsum r₁ r₂, .run K ks none a gv)) { m₁ with current := t } ∧
      (∀ γ, J.γ = some γ → RightsOk γ
        (ScWords.own (upd G₁ t (rsum r₁ r₂, .run K ks none a gv)) { m₁ with current := t })
        { m₁ with current := t }) ∧ m₁.born.size = m₁.threads.size := by
  have hi : (proto C J).inv (upd G₁ t (r, .run K ks none a gv)) { m₁ with current := t } := by
    rw [← hg, upd_same]; exact stop hi t
  obtain ⟨_, ⟨r₁, r₂, hd, rfl, h1, h2⟩, M, hi, hc, hb⟩ :=
    eupd hi hp (hu.trans (.of_imp fun _ h => sep_comm h))
  exact ⟨M, r₁, r₂, h1, h2, hd, hi, ok_of hi hc, hb⟩

/-- **The invariant after a spawn** of a child `c` in `t`'s list: `t` splits its part, and the child starts
with `B` at the thread's place. -/
theorem spawned {G₁ : ThreadId → Res × FJ} {m₁ : Mem} {Pa A B R : FAssn} {c : ThreadId}
    (hg : G₁ t = (r, .run K ks none a gv)) (hi : (proto C J).inv G₁ m₁) (hp : Pa r)
    (hu : EUpd Pa (B ⋆ A))
    (hf : (Thread.fork.run { m₁ with current := t }).run = some (.ok (c, m'))) :
    ∃ r₁ r₂, A r₁ ∧ B r₂ ∧ m'.current = t ∧ (∀ k ∈ ks, k.1 ≠ c) ∧
      (proto C J).inv (upd (upd G₁ c (r₂, .run R [] none a)) t
        (r₁, .run K ((c, R) :: ks) none a gv)) m' := by
  obtain ⟨M, r₁, r₂, h1, h2, hd, hi₂, hok, hb⟩ := split_at hg hi hp hu
  have hR := (inv_iff.mp hi₂).2.2.2
  obtain ⟨hc, hm⟩ := fork_eq hf
  have ht := live_run hi₂ (by rw [upd_self])
  have hct : t ≠ c := by rw [hc]; exact Nat.ne_of_lt ht.1
  obtain ⟨hi', hok', hb'⟩ := forked (x₀ := .run R [] none a)
    (x₁ := .run K ((m₁.threads.size, R) :: ks) none a gv) hi₂ hok hb (upd_self _ _ _) hd hf
    (hR.spawn (by simp only [upd_self]))
  rw [upd_comm _ _ _ hct.symm, upd_upd, upd_comm _ _ _ hct, ← hc] at hi' hok'
  refine ⟨r₁, r₂, h1, h2, by rw [hm], fun k hk => ?_, inv_mk hi' hok' hb'⟩
  have := (Array.getElem?_eq_some_iff.mp (hR.kid t K ks none a gv (by simp only [upd_self]) k.1 k.2 hk).2.1).1
  rw [hc]; exact Nat.ne_of_lt this

/-- **A spawn** of `tgt` with the contract `B`, `R`: the thread splits its part into the child's `B`
and what it keeps, `A` (`hu`: what the planner of `fsym` leaves, with the read share that it keeps);
the child is in its list, with its promise, at the thread's place. -/
theorem wp_spawn {tgt : Tgt} {Pa A B R : FAssn} (hC : C tgt B R)
    {Q : Except ErrName ThreadId × σ → (ThreadId → Res × FJ) → Mem → Nat → Prop}
    (hi : (proto C J).inv (upd G t (r, .run K ks none a gv)) m) (hp : Pa r) (hu : EUpd Pa (B ⋆ A))
    (h : ∀ k G₁ m' r' c, n = k + 1 →
      (proto C J).inv (upd G₁ t (r', .run K ((c, R) :: ks) none a gv)) m' →
      A r' → m'.current = t → (∀ k ∈ ks, k.1 ≠ c) → Q (.ok c, s) G₁ m' k)
    (hpl : J.place tgt a) :
    (proto C J).WP t ((spawnC tgt : CM Tgt σ (Except ErrName ThreadId)).run s) Q G m n := by
  refine WP.spawnC_after fun k hk => ⟨_, hi, fun G₁ m₁ hg hi₁ => ?_⟩
  have key := fun c m' => spawned (R := R) (c := c) (m' := m') hg hi₁ hp hu
  refine ⟨?_, fun c m' hf => ?_⟩
  · obtain ⟨_, r₂, -, h2, -⟩ := key _ _ (forkWith_run ..)
    exact ⟨(r₂, .run R [] none a), B, R, a, hC, hpl, h2, rfl⟩
  · obtain ⟨r₁, r₂, h1, h2, hc, hne, hi'⟩ := key c m' hf
    exact ⟨(r₂, .run R [] none a), ⟨B, R, a, hC, hpl, h2, rfl⟩, h _ _ _ _ _ hk hi' h1 hc hne⟩

/-- `wp_spawn` after an update `hj` of a part `I` of the thread's (the thread's value in read shares,
`EUpd.pts_halves`): the caller names the update, the planner finds `I`. -/
theorem wp_spawn_upd {tgt : Tgt} {Pa A B R I Y F : FAssn} (hC : C tgt B R) (hj : EUpd I Y)
    {Q : Except ErrName ThreadId × σ → (ThreadId → Res × FJ) → Mem → Nat → Prop}
    (hi : (proto C J).inv (upd G t (r, .run K ks none a gv)) m) (hp : Pa r) (hJ : EUpd Pa (I ⋆ F))
    (hu : EUpd (Y ⋆ F) (B ⋆ A))
    (h : ∀ k G₁ m' r' c, n = k + 1 →
      (proto C J).inv (upd G₁ t (r', .run K ((c, R) :: ks) none a gv)) m' →
      A r' → m'.current = t → (∀ k ∈ ks, k.1 ≠ c) → Q (.ok c, s) G₁ m' k)
    (hpl : J.place tgt a) :
    (proto C J).WP t ((spawnC tgt : CM Tgt σ (Except ErrName ThreadId)).run s) Q G m n :=
  wp_spawn hC hi hp (hJ.trans (hj.frame.trans hu)) h hpl

/-- **A spawn whose join right is a resource** (module doc): the name `k` stands for the child's promise
`R` and place `b`; the thread gets `joinRight γ c k` and owes the receipt. -/
theorem wp_spawn_right {tgt : Tgt} {Pa A B R : FAssn} {b : JoinAt} (k : Nat) (hC : C tgt B R)
    {Q : Except ErrName ThreadId × σ → (ThreadId → Res × FJ) → Mem → Nat → Prop} {γ : Nat}
    (hi : (proto C J).inv (upd G t (r, .run K ks none a gv)) m) (hp : Pa r) (hu : EUpd Pa (B ⋆ A))
    (h : ∀ d G₁ m' r' c, n = d + 1 →
      (proto C J).inv (upd G₁ t (r', .run K ks none a (c :: gv))) m' →
      (A ⋆ joinRight γ c k) r' → m'.current = t → Q (.ok c, s) G₁ m' d)
    (hγ : J.γ = some γ) (hk : J.prom k = (R, b)) (hpl : J.place tgt b) :
    (proto C J).WP t ((spawnC tgt : CM Tgt σ (Except ErrName ThreadId)).run s) Q G m n := by
  refine WP.spawnC_after fun d hd => ⟨_, hi, fun G₁ m₁ hg hi₁ => ?_⟩
  obtain ⟨M, r₁, r₂, h1, h2, hdj, hi₂, hok, hb⟩ := split_at hg hi₁ hp hu
  have hR := (inv_iff.mp hi₂).2.2.2
  refine ⟨⟨(r₂, .run R [] none b), B, R, b, hC, hpl, h2, rfl⟩, fun c m' hf =>
    ⟨(r₂, .run R [] none b), ⟨B, R, b, hC, hpl, h2, rfl⟩, ?_⟩⟩
  obtain ⟨hc, hm⟩ := fork_eq hf
  have ht := live_run hi₂ (by rw [upd_self])
  have hct : t ≠ c := by rw [hc]; exact Nat.ne_of_lt ht.1
  have hR' := hR.spawnRight (k := k) (t := t) (K := K) (ks := ks) (a := a) (gv := gv)
    (by simp only [upd_self])
  rw [hk] at hR'
  have hMc : M m₁.threads.size = none := hR.size_none.1
  obtain ⟨hi', hok', hb'⟩ := forked (x₀ := .run R [] none b)
    (x₁ := .run K ks none a (m₁.threads.size :: gv)) hi₂ hok hb (upd_self _ _ _) hdj hf
    (hR'.mono fun i => by
      by_cases e : i = m₁.threads.size
      · subst e; exact .inl hMc
      · exact .inr (GMap.set_ne _ _ e).symm)
  rw [upd_comm _ _ _ hct.symm, upd_upd, upd_comm _ _ _ hct, ← hc] at hi' hok'
  rw [upd_snd, ← hc, upd_comm _ _ _ hct.symm, upd_upd, upd_comm _ _ _ hct] at hR'
  have hth : m'.threads = m₁.threads.push { spawner := t, joined := false } := by rw [hm]
  have ht' := live_run hi' (by rw [upd_self])
  obtain ⟨hi₃, hok₃⟩ := issued hγ hi' (hok' γ hγ) ht' (u := c) (by rw [hc]; exact hMc)
    (JoinRight.code k) (fun _ => Detach.fork_born (gt := false) (m := { m₁ with current := t }) hb
      hi₂.csize ht.1 hf) (by rw [upd_snd, hth]; exact hR')
  exact h _ _ _ _ _ hd (inv_mk hi₃ (fun γ' h => by rw [hγ] at h; cases h; exact hok₃) hb')
    ⟨r₁, _, FHeap.disjoint_empty _, rfl, h1, joinRight_iff.mpr rfl⟩ (by rw [hm])

/-! ### The joins -/

/-- **What a thread that waits at a join knows**: its target's record, which names it as the joiner; it is
below the target, and nobody waits in a circle. -/
theorem waits {G₁ : ThreadId → Res × FJ} {m₁ : Mem} (hi : (proto C J).inv G₁ m₁)
    (hg : G₁ t = (r, .run K ks (some (u, R)) a gv)) : u ≠ 0 ∧
      (∃ s₁, m₁.threads[u]? = some { spawner := s₁, joined := false, joiner := some t }) ∧
      (proto C J).rank G₁ m₁ t < (proto C J).rank G₁ m₁ u ∧ Thread.joinValid m₁ t u = true := by
  obtain ⟨_, hR⟩ := rel hi
  have hy : (fun v => (G₁ v).2) t = .run K ks (some (u, R)) a gv := by simp only [hg]
  obtain ⟨-, s₁, b, hr₁, hsig, hbl⟩ := hR.wait _ _ _ _ _ _ _ hy
  exact ⟨fun e => (by subst e; rw [hR.root] at hr₁; cases hr₁), ⟨s₁, hr₁⟩,
    FJ.rank_lt ⟨_, _, _, _, by rw [hy]; rfl, hsig, hbl⟩ (hR.lt t (by rw [hg]; nofun)),
    joinValid_of hr₁ rfl rfl rfl (hR.noCycle t)⟩

/-- **The invariant after a join**: `t` gets the part that `u`'s promise describes, with the read shares
that the two parts gather. The ledger has no token for `u`, and may get the receipt. -/
theorem waited {G₁ : ThreadId → Res × FJ} {m₁ : Mem} {Pa : FAssn} (hut : u ≠ t)
    (hi : (proto C J).inv G₁ m₁) (hg : G₁ t = (r, .run K ks (some (u, R)) a gv)) (hp : Pa r)
    (hfin : (proto C J).fin (G₁ u))
    (hjn : ((Thread.join u).run { m₁ with current := t }).run = some (.ok ((), m'))) :
    ∃ r' M, (Pa ⋆ R) r' ∧ m'.current = t ∧ M u = none ∧
      (forkJoin J.γ J.prom M).Inv (upd G₁ t (r', .run K ks none a gv)) m' ∧
      (∀ γ, J.γ = some γ → RightsOk γ (ScWords.own (upd G₁ t (r', .run K ks none a gv)) m') m') ∧
      m'.born.size = m'.threads.size ∧
      FJ.Rel J.prom (M.set u (some JoinRight.doneCode))
        (upd (fun v => (G₁ v).2) t (.run K ks none a gv)) m'.threads := by
  obtain ⟨hu0, -⟩ := waits hi hg
  obtain ⟨R', b', hf, hr'⟩ := hfin
  obtain ⟨M, hi₁, hcov, hb⟩ := hi
  have hR := (inv_iff.mp hi₁).2.2.2
  have hy : (fun v => (G₁ v).2) t = .run K ks (some (u, R)) a gv := by simp only [hg]
  obtain ⟨hMu, s₁, b, hr₁, hsig, hbl⟩ := hR.wait _ _ _ _ _ _ _ hy
  have htl := hR.lt t (by rw [hg]; nofun)
  obtain rfl : R' = R := by
    simp only [hf, FJ.sig_fin, Option.some.injEq, Prod.mk.injEq] at hsig; exact hsig.1
  have hTj : m'.threads = m₁.threads.set! u { spawner := s₁, joined := true, joiner := some t } := by
    rw [(join_threads (m := { m₁ with current := t }) hr₁ hjn).2, Array.set!_eq_setIfInBounds]
  obtain ⟨hdj, hc', hi'⟩ := hi₁.join (FJ.run K ks none a gv) ⟨_, _, _, _, _, by rw [hg]⟩ hut hu0 hr₁
    rfl rfl hjn fun _ h => FJ.Rel.join h hy ⟨_, _, hf⟩ (fun _ => .inl rfl) hr₁
  have hbn : m'.born = m₁.born := by obtain ⟨_, -, -, rfl⟩ := join_eq hjn; rfl
  have hsz : m'.threads.size = m₁.threads.size := by rw [hTj]; simp
  obtain ⟨cs, ts, so, hm, -, hcl, -⟩ := join_mem hjn
  have hcl' : ∀ v : Nat, VClock.le (m₁.clocks[v]!) (m'.clocks[v]!) = true := fun v => by
    rw [hm]; exact hcl v
  have huj : m'.threads[u]? = some { spawner := s₁, joined := true, joiner := some t } := by
    rw [hTj, FJ.Rel.set_get (Array.getElem?_eq_some_iff.mp hr₁).1, ite_eq_left rfl]
  rw [hg] at hdj hi'
  refine ⟨_, M, ⟨r, _, hdj, rfl, hp, hr'⟩, hc', hMu, hi', fun γ hγ => ?_, by rw [hbn, hb, hsz], ?_⟩
  · refine rightsOk (ok_of hi₁ hcov γ hγ) (fun _ _ h => hbn ▸ h) fun v i g hv hgo htok => ?_
    have hgu : joinedB m₁ u = false := by simp [joinedB, hr₁]
    rw [joinedB_join (m := m₁) hu0 hjn] at hgo
    have hvu : v ≠ u := fun e => by rw [ite_eq_left e] at hgo; cases hgo
    rw [ite_eq_right hvu] at hgo
    by_cases e : v = t
    · subst e
      rw [upd_self] at htok
      have htok : 0 < (rsum r (G₁ u).1).tok γ i g := htok
      rw [Res.tok_rsum] at htok
      by_cases h0 : 0 < r.tok γ i g
      · exact ⟨v, ⟨htl, hgo⟩, by rw [hg]; exact h0, hcl' v⟩
      · refine ⟨u, ⟨(Array.getElem?_eq_some_iff.mp hr₁).1, hgu⟩, by omega, ?_⟩
        obtain ⟨j, hj, hle⟩ := hi'.joined u _ huj hu0 rfl rfl
        cases hj
        exact VClock.le_trans (hcl' u) hle
    · rw [upd_ne _ _ e] at htok
      exact ⟨v, ⟨hsz ▸ hv, hgo⟩, htok, hcl' v⟩
  · rw [hTj]
    refine hR.join hy ⟨_, _, hf⟩ (fun v => ?_) hr₁
    by_cases e : v = u
    · subst e; exact .inr ⟨rfl, GMap.set_same ..⟩
    · exact .inl (GMap.set_ne _ _ e)

/-- **The end of a join**: `t` consumed `u`'s handle and waited. It gets the part that `u`'s promise
describes, with the read shares that the two parts gather. -/
theorem wp_wait {Pa : FAssn} {s₀ : ThreadId} (hut : u ≠ t)
    (hr : m.threads[u]? = some { spawner := s₀, joined := false })
    (h0 : Thread.handleOpen m u = true) (hcur : m.current = t) (hp : Pa r)
    (hi : (proto C J).inv (upd G t (r, .run K ks (some (u, R)) a gv))
      (m.claimed u { spawner := s₀, joined := false }))
    {Q : Unit × σ → (ThreadId → Res × FJ) → Mem → Nat → Prop}
    (h : ∀ d G₁ m' r' M, n = d + 1 → (Pa ⋆ R) r' → m'.current = t → M u = none →
      (forkJoin J.γ J.prom M).Inv (upd G₁ t (r', .run K ks none a gv)) m' →
      (∀ γ, J.γ = some γ → RightsOk γ (ScWords.own (upd G₁ t (r', .run K ks none a gv)) m') m') →
      m'.born.size = m'.threads.size →
      FJ.Rel J.prom (M.set u (some JoinRight.doneCode))
        (upd (fun v => (G₁ v).2) t (.run K ks none a gv)) m'.threads → Q ((), s) G₁ m' d) :
    (proto C J).WP t ((joinC u : CM Tgt σ Unit).run s) Q G m n := by
  refine WP.joinC hr h0 (by rw [hcur]; exact hut) fun d hd => ⟨_, hi, fun G₁ m₁ hg hi₁ =>
    let ⟨_, ⟨_, hr₁⟩, hrk, hv⟩ := waits hi₁ hg
    ⟨fun _ => ⟨hrk, (Array.getElem?_eq_some_iff.mp hr₁).1, ⟨_, _, _, _, _, rfl⟩, hv⟩, fun hfin m' hjn =>
      let ⟨r', M, h1, h2, h3, h4, h5, h6, h7⟩ := waited hut hi₁ hg hp hfin hjn
      h d G₁ m' r' M hd h1 h2 h3 h4 h5 h6 h7⟩⟩

/-- **The join call**: the record of `u` gets its joiner, and `t` waits. -/
theorem claimed_inv {s₀ : ThreadId} {x' : FJ} (hi : (forkJoin J.γ J.prom M).Inv (upd G t (r, x)) m)
    (hk : ∀ γ, J.γ = some γ → RightsOk γ (ScWords.own (upd G t (r, x)) m) m)
    (hb : m.born.size = m.threads.size) (hcur : m.current = t)
    (hr : m.threads[u]? = some { spawner := s₀, joined := false })
    (hR : FJ.Rel J.prom M (upd (fun v => (G v).2) t x')
      (m.threads.set! u { spawner := s₀, joined := false, joiner := some t })) :
    (proto C J).inv (upd G t (r, x')) (m.claimed u { spawner := s₀, joined := false }) := by
  subst hcur
  refine inv_mk (hi.setRec hr (by rfl) (.inl rfl) fun _ _ => hR) (fun γ hγ => ?_)
    (by simpa [Mem.claimed] using hb)
  refine rightsOk (hk γ hγ) (fun _ _ h => h) fun v i g hv hgo htok => ⟨v, ⟨?_, ?_⟩, ?_, VClock.le_refl _⟩
  · simpa [Mem.claimed] using hv
  · rw [← joinedB_set (rec' := { spawner := s₀, joined := false, joiner := some m.current }) hr rfl]
    exact hgo
  · by_cases e : v = m.current
    · subst e; rw [upd_self] at htok ⊢; exact htok
    · rw [upd_ne _ _ e] at htok ⊢; exact htok

/-- **A join** of a child in the thread's list: it gets a part that the child's promise describes, with
the read shares that the two parts gather. -/
theorem wp_join {Pa R : FAssn} {ks' : List (ThreadId × FAssn)}
    {Q : Unit × σ → (ThreadId → Res × FJ) → Mem → Nat → Prop}
    (hi : (proto C J).inv (upd G t (r, .run K ks none a gv)) m) (hcur : m.current = t)
    (hk : ks.Perm ((u, R) :: ks')) (hp : Pa r)
    (h : ∀ k G₁ m' r', n = k + 1 → (proto C J).inv (upd G₁ t (r', .run K ks' none a gv)) m' →
      (Pa ⋆ R) r' → m'.current = t → Q ((), s) G₁ m' k) :
    (proto C J).WP t ((joinC u : CM Tgt σ Unit).run s) Q G m n := by
  obtain ⟨M, hi, hcov, hb⟩ := hi
  have hR := (inv_iff.mp hi).2.2.2
  rw [upd_snd] at hR
  obtain ⟨hlt, hr, -⟩ := hR.kid _ _ _ _ _ _ (upd_self _ _ _) u R (hk.mem_iff.mpr (List.mem_cons_self ..))
  refine wp_wait (Nat.ne_of_gt hlt) hr (handleOpen_own hr hcur.symm rfl) hcur hp
    (claimed_inv hi (ok_of hi hcov) hb hcur hr ?_) fun d G₁ m' r' _ hd hr' hc _ hi' hok hb' _ =>
      h d G₁ m' r' hd (inv_mk hi' hok hb') hr' hc
  have := hR.claim (upd_self _ _ _) hk
  rwa [upd_upd] at this

/-- `wp_join` with an update `hj` of a part `I` of what the thread then has (the readers' shares
together, `EUpd.halves_pts`): the caller names the update, the planner finds `I`. -/
theorem wp_join_upd {Pa R I Y F : FAssn} {ks' : List (ThreadId × FAssn)}
    (hj : EUpd I Y) {Q : Unit × σ → (ThreadId → Res × FJ) → Mem → Nat → Prop}
    (hi : (proto C J).inv (upd G t (r, .run K ks none a gv)) m) (hcur : m.current = t)
    (hk : ks.Perm ((u, R) :: ks')) (hp : Pa r)
    (hJ : EUpd (Pa ⋆ R) (I ⋆ F))
    (h : ∀ k G₁ m' r', n = k + 1 → (proto C J).inv (upd G₁ t (r', .run K ks' none a gv)) m' →
      (Y ⋆ F) r' → m'.current = t → Q ((), s) G₁ m' k) :
    (proto C J).WP t ((joinC u : CM Tgt σ Unit).run s) Q G m n :=
  wp_join hi hcur hk hp fun k G₁ m' _ hn hi' hp' hc =>
    let ⟨r', hq, hi'⟩ := eupd hi' hp' (hJ.trans hj.frame)
    h k G₁ m' r' hn hi' hq hc

/-- What the holder of a right knows, and the invariant once the right is spent. -/
theorem use_right {γ k : Nat} (hγ : J.γ = some γ)
    (hi : (proto C J).inv (upd G t (rsum r (tokRes γ u (JoinRight.code k)), .run K ks none a gv)) m) :
    ∃ M s₀, FJ.Rel J.prom M (upd (fun v => (G v).2) t (.run K ks none a gv)) m.threads ∧
      M u = some (JoinRight.code k) ∧ m.threads[u]? = some { spawner := s₀, joined := false } ∧
      m.BornLe u t ∧ (forkJoin J.γ J.prom (M.set u none)).Inv (upd G t (r, .run K ks none a gv)) m ∧
      RightsOk γ (ScWords.own (upd G t (r, .run K ks none a gv)) m) m ∧
      m.born.size = m.threads.size ∧ t < m.threads.size ∧ joinedB m t = false := by
  obtain ⟨M, hi, hcov, hb⟩ := hi
  have ht := live_run hi (by rw [upd_self])
  have hR := (inv_iff.mp hi).2.2.2
  rw [upd_snd] at hR
  have hok := ok_of hi hcov γ hγ
  obtain ⟨hM, hi', hok'⟩ := spent hγ hi hok ht
  obtain ⟨s₀, hr, -⟩ := hR.right u k hM
  exact ⟨M, s₀, hR, hM, hr, hok t u (JoinRight.code k) (by
    rw [ScWords.own_live ht, upd_self]
    show 0 < (rsum r (tokRes γ u (JoinRight.code k))).tok γ u _
    rw [Res.tok_rsum, Res.tok_tokRes]; simp) JoinRight.code_ne, hi', hok', hb, ht⟩

/-- **One token for a thread**: no part holds two rights to join `u`, and none holds a right beside a
receipt of a join or a detach. (Two parts never do: `FOwned.tok_unique`.) -/
theorem one_token {γ : Nat} {g g' : GRegion} {F : FAssn} (hγ : J.γ = some γ)
    (hi : (proto C J).inv (upd G t (r, .run K ks none a gv)) m)
    (hp : (F ⋆ (gfrag γ 0 u g ⋆ gfrag γ 0 u g')) r) : False := by
  obtain ⟨M, hi, -⟩ := hi
  have ht := live_run hi (by rw [upd_self])
  have ho := (inv_iff.mp hi).1
  rw [hγ] at ho
  obtain ⟨r₁, _, -, rfl, -, r₂, r₃, -, rfl, h2, h3⟩ := hp
  cases gfrag_iff.mp h2
  cases gfrag_iff.mp h3
  have hot := (ScWords.own_live (G := upd G t (rsum r₁ (rsum (tokRes γ u g) (tokRes γ u g')),
    .run K ks none a gv)) ht).trans (congrArg Prod.fst (upd_self _ _ _))
  have h1 := (led ho).tok_mem (v := t) (u := u) (g := g) (by
    rw [hot]; simp only [Res.tok_rsum, Res.tok_tokRes]; simp; omega)
  have h2 := (led ho).tok_mem (v := t) (u := u) (g := g') (by
    rw [hot]; simp only [Res.tok_rsum, Res.tok_tokRes]; simp; omega)
  obtain rfl : g = g' := Option.some.inj (h1.symm.trans h2)
  obtain ⟨rR, -, -, hh⟩ := (led ho).part ht.1
  have hh : Holds m _ (rsum rR (rsum rnil (authRes γ M))) := hh
  rw [← rsum_assoc, hot] at hh
  have := (hh.tokOk u g).1
  simp only [Res.tok_rsum, Res.tok_tokRes, ↓reduceIte] at this
  omega

/-- **A join by the holder of the right** (module doc), whoever spawned `u`: it gets what the name `k`
stands for, and the receipt. `hu`: the right is somewhere in the thread's part, and the planner of
`fsym` leaves the rest, `A`. `u`'s level is above the thread's. -/
theorem wp_join_right {γ k : Nat} {Pa A R : FAssn} {b : JoinAt}
    {Q : Unit × σ → (ThreadId → Res × FJ) → Mem → Nat → Prop}
    (hi : (proto C J).inv (upd G t (r, .run K ks none a gv)) m) (hcur : m.current = t)
    (hp : Pa r) (hγ : J.γ = some γ) (hu : EUpd Pa (joinRight γ u k ⋆ A))
    (h : ∀ d G₁ m' r', n = d + 1 → (proto C J).inv (upd G₁ t (r', .run K ks none a gv)) m' →
      ((A ⋆ R) ⋆ joinDone γ u) r' → m'.current = t → Q ((), s) G₁ m' d)
    (hk : J.prom k = (R, b)) (hl : a.lvl < b.lvl) :
    (proto C J).WP t ((joinC u : CM Tgt σ Unit).run s) Q G m n := by
  obtain ⟨_, ⟨r₁, r₂, -, rfl, h1, h2⟩, hi⟩ := eupd hi hp (hu.trans (.of_imp fun _ h => sep_comm h))
  cases joinRight_iff.mp h2
  obtain ⟨M, s₀, hR, hM, hr, hbl, hi', hok, hb, ht⟩ := use_right hγ hi
  obtain ⟨_, hru, hsu⟩ := hR.right u k hM
  have hut : u ≠ t := fun e => by
    subst e
    rw [upd_self, hk] at hsu
    simp only [FJ.sig_run, Option.some.injEq, Prod.mk.injEq] at hsu
    rw [hsu.2] at hl; exact absurd hl (Rat.lt_irrefl)
  have hcl := hR.claimRight (upd_self _ _ _) hM (by rw [hk]; exact hl) hr
  rw [upd_upd, hk] at hcl
  refine wp_wait hut hr ((hcur ▸ hbl : m.BornLe u m.current).handleOpen hr rfl) hcur h1
    (claimed_inv hi' (fun γ' h => by rw [hγ] at h; cases h; exact hok) hb hcur hr hcl)
    fun d G₁ m' r' M' hd hr' hc hMu hi₁ hok₁ hb₁ hR₁ => ?_
  have ht' := live_run hi₁ (by rw [upd_self])
  obtain ⟨hi₂, hok₂⟩ := issued hγ hi₁ (hok₁ γ hγ) ht' hMu JoinRight.doneCode
    (fun h => absurd rfl h) hR₁
  exact h d G₁ m' _ hd (inv_mk hi₂ (fun γ' h => by rw [hγ] at h; cases h; exact hok₂) hb₁)
    ⟨r', _, FHeap.disjoint_empty _, rfl, hr', joinDone_iff.mpr rfl⟩ hc

/-- **A detach by the holder of the right**, whoever spawned `u`: `u` keeps its part for ever, and
nobody gets its promise. It may run on after `main`'s end, with its part. -/
theorem wp_detach {γ k : Nat} {Pa A : FAssn}
    {Q : Unit × σ → (ThreadId → Res × FJ) → Mem → Nat → Prop}
    (hi : (proto C J).inv (upd G t (r, .run K ks none a gv)) m) (hcur : m.current = t)
    (hp : Pa r) (hγ : J.γ = some γ) (hu : EUpd Pa (joinRight γ u k ⋆ A))
    (h : ∀ m' r', (proto C J).inv (upd G t (r', .run K ks none a gv)) m' →
      (A ⋆ joinDone γ u) r' → m'.current = t → Q ((), s) G m' n) :
    (proto C J).WP t ((detachC u : CM Tgt σ Unit).run s) Q G m n := by
  obtain ⟨_, ⟨r₁, r₂, -, rfl, h1, h2⟩, hi⟩ := eupd hi hp (hu.trans (.of_imp fun _ h => sep_comm h))
  cases joinRight_iff.mp h2
  obtain ⟨M, s₀, hR, hM, hr, hbl, hi', hok, hb, ht⟩ := use_right hγ hi
  refine Detach.WP.detachC_open hr ((hcur ▸ hbl : m.BornLe u m.current).handleOpen hr rfl) ?_
  have hd := hR.detach hM hr
  have hsub : ∀ i, (M.set u none) i = none ∨
      (M.set u none) i = (M.set u (some JoinRight.doneCode)) i := fun i => by
    by_cases e : i = u
    · subst e; exact .inl (GMap.set_same ..)
    · exact .inr (by rw [GMap.set_ne _ _ e, GMap.set_ne _ _ e])
  have hgo := joinedB_set (rec' := { spawner := s₀, joined := true, released := true }) hr rfl
  have hi₁ := hi'.setRec (x' := FJ.run K ks none a gv) hr
    (rec' := { spawner := s₀, joined := true, released := true }) (by rfl) (.inr rfl)
    fun _ _ => hd.mono hsub
  have ht' : t < (m.threads.set! u { spawner := s₀, joined := true, released := true }).size ∧
      joinedB { m with threads := m.threads.set! u { spawner := s₀, joined := true, released := true } } t =
        false := ⟨by simpa using ht.1, by rw [hgo]; exact ht.2⟩
  have hok₁ := rightsOk (G' := upd G t (r₁, .run K ks none a gv))
    (m' := { m with threads := m.threads.set! u { spawner := s₀, joined := true, released := true } })
    hok (fun _ _ h => h) fun v i g hv hg htok =>
      ⟨v, ⟨by simpa using hv, by rw [hgo] at hg; exact hg⟩, htok, VClock.le_refl _⟩
  obtain ⟨hi₂, hok₂⟩ := issued hγ hi₁ hok₁ ht' (u := u) (GMap.set_same ..) JoinRight.doneCode
    (fun h => absurd rfl h) (by rw [GMap.set_set]; exact hd)
  exact h _ _ (inv_mk hi₂ (fun γ' h => by rw [hγ] at h; cases h; exact hok₂) (by simpa using hb))
    ⟨r₁, _, FHeap.disjoint_empty _, rfl, h1, joinDone_iff.mpr rfl⟩ hcur

/-! ## The ends -/

/-- The receipts in a thread's part are the ledger's. -/
theorem dones_mem {γ : Nat} : ∀ {gv : List ThreadId} {r : Res}, dones (some γ) gv r →
    ∀ u ∈ gv, 0 < r.tok γ u JoinRight.doneCode
  | [], _, _, _, h => by cases h
  | v :: vs, _, ⟨r₁, r₂, _, rfl, h1, h2⟩, u, hu => by
    rw [Res.tok_rsum]
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [joinDone_iff.mp h1, Res.tok_tokRes]; simp; omega
    · have := dones_mem h2 u hu; omega

/-- **The receipts of the rights that `t` gave away**: their threads are joined or detached. -/
theorem dones_done (hi : (forkJoin J.γ J.prom M).Inv G m) (ht : t < m.threads.size ∧ joinedB m t = false)
    {P : FAssn} (hd : (P ⋆ dones J.γ gv) (G t).1) : ∀ u ∈ gv, M u = some JoinRight.doneCode := by
  obtain ⟨r₁, r₂, -, he, -, h2⟩ := hd
  have ho := (inv_iff.mp hi).1
  intro u hu
  cases hγ : J.γ with
  | none =>
    rw [hγ] at h2
    cases gv with
    | nil => cases hu
    | cons _ _ => exact h2.elim
  | some γ =>
    rw [hγ] at h2 ho
    refine (led ho).tok_mem (v := t) ?_
    rw [ScWords.own_live ht, he, Res.tok_rsum]
    have := dones_mem h2 u hu; omega

/-- A thread drops its receipts. -/
theorem drop_dones {y : FJ} (hy : ∃ K a, y = .fin K a) (ht : t < m.threads.size ∧ joinedB m t = false) :
    ∀ {gv : List ThreadId} {r : Res} {P : FAssn}, (P ⋆ dones J.γ gv) r →
      (proto C J).inv (upd G t (r, y)) m → ∃ r', P r' ∧ (proto C J).inv (upd G t (r', y)) m
  | [], r, P, hd, hi => ⟨r, sep_emp.mp (by unfold dones at hd; exact hd), hi⟩
  | u :: us, r, P, hd, hi => by
    cases hγ : J.γ with
    | none =>
      rw [hγ] at hd
      obtain ⟨_, _, _, _, _, h⟩ := hd; exact h.elim
    | some γ =>
      have hd' : ((P ⋆ dones J.γ us) ⋆ joinDone γ u) r := by
        rw [hγ] at hd ⊢
        have hd : (P ⋆ (joinDone γ u ⋆ dones (some γ) us)) r := hd
        rw [sep_comm_eq (joinDone γ u), ← sep_assoc_eq] at hd; exact hd
      obtain ⟨r₁, r₂, -, rfl, h1, h2⟩ := hd'
      cases joinDone_iff.mp h2
      obtain ⟨M, hi, hcov, hb⟩ := hi
      obtain ⟨-, hi', hok'⟩ := spent hγ hi (ok_of hi hcov γ hγ) ht
      exact drop_dones hy ht h1 (inv_mk hi' (fun γ' h => by rw [hγ] at h; cases h; exact hok') hb)

/-! ## The threads and the results -/

variable {env : Env} {dispatch : Tgt → ConcM Tgt Unit} {main : ConcM Tgt α} {m₀ : Mem}
  {φ : α → Prop} {fuel : Nat} {o : Nat → Nat}

/-- **What a child's run gives**: it joined its own children, and its part `Pa` has what its promise
describes and the receipts of the rights that it gave away. -/
def KidPost (C : Tgt → FAssn → FAssn → Prop) (J : Rights Tgt) (t : ThreadId) (K : FAssn) (a : JoinAt) :
    Unit → (ThreadId → Res × FJ) → Mem → Nat → Prop := fun _ G m _ =>
  ∃ r gv Pa, (proto C J).inv (upd G t (r, .run K [] none a gv)) m ∧ Pa r ∧
    EUpd Pa (K ⋆ dones J.γ gv)

/-- **What `main`'s run gives**: a value with `φ`, no child left in its list, and in its part `Pa` the
receipts of the rights that it gave away, beside anything else (`P`). -/
def MainPost (C : Tgt → FAssn → FAssn → Prop) (J : Rights Tgt) (φ : α → Prop) :
    α → (ThreadId → Res × FJ) → Mem → Nat → Prop := fun v G m _ =>
  φ v ∧ ∃ r K a gv Pa P, (proto C J).inv (upd G 0 (r, .run K [] none a gv)) m ∧ Pa r ∧
    EUpd Pa (dones J.γ gv ⋆ P)

/-- **A thread's end**, with its receipts: the invariant with its last state. `main` ends with any
promise `R`. -/
theorem ended (hi : (proto C J).inv (upd G t (r, .run K [] none a gv)) m) {P : FAssn}
    (hd : (P ⋆ dones J.γ gv) r) (hR : t = 0 ∨ R = K) :
    (proto C J).inv (upd G t (r, .fin R a)) m := by
  obtain ⟨M, hi, hcov, hb⟩ := hi
  have hd := dones_done hi (live_run hi (by rw [upd_self])) (by rw [upd_self]; exact hd)
  obtain ⟨ho, hh, hj, hrel⟩ := inv_iff.mp hi
  rw [upd_snd] at hrel
  have hfin := hrel.fin (upd_self _ _ _) hd hR
  rw [upd_upd] at hfin
  have e : ScWords.own (upd G t (r, .fin R a)) m = ScWords.own (upd G t (r, .run K [] none a gv)) m :=
    ScWords.own_state
  exact inv_mk (inv_iff.mpr
      ⟨by rw [e]; exact ho, by rw [e]; exact hh, hj, by rw [upd_snd]; exact hfin⟩)
    (fun γ hγ => by rw [e]; exact ok_of hi hcov γ hγ) hb

/-- **A child's end** (`KidPost`): it keeps what its promise describes and drops its receipts. -/
theorem KidPost.fin {d : Nat} {v : Unit} (h : KidPost C J t K a v G m d) :
    ∃ r, K r ∧ (proto C J).inv (upd G t (r, .fin K a)) m := by
  obtain ⟨r₀, gv, _, hi₀, hp, hu⟩ := h
  obtain ⟨r', hq, hi'⟩ := eupd hi₀ hp hu
  have ht : t < m.threads.size ∧ joinedB m t = false :=
    let ⟨_, hi', _⟩ := hi'; live_run hi' (by rw [upd_self])
  exact drop_dones ⟨K, a, rfl⟩ ht hq (ended hi' hq (.inr rfl))

/-- **`main`'s end** (`MainPost`): the threads that are left keep the protocol, and an open handle is
one of a detached thread that still runs, or of a thread below it. -/
theorem MainPost.mainEnd {d : Nat} {v : α} (h : MainPost C J φ v G m d) : (proto C J).MainEnd G m := by
  obtain ⟨-, r₀, K, a, gv, _, P, hi₀, hp, hu⟩ := h
  obtain ⟨r', hq, hi'⟩ := eupd hi₀ hp (hu.trans (.of_imp fun _ h => sep_comm h))
  refine .inr ⟨⟨_, ended (R := fun _ => True) hi' hq (.inl rfl), _, _, rfl, trivial⟩, fun _ => ?_⟩
  obtain ⟨M, hi', -⟩ := hi'
  have hd := dones_done hi' (live_run hi' (by rw [upd_self])) (by rw [upd_self]; exact hq)
  refine ((inv_iff.mp hi').2.2.2.consumed (by simp only [upd_self]; rfl) hd).imp id ?_
  rintro ⟨u, rec, hr, hrel, K', ks, w, a', gv', hy⟩
  refine ⟨u, rec, hr, hrel, fun ⟨R, b, hf, _⟩ => ?_⟩
  simp only [upd_ne _ _ (Nat.succ_ne_zero u)] at hy
  rw [hf] at hy; cases hy

/-- **A target's contract gives the child's run** (`QKid`). `hk`: a child that starts with a part `B`
at a place of its target keeps the protocol and ends as `KidPost` says. -/
theorem kid_wp
    (hk : ∀ tgt B K a, C tgt B K → J.place tgt a → ∀ t G m r n, m.current = t → B r →
      (proto C J).inv (upd G t (r, .run K [] none a)) m →
      (proto C J).WP t (dispatch tgt) (KidPost C J t K a) G m n)
    (tgt : Tgt) (g : Res × FJ) (hg : (proto C J).init tgt g) (u : ThreadId) (G : ThreadId → Res × FJ)
    (m : Mem) (n : Nat) (_ : 0 < u) (hgu : G u = g) (hi : (proto C J).inv G m) :
    (proto C J).WP u (dispatch tgt) ((proto C J).QKid u) G { m with current := u } n := by
  obtain ⟨B, K, a, hC, hpl, hb, hr⟩ := hg
  obtain ⟨r, _⟩ := g
  cases hr
  refine WP.mono (fun _ _ _ _ h => ?_) (hk tgt B K a hC hpl u G _ r n rfl hb (by
    rw [← hgu, upd_same]; exact stop hi u))
  obtain ⟨_, h1, hi'⟩ := h.fin
  exact ⟨_, hi', K, a, rfl, h1⟩

/-- A child whose body is one thread's code: its contract is a thread triple. -/
theorem kid_of_triple {e : MemM α} {B : FAssn} (ht : FTTriple B e (fun _ => K)) (hc : m.current = t)
    (hb : B r) (hi : (proto C J).inv (upd G t (r, .run K [] none a)) m) :
    (proto C J).WP t (discard (ConcM.liftMem e) : ConcM Tgt Unit)
      (fun _ G' m' _ => ∃ r', K r' ∧ (proto C J).inv (upd G' t (r', .run K [] none a)) m') G m n :=
  WP.map (wp_step ht hi hc hb fun _ _ r' _ hi' hq _ => ⟨r', hq, hi'⟩)

/-- A child that gave no right away. -/
theorem kidPost_of : ∀ (v : Unit) G m n,
    (∃ r', K r' ∧ (proto C J).inv (upd G t (r', .run K [] none a)) m) → KidPost C J t K a v G m n :=
  fun _ _ _ _ ⟨r', hq, hi⟩ => ⟨r', [], K, hi, hq, .of_imp fun _ h => by
    unfold dones; exact sep_emp.mpr h⟩

/-- A child whose body calls concurrent functions: its contract is a triple of the body. -/
theorem kid_of_call {x : ConcM Tgt α} {B : FAssn} (hx : CTriple B x (fun _ => K)) (hc : m.current = t)
    (hb : B r) (hi : (proto C J).inv (upd G t (r, .run K [] none a)) m) :
    (proto C J).WP t (discard x : ConcM Tgt Unit)
      (fun _ G' m' _ => ∃ r', K r' ∧ (proto C J).inv (upd G' t (r', .run K [] none a)) m') G m n :=
  WP.map (call_at hx hi hc hb fun _ _ _ r' _ _ hq _ hi' => ⟨r', hq, hi'⟩)

/-- **Every schedule**: from the targets' runs (`kid_wp`) and `main`'s walk, a run that returns gives a
value with `φ` and no run gives an error: no data race, no deadlock, no panic, no thread left without
a join or a detach, and none of these in a detached thread that runs on after `main`'s end
(`Proto.run_spec_end`). -/
theorem results_rights (henv : env.spawn = .available)
    (hk : ∀ tgt B K a, C tgt B K → J.place tgt a → ∀ t G m r n, m.current = t → B r →
      (proto C J).inv (upd G t (r, .run K [] none a)) m →
      (proto C J).WP t (dispatch tgt) (KidPost C J t K a) G m n)
    (hsz : m₀.threads.size = 1)
    (hmain : ∀ n, (proto C J).WP 0 main (MainPost C J φ) G0 { m₀ with current := 0 } n) :
    (∀ v m, (Sched.run env dispatch fuel o main m₀).run = some (.ok (v, m)) → φ v) ∧
    ∀ e, e ≠ .stackOverflow → (Sched.run env dispatch fuel o main m₀).run ≠ some (.error e) := by
  have key : ∀ {r}, (Sched.run env dispatch fuel o main m₀).run = some r →
      (proto C J).Good (MainPost C J φ) r := fun hr =>
    (proto C J).run_spec_end env (Proto.of_available henv) dispatch G0 (kid_wp hk)
      (fun _ _ _ _ _ => MainPost.mainEnd) hsz hmain hr
  exact ⟨fun v m hr => let ⟨_, _, h, _⟩ := (key hr).1 v m rfl; h, fun e he hr => (key hr).2 rfl e he rfl⟩

/-- **A new ledger**: thread 0 gives its authority to the protocol's rest. -/
theorem start_ledger (ho : FOwned (upd (fun _ => rnil) 0 r) rnil m) (hc : m.current = 0)
    (hth : m.threads = #[{ spawner := 0, joined := true }]) {Pa : FAssn} (hp : Pa r) :
    ∃ γ r', Pa r' ∧ FOwned (upd (fun _ => rnil) 0 r') (rest (some γ) GMap.empty) m := by
  have ht : 0 < m.threads.size := by rw [hth]; decide
  have hu : EUpd Pa (Pa ⋆ FAssn.ex fun γ => gauth γ 0 GMap.empty) := by
    have h : EUpd (Pa ⋆ emp) (Pa ⋆ FAssn.ex fun γ => gauth γ 0 GMap.empty) :=
      EUpd.frameL ((EUpd.of_upd (Upd.alloc none)).trans (EUpd.exAll fun γ =>
        EUpd.dropEp.trans (.of_imp fun _ h => ⟨γ, h⟩)))
    rwa [show (Pa ⋆ emp) = Pa from funext fun _ => propext sep_emp] at h
  obtain ⟨_, ⟨r₁, r₂, hd, rfl, h1, γ, h2⟩, ho'⟩ := ho.eupd hc ht (by rw [upd_self]; exact hp) hu
  cases gauth_iff.mp h2
  have := ho'.give (a := r₁) (rA := authRes γ GMap.empty) ht (upd_self _ _ _) hd
  rw [upd_upd, upd_upd, rsum_rnil] at this
  exact ⟨γ, r₁, h1, this⟩

/-- **`results_rights` from the program's start memory**: `main` starts with a new ledger `γ`, the globals
`gs` and the plain mode, which allows its allocations. -/
theorem results_start_rights {pl : Placement} {gs : List (Array Byte × Nat × BlockKind)}
    {C : Nat → Tgt → FAssn → FAssn → Prop} {J : Nat → Rights Tgt} (hJ : ∀ γ, (J γ).γ = some γ)
    (hfit : Mem.GlobalsFit gs) (hlo : ∀ g ∈ gs, g.2.2.mappedLo = 0) (henv : env.spawn = .available)
    (hk : ∀ γ tgt B K a, C γ tgt B K → (J γ).place tgt a → ∀ t G m r n, m.current = t → B r →
      (proto (C γ) (J γ)).inv (upd G t (r, .run K [] none a)) m →
      (proto (C γ) (J γ)).WP t (dispatch tgt) (KidPost (C γ) (J γ) t K a) G m n)
    (hmain : ∀ γ m r n, m.current = 0 → (globals gs ⋆ plain) r →
      (proto (C γ) (J γ)).inv (upd G0 0 (r, .run emp [] none a)) m →
      (proto (C γ) (J γ)).WP 0 main (MainPost (C γ) (J γ) φ) G0 m n) :
    (∀ v m, (Sched.run env dispatch fuel o main (Mem.ofGlobals pl gs)).run = some (.ok (v, m)) → φ v) ∧
    ∀ e, e ≠ .stackOverflow → (Sched.run env dispatch fuel o main (Mem.ofGlobals pl gs)).run ≠
      some (.error e) := by
  obtain ⟨hh, hg⟩ := initRes_holds_plain pl gs hlo
  have hs := Mem.init_fseq pl gs hfit
  have hth := Mem.ofGlobals_threads pl gs
  have ho := (FOwned.one hh (by rw [hth]; rfl) (by rw [Mem.ofGlobals_clocks]; rfl)
    (Mem.ofGlobals_footprint pl gs) hs.2.1 hs.2.2 (Mem.MsgCov.of_atomics (Mem.ofGlobals_atomics pl gs))
    (fun v => by simp [Ghost.plain]) (fun _ => rfl)).current 0
  obtain ⟨γ, r, hr, ho'⟩ := start_ledger ho rfl hth hg
  exact results_rights henv (hk γ) (by rw [hth]; rfl) fun n => hmain γ _ _ n rfl hr
    (start_rest (hJ γ) ho' hth (by show (Mem.ofGlobals pl gs).born.size = 1; rw [Mem.ofGlobals_eq]; rfl))

/-! ### Without a ledger -/

/-- **The start** without a ledger: the one thread has the part `r`. -/
theorem start (ho : FOwned (upd (fun _ => rnil) 0 r) rnil m)
    (hth : m.threads = #[{ spawner := 0, joined := true }]) (hb : m.born.size = 1) :
    (proto C).inv (upd G0 0 (r, .run K [])) m :=
  start_rest rfl ho hth hb

/-- **`results_rights` without a ledger**: a child ends with its promise, and `main` without a child. -/
theorem results (henv : env.spawn = .available)
    (hk : ∀ tgt B K, C tgt B K → ∀ t G m r n, m.current = t → B r →
      (proto C).inv (upd G t (r, .run K [])) m → (proto C).WP t (dispatch tgt)
        (fun _ G' m' _ => ∃ r', K r' ∧ (proto C).inv (upd G' t (r', .run K [])) m') G m n)
    (hsz : m₀.threads.size = 1)
    (hmain : ∀ n, (proto C).WP 0 main
      (fun v G m _ => φ v ∧ ∃ r K, (proto C).inv (upd G 0 (r, .run K [])) m) G0
      { m₀ with current := 0 } n) :
    (∀ v m, (Sched.run env dispatch fuel o main m₀).run = some (.ok (v, m)) → φ v) ∧
    ∀ e, e ≠ .stackOverflow → (Sched.run env dispatch fuel o main m₀).run ≠ some (.error e) :=
  results_rights henv
    (fun tgt B K _ hC (hpl : _ = _) t G m r n hc hb hi => by
      subst hpl; exact WP.mono kidPost_of (hk tgt B K hC t G m r n hc hb hi))
    hsz fun n => WP.mono (fun _ _ _ _ ⟨hφ, r, K, hi⟩ => ⟨hφ, r, K, {}, [], (· = r), (· = r), hi, rfl,
      .of_imp fun _ h => by unfold dones; exact sep_comm (sep_emp.mpr h)⟩) (hmain n)

/-- **`results` of a program without globals**: `main` starts with a part of the plain mode,
which allows its allocations. -/
theorem results_start (henv : env.spawn = .available)
    (hk : ∀ tgt B K, C tgt B K → ∀ t G m r n, m.current = t → B r →
      (proto C).inv (upd G t (r, .run K [])) m → (proto C).WP t (dispatch tgt)
        (fun _ G' m' _ => ∃ r', K r' ∧ (proto C).inv (upd G' t (r', .run K [])) m') G m n)
    {pl : Placement}
    (hmain : ∀ m r n, m.current = 0 → plain r → (proto C).inv (upd G0 0 (r, .run emp [])) m →
      (proto C).WP 0 main (fun v G m _ => φ v ∧ ∃ r K, (proto C).inv (upd G 0 (r, .run K [])) m)
        G0 m n) :
    (∀ v m, (Sched.run env dispatch fuel o main (Mem.ofGlobals pl [])).run = some (.ok (v, m)) → φ v) ∧
    ∀ e, e ≠ .stackOverflow → (Sched.run env dispatch fuel o main (Mem.ofGlobals pl [])).run ≠
      some (.error e) := by
  obtain ⟨ho, hpl, hth, -⟩ := FOwned.start0_facts (σ := pl) (m := .ofGlobals pl []) rfl
  rw [upd_self] at hpl
  exact results henv hk (by rw [hth]; rfl) fun n => hmain _ _ n rfl hpl (start ho hth rfl)

end ForkJoin
end Zig
