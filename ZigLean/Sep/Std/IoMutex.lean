import ZigLean.Sep.Sync.Mutex
import ZigLean.Sep.Sync.LockSteps
import ZigLean.Sep.Sync.IoFutex

/-!
# `Io.Mutex` as a mutex (`MutexImpl`), once for every program

`Io.Mutex`'s `lockUncancelable` and `unlock` (Zig 0.16.0's std code; 0.17.1 translates to the same
code) are the same code in every program that uses them: only the names differ (each program's
`Gen` defines its own `Io_Mutex_State`, exits and locals). `IoMutexCode Tgt O` is that code passed
as parameters: the functions of a program's `Gen` with their unfolding equations, stated over the
code's normal form (`bind_assoc`, `pure_bind`, `ite_bind`). What stays of the generated code's
matches on its own exits is a continuation (`kL`, `fin`, `kX`, `kU`, `ufin`), of which the proof
uses only its value at the exit it takes. The futex calls are the operations
`O : IoFutexOps Tgt ι`, those of an implementation `F : IoFutexImpl Tgt` of `std.Io`'s futex slots
(`ZigLean/Sep/Sync/IoFutex.lean`) or std's wrappers over a vtable that holds them
(`ZigLean/Sep/Sync/IoSlots.lean`), and the walks use only the contract, in every memory of the
protocol in which the operations are the implementation's (`IoFutexOps.AgreesAt`).
`IoMutexCode.implOf` proves the mutex contract (`ZigLean/Sep/Sync/Mutex.lean`) once from the rules
of a lock's code (`ZigLean/Sep/Sync/LockRules.lean`), with the environment that makes the
operations the implementation's: nothing over an implementation itself (`impl`), the vtable's
futex slots over std's wrappers (`IoFutexImpl.Env`). A program instantiates it with its
names, its `Io`'s futex implementation and `rfl`/`simp` proofs of the equations
(`Proofs/Iogroup/Lock.lean`, `Proofs/Sync/IoMutex.lean`). The walks are rule-by-rule term proofs:
`fsym` cannot yet walk a shape whose continuations are hypotheses (ledger `fsym-abstract-shape`).
-/

namespace Zig

open Conc Proto LockWord

namespace IoMutexCode

variable {Tgt ι S σ E : Type} [Packed S 32] [DecidableEq S] [Inhabited σ] (O : IoFutexOps Tgt ι)

/-- `lockUncancelable`'s loop body, in normal form: the shared loop-entry tick,
`xchg(contended)`, and the futex wait if the word was not `unlocked`. -/
def bodyOf (st : States S) (rep stop : E) (p : Ptr) (io : ι) : CM Tgt σ E := do
  callMC tick
  let x ← atomicRmwAsC .xchg .acquire 4 p st.two
  if x != st.unl then do
    O.waitC io p st.two
    pure rep
  else pure stop

/-- `lockUncancelable` in normal form: `cmpxchg(unlocked → locked_once)`; if it fails, the futex
wait if the word was `contended`, then the loop. `kL` is the generated match after the loop,
`fin` the one on the function's exit. -/
def lockOf (st : States S) (body : Ptr → ι → CM Tgt σ E) (again : E → Bool) (ret : E)
    (kL : E → CM Tgt σ E) (fin : E → ConcM Tgt Unit) (p : Ptr) (io : ι) : ConcM Tgt Unit := do
  let e ← StateT.run' (do
      let x ← cmpxchgAsC .acquire .relaxed 4 p st.unl st.one
      if x.isSome then do
        let v ← liftM (optPayload x)
        if v == st.two then do
          O.waitC io p st.two
          let y ← loop (body p io) again
          kL y
        else do
          let y ← loop (body p io) again
          kL y
      else pure ret) default
  fin e

/-- `unlock` in normal form: `xchg(unlocked)`, then the generated match on the old value (`kX`:
nothing for `locked_once`, a futex wake for `contended`), on its exit (`kU`) and on the
function's exit (`ufin`). -/
def unlockOf {μ ν : Type} [Inhabited μ] (st : States S) (kX : Ptr → ι → S → CM Tgt μ ν)
    (kU : ν → CM Tgt μ ν) (ufin : ν → ConcM Tgt Unit) (p : Ptr) (io : ι) : ConcM Tgt Unit := do
  let e ← StateT.run' (do
      let v ← atomicRmwAsC .xchg .release 4 p st.unl
      let y ← kX p io v
      kU y) default
  ufin e

end IoMutexCode

/-- `Io.Mutex`'s code in a program's generated code, over the futex operations `O` of its `Io`
(module doc). -/
structure IoMutexCode (Tgt : Type) {ι : Type} (O : IoFutexOps Tgt ι) where
  /-- `Io.Mutex.State`. -/
  S : Type
  [pk : Packed S 32]
  [deq : DecidableEq S]
  /-- Its values `unlocked`, `locked_once`, `contended`. -/
  st : States S
  /-- `lockUncancelable`'s locals and exits. -/
  σ : Type
  [inh : Inhabited σ]
  E : Type
  /-- The exits: the function's return, the loop's end, the loop's repeat. -/
  ret : E
  stop : E
  rep : E
  again : E → Bool
  again_rep : again rep = true
  again_stop : again stop = false
  /-- The loop body. -/
  body : Ptr → ι → CM Tgt σ E
  body_eq : ∀ p io, body p io = IoMutexCode.bodyOf O st rep stop p io
  /-- `lockUncancelable`. -/
  lock : Ptr → ι → ConcM Tgt Unit
  lock_eq : ∃ (kL : E → CM Tgt σ E) (fin : E → ConcM Tgt Unit),
    (∀ p io, lock p io = IoMutexCode.lockOf O st body again ret kL fin p io) ∧
    kL stop = pure ret ∧ fin ret = pure ()
  /-- `unlock`'s locals and exits: the end of the match on the old value, the return. -/
  μ : Type
  [uinh : Inhabited μ]
  ν : Type
  umid : ν
  uret : ν
  /-- `unlock`. -/
  unlock : Ptr → ι → ConcM Tgt Unit
  unlock_eq : ∃ (kX : Ptr → ι → S → CM Tgt μ ν) (kU : ν → CM Tgt μ ν) (ufin : ν → ConcM Tgt Unit),
    (∀ p io, unlock p io = IoMutexCode.unlockOf st kX kU ufin p io) ∧
    (∀ p io, kX p io st.one = pure umid) ∧
    (∀ p io, kX p io st.two = do O.wakeC io p (1 : BitVec 32); pure umid) ∧
    kU umid = pure uret ∧ ufin uret = pure ()

namespace IoMutexCode

attribute [instance] IoMutexCode.pk IoMutexCode.deq IoMutexCode.inh IoMutexCode.uinh

open FLock

variable {Tgt ι : Type} {O : IoFutexOps Tgt ι} {F : IoFutexImpl Tgt} (C : IoMutexCode Tgt O)
  {γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-- `lock`'s loop invariant: thread `t` is at `spin`, and its next stop is covered. -/
def lockInv (P : Proto Tgt γ) (L : FLock γ) (t : ThreadId) (g : γ) (D : Nat) (_ : C.σ)
    (G : ThreadId → γ) (m : Mem) (d : Nat) : Prop :=
  d < D ∧ m.current = t ∧ P.Covered t m.threads.size G (L.set g .spin rnil) ∧
    P.inv (upd G t (L.set g .spin rnil)) m

/-- `lock`'s loop ends at `stop` when thread `t` holds the mutex; it has the turns that it had at its
last stop. -/
def lockPost (P : Proto Tgt γ) (L : FLock γ) (t : ThreadId) (g : γ) (D : Nat) (r : C.E × C.σ)
    (G : ThreadId → γ) (m : Mem) (d : Nat) : Prop :=
  r.1 = C.stop ∧ d < D ∧ m.current = t ∧ (L.part g).turns ≤ (L.part (G t)).turns ∧
    ∃ rL, P.inv (upd G t (L.set g .holds rL)) m

/-- One repeat of `lock`'s loop: `xchg(contended)`; the thread holds the mutex, or it waits at
the futex (a stop, so the depth gets smaller). It costs no turn: the thread waits while the holder
is due (`FLock.Counts`). -/
theorem body_wp {B : Nat} (hP : L.Fits K P U ok)
    (hT : P.cost = none ∨ L.Counts P B ∧ F.LockTurns) (hS : C.st.c = L.c)
    (t : ThreadId) (g : γ) (hok : ok g)
    (hu : 0 < (L.part g).gh.ac.frag .unmetered) (hpre : F.waitPre t (L.part g)) (io : ι)
    (hO : ∀ ⦃G m g'⦄, L.part g' = L.part g → L.ph g' ≠ .gone → P.inv (upd G t g') m →
      O.AgreesAt F io m)
    (D : Nat) (s : C.σ) (G : ThreadId → γ)
    (m : Mem) (d : Nat) (h : C.lockInv P L t g D s G m d) :
    P.WP t ((C.body L.ptr io).run s) (fun r G' m' d' =>
      if C.again r.1 then C.lockInv P L t g D r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : C.σ) => 0) s)
      else C.lockPost P L t g D r G' m' d') G m d := by
  obtain ⟨hD, hc, hch, hi⟩ := h
  rw [C.body_eq, bodyOf, StateT.run_bind]
  refine WP.bind ?_
  show P.WP t (ConcM.liftMem Zig.tick >>= fun a => pure (a, s)) _ _ _ _
  refine WP.bind (hP.wp_tick_unmetered_exact hi hc (by rw [L.ph_set]; decide)
    (by simpa only [L.part_set] using hu) fun hc₀ hi₀ => WP.pure' ?_)
  rw [StateT.run_bind]
  refine WP.bind (wp_xchgLockOn_covered hP C.st hS (.inl rfl) (g := L.set g .spin rnil)
    (L.ph_set _ _ _) ((hP.ok_set _ _ _).mpr hok) hi₀ hch fun k hk G₁ m₁ r hc₁ hg₁ hcase => ?_)
  simp only [L.set_set] at hcase
  rcases hcase with ⟨rfl, rL, hi₁⟩ | ⟨hr, hnF, hi₁⟩
  · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    refine WP.pure' ?_
    simp only [C.again_stop, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, by omega, hc₁, by rw [hg₁, L.part_set]; exact Nat.le_refl _, rL, hi₁⟩
  · have hne : (r != C.st.unl) = true := by simpa using hr
    have hph₁ : L.ph (G₁ t) = .spin := by rw [hg₁]; exact L.ph_set _ _ _
    simp only [hne, ↓reduceIte, StateT.run_bind]
    refine WP.bind ((hO (L.part_set _ _ _) (by rw [L.ph_set]; decide) hi₁).wp_waitC
      (wp_waitOn_covered F hP hT C.st hS hc₁ (g := L.set g .spin rnil) (L.ph_set _ _ _)
        ((hP.ok_set _ _ _).mpr hok) (by rw [L.part_set]; exact hpre) hi₁
        (hP.covered_of_not_free (hT.imp_right fun h => ⟨h.1, by
            rw [hg₁, L.part_set]; exact Nat.le_refl _⟩)
          (by rwa [← hg₁, upd_same] at hi₁) (not_acts_of_spin hph₁) (by rw [hph₁]; decide) hnF)
        fun k₂ hk₂ G₂ m₂ hc₂ hch₂ hi₂ => ?_))
    rw [StateT.run_pure]
    refine WP.pure' ?_
    simp only [C.again_rep, ↓reduceIte]
    exact ⟨⟨by omega, hc₂, hch₂, hi₂⟩, .inl (by omega)⟩

/-- **`lock` by thread `t`** at `out` (`g`), at an entry place of the primitive (`hen`), whose part
pays the retry loop's ticks from its unmetered fragment: it holds the mutex, with a resource
`rL`. The operations are the implementation's in every memory of the protocol at `t`'s part
(`hO`). In a protocol that counts turns (`k = 1`) the call costs two turns: one for the first try,
and one for the stop after it fails, since a failed `cmpxchg` may have read an old message while the
mutex is free. Every later stop is covered (`body_wp`). -/
theorem lock_wp_turns {B : Nat} (hP : L.Fits K P U ok)
    (hT : P.cost = none ∨ L.Counts P B ∧ F.LockTurns) {p : Ptr} (hp : p = L.ptr)
    (hS : L.c = C.st.c) (t : ThreadId) (g : γ) (hg : L.ph g = .out) (hok : ok g)
    (hen : K.enter (K.pl.ph g)) {r : Res} {n k : Nat} (hr : L.part g = r.addTurns (n + k + k))
    (hu : 0 < r.gh.ac.frag .unmetered) (hpre : F.waitPre t (r.addTurns n)) (io : ι)
    (hO : ∀ ⦃G m g'⦄, L.part g' = r.addTurns n → L.ph g' ≠ .gone → P.inv (upd G t g') m →
      O.AgreesAt F io m)
    (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hk : P.cost = none ∧ k = 0 ∨
      k = 1 ∧ m.current = t ∧ (L.part g).turns ≤ (L.part (G t)).turns)
    (hi : P.inv (upd G t g) m) :
    P.WP t (C.lock p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      (r.addTurns n).turns ≤ (L.part (G' t)).turns ∧
      ∃ rL, P.inv (upd G' t (L.set (L.setPart g (r.addTurns n)) .holds rL)) m') G m d := by
  subst hp
  have hS : C.st.c = L.c := hS.symm
  -- the thread's ghost value at the first try and after it; a stop at the second pays a turn
  let g₁ := L.setPart g (r.addTurns (n + k))
  let g₂ := L.setPart g (r.addTurns n)
  have hg₁ : L.ph g₁ = .out := (L.ph_setPart _ _).trans hg
  have hp₁ : L.part g₁ = r.addTurns (n + k) := L.part_setPart _ _
  have hp₂ : L.part g₂ = r.addTurns n := L.part_setPart _ _
  have hok₂ : ok g₂ := (hP.ok_setPart _ _).mpr hok
  have hi₁ : P.inv (upd G t g₁) m := hP.dropTurns hi hr (by rw [hg]; decide) (by omega)
    (hk.imp (fun h => by omega) fun h => h.2.1)
  have hdrop : ∀ {G₁ m₁ q rH}, m₁.current = t → q ≠ .gone → P.inv (upd G₁ t (L.set g₁ q rH)) m₁ →
      P.inv (upd G₁ t (L.set g₂ q rH)) m₁ := fun {_ _ q rH} hc hq hi => by
    have := hP.dropTurns (b := n) hi ((L.part_set _ _ _).trans hp₁) (by rw [L.ph_set]; exact hq)
      (by omega) (.inr hc)
    rwa [L.setPart_set, L.setPart_setPart] at this
  have hpay : ∀ {G₁ m₁ q}, G₁ t = g₁ → q ≠ .gone → P.inv (upd G₁ t (L.set g₂ q rnil)) m₁ →
      ∀ g', L.part g' = r.addTurns n → P.Covered t m₁.threads.size G₁ g' :=
      fun {_ _ q} hG hq hi g' hg' => .of_pay (by
    obtain ⟨rX, hiL, -⟩ := (hP.inv _ _).mp hi
    refine hk.elim (fun h => .inl h.1) fun hk => hT.imp_right fun hT => ⟨hT.1, (hiL.ht (t := t)
      (by rw [upd_self, L.ph_set]; exact hq)).1, ?_⟩
    rw [hG, hp₁, hg', Res.turns_addTurns, Res.turns_addTurns]; omega)
  have hch : P.Covered t m.threads.size G g₁ := .of_pay (by
    obtain ⟨rX, hiL, -⟩ := (hP.inv _ _).mp hi
    refine hk.elim (fun h => .inl h.1) fun hk => hT.imp_right fun hT => ⟨hT.1, (hiL.ht (t := t)
      (by rw [upd_self, hg]; decide)).1, ?_⟩
    have := hk.2.2
    rw [hr, Res.turns_addTurns] at this
    rw [hp₁, Res.turns_addTurns]; omega)
  obtain ⟨kL, fin, hlock, hkL, hfin⟩ := C.lock_eq
  rw [hlock, lockOf]
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  rw [StateT.run_bind]
  refine WP.bind (wp_casOn_covered hP C.st hS (.inl rfl) (g := g₁) hg₁
    ((hP.ok_setPart _ _).mpr hok) (by rw [hP.ph_part]; exact hen) hi₁ hch
    fun k₁ hk₁ G₁ m₁ v hc₁ hG₁ hcase => ?_)
  -- the loop, from `spin`
  have hloop : ∀ G₃ m₃ d₃, C.lockInv P L t g₂ d default G₃ m₃ d₃ →
      P.WP t ((do let y ← loop (C.body L.ptr io) C.again; kL y : CM Tgt C.σ C.E).run default)
        (fun a G₄ m₄ d₄ => P.WP t (fin a.1) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
          (r.addTurns n).turns ≤ (L.part (G' t)).turns ∧
          ∃ rL, P.inv (upd G' t (L.set g₂ .holds rL)) m') G₄ m₄ d₄) G₃ m₃ d₃ := by
    intro G₃ m₃ d₃ h₃
    rw [StateT.run_bind]
    refine WP.bind (WP.mono ?_ (WP.loop _ _ (C.lockInv P L t g₂ d) (fun _ => 0)
      (C.lockPost P L t g₂ d) (C.body_wp hP hT hS t g₂ hok₂
        (by rw [hp₂, Res.addTurns_unmetered]; exact hu) (by rw [hp₂]; exact hpre) io
        (fun _ _ _ h => hO (h.trans hp₂)) d) default G₃ m₃ d₃ h₃))
    rintro ⟨e, s'⟩ G' m' d' ⟨rfl, hd', hc', ht', rL, hi'⟩
    rw [hkL, StateT.run_pure]
    exact WP.pure' (by rw [hfin]; exact WP.pure' ⟨hd', hc', hp₂ ▸ ht', rL, hi'⟩)
  rcases hcase with ⟨rfl, rL, hi₁⟩ | ⟨rfl, hi₁⟩ | ⟨rfl, hi₁⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    exact WP.pure' (by
      rw [hfin]
      exact WP.pure' ⟨by omega, hc₁, by
        rw [hG₁, hp₁, Res.turns_addTurns, Res.turns_addTurns]; omega, rL,
        hdrop hc₁ (by decide) hi₁⟩)
  · simp only [Option.isSome_some, ↓reduceIte, StateT.run_bind]
    refine WP.bind (WP.callRC_ok (v := C.st.one) rfl ?_)
    have hne : (C.st.one == C.st.two) = false := beq_false_of_ne C.st.ne12
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hi₂ := hdrop hc₁ (by decide) hi₁
    exact hloop G₁ m₁ k₁ ⟨by omega, hc₁,
      hpay hG₁ (by decide) hi₂ _ ((L.part_set _ _ _).trans hp₂), hi₂⟩
  · simp only [Option.isSome_some, ↓reduceIte, StateT.run_bind]
    refine WP.bind (WP.callRC_ok (v := C.st.two) rfl ?_)
    simp only [beq_self_eq_true, ↓reduceIte, StateT.run_bind]
    have hi₂ := hdrop hc₁ (by decide) hi₁
    have hps : ∀ q, L.part (L.set g₂ q rnil) = r.addTurns n := fun _ => (L.part_set _ _ _).trans hp₂
    refine WP.bind ((hO (hps _) (by rw [L.ph_set]; decide) hi₂).wp_waitC
      (wp_waitOn_covered F hP hT C.st hS hc₁ (g := L.set g₂ .spin rnil) (L.ph_set _ _ _)
        ((hP.ok_set _ _ _).mpr hok₂) (by rw [hps]; exact hpre) hi₂
        (hpay hG₁ (by decide) hi₂ _ ((L.part_set _ _ _).trans (hps _)))
        fun k₂ hk₂ G₂ m₂ hc₂ hch₂ hi₃ => ?_))
    exact hloop G₂ m₂ k₂ ⟨by omega, hc₂, hch₂, hi₃⟩

/-- `lock_wp_turns` without a turn cost: the exact part. -/
theorem lock_wp (hP : L.Fits K P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = L.ptr)
    (hS : L.c = C.st.c) (t : ThreadId) (g : γ) (hg : L.ph g = .out) (hok : ok g)
    (hen : K.enter (K.pl.ph g)) (hu : 0 < (L.part g).gh.ac.frag .unmetered)
    (hpre : F.waitPre t (L.part g)) (io : ι)
    (hO : ∀ ⦃G m g'⦄, L.part g' = L.part g → L.ph g' ≠ .gone → P.inv (upd G t g') m →
      O.AgreesAt F io m)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (C.lock p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ rL, P.inv (upd G' t (L.set g .holds rL)) m') G m d := by
  have h0 : L.part g = (L.part g).addTurns 0 := (Res.addTurns_zero _).symm
  refine WP.mono ?_ (C.lock_wp_turns (B := 0) (n := 0) (k := 0) hP (.inl hcost) hp hS t g hg hok hen
    h0 hu (h0 ▸ hpre) io (fun _ _ _ h => hO (h.trans h0.symm)) G m d (.inl ⟨hcost, rfl⟩) hi)
  rintro _ G' m' d' ⟨hd, hc, -, rL, hi'⟩
  exact ⟨hd, hc, rL, by rwa [← h0, L.setPart_self] at hi'⟩

/-- The resource-polymorphic lock contract for the actual emitted Io.Mutex code: the
unbounded retry loop pays from the caller's unmetered fragment and returns its exact part,
including stack budgets. This is this code family's proved profile, not a generic default. -/
theorem lock_wp_resource (hP : L.Fits K P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = L.ptr)
    (hS : L.c = C.st.c) (t : ThreadId) (g : γ) (hg : L.ph g = .out) (hok : ok g)
    (hen : K.enter (K.pl.ph g)) (hu : F.tickWaitPre t (L.part g)) (io : ι)
    (hO : ∀ ⦃G m⦄, P.inv G m → O.AgreesAt F io m)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (C.lock p io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ r rL, keepPart t (L.part g) r ∧
        P.inv (upd G' t (L.set (L.setPart g r) .holds rL)) m') G m d := by
  refine WP.mono ?_ (C.lock_wp hP hcost hp hS t g hg hok hen hu.1 hu.2 io
    (fun _ _ _ _ _ h => hO h) G m d hi)
  rintro _ G' m' d' ⟨hd, hc, rL, hi'⟩
  exact ⟨hd, hc, L.part g, rL, rfl, by simpa only [L.setPart_self] using hi'⟩

/-- **`unlock` by the holder `t`** (`g`), whose part pays the wake: it goes to `out`. In a protocol
that counts turns (`k = 1`) the call costs two turns: one for the exchange and one for the wake. -/
theorem unlock_wp_turns {B : Nat} (hP : L.Fits K P U ok)
    (hT : P.cost = none ∨ L.Counts P B ∧ F.LockTurns) {p : Ptr} (hp : p = L.ptr)
    (hS : L.c = C.st.c) (t : ThreadId) (g : γ) (hg : L.ph g = .holds) (hok : ok g)
    {r : Res} {n k : Nat} (hr : L.part g = r.addTurns (n + k + k))
    (hpre : F.wakePre t (r.addTurns n)) (io : ι)
    (hO : ∀ ⦃G m g'⦄, L.part g' = r.addTurns n → L.ph g' ≠ .gone → P.inv (upd G t g') m →
      O.AgreesAt F io m)
    (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hk : P.cost = none ∧ k = 0 ∨
      k = 1 ∧ m.current = t ∧ (L.part g).turns ≤ (L.part (G t)).turns)
    (hi : P.inv (upd G t g) m) :
    P.WP t (C.unlock p io) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧
      (P.cost = none ∨ (r.addTurns n).turns ≤ (L.part (G' t)).turns) ∧
      P.inv (upd G' t (L.set (L.setPart g (r.addTurns n)) .out rnil)) m') G m d := by
  subst hp
  have hS : C.st.c = L.c := hS.symm
  let g₁ := L.setPart g (r.addTurns (n + k))
  let g₂ := L.setPart g (r.addTurns n)
  have hg₁ : L.ph g₁ = .holds := (L.ph_setPart _ _).trans hg
  have hp₁ : L.part g₁ = r.addTurns (n + k) := L.part_setPart _ _
  have hp₂ : L.part g₂ = r.addTurns n := L.part_setPart _ _
  have hi₁ : P.inv (upd G t g₁) m := hP.dropTurns hi hr (by rw [hg]; decide) (by omega)
    (hk.imp (fun h => by omega) fun h => h.2.1)
  have hdrop : ∀ {G₁ m₁ q}, m₁.current = t → q ≠ .gone → P.inv (upd G₁ t (L.set g₁ q rnil)) m₁ →
      P.inv (upd G₁ t (L.set g₂ q rnil)) m₁ := fun {_ _ q} hc hq hi => by
    have := hP.dropTurns (b := n) hi ((L.part_set _ _ _).trans hp₁) (by rw [L.ph_set]; exact hq)
      (by omega) (.inr hc)
    rwa [L.setPart_set, L.setPart_setPart] at this
  have hch : P.Covered t m.threads.size G g₁ := .of_pay (by
    obtain ⟨rX, hiL, -⟩ := (hP.inv _ _).mp hi
    refine hk.elim (fun h => .inl h.1) fun hk => hT.imp_right fun hT => ⟨hT.1, (hiL.ht (t := t)
      (by rw [upd_self, hg]; decide)).1, ?_⟩
    have := hk.2.2
    rw [hr, Res.turns_addTurns] at this
    rw [hp₁, Res.turns_addTurns]; omega)
  obtain ⟨kX, kU, ufin, hunlock, hone, htwo, hkU, hfin⟩ := C.unlock_eq
  rw [hunlock, unlockOf]
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  rw [StateT.run_bind]
  refine WP.bind (wp_xchgUnlockOn_covered hP C.st hS (g := g₁) hg₁ ((hP.ok_setPart _ _).mpr hok)
    hi₁ hch fun k₁ hk₁ G₁ m₁ v hc₁ hG₁ hcase => ?_)
  rcases hcase with ⟨rfl, hi₁⟩ | ⟨rfl, hi₁⟩
  · rw [StateT.run_bind, hone, StateT.run_pure, pure_bind, hkU, StateT.run_pure]
    exact WP.pure' (by
      rw [hfin]
      exact WP.pure' ⟨by omega, hc₁, .inr (by
        rw [hG₁, hp₁, Res.turns_addTurns, Res.turns_addTurns]; omega),
        hdrop hc₁ (by decide) hi₁⟩)
  · rw [StateT.run_bind, htwo, StateT.run_bind, bind_assoc]
    have hi₂ := hdrop hc₁ (by decide) hi₁
    have hps : L.part (L.set g₂ .wake rnil) = r.addTurns n := (L.part_set _ _ _).trans hp₂
    refine WP.bind ((hO hps (by rw [L.ph_set]; decide) hi₂).wp_wakeC
      (wp_wakeOn_covered F hP hT hc₁ (g := L.set g₂ .wake rnil) (L.ph_set _ _ _)
        ((hP.ok_set _ _ _).mpr ((hP.ok_setPart _ _).mpr hok)) (by rw [hps]; exact hpre) hi₂
        (.of_pay (by
          obtain ⟨rX, hiL, -⟩ := (hP.inv _ _).mp hi₂
          refine hk.elim (fun h => .inl h.1) fun hk => hT.imp_right fun hT => ⟨hT.1, (hiL.ht
            (t := t) (by rw [upd_self, L.ph_set]; decide)).1, ?_⟩
          rw [hG₁, hp₁, hps, Res.turns_addTurns, Res.turns_addTurns]; omega))
        fun k₂ hk₂ G₂ m₂ hc₂ ht₂ hi₃ => ?_))
    rw [L.set_set] at hi₃
    simp only [StateT.run_pure, pure_bind, hkU]
    exact WP.pure' (by rw [hfin]; exact WP.pure' ⟨by omega, hc₂, hps ▸ ht₂, hi₃⟩)

/-- `unlock_wp_turns` without a turn cost: the exact part. -/
theorem unlock_wp (hP : L.Fits K P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = L.ptr)
    (hS : L.c = C.st.c) (t : ThreadId) (g : γ) (hg : L.ph g = .holds) (hok : ok g)
    (hpre : F.wakePre t (L.part g)) (io : ι)
    (hO : ∀ ⦃G m g'⦄, L.part g' = L.part g → L.ph g' ≠ .gone → P.inv (upd G t g') m →
      O.AgreesAt F io m)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (C.unlock p io) (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧
      P.inv (upd G' t (L.set g .out rnil)) m') G m d := by
  have h0 : L.part g = (L.part g).addTurns 0 := (Res.addTurns_zero _).symm
  refine WP.mono ?_ (C.unlock_wp_turns (B := 0) (n := 0) (k := 0) hP (.inl hcost) hp hS t g hg hok
    h0 (h0 ▸ hpre) io (fun _ _ _ h => hO (h.trans h0.symm)) G m d (.inl ⟨hcost, rfl⟩) hi)
  rintro _ G' m' d' ⟨hd, hc, -, hi'⟩
  exact ⟨hd, hc, by rwa [← h0, L.setPart_self] at hi'⟩

/-- **`Io.Mutex` is a mutex** (`MutexImpl`), in every program whose code it is, over futex
operations that are an implementation's in every memory that knows `Ev io`: its environment. -/
def implOf (C : IoMutexCode Tgt O) (F : IoFutexImpl Tgt) (Ev : ι → FAssn)
    (hEv : ∀ io, Persistent (Ev io)) (hO : ∀ io m, m.Knows (Ev io) → O.AgreesAt F io m) :
    MutexImpl Tgt ι where
  lock := C.lock
  unlock := C.unlock
  c := C.st.c
  env := Ev
  env_persistent := hEv
  lock_pre := F.tickWaitPre
  lock_post := keepPart
  lock_plain_pre _ _ := F.tickWaitPre_plain
  lock_plain_post _ _ _ _ hr := hr
  lock_wp_resource hP hcost _ hp hS t g hg hok hen hu io hgv :=
    C.lock_wp_resource hP hcost hp hS t g hg hok hen hu io fun _ _ h => hO io _ (hgv h)
  unlock_pre := F.wakePre
  unlock_unmetered_pre := F.wakePre_unmetered
  unlock_wp hP hcost _ hp hS t g hg hok hpre io hgv G m d hi _ :=
    C.unlock_wp hP hcost hp hS t g hg hok hpre io (fun _ _ _ _ _ h => hO io _ (hgv h)) G m d hi

/-- `Io.Mutex` over every implementation of the futex slots, whose operations need nothing of the
memory. -/
def impl {F : IoFutexImpl Tgt} (C : IoMutexCode Tgt F.ops) : MutexImpl Tgt :=
  C.implOf F (fun _ => FAssn.emp) (fun _ => Persistent.emp) fun io m _ => F.ops_agreesAt io m

/-- **`Io.Mutex` costs two turns for a `lock` and two for an `unlock`** (`MutexImpl.Turns`), over an
implementation of the futex slots whose wait and wake cost one stop each. -/
theorem turns {F : IoFutexImpl Tgt} (C : IoMutexCode Tgt F.ops) (hF : F.LockTurns) :
    C.impl.Turns 2 2 where
  lock_wp hP hC _ hp hS t g hg hok hen r n hr hpl io _ G m d hi hc ht :=
    C.lock_wp_turns hP (.inr ⟨hC, hF⟩) hp hS t g hg hok hen (k := 1) hr hpl.2
      (F.waitPre_plain t _ (Res.addTurns_plain.mpr hpl)) io (fun _ m _ _ _ _ => F.ops_agreesAt io m)
      G m d (.inr ⟨rfl, hc, ht⟩) hi
  unlock_wp hP hC _ hp hS t g hg hok r n hr hpl io _ G m d hi hc ht :=
    WP.mono (fun _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1.resolve_left fun h => (nomatch h.symm.trans hC.cost),
        h.2.2.2⟩)
      (C.unlock_wp_turns hP (.inr ⟨hC, hF⟩) hp hS t g hg hok (k := 1) hr
        (F.wakePre_unmetered t _ (by rw [Res.addTurns_unmetered]; exact hpl.2)) io
        (fun _ m _ _ _ _ => F.ops_agreesAt io m) G m d (.inr ⟨rfl, hc, ht⟩) hi)

end IoMutexCode

end Zig
