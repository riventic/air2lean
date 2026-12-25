import ZigLean.Sep.Std.ThreadCondWait
import ZigLean.Sep.Std.ThreadDeadlinePart
import ZigLean.Sep.Sync.IoFutexTimed

/-!
# `Thread.Condition.timedWait` (`CondTimedImpl`), once for every program

`Condition.timedWait(mutex, ns)` of Zig 0.14.1 and 0.15.2 is `FutexImpl.wait` with a timeout: the wait of
`Condition.wait` (`ThreadCondWait.lean`) with a `Deadline` in the waiter's stack block
(`ThreadDeadlinePart.lean`). After an `error.Timeout` of `Deadline.wait` the waiter, still registered,
runs a loop on the state word: while the state has a signal it tries to take one and to return as if
woken; with none it takes its registration back, `(w, 0) → (w - 1, 0)`, and returns `error.Timeout`.
Both exits lock the mutex again.

`ThreadCondTimedCode` is that code next to `ThreadCondCode`. `ThreadCondTimedCode.implOf` is the contract
`CondTimedImpl`, for a waiter that holds the state of the clock (`Os.clockIn`) next to a rest with the
plain mode.

**The race between a timeout and a signal.** The waiter leaves only by a `cmpxchg` from a state without a
signal, so it owes no wake (`FCond.wp_leave`). A signal posted before that is in the state: the waiter
takes it, and another waiter that is woken for it finds none and sleeps again, as after every signal that
one of several waiters takes. A signal posted after that counts the waiters that are left.

**What `error.Timeout` says here**: nothing about the clock (the OS may end a timed wait at any time,
premise OSF-01), so `Expired` is `True`. **The contract is conditional** on `Os.ElapsedFits V k`, which no
premise gives: without it `Timer.read` can panic (`ZigLean/Sep/Std/ThreadTimer.lean`).
-/

namespace Zig

open FAssn Conc Conc.Proto Os

namespace FCond

variable {Tgt γ σ : Type} {L : FLock γ} {C : FCond γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {t : ThreadId} {G : ThreadId → γ}
  {m : Mem} {n : Nat} {g : γ} {s : σ}

/-- **The waiter's OS futex wait with a timeout at the epoch** (`Os.futexWait` with `timed`, OSF-01), as
`wp_osWaitEp`: it goes on at `afterWait` with any result, `timedOut` too. The sleep can end by itself, so
the client owes no liveness. -/
theorem wp_osWaitEpTimed (hC : C.Fits L P U ok) {i jr : Nat} {e : BitVec 32}
    (hg : C.ph g = .reg i jr false e) (hgo : L.ph g = .out) (hc : m.current = t)
    (hi : P.inv (upd G t g) m) {Q : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ r G₁ m', m'.current = t →
      P.inv (upd G₁ t (C.set g (afterWait i jr e))) m' → Q r G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (Os.futexWait C.Ep.ptr e true : ConcM Tgt Os.WaitResult) Q G m n :=
  let hF := hC.toFits
  let ⟨hs, he⟩ := waitEpTimedFacts hC hg hgo (hF.heldOut hgo hi)
  hF.wp_wordOsWaitTimed (hF.wRest (.inr rfl)) (hF.wAp (.inr rfl)) (afterWait i jr e) hgo hc hi
    (waitEpOs hC hgo _) (fun _ _ hg₁ _ hi₁ => hF.retEp hg hgo hg₁ hi₁) (waitEpRead hC hg) hs he h
    hcost (live_of hg)

/-- **A load of the epoch that decides nothing** (`Thread.Futex.timedWait` with no time left): the thread
stays where it is, whatever it read. -/
theorem wp_loadEpStay (hC : L.Fits (C.prim L) P U ok) {ord : AtomicOrder} {p : CPh}
    (hg : C.ph g = p) (hp : p ≠ .out) (hi : P.inv (upd G t g) m)
    {Q : BitVec 32 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ v G₁ m', m'.current = t → P.inv (upd G₁ t g) m' → Q (v, s) G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicLoadC (n := 32) ord 4 C.Ep.ptr : CM Tgt σ (BitVec 32)).run s) Q G m n :=
  FLock.wp_wordLoad hC (hC.wRest (.inr rfl)) (hC.wAp (.inr rfl)) hi (hlv := live_of hg hp)
    fun k hk G₁ rY m₁ m' b _ hg₁ hc₁ hU hiL hY _ _ _ _ hh _ hw₀ hct hrun hA _hS _hR hL =>
      have hop := hA (fun _ => none) (fun _ _ _ => rfl)
      h k (by omega) b G₁ m' (hop.current.trans hc₁)
        (hC.afterReadC (.inr rfl) hg₁ (live_of hg hp) hU hiL.w hY (mstep_op hc₁ hw₀
          (hg₁ ▸ live_of hg hp) hct (by rcases hrun with ⟨c, hr⟩; exact .load hr) hiL.w.csize
          (.inl hh)) hA hL hh)

end FCond

namespace ThreadCondCode

variable {Tgt σ E : Type}

/-- The wait after a timeout when the state read last has no signal, in normal form: the relaxed
`cmpxchg` that takes the registration back; on failure a repeat with the value read (`rep`), on success
`lock` and the return of `error.Timeout` (`tdone`). -/
def leaveOf (st : σ → BitVec 32) (setSt : σ → BitVec 32 → σ) (lock : Ptr → ConcM Tgt Unit)
    (rep tdone : E) (p q : Ptr) : CM Tgt σ E := do
  let x ← get
  let x ← sub false (st x) 1
  let x_1 ← get
  let x ← cmpxchgWeakC AtomicOrder.relaxed AtomicOrder.relaxed 4 p (st x_1) x
  if Option.isSome x then do
    let x ← optPayload x
    modify fun s => setSt s x
    pure rep
  else do
    callC (lock q)
    pure tdone

/-- The body of the loop after a timeout in normal form: the loop-entry tick, the inner loop that takes a
signal, and the generated match `k` after it. -/
def tbodyOf (inner : Ptr → Ptr → CM Tgt σ E) (again : E → Bool) (k : Ptr → Ptr → E → CM Tgt σ E)
    (p q : Ptr) : CM Tgt σ E := do
  callMC tick
  let y ← loop (inner p q) again
  k p q y

/-- `Condition.timedWait` in normal form: `FutexImpl.wait` with the timeout. -/
def twaitOf [Inhabited σ] (fwait : Ptr → Ptr → Option (BitVec 64) → ConcM Tgt (Except ErrName Unit))
    (ret : Except ErrName Unit → E) (fin : E → ConcM Tgt (Except ErrName Unit)) (p q : Ptr)
    (ns : BitVec 64) : ConcM Tgt (Except ErrName Unit) := do
  let e ← StateT.run' ((do
      let r ← callC (fwait p q (some ns))
      pure (ret r)) : CM Tgt σ E) default
  fin e

end ThreadCondCode

/-- `Thread.Condition` with `timedWait` in a program's generated code (module doc). -/
structure ThreadCondTimedCode (Tgt : Type) (env : Os.Env) extends ThreadCondCode Tgt,
    ThreadDeadlineCode Tgt env where
  /-- The exits after a timeout: the return of `error.Timeout`; the inner loop's end and repeat; the
  repeat of the loop around it. -/
  tdone : E
  tstop : E
  tirep : E
  trep : E
  tiagain : E → Bool
  tagain : E → Bool
  oagain_tdone : oagain tdone = false := by rfl
  tiagain_rep : tiagain tirep = true := by rfl
  tiagain_stop : tiagain tstop = false := by rfl
  tiagain_done : tiagain done = false := by rfl
  tagain_rep : tagain trep = true := by rfl
  tagain_done : tagain done = false := by rfl
  tagain_tdone : tagain tdone = false := by rfl
  /-- The body of the inner loop after a timeout: that of the wait's own inner loop. -/
  tinner : Ptr → Ptr → CM Tgt σ E
  tinner_eq : ∀ p q, tinner p q =
    ThreadCondCode.innerOf st setSt (fun q => M.lock q ⟨⟩) tirep tstop done p q
  /-- The body of the loop after a timeout. -/
  tbody : Ptr → Ptr → CM Tgt σ E
  tbody_eq : ∃ k : Ptr → Ptr → E → CM Tgt σ E,
    (∀ p q, tbody p q = ThreadCondCode.tbodyOf tinner tiagain k p q) ∧
    (∀ p q, k p q tstop =
      ThreadCondCode.leaveOf st setSt (fun q => M.lock q ⟨⟩) trep tdone p q) ∧
    ∀ p q, k p q done = pure done
  /-- `outer_eq` with the code after an `error.Timeout`: that loop. -/
  outer_timed : ∃ (k : E → CM Tgt σ E) (kerr : Ptr → Ptr → Ptr → Except ErrName Unit → CM Tgt σ E)
      (kt : Ptr → Ptr → E → CM Tgt σ E),
    (∀ p q d, outer p q d =
      ThreadCondCode.outerOf ep setEp setSt dwait pay inner iagain k kerr p q d) ∧
    k istop = pure orep ∧ k done = pure done ∧
    (∀ p q d, kerr p q d (.error "Timeout") = loop (tbody p q) tagain >>= kt p q) ∧
    (∀ p q, kt p q done = pure done) ∧ ∀ p q, kt p q tdone = pure tdone
  /-- `fwait_eq` with the return of `error.Timeout`. -/
  fwait_timed : ∃ fin : E → ConcM Tgt (Except ErrName Unit),
    (∀ p q o, fwait p q o = ThreadCondCode.fwaitOf st fd setEp setSt setFd dassert
      (fun q => M.unlock q ⟨⟩) dinit outer oagain fin p q o) ∧ fin done = pure (.ok ()) ∧
      fin tdone = pure (.error "Timeout")
  /-- `Condition.timedWait`. -/
  twait : Ptr → Ptr → BitVec 64 → ConcM Tgt (Except ErrName Unit)
  twait_eq : ∃ (σ E : Type) (_ : Inhabited σ) (r : Except ErrName Unit → E)
      (fin : E → ConcM Tgt (Except ErrName Unit)),
    (∀ p q ns, twait p q ns = ThreadCondCode.twaitOf (σ := σ) fwait r fin p q ns) ∧
      ∀ v, fin (r v) = pure v

namespace ThreadCondTimedCode

open ThreadCondCode ThreadDeadline ThreadDeadlineCode

variable {Tgt : Type} {env : Os.Env} (X : ThreadCondTimedCode Tgt env) {V : Clock → Int → Prop}

section
variable {γ : Type} {L : FLock γ} {C : FCond γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {t : ThreadId} {g : γ}

/-- A registered waiter that read the state after its futex wait can stay at the place after that wait. -/
theorem stay_reg (hC : L.Fits (C.prim L) P U ok) {jr : Nat} {G : ThreadId → γ} {m : Mem} {i : Nat}
    {e : BitVec 32} {sn : Bool} {r : Res} (h : P.inv (upd G t (gRD L C g i jr sn e r)) m) :
    P.inv (upd G t (gRD L C g i jr true e r)) m := by
  cases sn with
  | true => exact h
  | false =>
    have := hC.retEp (gRD_ph hC) (gRD_lph hC) (upd_self _ _ _) h
    rwa [upd_upd, FCond.afterWait, gRD_set hC] at this

/-! ## After a timeout -/

/-- The loop after a timeout ends as if woken (`done`), or with `error.Timeout` (`tdone`). -/
def Ends (e : X.E) (v : Except ErrName Unit) : Prop :=
  e = X.done ∧ v = .ok () ∨ e = X.tdone ∧ v = .error "Timeout"

/-- **The waiter leaves with no signal in the state** (`leaveOf`): it takes its registration back and
locks the mutex again, or repeats with the value that it read. -/
theorem leave_wp (hC : L.Fits (C.prim L) P U ok) (hcost : P.cost = none) {D : FAssn}
    (hpl : ∀ r, D r → r.Plain) (hLc : L.c = X.M.c) (hgx : C.ph g = .out) (hok : ok g) (hcx : C.cx g)
    {jr d₀ : Nat} (hgv : P.Gives (X.M.env ⟨⟩)) {s : X.σ} {G : ThreadId → γ} {m : Mem} {d : Nat}
    (hs : (X.st s).toNat / 65536 = 0) (h : X.innerInv (fun _ => true) D P L C t g jr d₀ s G m d) :
    P.WP t ((leaveOf X.st X.setSt (fun q => X.M.lock q ⟨⟩) X.trep X.tdone C.S.ptr L.ptr).run s)
      (fun x G' m' d' => d' < d ∧ if X.tagain x.1
        then X.innerInv (fun _ => true) D P L C t g jr d₀ x.2 G' m' d'
        else X.outerPost (fun e => ∃ v, X.Ends e v) D P L t g d₀ x G' m' d') G m d := by
  obtain ⟨hd, hc, hb, i, r, hr, hi⟩ := h
  have hcx' : C.cx (gRD L C g i jr true (X.ep s) r) :=
    (hC.role_part false _ _).mpr ((C.cx_set _ _).mpr ((hC.role_l false g .out rnil).mpr hcx))
  have hw := hb.2
  unfold leaveOf
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine WP.bind (WP.callRC_ok (v := X.st s - 1) (by rw [Auto.sub_ok (by simp; omega)]; rfl) ?_)
  dsimp only
  refine WP.bind (FCond.wp_leave hC hcx' (gRD_lph hC) hs hb rfl (gRD_ph hC) hi
    fun k hk G₁ m₁ hc₁ => ⟨fun hi₁ => ?_, fun b hb₁ hi₁ => ?_⟩)
  · -- out of the condition's code: `lock`
    rw [gRD_out hC hgx] at hi₁
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
    refine WP.bind (WP.callC (WP.mono ?_ (X.relock_wp hC hcost hLc hok hgv hpl hr hi₁)))
    rintro _ G₂ m₂ d₂ ⟨hd₂, hc₂, hl⟩
    rw [StateT.run_pure]
    refine WP.pure' ⟨by omega, ?_⟩
    simp only [X.tagain_tdone, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by omega, ⟨_, .inr ⟨rfl, rfl⟩⟩, hc₂, hl⟩
  · -- the `cmpxchg` failed: the read value
    simp only [Option.isSome_some, ↓reduceIte, StateT.run_bind]
    refine WP.bind (WP.callRC_ok (x := optPayload (some b)) rfl ?_)
    simp only [StateT.run_modify, StateT.run_pure, pure_bind]
    refine WP.pure' ⟨by omega, ?_⟩
    simp only [X.tagain_rep, ↓reduceIte]
    exact ⟨by omega, hc₁, by rw [X.st_setSt]; exact hb₁, i, r, hr, by rw [X.ep_setSt]; exact hi₁⟩

/-- One pass of the loop after a timeout: take a signal, or leave with none. -/
theorem tbody_wp (hC : L.Fits (C.prim L) P U ok) (hcost : P.cost = none) {D : FAssn}
    (hpl : ∀ r, D r → r.Plain) (hLc : L.c = X.M.c) (hgx : C.ph g = .out) (hok : ok g) (hcx : C.cx g)
    (jr d₀ : Nat) (hgv : P.Gives (X.M.env ⟨⟩)) (s : X.σ) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (h : X.innerInv (fun _ => true) D P L C t g jr d₀ s G m d) :
    P.WP t ((X.tbody C.S.ptr L.ptr).run s) (fun x G' m' d' =>
      if X.tagain x.1 then X.innerInv (fun _ => true) D P L C t g jr d₀ x.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) x.2 < (fun (_ : X.σ) => 0) s)
      else X.outerPost (fun e => ∃ v, X.Ends e v) D P L t g d₀ x G' m' d') G m d := by
  obtain ⟨hd, hc, hb, i, r, hr, hi⟩ := h
  obtain ⟨k, hbody, hkstop, hkdone⟩ := X.tbody_eq
  rw [hbody, tbodyOf, StateT.run_bind]
  -- the loop's tick, paid from the unmetered fragment of the part
  refine WP.bind ?_
  show P.WP t (ConcM.liftMem Zig.tick >>= fun a => pure (a, s)) _ _ _ _
  refine WP.bind (hC.wp_tick_unmetered hi hc (by rw [gRD_lph hC]; decide)
    (by rw [L.part_setPart]; exact (hpl r hr).unmetered) fun m₀ hc hi => WP.pure' ?_)
  rw [StateT.run_bind]
  refine WP.bind (WP.mono ?_ (WP.loop _ _ (X.innerInv (fun _ => true) D P L C t g jr (d + 1))
    (fun _ => 0) (X.innerPost (fun _ => true) X.tstop D P L C t g jr (d + 1))
    (fun s G m d h => by
      rw [X.tinner_eq]
      exact X.inner_wp hC hcost hpl hLc t g hgx hok jr _ hgv (fun _ _ => rfl) (stay_reg hC)
        X.tiagain_rep X.tiagain_stop X.tiagain_done s G m d h) s G m₀ d
    ⟨by omega, hc, hb, i, r, hr, hi⟩))
  rintro ⟨x, s'⟩ G₁ m₁ d₁ ⟨hd₁, hc₁, ⟨hx, hs₁, hb₁, i₁, r₁, hr₁, hi₁⟩ | ⟨hx, hl⟩⟩
  · obtain rfl : x = X.tstop := hx
    show P.WP t ((k _ _ X.tstop).run s') _ G₁ m₁ d₁
    rw [hkstop]
    refine WP.mono (fun x G₂ m₂ d₂ ⟨hd₂, h⟩ => ?_)
      (X.leave_wp (d₀ := d₀) hC hcost hpl hLc hgx hok hcx hgv hs₁
        ⟨by omega, hc₁, hb₁, i₁, r₁, hr₁, hi₁⟩)
    split
    · rename_i ha; rw [ite_eq_left ha] at h; exact ⟨h, .inl (by omega)⟩
    · rename_i ha; rw [ite_eq_right ha] at h; exact h
  · obtain rfl : x = X.done := hx
    show P.WP t ((k _ _ X.done).run s') _ G₁ m₁ d₁
    rw [hkdone, StateT.run_pure]
    refine WP.pure' ?_
    simp only [X.tagain_done, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by omega, ⟨_, .inl ⟨rfl, rfl⟩⟩, hc₁, hl⟩

/-! ## The wait with a deadline -/

variable {rF : Res} {ns : BitVec 64}

/-- The waiter's part while its deadline runs. -/
def DlS (V : Clock → Int → Prop) (rF : Res) (ns : BitVec 64) (q : Ptr) (r : Res) : Prop :=
  ∃ s, Reading V X.TM.clock s ∧ X.Dl V rF ns s q r

/-- **`Deadline.wait` with a timeout** by a registered waiter with its deadline block
(`ThreadDeadlineCode.dwait_wp`): back from its futex wait, with `error.Timeout` or nothing. -/
theorem dwait_wp (hC' : C.Fits L P U ok) (hcost : P.cost = none) (hv : env.Valid)
    (hV : ElapsedFits V X.TM.clock) (hF : rF.Plain) {q : Ptr} {jr : Nat} (i : Nat) (e : BitVec 32)
    (r : Res) (G : ThreadId → γ) (m : Mem) (d : Nat) (hc : m.current = t) (hr : X.DlS V rF ns q r)
    (hi : P.inv (upd G t (gRD L C g i jr false e r)) m) :
    P.WP t (X.dwait q C.Ep.ptr e) (fun x G' m' d' =>
      (x = .ok () ∨ x = .error "Timeout" ∧ True) ∧ d' < d ∧ m'.current = t ∧
      ∃ r', X.DlS V rF ns q r' ∧ P.inv (upd G' t (gRD L C g i jr true e r')) m') G m d := by
  have hC := hC'.toFits
  obtain ⟨s, hs, hr⟩ := hr
  have hl : ∀ {sn r'}, L.ph (gRD L C g i jr sn e r') ≠ .gone := by
    intro sn r'; rw [gRD_lph hC]; decide
  have hp : ∀ {sn r₁ r₂}, L.setPart (gRD L C g i jr sn e r₁) r₂ = gRD L C g i jr sn e r₂ :=
    L.setPart_setPart _ _ _
  refine WP.mono ?_ (X.toThreadDeadlineCode.dwait_wp (g₁ := gRD L C g i jr false e r)
    (g₂ := gRD L C g i jr true e r) (e := e) hC hcost hv hV hF hl hl hs
    (fun hi => hC.wordWordAt (hC.wRest (.inr rfl)) hi) (fun {G m n r Q} hc hi h => ?_)
    (fun {σ s G m n r Q} hc hi h => ?_) r G m d hr hc (by rwa [hp]))
  · rintro x G' m' d' ⟨hx, hd, hc', r', hr', hi'⟩
    exact ⟨hx.imp_right (⟨·, trivial⟩), hd, hc', r', ⟨s, hs, hr'⟩, by rwa [hp] at hi'⟩
  · rw [hp] at hi
    refine FCond.wp_osWaitEpTimed hC' (gRD_ph hC) (gRD_lph hC) hc hi fun k hk w G₁ m' hc' hi' =>
      h k hk w G₁ m' hc' ?_
    rwa [hp, ← gRD_set hC]
  · rw [hp] at hi
    exact FCond.wp_loadEpStay hC (gRD_ph hC) (by nofun) (stay_reg hC hi)
      fun k hk v G₁ m' hc' hi' => h k hk v G₁ m' hc' (by rwa [hp])

/-- **`Condition.timedWait(ns)`** by the mutex's holder, out of the condition's code, whose part is the
clock's state next to a rest with the plain mode. -/
theorem twait_wp (hC : C.Fits L P U ok) (hcost : P.cost = none) (hv : env.Valid)
    (hV : ElapsedFits V X.TM.clock) {p q : Ptr} (hp : p = C.S.ptr) (hq : q = L.ptr)
    (hLc : L.c = X.M.c) (hgx : C.ph g = .out) (hgh : L.ph g = .holds) (hok : ok g) (hcx : C.cx g)
    (hgv : P.Gives (X.M.env ⟨⟩)) (G : ThreadId → γ) (m : Mem) (d : Nat) {rR : Res}
    (hK : X.Clk V rR) (hF : rF.Plain) (hdis : FHeap.Disjoint rR.heap rF.heap)
    (hg : L.part g = rsum rR rF)
    (hroom : ∀ T, (∀ u, T ≤ u → C.ph (upd G t g u) = .out) → C.nreg (upd G t g) T < 65535)
    (hent : ∀ rX, U (upd G t g) rX m → C.Inv L (upd G t (C.set g .en)) m →
      U (upd G t (C.set g .en)) rX m)
    (hi : P.inv (upd G t g) m) (hc : m.current = t) :
    P.WP t (X.twait p q ns) (fun x G' m' d' => d' < d ∧ m'.current = t ∧
      (x = .ok () ∨ x = .error "Timeout") ∧ ∃ r' rL, (X.Clk V ⋆ (· = rF)) r' ∧
        P.inv (upd G' t (L.set (L.setPart g r') .holds rL)) m') G m d := by
  subst hp hq
  obtain ⟨_, _, _, r, fin, hw, hfin⟩ := X.twait_eq
  obtain ⟨finw, hfw, hfd, hft⟩ := X.fwait_timed
  obtain ⟨k, kerr, kt, hout, hkstop, hkdone, hkerr, hktd, hktt⟩ := X.outer_timed
  have hplD : ∀ {q r}, X.DlS V rF ns q r → r.Plain := fun ⟨_, _, h⟩ => Dl.plain hF h
  rw [hw, twaitOf]
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind, StateT.run_pure]
  refine WP.bind (WP.callC (WP.mono ?_ (X.fwait_wp hC hcost hLc t g hgx hgh hok hgv
    (B := fun q => TPart (X.Clk V) rF q (Array.replicate 48 .undef)) (D := X.DlS V rF ns)
    (R := X.Clk V ⋆ (· = rF)) (Ex := X.Ends) (fun _ _ => SPart.plain fun _ _ => clk_plain hF)
    (by rw [hg]; exact (X.alloc_part hF hK hdis).frame) (fun _ => X.init_part hv hF)
    (fun q bs => ?_) (fun q => (FTTriple.pre X.free_part fun _ ⟨_, _, h⟩ => Dl.bl h).frame) hfw ?_ G m d
    (fun q jr => X.outer_wp hC hcost (fun _ => hplD) hLc t g hgx hok q jr d hgv (T := True) ?_
      ⟨_, .inl ⟨rfl, rfl⟩⟩ (X.dwait_wp hC hcost hv hV hF) hout hkstop hkdone fun _ s G m d' h => ?_)
    hroom hent hi hc)))
  · rintro x G₁ m₁ d₁ ⟨hd₁, hc₁, ⟨_, hx⟩, r', rL, hr', hi'⟩
    refine WP.pure' ?_
    show P.WP t (fin (r x)) _ _ _ _
    rw [hfin]
    exact WP.pure' ⟨hd₁, hc₁, hx.imp And.right And.right, r', rL, hr', hi'⟩
  · -- the store of the deadline
    intro m r rF' hh ⟨s, hs, hb, hr⟩ hc ho
    subst hb
    exact (X.store_part.post fun _ _ h => ⟨s, hs, Dl.init hs h⟩) m r rF' hh hr hc ho
  · rintro e v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hfd
    · exact hft
  · rintro e ⟨v, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    · exact X.oagain_done
    · exact X.oagain_tdone
  · -- after `error.Timeout`
    rw [hkerr, StateT.run_bind]
    refine WP.bind (WP.mono ?_ (WP.loop _ _ (X.innerInv (fun _ => true) (X.DlS V rF ns q) P L C t g jr d)
      (fun _ => 0) (X.outerPost (fun e => ∃ v, X.Ends e v) (X.DlS V rF ns q) P L t g d)
      (X.tbody_wp hC.toFits hcost (fun _ => hplD) hLc hgx hok hcx jr d hgv) s G m d' h))
    rintro ⟨x, s'⟩ G₁ m₁ d₁ h
    obtain ⟨v, ⟨hx, -⟩ | ⟨hx, -⟩⟩ := h.2.1
    · obtain rfl : x = X.done := hx
      show P.WP t ((kt _ _ X.done).run s') _ _ _ _
      rw [hktd]; exact WP.pure' h
    · obtain rfl : x = X.tdone := hx
      show P.WP t ((kt _ _ X.tdone).run s') _ _ _ _
      rw [hktt]; exact WP.pure' h

end

/-- **`Thread.Condition` is a condition with a wait that can time out** (`CondTimedImpl`), over the
program's `CondImpl` `base` with the same mutex, in a valid environment and under the hypothesis
`ElapsedFits` on the clock of the code's timer (module doc). Its waits have no cancelation. -/
def implOf (base : CondImpl Tgt) (hc : base.c = X.M.c) (hv : env.Valid)
    (hV : ElapsedFits V X.TM.clock) :
    CondTimedImpl Tgt Io (T := BitVec 64) (fun _ => True) (fun _ => True) where
  toCondCancelImpl := base.uncanceled
  waitTimeout p _ q ns := X.twait p q ns
  timedEnv := X.M.env
  timedEnv_persistent := X.M.env_persistent
  clock _ := X.Clk V
  wait_timeout_wp_resource {γ L C P U ok} hC hcost p q hp hq hLc t g hgx hgh hok hcx _ io hgv ns _ G m d
      rR rF hK hF hdis hg hroom hent _ _ hi hcur := by
    have hself : L.setPart g (rsum rR rF) = g := by rw [← hg, L.setPart_self]
    refine WP.mono (fun x G' m' d' h => ?_)
      (X.twait_wp hC hcost hv hV hp hq (hLc.trans hc) hgx hgh hok hcx hgv G m d hK hF hdis hg
        (by simpa only [hself] using hroom G m rR hK hdis (by rwa [hself]))
        (by simpa only [hself] using hent G m rR hK hdis (by rwa [hself])) hi hcur)
    obtain ⟨h1, h2, h3, _, rL, ⟨rR', _, hd', rfl, hK', rfl⟩, hi'⟩ := h
    exact ⟨h1, h2, h3.imp id fun h => .inr ⟨h, trivial⟩, rR', rL, hK', hd', hi'⟩

end ThreadCondTimedCode

end Zig
