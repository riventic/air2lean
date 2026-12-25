import ZigLean.Sep.Std.IoCondCancel

/-!
# `Io.Condition`'s wait with a timeout (`CondTimedImpl`), once for every program

`Io.Condition.waitTimeout` of Zig 0.17.1 turns its timeout into a deadline (`Io.Timeout.toDeadline`,
which reads the clock for a duration), registers and unlocks as every wait does, and repeats the
futex wait with that deadline. The futex slot returns `ok` for a wake, a spurious return and a
timeout, so the wait decides by itself: when a wake-up leaves no signal it reads the clock, and at or
past the deadline it calls `deregister`, locks the mutex and returns `error.Timeout`.
`IoCondTimedCode Tgt O tw` is that code over the futex operations `O` and the futex wait `tw` of its
`Io`, for every value of the timeout's type `T`. It shares `deregister` (`IoCondDeregCode`), the inner
loop, the registration (`IoCondCode.coreOf`) and the pass of the outer loop (`outerOf_wp`) with the
other waits.

`IoCondTimedCode.implOf` adds the wait to a condition with a cancelable wait: the rule
`CondTimedImpl.wait_timeout_wp_resource`, from two contracts of the clock's code (`CTriple`) on the
clock's state: `toDeadline` and the comparison with the deadline. The waiter calls both on its own
part (`FLock.Fits.wp_callPart`), the first while it holds the mutex, the second while it is
registered.

The race between a timeout and a signal: a waiter that finds no signal and is past its deadline may
be the one that a signaller has just posted for. `deregister` keeps at most one signal for each
waiter left and wakes another waiter when one is left (`FCond.wp_leaveAs`), so no other waiter loses
a wake-up; with no other waiter the signal is gone, and the caller learns of it only from its
predicate.
-/

namespace Zig

open Conc Proto FAssn

/-- `Io.Condition.waitTimeout` in a program's generated code, over the futex operations `O` and the
futex wait `tw` of its `Io` (module doc). -/
structure IoCondTimedCode (Tgt : Type) {ι : Type} (O : IoFutexOps Tgt ι) {T : Type}
    (tw : T → ι → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)) extends
    IoCondDeregCode Tgt O where
  /-- `Io.Timeout.toDeadline`. -/
  toDl : T → ι → ConcM Tgt T
  /-- The check after a wake-up that left no signal: is the clock at or past the deadline? -/
  past : T → ι → ConcM Tgt Bool
  /-- The outer loop's body. -/
  outer : T → Ptr → ι → Ptr → CM Tgt σ E
  outer_eq : ∃ k : T → Ptr → ι → Ptr → E → CM Tgt σ E,
    (∀ dl p io q, outer dl p io q = IoCondCancelCode.outerOf (tw dl) ep setEp setPrev dereg M.lock
      inner iagain (k dl p io q) cdone p io q) ∧
    (∀ dl p io q, k dl p io q istop = do
      let b ← callC (past dl io)
      if b = true then do
        callC (dereg p io)
        callC (M.lock q io)
        pure (cdone "Timeout")
      else pure orep) ∧
    ∀ dl p io q, k dl p io q done = pure done
  waitTimeout : Ptr → ι → Ptr → T → ConcM Tgt (Except ErrName Unit)
  wait_eq : ∃ fin : E → ConcM Tgt (Except ErrName Unit),
    (∀ p io q to, waitTimeout p io q to = do
      let dl ← toDl to io
      IoCondCode.coreOf wa setEp dassert M.unlock (outer dl) oagain fin p io q) ∧
    fin done = pure (.ok ()) ∧ ∀ e, fin (cdone e) = pure (.error e)

/-- A generated function that starts with a call: the call, then the rest on the same locals. -/
theorem run'_callC_bind {Tgt σ α β : Type} (c : ConcM Tgt α) (f : α → CM Tgt σ β) (s : σ) :
    StateT.run' (do let a ← callC c; f a) s = (do let a ← c; StateT.run' (f a) s) := by
  simp only [StateT.run'_eq, StateT.run_bind, CNorm.run_callC, bind_assoc, pure_bind, map_bind]

theorem callC_bind {Tgt σ α β : Type} (c : ConcM Tgt α) (f : α → ConcM Tgt β) :
    (callC (c >>= f) : CM Tgt σ β) = callC c >>= fun a => callC (f a) := by
  funext s
  show (callC (c >>= f) : CM Tgt σ β).run s = (callC c >>= fun a => callC (f a)).run s
  simp only [StateT.run_bind, CNorm.run_callC, bind_assoc, pure_bind]

theorem callC_pure {Tgt σ α : Type} (a : α) : (callC (pure a) : CM Tgt σ α) = pure a := rfl

/-- A generated function that is one call. -/
theorem run'_callC {Tgt σ α : Type} (c : ConcM Tgt α) (s : σ) :
    StateT.run' (callC c : CM Tgt σ α) s = c := by
  simp only [StateT.run'_eq, CNorm.run_callC, map_bind, map_pure, bind_pure]

namespace IoCondTimedCode

open IoCondCode IoCondLoop IoCondDeregCode

variable {Tgt ι T : Type} {O : IoFutexOps Tgt ι}
  {tw : T → ι → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)} {F : IoFutexImpl Tgt}
  (X : IoCondTimedCode Tgt O tw)

section
variable {γ : Type} {L : FLock γ} {C : FCond γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-- The outer loop's invariant: `outerInv` at the caller's part with some state of the clock. -/
def tInv (P : Proto Tgt γ) (L : FLock γ) (C : FCond γ) (K : FAssn) (rF : Res) (t : ThreadId)
    (g : γ) (D : Nat) (jr : Nat) (s : X.σ) (G : ThreadId → γ) (m : Mem) (d : Nat) : Prop :=
  ∃ rR, K rR ∧ FHeap.Disjoint rR.heap rF.heap ∧
    X.outerInv P L C t (L.setPart g (rsum rR rF)) jr D s G m d

/-- The outer loop ends with `t` holding the mutex again: with a signal taken, canceled, or timed
out. -/
def tPost (F : IoFutexImpl Tgt) (P : Proto Tgt γ) (L : FLock γ) (C : FCond γ) (K : FAssn) (rF : Res)
    (E : Prop) (g : γ) (t : ThreadId) (D : Nat) (r : X.E × X.σ) (G : ThreadId → γ) (m : Mem)
    (d : Nat) : Prop :=
  d < D ∧ (r.1 = X.done ∨ (r.1 = X.cdone "Canceled" ∧ Asked F P C t) ∨
    r.1 = X.cdone "Timeout" ∧ E) ∧ m.current = t ∧
    ∃ rR rL, K rR ∧ FHeap.Disjoint rR.heap rF.heap ∧
      P.inv (upd G t (L.set (L.setPart g (rsum rR rF)) .holds rL)) m

/-- A new part of a registered waiter. -/
theorem gR_setPart (hC : L.Fits (C.prim L) P U ok) {g : γ} {i jr : Nat} {sn : Bool}
    {e : BitVec 32} (r r' : Res) :
    L.setPart (gR L C (L.setPart g r) i jr sn e) r' = gR L C (L.setPart g r') i jr sn e := by
  have h : ∀ g p r, C.set (L.setPart g r) p = L.setPart (C.set g p) r := hC.set_part
  rw [gR, gR, ← h, ← L.setPart_set, L.setPart_setPart, L.setPart_set]

/-- One pass of the outer loop. After a wake-up that left no signal the waiter, still registered,
reads the clock: before the deadline the loop repeats, else the waiter leaves (`leave_wp`). -/
theorem outer_body {expires E : Prop} {K : FAssn} {dl : T}
    {w : Io → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)} (hFc : F.CancelWaitAt expires w)
    (io : ι) (hpast : CTriple K (X.past dl io) (fun b => ⟪b = true → E⟫ ⋆ K))
    (hC' : C.Fits L P U ok) (hcost : P.cost = none)
    (hLc : L.c = X.M.c) (t : ThreadId) (g : γ) (hgx : C.ph g = .out) (hok : ok g)
    (hcx : C.cx g) (hsx : C.sx g ∨ ∀ G₁ rX m₁, U G₁ rX m₁ → (C.ph (G₁ t)).isReg = true →
      FCond.wOf (C.lastS m₁) ≤ 1)
    {rF : Res} (hplain : rF.Plain) (jr : Nat) (D : Nat) (hgv : P.Gives (X.M.env io))
    (hO : ∀ ⦃G m⦄, P.inv G m → O.AgreesAt F io m)
    (hOt : ∀ ⦃G m⦄, P.inv G m → ∀ p e n, tw dl io p e n m = w ⟨⟩ p e n m)
    (hlive : ¬ expires → ∀ G₁ m₁, (∃ i jr e, C.ph (G₁ t) = .reg i jr false e) →
      L.ph (G₁ t) = .away → P.inv G₁ m₁ → FCond.sOf (C.lastS m₁) = 0 →
      (∀ v, (C.ph (G₁ v)).sig = false) → P.Live t G₁ m₁)
    (hrdy : ∀ G₁ m₁ rR, K rR → FHeap.Disjoint rR.heap rF.heap → (C.ph (G₁ t)).isReg = true →
      L.part (G₁ t) = rsum rR rF → m₁.current = t → P.inv G₁ m₁ → F.Ready t (rsum rR rF) m₁)
    (s : X.σ) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (h : X.tInv P L C K rF t g D jr s G m d) :
    P.WP t ((X.outer dl C.S.ptr io L.ptr).run s) (fun r G' m' d' =>
      if X.oagain r.1 then X.tInv P L C K rF t g D jr r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : X.σ) => 0) s)
      else X.tPost F P L C K rF E g t D r G' m' d') G m d := by
  obtain ⟨rR, hK, hdis, h⟩ := h
  have hC := hC'.toFits
  obtain ⟨k, houter, hkstop, hkdone⟩ := X.outer_eq
  have hD := h.1
  -- the side conditions do not read the part
  have hgx' : ∀ r, C.ph (L.setPart g r) = .out := fun r => (hC.ph_part g r).trans hgx
  have hok' : ∀ r, ok (L.setPart g r) := fun r => (hC.ok_setPart g r).mpr hok
  have hcx' : ∀ r, C.cx (L.setPart g r) := fun r => (hC.role_part false g r).mpr hcx
  have hsx' : ∀ r, C.sx (L.setPart g r) ∨ ∀ G₁ rX m₁, U G₁ rX m₁ →
      (C.ph (G₁ t)).isReg = true → FCond.wOf (C.lastS m₁) ≤ 1 :=
    fun r => hsx.imp_left (hC.role_part true g r).mpr
  have hpl : ∀ rR, (L.part (L.setPart g (rsum rR rF))).Plain := fun rR => by
    rw [L.part_setPart]; exact hplain.rsum_right _
  rw [houter]
  refine X.outerOf_wp hFc hC' hcost hLc t _ (hgx' _) (hok' _) (hcx' _) (hsx' _) (hpl _) jr D io hgv
    hO hOt hlive (by rw [L.part_setPart]; exact fun G₁ m₁ => hrdy G₁ m₁ rR hK hdis)
    (hkdone _ _ _ _) s G m d (fun s' G' m' d' hd hinv => ?_)
    (fun s' G' m' d' hd hpost => ?_) (fun s' G' m' d' hd hask hc ⟨rL, hi⟩ => ?_) h
  · -- no signal: the clock
    obtain ⟨-, hc, i, hi⟩ := hinv
    rw [hkstop, StateT.run_bind]
    refine WP.bind (WP.callC (hC.wp_callPart hcost (hpast.frame (R := (· = rF))) hi hc
      (by rw [gR_lph hC]; decide)
      (by simp only [gR, hC.lpart, L.part_set, L.part_setPart]; exact ⟨rR, rF, hdis, rfl, hK, rfl⟩)
      fun b G₁ m₁ r d₁ hd₁ hq hc₁ hi₁ => ?_))
    obtain ⟨rR', rF', hdis', rfl, hb, hrF⟩ := hq
    rw [show rF' = rF from hrF] at hi₁ hdis'
    obtain ⟨hb, hK'⟩ := sep_lift.1 hb
    rw [gR_setPart hC] at hi₁
    dsimp only
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
      refine WP.pure' ?_
      simp only [X.oagain_rep, ↓reduceIte]
      exact ⟨⟨rR', hK', hdis', by omega, hc₁, i, hi₁⟩, .inl (by omega)⟩
    | true =>
      simp only [↓reduceIte]
      have hi₂ := hC.retEp gR_ph (gR_lph hC) (upd_self _ _ _) hi₁
      rw [upd_upd, FCond.afterWait, gR_set] at hi₂
      refine WP.mono ?_ (X.leave_wp hC hcost hLc t _ (hgx' _) (hok' _) (hcx' _) (hsx' _) (hpl _) io
        hgv hO (X.cdone "Timeout") s' G₁ m₁ d₁ hi₂)
      rintro _ G₂ m₂ d₂ ⟨hd₂, rfl, hc₂, rL, hi₃⟩
      simp only [X.oagain_cdone, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, .inr (.inr ⟨rfl, hb rfl⟩), hc₂, rR', rL, hK', hdis', hi₃⟩
  · obtain ⟨hd', -, hc, rL, hi⟩ := hpost
    simp only [X.oagain_done, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hd', .inl rfl, hc, rR, rL, hK, hdis, hi⟩
  · simp only [X.oagain_cdone, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by omega, .inr (.inl ⟨rfl, hask⟩), hc, rR, rL, hK, hdis, hi⟩

end

/-- **`Io.Condition` with its wait with a timeout** (`CondTimedImpl`): the condition `D` whose mutex
value and futex requests are this code's, with the wait. Its environment `Ev` makes the futex
operations and the futex wait an implementation's in every memory that knows `Ev io` (`hO`, `hOt`)
and gives the mutex's (`hM`); that implementation has a wait with every timeout at a word next to a
lock (`TimedWord`). The clock's code meets its contracts on the clock's state `clock io`: from a
timeout with `Ok`, `toDeadline` returns a deadline with `Dl to`, and the check after a wake-up says
`true` only where the timeout expired (`hdl`, `hpast`). A deadline that never ends the futex wait
comes only from a timeout that never expires (`hne`). -/
def implOf {Ok Expired expires : T → Prop} (Dl : T → T → Prop) (F : IoFutexImpl Tgt)
    (hFt : F.TimedWord T expires) (D : CondCancelImpl Tgt ι) (hc : D.c = X.M.c)
    (hP : D.Pending = F.Pending) (hR : D.Ready = F.Ready) (Ev : ι → FAssn) (hEv : ∀ io, Persistent (Ev io))
    (hO : ∀ io m, m.Knows (Ev io) → O.AgreesAt F io m)
    (hOt : ∀ io (m : Mem), m.Knows (Ev io) → ∀ dl p e n, tw dl io p e n m = hFt.wait dl ⟨⟩ p e n m)
    (hM : ∀ io (m : Mem), m.Knows (Ev io) → m.Knows (X.M.env io)) (clock : ι → FAssn)
    (hdl : ∀ io to, Ok to → CTriple (clock io) (X.toDl to io) (fun dl => ⟪Dl to dl⟫ ⋆ clock io))
    (hpast : ∀ io to dl, Dl to dl →
      CTriple (clock io) (X.past dl io) (fun b => ⟪b = true → Expired to⟫ ⋆ clock io))
    (hne : ∀ to dl, Dl to dl → Expired to → expires dl) :
    CondTimedImpl Tgt ι Ok Expired where
  toCondCancelImpl := D
  waitTimeout := X.waitTimeout
  timedEnv := Ev
  timedEnv_persistent := hEv
  clock := clock
  wait_timeout_wp_resource {γ L C P U ok} hC' hcost p q hp hq hLc t g hgx hgh hok hcx hsx io hgv to
      hto G m d rR rF hK hplain hdis hpart hroom hent hlive hrdy hi hcur := by
    subst hp hq
    rw [hR] at hrdy
    have hC := hC'.toFits
    obtain ⟨fin, hw, hfd, hfc⟩ := X.wait_eq
    rw [hw]
    -- `toDeadline`, while `t` holds the mutex
    refine WP.bind (hC.wp_callPart hcost ((hdl io to hto).frame (R := (· = rF))) hi hcur
      (by rw [hgh]; decide) (by rw [hpart]; exact ⟨rR, rF, hdis, rfl, hK, rfl⟩)
      fun dl G₁ m₁ r d₁ hd₁ hq hc₁ hi₁ => ?_)
    obtain ⟨rR₁, rF', hdis₁, rfl, hb, hrF⟩ := hq
    rw [show rF' = rF from hrF] at hi₁ hdis₁
    obtain ⟨hDl, hK₁⟩ := sep_lift.1 hb
    refine X.coreOf_wp hC' hcost (hLc.trans hc) t (L.setPart g (rsum rR₁ rF))
      ((hC.ph_part _ _).trans hgx) ((L.ph_setPart _ _).trans hgh) ((hC.ok_setPart _ _).mpr hok)
      (by rw [L.part_setPart]; exact X.M.unlock_unmetered_pre _ _ (hplain.rsum_right _).unmetered) io
      (fun _ _ h => hM io _ (hgv h)) G₁ m₁ d₁ (hroom G₁ m₁ rR₁ hK₁ hdis₁ hi₁)
      (hent G₁ m₁ rR₁ hK₁ hdis₁ hi₁)
      (I := X.tInv P L C (clock io) rF t g d₁)
      (Post := X.tPost F P L C (clock io) rF (Expired to) g t d₁)
      (fun _ _ _ _ _ h => ⟨rR₁, hK₁, hdis₁, h⟩)
      (fun jr => X.outer_body (hFt.wait_wp dl) io (hpast io to dl hDl) hC' hcost (hLc.trans hc) t g
        hgx hok hcx hsx hplain jr d₁ (fun _ _ h => hM io _ (hgv h)) (fun _ _ h => hO io _ (hgv h))
        (fun _ _ h => hOt io _ (hgv h) dl)
        (fun h => hlive fun he => h (hne _ _ hDl he)) hrdy)
      ?_ hi₁
    rintro ⟨x, s'⟩ G₂ m₂ d₂ ⟨hd₂, hx, hc₂, rR₂, rL, hK₂, hdis₂, hi₂⟩
    rw [hP]
    dsimp only at hx ⊢
    rcases hx with rfl | ⟨rfl, hask⟩ | ⟨rfl, he⟩
    · rw [hfd]
      exact WP.pure' ⟨by omega, hc₂, .inl rfl, rR₂, rL, hK₂, hdis₂, hi₂⟩
    · rw [hfc]
      exact WP.pure' ⟨by omega, hc₂, .inr (.inl ⟨rfl, hask⟩), rR₂, rL, hK₂, hdis₂, hi₂⟩
    · rw [hfc]
      exact WP.pure' ⟨by omega, hc₂, .inr (.inr ⟨rfl, he⟩), rR₂, rL, hK₂, hdis₂, hi₂⟩

end IoCondTimedCode

end Zig
