import ZigLean.Sep.Std.IoEvent
import ZigLean.Sep.Sync.EventTimed
import ZigLean.Sep.Sync.LockSteps

/-!
# `Io.Event`'s wait with a timeout (`EventTimedImpl`), once for every program

`Io.Event.waitTimeout` starts as every wait does (`cmpxchg(unset → waiting)`). Then it makes passes: a
futex wait with the timeout, an acquire load, and, when the event is still not set, the decision
whether to stop with `error.Timeout`. The futex slot returns `ok` for a wake, a spurious return and a
timeout, so the wait decides by itself. The versions differ in how:
- 0.17.1 turns the timeout into a deadline before the first pass and repeats the pass until the clock
  is at or past it (`Loops`). It gives the futex the timeout, not the deadline
  (`docs/upstream/event-wait-timeout-restart.md`);
- 0.16.0 makes one pass, and any wake-up that finds the event not set is a timeout (`Once`).

`IoEventTimedCode Tgt O tw` is that code over the futex operations `O` and the futex wait `tw` of its
`Io`, for every value of the timeout's type `T`: the entry, one pass (`pass`), and the passes that a
version makes (`rest`). `pass_wp` proves a pass, `RestOk` says what the passes give, and
`loops_ok` and `once_ok` prove it for the two versions. `Io.Event.wait`, which only a cancelation
request can end, is the same code without a decision (`noTimeout_ok`). `implOf` adds the wait to the
event.

The wait learns nothing of the event from a wake-up. When it stops with an error it goes back out of
the event's code (`FLock.Fits.leaveWait`), and a set may have come after its last load.
-/

namespace Zig

open Conc Proto FAssn

/-- `Io.Event.waitTimeout` in a program's generated code, over the futex operations `O` and the futex
wait `tw` of its `Io` (module doc). -/
structure IoEventTimedCode (Tgt : Type) {ι : Type} (O : IoFutexOps Tgt ι) {T : Type}
    (tw : T → ι → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)) extends
    IoEventCode Tgt O where
  /-- `waitTimeout`'s locals and exits: the return, the entry's end, a pass that decided to go on. -/
  τ : Type
  [tinh : Inhabited τ]
  X : Type
  xret : Except ErrName Unit → X
  xmid : X
  xrep : X
  /-- The decision after a wake-up that found the event not set: does the wait stop? -/
  past : T → ι → ConcM Tgt Bool
  /-- The generated match on the value that a pass loads. -/
  kT : T → ι → ε → CM Tgt τ X
  kT_waiting : ∀ dl io, kT dl io waiting = (do
    let b ← callC (past dl io)
    pure (if b = true then xret (.error "Timeout") else xrep)) := by intros; rfl
  kT_isSet : ∀ dl io, kT dl io isSet = pure (xret (.ok ())) := by intros; rfl
  /-- What follows the entry: the version's passes. -/
  rest : T → Ptr → ι → CM Tgt τ X
  waitTimeout : Ptr → ι → T → ConcM Tgt (Except ErrName Unit)
  timed_eq : ∃ (kP : ε → CM Tgt τ X) (kL : T → Ptr → ι → X → CM Tgt τ X)
      (fin : X → ConcM Tgt (Except ErrName Unit)),
    (∀ p io to, waitTimeout p io to = IoEventCode.waitOf unset waiting kP xmid (kL to) fin p io) ∧
    kP waiting = pure xmid ∧ kP isSet = pure (xret (.ok ())) ∧
    (∀ to p io, kL to p io xmid = rest to p io) ∧
    (∀ to p io r, kL to p io (xret r) = pure (xret r)) ∧ ∀ r, fin (xret r) = pure r

namespace IoEventTimedCode

attribute [instance] IoEventTimedCode.tinh

variable {Tgt ι T : Type} {O : IoFutexOps Tgt ι}
  {tw : T → ι → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)} {F : IoFutexImpl Tgt}
  (K : IoEventTimedCode Tgt O tw)

/-- One pass, with the timeout and what the decision reads: the futex wait at `waiting`, whose error
the wait returns, an acquire load, and the generated match on the value. -/
def pass (to dl : T) (p : Ptr) (io : ι) : CM Tgt K.τ K.X := do
  let r ← callC (tw to io p (IoFutexImpl.bits32 K.waiting))
  match r with
  | .error e => pure (K.xret (.error e))
  | .ok () => do
    let v ← atomicLoadAsC K.ε .acquire 4 p
    K.kT dl io v

/-- 0.17.1's passes: the deadline, then a loop of passes. -/
def Loops (toDl : T → ι → ConcM Tgt T) (again : K.X → Bool) : Prop :=
  (∀ to p io, K.rest to p io = do
    let dl ← callC (toDl to io)
    loop (do callMC tick; K.pass to dl p io) again) ∧
  again K.xrep = true ∧ ∀ r, again (K.xret r) = false

/-- 0.16.0's one pass, which always stops. -/
def Once : Prop :=
  (∀ to p io, K.rest to p io = K.pass to to p io) ∧ ∀ to io, K.past to io = pure true

section
variable {γ : Type} {L : FLock γ} {E : FEvent γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-- Between two passes: `t` is a waiter at `w1`, with some state of the clock in its part. -/
def tInv (P : Proto Tgt γ) (L : FLock γ) (E : FEvent γ) (C : FAssn) (rF : Res) (t : ThreadId)
    (g : γ) (D : Nat) (G : ThreadId → γ) (m : Mem) (d : Nat) : Prop :=
  d < D ∧ m.current = t ∧ ∃ rR, C rR ∧ FHeap.Disjoint rR.heap rF.heap ∧
    P.inv (upd G t (E.set (L.setPart g (rsum rR rF)) .w1)) m

/-- The wait ends with the outcome `r`, and `t` is out of the event's code (`EventTimedImpl`). -/
def tPost (F : IoFutexImpl Tgt) (P : Proto Tgt γ) (L : FLock γ) (E : FEvent γ) (C : FAssn) (rF : Res)
    (Ex : Prop) (t : ThreadId) (g : γ) (D : Nat) (r : Except ErrName Unit) (G : ThreadId → γ)
    (m : Mem) (d : Nat) : Prop :=
  d < D ∧ m.current = t ∧
    ((r = .ok () ∧ E.IsSet m ∧ E.Synced t m) ∨
      (r = .error "Canceled" ∧ ∃ G₀ m₀, P.inv G₀ m₀ ∧ E.ph (G₀ t) = .w1 ∧ F.Pending t m₀) ∨
      r = .error "Timeout" ∧ Ex) ∧
    ∃ rR, C rR ∧ FHeap.Disjoint rR.heap rF.heap ∧
      P.inv (upd G t (L.setPart g (rsum rR rF))) m

/-- **One pass**: the futex wait, an acquire load, and the decision. It goes on as a waiter, or the
wait ends. `J b` is what the decision `b` says. -/
theorem pass_wp {expires : Prop} {J : Bool → Prop} {C : FAssn} {to dl : T}
    {w : Io → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)} (hFc : F.CancelWaitAt expires w C)
    (io : ι) (hpast : CTriple C (K.past dl io) (fun b => ⟪J b⟫ ⋆ C))
    (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none) (t : ThreadId) (g : γ)
    (hgx : E.ph g = .out) (hgo : L.ph g = .out) {rF : Res} (hplain : rF.Plain) (D : Nat)
    (hOt : ∀ ⦃G m⦄, P.inv G m → ∀ p e n, tw to io p e n m = w ⟨⟩ p e n m)
    (hlive : ¬ expires → E.SleepLive L P t g)
    (hrdy : ∀ G₁ m₁ rR, C rR → FHeap.Disjoint rR.heap rF.heap → E.ph (G₁ t) = .w1 →
      L.part (G₁ t) = rsum rR rF → m₁.current = t → P.inv G₁ m₁ → F.Ready t (rsum rR rF) m₁)
    (s : K.τ) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (h : tInv P L E C rF t g D G m d) :
    P.WP t ((K.pass to dl E.W.ptr io).run s) (fun r G' m' d' =>
      (J false ∧ r.1 = K.xrep ∧ d' < d ∧ tInv P L E C rF t g D G' m' d') ∨
        ∃ x, r.1 = K.xret x ∧ tPost F P L E C rF (J true) t g D x G' m' d') G m d := by
  obtain ⟨hD, hc, rR, hC, hdis, hi⟩ := h
  -- the waiter's places do not read the part
  have hgx' : ∀ r, E.ph (L.setPart g r) = .out := fun r => (hE.ph_part g r).trans hgx
  have hgo' : ∀ r, L.ph (E.set (L.setPart g r) .w1) = .out := fun r =>
    (hE.lph _ _).trans ((L.ph_setPart _ _).trans hgo)
  have hpt : ∀ r, L.part (E.set (L.setPart g r) .w1) = r := fun r =>
    (hE.lpart _ _).trans (L.part_setPart _ _)
  have hset : ∀ r r', L.setPart (E.set (L.setPart g r) .w1) r' = E.set (L.setPart g r') .w1 :=
    fun r r' => (hE.set_part _ _ _).symm.trans (by rw [L.setPart_setPart])
  rw [pass, StateT.run_bind]
  refine WP.bind (WP.callC (FEvent.wp_waitCancel hFc hE (by rw [IoFutexImpl.bits32, K.bits1]; rfl)
    (fun _ _ h n => hOt h _ _ n) (E.ph_set _ _) (hgo' _) hc hC hdis (hpt _)
    (fun _ _ _ => F.waitPre_plain t _ (hplain.rsum_right _))
    (fun r G₁ m₁ hr hd hg₁ hc₁ hi₁ => hrdy G₁ m₁ r hr hd (by rw [hg₁, hset, E.ph_set])
      (by rw [hg₁, L.part_setPart]) hc₁ hi₁) hi
    (fun h => (hlive h).moved (.place .w1 (.part _ .refl)))
    fun d₁ hd₁ r rR G₁ m₁ hC hdis hc₁ hi₁ hr => ?_))
  rw [hset] at hi₁
  dsimp only
  rcases hr with rfl | ⟨rfl, hask⟩
  · rw [StateT.run_bind]
    refine WP.bind (K.wp_load hE (E.ph_set _ _) (hgo' _) hi₁ fun d₂ hd₂ G₂ m₂ hc₂ =>
      ⟨fun hi₂ => ?_, fun hs hy hi₂ => ?_⟩)
    · -- the event is not set: the decision, on the waiter's own part
      rw [E.set_set] at hi₂
      dsimp only
      rw [K.kT_waiting, StateT.run_bind]
      refine WP.bind (WP.callC (hE.wp_callPart hcost (hpast.frame (R := (· = rF))) hi₂ hc₂
        (by rw [hgo']; decide) (by rw [hpt]; exact ⟨rR, rF, hdis, rfl, hC, rfl⟩)
        fun b G₃ m₃ r d₃ hd₃ hq hc₃ hi₃ => ?_))
      obtain ⟨rR', rF', hdis', rfl, hb, hrF⟩ := hq
      rw [show rF' = rF from hrF] at hi₃ hdis'
      obtain ⟨hb, hC'⟩ := sep_lift.1 hb
      rw [hset] at hi₃
      dsimp only
      rw [StateT.run_pure]
      refine WP.pure' ?_
      cases b with
      | false => exact .inl ⟨hb, rfl, by omega, by omega, hc₃, rR', hC', hdis', hi₃⟩
      | true =>
        have hi₄ := hE.leaveWait (E.ph_set _ _) (hgo' _) hi₃
        rw [E.set_set, FEvent.set_of (hgx' _)] at hi₄
        exact .inr ⟨_, rfl, by omega, hc₃, .inr (.inr ⟨rfl, hb⟩), rR', hC', hdis', hi₄⟩
    · rw [E.set_set, FEvent.set_of (hgx' _)] at hi₂
      dsimp only
      rw [K.kT_isSet, StateT.run_pure]
      exact WP.pure' (.inr ⟨_, rfl, by omega, hc₂, .inl ⟨rfl, hs, hy rfl⟩, rR, hC, hdis, hi₂⟩)
  · rw [StateT.run_pure]
    have hi₂ := hE.leaveWait (E.ph_set _ _) (hgo' _) hi₁
    rw [E.set_set, FEvent.set_of (hgx' _)] at hi₂
    exact WP.pure' (.inr ⟨_, rfl, by omega, hc₁, .inr (.inl ⟨rfl, hask⟩), rR, hC, hdis, hi₂⟩)

end

/-- **The passes meet the contract**: from a waiter at `w1`, the wait ends with one of the outcomes. -/
def RestOk (F : IoFutexImpl Tgt) (Ok Fires Expired : T → Prop) (Ev clock : ι → FAssn) : Prop :=
  ∀ {γ : Type} {L : FLock γ} {E : FEvent γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}, L.Fits (E.prim L) P U ok →
    P.cost = none → ∀ (t : ThreadId) (g : γ), E.ph g = .out → L.ph g = .out → ∀ (io : ι),
    P.Gives (Ev io) → ∀ (to : T), Ok to → ∀ (rF : Res), rF.Plain →
    (¬ Fires to → E.SleepLive L P t g) →
    (∀ G₁ m₁ rR, clock io rR → FHeap.Disjoint rR.heap rF.heap → E.ph (G₁ t) = .w1 →
      L.part (G₁ t) = rsum rR rF → m₁.current = t → P.inv G₁ m₁ → F.Ready t (rsum rR rF) m₁) →
    ∀ (D : Nat) (s : K.τ) (G : ThreadId → γ) (m : Mem) (d : Nat),
    tInv P L E (clock io) rF t g D G m d →
    P.WP t ((K.rest to E.W.ptr io).run s) (fun r G' m' d' =>
      ∃ x, r.1 = K.xret x ∧ tPost F P L E (clock io) rF (Expired to) t g D x G' m' d') G m d

section
variable {K} {Ok Fires Expired : T → Prop} {Ev clock : ι → FAssn}
  (hFt : ∀ io, F.TimedWord T Fires Ok (clock io))
  (hOt : ∀ io (m : Mem), m.Knows (Ev io) → ∀ to p e n,
    tw to io p e n m = (hFt io).wait to ⟨⟩ p e n m)
include hOt

/-- 0.16.0's one pass: a wake-up that finds the event not set is a timeout, so `Expired` can say
nothing. -/
theorem once_ok (h : K.Once) (hx : ∀ to, Expired to) : K.RestOk F Ok Fires Expired Ev clock := by
  intro γ L E P U ok hE hcost t g hgx hgo io hgv to hto rF hplain hlive hrdy D s G m d hw
  rw [h.1]
  refine WP.mono ?_ (K.pass_wp (J := (· = true)) ((hFt io).wait_wp to hto) io (by
      rw [h.2]; exact CTriple.ret' _ fun _ h => sep_lift.2 ⟨rfl, h⟩) hE hcost t g hgx hgo hplain D
    (fun _ _ h => hOt io _ (hgv h) to) hlive hrdy s G m d hw)
  rintro r G' m' d' (⟨hf, -⟩ | ⟨x, hr, hd, hc, ho, hi⟩)
  · cases hf
  · exact ⟨x, hr, hd, hc, ho.imp_right (·.imp_right fun ⟨e, _⟩ => ⟨e, hx to⟩), hi⟩

/-- 0.17.1's loop of passes: `toDeadline` returns a deadline with `Dl to`, and the decision stops
only where the timeout expired. -/
theorem loops_ok {toDl : T → ι → ConcM Tgt T} {again : K.X → Bool} (h : K.Loops toDl again)
    (Dl : T → T → Prop)
    (hdl : ∀ io to, Ok to → CTriple (clock io) (toDl to io) (fun dl => ⟪Dl to dl⟫ ⋆ clock io))
    (hpast : ∀ io to dl, Dl to dl →
      CTriple (clock io) (K.past dl io) (fun b => ⟪b = true → Expired to⟫ ⋆ clock io)) :
    K.RestOk F Ok Fires Expired Ev clock := by
  intro γ L E P U ok hE hcost t g hgx hgo io hgv to hto rF hplain hlive hrdy D s G m d hw
  obtain ⟨hD, hc, rR, hC, hdis, hi⟩ := hw
  have hgo' : ∀ r, L.ph (E.set (L.setPart g r) .w1) = .out := fun r =>
    (hE.lph _ _).trans ((L.ph_setPart _ _).trans hgo)
  have hpt : ∀ r, L.part (E.set (L.setPart g r) .w1) = r := fun r =>
    (hE.lpart _ _).trans (L.part_setPart _ _)
  have hset : ∀ r r', L.setPart (E.set (L.setPart g r) .w1) r' = E.set (L.setPart g r') .w1 :=
    fun r r' => (hE.set_part _ _ _).symm.trans (by rw [L.setPart_setPart])
  obtain ⟨hrest, hrep, hret⟩ := h
  rw [hrest, StateT.run_bind]
  -- the deadline, on the waiter's own part
  refine WP.bind (WP.callC (hE.wp_callPart hcost ((hdl io to hto).frame (R := (· = rF))) hi hc
    (by rw [hgo']; decide) (by rw [hpt]; exact ⟨rR, rF, hdis, rfl, hC, rfl⟩)
    fun dl G₁ m₁ r d₁ hd₁ hq hc₁ hi₁ => ?_))
  obtain ⟨rR₁, rF', hdis₁, rfl, hb, hrF⟩ := hq
  rw [show rF' = rF from hrF, hset] at hi₁
  rw [show rF' = rF from hrF] at hdis₁
  obtain ⟨hDl, hC₁⟩ := sep_lift.1 hb
  dsimp only
  refine WP.mono ?_ (WP.loop _ _ (fun _ => tInv P L E (clock io) rF t g D) (fun _ => 0)
    (fun r G' m' d' => ∃ x, r.1 = K.xret x ∧
      tPost F P L E (clock io) rF (true = true → Expired to) t g D x G' m' d')
    (fun s G m d hw => ?_) s G₁ m₁ d₁ ⟨by omega, hc₁, rR₁, hC₁, hdis₁, hi₁⟩)
  · rintro r G' m' d' ⟨x, hr, hd, hc, ho, hi⟩
    exact ⟨x, hr, hd, hc, ho.imp_right (·.imp_right fun ⟨e, he⟩ => ⟨e, he rfl⟩), hi⟩
  -- one repeat: the loop's tick, paid from the unmetered fragment, and a pass
  obtain ⟨hD, hc, rR, hC, hdis, hi⟩ := hw
  rw [StateT.run_bind]
  refine WP.bind ?_
  show P.WP t (ConcM.liftMem Zig.tick >>= fun a => pure (a, s)) _ _ _ _
  refine WP.bind (WP.mono (fun _ G₀ m₀ d₀ ⟨hd₀, hc, hi⟩ => WP.pure' ?_)
    (WP.depth (Q := fun _ G₀ m₀ _ => m₀.current = t ∧ P.inv (upd G₀ t _) m₀)
    (hE.wp_tick_unmetered hi hc (by rw [hgo']; decide)
      (by rw [hpt]; exact (hplain.rsum_right _).unmetered) fun m₀ hc hi => ⟨hc, hi⟩)))
  refine WP.mono ?_ (K.pass_wp (J := fun b => b = true → Expired to) ((hFt io).wait_wp to hto) io
    (hpast io to dl hDl) hE hcost t g hgx hgo hplain D (fun _ _ h => hOt io _ (hgv h) to) hlive hrdy s
    G₀ m₀ d₀ ⟨by omega, hc, rR, hC, hdis, hi⟩)
  rintro ⟨x', s'⟩ G' m' d' (⟨-, hr, hd', hw⟩ | ⟨x, hr, he⟩)
  · dsimp only at hr ⊢
    rw [hr, hrep]
    exact ⟨hw, .inl (by omega)⟩
  · dsimp only at hr ⊢
    rw [hr, hret]
    exact ⟨x, rfl, he⟩

end

/-- **`Io.Event.wait`**, the wait that only a cancelation request can end, is the loop of passes with
one value for the timeout and a decision that never stops. The caller's resource `clock` is any. -/
theorem noTimeout_ok {tw : ι → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)}
    (K : IoEventTimedCode Tgt O fun _ : Unit => tw) (hFc : F.CancelWord) {Ev clock : ι → FAssn}
    (hO : ∀ io (m : Mem), m.Knows (Ev io) → ∀ p e n, tw io p e n m = F.waitCancelable ⟨⟩ p e n m)
    {again : K.X → Bool} (h : K.Loops (fun _ _ => pure ()) again)
    (hp : ∀ io, K.past () io = pure false) :
    K.RestOk F (fun _ => True) (fun _ => False) (fun _ => False) Ev clock :=
  loops_ok (fun io => ⟨fun _ => F.waitCancelable, fun _ _ => hFc.frame (clock io)⟩)
    (fun io m h _ => hO io m h) h
    (fun _ _ => True) (fun _ _ _ => CTriple.ret' _ fun _ h => sep_lift.2 ⟨trivial, h⟩)
    fun io _ _ _ => by rw [hp io]; exact CTriple.ret' _ fun _ h => sep_lift.2 ⟨Bool.false_ne_true, h⟩

/-- **`Io.Event` with its wait with a timeout** (`EventTimedImpl`): the event `D` with the wait, whose
passes meet `RestOk` (`once_ok`, `loops_ok`). Its environment `Ev` makes the futex wait an
implementation's in every memory that knows `Ev io`. -/
def implOf {Ok Fires Expired : T → Prop} (F : IoFutexImpl Tgt) (D : EventImpl Tgt ι)
    (Ev : ι → FAssn) (hEv : ∀ io, Persistent (Ev io)) (clock : ι → FAssn)
    (hrest : K.RestOk F Ok Fires Expired Ev clock) : EventTimedImpl Tgt ι Ok Fires Expired where
  toEventImpl := D
  waitTimeout := K.waitTimeout
  Pending := F.Pending
  Ready := F.Ready
  timedEnv := Ev
  timedEnv_persistent := hEv
  clock := clock
  wait_timeout_wp_resource {γ L E P U ok} hE hcost p hp t g hgx hgo hwx io hgv to hto G m d rR rF hC
      hplain hdis hpart hone hhb hlive hrdy hi := by
    subst hp
    obtain ⟨kP, kL, fin, hw, hkw, hks, hkm, hkr, hfin⟩ := K.timed_eq
    have hgr : L.setPart g (rsum rR rF) = g := by rw [← hpart, L.setPart_self]
    have hi₀ := hE.enterWait hgx hgo hwx hone hhb hi
    rw [hw, IoEventCode.waitOf, StateT.run'_eq]
    refine WP.bind (WP.map ?_)
    rw [StateT.run_bind]
    refine WP.bind (K.wp_cas hE (E.ph_set _ _) ((hE.lph _ _).trans hgo) hi₀
      fun k hk G₁ m₁ hc₁ => ?_)
    -- the entry's end: the passes, from a waiter at `w1`
    have hgo₁ : P.inv (upd G₁ t (E.set (E.set g .w0) .w1)) m₁ →
        P.WP t ((K.rest to E.W.ptr io).run default) (fun r G' m' d' => P.WP t (fin r.1)
          (fun r G' m' d' => tPost F P L E (clock io) rF (Expired to) t g d r G' m' d') G' m' d')
          G₁ m₁ k := fun hi₁ => by
      rw [E.set_set] at hi₁
      refine WP.mono ?_ (hrest hE hcost t g hgx hgo io hgv to hto rF hplain hlive hrdy d _ G₁ m₁ k
        ⟨by omega, hc₁, rR, hC, hdis, by rw [hgr]; exact hi₁⟩)
      rintro ⟨_, _⟩ G' m' d' ⟨x, rfl, he⟩
      dsimp only
      rw [hfin]
      exact WP.pure' he
    have hv (v : K.ε) : (liftM (optPayload (some v)) : CM Tgt K.τ K.ε) = pure v := rfl
    refine ⟨fun hi₁ => ?_, fun hi₁ => ?_, fun hs hy hi₁ => ?_⟩
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, pure_bind, hkm]
      exact hgo₁ hi₁
    · simp only [Option.isSome_some, ↓reduceIte, hv, StateT.run_bind,
        StateT.run_pure, pure_bind, hkw, hkm]
      exact hgo₁ hi₁
    · simp only [Option.isSome_some, ↓reduceIte, hv, StateT.run_bind,
        StateT.run_pure, pure_bind, hks, hkr]
      refine WP.pure' ?_
      dsimp only
      rw [hfin]
      rw [E.set_set, FEvent.set_of hgx] at hi₁
      exact WP.pure' ⟨by omega, hc₁, .inl ⟨rfl, hs, hy rfl⟩, rR, hC, hdis, by rw [hgr]; exact hi₁⟩

end IoEventTimedCode

end Zig
