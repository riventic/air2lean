import ZigLean.Sep.Sync.Event

/-!
# An event with a wait that can time out (`EventTimedImpl`)

The waiter's futex wait at the event's word that a cancelation request or a timeout can end
(`IoFutexImpl.CancelWaitAt`), as a step of a waiter at `w1` (`FEvent.wp_waitCancel`), and the
contract of an event with such a wait: `EventImpl` with `waitTimeout`.

A wait that ends without the event set goes back out of the event's code with no write
(`FLock.Fits.leaveWait`): the word stays `waiting`, so a later set makes at most one futex wake too
many, and a later wait of the round starts from there.
-/

namespace Zig

open Conc Proto

namespace FEvent

variable {Tgt γ : Type} {L : FLock γ} {E : FEvent γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {t : ThreadId} {G : ThreadId → γ}
  {m : Mem} {n : Nat} {g : γ}

/-- The delivery of an interrupt or of a cancelation request to the current waiter `t`, out of the
lock's code, keeps the protocol's invariant (`Fits.wRequest`). -/
theorem waitRequest (hE : L.Fits (E.prim L) P U ok) (hgo : L.ph g = .out) (G₁ : ThreadId → γ)
    (m₁ : Mem) (b : Bool) (o : OsState) (cs : Array ThreadId) (hg₁ : G₁ t = g)
    (hc : m₁.current = t) (hi : P.inv G₁ m₁) (hclock : o.clockReads = m₁.os.clockReads) :
    P.inv G₁ { m₁.leaveSc b with os := o, cancels := cs } :=
  hE.wRequest rfl (show L.ph (G₁ t) = .out by rw [hg₁]; exact hgo) hc hi b o cs hclock fun hI =>
    hI.frame (t := t) (m' := { m₁.leaveSc b with os := o, cancels := cs })
      (fun _ _ => rfl) rfl rfl rfl rfl (fun _ => VClock.le_refl _) (Nat.le_refl _) id id hI.fresh
      rfl rfl

/-- **The waiter's cancelable futex wait** at the word with the value `waiting` (`std.Io`'s
`futexWait`, `IoFutexImpl.CancelWaitAt`), at `w1`, as `wp_wait`: it goes on at `w1` with `ok`, or with
`error.Canceled` when a cancelation request of `t` was pending while it was a waiter. Where the wait
can end by itself (`expires`: a timeout), `ok` does not say why it ended, and the client owes no
liveness. The wait uses the piece `C` of the thread's part and gives it back changed. The thread's
part with every such piece is ready for the wait (`F.waitPre`, `F.Ready`). The operation `cw` is `w`
in every memory of the protocol. -/
theorem wp_waitCancel {F : IoFutexImpl Tgt} {expires : Prop} {C : FAssn}
    {w : Io → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)} (hF : F.CancelWaitAt expires w C)
    {cw : ConcM Tgt (Except ErrName Unit)} (hE : L.Fits (E.prim L) P U ok) {e : BitVec 32}
    (he : e = 1) (hO : ∀ ⦃G m⦄, P.inv G m → ∀ n, cw n m = w ⟨⟩ E.W.ptr e n m)
    (hg : E.ph g = .w1) (hgo : L.ph g = .out) (hc : m.current = t) {rR rF : Res} (hC : C rR)
    (hdis : FHeap.Disjoint rR.heap rF.heap) (hpart : L.part g = rsum rR rF)
    (hpre : ∀ r, C r → FHeap.Disjoint r.heap rF.heap → F.waitPre t (rsum r rF))
    (hrdy : ∀ r G₁ m₁, C r → FHeap.Disjoint r.heap rF.heap → G₁ t = L.setPart g (rsum r rF) →
      m₁.current = t → P.inv G₁ m₁ → F.Ready t (rsum r rF) m₁) (hi : P.inv (upd G t g) m)
    (hlive : ¬ expires → E.SleepLive L P t g)
    {Q : Except ErrName Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d ≤ n → ∀ r r' G₁ m', C r' → FHeap.Disjoint r'.heap rF.heap → m'.current = t →
      P.inv (upd G₁ t (L.setPart g (rsum r' rF))) m' →
      (r = .ok () ∨ r = .error "Canceled" ∧ ∃ G₀ m₀, P.inv G₀ m₀ ∧ E.ph (G₀ t) = .w1 ∧
        F.Pending t m₀) → Q r G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t cw Q G m n := by
  -- the facts hold at every part of the thread, where it stands at the same places
  have hgr : ∀ r, E.ph (L.setPart g r) = .w1 := fun r => (hE.ph_part _ _).trans hg
  have hgor : ∀ r, L.ph (L.setPart g r) = .out := fun r => (L.ph_setPart _ _).trans hgo
  have hlv : ∀ r, E.Live (L.setPart g r) := fun r =>
    hE.live_part.mpr (hE.liveWaiter hi (.inr hg))
  have hh : ∀ r, L.held (L.setPart g r) = rnil := fun r =>
    (L.held_setPart _ _).trans (hE.heldOut hgo hi)
  have hsr : ∀ r, (E.prim L).pl.set (L.setPart g r) ((E.prim L).pl.ph g) = L.setPart g r :=
    fun r => by rw [← hE.ph_part g r, (E.prim L).pl.set_self]
  have := hF.wait_wp ⟨⟩ ((E.prim L).pl.ph g) hE (hE.wRest rfl) (hE.wAp rfl) hcost hgo hc
    hC hdis hpart hpre hrdy hi
    (fun r G₁ m₁ b o cs hg₁ => waitRequest hE (hgor r) G₁ m₁ b o cs
      (by rwa [hsr, or_self] at hg₁))
    (fun r G₁ m₁ hg₁ _ hi₁ => by rw [hsr, ← hg₁, upd_same]; exact hi₁)
    (fun r => waitRead hE (hgr r) (hgor r) (hlv r)) (fun r => waitAway hE (hgr r) (hgor r))
    (fun he r => waitLive hE (hgr r) ((hlive he).moved (.part r .refl)))
    (fun r => waitSleep hE he (hgr r))
    (fun r => by rw [hsr]; exact waitBack hE (hgr r) (hgor r) (hh r))
    (fun _ r => waitSleepTimed hE he (hgr r) (hgor r))
    (fun _ r => by rw [hsr]; exact waitEndTimed hE (hgr r) (hgor r) (hh r))
    hlv (fun r => hE.live_l.mpr (hlv r)) (Q := Q) (n := n)
    fun d hd r r' G₁ m' hC' hd' hc' hi' hr => h d hd r r' G₁ m' hC' hd' hc' (by rwa [hsr] at hi') <|
      hr.imp And.left fun ⟨he, r₀, g₀, G₀, m₀, hg₀, hi₀, hp⟩ => ⟨he, _, m₀, hi₀, by
        rw [hsr, or_self] at hg₀
        rw [upd_self, hg₀]; exact hgr _, hp⟩
  unfold Proto.WP at this ⊢
  rwa [hO hi]

end FEvent

/-- **An event with a wait that can time out** (`EventImpl` with one operation more; std's
`Io.Event` of 0.16.0 and 0.17.1). `T` is the type of the timeouts. `Ok to` says that the wait's
arithmetic with `to` does not overflow, and `Expired to` what the implementation knows when it
reports a timeout; both are parameters, so a client's statement names them.

`waitTimeout` is called as `wait` is, by the only waiter, and has three outcomes. In every one the
caller is out of the event's code again:
- `ok`: the event is set, and the caller is synchronized with a set, as after `wait`;
- `error.Canceled`: a cancelation request of the caller was pending while it was a waiter;
- `error.Timeout`: `Expired to`.

A caller must not read more into an error: **it does not say that the event is not set**. A set can
come after the wait's last look at the word, and before its return. Nothing says when, or whether, a
timeout comes.

- The wait may read a clock. The clock's own state (`clock io`) is a piece of the caller's part, next
  to a rest `rF` with the plain mode; the wait returns that piece, changed. So only the thread that has
  the clock's state can wait with a timeout, unless that state is empty or shared knowledge.
- The sleep is no deadlock when the timeout can end it (`Ends to`), so the client owes the liveness
  argument only for a timeout that never does. `Ends` is not `Expired`: 0.16.0 reports a timeout
  after every wake-up that finds the event not set, also with no timeout at all.
- The implementation may read state of its own to find the requests. The client shows that this state is
  as the wait needs it (`Ready`, `IoFutexImpl.Ready`) while it is a waiter with a part of the wait. -/
structure EventTimedImpl (Tgt : Type) (ι : Type := Io) {T : Type} (Ok Ends Expired : T → Prop)
    extends EventImpl Tgt ι where
  waitTimeout : Ptr → ι → T → ConcM Tgt (Except ErrName Unit)
  /-- A cancelation request of the thread is pending; `False` for a wait that is no cancelation
  point. -/
  Pending : ThreadId → Mem → Prop
  /-- The implementation's state for a cancelable futex wait of the thread `t` with the part `r` is as
  the wait needs it. -/
  Ready : ThreadId → Res → Mem → Prop
  /-- What the memory must hold for `waitTimeout` to run with an `Io` value. -/
  timedEnv : ι → FAssn := fun _ => FAssn.emp
  timedEnv_persistent : ∀ io, Persistent (timedEnv io) := by intro _; exact Persistent.emp
  /-- The state of the clock that the wait reads. -/
  clock : ι → FAssn
  wait_timeout_wp_resource : ∀ {γ : Type} {L : FLock γ} {E : FEvent γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}, L.Fits (E.prim L) P U ok →
    P.cost = none → ∀ {p : Ptr}, p = E.W.ptr → ∀ (t : ThreadId) (g : γ), E.ph g = .out →
    L.ph g = .out → E.wx g → ∀ (io : ι), P.Gives (timedEnv io) → ∀ (to : T), Ok to →
    ∀ (G : ThreadId → γ) (m : Mem) (d : Nat) (rR rF : Res),
    clock io rR → rF.Plain → FHeap.Disjoint rR.heap rF.heap → L.part g = rsum rR rF →
    (∀ u, u ≠ t → ¬ (E.ph (G u)).Waiting) →
    (∀ j < (E.W.hist m).size, FEvent.Cur (E.W.hist m) j →
      (E.W.hist m)[j]!.Val (1 : BitVec 32) → VClock.le (E.W.hist m)[j]!.clock (m.clocks[t]!) = true) →
    (¬ Ends to → E.SleepLive L P t g) →
    (∀ G₁ m₁ rR', clock io rR' → FHeap.Disjoint rR'.heap rF.heap → E.ph (G₁ t) = .w1 →
      L.part (G₁ t) = rsum rR' rF → m₁.current = t → P.inv G₁ m₁ → Ready t (rsum rR' rF) m₁) →
    P.inv (upd G t g) m →
    P.WP t (waitTimeout p io to) (fun r G' m' d' => d' < d ∧ m'.current = t ∧
      ((r = .ok () ∧ E.IsSet m' ∧ E.Synced t m') ∨
        (r = .error "Canceled" ∧ ∃ G₀ m₀, P.inv G₀ m₀ ∧ E.ph (G₀ t) = .w1 ∧ Pending t m₀) ∨
        r = .error "Timeout" ∧ Expired to) ∧
      ∃ rR', clock io rR' ∧ FHeap.Disjoint rR'.heap rF.heap ∧
        P.inv (upd G' t (L.setPart g (rsum rR' rF))) m') G m d

end Zig
