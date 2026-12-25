import ZigLean.Sep.Sync.IoFutex
import ZigLean.Sep.Sync.WordNewest

/-!
# A futex slot with a timeout over the OS wait (`IoFutexImpl.CancelWaitAt`)

`Io.futexWait` with a timeout is a wait that can end by itself: `IoFutexImpl.CancelWaitAt` with
`expires`, which `IoFutexImpl.TimedWord` asks for every value of the timeout. This file proves that
the OS wait with a timeout (`Os.futexWait` with `timed`, premise OSF-01) meets it, for every
`IoFutexImpl` and every protocol: at any turn the sleeper can go on, off the futex queue and with a
wake or an interrupt that it has. So the contract's two facts for a wait that expires are what a real
sleeper needs: its sleep in the turn of its own compare (`hsleep`), and its end (`hend`).

The slot returns `ok` for each result of the OS wait, as `Io.Threaded.futexWait` of 0.17.1 does: a
wake, a spurious return, an interrupt, a word that changed and the timeout look the same. It delivers
no cancelation request.

`FLock.Fits.wp_wordOsWaitTimed` is the rule under it, for a caller that sees the result of the OS wait:
`Thread.Futex.timedWait` of 0.14.1 and 0.15.2 returns `error.Timeout` for `timedOut`.
-/

namespace Zig

open Conc Proto

/-- The kernel's compare that reads `v` leaves `v` in the word. -/
theorem Conc.Word.Ok.futexWord_holds {W : Word 32 4} {A : ThreadId → Prop} {m m' : Mem}
    {v : BitVec 32} (hw : W.Ok m A) (ht : m.current < m.threads.size)
    (hcs : m.clocks.size = m.threads.size) (hA : A m.current)
    (h : ((Os.futexWord W.ptr).run m).run = some (.ok (v, m'))) : W.Holds m' v ∧ W.Ok m' A := by
  obtain ⟨M, b, blk, o, hld, -, rfl⟩ := Os.futexWord_ok h
  obtain ⟨v₀, hv₀⟩ := hw.val
  obtain ⟨M', hr, hM, hh, -⟩ := hw.load_newest (ord := .relaxed) ht hcs hv₀ hA
  rw [show ((atomicLoadAt (n := 32) 0 .relaxed 4 W.ptr).run m).run = some (.ok (v, M)) from hld] at hr
  cases hr
  exact ⟨hh, hM.kernelCompare.1⟩

namespace FLock

variable {Tgt : Type} {γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {A : γ → Prop} {W : Word 32 4}
  {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ}

/-- **A waiter with a timeout joins the futex queue at the word** in the turn of its compare: from
`g` at `out` it goes `away`, whatever wake it has. -/
theorem Fits.wordTimedSleep (hP : L.Fits K P U ok) (hW : W.InRest U A)
    (hap : W.ApartL L.toLockWord) {e : BitVec 32} (hg : L.ph g = .out) (hc : m.current = t)
    (hi : P.inv (upd G t g) m)
    (hsleep : ∀ G₁ rY m₁, G₁ t = g → m₁.current = t → U G₁ (rsum (W.cellsR m₁) rY) m₁ →
      L.WInv (L.pl G₁) m₁ → (∀ l, W.In l → rY.heap l = none) → m₁.waiters.any (·.1 == t) = false →
      W.Ok m₁ (fun u => A (G₁ u)) → W.Holds m₁ e →
      U (upd G₁ t (L.set g .away rnil)) (rsum (W.cellsR m₁) rY)
        { m₁ with waiters := m₁.waiters.push (t, W.key m₁) })
    (hv : W.Holds m e) :
    m.keyAt W.ptr false = some (W.key m) ∧
      P.inv (upd G t (L.set g .away rnil)) { m with waiters := m.waiters.push (m.current, W.key m) } := by
  obtain ⟨rX, hiL, hU⟩ := (hP.inv _ _).mp hi
  obtain ⟨hw, rY, rfl, hY⟩ := hW _ _ _ hU
  have hph : ∀ p, p ≠ .out → L.ph (upd G t g t) ≠ p := fun p h => by rw [upd_self, hg]; exact h.symm
  have hq : m.waiters.any (·.1 == t) = false :=
    hiL.w.notQ (t := t) (hph _ (by decide)) (hph _ (by decide)) (hph _ (by decide))
  have hU' := hsleep _ _ _ (upd_self G t g) hc hU hiL.w hY hq hw hv
  rw [upd_upd] at hU'
  have hiA := awayInv hg hiL
  have hL := hiA.requeue m.current (m.waiters.push (t, W.key m)) m.woken
    (hiA.w.push (hiL.key_ne hw hap) fun _ => .inl (by
      show L.ph (upd G t (L.set g .away rnil) t) = .away
      rw [upd_self, L.ph_set]))
    (fun _ => rfl) (fun _ => rfl) (fun _ => Iff.rfl) (fun _ h => h) (fun _ => Iff.rfl)
  have he : m.waiters.push (m.current, W.key m) = m.waiters.push (t, W.key m) := by rw [hc]
  exact ⟨hw.keyAt, by rw [he]; exact (hP.inv _ _).mpr ⟨_, hL, hU'⟩⟩

/-- **A waiter with a timeout leaves its futex wait** (`Os.timedResume`), at any turn: from `away` it
goes on at `g` with the primitive's place `p`, off the futex queue and with its wake taken. -/
theorem Fits.wordTimedEnd (hP : L.Fits K P U ok) (hW : W.InRest U A) (p : K.Ph)
    (hg : L.ph g = .out) (hheld : L.held g = rnil)
    (hend : ∀ G₁ rY m₁, G₁ t = L.set g .away rnil → U G₁ (rsum (W.cellsR m₁) rY) m₁ →
      L.WInv (L.pl G₁) m₁ → (∀ l, W.In l → rY.heap l = none) →
      U (upd G₁ t (K.pl.set g p)) (rsum (W.cellsR m₁) rY)
        { m₁ with
          current := t, waiters := m₁.waiters.filter (·.1 != t), woken := m₁.woken.erase t })
    (hg' : G t = L.set g .away rnil) (hi : P.inv G m) :
    P.inv (upd G t (K.pl.set g p))
      { m with current := t, waiters := m.waiters.filter (·.1 != t), woken := m.woken.erase t } := by
  obtain ⟨rX, hiL, hU⟩ := (hP.inv _ _).mp hi
  obtain ⟨-, rY, rfl, hY⟩ := hW _ _ _ hU
  have hph : L.ph (G t) = .away := by rw [hg', L.ph_set]
  have hL := hiL.requeue t (m.waiters.filter (·.1 != t)) (m.woken.erase t)
    (hiL.w.dequeue fun w hw => (Array.mem_filter.mp hw).1)
    (fun _ => rfl) (fun _ => rfl) (fun _ => Iff.rfl) (fun _ h => h) (fun _ => Iff.rfl)
  have hs := hL.spuriousOff hph (Bool.eq_false_iff.mpr fun h => by
    obtain ⟨w, hw, hwt⟩ := Array.any_eq_true'.mp h
    have := (Array.mem_filter.mp hw).2
    simp only [bne_iff_ne] at this
    exact this (by simpa using hwt))
  rw [hg', L.set_set, ← hg, ← hheld, L.set_self] at hs
  exact (hP.inv _ _).mpr ⟨_, hP.relabelK p hs, hend _ _ _ hg' hU hiL.w hY⟩

/-- **The timed OS futex wait at the word** (`Os.futexWait` with `timed`, OSF-01; the bits `e`) by
thread `t` out of the lock's code (`g`, at `out`), the current thread: `wp_wordOsWaitTo` for a wait
that can end by itself. It goes on at `g` with the primitive's place `p` and any result, also
`timedOut`. The sleeper can go on at any turn, so the client owes no liveness. It shows the sleep in
the turn of its own compare (`hsleep`, with whatever wake it has) and its end (`hend`). -/
theorem Fits.wp_wordOsWaitTimed (hP : L.Fits K P U ok) (hW : W.InRest U A)
    (hap : W.ApartL L.toLockWord) (p : K.Ph) {e : BitVec 32} (hg : L.ph g = .out)
    (hc : m.current = t) (hi : P.inv (upd G t g) m)
    (hos : ∀ G₁ m₁ (b : Bool) (o : OsState), (G₁ t = g ∨ G₁ t = K.pl.set g p) → m₁.current = t →
      P.inv G₁ m₁ → o.clockReads = m₁.os.clockReads → P.inv G₁ { m₁.leaveSc b with os := o })
    (hret : ∀ G₁ m₁, G₁ t = g → m₁.current = t → P.inv G₁ m₁ →
      P.inv (upd G₁ t (K.pl.set g p)) m₁)
    (hrd : ∀ G₁ rY m₁ m', G₁ t = g → m₁.current = t → U G₁ (rsum (W.cellsR m₁) rY) m₁ →
      L.WInv (L.pl G₁) m₁ → (∀ l, W.In l → rY.heap l = none) → W.hist m' = W.hist m₁ →
      W.Ok m' (fun u => A (G₁ u)) → W.Ok m₁ (fun u => A (G₁ u)) → t < m₁.clocks.size →
      W.Run m₁ m' →
      (∀ hF, (∀ x, W.o ≤ x → x < W.o + 4 → hF (W.b, x) = none) → FStepIn hF m₁ m') →
      (W.Fresh m₁ → W.Fresh m' ∧ ∀ u, W.ownPos m₁ u ≤ W.ownPos m' u) →
      L.Inv G₁ (rsum (W.cellsR m') rY) m' → P.inv G₁ m')
    (hsleep : ∀ G₁ rY m₁, G₁ t = g → m₁.current = t → U G₁ (rsum (W.cellsR m₁) rY) m₁ →
      L.WInv (L.pl G₁) m₁ → (∀ l, W.In l → rY.heap l = none) → m₁.waiters.any (·.1 == t) = false →
      W.Ok m₁ (fun u => A (G₁ u)) → W.Holds m₁ e →
      U (upd G₁ t (L.set g .away rnil)) (rsum (W.cellsR m₁) rY)
        { m₁ with waiters := m₁.waiters.push (t, W.key m₁) })
    (hend : ∀ G₁ rY m₁, G₁ t = L.set g .away rnil → U G₁ (rsum (W.cellsR m₁) rY) m₁ →
      L.WInv (L.pl G₁) m₁ → (∀ l, W.In l → rY.heap l = none) →
      U (upd G₁ t (K.pl.set g p)) (rsum (W.cellsR m₁) rY)
        { m₁ with
          current := t, waiters := m₁.waiters.filter (·.1 != t), woken := m₁.woken.erase t })
    {Q : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ r G₁ m', m'.current = t → P.inv (upd G₁ t (K.pl.set g p)) m' →
      Q r G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption)
    (hlv : A g := by trivial) :
    P.WP t (Os.futexWait W.ptr e true : ConcM Tgt Os.WaitResult) Q G m n := by
  have hheld := hP.heldOut hg hi
  refine WP.osFutexWaitTimed (fun b₀ m₀ h₀ k hk => ⟨g, ?_, fun G₁ m₁ hg₁ hi₁ ht => ?_⟩) hcost
  · obtain ⟨b, o, rfl, hclock⟩ := Os.takeInterrupt_os h₀
    exact hos _ m b o (.inl (upd_self _ _ _)) hc hi hclock
  obtain ⟨herr, hnone, hcmp⟩ := hP.wordOsCompare hW hap hg₁ hi₁ ht hrd hcost hlv
  refine ⟨herr, hnone, fun v m₂ hr => ?_⟩
  obtain ⟨hsz, hc₂, hi₂⟩ := hcmp v m₂ hr
  have hr₂ : P.inv (upd G₁ t (K.pl.set g p)) m₂ := by
    have := hret _ _ (upd_self _ _ _) hc₂ hi₂; rwa [upd_upd] at this
  have hk₂ : ∀ r : Os.WaitResult, Q r G₁ m₂ k := fun r => h k (by omega) r G₁ m₂ hc₂ hr₂
  refine ⟨hsz, fun _ => hk₂ .mismatch, fun hv => ⟨hk₂ .interrupted, hk₂ .timedOut, ?_⟩⟩
  -- the word holds `e` in the turn of the compare
  obtain ⟨rY, -, -, -, hw, hcs⟩ := hP.stopW hW hi₁ ht
  have hh := (hw.futexWord_holds (by exact ht) hcs (by show A (G₁ t); rw [hg₁]; exact hlv) hr).1
  obtain ⟨hkey, hiS⟩ := hP.wordTimedSleep hW hap hg hc₂ hi₂ hsleep (hv ▸ hh)
  refine ⟨_, hkey, fun k' hk' => ⟨_, hiS, fun G₂ m₃ hg₂ hi₃ _ r m₄ h₄ => ?_⟩⟩
  obtain ⟨b, o, rfl, hclock⟩ := Os.timedResume_ok h₄
  have hiE := hP.wordTimedEnd hW p hg hheld hend hg₂ hi₃
  exact h k' (by omega) r G₂ _ rfl (hos _ _ _ _ (.inr (upd_self _ _ _)) rfl hiE hclock)

end FLock

namespace IoFutexImpl

variable {Tgt : Type}

/-- `futexWait` with a timeout as the OS wait with a timeout: `ok` for each of its results. -/
def osWaitTimed (_ : Io) (p : Ptr) (e : BitVec 32) : ConcM Tgt (Except ErrName Unit) :=
  (fun _ => .ok ()) <$> Os.futexWait p e true

/-- **The OS wait with a timeout meets the contract of a wait that can end by itself**, for every
`IoFutexImpl` (module doc). -/
theorem osWaitTimed_waitAt (F : IoFutexImpl Tgt) : F.CancelWaitAt True osWaitTimed where
  wait_wp := @fun γ L K P U ok A W e t G m n g rR rF Q io p hP hW hap hcost hg hc hC hdis hpart _ _
      hi hreq hret hrd _ _ _ _ hsleep hend hlv _ h => by
    -- the wait has no block of its own: the thread stays at its part
    have h := fun d hd a G₁ m' => h d hd a rR G₁ m' hC hdis
    rw [← hpart, L.setPart_self] at h
    have hreq := hreq (L.part g)
    have hret := hret (L.part g)
    have hrd := hrd (L.part g)
    have hsleep := hsleep trivial (L.part g)
    have hend := hend trivial (L.part g)
    have hlv := hlv (L.part g)
    rw [L.setPart_self] at hreq hret hrd hsleep hend hlv
    -- an interrupt's delivery is a case of a request's
    exact WP.map (hP.wp_wordOsWaitTimed hW hap p hg hc hi
      (fun G₁ m₁ b o hg₁ hc₁ hi₁ ho => hreq G₁ m₁ b o m₁.cancels hg₁ hc₁ hi₁ ho) hret hrd
      hsleep hend (fun d hd _ G₁ m' hc' hi' => h d (by omega) _ G₁ m' hc' hi' (.inl ⟨rfl, hd⟩))
      hcost hlv)

end IoFutexImpl

end Zig
