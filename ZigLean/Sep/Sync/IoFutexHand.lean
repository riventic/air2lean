import ZigLean.Sep.Sync.SchedWait

/-!
# The hand model of `std.Io`'s futex slots as an `IoFutexImpl` (STD-05; transitional)

The rows `Io.futexWait`, `Io.futexWaitUncancelable` and `Io.futexWake` (premise STD-05,
`Air2Lean/StdModels.lean`) emit `Zig.futexWaitCancelableC`, `Zig.futexWaitC` and
`Zig.futexWakeC` (`ZigLean/Conc/Call.lean`): one scheduler wait or wake at the word's private key,
the cancelation check of `Mem.cancels` around the cancelable wait. `IoFutexImpl.hand` is that
model as an instance of the contract (`ZigLean/Sep/Sync/IoFutex.lean`): `hand.waitC`,
`hand.waitCancelableC` and `hand.wakeC` are the emitted calls (`futexWaitC_hand`,
`futexWakeC_hand`), and each rule of the contract is proved from the scheduler's wait and wake
(`Proto.Step` of `SyncOp.wait`/`.wake`), at the lock's word, at a word next to it and for a
protocol that does not read the scheduler's state. Its cancelation state is `Mem.cancels`
(`handPending`); it has no steps of its own beyond the scheduler's, so every state is ready for its
cancelable wait and its wake needs no caller part.

`Io.Threaded`'s translated slots prove the same contract (`ThreadedFutexCode.impl`,
`ZigLean/Sep/Std/ThreadedFutex.lean`). A program's code structure (`IoMutexCode`, `IoEventCode`,
`IoCondCode`) takes the hand instance until its translation has those slots; then this file, the
rows and the premise are deleted (engine ledger row `s6-futex-hand-rows`, step E3). No client
proof uses anything of this file but the instance.
-/

namespace Zig

open Conc Proto FAssn

namespace IoFutexImpl

variable {Tgt : Type}

/-- The hand model of `futexWaitUncancelable` (`Zig.futexWaitC`). -/
def handWait (_ : Io) (p : Ptr) (e : BitVec 32) : ConcM Tgt Unit :=
  discard (ConcM.sync (Tgt := Tgt) (.wait p e false))

/-- The hand model of `futexWake` (`Zig.futexWakeC`). -/
def handWake (_ : Io) (p : Ptr) (c : BitVec 32) : ConcM Tgt Unit := futexWakeAt p c

/-- The hand model of `futexWait` without a timeout (`Zig.futexWaitCancelableC`). -/
def handWaitCancelable (io : Io) (p : Ptr) (e : BitVec 32) : ConcM Tgt (Except ErrName Unit) :=
  (futexWaitCancelableC io p e : CM Tgt Unit (Except ErrName Unit)).run' ()

/-- The hand model's cancelation state: a request of the `Io` task `t` in `Mem.cancels`. -/
def handPending (t : ThreadId) (m : Mem) : Prop := t ≠ 0 ∧ m.cancels.contains t = true

variable {γ : Type} {P : Proto Tgt γ} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat}

/-- The hand wait: one stop at the scheduler's wait (as `WP.futexWaitC_charged`). -/
theorem wp_handWait_charged {io : Io} {p : Ptr} {e : BitVec 32}
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧
      P.Charged t (.wait p e false) m.threads.size G g ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      (P.strict = true → P.Live t G₁ m₁) ∧ (m₁.waiters.any (·.1 == t) = false →
        (P.strict = true → ∃ b m',
          ((Thread.futexWait p e false).run { m₁ with current := t }).run = some (.ok (b, m'))) ∧
        (∀ e₁, ((Thread.futexWait p e false).run { m₁ with current := t }).run = some (.error e₁) →
          e₁.nativeStops) ∧
        ∀ b m', ((Thread.futexWait p e false).run { m₁ with current := t }).run =
            some (.ok (b, m')) →
          if b then P.inv G₁ m' ∧ Q () G₁ { m₁ with current := t } k
          else Q () G₁ m' k)) :
    P.WP t (handWait io p e : ConcM Tgt Unit) Q G m n := by
  show P.WP t ((fun _ => ()) <$> ConcM.sync (Tgt := Tgt) (.wait p e false)) Q G m n
  refine WP.map (WP.syncC fun k hk => ?_)
  obtain ⟨g, hi, hch, hc⟩ := h k hk
  exact ⟨g, hi, hch, fun G₁ m₁ hg hi₁ _ => hc G₁ m₁ hg hi₁⟩

/-- `wp_handWait_charged` without a turn cost. -/
theorem wp_handWait {io : Io} {p : Ptr} {e : BitVec 32}
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      (P.strict = true → P.Live t G₁ m₁) ∧ (m₁.waiters.any (·.1 == t) = false →
        (P.strict = true → ∃ b m',
          ((Thread.futexWait p e false).run { m₁ with current := t }).run = some (.ok (b, m'))) ∧
        (∀ e₁, ((Thread.futexWait p e false).run { m₁ with current := t }).run = some (.error e₁) →
          e₁.nativeStops) ∧
        ∀ b m', ((Thread.futexWait p e false).run { m₁ with current := t }).run =
            some (.ok (b, m')) →
          if b then P.inv G₁ m' ∧ Q () G₁ { m₁ with current := t } k
          else Q () G₁ m' k))
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (handWait io p e : ConcM Tgt Unit) Q G m n :=
  wp_handWait_charged (Charged.free hcost h)

/-- The hand wake: one stop at the scheduler's wake at `p`'s private key (as `WP.futexWakeC`). -/
theorem wp_handWake {io : Io} {p : Ptr} {c : BitVec 32}
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop} (hu : p.isUndef = false)
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      ∀ cs m', ((Thread.futexWakePtr p c.toNat cs).run { m₁ with current := t }).run =
        some (.ok ((), m')) → Q () G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (handWake io p c : ConcM Tgt Unit) Q G m n := by
  rw [handWake, futexWakeAt, hu]
  show P.WP t ((fun _ => ()) <$> ConcM.sync (Tgt := Tgt) (.wake p c.toNat)) Q G m n
  refine WP.map (WP.sync (fun k hk => ?_) hcost)
  obtain ⟨g, hi, hc⟩ := h k hk
  exact ⟨g, hi, fun G₁ m₁ hg hi₁ _ => hc G₁ m₁ hg hi₁⟩

/-- A step of the thread model whose run is known and keeps the threads. -/
private theorem wp_callMC_run {σ α : Type} {x : MemM α} {s : σ} {a₀ : α} {m' : Mem}
    {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (hx : (x.run m).run = some (.ok (a₀, m'))) (hth : m'.threads = m.threads)
    (h : Q (a₀, s) G m' n) : P.WP t ((callMC x : CM Tgt σ α).run s) Q G m n :=
  WP.callMC (fun e he => by rw [hx] at he; cases he) (fun a m'' hr => by
    rw [hx] at hr
    simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨by rw [hth], h⟩) (fun hn => by rw [hx] at hn; cases hn)

end IoFutexImpl

namespace FLock

open IoFutexImpl

variable {Tgt : Type} {γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}
  {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ}

/-- The hand wait at the lock's word for `c` by thread `t` at `spin`: it goes to `wait` (no
memory step, `Fits.toWait`), stops at the scheduler's wait and goes on at `spin`. The stop is
covered, and so is the thread's next one at `spin` (`Covered.of_wait`). -/
theorem wp_handWaitLock_covered {B : Nat} (hP : L.Fits K P U ok) (hC : P.cost = none ∨ L.Counts P B)
    (hc1 : L.c ≠ 1) {io : Io} {e : BitVec 32}
    (he : e = BitVec.ofNat 32 L.c) (hg : L.ph g = .spin) (hok : ok g) (hi : P.inv (upd G t g) m)
    (hch : P.Covered t m.threads.size G (L.set g .wait rnil))
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → P.Covered t m'.threads.size G₁ g →
      P.inv (upd G₁ t g) m' → Q () G₁ m' d) :
    P.WP t (handWait io L.ptr e : ConcM Tgt Unit) Q G m n := by
  subst he
  have hgw : L.ph (L.set g .wait rnil) = .wait := L.ph_set _ _ _
  have hokw : ok (L.set g .wait rnil) := (hP.ok_set _ _ _).mpr hok
  have hgs : L.set (L.set g .wait rnil) .spin rnil = g := by
    rw [L.set_set, ← hg, ← hP.held (by rw [hg]; decide) hi, L.set_self]
  refine wp_handWait_charged fun k hk => ⟨L.set g .wait rnil, hP.toWait hok hg hi,
    hch.charged fun cr hcr => (hC.resolve_left fun hn => nomatch hn.symm.trans hcr).stopOk_wait hP
      hc1 hgw, fun G₁ m₁ hg₁ hi₁ => ?_⟩
  obtain ⟨rX, hiL, hU⟩ := (hP.inv _ _).mp hi₁
  have hph : L.pl G₁ t = .wait := by show L.ph (G₁ t) = _; rw [hg₁, hgw]
  have hok₁ : ok (G₁ t) := by rw [hg₁]; exact hokw
  have hng : L.ph (G₁ t) ≠ .gone := by rw [hg₁, hgw]; decide
  have := hiL.w.hasWord (u := t) (by rw [hph]; rfl)
  have hnext : P.Covered t m₁.threads.size G₁ g :=
    .of_wait hP.fin (hC.imp_right fun hC => ⟨hC, (hiL.ht hng).1, by
      rw [hg₁, L.part_set]; exact Nat.le_refl _⟩) (hC.imp_right fun hC => hC.size _ _ hi₁) hph hg
  have hwo := hiL.w.wait_ok (e := BitVec.ofNat 32 L.c) (sh := false) hc1 (hiL.ht hng).1 hng
  refine ⟨fun _ => hP.live hiL hU (by rw [hg₁]; exact hgw), fun hq => ⟨fun _ => hwo,
    fun _ he => Zig.Conc.Proto.noErr_of_ok hwo he, fun b m' hw => ?_⟩⟩
  obtain ⟨hst, hb⟩ := hiL.w.wait hc1 hph hq hw
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
    have := hP.stepAt hg₁ hokw (LPh.next_of_eq hgw rfl) (fun h => nomatch hgw.symm.trans h)
      (by rw [hgw]; decide) (by decide) hiL hU hst hb.2
    rw [hgs] at this
    exact h k (by omega) G₁ m' hb.1 (hst.threads ▸ hnext) this
  · simp only [↓reduceIte] at hb ⊢
    obtain ⟨hst', hcu', hl'⟩ := hiL.w.spurious hph hq
    have := hP.stepAt hg₁ hokw (LPh.next_of_eq hgw rfl) (fun h => nomatch hgw.symm.trans h)
      (by rw [hgw]; decide) (by decide) hiL hU hst' hl'
    rw [hgs] at this
    exact ⟨hP.stay hiL hU hok₁ hng (by rw [hg₁, hgw]; decide) (by rw [hg₁, hgw]; decide)
        (by rw [hg₁, hgw]; nofun) hst (hiL.lstay hst hb),
      h k (by omega) G₁ _ hcu' hnext this⟩

/-- `wp_handWaitLock_covered` without a turn cost. -/
theorem wp_handWaitLock (hP : L.Fits K P U ok) (hc1 : L.c ≠ 1) {io : Io} {e : BitVec 32}
    (he : e = BitVec.ofNat 32 L.c) (hg : L.ph g = .spin) (hok : ok g) (hi : P.inv (upd G t g) m)
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t g) m' → Q () G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (handWait io L.ptr e : ConcM Tgt Unit) Q G m n :=
  wp_handWaitLock_covered (B := 0) hP (.inl hcost) hc1 he hg hok hi (.of_none hcost)
    fun d hd G₁ m' hc _ => h d hd G₁ m' hc

variable {A : γ → Prop} {W : Word 32 4}

/-- The hand wait at a word next to the lock (`Fits.wordWaitStepTo` at its one stop): it goes on
at `g` with the primitive's place `p`. -/
theorem wp_handWaitWord (hP : L.Fits K P U ok) (hW : W.InRest U A) (hap : W.ApartL L.toLockWord)
    (p : K.Ph) {io : Io} {e : BitVec 32} (hg : L.ph g = .out) (hi : P.inv (upd G t g) m)
    (hUa : ∀ G₁ rX m₁, U (upd G₁ t g) rX m₁ → L.WInv (L.pl (upd G₁ t g)) m₁ →
      U (upd G₁ t (L.set g .away rnil)) rX m₁)
    (hlive : ∀ G₁ m₁, G₁ t = L.set g .away rnil → P.inv G₁ m₁ → P.Live t G₁ m₁)
    (hUs : ∀ G₁ rY m₁ M, G₁ t = L.set g .away rnil → U G₁ (rsum (W.cellsR m₁) rY) m₁ →
      L.WInv (L.pl G₁) m₁ → (∀ l, W.In l → rY.heap l = none) → m₁.woken.contains t = false →
      m₁.waiters.any (·.1 == t) = false →
      W.Ok { m₁ with current := t } (fun u => A (G₁ u)) → t < m₁.clocks.size →
      M = ({ m₁ with current := t } : Mem).futexCompare W.b W.o →
      (M.atomics = m₁.atomics ∧ M.seen = m₁.seen ∧ M.nextMsg = m₁.nextMsg) →
      W.hist M = W.hist m₁ → W.Ok M (fun u => A (G₁ u)) → M.blocks = m₁.blocks → W.Holds m₁ e →
      U G₁ (rsum (W.cellsR m₁) rY) { M with waiters := M.waiters.push (t, W.key m₁) })
    (hUo : ∀ G₁ rY m₁ M, G₁ t = L.set g .away rnil → U G₁ (rsum (W.cellsR m₁) rY) m₁ →
      L.WInv (L.pl G₁) m₁ → (∀ l, W.In l → rY.heap l = none) → m₁.waiters.any (·.1 == t) = false →
      (M.atomics = m₁.atomics ∧ M.seen = m₁.seen ∧ M.nextMsg = m₁.nextMsg) →
      (M = { m₁ with current := t, woken := m₁.woken.erase t } ∨ M = { m₁ with current := t } ∨
        (W.Ok { m₁ with current := t } (fun u => A (G₁ u)) ∧ t < m₁.clocks.size ∧
          M = ({ m₁ with current := t } : Mem).futexCompare W.b W.o ∧
          W.hist M = W.hist m₁ ∧ W.Ok M (fun u => A (G₁ u)) ∧ M.blocks = m₁.blocks)) →
      U (upd G₁ t (K.pl.set g p)) (rsum (W.cellsR m₁) rY) M)
    (hlva : A (L.set g .away rnil))
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (K.pl.set g p)) m' →
      Q () G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (handWait io W.ptr e : ConcM Tgt Unit) Q G m n :=
  wp_handWait fun k hk =>
    ⟨L.set g .away rnil, hP.goAway hg hi (hUa G · m), fun G₁ m₁ hg₁ hi₁ =>
      hP.wordWaitStepTo hW hap p hg (hP.heldOut hg hi) hlive hUs hUo
        (K' := fun _ G' m' => Q () G' m' k) (fun G₂ m' hc hi' => h k (by omega) G₂ m' hc hi')
        hg₁ hi₁ hlva⟩

/-- The hand wake at a word next to the lock: the scheduler's wake of `c` waiters at the word's
key (`Word.Ok.keyAt`), which is at least `min c k` of the `k` there. -/
theorem wp_handWakeWord (hP : L.Fits K P U ok) (hW : W.InRest U A) (hap : W.ApartL L.toLockWord)
    {io : Io} {c : BitVec 32} (hi : P.inv (upd G t g) m)
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ G₁ rX m₁ (j : Nat) cs m', G₁ t = g → U G₁ rX m₁ → L.WInv (L.pl G₁) m₁ →
      Min.min c.toNat (Thread.waitersAt m₁.waiters (W.key m₁)) ≤ j →
      ((Thread.futexWake (W.key m₁) j cs).run { m₁ with current := t }).run =
        some (.ok ((), m')) → L.Inv G₁ rX m' → Q () G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (handWake io W.ptr c : ConcM Tgt Unit) Q G m n := by
  refine wp_handWake rfl fun k hk => ⟨g, hi, fun G₁ m₁ hg₁ hi₁ cs m' hw => ?_⟩
  obtain ⟨rX, hiL, hU⟩ := (hP.inv _ _).mp hi₁
  have hWo := (hW _ _ _ hU).1
  have hL := hiL.wakeOff hWo hap hw
  rw [Thread.futexWakePtr_eq (m := { m₁ with current := t }) hWo.keyAt] at hw
  exact h k (by omega) G₁ rX m₁ c.toNat cs m' hg₁ hU hiL.w (Nat.min_le_left _ _) hw hL

end FLock

namespace IoFutexImpl

variable {Tgt γ : Type} {P : Proto Tgt γ} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat}
  {g : γ}

/-- The hand wait for `waitSched_wp`'s protocols. -/
theorem wp_handWaitSched {io : Io} {p : Ptr} {e : BitVec 32} (hns : P.strict = false)
    (hi : P.inv (upd G t g) m)
    (hkeep : ∀ G₁ m₁ m₂, G₁ t = g → P.inv G₁ m₁ → m₁.SchedOnly m₂ → P.inv G₁ m₂)
    (hbytes : ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      ∃ v : BitVec 32, ∀ b, p.block = some b → curBytes m₁ b p.off.toNat 4 = Enc.encode v)
    (hread : ∀ G₁ m₁ m₂ bid blk o, G₁ t = g → P.inv G₁ m₁ → m₁.current = t →
      m₁.access p 4 4 = pure (bid, blk, o) →
      ((recordAccess bid o 4 .atomicRead).run m₁).run = some (.ok ((), m₂)) → P.inv G₁ m₂)
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d ≤ n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t g) m' → Q () G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (handWait io p e : ConcM Tgt Unit) Q G m n :=
  wp_handWait fun k hk => ⟨g, hi, fun G₁ m₁ hg₁ hi₁ =>
    stepSched hns hkeep hbytes hread (K := fun _ G' m' => Q () G' m' k)
      (fun G₂ m' hg₂ hc hi' => h k (by omega) G₂ m' hc (by rw [← hg₂, upd_same]; exact hi'))
      hg₁ hi₁⟩

/-- `Thread.cancelPending`'s `true` at `m` is a pending request of the current thread. -/
theorem pending_of (hc : m.current = t)
    (h : (m.current != 0 && m.cancels.contains m.current) = true) : handPending t m := by
  rw [hc] at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact h

/-- The hand model's late cancelation check (`lateCancelC`) at a state of the invariant, which
survives a stop of `t` (`hcur`) and the delivery of its request (`hreq`): it returns `ok`, or
`error.Canceled` with the request pending there. -/
theorem wp_handLateCancel (hc : m.current = t) (hi : P.inv (upd G t g) m)
    (hcur : ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → P.inv G₁ { m₁ with current := t })
    (hreq : ∀ G₁ m₁ cs, G₁ t = g → m₁.current = t → P.inv G₁ m₁ →
      P.inv G₁ { m₁.leaveSc true with cancels := cs })
    {Q : Except ErrName Unit × Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d ≤ n → ∀ r G₁ m', m'.current = t → P.inv (upd G₁ t g) m' →
      (r = .ok () ∨ r = .error "Canceled" ∧ ∃ G₀ m₀, P.inv (upd G₀ t g) m₀ ∧ handPending t m₀) →
      Q (r, ()) G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((lateCancelC : CM Tgt Unit _).run ()) Q G m n := by
  unfold lateCancelC
  simp only [StateT.run_bind]
  refine WP.bind (wp_callMC_run (x := Thread.cancelPending) rfl rfl ?_)
  dsimp only
  split
  · rename_i hpend
    have hpd : handPending t m := pending_of hc hpend
    simp only [StateT.run_bind]
    refine WP.bind (WP.pickC fun k hk => ⟨g, hi, fun G₂ m₂ hg₂ hi₂ c _ => ?_⟩)
    have hi₂' : P.inv (upd G₂ t g) { m₂ with current := t } := by
      rw [← hg₂, upd_same]; exact hcur _ _ hg₂ hi₂
    dsimp only
    split
    · simp only [StateT.run_bind]
      refine WP.bind (wp_callMC_run (x := Thread.takeCancel) rfl rfl ?_)
      exact WP.pure' (h k (by omega) _ G₂ _ rfl (hreq _ _ _ (upd_self _ _ _) rfl hi₂')
        (.inr ⟨rfl, G, m, hi, hpd⟩))
    · exact WP.pure' (h k (by omega) _ G₂ _ rfl hi₂' (.inl rfl))
  · exact WP.pure' (h n (Nat.le_refl _) _ G m hc hi (.inl rfl))

/-- The hand cancelable wait for `waitCancelableSched_wp`'s protocols: a request pending at the
call is delivered at once; else the scheduler's wait (`stepSched`), then the late check. -/
theorem wp_handWaitCancelableSched {io : Io} {p : Ptr} {e : BitVec 32} (hns : P.strict = false)
    (hc : m.current = t) (hi : P.inv (upd G t g) m)
    (hkeep : ∀ G₁ m₁ m₂, G₁ t = g → P.inv G₁ m₁ → m₁.SchedOnly m₂ → P.inv G₁ m₂)
    (hbytes : ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      ∃ v : BitVec 32, ∀ b, p.block = some b → curBytes m₁ b p.off.toNat 4 = Enc.encode v)
    (hread : ∀ G₁ m₁ m₂ bid blk o, G₁ t = g → P.inv G₁ m₁ → m₁.current = t →
      m₁.access p 4 4 = pure (bid, blk, o) →
      ((recordAccess bid o 4 .atomicRead).run m₁).run = some (.ok ((), m₂)) → P.inv G₁ m₂)
    {Q : Except ErrName Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d ≤ n → ∀ r G₁ m', m'.current = t → P.inv (upd G₁ t g) m' →
      (r = .ok () ∨ r = .error "Canceled" ∧ ∃ G₀ m₀, P.inv (upd G₀ t g) m₀ ∧ handPending t m₀) →
      Q r G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (handWaitCancelable io p e : ConcM Tgt (Except ErrName Unit)) Q G m n := by
  show P.WP t ((·.1) <$> (futexWaitCancelableC io p e : CM Tgt Unit _).run ()) Q G m n
  refine WP.map ?_
  unfold futexWaitCancelableC
  simp only [StateT.run_bind]
  refine WP.bind (wp_callMC_run (x := Thread.cancelPending) rfl rfl ?_)
  dsimp only
  split
  · rename_i hpend
    simp only [StateT.run_bind]
    refine WP.bind (wp_callMC_run (x := Thread.takeCancel) rfl rfl ?_)
    exact WP.pure' (h n (Nat.le_refl _) _ G _ hc
      (hkeep _ m _ (upd_self _ _ _) hi ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩)
      (.inr ⟨rfl, G, m, hi, pending_of hc hpend⟩))
  · simp only [StateT.run_bind]
    refine WP.bind (WP.futexWaitC fun k hk => ⟨g, hi, fun G₁ m₁ hg₁ hi₁ =>
      stepSched hns hkeep hbytes hread
        (K := fun _ G' m' => P.WP t ((lateCancelC : CM Tgt Unit _).run ()) _ G' m' k)
        (fun G₂ m' hg₂ hc' hi' => wp_handLateCancel hc' (by rw [← hg₂, upd_same]; exact hi')
          (fun _ _ hg₁ hi₁ => hkeep _ _ _ hg₁ hi₁ (schedOnly_current _ _))
          (fun _ _ _ hg₁ _ hi₁ =>
            hkeep _ _ _ hg₁ hi₁ ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩)
          (fun d hd => h d (by omega)) hcost) hg₁ hi₁⟩)

/-- **The hand model is an `IoFutexImpl`** (STD-05; transitional, module doc). -/
def hand : IoFutexImpl Tgt where
  wait := handWait
  waitCancelable := handWaitCancelable
  wake := handWake
  Pending := handPending
  Ready _ _ _ := True
  waitPre := anyPart
  waitPre_plain _ _ _ := trivial
  wakePre := anyPart
  wakePre_unmetered _ _ _ := trivial
  waitLock_wp _ hP hcost hc1 he _ hg hok _ hi h := FLock.wp_handWaitLock hP hc1 he hg hok hi h hcost
  wakeLock_wp _ hP hcost hc _ hg hok _ hi h := FLock.wp_syncWakeOn hP hc hg hok hi h hcost
  waitWord_wp := @fun _ L _ _ _ _ _ _ _ _ _ _ _ g _ _ p hP hW hap hcost hg _ _ hi _ _ _ hUa hlive
      hUs hUo _ hlva h => by
    have hUa := hUa (L.part g)
    have hlive := hlive (L.part g)
    have hUs := hUs (L.part g)
    have hUo := hUo (L.part g)
    have hlva := hlva (L.part g)
    rw [L.setPart_self] at hUa hlive hUs hUo hlva
    exact FLock.wp_handWaitWord hP hW hap p hg hi hUa hlive hUs hUo hlva h hcost
  wakeWord_wp _ hP hW hap hcost _ _ _ _ hi h := FLock.wp_handWakeWord hP hW hap hi
    (fun d hd G₁ rX m₁ j cs m' hg hU hw hj => h d hd G₁ rX m₁ j cs m' hg hU hw (by omega)) hcost
  waitSched_wp := @fun _ _ _ r₀ _ _ _ _ _ _ _ _ hcost hns _ _ hi _ hkeep hbytes hread _ h =>
    wp_handWaitSched hns hi (hkeep r₀) (hbytes r₀) (hread r₀) h hcost
  waitCancelableSched_wp := @fun _ _ _ r₀ _ _ _ _ _ _ _ _ hcost hns hc _ _ hi _ hkeep hbytes hread _
      h =>
    wp_handWaitCancelableSched hns hc hi (hkeep r₀) (hbytes r₀) (hread r₀) h hcost

/-- **The hand model's wait and wake at the lock's word cost one stop each** (`LockTurns`). -/
theorem hand_lockTurns : (hand : IoFutexImpl Tgt).LockTurns where
  waitLock_wp io hP hC hc1 he _ hg hok _ hi hch h :=
    FLock.wp_handWaitLock_covered (io := io) hP (.inr hC) hc1 he hg hok hi hch h
  wakeLock_wp _ hP _ hc _ hg hok _ hi hch h :=
    FLock.wp_syncWakeOn_covered hP hc hg hok hi hch fun d hd G₁ m' hc' hg₁ =>
      h d hd G₁ m' hc' (by rw [hg₁]; exact Nat.le_refl _)

/-- **The hand model's cancelable wait at a word next to a lock** (`CancelWord`): a request pending
at the call is delivered at once, at `g`, and `t` goes on at `p` (`hret`); else the scheduler's wait
(`Fits.wordWaitStepTo`), then the late check at `p`. -/
theorem hand_cancelWord : (hand : IoFutexImpl Tgt).CancelWord where
  wait_wp := @fun γ L K P U ok A W e t G m n g rR rF Q io p hP hW hap hcost hg hc hC hdis hpart _ _
      hi hreq hret _ hUa hlive hUs hUo _ _ _ hlva h => by
    -- the wait has no block of its own: the thread stays at its part
    have h := fun d hd a G₁ m' hc' hi' (ha : a = .ok () ∧ d < n ∨ a = .error "Canceled" ∧
        ∃ g₀ G₀ m₀, (g₀ = L.setPart g (L.part g) ∨ g₀ = K.pl.set (L.setPart g (L.part g)) p) ∧
          P.inv (upd G₀ t g₀) m₀ ∧ hand.Pending t m₀) => h d hd a rR G₁ m' hC hdis hc' hi'
      (ha.imp_right fun ⟨he, g₀, G₀, m₀, hg₀, hp⟩ => ⟨he, L.part g, g₀, G₀, m₀, hg₀, hp⟩)
    simp only [← hpart, L.setPart_self] at h
    have hreq := hreq (L.part g)
    have hret := hret (L.part g)
    have hUa := hUa (L.part g)
    have hlive := hlive not_false (L.part g)
    have hUs := hUs (L.part g)
    have hUo := hUo (L.part g)
    have hlva := hlva (L.part g)
    rw [L.setPart_self] at hreq hret hUa hlive hUs hUo hlva
    show P.WP t ((·.1) <$> (futexWaitCancelableC io W.ptr e : CM Tgt Unit _).run ()) Q G m n
    refine WP.map ?_
    unfold futexWaitCancelableC
    simp only [StateT.run_bind]
    refine WP.bind (wp_callMC_run (x := Thread.cancelPending) rfl rfl ?_)
    dsimp only
    split
    · rename_i hpend
      simp only [StateT.run_bind]
      refine WP.bind (wp_callMC_run (x := Thread.takeCancel) rfl rfl ?_)
      have hi' := hret _ _ (upd_self G t g) (by exact hc)
        (hreq _ m true m.os (m.cancels.erase m.current) (.inl (upd_self _ _ _)) hc hi rfl)
      rw [upd_upd] at hi'
      exact WP.pure' (h n (Nat.le_refl _) _ G _ hc hi'
        (.inr ⟨rfl, g, G, m, .inl rfl, hi, pending_of hc hpend⟩))
    · simp only [StateT.run_bind]
      have hgp : L.ph (K.pl.set g p) = .out := (hP.lph _ _).trans hg
      refine WP.bind (WP.futexWaitC fun k hk =>
        ⟨L.set g .away rnil, hP.goAway hg hi (hUa G · m), fun G₁ m₁ hg₁ hi₁ =>
          hP.wordWaitStepTo hW hap p hg (hP.heldOut hg hi) hlive hUs hUo
            (K' := fun _ G' m' => P.WP t ((lateCancelC : CM Tgt Unit _).run ()) _ G' m' k)
            (fun G₂ m' hc' hi' => wp_handLateCancel hc' hi'
              (fun _ _ hg₁ hi₁ => hP.inv_cur t hi₁ (by rw [hg₁, hgp]; decide))
              (fun _ m₁ cs hg₁ hc₁ hi₁ => hreq _ m₁ true m₁.os cs (.inr hg₁) hc₁ hi₁ rfl)
              (fun d hd r G₁ m'' hc'' hi'' hr => h d (by omega) r G₁ m'' hc'' hi''
                (hr.imp (⟨·, by omega⟩) fun ⟨e, G₀, m₀, h₀, hp⟩ =>
                  ⟨e, _, G₀, m₀, .inr rfl, h₀, hp⟩)) hcost)
            hg₁ hi₁ hlva⟩)

/-- The emitted `Zig.futexWaitC` is the hand instance's wait. -/
@[simp] theorem futexWaitC_hand {σ α : Type} {w : Nat} [Packed α w] (io : Io) (p : Ptr) (e : α) :
    (futexWaitC io p e : CM Tgt σ Unit) = (hand : IoFutexImpl Tgt).waitC io p e := rfl

/-- The emitted `Zig.futexWakeC` is the hand instance's wake. -/
@[simp] theorem futexWakeC_hand {σ : Type} (io : Io) (p : Ptr) (c : BitVec 32) :
    (futexWakeC io p c : CM Tgt σ Unit) = (hand : IoFutexImpl Tgt).wakeC io p c := rfl

end IoFutexImpl

end Zig
