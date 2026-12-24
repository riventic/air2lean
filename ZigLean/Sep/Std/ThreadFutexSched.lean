import ZigLean.Sep.Std.ThreadFutex
import ZigLean.Sep.Sync.SchedWait

/-!
# std's macOS futex wait at a protocol that does not read the scheduler's state

`DarwinWaitCode.sched_wp` is `IoFutexImpl.waitSched_wp` for std's macOS code, with one more fact
from the client (`FutexCompare`): at every state where the thread may wait, the word is live and
writable, and the client's invariant survives the kernel's compare (`Os.futexWord`), which is an
atomic load and not only a recorded read. The rule of the contract does not ask for it, and
without it the translated wait refutes the rule (`tests/roadmap/io-threaded`, `Sched.no_impl`).

The Linux code has no such rule yet: it frees its `timespec` block after the sleep, and a protocol
of this family has no part where the thread could keep the block (`Linux.no_impl` there).
-/

namespace Zig

open Conc Proto

/-- The kernel's compare changes no thread and not who runs. -/
theorem Os.futexWord_threads {p : Ptr} {m m' : Mem} {v : BitVec 32}
    (h : ((Os.futexWord p).run m).run = some (.ok (v, m'))) :
    m'.threads = m.threads ∧ m'.current = m.current := by
  obtain ⟨M, b, blk, o, hl, -, rfl⟩ := Os.futexWord_ok h
  obtain ⟨b', blk', o', li, m₁, pos, -, -, hx, -, -, rfl⟩ := atomicLoadAt_ok hl
  obtain ⟨a, s, k, rfl⟩ := locIdx_updates hx
  unfold loadM
  split <;> exact ⟨rfl, rfl⟩

variable {Tgt γ : Type} {P : Proto Tgt γ} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat}
  {g : γ}

/-- **What a client knows of the kernel's compare of its word `p`** while thread `t` is at `g`:
the word is live and writable, an error of the compare is one at which the native program stops
(no racing atomic access of another size), and the invariant survives the compare. -/
structure FutexCompare (P : Proto Tgt γ) (t : ThreadId) (g : γ) (p : Ptr) : Prop where
  word : ∀ G m, G t = g → P.inv G m → m.wordAt p = true
  err : ∀ G m e, G t = g → P.inv G m → m.current = t →
    ((Os.futexWord p).run m).run = some (.error e) → e.nativeStops
  keep : ∀ G m v m', G t = g → P.inv G m → m.current = t →
    ((Os.futexWord p).run m).run = some (.ok (v, m')) → P.inv G m'

/-- **std's untimed futex wait on macOS** for the protocols of `IoFutexImpl.waitSched_wp`, from
their premises and `FutexCompare`: it goes on with the thread's ghost value. -/
theorem DarwinWaitCode.sched_wp (C : DarwinWaitCode Tgt) {p : Ptr} {e : BitVec 32}
    (hcost : P.cost = none) (hns : P.strict = false) (hcur : m.current = t)
    (hi : P.inv (upd G t g) m)
    (hkeep : ∀ G₁ m₁ m₂, G₁ t = g → P.inv G₁ m₁ → m₁.SchedOnly m₂ → P.inv G₁ m₂)
    (hbytes : ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      ∃ v : BitVec 32, ∀ b, p.block = some b → curBytes m₁ b p.off.toNat 4 = Enc.encode v)
    (hread : ∀ G₁ m₁ m₂ bid blk o, G₁ t = g → P.inv G₁ m₁ → m₁.current = t →
      m₁.access p 4 4 = pure (bid, blk, o) →
      ((recordAccess bid o 4 .atomicRead).run m₁).run = some (.ok ((), m₂)) → P.inv G₁ m₂)
    (hcmp : FutexCompare P t g p) {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d ≤ n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t g) m' → Q () G₁ m' d) :
    P.WP t (C.wait p e) Q G m n := by
  have hcurT : ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → P.inv G₁ { m₁ with current := t } :=
    fun _ _ hg hi => hkeep _ _ _ hg hi (IoFutexImpl.schedOnly_current _ _)
  have hos : ∀ G₁ m₁ (b : Bool) (o : OsState), G₁ t = g → P.inv G₁ m₁ →
      o.clockReads = m₁.os.clockReads → P.inv G₁ { m₁.leaveSc b with os := o } :=
    fun _ _ _ _ hg hi ho => hkeep _ _ _ hg hi
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, Mem.env_eq_iff.mpr ⟨rfl, rfl, ho⟩⟩⟩
  have hback : ∀ {G₁ : ThreadId → γ} {m₁ : Mem}, G₁ t = g → P.inv G₁ m₁ → P.inv (upd G₁ t g) m₁ :=
    fun hg hi => by rw [← hg, upd_same]; exact hi
  refine C.wait_wp
    (fun G' m' n' => n' ≤ n ∧ m'.current = t ∧ P.inv (upd G' t g) m')
    (fun G' m' n' => n' ≤ n ∧ m'.current = t ∧ P.inv (upd G' t g) m')
    (fun _ G' m' n' => n' ≤ n ∧ m'.current = t ∧ P.inv (upd G' t g) m')
    ?_ ?_ ?_ ⟨Nat.le_refl n, hcur, hi⟩ fun G' m' n' ⟨hn, hc, hi'⟩ => h n' hn G' m' hc hi'
  · exact fun ⟨_, _, hi'⟩ => hcmp.word _ _ (upd_self _ _ _) hi'
  · rintro G' m' n' Q' ⟨hn, hc, hi'⟩ hk
    refine WP.osFutexWait (fun b₀ m₀ h₀ k hk' => ⟨g, ?_, fun G₁ m₁ hg₁ hi₁ _ => ?_⟩) hcost
    · obtain ⟨b, o, rfl, ho⟩ := Os.takeInterrupt_os h₀
      exact hos _ _ _ _ (upd_self _ _ _) hi' ho
    have hi₀ := hcurT G₁ m₁ hg₁ hi₁
    refine ⟨fun er he => .inl ⟨hns, hcmp.err _ _ _ hg₁ hi₀ rfl he⟩, fun _ => .inl hns,
      fun v m₂ hr => ?_⟩
    obtain ⟨hth, hc₂⟩ := Os.futexWord_threads hr
    have hc₂ : m₂.current = t := hc₂
    have hi₂ := hcmp.keep _ _ _ _ hg₁ hi₀ rfl hr
    refine ⟨by rw [hth], fun _ => hk _ _ _ _ (by decide) ⟨by omega, hc₂, hback hg₁ hi₂⟩,
      fun _ => ⟨hk _ _ _ _ (by decide) ⟨by omega, hc₂, hback hg₁ hi₂⟩,
        fun k' hk'' => ⟨g, hback hg₁ hi₂, fun G₂ m₃ hg₂ hi₃ _ => ?_⟩⟩⟩
    refine IoFutexImpl.stepSched hns hkeep hbytes hread
      (K := fun _ G₄ m₄ => Q' (if m₄.os.interrupts.contains m₄.current then .interrupted
        else .woken) G₄ (if m₄.os.interrupts.contains m₄.current then
          { m₄.leaveSc true with
            os := { m₄.os with interrupts := m₄.os.interrupts.erase m₄.current } } else m₄) k')
      (fun G₄ m₄ hg₄ hc₄ hi₄ => ?_) hg₂ hi₃
    split
    · exact hk _ _ _ _ (by decide) ⟨by omega, hc₄, hback hg₄ (hos _ _ _ _ hg₄ hi₄ rfl)⟩
    · exact hk _ _ _ _ (by decide) ⟨by omega, hc₄, hback hg₄ hi₄⟩
  · rintro w G' m' n' Q' ⟨hn, hc, hi'⟩ hk
    exact WP.ulockResult (fun _ k hk' => ⟨g, hi', fun G₁ m₁ hg₁ hi₁ _ s hs =>
        hk s G₁ _ k hs ⟨by omega, rfl, hback hg₁ (hcurT _ _ hg₁ hi₁)⟩⟩)
      (fun _ s hs => hk s G' m' n' hs ⟨hn, hc, hi'⟩) hcost

end Zig
