import ZigLean.Sep.Std.ThreadFutexPart
import ZigLean.Sep.Sync.SchedWait

/-!
# std's futex wait at a protocol that does not read the scheduler's state

`FutexWaitCode.sched_wp` is `IoFutexImpl.waitSched_wp` for std's Linux and macOS code. The waiting
states are a family `put r` over the thread's part `r`, and the client's invariant survives the
thread's own steps on that part: the Linux code pushes its `timespec` block on the part, sleeps
with it there, and frees it, which gives the part back exactly. The macOS code owns no block and
stays at one member of the family.

The client also gives what it knows of the kernel's compare (`FutexCompare`): the word is live and
writable, and the invariant survives the compare (`Os.futexWord`), which is an atomic load and not
only a recorded read. Without it the translated wait is not safe (`tests/roadmap/io-threaded`,
`Sched.wait_not_safe`).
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

/-- **The untimed OS wait of a thread at `g`** for the protocols of `IoFutexImpl.waitSched_wp`, from
their premises and `FutexCompare`: it goes on with the thread's ghost value, on either OS. -/
theorem FutexCompare.wp_osWait {p : Ptr} {e : BitVec 32}
    (hcost : P.cost = none) (hns : P.strict = false)
    (hi : P.inv (upd G t g) m)
    (hkeep : ∀ G₁ m₁ m₂, G₁ t = g → P.inv G₁ m₁ → m₁.SchedOnly m₂ → P.inv G₁ m₂)
    (hbytes : ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      ∃ v : BitVec 32, ∀ b, p.block = some b → curBytes m₁ b p.off.toNat 4 = Enc.encode v)
    (hread : ∀ G₁ m₁ m₂ bid blk o, G₁ t = g → P.inv G₁ m₁ → m₁.current = t →
      m₁.access p 4 4 = pure (bid, blk, o) →
      ((recordAccess bid o 4 .atomicRead).run m₁).run = some (.ok ((), m₂)) → P.inv G₁ m₂)
    (hcmp : FutexCompare P t g p) {Q : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d ≤ n → ∀ w G₁ m', w ≠ .timedOut → m'.current = t → P.inv (upd G₁ t g) m' →
      Q w G₁ m' d) :
    P.WP t (Os.futexWait p e false : ConcM Tgt Os.WaitResult) Q G m n := by
  have hos : ∀ G₁ m₁ (b : Bool) (o : OsState), G₁ t = g → P.inv G₁ m₁ →
      o.clockReads = m₁.os.clockReads → P.inv G₁ { m₁.leaveSc b with os := o } :=
    fun _ _ _ _ hg hi ho => hkeep _ _ _ hg hi
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, Mem.env_eq_iff.mpr ⟨rfl, rfl, ho, fun _ => rfl⟩⟩⟩
  have hback : ∀ {G₁ : ThreadId → γ} {m₁ : Mem}, G₁ t = g → P.inv G₁ m₁ → P.inv (upd G₁ t g) m₁ :=
    fun hg hi => by rw [← hg, upd_same]; exact hi
  refine WP.osFutexWait (fun b₀ m₀ h₀ k hk' => ⟨g, ?_, fun G₁ m₁ hg₁ hi₁ _ => ?_⟩) hcost
  · obtain ⟨b, o, rfl, ho⟩ := Os.takeInterrupt_os h₀
    exact hos _ _ _ _ (upd_self _ _ _) hi ho
  have hi₀ : P.inv G₁ { m₁ with current := t } :=
    hkeep _ _ _ hg₁ hi₁ (IoFutexImpl.schedOnly_current _ _)
  refine ⟨fun er he => .inl ⟨hns, hcmp.err _ _ _ hg₁ hi₀ rfl he⟩, fun _ => .inl hns,
    fun v m₂ hr => ?_⟩
  obtain ⟨hth, hc₂⟩ := Os.futexWord_threads hr
  have hc₂ : m₂.current = t := hc₂
  have hi₂ := hcmp.keep _ _ _ _ hg₁ hi₀ rfl hr
  refine ⟨by rw [hth], fun _ => h _ (by omega) _ _ _ (by decide) hc₂ (hback hg₁ hi₂),
    fun _ => ⟨h _ (by omega) _ _ _ (by decide) hc₂ (hback hg₁ hi₂),
      fun k' hk'' => ⟨g, hback hg₁ hi₂, fun G₂ m₃ hg₂ hi₃ _ => ?_⟩⟩⟩
  refine IoFutexImpl.stepSched hns hkeep hbytes hread
    (K := fun _ G₄ m₄ => Q (if m₄.os.interrupts.contains m₄.current then .interrupted
      else .woken) G₄ (if m₄.os.interrupts.contains m₄.current then
        { m₄.leaveSc true with
          os := { m₄.os with interrupts := m₄.os.interrupts.erase m₄.current } } else m₄) k')
    (fun G₄ m₄ hg₄ hc₄ hi₄ => ?_) hg₂ hi₃
  split
  · exact h _ (by omega) _ _ _ (by decide) hc₄ (hback hg₄ (hos _ _ _ _ hg₄ hi₄ rfl))
  · exact h _ (by omega) _ _ _ (by decide) hc₄ (hback hg₄ hi₄)

/-- The return code of a macOS wait, one more stop of the oracle, for a protocol that keeps its
invariant over the scheduler's steps at `g`. -/
theorem wp_ulockSched (hcost : P.cost = none)
    (hkeep : ∀ G₁ m₁ m₂, G₁ t = g → P.inv G₁ m₁ → m₁.SchedOnly m₂ → P.inv G₁ m₂)
    {w : Os.WaitResult} {d : Nat} {Q : BitVec 32 → (ThreadId → γ) → Mem → Nat → Prop} (hd : d ≤ n)
    (hc : m.current = t) (hi : P.inv (upd G t g) m)
    (hk : ∀ d', d' ≤ n → ∀ s G₂ m₂, Os.Darwin.WaitCode w s → m₂.current = t →
      P.inv (upd G₂ t g) m₂ → Q s G₂ m₂ d') :
    P.WP t (Os.Darwin.ulockResult w : ConcM Tgt (BitVec 32)) Q G m d :=
  WP.ulockResult (fun _ k hk' => ⟨g, hi, fun G₁ m₁ hg₁ hi₁ _ s hs => hk k (by omega) s G₁ _ hs rfl (by
      rw [← hg₁, upd_same]
      exact hkeep _ _ _ hg₁ hi₁ (IoFutexImpl.schedOnly_current _ _))⟩)
    (fun _ s hs => hk d hd s G m hs hc hi) hcost

/-- **std's untimed futex wait**, on either OS, for the protocols of `IoFutexImpl.waitSched_wp`: the
thread waits at the states `put r` for its part `r`, which admits the `timespec` block
(`stackPre 24`), and the client's invariant survives its steps on that part (`hpart`). It goes on
with its part. -/
theorem FutexWaitCode.sched_wp (C : FutexWaitCode Tgt) {put : Res → γ} {r₀ : Res} {p : Ptr}
    {e : BitVec 32} (hcost : P.cost = none) (hns : P.strict = false) (hcur : m.current = t)
    (hpre : stackPre 24 t r₀) (hi : P.inv (upd G t (put r₀)) m)
    (hpart : ∀ {α : Type} {x : MemM α} {Pa : FAssn} {Qa : α → FAssn} {r : Res}
      {G₁ : ThreadId → γ} {m₁ : Mem} {d : Nat} {Q₁ : α → (ThreadId → γ) → Mem → Nat → Prop},
      FTTriple (Pa ⋆ Zig.cur t) x (fun a => Qa a ⋆ Zig.cur t) → m₁.current = t → Pa r →
      P.inv (upd G₁ t (put r)) m₁ →
      (∀ a m' r', (x.run m₁).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
        P.inv (upd G₁ t (put r')) m' → Q₁ a G₁ m' d) →
      P.WP t (ConcM.liftMem x : ConcM Tgt α) Q₁ G₁ m₁ d)
    (hkeep : ∀ r G₁ m₁ m₂, G₁ t = put r → P.inv G₁ m₁ → m₁.SchedOnly m₂ → P.inv G₁ m₂)
    (hbytes : ∀ r G₁ m₁, G₁ t = put r → P.inv G₁ m₁ →
      ∃ v : BitVec 32, ∀ b, p.block = some b → curBytes m₁ b p.off.toNat 4 = Enc.encode v)
    (hread : ∀ r G₁ m₁ m₂ bid blk o, G₁ t = put r → P.inv G₁ m₁ → m₁.current = t →
      m₁.access p 4 4 = pure (bid, blk, o) →
      ((recordAccess bid o 4 .atomicRead).run m₁).run = some (.ok ((), m₂)) → P.inv G₁ m₂)
    (hcmp : ∀ r, FutexCompare P t (put r) p) {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d ≤ n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (put r₀)) m' → Q () G₁ m' d) :
    P.WP t (C.wait p e) Q G m n :=
  C.part_wp (put' := put) (D := (· ≤ n)) hcur hi hpart
    (fun r _ _ hi' => (hcmp r).word _ _ (upd_self _ _ _) hi') hpart (wp_ulockSched hcost (hkeep r₀))
    (fun r _ _ _ _ hi' hk => (hcmp r).wp_osWait hcost hns hi' (hkeep r) (hbytes r) (hread r) hk)
    hpre h

/-- **`Io.Threaded`'s cancelable futex wait without a timeout** by a thread that is not registered with it
(`SyscallCode.Ready`), for the protocols of `FutexWaitCode.sched_wp`: it returns `ok`. -/
theorem FutexCancelCode.sched_wp {S : SyscallCode Tgt} (C : FutexCancelCode S) {put : Res → γ}
    {r₀ : Res} {p : Ptr} {e : BitVec 32} (hcost : P.cost = none) (hns : P.strict = false)
    (hcur : m.current = t) (hpre : stackPre (24 + S.room) t r₀) (hrdy : S.Ready t r₀ m)
    (hi : P.inv (upd G t (put r₀)) m)
    (hpart : ∀ {α : Type} {x : MemM α} {Pa : FAssn} {Qa : α → FAssn} {r : Res}
      {G₁ : ThreadId → γ} {m₁ : Mem} {d : Nat} {Q₁ : α → (ThreadId → γ) → Mem → Nat → Prop},
      FTTriple (Pa ⋆ Zig.cur t) x (fun a => Qa a ⋆ Zig.cur t) → m₁.current = t → Pa r →
      P.inv (upd G₁ t (put r)) m₁ →
      (∀ a m' r', (x.run m₁).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
        P.inv (upd G₁ t (put r')) m' → Q₁ a G₁ m' d) →
      P.WP t (ConcM.liftMem x : ConcM Tgt α) Q₁ G₁ m₁ d)
    (hkeep : ∀ r G₁ m₁ m₂, G₁ t = put r → P.inv G₁ m₁ → m₁.SchedOnly m₂ → P.inv G₁ m₂)
    (hbytes : ∀ r G₁ m₁, G₁ t = put r → P.inv G₁ m₁ →
      ∃ v : BitVec 32, ∀ b, p.block = some b → curBytes m₁ b p.off.toNat 4 = Enc.encode v)
    (hread : ∀ r G₁ m₁ m₂ bid blk o, G₁ t = put r → P.inv G₁ m₁ → m₁.current = t →
      m₁.access p 4 4 = pure (bid, blk, o) →
      ((recordAccess bid o 4 .atomicRead).run m₁).run = some (.ok ((), m₂)) → P.inv G₁ m₂)
    (hcmp : ∀ r, FutexCompare P t (put r) p)
    {Q : Except ErrName Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d ≤ n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (put r₀)) m' →
      Q (.ok ()) G₁ m' d) :
    P.WP t (C.wait none p e) Q G m n :=
  C.part_wp (put' := put) (D := (· ≤ n)) (ns := none) hpre hrdy hcur hi hpart
    (fun r _ _ hi' => (hcmp r).word _ _ (upd_self _ _ _) hi')
    (fun r _ _ _ _ hi' hk => (hcmp r).wp_osWait hcost hns hi' (hkeep r) (hbytes r) (hread r)
      fun d hd w G₁ m₁ hw => hk d hd w G₁ m₁ fun _ => hw)
    hpart (wp_ulockSched hcost (hkeep r₀)) h

end Zig
