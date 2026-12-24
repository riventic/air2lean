import ZigLean.Sep.Sync.IoFutex

/-!
# The scheduler's futex wait at a protocol that does not read the scheduler's state

`IoFutexImpl.stepSched` is the step of `SyncOp.wait` for the protocols of
`IoFutexImpl.waitSched_wp`, whichever implementation of `std.Io`'s futex slots reaches it.
-/

namespace Zig

open Conc Proto FAssn

namespace IoFutexImpl

/-- A change of `current` only is a scheduler step. -/
theorem schedOnly_current (m : Mem) (u : ThreadId) : m.SchedOnly { m with current := u } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

variable {Tgt γ : Type} {P : Proto Tgt γ} {t : ThreadId} {g : γ}

/-- The scheduler's wait of `t` on its own word, for a protocol that does not read the
scheduler's state (`Mem.SchedOnly`) and is kept by the kernel's recorded read of the word: it
goes on with its ghost value; `K` is the continuation at its return. -/
theorem stepSched {p : Ptr} {e : BitVec 32} (hns : P.strict = false)
    (hkeep : ∀ G₁ m₁ m₂, G₁ t = g → P.inv G₁ m₁ → m₁.SchedOnly m₂ → P.inv G₁ m₂)
    (hbytes : ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      ∃ v : BitVec 32, ∀ b, p.block = some b → curBytes m₁ b p.off.toNat 4 = Enc.encode v)
    (hread : ∀ G₁ m₁ m₂ bid blk o, G₁ t = g → P.inv G₁ m₁ → m₁.current = t →
      m₁.access p 4 4 = pure (bid, blk, o) →
      ((recordAccess bid o 4 .atomicRead).run m₁).run = some (.ok ((), m₂)) → P.inv G₁ m₂)
    {K : Unit → (ThreadId → γ) → Mem → Prop}
    (hK : ∀ G₁ m', G₁ t = g → m'.current = t → P.inv G₁ m' → K () G₁ m')
    {G₁ : ThreadId → γ} {m₁ : Mem} (hg₁ : G₁ t = g) (hi₁ : P.inv G₁ m₁) :
    (P.strict = true → P.Live t G₁ m₁) ∧ (m₁.waiters.any (·.1 == t) = false →
      (P.strict = true → ∃ b m',
        ((Thread.futexWait p e false).run { m₁ with current := t }).run = some (.ok (b, m'))) ∧
      (∀ e₁, ((Thread.futexWait p e false).run { m₁ with current := t }).run = some (.error e₁) →
        e₁.nativeStops) ∧
      ∀ b m', ((Thread.futexWait p e false).run { m₁ with current := t }).run =
          some (.ok (b, m')) →
        if b then P.inv G₁ m' ∧ K () G₁ { m₁ with current := t } else K () G₁ m') := by
  have hi₀ : P.inv G₁ { m₁ with current := t } := hkeep G₁ m₁ _ hg₁ hi₁ (schedOnly_current _ _)
  obtain ⟨v, hv⟩ := hbytes G₁ m₁ hg₁ hi₁
  have hns' : ¬ P.strict = true := by rw [hns]; decide
  refine ⟨fun h => absurd h hns', fun _ => ⟨fun h => absurd h hns',
    futexWait_native_of_curBytes (m := { m₁ with current := t }) hv, fun b m' hr => ?_⟩⟩
  rcases futexWait_ok hr with ⟨-, rfl, rfl⟩ |
    ⟨-, bid, blk, o, v', m₂, ha, hrec, -, ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hK G₁ _ hg₁ rfl (hkeep G₁ _ _ hg₁ hi₀ ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩)
  · simp only [↓reduceIte]
    have hI₂ := hread G₁ _ m₂ bid blk o hg₁ hi₀ rfl ha hrec
    obtain ⟨-, rfl⟩ := recordAccess_ok hrec
    exact ⟨hkeep G₁ _ _ hg₁ hI₂ ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩,
      hK G₁ _ hg₁ rfl hi₀⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hI₂ := hread G₁ _ _ bid blk o hg₁ hi₀ rfl ha hrec
    obtain ⟨-, rfl⟩ := recordAccess_ok hrec
    exact hK G₁ _ hg₁ rfl
      (hkeep G₁ _ _ hg₁ hI₂ ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩)

end IoFutexImpl

end Zig
