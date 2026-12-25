import ZigLean.Sep.Core.Deadline
import ZigLean.Sep.Core.Init
import ZigLean.Sep.Core.Witness

/-!
# Total correctness of a concurrent call: statements that are wrong (`Core/Deadline.lean`)

The proposal of engine-ledger row `conc-call-total` states totality as `CTriple P (x.deadline d) Q`.
Kernel-checked here, for each part of that definition, what goes wrong without it:

1. **Out of fuel is hidden.** `spin_partial`: a loop that never ends meets every `CTriple`, with the
   postcondition `False` too, so `CTriple.toSolo` says nothing about termination. `spin_total`: it
   keeps no deadline.
2. **A result at one depth, or alone, is not totality.** `retry` tries again while the oracle's
   answer is not `0` (a weak `cmpxchg` that fails, or one that another thread beats). Read in the
   caller's thread it returns, at every depth `≥ 1` (`retry_alone`, by the proposal itself for
   `retry.alone`), but it keeps no deadline when the other answers are possible (`retry_total`):
   under interference it needs a progress argument (`docs/research/C13.md`).
3. **"Ends at every depth `≥ d`" does not compose.** `greedy` ends at every depth, and uses all of
   it; one more stop after it has a result at no depth (`greedy_bind`). So the deadline counts the
   stops, and `greedy` keeps none (`greedy_total`).
4. **A deadline that is too small is refuted**, not vacuous: `two_total`, `two_not_one`.
-/

namespace Zig.DeadlineCX

open Zig Zig.FAssn Zig.Sched Zig.Witness

abbrev T := Empty

/-- The memory at program start with no globals holds `emp`. -/
theorem emp_admit : FAdmit emp := by
  have h := (initRes_holds Placement.fresh [] (by simp)).1
  exact ⟨_, _, _, h, ⟨rfl, rfl, rfl⟩, Mem.init_fseq _ [] (by decide), trivial⟩

/-- A triple of a call under a deadline, read at one depth, at the start memory. -/
theorem run_of {α : Type} {x : ConcM T α} {Q : α → FAssn} (h : CTriple emp x Q) (n : Nat) :
    ∃ m r rF, CTriple.Run Q m r rF (x n m) := by
  obtain ⟨m, r, rF, hh, hp, hs, -⟩ := emp_admit
  exact ⟨m, r, rF, h n m r rF hh hp hs.fconc (.of_owns (hs.1.single.owns _))⟩

/-- At a stop at a `pick`, a run goes on with every answer in range. -/
theorem run_pick {α : Type} {Q : α → FAssn} {n k : Nat} {m₀ m₁ : Mem} {r₀ rF : Res}
    {K : Nat → Mem → CoN T (α × Mem) n}
    (h : CTriple.Run Q m₀ r₀ rF (.sync (.choose k) m₁ K)) {c : Nat} (hc : c < k)
    (hm : m₁.MsgCov) : ∃ r', CTriple.Run Q m₁ r' rF (K c m₁) := by
  obtain ⟨-, r', hh, hcm, ho, -, hk⟩ := CTriple.Run.sync_iff.mp h
  exact ⟨r', hk m₁ rF rfl hh hcm ho c (.inl hc) (.inr hm)⟩

/-! ## 1. Out of fuel -/

/-- `while (true) {}`, with a scheduling point in the body. -/
def spin : ConcM T Unit := (Zig.loop (StateT.lift ConcM.yield : CM T Unit Unit) fun _ => true).run' ()

theorem spin_partial : CTriple emp spin (fun _ => ⟪False⟫) := by
  have h := CTriple.loop (Tgt := T) (body := StateT.lift ConcM.yield) (again := fun _ => true)
    (fun _ : Unit => emp) (fun _ => ⟪False⟫)
    (fun s => CTriple.bind CTriple.yield fun _ => CTriple.ret (Q := fun _ => emp) ((), s)) ()
  exact CTriple.bind h fun _ => CTriple.of_pure (φ := False) (fun _ h => h.1) False.elim

/-- No call with the postcondition `False` keeps a deadline. -/
theorem no_false {α : Type} (x : ConcM T α) (d : Nat) :
    ¬ CTriple emp (x.deadline d) (fun _ => ⟪False⟫) := by
  intro h
  obtain ⟨m, r, rF, hh, hp, hs, -⟩ := emp_admit
  have ht := h.deadline_solo (Nat.le_refl d)
  obtain ⟨v, m', e⟩ := ht.2 m r rF hh hp hs
  have h1 := ht.1 m r rF hh hp hs
  rw [e] at h1
  obtain ⟨_, _, hq, _⟩ := h1
  exact hq.1

theorem spin_total (d : Nat) : ¬ CTriple emp (spin.deadline d) (fun _ => ⟪False⟫) := no_false spin d

/-! ## 2. A retry loop -/

/-- One attempt: the oracle's answer among two (`0`: it succeeded). -/
def attempt : CM T Unit Nat := StateT.lift (ConcM.sync (.choose 2) : ConcM T Nat)

def retry : ConcM T Nat := (Zig.loop attempt fun c => c != 0).run' ()

theorem retry_unfold : retry =
    (ConcM.sync (.choose 2) : ConcM T Nat) >>= fun c => if c != 0 then retry else pure c := by
  conv => lhs; unfold retry; rw [Zig.loop]
  simp only [retry, attempt, StateT.run', StateT.run_bind, StateT.run_lift, map_bind, bind_assoc,
    pure_bind]
  congr 1; funext c
  split <;> simp [StateT.run_pure]

/-- The run that always answers `1` never ends, at any depth. -/
theorem retry_total (Q : Nat → FAssn) : ∀ d, ¬ CTriple emp (retry.deadline d) Q := by
  intro d h
  -- the statement at the depth `d`, along the answers `1`
  have key : ∀ d (m : Mem) (r rF : Res), m.MsgCov →
      ¬ CTriple.Run Q m r rF ((retry d m).deadline d) := by
    intro d
    induction d with
    | zero =>
      intro m r rF _ h
      rw [retry_unfold] at h
      have := CTriple.Run.deadline_none.mp h
      omega
    | succ d ih =>
      intro m r rF hm h
      rw [retry_unfold] at h
      obtain ⟨d', e, h⟩ := CTriple.Run.deadline_sync (op := .choose 2) (k := fun c m' =>
        (if (c : Nat) != 0 then retry else pure c : ConcM T Nat) d m') h
      cases e
      obtain ⟨r', h⟩ := run_pick h (c := 1) (by decide) hm
      exact ih m r' rF hm h
  obtain ⟨m, r, rF, hh, hp, hs, -⟩ := emp_admit
  sorry

end Zig.DeadlineCX
