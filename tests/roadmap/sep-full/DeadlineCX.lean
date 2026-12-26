import ZigLean.Sep.Core.Deadline
import ZigLean.Sep.Core.Init
import ZigLean.Sep.Core.Witness

/-!
# Total correctness of a concurrent call: statements that are wrong (`Core/Deadline.lean`)

The library (engine-ledger row `conc-call-total`) states totality as `CTriple P (x.deadline d) Q`.
Kernel-checked here, for each part of that definition, what goes wrong without it:

1. **Out of fuel is hidden.** `spin_partial`: a loop that never ends meets every `CTriple`, with the
   postcondition `False` too, so `CTriple.toSolo` says nothing about termination. `spin_total`: it
   keeps no deadline.
2. **A result at one depth, or alone, is not totality.** `retry` tries again while the oracle's
   answer is not `0` (a weak `cmpxchg` that fails, or one that another thread beats). Read in the
   caller's thread it returns, at every depth `≥ 1` (`retry_alone`, by the definition itself for
   `retry.alone`), but it keeps no deadline when the other answers are possible (`retry_total`):
   under interference it needs a progress argument (`docs/research/C13.md`).
3. **"Ends at every depth `≥ d`" does not compose.** `greedy` ends at every depth, and uses all of
   it; one more stop after it has a result at no depth (`greedy_bind`). So the deadline counts the
   stops, and `greedy` keeps none (`greedy_total`).
4. **A deadline that is too small is refuted**, not vacuous: `two_total`, `two_not_one`.
5. **A segment that ends in no result is hidden too.** `overflow_partial`, `diverge_partial`: a call that
   overflows the stack, and one that diverges between two stops, meet every `CTriple`. `overflow_total`,
   `diverge_total`: neither keeps a deadline.
-/

namespace Zig.DeadlineCX

open Zig Zig.FAssn Zig.Sched Zig.Witness

abbrev T := Empty

/-- The memory at program start with no globals holds `emp`; it has no atomic location. -/
theorem emp_admit : ∃ m r rF, Holds m r rF ∧ emp r ∧ m.FSeq ∧ m.MsgCov := by
  have h := (initRes_holds Placement.fresh [] (by simp)).1
  exact ⟨_, _, _, h, ⟨rfl, rfl, rfl⟩, Mem.init_fseq _ [] (by decide), .of_atomics rfl⟩

/-- At a stop at a `pick`, a run goes on with every answer in range. -/
theorem run_pick {α : Type} {Q : α → FAssn} {n k : Nat} {m₀ m₁ : Mem} {r₀ rF : Res}
    {K : Nat → Mem → CoN T (α × Mem) n}
    (h : CTriple.Run Q m₀ r₀ rF (.sync (.pick fun _ => k) m₁ K)) {c : Nat} (hc : c < k)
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

/-- It uses up every deadline. -/
theorem spin_total (Q : Unit → FAssn) (d : Nat) : ¬ CTriple emp (spin.deadline d) Q :=
  have ⟨_, _, _, hh, hp, hs, _⟩ := emp_admit
  spin_partial.no_deadline hh hp hs

/-! ## 2. A retry loop -/

/-- One attempt's outcome: the oracle's answer among two (`0`: it succeeded). -/
def choice : ConcM T Nat := ConcM.sync (.pick fun _ => 2)

def attempt : CM T Unit Nat := StateT.lift choice

def retry : ConcM T Nat := (Zig.loop attempt fun c => c != 0).run' ()

theorem retry_unfold : retry =
    choice >>= fun c => if c != 0 then retry else pure c := by
  show Prod.fst <$> StateT.run (Zig.loop attempt fun c => c != 0) () = _
  rw [Zig.loop, StateT.run_bind, attempt, StateT.run_lift, bind_assoc, map_bind]
  congr 1; funext c; rw [pure_bind]
  cases h : c != 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl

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
      obtain ⟨d', e, h⟩ := CTriple.Run.deadline_sync (op := .pick fun _ => 2) (k := fun (c : Nat) m' =>
        (if c != 0 then retry else pure c : ConcM T Nat) d m') h
      cases e
      obtain ⟨r', h⟩ := run_pick h (c := 1) (by decide) hm
      exact ih m r' rF hm h
  obtain ⟨m, r, rF, hh, hp, hs, hm⟩ := emp_admit
  exact key d m r rF hm (h d m r rF hh hp hs.fconc (.of_owns (hs.1.single.owns _)))

/-- **Alone it is total**: nobody interrupts, so the first attempt succeeds. -/
theorem retry_alone : CTriple emp (retry.alone.deadline 1) (fun _ => emp) := by
  have e : choice.alone = choice >>= fun _ => pure 0 := ConcM.alone_pick _
  rw [retry_unfold, ConcM.alone_bind, e, bind_assoc]
  refine CTriple.deadline_stop (op := .pick fun _ => 2) (d := 0) (Q := fun _ => emp) ?_ fun _ => ?_
  · have h : CTriple emp choice (fun _ => emp) := by
      rw [← bind_pure choice]
      exact CTriple.pick_bind (count := fun _ => 2) fun c => CTriple.ret (Q := fun _ => emp) c
    exact h
  · show CTriple emp ((pure (0 : Nat) : ConcM T Nat).deadline 0) _
    rw [ConcM.deadline_pure]; exact CTriple.ret (Q := fun _ => emp) (0 : Nat)

theorem retry_solo {n : Nat} (hn : 1 ≤ n) : FTotalTriple emp (soloRun n retry) (fun _ => emp) :=
  retry_alone.alone_solo hn

/-! ## 3. "Ends at every depth from `d` on" -/

/-- Stops as often as the depth allows, then returns. -/
def greedyTree : (n : Nat) → Mem → CoN T (Unit × Mem) n
  | 0, m => .leaf (some (.ok ((), m)))
  | n + 1, m => .sync .yield m fun _ m' => greedyTree n m'

def greedy : ConcM T Unit := greedyTree

/-- It has a result at every depth, in the caller's thread, for every answer. -/
theorem greedy_ends (n : Nat) (m : Mem) : soloTree (greedy n m) = some (.ok ((), m)) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- One more stop after it has a result at no depth. -/
theorem greedy_bind (n : Nat) (m : Mem) :
    soloTree ((greedy >>= fun _ => (ConcM.yield : ConcM T Unit)) n m) = none := by
  show soloTree ((greedyTree n m).bind fun r => fun k => (ConcM.yield : ConcM T Unit) k r.2) = none
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem greedy_total (Q : Unit → FAssn) (d : Nat) : ¬ CTriple emp (greedy.deadline d) Q := by
  intro h
  have key : ∀ d (m : Mem) (r rF : Res),
      ¬ CTriple.Run Q m r rF ((greedyTree (d + 1) m).deadline d) := by
    intro d
    induction d with
    | zero => intro m r rF h; obtain ⟨_, e, _⟩ := CTriple.Run.deadline_sync h; cases e
    | succ d ih =>
      intro m r rF h
      obtain ⟨d', e, h⟩ := CTriple.Run.deadline_sync h
      cases e
      obtain ⟨-, r', hh, hc, ho, -, hk⟩ := CTriple.Run.sync_iff.mp h
      exact ih m r' rF (hk m rF rfl hh hc ho () trivial (.inl rfl))
  obtain ⟨m, r, rF, hh, hp, hs, -⟩ := emp_admit
  exact key d m r rF (h (d + 1) m r rF hh hp hs.fconc (.of_owns (hs.1.single.owns _)))

/-! ## 4. A deadline that is too small -/

def two : ConcM T Unit := ConcM.yield >>= fun _ => ConcM.yield

theorem two_total : CTriple emp (two.deadline 2) (fun _ => emp) :=
  CTriple.deadline_stop (d := 1) CTriple.yield fun _ => CTriple.deadline_sync CTriple.yield

theorem two_not_one (Q : Unit → FAssn) : ¬ CTriple emp (two.deadline 1) Q := by
  intro h
  obtain ⟨m, r, rF, hh, hp, hs, -⟩ := emp_admit
  obtain ⟨d, e, h⟩ := CTriple.Run.deadline_sync
    (h 2 m r rF hh hp hs.fconc (.of_owns (hs.1.single.owns _)))
  cases e
  obtain ⟨-, r', hh, hc, ho, -, hk⟩ := CTriple.Run.sync_iff.mp h
  obtain ⟨_, e, _⟩ := CTriple.Run.deadline_sync (hk m rF rfl hh hc ho () trivial (.inl rfl))
  cases e

/-! ## 5. A stack overflow, and a segment that diverges -/

def overflow : ConcM T Unit := ConcM.liftMem (throw .stackOverflow)

def diverge : ConcM T Unit := ConcM.liftMem fun _ => ExceptT.mk none

theorem overflow_partial : CTriple emp overflow (fun _ => ⟪False⟫) :=
  fun n _ _ _ _ _ _ _ => CTriple.Run.error_iff (n := n).mpr rfl

theorem overflow_total (Q : Unit → FAssn) (d : Nat) : ¬ CTriple emp (overflow.deadline d) Q :=
  have ⟨_, _, _, hh, hp, hs, _⟩ := emp_admit
  overflow_partial.no_deadline hh hp hs

theorem diverge_partial : CTriple emp diverge (fun _ => ⟪False⟫) :=
  fun n _ _ _ _ _ _ _ => CTriple.Run.out (n := n)

theorem diverge_total (Q : Unit → FAssn) (d : Nat) : ¬ CTriple emp (diverge.deadline d) Q :=
  have ⟨_, _, _, hh, hp, hs, _⟩ := emp_admit
  diverge_partial.no_deadline hh hp hs

end Zig.DeadlineCX

#print axioms Zig.DeadlineCX.spin_partial
#print axioms Zig.DeadlineCX.spin_total
#print axioms Zig.DeadlineCX.retry_total
#print axioms Zig.DeadlineCX.retry_solo
#print axioms Zig.DeadlineCX.greedy_ends
#print axioms Zig.DeadlineCX.greedy_bind
#print axioms Zig.DeadlineCX.greedy_total
#print axioms Zig.DeadlineCX.two_not_one
#print axioms Zig.DeadlineCX.overflow_total
#print axioms Zig.DeadlineCX.diverge_total
