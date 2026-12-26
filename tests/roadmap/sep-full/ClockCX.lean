import ZigLean.Sep.Os.EnvClock
import ZigLean.Sep.Core.Init

/-!
# The clock-read count beside other resources: regressions (`docs/sep-full-state.md` §Environment fragments)

1. `holds_any_count`: a resource and a frame without a clock fragment are held as well by the memory with
   any other count of clock reads (OSK-01). So a bound on the count needs a fragment that the memory's
   authority reads (`MemAuth`): no assertion over bytes, knowledge or ledgers says it.
2. `readClock_breaks_frame`: **no triple of a clock read on a resource that a frame with `clockOwn n` can
   stand beside**, whatever its postcondition is: the read counts, and the frame's fragment names the old
   count. So the precondition of every rule for a clock read excludes `clockOwn` in the frame. A lower bound
   `n ≤ m.os.clockReads` alone does not (engine-ledger row `env-host-resource`).
3. `readClock_no_triple`: the instance at `emp`, from the start memory.
4. `shared_excludes_own`: `clockAtLeast`, which has a rule (`FTotalTriple.readClock_shared`), is such a
   precondition: no frame holds `clockOwn` beside it.
5. `readClock_not_newest`: **no triple gives a thread that shares the clock the next reading**, on a clock that
   gave two values: another thread may have read since the thread's own last reading.

Kernel-checked; the expected axioms are `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Zig.ClockCX

open Zig Zig.FAssn Zig.Os

/-- **Without a clock fragment `Holds` does not read the count.** -/
theorem holds_any_count {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (h0 : ∀ p, (r.gh.add rF.gh).env ⟨.clock, p⟩ = 0) (v : Nat) : Holds (m.putEnv .clock v) r rF :=
  hh.envChange (g' := r.gh) .clock v rfl (hh.ghost.2.2.2.putEnv_free .clock v h0)

/-- **No triple of a clock read beside a frame that holds the clock.** -/
theorem readClock_breaks_frame {env : Os.Env} {k : Clock} {P R : FAssn} {Q : Nat → FAssn} {n : Nat}
    {m : Mem} {r rF : Res} (hh : Holds m r rF) (hp : P r) (hF : (clockOwn n ⋆ R) rF) (hs : m.FSeq) :
    ¬ FTriple P (Os.readClock env k) Q := fun ht => by
  have h := ht m r rF hh hp hs
  rw [Os.readClock_run] at h
  obtain ⟨r', hh', -, -⟩ := h
  have h0 : m.os.clockReads = n := hh.swap.env (k := .clock) hF
  have h1 : m.os.clockReads + 1 = n := hh'.swap.env (k := .clock) hF
  omega

/-- The memory at program start with no globals. -/
abbrev m0 : Mem := Mem.ofGlobals Placement.fresh []

/-- **A clock read has no triple from `emp`**, on any clock of any environment. -/
theorem readClock_no_triple {env : Os.Env} {k : Clock} {Q : Nat → FAssn} :
    ¬ FTriple emp (Os.readClock env k) Q := by
  have h : Holds m0 ⟨FHeap.empty, Know.none, Ghost.unit⟩ ⟨FHeap.empty, Know.none, Ghost.unit⟩ :=
    (initRes_holds Placement.fresh [] (by simp)).1
  exact readClock_breaks_frame (h.swap.addEnv .clock fun _ => rfl).swap ⟨rfl, rfl, rfl⟩
    (envOwn_sep_intro (R := emp) ⟨rfl, rfl, rfl⟩) (Mem.init_fseq _ [] (by decide))

/-- **No frame holds the clock exclusively beside a shared fragment.** -/
theorem shared_excludes_own {m : Mem} {r rF : Res} {P R : FAssn} {n n' : Nat} (hh : Holds m r rF)
    (hp : (clockAtLeast n ⋆ P) r) : ¬ (clockOwn n' ⋆ R) rF := fun hF => by
  obtain ⟨r₂, -, rfl⟩ := envFrag_sep_elim hp
  obtain ⟨r₃, -, rfl⟩ := envOwn_sep_elim hF
  have := hh.swap.envOwn_only.2 (.seen n)
  simp only [Ghost.add_env, Ghost.envAt_env, EnvCell.one_self] at this
  omega

/-- **A thread that shares the clock does not know the next reading**: at least `0` reads ran, and the next
one need not be the `0`-th. -/
theorem readClock_not_newest {env : Os.Env} {k : Clock} (hne : env.clock k 1 ≠ env.clock k 0) :
    ¬ FTriple (clockAtLeast 0) (Os.readClock env k) (fun v => ⟪v = env.clock k 0⟫ ⋆ fun _ => True) :=
  fun ht => by
    have h : Holds (m0.putEnv .clock 1) ⟨FHeap.empty, Know.none, Ghost.unit⟩
        ⟨FHeap.empty, Know.none, Ghost.unit⟩ :=
      holds_any_count (initRes_holds Placement.fresh [] (by simp)).1 (fun _ => rfl) 1
    have hs : (m0.putEnv .clock 1).FSeq := (Mem.init_fseq _ [] (by decide)).putEnv .clock 1
    obtain ⟨r, hh, hp⟩ := (EUpd.clock_share.trans (EUpd.envSeen_mono (k := .clock) (Nat.zero_le 1))) _ _ _
      (h.addEnv .clock fun _ => rfl) (sep_emp.mp (envOwn_sep_intro (R := emp) ⟨rfl, rfl, rfl⟩)) hs
    have h := ht _ r _ hh hp hs
    rw [Os.readClock_run] at h
    obtain ⟨_, -, hq, -⟩ := h
    exact hne (sep_lift.mp hq).1

end Zig.ClockCX

#print axioms Zig.ClockCX.holds_any_count
#print axioms Zig.ClockCX.readClock_breaks_frame
#print axioms Zig.ClockCX.readClock_no_triple
#print axioms Zig.ClockCX.shared_excludes_own
#print axioms Zig.ClockCX.readClock_not_newest
