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

Kernel-checked; the expected axioms are `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Zig.ClockCX

open Zig Zig.FAssn Zig.Os

/-- **Without a clock fragment `Holds` does not read the count.** -/
theorem holds_any_count {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (h0 : ∀ n : Nat, (r.gh.add rF.gh).env ⟨.clock, n⟩ = 0) (v : Nat) : Holds (m.putEnv .clock v) r rF :=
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

end Zig.ClockCX

#print axioms Zig.ClockCX.holds_any_count
#print axioms Zig.ClockCX.readClock_breaks_frame
#print axioms Zig.ClockCX.readClock_no_triple
