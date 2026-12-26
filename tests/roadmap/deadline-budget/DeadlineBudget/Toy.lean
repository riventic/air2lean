import DeadlineBudget.Client
import ZigLean.Sep.Mem.Typed

/-!
# A clock and a solver of the program that meet the contracts of `Client.lean`

`tickNow` is a clock that steps at each read, `countStep` a solver that has the answer after a count of
steps. Each meets its contract by its translated code, and returns without a stop. So `countWithin`, the
client over both, returns (`countWithin_total`), and with a cap above the budget its verdict is an answer
or a timeout (`countWithin_decides`).
-/

namespace DeadlineBudget.Toy

open Zig Zig.FAssn Zig.Budget DeadlineBudget.Client

/-- An aligned `u32` at `t` with the value `s`, at an address that a cast from `?*anyopaque` may check. -/
def cell (t : Ptr) (s : BitVec 32) : FAssn := FAssn.ex fun b : BlockId => FAssn.ex fun A : Nat =>
  ⟪t.block = some b ∧ 0 ≤ t.off ∧ 0 < A + t.off.toNat ∧ A + t.off.toNat < 2 ^ 64 ∧
    (A + t.off.toNat) % 4 = 0⟫ ⋆ known b A ⋆ up (pts t 4 s)

/-- The time after `i` reads: the count saturates. -/
def time (i : Nat) : Nat := min i (2 ^ 32 - 1)

/-- The ticking clock with its count at `t`, by the number of its reads. -/
def tick (t : Ptr) : Model Nat Io_Timestamp where
  own i := FAssn.ex fun s : BitVec 32 => ⟪s.toNat = time i⟫ ⋆ cell t s
  Step i r i' := nanos r = time (i + 1) ∧ i' = i + 1

/-- The clock's reads are a sequence that does not decrease. -/
theorem tick_counted (t : Ptr) : Counted (tick t).Step nanos (fun i => time (i + 1)) id where
  read _ _ _ h := h
  mono i j h := by unfold time; omega

/-- The counting solver's steps: the answer at 0, else one less. -/
def CountStep (s : BitVec 32) (b : Bool) (s' : BitVec 32) : Prop :=
  (b = true → s.toNat = 0 ∧ s' = s) ∧ (b = false → s.toNat = s'.toNat + 1)

/-- The counting solver with its count at `p`. -/
def count (p : Ptr) : Model (BitVec 32) Bool := ⟨cell p, CountStep⟩

/-! ## The contracts, with no stop -/

set_option maxHeartbeats 2000000 in
theorem tickNow_ct (t : Ptr) (s : BitVec 32) (c : Io_Clock) :
    CTriple (Tgt := Tgt) (cell t s) ((ConcM.liftMem (tickNow (some t) c)).deadline 0)
      (fun r => FAssn.ex fun s' : BitVec 32 =>
        ⟪nanos r = s'.toNat ∧ s'.toNat = Min.min (s.toNat + 1) (2 ^ 32 - 1)⟫ ⋆ cell t s') := by
  unfold cell
  fsym

/-- **The ticking clock meets the clock's contract**, without a stop. -/
theorem tickNow_spec [Ext] (t : Ptr) (i : Nat) :
    FnSpec (stepPre (tick t) (some t, Io_Clock.awake) i) (stepPost (tick t) i)
      fun a => (nowTbl.callOr nowEnv ⟨some 90, 0⟩ a).deadline 0 := by
  refine Table.contract_of_sel (C := fun g => FnSpec _ _ fun a => (g a).deadline 0) (by rfl) nowEnv ?_
  intro a
  refine CTriple.lift fun ha => CTriple.ex fun s => CTriple.lift fun hs => ?_
  cases ha
  refine (tickNow_ct t s _).post fun r _ ⟨s', hr⟩ => ?_
  obtain ⟨⟨hv, he⟩, hr⟩ := sep_lift.1 hr
  have hi : s'.toNat = time (i + 1) := by unfold time at hs ⊢; omega
  exact ⟨i + 1, sep_lift.2 ⟨⟨by rw [hv, hi], rfl⟩, s', sep_lift.2 ⟨hi, hr⟩⟩⟩

set_option maxHeartbeats 2000000 in
theorem countStep_ct (p : Ptr) (s : BitVec 32) :
    CTriple (Tgt := Tgt) (cell p s) ((ConcM.liftMem (countStep (some p))).deadline 0)
      (fun b => FAssn.ex fun s' : BitVec 32 => ⟪CountStep s b s'⟫ ⋆ cell p s') := by
  unfold cell CountStep
  fsym

/-- **The counting solver meets the solver's contract**, without a stop. -/
theorem countStep_spec [Ext] (p : Ptr) (s : BitVec 32) :
    FnSpec (stepPre (count p) (some p) s) (stepPost (count p) s)
      fun a => (stepTbl.callOr stepEnv ⟨some 1, 0⟩ a).deadline 0 := by
  refine Table.contract_of_sel (C := fun g => FnSpec _ _ fun a => (g a).deadline 0) (by rfl) stepEnv ?_
  intro a
  refine CTriple.lift fun hc => ?_
  cases hc
  exact countStep_ct p s

/-! ## The client over both -/

/-- What `solveWithin` leaves for a budget of `budget` nanoseconds after `i` reads (`solveWithin_spec`):
the first read gives the time `time (i + 1)`, and the solver starts after it. -/
def Left (t p : Ptr) (budget cap n : BitVec 32) (i : Nat) (r : Verdict) : FAssn :=
  FAssn.ex fun i' : Nat => FAssn.ex fun n' : BitVec 32 =>
    ⟪Post Eq (tick t).Step CountStep nanos (time (i + 1) + budget.toNat) (i + 1) n cap.toNat
      (outcome r) i' n'⟫ ⋆
    vtR ((⟨some 0, 0⟩ : Ptr).add 704) [⟨some 90, 0⟩] ⋆ (tick t).own i' ⋆ cell p n' ⋆ plain

theorem solveWithin_ct [Ext] (t p : Ptr) (budget cap n : BitVec 32) (i : Nat) (d : BitVec 96)
    (hd : d.toNat = (BitVec.ofInt 96 (val false budget)).toNat) :
    CTriple (vtR ((⟨some 0, 0⟩ : Ptr).add 704) [⟨some 90, 0⟩] ⋆ (tick t).own i ⋆ cell p n ⋆ plain)
      ((solveWithin ⟨some t, ⟨some 0, 0⟩⟩ ⟨some p, ⟨some 1, 0⟩⟩ ⟨d⟩ cap).deadline 0)
      (Left t p budget cap n i) := by
  have hn := budget.isLt
  replace hd : d.toInt = budget.toNat := by
    rw [show d = BitVec.ofInt 96 (budget.toNat : Int) from BitVec.eq_of_toNat_eq hd, BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have h := solveWithin_total (C := tick t) (M := count p) ⟨some t, ⟨some 0, 0⟩⟩ ⟨some 90, 0⟩
    (Int.le_refl 0) ⟨some p, ⟨some 1, 0⟩⟩ (tickNow_spec t) (countStep_spec p) ⟨d⟩
    (fun j s j' hs => by
      have hs : nanos s = time (j + 1) := hs.1
      simp only [hd, hs, IoTimeout.Fits, time]
      omega) cap i n
  simp only [Nat.zero_mul, Nat.add_zero] at h
  refine h.post fun r _ ⟨s, i₁, dl, i', n', hr⟩ => ?_
  obtain ⟨⟨⟨hs, rfl⟩, hdl⟩, hr⟩ := sep_lift.1 hr
  obtain ⟨hp, hr⟩ := sep_lift.1 hr
  rw [hdl, hs, hd] at hp
  exact ⟨i', n', sep_lift.2 ⟨hp, hr⟩⟩

attribute [local fsym_atom] tick cell Left

set_option maxHeartbeats 4000000 in
/-- **`countWithin` returns**, without a stop, after `i` reads of the clock and with `n` steps to go. -/
theorem countWithin_total [Ext] (t p : Ptr) (budget cap n : BitVec 32) (i : Nat) :
    CTriple (vtR ((⟨some 0, 0⟩ : Ptr).add 704) [⟨some 90, 0⟩] ⋆ (tick t).own i ⋆ cell p n ⋆ plain)
      ((countWithin t p budget cap).deadline 0) (Left t p budget cap n i) := by
  fsym [solveWithin_ct]

/-- **It decides**: with a cap above the budget, and a clock that does not saturate before the deadline,
the verdict is an answer or a timeout. -/
theorem countWithin_decides [Ext] (t p : Ptr) (budget cap n : BitVec 32) (i : Nat)
    (hcap : budget.toNat < cap.toNat) (hi : i + 1 + budget.toNat < 2 ^ 32) :
    CTriple (vtR ((⟨some 0, 0⟩ : Ptr).add 704) [⟨some 90, 0⟩] ⋆ (tick t).own i ⋆ cell p n ⋆ plain)
      ((countWithin t p budget cap).deadline 0)
      (fun r => ⟪r ≠ .capped⟫ ⋆ Left t p budget cap n i r) := by
  refine (countWithin_total t p budget cap n i).post fun r _ hr => sep_lift.2 ⟨?_, hr⟩
  obtain ⟨i', n', hr⟩ := hr
  have h := (sep_lift.1 hr).1.decided (tick_counted t) (fun _ _ h => Nat.le_of_eq (congrArg id h)) hcap
    (by simp only [id, time]; omega)
  rintro rfl
  exact h rfl

end DeadlineBudget.Toy
