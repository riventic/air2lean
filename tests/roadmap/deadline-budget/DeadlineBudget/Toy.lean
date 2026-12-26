import DeadlineBudget.Client
import ZigLean.Sep.Mem.Typed

/-!
# An implementation of each contract of `Client.lean`

`tickNow` is a clock that steps at each read, `countStep` a solver that has the answer after a count of
steps. Each meets its contract by its translated code.
-/

namespace DeadlineBudget.Toy

open Zig Zig.FAssn DeadlineBudget.Client

/-- An aligned `u32` at `t` with the value `s`, at an address that a cast from `?*anyopaque` may check. -/
def cell (t : Ptr) (s : BitVec 32) : FAssn := FAssn.ex fun b : BlockId => FAssn.ex fun A : Nat =>
  ⟪t.block = some b ∧ 0 ≤ t.off ∧ 0 < A + t.off.toNat ∧ A + t.off.toNat < 2 ^ 64 ∧
    (A + t.off.toNat) % 4 = 0⟫ ⋆ known b A ⋆ up (pts t 4 s)

/-- What the ticking clock owns: its count at `t`, at `lo` or later. -/
def ticks (t : Ptr) (lo : Io_Clock → Int) : FAssn :=
  FAssn.ex fun s : BitVec 32 => ⟪∀ k, lo k ≤ s.toNat⟫ ⋆ cell t s

/-- The ticking clock with its count at `t`: every clock is answered, none decreases. -/
def tick (t : Ptr) : ClockModel where
  D _ := True
  mono _ := True
  V _ v := 0 ≤ v ∧ v < 2 ^ 32
  own := ticks t

/-- The counting solver's steps: the answer at 0, else one less. -/
def CountStep (s : BitVec 32) (b : Bool) (s' : BitVec 32) : Prop :=
  (b = true → s.toNat = 0 ∧ s' = s) ∧ (b = false → s.toNat = s'.toNat + 1)

/-- The counting solver with its count at `p`. -/
def count (p : Ptr) : Model (BitVec 32) := ⟨cell p, CountStep⟩

set_option maxHeartbeats 2000000 in
theorem tickNow_ct (t : Ptr) (s : BitVec 32) (c : Io_Clock) :
    CTriple (Tgt := Tgt) (cell t s) (ConcM.liftMem (tickNow (some t) c))
      (fun r => FAssn.ex fun s' : BitVec 32 => ⟪nanos r = s'.toNat ∧ s.toNat ≤ s'.toNat⟫ ⋆ cell t s') := by
  unfold cell
  fsym

/-- **The ticking clock meets the clock contract with order.** -/
theorem tickNow_spec [Ext] (t : Ptr) (lo : Io_Clock → Int) :
    FnSpec (clockOrdPre (tick t).D (some t) (tick t).own lo)
      (clockOrdPost (tick t).mono nanos (tick t).V (tick t).own lo) (nowTbl.callOr nowEnv ⟨some 90, 0⟩) := by
  refine Table.contract_of_sel (C := FnSpec _ _) (by rfl) nowEnv ?_
  rintro ⟨c, k⟩
  refine CTriple.lift fun ⟨hc, _⟩ => CTriple.ex fun s => CTriple.lift fun hs => ?_
  cases hc
  refine (tickNow_ct t s k).post fun r _ ⟨s', hr⟩ => ?_
  obtain ⟨⟨hv, hle⟩, hr⟩ := sep_lift.1 hr
  have hlo (j : Io_Clock) : lo j ≤ s'.toNat := Int.le_trans (hs j) (by exact_mod_cast hle)
  refine ⟨fun _ => s'.toNat, sep_lift.2 ⟨⟨?_, fun _ => ⟨hv ▸ hlo k, Int.le_of_eq hv⟩, fun j _ => hlo j⟩,
    s', sep_lift.2 ⟨fun _ => Int.le_refl _, hr⟩⟩⟩
  show 0 ≤ nanos r ∧ nanos r < 2 ^ 32
  rw [hv]
  omega

set_option maxHeartbeats 2000000 in
theorem countStep_ct (p : Ptr) (s : BitVec 32) :
    CTriple (Tgt := Tgt) (cell p s) (ConcM.liftMem (countStep (some p)))
      (fun b => FAssn.ex fun s' : BitVec 32 => ⟪CountStep s b s'⟫ ⋆ cell p s') := by
  unfold cell CountStep
  fsym

/-- **The counting solver meets the solver's contract.** -/
theorem countStep_spec [Ext] (p : Ptr) (s : BitVec 32) :
    FnSpec (stepPre (count p) (some p) s) (stepPost (count p) s) (stepTbl.callOr stepEnv ⟨some 1, 0⟩) := by
  refine Table.contract_of_sel (C := FnSpec _ _) (by rfl) stepEnv ?_
  intro a
  refine CTriple.lift fun hc => ?_
  cases hc
  exact countStep_ct p s

/-- What `solveWithin` leaves for a budget of `budget` nanoseconds (`solveWithin_spec`). -/
def Left (t p : Ptr) (budget cap n : BitVec 32) (lo : Io_Clock → Int) (r : Verdict) : FAssn :=
  FAssn.ex fun a : Int => FAssn.ex fun b : Int => FAssn.ex fun dl : Io_Timestamp =>
    FAssn.ex fun n' : BitVec 32 =>
    ⟪lo .awake ≤ a ∧ a ≤ b ∧ nanos dl = a + budget.toNat⟫ ⋆
    ⟪Post CountStep (nanos dl) b n cap.toNat r n'⟫ ⋆
    vtR ((⟨some 0, 0⟩ : Ptr).add 704) [⟨some 90, 0⟩] ⋆ FAssn.ex (ticks t) ⋆ cell p n' ⋆ plain

theorem solveWithin_ct [Ext] (t p : Ptr) (budget cap n : BitVec 32) (lo : Io_Clock → Int) (d : BitVec 96)
    (hd : d.toNat = (BitVec.ofInt 96 (val false budget)).toNat) :
    CTriple (vtR ((⟨some 0, 0⟩ : Ptr).add 704) [⟨some 90, 0⟩] ⋆ ticks t lo ⋆ cell p n ⋆ plain)
      (solveWithin ⟨some t, ⟨some 0, 0⟩⟩ ⟨some p, ⟨some 1, 0⟩⟩ ⟨d⟩ cap) (Left t p budget cap n lo) := by
  have hn := budget.isLt
  replace hd : d.toInt = budget.toNat := by
    rw [show d = BitVec.ofInt 96 (budget.toNat : Int) from BitVec.eq_of_toNat_eq hd, BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have h := solveWithin_spec (C := tick t) (M := count p) ⟨some t, ⟨some 0, 0⟩⟩ ⟨some 90, 0⟩ (Int.le_refl 0)
    ⟨some p, ⟨some 1, 0⟩⟩ (tickNow_spec t) trivial trivial (countStep_spec p) ⟨d⟩
    (fun v hv => by
      have hv : 0 ≤ v ∧ v < 2 ^ 32 := hv
      simp only [hd]
      omega) cap lo n
  simp only [hd] at h
  exact h

attribute [local fsym_atom] ticks cell Left

set_option maxHeartbeats 4000000 in
/-- **The client over both**: `countWithin` with the clock at `lo` or later and `n` steps to go. -/
theorem countWithin_spec [Ext] (t p : Ptr) (budget cap n : BitVec 32) (lo : Io_Clock → Int) :
    CTriple (vtR ((⟨some 0, 0⟩ : Ptr).add 704) [⟨some 90, 0⟩] ⋆ ticks t lo ⋆ cell p n ⋆ plain)
      (countWithin t p budget cap) (Left t p budget cap n lo) := by
  fsym [solveWithin_ct]

end DeadlineBudget.Toy
