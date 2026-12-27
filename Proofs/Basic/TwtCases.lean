import Proofs.Basic.Cases
import Proofs.Basic.Twt
import ZigLean.Sep.Core.Cost

/-!
# `totalWeightedTardiness` for each golden case with its own translation

Zig 0.16.0 and 0.17.1 read `jobs[i].duration` in place (the item's pointer, then a `load` of the field), so
their translation reads the jobs from memory: it takes the slice, not its items. The theorem has the
bounds and the result of the public one (`Proofs/Basic/Twt.lean`, `tPre`, `wt` and `twtPre`, over the jobs
as the public module's: `pub`), and it owns the slice's items, which the function leaves as they are.

`air2lean-invgen` has no family for a loop that reads its items from memory, calls and branches: the
invariants of `loop8` are written here, in the form of the generated ones.
-/

open Zig FAssn

namespace Basic.CaseContracts

/-- What the walk needs of the jobs: the running time, each job's weighted tardiness and the running cost fit,
and the result is the sum of the weighted tardiness over the start times. -/
theorem twt_bounds {jobs : Array Basic.Job} (hs : jobs.size < 2 ^ 32) (ht : tPre jobs jobs.size < 2 ^ 32)
    (hw : ∀ k < jobs.size, jobs[k]!.due.toNat < tPre jobs k + jobs[k]!.duration.toNat → wt jobs k < 2 ^ 32) :
    (∀ u < jobs.size, tsum u (fun u => jobs[u]!.duration.toNat) + jobs[u]!.duration.toNat < 2 ^ 32) ∧
    (∀ u < jobs.size, (tsum u (fun u => jobs[u]!.duration.toNat) + jobs[u]!.duration.toNat - jobs[u]!.due.toNat) *
      jobs[u]!.weight.toNat < 2 ^ 32) ∧
    (∀ u < jobs.size, tsum u (fun u => (tsum u (fun u => jobs[u]!.duration.toNat) + jobs[u]!.duration.toNat -
        jobs[u]!.due.toNat) * jobs[u]!.weight.toNat) +
      (tsum u (fun u => jobs[u]!.duration.toNat) + jobs[u]!.duration.toNat - jobs[u]!.due.toNat) *
        jobs[u]!.weight.toNat < 2 ^ 64) ∧
    twtPre jobs jobs.size = tsum jobs.size (fun u => (tsum u (fun u => jobs[u]!.duration.toNat) +
      jobs[u]!.duration.toNat - jobs[u]!.due.toNat) * jobs[u]!.weight.toNat) := by
  have hwt : ∀ u ≤ jobs.size, wt jobs u = (tsum u (fun u => jobs[u]!.duration.toNat) + jobs[u]!.duration.toNat -
      jobs[u]!.due.toNat) * jobs[u]!.weight.toNat := fun u h => by rw [wt, tPre_eq jobs h]
  have hlt : ∀ u < jobs.size, wt jobs u < 2 ^ 32 := fun u hu => by
    by_cases h : jobs[u]!.due.toNat < tPre jobs u + jobs[u]!.duration.toNat
    · exact hw u hu h
    · rw [wt, Nat.sub_eq_zero_of_le (by omega), Nat.zero_mul]; decide
  have hsum : ∀ u ≤ jobs.size, tsum u (wt jobs) = tsum u (fun u => (tsum u (fun u => jobs[u]!.duration.toNat) +
      jobs[u]!.duration.toNat - jobs[u]!.due.toNat) * jobs[u]!.weight.toNat) :=
    fun u hu => tsum_congr fun v hv => hwt v (by omega)
  refine ⟨fun u h => ?_, fun u h => hwt u (Nat.le_of_lt h) ▸ hlt u h, fun u h => ?_, hsum _ (Nat.le_refl _)⟩
  · have := tsum_add_le (g := fun u => jobs[u]!.duration.toNat) h
    rw [tPre_eq jobs (Nat.le_refl _)] at ht
    omega
  · have h1 := tsum_le_mul (N := u + 1) fun v hv => Nat.le_of_lt (hlt v (by omega))
    rw [tsum_succ, hsum u (Nat.le_of_lt h), hwt u (Nat.le_of_lt h)] at h1
    omega

end Basic.CaseContracts

namespace Basic.Gen.V0_17_1.H_6c696e7578

/-- The invariant of `totalWeightedTardiness.loop8`, whose iteration calls: `i` goes up by 1 below the length of `p0`.
`s0` holds the locals and `a0` the items at loop entry. `t` and `cost` go up by their terms of the sums. -/
@[fsym_inv] def totalWeightedTardiness.loop8.inv (p0 : Zig.Slice) (s0 : totalWeightedTardinessLocals) (a0 : List Job)
    (s : totalWeightedTardinessLocals) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ a0.length ∧
      (s.t.toNat = s0.t.toNat + tsumFrom s0.i.toNat s.i.toNat fun u => a0[u]!.duration.toNat) ∧
      (s.cost.toNat = s0.cost.toNat + tsumFrom s0.i.toNat s.i.toNat fun u =>
        ((s0.t.toNat + tsumFrom s0.i.toNat u fun u => a0[u]!.duration.toNat) + a0[u]!.duration.toNat - a0[u]!.due.toNat) *
          a0[u]!.weight.toNat) ∧
      (∀ (u : Nat) (_ : u < a0.length), s0.i.toNat ≤ u →
        (s0.t.toNat + tsumFrom s0.i.toNat u fun u => a0[u]!.duration.toNat) + a0[u].duration.toNat < 2 ^ 32) ∧
      (∀ (u : Nat) (_ : u < a0.length), s0.i.toNat ≤ u →
        ((s0.t.toNat + tsumFrom s0.i.toNat u fun u => a0[u]!.duration.toNat) + a0[u].duration.toNat - a0[u].due.toNat) *
          a0[u].weight.toNat < 2 ^ 32) ∧
      (∀ (u : Nat) (_ : u < a0.length), s0.i.toNat ≤ u → (s0.cost.toNat + tsumFrom s0.i.toNat u fun u =>
        ((s0.t.toNat + tsumFrom s0.i.toNat u fun u => a0[u]!.duration.toNat) + a0[u]!.duration.toNat - a0[u]!.due.toNat) *
          a0[u]!.weight.toNat) +
        ((s0.t.toNat + tsumFrom s0.i.toNat u fun u => a0[u]!.duration.toNat) + a0[u].duration.toNat - a0[u].due.toNat) *
          a0[u].weight.toNat < 2 ^ 64) ∧
      p0.len.toNat = a0.length⟫ ⋆
    up (arr p0.ptr a0) ⋆
    plain

/-- The measure of `totalWeightedTardiness.loop8`: the iterations left. -/
@[fsym_inv] def totalWeightedTardiness.loop8.meas (p0 : Zig.Slice) (s : totalWeightedTardinessLocals) : Nat :=
  p0.len.toNat - s.i.toNat

/-- The exit post of `totalWeightedTardiness.loop8`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def totalWeightedTardiness.loop8.post (p0 : Zig.Slice) (s0 : totalWeightedTardinessLocals) (a0 : List Job)
    (r : totalWeightedTardinessExit × totalWeightedTardinessLocals) : FAssn :=
  ⟪r.1 = .br7 ∧ r.2.i.toNat = a0.length ∧ r.2.cost.toNat = s0.cost.toNat + tsumFrom s0.i.toNat r.2.i.toNat fun u =>
        ((s0.t.toNat + tsumFrom s0.i.toNat u fun u => a0[u]!.duration.toNat) + a0[u]!.duration.toNat - a0[u]!.due.toNat) *
          a0[u]!.weight.toNat⟫ ⋆
    up (arr p0.ptr a0) ⋆
    plain

end Basic.Gen.V0_17_1.H_6c696e7578

namespace Basic.CaseContracts.V0_17_1.H_6c696e7578

/-- A job as the public module's. -/
def pub (j : Gen.V0_17_1.H_6c696e7578.Job) : Basic.Job := ⟨j.duration, j.due, j.weight⟩

theorem getElem!_pub (jobs : List Gen.V0_17_1.H_6c696e7578.Job) (u : Nat) :
    (jobs.map pub).toArray[u]! = pub jobs[u]! := by
  by_cases h : u < jobs.length
  · rw [getElem!_pos _ u (by simpa using h), getElem!_pos jobs u h]; simp
  · rw [getElem!_neg _ u (by simpa using h), getElem!_neg jobs u h]; rfl

theorem tardiness_total (P : FAssn) (a b : BitVec 32) :
    FTotalTriple P (StateT.lift (Gen.V0_17_1.H_6c696e7578.tardiness a b) : MemM (BitVec 32))
      (fun r => ⟪r.toNat = a.toNat - b.toNat⟫ ⋆ P) := by
  fsym

theorem weightedTardiness_total (P : FAssn) (j : Gen.V0_17_1.H_6c696e7578.Job) (start : BitVec 32)
    (h1 : start.toNat + j.duration.toNat < 2 ^ 32)
    (h2 : (start.toNat + j.duration.toNat - j.due.toNat) * j.weight.toNat < 2 ^ 32) :
    FTotalTriple P (StateT.lift (Gen.V0_17_1.H_6c696e7578.weightedTardiness j start) : MemM (BitVec 32))
      (fun r => ⟪r.toNat = (start.toNat + j.duration.toNat - j.due.toNat) * j.weight.toNat⟫ ⋆ P) := by
  fsym [tardiness_total]

/-- `totalWeightedTardiness` over a slice that owns `jobs`: the exact weighted tardiness sum, with the bounds of
the public theorem; the jobs are unchanged and the frame `P` stays outside. -/
theorem totalWeightedTardiness_total (P : FAssn) (sl : Slice) (jobs : List Gen.V0_17_1.H_6c696e7578.Job)
    (hlen : sl.len.toNat = jobs.length)
    (hs : jobs.length < 2 ^ 32)
    (ht : tPre (jobs.map pub).toArray jobs.length < 2 ^ 32)
    (hw : ∀ k < jobs.length, jobs[k]!.due.toNat < tPre (jobs.map pub).toArray k + jobs[k]!.duration.toNat →
      wt (jobs.map pub).toArray k < 2 ^ 32) :
    FTotalTriple (up (arr sl.ptr jobs) ⋆ plain ⋆ P) (Gen.V0_17_1.H_6c696e7578.totalWeightedTardiness sl)
      (fun r => ⟪r.toNat = twtPre (jobs.map pub).toArray jobs.length⟫ ⋆ up (arr sl.ptr jobs) ⋆ plain ⋆ P) := by
  have hsize : (jobs.map pub).toArray.size = jobs.length := by simp
  obtain ⟨hd, ht', hc, htotal⟩ := twt_bounds (hsize ▸ hs) (hsize ▸ ht) fun k hk => by
    rw [getElem!_pub]; exact hw k (hsize ▸ hk)
  simp only [hsize, getElem!_pub, pub] at hd ht' hc htotal
  -- (each job's bounds at the item that the walk reads)
  have hdur := fun u (h : u < jobs.length) => getElem!_pos jobs u h ▸ hd u h
  have hterm := fun u (h : u < jobs.length) => getElem!_pos jobs u h ▸ ht' u h
  have hcost := fun u (h : u < jobs.length) => getElem!_pos jobs u h ▸ hc u h
  rw [htotal]
  clear hw ht htotal hsize hd ht' hc
  fsym [weightedTardiness_total]

/-! ## Non-vacuity witness: one late job in one block -/

instance : LawfulEnc Gen.V0_17_1.H_6c696e7578.Job :=
  Enc.record_lawful ⟨inferInstance, inferInstance, (inferInstance : LawfulEnc (BitVec 8))⟩ (by decide) fun _ => rfl

theorem arr_job_pre (j : Gen.V0_17_1.H_6c696e7578.Job) :
    Witness.FAdmit (up (arr Witness.p0 [j]) ⋆ plain ⋆ emp) := by
  rw [Auto.sep_emp_eq']
  exact Witness.FAdmit.up_plain (Witness.mem1_arr1 j (by decide +kernel))
    (Witness.mem1_fseq _ _ (by rw [LawfulEnc.size_encode]; decide +kernel))

nonvacuity_witness totalWeightedTardiness_total :=
  ⟨emp, ⟨Witness.p0, 1⟩, [⟨2, 1, 3⟩], rfl, by decide, by decide +kernel, by decide +kernel, arr_job_pre _⟩

end Basic.CaseContracts.V0_17_1.H_6c696e7578

namespace Basic.Gen.V0_16_0.H_6c696e7578

/-- The invariant of `totalWeightedTardiness.loop8`, whose iteration calls: `i` goes up by 1 below the length of `p0`.
`s0` holds the locals and `a0` the items at loop entry. `t` and `cost` go up by their terms of the sums. -/
@[fsym_inv] def totalWeightedTardiness.loop8.inv (p0 : Zig.Slice) (s0 : totalWeightedTardinessLocals) (a0 : List Job)
    (s : totalWeightedTardinessLocals) : FAssn :=
  ⟪s0.i.toNat ≤ s.i.toNat ∧
      s.i.toNat ≤ a0.length ∧
      (s.t.toNat = s0.t.toNat + tsumFrom s0.i.toNat s.i.toNat fun u => a0[u]!.duration.toNat) ∧
      (s.cost.toNat = s0.cost.toNat + tsumFrom s0.i.toNat s.i.toNat fun u =>
        ((s0.t.toNat + tsumFrom s0.i.toNat u fun u => a0[u]!.duration.toNat) + a0[u]!.duration.toNat - a0[u]!.due.toNat) *
          a0[u]!.weight.toNat) ∧
      (∀ (u : Nat) (_ : u < a0.length), s0.i.toNat ≤ u →
        (s0.t.toNat + tsumFrom s0.i.toNat u fun u => a0[u]!.duration.toNat) + a0[u].duration.toNat < 2 ^ 32) ∧
      (∀ (u : Nat) (_ : u < a0.length), s0.i.toNat ≤ u →
        ((s0.t.toNat + tsumFrom s0.i.toNat u fun u => a0[u]!.duration.toNat) + a0[u].duration.toNat - a0[u].due.toNat) *
          a0[u].weight.toNat < 2 ^ 32) ∧
      (∀ (u : Nat) (_ : u < a0.length), s0.i.toNat ≤ u → (s0.cost.toNat + tsumFrom s0.i.toNat u fun u =>
        ((s0.t.toNat + tsumFrom s0.i.toNat u fun u => a0[u]!.duration.toNat) + a0[u]!.duration.toNat - a0[u]!.due.toNat) *
          a0[u]!.weight.toNat) +
        ((s0.t.toNat + tsumFrom s0.i.toNat u fun u => a0[u]!.duration.toNat) + a0[u].duration.toNat - a0[u].due.toNat) *
          a0[u].weight.toNat < 2 ^ 64) ∧
      p0.len.toNat = a0.length⟫ ⋆
    up (arr p0.ptr a0) ⋆
    plain

/-- The measure of `totalWeightedTardiness.loop8`: the iterations left. -/
@[fsym_inv] def totalWeightedTardiness.loop8.meas (p0 : Zig.Slice) (s : totalWeightedTardinessLocals) : Nat :=
  p0.len.toNat - s.i.toNat

/-- The exit post of `totalWeightedTardiness.loop8`: the loop exits with `r`, after all iterations. -/
@[fsym_inv] def totalWeightedTardiness.loop8.post (p0 : Zig.Slice) (s0 : totalWeightedTardinessLocals) (a0 : List Job)
    (r : totalWeightedTardinessExit × totalWeightedTardinessLocals) : FAssn :=
  ⟪r.1 = .br7 ∧ r.2.i.toNat = a0.length ∧ r.2.cost.toNat = s0.cost.toNat + tsumFrom s0.i.toNat r.2.i.toNat fun u =>
        ((s0.t.toNat + tsumFrom s0.i.toNat u fun u => a0[u]!.duration.toNat) + a0[u]!.duration.toNat - a0[u]!.due.toNat) *
          a0[u]!.weight.toNat⟫ ⋆
    up (arr p0.ptr a0) ⋆
    plain

end Basic.Gen.V0_16_0.H_6c696e7578

namespace Basic.CaseContracts.V0_16_0.H_6c696e7578

/-- A job as the public module's. -/
def pub (j : Gen.V0_16_0.H_6c696e7578.Job) : Basic.Job := ⟨j.duration, j.due, j.weight⟩

theorem getElem!_pub (jobs : List Gen.V0_16_0.H_6c696e7578.Job) (u : Nat) :
    (jobs.map pub).toArray[u]! = pub jobs[u]! := by
  by_cases h : u < jobs.length
  · rw [getElem!_pos _ u (by simpa using h), getElem!_pos jobs u h]; simp
  · rw [getElem!_neg _ u (by simpa using h), getElem!_neg jobs u h]; rfl

theorem tardiness_total (P : FAssn) (a b : BitVec 32) :
    FTotalTriple P (StateT.lift (Gen.V0_16_0.H_6c696e7578.tardiness a b) : MemM (BitVec 32))
      (fun r => ⟪r.toNat = a.toNat - b.toNat⟫ ⋆ P) := by
  fsym

theorem weightedTardiness_total (P : FAssn) (j : Gen.V0_16_0.H_6c696e7578.Job) (start : BitVec 32)
    (h1 : start.toNat + j.duration.toNat < 2 ^ 32)
    (h2 : (start.toNat + j.duration.toNat - j.due.toNat) * j.weight.toNat < 2 ^ 32) :
    FTotalTriple P (StateT.lift (Gen.V0_16_0.H_6c696e7578.weightedTardiness j start) : MemM (BitVec 32))
      (fun r => ⟪r.toNat = (start.toNat + j.duration.toNat - j.due.toNat) * j.weight.toNat⟫ ⋆ P) := by
  fsym [tardiness_total]

/-- `totalWeightedTardiness` over a slice that owns `jobs`: the exact weighted tardiness sum, with the bounds of
the public theorem; the jobs are unchanged and the frame `P` stays outside. -/
theorem totalWeightedTardiness_total (P : FAssn) (sl : Slice) (jobs : List Gen.V0_16_0.H_6c696e7578.Job)
    (hlen : sl.len.toNat = jobs.length)
    (hs : jobs.length < 2 ^ 32)
    (ht : tPre (jobs.map pub).toArray jobs.length < 2 ^ 32)
    (hw : ∀ k < jobs.length, jobs[k]!.due.toNat < tPre (jobs.map pub).toArray k + jobs[k]!.duration.toNat →
      wt (jobs.map pub).toArray k < 2 ^ 32) :
    FTotalTriple (up (arr sl.ptr jobs) ⋆ plain ⋆ P) (Gen.V0_16_0.H_6c696e7578.totalWeightedTardiness sl)
      (fun r => ⟪r.toNat = twtPre (jobs.map pub).toArray jobs.length⟫ ⋆ up (arr sl.ptr jobs) ⋆ plain ⋆ P) := by
  have hsize : (jobs.map pub).toArray.size = jobs.length := by simp
  obtain ⟨hd, ht', hc, htotal⟩ := twt_bounds (hsize ▸ hs) (hsize ▸ ht) fun k hk => by
    rw [getElem!_pub]; exact hw k (hsize ▸ hk)
  simp only [hsize, getElem!_pub, pub] at hd ht' hc htotal
  -- (each job's bounds at the item that the walk reads)
  have hdur := fun u (h : u < jobs.length) => getElem!_pos jobs u h ▸ hd u h
  have hterm := fun u (h : u < jobs.length) => getElem!_pos jobs u h ▸ ht' u h
  have hcost := fun u (h : u < jobs.length) => getElem!_pos jobs u h ▸ hc u h
  rw [htotal]
  clear hw ht htotal hsize hd ht' hc
  fsym [weightedTardiness_total]

/-! ## Non-vacuity witness: one late job in one block -/

instance : LawfulEnc Gen.V0_16_0.H_6c696e7578.Job :=
  Enc.record_lawful ⟨inferInstance, inferInstance, (inferInstance : LawfulEnc (BitVec 8))⟩ (by decide) fun _ => rfl

theorem arr_job_pre (j : Gen.V0_16_0.H_6c696e7578.Job) :
    Witness.FAdmit (up (arr Witness.p0 [j]) ⋆ plain ⋆ emp) := by
  rw [Auto.sep_emp_eq']
  exact Witness.FAdmit.up_plain (Witness.mem1_arr1 j (by decide +kernel))
    (Witness.mem1_fseq _ _ (by rw [LawfulEnc.size_encode]; decide +kernel))

nonvacuity_witness totalWeightedTardiness_total :=
  ⟨emp, ⟨Witness.p0, 1⟩, [⟨2, 1, 3⟩], rfl, by decide, by decide +kernel, by decide +kernel, arr_job_pre _⟩

end Basic.CaseContracts.V0_16_0.H_6c696e7578
