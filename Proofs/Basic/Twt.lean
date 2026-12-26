import Proofs.Basic.Proofs

/-!
# Proof about `examples/basic/basic.zig`'s `totalWeightedTardiness`

`tPre jobs k` is the sum of the first `k` job durations.
`wt jobs k` is the weighted tardiness of job `k`, given the jobs before it set the start time.
`twtPre jobs k` is the sum of `wt` over the first `k` jobs.
-/

open Basic
open scoped Zig

/-- Sum of the first `k` job durations, as a natural number. -/
def tPre (jobs : Array Job) (k : Nat) : Nat :=
  (((jobs.toList.take k).map Job.duration).map BitVec.toNat).sum

/-- Weighted tardiness of job `k`, given the jobs before it. -/
def wt (jobs : Array Job) (k : Nat) : Nat :=
  (tPre jobs k + jobs[k]!.duration.toNat - jobs[k]!.due.toNat) * jobs[k]!.weight.toNat

/-- Sum of weighted tardiness of the first `k` jobs. -/
def twtPre (jobs : Array Job) (k : Nat) : Nat :=
  ((List.range k).map (wt jobs)).sum

/-- `tPre` as the sum of the generated invariant (`Proofs/Basic/Inv.lean`), over the jobs by index. -/
theorem tPre_eq (jobs : Array Job) {k : Nat} (hk : k ≤ jobs.size) :
    tPre jobs k = Zig.tsum k (fun u => jobs[u]!.duration.toNat) := by
  rw [Zig.tsum_items (fun j => j.duration.toNat) jobs hk, tPre, List.map_map]
  rfl

/-- `wt` as the term of the generated invariant: `0` for a job that is not late. -/
theorem wt_eq (jobs : Array Job) {k : Nat} (hk : k < jobs.size) :
    wt jobs k = if jobs[k]!.due.toNat < Zig.tsum k (fun u => jobs[u]!.duration.toNat) + jobs[k]!.duration.toNat then
      (Zig.tsum k (fun u => jobs[u]!.duration.toNat) + jobs[k]!.duration.toNat - jobs[k]!.due.toNat) *
        jobs[k]!.weight.toNat else 0 := by
  rw [wt, tPre_eq jobs (Nat.le_of_lt hk)]
  split
  · rfl
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_mul]

/-- `totalWeightedTardiness` in the full-state logic: `fsym` walks the function and its callees, with the
loop invariant that `air2lean-invgen` generated (`Proofs/Basic/Inv.lean`: the start time and the cost
as sums over the jobs so far, the cost's term over the start time's sum); the frame `P` stays outside. -/
theorem totalWeightedTardiness_total (P : Zig.FAssn) (jobs : Array Job)
    (hs : jobs.size < 2 ^ 32)
    (ht : tPre jobs jobs.size < 2 ^ 32)
    (hw : ∀ k < jobs.size, jobs[k]!.due.toNat < tPre jobs k + jobs[k]!.duration.toNat →
      wt jobs k < 2 ^ 32) :
    Zig.FTotalTriple P (StateT.lift (totalWeightedTardiness jobs) : Zig.MemM (BitVec 64))
      (fun r => ⟪r.toNat = twtPre jobs jobs.size⟫ ⋆ P) := by
  -- (the terms fit, and so does each sum where the loop adds one)
  have hlt : ∀ u < jobs.size, wt jobs u < 2 ^ 32 := fun u hu => by
    by_cases h : jobs[u]!.due.toNat < tPre jobs u + jobs[u]!.duration.toNat
    · exact hw u hu h
    · rw [wt, Nat.sub_eq_zero_of_le (by omega), Nat.zero_mul]; decide
  have hdur : ∀ u (h : u < jobs.size), Zig.tsum u (fun u => jobs[u]!.duration.toNat) + jobs[u].duration.toNat < 2 ^ 32 :=
    fun u h => by
      have := Zig.tsum_add_le (g := fun u => jobs[u]!.duration.toNat) h
      rw [tPre_eq jobs (Nat.le_refl _)] at ht
      simp only [getElem!_pos jobs u h] at this
      omega
  have hterm : ∀ u (h : u < jobs.size),
      jobs[u].due.toNat < Zig.tsum u (fun u => jobs[u]!.duration.toNat) + jobs[u].duration.toNat →
      (Zig.tsum u (fun u => jobs[u]!.duration.toNat) + jobs[u].duration.toNat - jobs[u].due.toNat) *
        jobs[u].weight.toNat < 2 ^ 32 := fun u h hd => by
    have := hlt u h
    rw [wt_eq jobs h, getElem!_pos jobs u h, ite_eq_left hd] at this
    exact this
  have hsum : ∀ u ≤ jobs.size, Zig.tsum u (wt jobs) = Zig.tsum u (fun u =>
      if jobs[u]!.due.toNat < Zig.tsum u (fun u => jobs[u]!.duration.toNat) + jobs[u]!.duration.toNat then
        (Zig.tsum u (fun u => jobs[u]!.duration.toNat) + jobs[u]!.duration.toNat - jobs[u]!.due.toNat) *
          jobs[u]!.weight.toNat else 0) :=
    fun u hu => Zig.tsum_congr fun v hv => wt_eq jobs (Nat.lt_of_lt_of_le hv hu)
  have hcost : ∀ u (h : u < jobs.size), Zig.tsum u (fun u =>
      if jobs[u]!.due.toNat < Zig.tsum u (fun u => jobs[u]!.duration.toNat) + jobs[u]!.duration.toNat then
        (Zig.tsum u (fun u => jobs[u]!.duration.toNat) + jobs[u]!.duration.toNat - jobs[u]!.due.toNat) *
          jobs[u]!.weight.toNat else 0) +
      (if jobs[u].due.toNat < Zig.tsum u (fun u => jobs[u]!.duration.toNat) + jobs[u].duration.toNat then
        (Zig.tsum u (fun u => jobs[u]!.duration.toNat) + jobs[u].duration.toNat - jobs[u].due.toNat) *
          jobs[u].weight.toNat else 0) < 2 ^ 64 := fun u h => by
    have h1 := Zig.tsum_le_mul (N := u + 1) fun v hv => Nat.le_of_lt (hlt v (by omega))
    rw [Zig.tsum_succ, hsum u (Nat.le_of_lt h), wt_eq jobs h, getElem!_pos jobs u h] at h1
    omega
  have htotal : twtPre jobs jobs.size = Zig.tsum jobs.size _ := hsum _ (Nat.le_refl _)
  rw [htotal]
  clear hw hlt ht hsum htotal
  fsym

/-- `totalWeightedTardiness` never panics when the jobs and every prefix / per-job weighted
tardiness fit in their Zig types, and returns the exact weighted tardiness sum. -/
theorem totalWeightedTardiness_spec (jobs : Array Job)
    (hs : jobs.size < 2 ^ 32)
    (ht : tPre jobs jobs.size < 2 ^ 32)
    (hw : ∀ k < jobs.size, jobs[k]!.due.toNat < tPre jobs k + jobs[k]!.duration.toNat →
      wt jobs k < 2 ^ 32) :
    ∃ r, totalWeightedTardiness jobs = pure r ∧ r.toNat = twtPre jobs jobs.size :=
  Zig.FTotalTriple.result_spec (by
    simpa only [Zig.Auto.sep_emp_eq'] using totalWeightedTardiness_total .emp jobs hs ht hw)

/-! ## Non-vacuity witness: two jobs, the second one late -/

nonvacuity_witness totalWeightedTardiness_total :=
  ⟨Zig.FAssn.emp, #[⟨2, 5, 1⟩, ⟨4, 3, 2⟩], by decide, by decide, by decide, Zig.Witness.FAdmit.of_emp⟩
nonvacuity_witness totalWeightedTardiness_spec := ⟨#[⟨2, 5, 1⟩, ⟨4, 3, 2⟩], by decide, by decide, by decide⟩
