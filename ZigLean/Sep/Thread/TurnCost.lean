import ZigLean.Conc.Logic
import ZigLean.Sep.Core.Turns
import ZigLean.Sep.Inv.TSum
import ZigLean.Sep.Thread.ThreadOwned

/-!
# The turn cost of a protocol whose threads hold their turns

`Proto.cost` and `Proto.due` read from the resources of the threads (`docs/research/C13.md` §Wait
tokens): `part g` is the resource that a thread with the ghost value `g` owns.

* `turnCost part B x` counts the turns (`turns n`, `ZigLean/Sep/Core/Turns.lean`) that all threads
  hold, each `B + 1` times, and adds `min B x`, where `x` is a number that the protocol reads from
  its ghost values. So a thread that gives up one turn pays for its stop and for whatever its step
  does to `x` (`Covered.pay`). A protocol uses `x` for the turns that nobody pays for by a turn of
  his own: a lock counts its waiters there (`ZigLean/Sep/Sync/LockTurns.lean`).
* `dutyDue part` names the threads that hold a duty (`duty ℓ`).

`Proto.Covered` is the part of `Proto.Charged` that compares two stops and does not name the
operation. The contract of a composite operation gives it to its caller.

The client's resource holds its turns as `r.addTurns n`: a caller pays by going on with
`r.addTurns k`, `k < n` (`EUpd.addTurns_drop`). Nobody goes the other way (`EUpd.atMost`).
-/

namespace Zig

open Conc FAssn

/-! ## The turns of a resource -/

/-- The turns that `r` holds. -/
def Res.turns (r : Res) : Nat := r.gh.ac.frag .turn

/-- `r` with `n` more turns. -/
def Res.addTurns (r : Res) (n : Nat) : Res :=
  ⟨r.heap, r.know, r.gh.add (Ghost.ofAC (ACell.fragAt .turn n))⟩

@[simp] theorem Res.turns_addTurns (r : Res) (n : Nat) : (r.addTurns n).turns = r.turns + n := by
  simp [Res.turns, Res.addTurns, Ghost.ofAC]

theorem Res.turns_rsum (r₁ r₂ : Res) : (rsum r₁ r₂).turns = r₁.turns + r₂.turns := by
  simp [Res.turns]

/-- The plain mode holds no turns. -/
theorem plain_turns {r : Res} (h : plain r) : r.turns = 0 := by
  obtain ⟨_, _, -, rfl, ⟨-, -, h₁⟩, ⟨-, -, h₂⟩⟩ := h
  simp [Res.turns, h₁, h₂, Ghost.ofAC, ACell.fragAt]

@[simp] theorem Res.addTurns_zero (r : Res) : r.addTurns 0 = r := by
  show Res.mk _ _ (r.gh.add (Ghost.ofAC (ACell.fragAt .turn 0))) = r
  rw [ACell.fragAt_zero, show Ghost.ofAC ACell.unit = Ghost.unit from rfl, Ghost.add_unit]

@[simp] theorem Res.addTurns_unmetered (r : Res) (n : Nat) :
    (r.addTurns n).gh.ac.frag .unmetered = r.gh.ac.frag .unmetered := by
  simp [Res.addTurns, Ghost.ofAC, ACell.fragAt]

@[simp] theorem Res.excl_addTurns (r : Res) (n : Nat) : (r.addTurns n).excl = r.excl :=
  Res.excl_addGh

@[simp] theorem Res.shared_addTurns (r : Res) (n : Nat) : (r.addTurns n).shared = r.shared :=
  Res.shared_addGh

theorem Res.addTurns_sep (r : Res) (n : Nat) : ((fun r' => r' = r) ⋆ Zig.turns n) (r.addTurns n) :=
  sep_fragOwn_intro (R := fun r' => r' = r) rfl .turn n

theorem Res.addTurns_of {A : FAssn} {r : Res} (h : A r) (n : Nat) :
    (A ⋆ Zig.turns n) (r.addTurns n) :=
  sep_mono_left (fun r' (e : r' = r) => e ▸ h) (r.addTurns_sep n)

theorem Res.eq_addTurns {r r' : Res} {n : Nat} (h : ((fun r' => r' = r) ⋆ Zig.turns n) r') :
    r' = r.addTurns n := by
  obtain ⟨_, r₂, -, rfl, rfl, h1, h2, h3⟩ := h
  simp [Res.addTurns, h1, h2, h3, FHeap.union_empty, Know.union_none]

@[simp] theorem Res.addTurns_plain {r : Res} {n : Nat} : (r.addTurns n).Plain ↔ r.Plain := by
  simp [Res.Plain, Res.addTurns, Ghost.ofAC, ACell.fragAt]

/-- **A thread gives up turns**: how it pays. -/
theorem EUpd.addTurns_drop (r : Res) {k n : Nat} (h : k ≤ n) :
    EUpd (fun r' => r' = r.addTurns n) (fun r' => r' = r.addTurns k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  intro m r₀ rF hh hp hs
  subst hp
  have h1 : (Zig.turns j ⋆ ((fun r' => r' = r) ⋆ Zig.turns k)) (r.addTurns (k + j)) := by
    have h0 := r.addTurns_sep (k + j)
    rw [turns_add] at h0
    exact sep_comm (sep_assoc' h0)
  obtain ⟨r', hh', hq⟩ := EUpd.turns_drop m _ rF hh h1 hs
  exact ⟨r', hh', Res.eq_addTurns hq⟩

/-- **`main` starts with `n` turns**: before the first step nobody holds an authority on turns, so
the start may give `main` as many as its proof needs (`Holds.addFrag`); later nobody makes one
(`FTriple.atMost`). The turn cost at the start counts them (`Proto.returnsFair`). -/
theorem FOwned.addTurns {r rO : Res} {m : Mem} (ho : FOwned (Conc.upd (fun _ => rnil) 0 r) rO m)
    (h1 : m.threads.size = 1) (hr : ∀ L, r.gh.ac.auth .turn L = 0)
    (hO : ∀ L, rO.gh.ac.auth .turn L = 0) (n : Nat) :
    FOwned (Conc.upd (fun _ => rnil) 0 (r.addTurns n)) rO m := by
  obtain ⟨⟨rT, hs, hh⟩, how, hout, hcs, hco, hnc, hnO⟩ := ho
  rw [h1] at hs
  obtain ⟨r₁, r₂, -, rfl, h₁, h₂⟩ := hs
  obtain rfl : r₁ = r := by simpa only [partOf, Conc.upd_self] using h₁
  obtain rfl : r₂ = rnil := by cases r₂; obtain ⟨rfl, rfl, rfl⟩ := h₂; rfl
  replace hh : Holds m (rsum r₁ rnil) rO := hh
  rw [rsum_rnil] at hh
  refine ⟨⟨r₁.addTurns n, ?_, hh.addFrag rfl n fun L hL => ?_⟩, fun u hu => ?_, fun u hu => ?_, hcs,
    hco, fun u => ?_, hnO⟩
  · rw [h1]
    exact ⟨r₁.addTurns n, rnil, FHeap.disjoint_empty _, (rsum_rnil _).symm, by
      rw [partOf, Conc.upd_self], rfl, rfl, rfl⟩
  · simp [hr, hO] at hL
  · obtain rfl : u = 0 := by unfold ThreadId at *; omega
    have := how 0 hu
    rw [Conc.upd_self] at this ⊢
    exact ⟨by rw [Res.excl_addTurns]; exact this.1, by rw [Res.shared_addTurns]; exact this.2⟩
  · rw [Conc.upd_ne _ _ (by unfold ThreadId at *; omega)]
    exact ⟨rfl, rfl, rfl⟩
  · by_cases hu : u = 0
    · subst hu
      have := hnc 0
      rw [Conc.upd_self] at this ⊢
      intro v; simpa [Res.addTurns, Ghost.ofAC, ACell.fragAt] using this v
    · have := hnc u
      rwa [Conc.upd_ne _ _ hu] at this ⊢

namespace Conc.Proto

variable {Tgt γ : Type} {P : Proto Tgt γ} {t : ThreadId} {op : SyncOp Tgt} {N : Nat}
  {G : ThreadId → γ} {g : γ}

/-! ## A stop, without its operation -/

variable (P) in
/-- Thread `t`, resumed with the ghost values `G`, may stop with the ghost value `g`, in a program of
`N` threads: the stop costs a turn, or it is excused (`Proto.Charged` without the operation). -/
def Covered (t : ThreadId) (N : Nat) (G : ThreadId → γ) (g : γ) : Prop :=
  ∀ cr, P.cost = some cr → 1 ≤ cr N (upd G t g) ∧
    (cr N (upd G t g) + 1 ≤ cr N G ∨ cr N (upd G t g) ≤ cr N G ∧ P.Excused t N G (upd G t g))

theorem Covered.of_none (h : P.cost = none) : P.Covered t N G g := fun _ hc => by
  rw [h] at hc; cases hc

variable (P) in
/-- The part `r` holds at most the turns of the part `r'`, in a protocol that counts them. A
definition, not a disjunction in place: `fsym` splits a disjunction in the context, and a client's
walk is the same with and without a turn cost. -/
def TurnsLe (r r' : Res) : Prop := P.cost = none ∨ r.turns ≤ r'.turns

/-- A covered stop is charged, at an operation that reserves nothing. -/
theorem Covered.charged (h : P.Covered t N G g)
    (hok : ∀ cr, P.cost = some cr → P.StopOk cr t op g 0) : P.Charged t op N G g := fun cr hc =>
  ⟨0, hok cr hc, (h cr hc).1, (h cr hc).2⟩

/-- **A memory step has no stop**, so it pays nothing: a protocol with a turn cost proves it as the
same protocol without one, if it always ends (`none`, a missing turn, is an outcome that only the
protocol without a cost allows). -/
theorem WP.liftMem_uncharged {α : Type} {x : MemM α} {Q : α → (ThreadId → γ) → Mem → Nat → Prop}
    {G : ThreadId → γ} {m : Mem} {n : Nat} (hx : (x.run m).run ≠ none)
    (h : ({ P with cost := none } : Proto Tgt γ).WP t (ConcM.liftMem x : ConcM Tgt α) Q G m n) :
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m n := by
  unfold WP at h ⊢
  have e : (ConcM.liftMem x : ConcM Tgt α) n m = .leaf (x.run m).run := rfl
  rw [e] at h ⊢
  rcases hr : (x.run m).run with _ | _ | ⟨b, m'⟩
  · exact absurd hr hx
  · rw [hr] at h; simpa only [Safe] using h
  · rw [hr] at h; simpa only [Safe] using h

/-! ## The cost and the due threads from the resources -/

/-- The turn cost (module doc). -/
def turnCost (part : γ → Res) (B : Nat) (x : Nat → (ThreadId → γ) → Nat) (N : Nat)
    (G : ThreadId → γ) : Nat :=
  1 + (B + 1) * tsum N (fun u => (part (G u)).turns) + Min.min B (x N G)

/-- The threads that hold a duty. -/
def dutyDue (part : γ → Res) (G : ThreadId → γ) (u : ThreadId) : Prop :=
  ∃ ℓ, 0 < (part (G u)).gh.ac.frag (.duty ℓ)

variable {part : γ → Res} {B : Nat} {x : Nat → (ThreadId → γ) → Nat}

theorem one_le_turnCost : 1 ≤ turnCost part B x N G := by unfold turnCost; omega

/-- The turns of all threads when thread `t`'s change. -/
theorem tsum_turns (ht : t < N) (g : γ) :
    tsum N (fun u => (part (upd G t g u)).turns) + (part (G t)).turns =
      tsum N (fun u => (part (G u)).turns) + (part g).turns := by
  have := tsum_upd (g := fun u => (part (G u)).turns) (g' := fun u => (part (upd G t g u)).turns) ht
    fun u hu => by rw [upd_ne _ _ hu]
  simpa only [upd_self] using this

/-- `j + 1` turns given up pay for a stop and `j (B + 1)` more. -/
theorem turnCost_pay (ht : t < N) {j : Nat} (h : (part g).turns + j + 1 ≤ (part (G t)).turns) :
    turnCost part B x N (upd G t g) + (B + 1) * j + 1 ≤ turnCost part B x N G := by
  have hs := tsum_turns (part := part) (G := G) ht g
  have := Nat.mul_le_mul_left (B + 1) (show tsum N (fun u => (part (upd G t g u)).turns) + j + 1 ≤
    tsum N (fun u => (part (G u)).turns) by omega)
  rw [Nat.mul_add, Nat.mul_add] at this
  unfold turnCost
  omega

theorem turnCost_le (ht : t < N) (h : (part g).turns ≤ (part (G t)).turns) {a : Nat}
    (hx : Min.min B (x N (upd G t g)) + a ≤ Min.min B (x N G)) :
    turnCost part B x N (upd G t g) + a ≤ turnCost part B x N G := by
  have hs := tsum_turns (part := part) (G := G) ht g
  have := Nat.mul_le_mul_left (B + 1) (show tsum N (fun u => (part (upd G t g u)).turns) ≤
    tsum N (fun u => (part (G u)).turns) by omega)
  unfold turnCost
  omega

/-- **A thread pays for a stop with a turn.** -/
theorem Covered.pay (hc : P.cost = some (turnCost part B x)) (ht : t < N)
    (h : (part g).turns + 1 ≤ (part (G t)).turns) : P.Covered t N G g := fun cr hcr => by
  rw [hc] at hcr; cases hcr
  exact ⟨one_le_turnCost, .inl (by have := turnCost_pay (B := B) (x := x) ht (j := 0) h; omega)⟩

/-- A stop that makes the number `x` smaller costs the thread no turn. -/
theorem Covered.of_lt (hc : P.cost = some (turnCost part B x)) (ht : t < N)
    (h : (part g).turns ≤ (part (G t)).turns)
    (hx : Min.min B (x N (upd G t g)) + 1 ≤ Min.min B (x N G)) : P.Covered t N G g := fun cr hcr => by
  rw [hc] at hcr; cases hcr
  exact ⟨one_le_turnCost, .inl (turnCost_le ht h hx)⟩

/-- **A thread is excused** while another thread `u` is due; the due threads are read from each
thread's own ghost value (`D`). -/
theorem Covered.excuse (hc : P.cost = some (turnCost part B x)) {D : γ → Prop}
    (hd : ∀ G u, P.Due G u ↔ D (G u)) (ht : t < N) (h : (part g).turns ≤ (part (G t)).turns)
    (hx : Min.min B (x N (upd G t g)) ≤ Min.min B (x N G)) (hnd : ¬ D (G t))
    (hu : ∃ u < N, D (G u)) : P.Covered t N G g := fun cr hcr => by
  rw [hc] at hcr; cases hcr
  have hkeep : ∀ u, P.Due G u → P.Due (upd G t g) u := fun u hu => by
    have hut : u ≠ t := fun e => hnd (e ▸ (hd _ _).mp hu)
    rw [hd, upd_ne _ _ hut]; exact (hd _ _).mp hu
  obtain ⟨u, hu, hdu⟩ := hu
  exact ⟨one_le_turnCost, .inr ⟨turnCost_le (a := 0) ht h hx, fun h => hnd ((hd _ _).mp h),
    fun u _ => hkeep u, u, hu, hkeep u ((hd _ _).mpr hdu)⟩⟩

/-- **A thread spawns `tgt`**: it pays one turn for its stop and gives up the `j` turns that the new
thread starts with. -/
theorem Charged.spawn (hc : P.cost = some (turnCost part B x)) {D : γ → Prop}
    (hd : ∀ G u, P.Due G u ↔ D (G u)) (ht : t < N) {tgt : Tgt} {j : Nat}
    (h : (part g).turns + j + 1 ≤ (part (G t)).turns) (hf : ¬ P.fin g)
    (hin : ∀ g₀, P.init tgt g₀ → ¬ P.fin g₀ ∧ (part g₀).turns ≤ j ∧
      ∀ G m, P.inv G m → Min.min B (x (m.threads.size + 1) (upd G m.threads.size g₀)) ≤
        Min.min B (x m.threads.size G)) :
    P.Charged t (.spawn tgt) N G g := fun cr hcr => by
  rw [hc] at hcr; cases hcr
  refine ⟨(B + 1) * j, ⟨hf, fun g₀ hg₀ => ?_⟩, one_le_turnCost, .inl (turnCost_pay ht h)⟩
  obtain ⟨hf₀, hj, hx⟩ := hin g₀ hg₀
  refine ⟨hf₀, fun G m _ hi => ⟨?_, fun u hu hdu => ?_⟩⟩
  · have hs : tsum (m.threads.size + 1) (fun u => (part (upd G m.threads.size g₀ u)).turns) =
        tsum m.threads.size (fun u => (part (G u)).turns) + (part g₀).turns := by
      rw [tsum_succ, upd_self]
      exact congrArg (· + _) (tsum_congr fun u hu => by rw [upd_ne _ _ (Nat.ne_of_lt hu)])
    have := Nat.mul_le_mul_left (B + 1) hj
    have hx := hx G m hi
    unfold turnCost
    rw [hs, Nat.mul_add]
    omega
  · rw [hd, upd_ne _ _ (Nat.ne_of_lt hu)]; exact (hd _ _).mp hdu

/-- **A thread ends** and pays a turn. -/
theorem EndCharged.pay (hc : P.cost = some (turnCost part B x)) (ht : t < N)
    (h : (part g).turns + 1 ≤ (part (G t)).turns) : P.EndCharged t N G g := fun cr hcr => by
  rw [hc] at hcr; cases hcr
  exact ⟨one_le_turnCost, by have := turnCost_pay (B := B) (x := x) ht (j := 0) h; omega⟩

end Conc.Proto

end Zig
