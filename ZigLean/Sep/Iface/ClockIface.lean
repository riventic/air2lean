import ZigLean.Sep.Iface.Dispatch
import ZigLean.Sep.Fsym.AutoAttr

/-!
# A clock whose monotone clocks do not go back (`std.Io`'s slot `now`)

`clockReadPre`/`clockReadPost`/`clockReadIn` (`Dispatch.lean`) say that a clock read returns some
timestamp in the clock's range and keeps the implementation's state. `clockOrdPre`/`clockOrdPost` say
more, for a caller that compares or subtracts timestamps:

* **Order.** The implementation's state is `R lo`: no later read of a monotone clock `k` gives less
  than `lo k` nanoseconds. A read of `k` gives at least `lo k`, and leaves a state `R lo'` that no
  later read of `k` goes below what it gave. For a clock that is not `mono` (a wall clock, which can be
  set) the contract gives no order, so no caller can use one.
* **Clocks.** The contract is about the clocks in `D`. An implementation that has no model of one (the
  CPU clocks of `Io.Threaded`, OSK-01) leaves it out, and a caller proves `D k` for the clock it reads.

`K` (the clocks), `T` (the timestamps), `ns : T → Int` (their nanoseconds), `mono` and the ranges `V`
are parameters. A contract with order is one without at the same clocks (`clockReadOn_of_ord`):
`clockReadOn` is `clockReadPre` for the clocks in `D`, and `clockReadPre` when `D` is every clock.
-/

namespace Zig

open FAssn

variable {Tgt C K T : Type}

/-- The precondition of a clock read at the call's arguments `a` (the context and the clock): the
clock is one of `D`, and the monotone clocks are at `lo` or later. -/
def clockOrdPre (D : K → Prop) (ctx : C) (R : (K → Int) → FAssn) (lo : K → Int) (a : C × K) : FAssn :=
  ⟪a.1 = ctx ∧ D a.2⟫ ⋆ R lo

/-- The postcondition of a clock read that gave `v`: the clock's range, and the order of the monotone
clocks (module doc). -/
def clockOrdPost (mono : K → Prop) (ns : T → Int) (V : K → Int → Prop) (R : (K → Int) → FAssn)
    (lo : K → Int) (a : C × K) (v : T) : FAssn :=
  FAssn.ex fun lo' : K → Int =>
    ⟪V a.2 (ns v) ∧ (mono a.2 → lo a.2 ≤ ns v ∧ ns v ≤ lo' a.2) ∧ ∀ k, mono k → lo k ≤ lo' k⟫ ⋆ R lo'

section

variable {D mono : K → Prop} {ns : T → Int} {V : K → Int → Prop} {ctx : C} {R : (K → Int) → FAssn}
  {now : C × K → ConcM Tgt T}

/-- The step of the contract at a monotone clock (an `fsym` rule: `fsym [FnSpec.clockOrd h k hD hm]`):
the read is not below the state's bound, which becomes at least the read. -/
theorem FnSpec.clockOrd (h : ∀ lo, FnSpec (clockOrdPre D ctx R lo) (clockOrdPost mono ns V R lo) now)
    (k : K) (hD : D k) (hm : mono k) (lo : K → Int) :
    CTriple (R lo) (now (ctx, k)) (fun v => FAssn.ex fun lo' : K → Int =>
      ⟪V k (ns v) ∧ lo k ≤ ns v ∧ ns v ≤ lo' k⟫ ⋆ R lo') :=
  (((h lo).call (ctx, k)).pre fun _ hr => sep_lift.2 ⟨⟨rfl, hD⟩, hr⟩).post fun _ _ ⟨lo', hr⟩ =>
    let ⟨⟨hV, ho, _⟩, hr⟩ := sep_lift.1 hr
    ⟨lo', sep_lift.2 ⟨⟨hV, ho hm⟩, hr⟩⟩

/-- The step of the contract at any clock of `D`: a value in the clock's range, no order. -/
theorem FnSpec.clockOrd_any (h : ∀ lo, FnSpec (clockOrdPre D ctx R lo) (clockOrdPost mono ns V R lo) now)
    (k : K) (hD : D k) (lo : K → Int) :
    CTriple (R lo) (now (ctx, k)) (fun v => FAssn.ex fun lo' : K → Int => ⟪V k (ns v)⟫ ⋆ R lo') :=
  (((h lo).call (ctx, k)).pre fun _ hr => sep_lift.2 ⟨⟨rfl, hD⟩, hr⟩).post fun _ _ ⟨lo', hr⟩ =>
    let ⟨⟨hV, _⟩, hr⟩ := sep_lift.1 hr
    ⟨lo', sep_lift.2 ⟨hV, hr⟩⟩

end

/-! ## No order, at the clocks of `D` -/

/-- The precondition of a clock read without order (`clockReadPre`) of a clock of `D`. -/
def clockReadOn (D : K → Prop) (ctx : C) (R : FAssn) (a : C × K) : FAssn := ⟪a.1 = ctx ∧ D a.2⟫ ⋆ R

section

variable {D : K → Prop} {ctx : C} {R : FAssn} {W : K → T → Prop} {now : C × K → ConcM Tgt T}

/-- The step of the contract at a clock of `D`: a timestamp in the clock's range. -/
theorem FnSpec.clockReadOn (h : FnSpec (clockReadOn D ctx R) (Zig.clockReadIn W R) now) (k : K)
    (hD : D k) : CTriple R (now (ctx, k)) (fun v => ⟪W k v⟫ ⋆ R) :=
  (h.call (ctx, k)).pre fun _ hr => sep_lift.2 ⟨⟨rfl, hD⟩, hr⟩

/-- At every clock the contract is the one of `clockReadPre`. -/
theorem clockReadOn_every (hD : ∀ k, D k) :
    (clockReadOn D ctx R : C × K → FAssn) = clockReadPre ctx R := by
  funext a
  simp only [clockReadOn, clockReadPre, hD, and_true]

/-- A function that answers every clock answers those of `D`. -/
theorem clockReadOn_of_pre {Q : C × K → T → FAssn} (h : FnSpec (clockReadPre ctx R) Q now) :
    FnSpec (clockReadOn D ctx R) Q now := fun a =>
  (h a).pre fun _ hr => let ⟨⟨hc, _⟩, hr⟩ := sep_lift.1 hr; sep_lift.2 ⟨hc, hr⟩

variable {mono : K → Prop} {ns : T → Int} {V : K → Int → Prop} {R : (K → Int) → FAssn}

/-- **A clock with order is a clock without**, at the same clocks. -/
theorem clockReadOn_of_ord
    (h : ∀ lo, FnSpec (clockOrdPre D ctx R lo) (clockOrdPost mono ns V R lo) now) :
    FnSpec (clockReadOn D ctx (FAssn.ex R)) (clockReadIn (fun k v => V k (ns v)) (FAssn.ex R)) now := by
  rintro ⟨c, k⟩
  refine CTriple.lift fun ⟨hc, hD⟩ => CTriple.ex fun lo => ?_
  cases hc
  exact (FnSpec.clockOrd_any h k hD lo).post fun _ _ ⟨lo', hr⟩ =>
    let ⟨hV, hr⟩ := sep_lift.1 hr
    sep_lift.2 ⟨hV, lo', hr⟩

/-- A clock with order at every clock is a clock of `clockReadPre`. -/
theorem clockReadIn_of_ord
    (h : ∀ lo, FnSpec (clockOrdPre D ctx R lo) (clockOrdPost mono ns V R lo) now) (hD : ∀ k, D k) :
    FnSpec (clockReadPre ctx (FAssn.ex R)) (clockReadIn (fun k v => V k (ns v)) (FAssn.ex R)) now :=
  clockReadOn_every hD ▸ clockReadOn_of_ord h

end

end Zig
