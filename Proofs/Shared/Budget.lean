import ZigLean.Sep.Iface.ClockIface

/-!
# A solver under a deadline: the contracts, and what a verdict says

A budgeted solver reads a clock before every step and stops at the first read at or past the deadline,
at an answer, or after `cap` rounds. Its caller hands it two operations it knows only by contract: the
clock's read and the solver's step. Both contracts are a `Model`: ghost states, what the operation owns
in each, and its steps as a relation, so an operation may be nondeterministic. A program's proofs are
for every model of each.

`Run` is what the rounds without an answer did, and `Post` what a verdict says:
* `solved`: a step from a reached state gave the answer, after a read **below** the deadline;
* `expired`: a read was **at or past** the deadline, and no step was done after it;
* `capped`: `cap` rounds without an answer, each after a read below the deadline.

`Wait` says what a round's end may do to the clock: nothing for a solver that does not pause (`Eq`),
some reads for one that waits with a timeout (`Reach`).

* **A clock that does not go back** (`Ordered`): no step is done once the clock's bound is at the
  deadline (`Run.lt_deadline`). A clock with the order contract of `ClockIface.lean` is one
  (`ofOrd_spec`, `ofOrd_ordered`).
* **A clock that reaches the deadline** (`Counted`: its reads are a sequence): with a read at or past
  the deadline among the first `cap`, the verdict is an answer or a timeout (`Post.decided`).
-/

namespace Zig.Budget

open FAssn

variable {Tgt A σ κ α T K C : Type}

/-! ## The contracts -/

/-- An operation over the ghost states `σ`: what it owns in a state, and its steps. `Step s a s'` is a
step from `s` to `s'` that returns `a`. -/
structure Model (σ α : Type) where
  own : σ → FAssn
  Step : σ → α → σ → Prop

/-- The precondition of the operation, called with `arg`, in the state `s`. -/
def stepPre (M : Model σ α) (arg : A) (s : σ) (a : A) : FAssn := ⟪a = arg⟫ ⋆ M.own s

/-- **What the operation promises**: a step of `M` from the state `s`. -/
def stepPost (M : Model σ α) (s : σ) (_ : A) (v : α) : FAssn :=
  FAssn.ex fun s' => ⟪M.Step s v s'⟫ ⋆ M.own s'

/-- The states of a clock that some reads lead to. -/
inductive Reach (Read : κ → T → κ → Prop) (c : κ) : κ → Prop
  | refl : Reach Read c c
  | tail {c₁ t c₂} : Reach Read c c₁ → Read c₁ t c₂ → Reach Read c c₂

/-! ## The runs of a solver under a deadline -/

section Runs

variable (Wait : κ → κ → Prop) (Read : κ → T → κ → Prop) (Step : σ → Bool → σ → Prop) (ns : T → Int)
  (deadline : Int) (c : κ) (s : σ)

/-- `Run … c s n c' s'`: `n` rounds without an answer from the clock's state `c` and the solver's `s`,
each a read below the deadline, a step, and `Wait`. -/
inductive Run : Nat → κ → σ → Prop
  | start : Run 0 c s
  | step {n c₁ t c₂ c₃ s₁ s₂} : Run n c₁ s₁ → Read c₁ t c₂ → ns t < deadline → Step s₁ false s₂ →
      Wait c₂ c₃ → Run (n + 1) c₃ s₂

/-- What the solver under a deadline decided. -/
inductive Outcome
  | solved
  | expired
  | capped

/-- What a verdict says (module doc) about the states it leaves. In `solved` and `expired`, `t` is the
last read. -/
inductive Post (cap : Nat) : Outcome → κ → σ → Prop
  | solved {n c₁ t c₂ s₁ s₂} : Run Wait Read Step ns deadline c s n c₁ s₁ → n < cap → Read c₁ t c₂ →
      ns t < deadline → Step s₁ true s₂ → Post cap .solved c₂ s₂
  | expired {n c₁ t c₂ s₁} : Run Wait Read Step ns deadline c s n c₁ s₁ → n < cap → Read c₁ t c₂ →
      deadline ≤ ns t → Post cap .expired c₂ s₁
  | capped {c₁ s₁} : Run Wait Read Step ns deadline c s cap c₁ s₁ → Post cap .capped c₁ s₁

end Runs

section Lemmas

variable {Wait : κ → κ → Prop} {Read : κ → T → κ → Prop} {Step : σ → Bool → σ → Prop} {ns : T → Int}
  {deadline : Int} {c c₁ c₂ c₃ : κ} {s s₁ s₂ : σ} {t : T} {n m cap : Nat}

/-! The introduction rules, for `fsym` (counts up to arithmetic, a step's answer as the branch on it
states it). -/

@[fsym] theorem Run.zero (hn : n = 0) : Run Wait Read Step ns deadline c s n c s := hn ▸ .start

@[fsym] theorem Run.succ {a : Bool} (h : Run Wait Read Step ns deadline c s n c₁ s₁)
    (hr : Read c₁ t c₂) (hs : Step s₁ a s₂) (ha : ¬a = true) (hd : ns t < deadline)
    (hw : Wait c₂ c₃) (hm : m = n + 1) : Run Wait Read Step ns deadline c s m c₃ s₂ :=
  hm ▸ .step h hr hd (Bool.eq_false_iff.2 ha ▸ hs) hw

@[fsym] theorem Post.of_solved (h : Run Wait Read Step ns deadline c s n c₁ s₁) (hr : Read c₁ t c₂)
    (hs : Step s₁ true s₂) (hn : n < cap) (hd : ns t < deadline) :
    Post Wait Read Step ns deadline c s cap .solved c₂ s₂ := .solved h hn hr hd hs

@[fsym] theorem Post.of_expired (h : Run Wait Read Step ns deadline c s n c₁ s₁) (hr : Read c₁ t c₂)
    (hn : n < cap) (hd : deadline ≤ ns t) : Post Wait Read Step ns deadline c s cap .expired c₂ s₁ :=
  .expired h hn hr hd

@[fsym] theorem Post.of_capped (h : Run Wait Read Step ns deadline c s n c₁ s₁) (hn : n = cap) :
    Post Wait Read Step ns deadline c s cap .capped c₁ s₁ := .capped (hn ▸ h)

/-! The verdict `capped` at the cap `n` says that `n` rounds gave no answer. So the statement of a solver at the
number of rounds done is the state of its loop, and these are its laws: no round, one more, and the verdict that a
round from there gives. -/

@[fsym] theorem Post.none (hn : n = 0) : Post Wait Read Step ns deadline c s n .capped c s := .capped (.zero hn)

@[fsym] theorem Post.more {a : Bool} (h : Post Wait Read Step ns deadline c s n .capped c₁ s₁)
    (hr : Read c₁ t c₂) (hs : Step s₁ a s₂) (ha : ¬a = true) (hd : ns t < deadline)
    (hw : Wait c₂ c₃) (hm : m = n + 1) : Post Wait Read Step ns deadline c s m .capped c₃ s₂ := by
  cases h with | capped h => exact .capped (h.succ hr hs ha hd hw hm)

@[fsym] theorem Post.then_solved (h : Post Wait Read Step ns deadline c s n .capped c₁ s₁) (hr : Read c₁ t c₂)
    (hs : Step s₁ true s₂) (hn : n < cap) (hd : ns t < deadline) :
    Post Wait Read Step ns deadline c s cap .solved c₂ s₂ := by
  cases h with | capped h => exact .solved h hn hr hd hs

@[fsym] theorem Post.then_expired (h : Post Wait Read Step ns deadline c s n .capped c₁ s₁) (hr : Read c₁ t c₂)
    (hn : n < cap) (hd : deadline ≤ ns t) : Post Wait Read Step ns deadline c s cap .expired c₂ s₁ := by
  cases h with | capped h => exact .expired h hn hr hd

@[fsym] theorem Post.at_cap (h : Post Wait Read Step ns deadline c s n .capped c₁ s₁) (hn : n = cap) :
    Post Wait Read Step ns deadline c s cap .capped c₁ s₁ := hn ▸ h

/-! ### A clock that does not go back -/

/-- No read is below the bound of the state before it, nor above the bound of the state after it. -/
def Ordered (Read : κ → T → κ → Prop) (ns : T → Int) (bound : κ → Int) : Prop :=
  ∀ c t c', Read c t c' → bound c ≤ ns t ∧ ns t ≤ bound c'

variable {bound : κ → Int}

theorem Ordered.reach (h : Ordered Read ns bound) (hr : Reach Read c c₁) : bound c ≤ bound c₁ := by
  induction hr with
  | refl => exact Int.le_refl _
  | tail _ hs ih => have := h _ _ _ hs; omega

/-- The bound never decreases. -/
theorem Run.le (h : Ordered Read ns bound) (hW : ∀ c c', Wait c c' → bound c ≤ bound c')
    (hr : Run Wait Read Step ns deadline c s n c₁ s₁) : bound c ≤ bound c₁ := by
  induction hr with
  | start => exact Int.le_refl _
  | step _ hs _ _ hw ih => have := h _ _ _ hs; have := hW _ _ hw; omega

/-- A step is done only when the clock's bound at the start is below the deadline. -/
theorem Run.lt_deadline (h : Ordered Read ns bound) (hW : ∀ c c', Wait c c' → bound c ≤ bound c')
    (hr : Run Wait Read Step ns deadline c s n c₁ s₁) (hn : n ≠ 0) : bound c < deadline := by
  cases hr with
  | start => exact absurd rfl hn
  | step hr hs hd _ _ => have := hr.le h hW; have := h _ _ _ hs; omega

/-! ### A clock that reaches the deadline -/

/-- The clock's reads are the sequence `obs`, which does not decrease; `idx` is the number of the next. -/
structure Counted (Read : κ → T → κ → Prop) (ns : T → Int) (obs : Nat → Int) (idx : κ → Nat) : Prop where
  read : ∀ c t c', Read c t c' → ns t = obs (idx c) ∧ idx c' = idx c + 1
  mono : ∀ i j, i ≤ j → obs i ≤ obs j

variable {obs : Nat → Int} {idx : κ → Nat}

theorem Counted.reach (h : Counted Read ns obs idx) (hr : Reach Read c c₁) : idx c ≤ idx c₁ := by
  induction hr with
  | refl => exact Nat.le_refl _
  | tail _ hs ih => have := (h.read _ _ _ hs).2; omega

/-- The first `n` reads were below the deadline. -/
theorem Run.reads_below (h : Counted Read ns obs idx) (hW : ∀ c c', Wait c c' → idx c ≤ idx c')
    (hr : Run Wait Read Step ns deadline c s n c₁ s₁) :
    idx c + n ≤ idx c₁ ∧ ∀ k < n, obs (idx c + k) < deadline := by
  induction hr with
  | start => exact ⟨Nat.le_refl _, nofun⟩
  | step _ hs hd _ hw ih =>
    obtain ⟨hv, hi⟩ := h.read _ _ _ hs
    have := hW _ _ hw
    have := ih.1
    rw [hv] at hd
    exact ⟨by omega, fun k hk => Int.lt_of_le_of_lt (h.mono _ _ (by omega)) hd⟩

/-- **The verdict is an answer or a timeout** when one of the clock's next `cap` reads is at or past the
deadline. -/
theorem Post.decided {v : Outcome} (h : Counted Read ns obs idx)
    (hW : ∀ c c', Wait c c' → idx c ≤ idx c') {k : Nat} (hk : k < cap)
    (hd : deadline ≤ obs (idx c + k)) (hp : Post Wait Read Step ns deadline c s cap v c₁ s₁) :
    v ≠ .capped := by
  rintro rfl
  cases hp with
  | capped hr => have := (hr.reads_below h hW).2 k hk; omega

end Lemmas

/-! ## A clock with order -/

/-- The reads of the clock `k` under the contract with order (`clockOrdPost`): the state is the bound of
every clock. -/
def ofOrd (V : K → Int → Prop) (own : (K → Int) → FAssn) (ns : T → Int) (k : K) : Model (K → Int) T where
  own := own
  Step lo t lo' := V k (ns t) ∧ lo k ≤ ns t ∧ ns t ≤ lo' k

theorem ofOrd_ordered {V : K → Int → Prop} {own : (K → Int) → FAssn} {ns : T → Int} {k : K} :
    Ordered (ofOrd V own ns k).Step ns (fun lo => lo k) := fun _ _ _ h => h.2

/-- **A clock with the order contract is a model's clock**, at every monotone clock that the contract
covers. -/
theorem ofOrd_spec {D mono : K → Prop} {ns : T → Int} {V : K → Int → Prop} {ctx : C}
    {R : (K → Int) → FAssn} {now : C × K → ConcM Tgt T}
    (h : ∀ lo, FnSpec (clockOrdPre D ctx R lo) (clockOrdPost mono ns V R lo) now) {k : K} (hD : D k)
    (hm : mono k) (lo : K → Int) :
    FnSpec (stepPre (ofOrd V R ns k) (ctx, k) lo) (stepPost (ofOrd V R ns k) lo) now := by
  rintro a
  refine CTriple.lift fun ha => ?_
  cases ha
  exact FnSpec.clockOrd h k hD hm lo

/-- **A model's clock, as a clock read without order** for a callee: from the state `c` it stays in the
states that reads lead to. -/
theorem clockReadOn_of_model {M : Model κ T} {ns : T → Int} {V : K → Int → Prop} {ctx : C} {k : K}
    {now : C × K → ConcM Tgt T} (h : ∀ c, FnSpec (stepPre M (ctx, k) c) (stepPost M c) now)
    (hV : ∀ c t c', M.Step c t c' → V k (ns t)) (c : κ) :
    FnSpec (clockReadOn (· = k) ctx (FAssn.ex fun c' => ⟪Reach M.Step c c'⟫ ⋆ M.own c'))
      (clockReadIn (fun k t => V k (ns t)) (FAssn.ex fun c' => ⟪Reach M.Step c c'⟫ ⋆ M.own c')) now := by
  rintro ⟨x, j⟩
  refine CTriple.lift fun ⟨hx, hj⟩ => CTriple.ex fun c₁ => CTriple.lift fun hr => ?_
  cases hx; cases hj
  refine (((h c₁).call (x, j)).pre fun _ hr => sep_lift.2 ⟨rfl, hr⟩).post fun t _ ⟨c₂, hq⟩ => ?_
  obtain ⟨hs, hq⟩ := sep_lift.1 hq
  exact sep_lift.2 ⟨hV _ _ _ hs, c₂, sep_lift.2 ⟨hr.tail hs, hq⟩⟩

end Zig.Budget
