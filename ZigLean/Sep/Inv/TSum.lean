import Lean
import ZigLean.Sep.Fsym.AutoAttr

/-!
# Sums over threads, over writes and over a loop's counter

A small library for the invariants of the full-state logic that count: `tsum N g` is the sum of
`g u` over `u < N` (threads, the writes of a word, or the values of a loop's counter). The
counting invariant of the multi-waiter condition (`ZigLean/Sep/Sync/CondInv.lean`) uses it for the
number of registered waiters and of pending claims, and for the signals posted after a write.

* `tsum_upd`: how a sum changes when one point changes.
* `tsum_ext`: a sum over a support bound does not depend on the bound.
* `tsum_tag`: a sum over writes is at most a sum over threads, when each write with a positive
  weight has its own thread (a thread names at most one write, its tag).
* `le_add_tsum_up`: a sequence grows by at most the sum of its increases.

**In the arithmetic of `fsym`** (`fsym_arith`, `docs/proof-automation.md`), a sum is an atom of
`omega` with these normal forms, so a loop whose cell adds a value of its counter (`acc += i`) has a
linear invariant `v + (tsum n g - tsum i g) = v₀ + (tsum n g - tsum i₀ g)`:

* `tsum 0 g = 0`, and `tsum (n + 1) g = tsum n g + g n` for a bound written `n + 1` or
  `Nat.succ n` (`tsumSucc`; not for a numeral bound, which would unfold to that many terms);
* the terms between two bounds: `tsum b g - tsum x g = g x + (tsum b g - (tsum x g + g x))` where
  `x < b` and `g x` is not `0` (`tsumSubLt`), and `0` where `b ≤ x` (`tsum_sub_of_le`);
  non-recursive, so a rewrite never unfolds the sum further.

The **range sum** `tsumFrom lo hi g` (`g u` over `lo ≤ u < hi`) is an atom of its own, for a loop that
states a local by what it has added so far (`s.total = s0.total + tsumFrom i₀ i g`) instead of what is
left: `0` where `hi ≤ lo`, `tsum hi g` from `0`, and `tsumFrom lo (n + 1) g = tsumFrom lo n g + g n`
where `lo ≤ n`.

A counter's step `x.toNat = i.toNat + 1` relates `tsum x.toNat g` to `tsum (i.toNat + 1) g` by the
solver's congruence of atoms (ledger #arith-atom-congruence).

This is the home of the sum. The legacy `Zig.Spec.tsum` of the retired `Conc/Spec` layer
(`docs/thread-specs.md`) was the same definition.
-/

namespace Zig

/-- The sum of `g u` over `u < N`. -/
def tsum (N : Nat) (g : Nat → Nat) : Nat := ((List.range N).map g).sum

@[simp, fsym_arith] theorem tsum_zero (g : Nat → Nat) : tsum 0 g = 0 := rfl

theorem tsum_succ (N : Nat) (g : Nat → Nat) : tsum (N + 1) g = tsum N g + g N := by
  simp [tsum, List.range_succ, List.sum_append]

/-- A sum of ones over the threads is their number. -/
theorem tsum_one (N : Nat) : tsum N (fun _ => 1) = N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [tsum_succ, ih]

open Lean Meta Simp in
/-- `tsum (n + 1) g` is `tsum n g + g n` (`tsum_succ`) where the bound is written `n + 1`; a
numeral bound `N` (which `tsum_succ` as a simp lemma also matches) stays: it would unfold to `N`
terms. -/
simproc [fsym_arith] tsumSucc (tsum _ _) := fun e => do
  unless e.isAppOfArity ``tsum 2 do return .continue
  let N := e.getArg! 0
  let n ← if N.isAppOfArity ``HAdd.hAdd 6 && (N.getArg! 5).nat? == some 1 then pure (N.getArg! 4)
    else if N.isAppOfArity ``Nat.succ 1 then pure N.appArg! else return .continue
  let g := e.getArg! 1
  let r := mkNatAdd (mkApp2 (mkConst ``tsum) n g) (mkApp g n).headBeta
  let pf := mkApp2 (mkConst ``tsum_succ) n g
  -- (another instance of `+` than `Nat`'s: no rewrite)
  unless ← isDefEq (← inferType pf) (← mkEq e r) do return .continue
  return .visit { expr := r, proof? := some (← mkExpectedTypeHint pf (← mkEq e r)) }

theorem tsum_mono {a b : Nat} (g : Nat → Nat) (h : a ≤ b) : tsum a g ≤ tsum b g := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [tsum_succ]; exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- The terms `x ≤ u < b`: `g x` and the terms `x + 1 ≤ u < b`. -/
theorem tsum_sub_of_lt {x b : Nat} {g : Nat → Nat} (h : x < b) :
    tsum b g - tsum x g = g x + (tsum b g - (tsum x g + g x)) := by
  have := tsum_mono g (show x + 1 ≤ b from h)
  rw [tsum_succ] at this
  omega

open Lean Meta Simp in
/-- `tsum_sub_of_lt` as a rewrite of `fsym_arith`, its side condition `x < b` by the discharger,
where the term `g x` is not `0`: there its right side normalizes back to its left side
(`Nat.zero_add`, `Nat.add_zero`), and the rewrite would not end. -/
simproc [fsym_arith] tsumSubLt ((tsum _ _ : Nat) - tsum _ _) := fun e => do
  unless e.isAppOfArity ``HSub.hSub 6 do return .continue
  let (tb, tx) := (e.getArg! 4, e.getArg! 5)
  unless tb.isAppOfArity ``tsum 2 && tx.isAppOfArity ``tsum 2 && tb.appArg! == tx.appArg! do
    return .continue
  let (b, x, g) := (tb.appFn!.appArg!, tx.appFn!.appArg!, tb.appArg!)
  let gx := (mkApp g x).headBeta
  if ((← Simp.simp gx).expr.nat?) == some 0 then return .continue
  let some h ← (← getMethods).discharge? (← mkAppM ``LT.lt #[x, b]) | return .continue
  let r := mkApp2 e.appFn!.appFn! tb (mkNatAdd tx gx)
  let r := mkNatAdd gx r
  let pf ← mkExpectedTypeHint (← mkAppOptM ``tsum_sub_of_lt #[x, b, g, h]) (← mkEq e r)
  return .visit { expr := r, proof? := some pf }

/-- No terms `x ≤ u < b` where `b ≤ x`. -/
@[fsym_arith] theorem tsum_sub_of_le {x b : Nat} {g : Nat → Nat} (h : b ≤ x) :
    tsum b g - tsum x g = 0 := by
  have := tsum_mono g h
  omega

/-- The sum of `g u` over `lo ≤ u < hi`. -/
@[irreducible] def tsumFrom (lo hi : Nat) (g : Nat → Nat) : Nat := tsum hi g - tsum lo g

@[fsym_arith] theorem tsumFrom_of_le {lo hi : Nat} {g : Nat → Nat} (h : hi ≤ lo) :
    tsumFrom lo hi g = 0 := by
  unfold tsumFrom
  exact tsum_sub_of_le h

@[fsym_arith] theorem tsumFrom_zero {hi : Nat} {g : Nat → Nat} : tsumFrom 0 hi g = tsum hi g := by
  unfold tsumFrom
  exact Nat.sub_zero _

/-- One more term at the end of the range. -/
@[fsym_arith] theorem tsumFrom_succ {lo n : Nat} {g : Nat → Nat} (h : lo ≤ n) :
    tsumFrom lo (n + 1) g = tsumFrom lo n g + g n := by
  have := tsum_mono g h
  unfold tsumFrom
  rw [tsum_succ]
  omega

-- (a statement over the counter's values from its entry value on, `i₀ ≤ u → …`, at a loop that is
-- entered with the counter at 0)
attribute [fsym_arith] Nat.zero_le

/-- The terms below `u` and the one at `u` are among those below `n`. -/
theorem tsum_add_le {u n : Nat} {g : Nat → Nat} (h : u < n) : tsum u g + g u ≤ tsum n g := by
  rw [← tsum_succ]
  exact tsum_mono g h

/-- A sum over an array's items, by index, is the sum over the prefix of its list. -/
theorem tsum_items {α : Type} [Inhabited α] (f : α → Nat) (xs : Array α) {n : Nat} (h : n ≤ xs.size) :
    tsum n (fun u => f xs[u]!) = ((xs.toList.take n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tsum_succ, ih (by omega), List.take_succ_eq_append_getElem (by simp; omega),
      getElem!_pos xs n h]
    simp

theorem tsum_congr {N : Nat} {g h : Nat → Nat} (e : ∀ u, u < N → g u = h u) :
    tsum N g = tsum N h := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [tsum_succ, tsum_succ, ih (fun u hu => e u (by omega)), e N (by omega)]

theorem tsum_le {N : Nat} {g h : Nat → Nat} (e : ∀ u, u < N → g u ≤ h u) :
    tsum N g ≤ tsum N h := by
  induction N with
  | zero => exact Nat.le_refl _
  | succ N ih =>
    rw [tsum_succ, tsum_succ]
    exact Nat.add_le_add (ih fun u hu => e u (by omega)) (e N (by omega))

/-- `N` terms of at most `k` each. -/
theorem tsum_le_mul {N k : Nat} {g : Nat → Nat} (e : ∀ u, u < N → g u ≤ k) : tsum N g ≤ N * k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [tsum_succ, Nat.succ_mul]
    exact Nat.add_le_add (ih fun u hu => e u (by omega)) (e N (by omega))

/-- A count of the indices with a property is at most the number of indices. -/
theorem tsum_ite_le (N : Nat) (p : Nat → Prop) [DecidablePred p] :
    tsum N (fun u => if p u then 1 else 0) ≤ N :=
  Nat.le_trans (tsum_le fun u _ => by split <;> omega) (Nat.le_of_eq (tsum_one N))

theorem tsum_add (N : Nat) (g h : Nat → Nat) :
    tsum N (fun u => g u + h u) = tsum N g + tsum N h := by
  induction N with
  | zero => rfl
  | succ N ih => rw [tsum_succ, tsum_succ, tsum_succ, ih]; omega

theorem le_tsum {N : Nat} (g : Nat → Nat) {u : Nat} (hu : u < N) : g u ≤ tsum N g := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [tsum_succ]
    by_cases h : u = N
    · subst h; omega
    · have := ih (by omega); omega

theorem tsum_eq_zero {N : Nat} {g : Nat → Nat} (h : ∀ u, u < N → g u = 0) : tsum N g = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => rw [tsum_succ, ih (fun u hu => h u (by omega)), h N (by omega)]

theorem exists_of_tsum_pos {N : Nat} {g : Nat → Nat} (h : 0 < tsum N g) :
    ∃ u, u < N ∧ 0 < g u := by
  induction N with
  | zero => simp at h
  | succ N ih =>
    rw [tsum_succ] at h
    by_cases hN : 0 < g N
    · exact ⟨N, by omega, hN⟩
    · obtain ⟨u, hu, hp⟩ := ih (by omega)
      exact ⟨u, by omega, hp⟩

/-- **A support bound does not matter**: past `N` the summand is `0`. -/
theorem tsum_ext {N N' : Nat} {g : Nat → Nat} (hN : N ≤ N') (h0 : ∀ u, N ≤ u → g u = 0) :
    tsum N' g = tsum N g := by
  induction N' with
  | zero => obtain rfl : N = 0 := by omega
            rfl
  | succ N' ih =>
    by_cases e : N = N' + 1
    · rw [e]
    · rw [tsum_succ, ih (by omega), h0 N' (by omega), Nat.add_zero]

/-- **One point changes**: the sum moves by the difference at that point. -/
theorem tsum_upd {N : Nat} {g g' : Nat → Nat} {t : Nat} (ht : t < N)
    (h : ∀ u, u ≠ t → g' u = g u) : tsum N g' + g t = tsum N g + g' t := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [tsum_succ, tsum_succ]
    by_cases e : t = N
    · subst e
      rw [tsum_congr (fun u hu => h u (by omega))]
      omega
    · have := ih (by omega)
      rw [h N (Ne.symm e)]
      omega

/-- The sum of one point. -/
theorem tsum_point {N t : Nat} (ht : t < N) (a : Nat) :
    tsum N (fun u => if u = t then a else 0) = a := by
  have := tsum_upd (g := fun _ => 0) (g' := fun u => if u = t then a else 0) ht
    (fun u hu => by simp [hu])
  rw [tsum_eq_zero (fun _ _ => rfl)] at this
  simpa using this

/-- A sum is at most another plus the excess at one point. -/
theorem tsum_le_add_point {N t : Nat} {g h : Nat → Nat} (ht : t < N)
    (e : ∀ u, u < N → u ≠ t → g u ≤ h u) : tsum N g ≤ tsum N h + g t := by
  have : tsum N g ≤ tsum N (fun u => h u + if u = t then g t else 0) :=
    tsum_le fun u hu => by
      by_cases hut : u = t
      · subst hut; simp
      · simp [hut]; exact e u hu hut
  rw [tsum_add, tsum_point ht] at this
  exact this

/-- **Writes with their own threads.** If every point `q < Q` with a positive weight `f q` has a
thread `v < N` tagged `q` whose `g v` is at least `f q`, then the weights sum to at most the
sum of `g`. -/
theorem tsum_tag {Q N : Nat} {f g : Nat → Nat} (tag : Nat → Option Nat)
    (h : ∀ q, q < Q → 0 < f q → ∃ v, v < N ∧ tag v = some q ∧ f q ≤ g v) :
    tsum Q f ≤ tsum N g := by
  -- the threads tagged below `Q`
  have key : ∀ Q', Q' ≤ Q → tsum Q' f ≤
      tsum N (fun v => match tag v with | some q => if q < Q' then g v else 0 | none => 0) := by
    intro Q' hQ'
    induction Q' with
    | zero => exact Nat.zero_le _
    | succ Q' ih =>
      have hsplit : tsum N (fun v => match tag v with
            | some q => if q < Q' + 1 then g v else 0 | none => 0) =
          tsum N (fun v => match tag v with | some q => if q < Q' then g v else 0 | none => 0) +
          tsum N (fun v => if tag v = some Q' then g v else 0) := by
        rw [← tsum_add]
        refine tsum_congr fun v _ => ?_
        rcases hv : tag v with _ | q
        · simp
        · simp only [Option.some.injEq]
          by_cases h1 : q = Q'
          · subst h1; simp
          · by_cases h2 : q < Q'
            · simp [h1, h2, show q < Q' + 1 by omega]
            · simp [h1, h2, show ¬ q < Q' + 1 by omega]
      rw [tsum_succ, hsplit]
      refine Nat.add_le_add (ih (by omega)) ?_
      by_cases hf : 0 < f Q'
      · obtain ⟨v, hv, htag, hle⟩ := h Q' (by omega) hf
        have := le_tsum (fun v => if tag v = some Q' then g v else 0) hv
        simp only [htag, ite_true] at this
        omega
      · omega
  refine Nat.le_trans (key Q (Nat.le_refl _)) (tsum_le fun v _ => ?_)
  rcases tag v with _ | q
  · exact Nat.zero_le _
  · dsimp only; split <;> omega

/-- **A sequence grows by at most its increases**: `a n` is at most `a k` plus the increases of
the steps `q` with `k < q < n + 1`. -/
theorem le_add_tsum_up (a : Nat → Nat) {k n : Nat} (hk : k ≤ n) :
    a n ≤ a k + tsum (n + 1) (fun q => if k < q then a q - a (q - 1) else 0) := by
  induction n with
  | zero => obtain rfl : k = 0 := by omega
            exact Nat.le_add_right _ _
  | succ n ih =>
    by_cases e : k = n + 1
    · subst e; exact Nat.le_add_right _ _
    · have := ih (by omega)
      rw [tsum_succ]
      simp only [show k < n + 1 by omega, ite_true, Nat.add_sub_cancel]
      omega

/-- **Counting a list**: the points below `N` that are in a list without duplicates, all of
whose members are below `N`, are as many as its length. -/
theorem tsum_mem {N : Nat} {l : List Nat} (hl : l.Nodup) (hN : ∀ u ∈ l, u < N) :
    tsum N (fun u => if u ∈ l then 1 else 0) = l.length := by
  induction l with
  | nil => exact tsum_eq_zero fun u _ => by simp
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    have hsplit : tsum N (fun u => if u ∈ a :: l then 1 else 0) =
        tsum N (fun u => if u ∈ l then 1 else 0) + tsum N (fun u => if u = a then 1 else 0) := by
      rw [← tsum_add]
      refine tsum_congr fun u _ => ?_
      by_cases h : u = a
      · subst h; simp [ha]
      · simp [h]
    rw [hsplit, ih hl' (fun u hu => hN u (List.mem_cons_of_mem _ hu)),
      tsum_point (hN a (List.mem_cons_self ..)) 1, List.length_cons]

end Zig
