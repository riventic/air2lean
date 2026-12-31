import ZigLean.Sep.Fsym.AutoAll

/-!
# The congruence of the arithmetic's atoms (`docs/proof-automation.md`, ledger #arith-atom-congruence)

A loop whose cell adds a value of its counter (`acc.* += i`, `counted.tri`) has the invariant
`v + (tsum n g - tsum i g) = v₀ + (tsum n g - tsum i₀ g)` over the library sum `tsum`
(`ZigLean/Sep/Inv/TSum.lean`). Its step leaves a fresh word `x` with `x.toNat = i.toNat + 1`:
`omega` reads `tsum x.toNat g` and `tsum i.toNat g` as unrelated atoms, and the solver relates them
(`atomCongr`: `tsum x.toNat g = tsum (i.toNat + 1) g`, in normal form `tsum i.toNat g + g i.toNat`).
The goals below are the side goals of `tri.loop5`'s step as `fsym` states them.
-/

namespace SepAuto.AtomCongr

open Zig

/-- The counter's step: the invariant at `x = i + 1` from the invariant at `i`, the cell's add
`x₂ = v + i` and the loop test `i < n`. -/
theorem counter_step (v x₂ x₅ w : BitVec 64) (i n i₀ x : BitVec 32)
    (hfit : w.toNat + (tsum n.toNat (fun u => u) - tsum i₀.toNat (fun u => u)) < 2 ^ 64)
    (hc : Zig.lt false i n = true)
    (hinv : v.toNat + (tsum n.toNat (fun u => u) - tsum i.toNat (fun u => u)) =
      w.toNat + (tsum n.toNat (fun u => u) - tsum i₀.toNat (fun u => u)))
    (h₅ : x₅.toNat = (BitVec.ofInt 64 (Zig.val false i)).toNat) (h₂ : x₂.toNat = v.toNat + x₅.toNat)
    (hx : x.toNat = i.toNat + (1#32).toNat) :
    x₂.toNat + (tsum n.toNat (fun u => u) - tsum x.toNat (fun u => u)) =
      w.toNat + (tsum n.toNat (fun u => u) - tsum i₀.toNat (fun u => u)) := by
  fsym_arith

/-- The cell's add does not overflow: the terms still to come include `i` (`tsum_sub_of_lt`, its
side condition the loop test, a fact after the invariant). -/
theorem add_fits (v x w : BitVec 64) (i n i₀ : BitVec 32)
    (hfit : w.toNat + (tsum n.toNat (fun u => u) - tsum i₀.toNat (fun u => u)) < 2 ^ 64)
    (hinv : v.toNat + (tsum n.toNat (fun u => u) - tsum i.toNat (fun u => u)) =
      w.toNat + (tsum n.toNat (fun u => u) - tsum i₀.toNat (fun u => u)))
    (hc : Zig.lt false i n = true) (hx : x.toNat = (BitVec.ofInt 64 (Zig.val false i)).toNat) :
    v.toNat + x.toNat < 2 ^ 64 := by
  fsym_arith

/-- The exit: no terms are left at `i = n` (`tsum_sub_of_le`). -/
theorem exit_sum (v w : BitVec 64) (i n i₀ : BitVec 32) (hle : i.toNat ≤ n.toNat)
    (hinv : v.toNat + (tsum n.toNat (fun u => u) - tsum i.toNat (fun u => u)) =
      w.toNat + (tsum n.toNat (fun u => u) - tsum i₀.toNat (fun u => u)))
    (hc : ¬Zig.lt false i n = true) :
    v.toNat = w.toNat + (tsum n.toNat (fun u => u) - tsum i₀.toNat (fun u => u)) := by
  fsym_arith

/-- Any summand, and any function of the arithmetic's atoms: congruence is not about `tsum`. -/
theorem any_summand (i x : BitVec 32) (hx : x.toNat = i.toNat + 1) :
    tsum x.toNat (fun u => 2 * u + 1) = tsum i.toNat (fun u => 2 * u + 1) + 2 * i.toNat + 1 := by
  fsym_arith

theorem any_function (f : Nat → Nat) (i x : BitVec 32) (hx : x.toNat = i.toNat + 1)
    (hf : f (i.toNat + 1) = 7) : f x.toNat = 7 := by
  fsym_arith

/-- An alias before the counter's step (`y = x`, then `x = i + 1`): the alias does not hide it. -/
theorem alias_step (i x y : BitVec 32) (hy : y.toNat = x.toNat) (hx : x.toNat = i.toNat + 1) :
    tsum y.toNat (fun u => u) = tsum i.toNat (fun u => u) + i.toNat := by
  fsym_arith

/-- A factor that a checked difference gave (`d + due = t`, the form of the rules): in a product it is `t - due`. -/
theorem product_of_difference (t due d w x y : BitVec 32) (hd : d.toNat + due.toNat = t.toNat)
    (hx : x.toNat = w.toNat) (hfit : (t.toNat - due.toNat) * w.toNat < 2 ^ 32)
    (hy : y.toNat = d.toNat * x.toNat) : y.toNat = (t.toNat - due.toNat) * w.toNat ∧ d.toNat * x.toNat < 2 ^ 32 := by
  constructor <;> fsym_arith

/-- The difference is of a sum, whose summands stay as they are (`t = k + v` gives no equation for `v`). -/
theorem product_of_sum_difference (t due d w k v : BitVec 32) (ht : t.toNat = k.toNat + v.toNat)
    (hd : d.toNat + due.toNat = t.toNat) (hfit : w.toNat * (k.toNat + v.toNat - due.toNat) < 2 ^ 32) :
    w.toNat * d.toNat < 2 ^ 32 := by
  fsym_arith

/-- The sum of that form is an equation in a product too: `n * w` is `(x + y) * w`. -/
theorem product_of_sum (x y n w p : BitVec 32) (h : x.toNat + y.toNat = n.toNat)
    (hp : p.toNat = n.toNat * w.toNat) : p.toNat = (x.toNat + y.toNat) * w.toNat := by
  fsym_arith

/-- Two names of each factor (`x₁ = c = x₂`, `y₁ = d = y₂`): both products are the same term. -/
theorem product_of_aliases (c d x₁ x₂ y₁ y₂ p : BitVec 32) (h₁ : x₁.toNat = c.toNat) (h₂ : y₁.toNat = d.toNat)
    (hp : p.toNat = x₁.toNat * y₁.toNat) (h₃ : x₂.toNat = c.toNat) (h₄ : y₂.toNat = d.toNat) :
    p.toNat = c.toNat * d.toNat ∧ p.toNat = x₂.toNat * y₂.toNat := by
  constructor <;> fsym_arith

set_option linter.unusedVariables false in
/-- … and a product with another factor is not. -/
example (c d x₁ y₁ p : BitVec 32) (h₁ : x₁.toNat = c.toNat) (hp : p.toNat = x₁.toNat * y₁.toNat) : True := by
  fail_if_success
    have : p.toNat = c.toNat * d.toNat := by fsym_arith
  trivial

/-- A term `g x` that is `0` gets no difference step (its right side would normalize back to the
left one), and the solver ends. -/
theorem zero_term (n : Nat) (h : 1 < n) (v : Nat)
    (hv : v + (tsum n (fun _ => 0) - tsum 1 (fun _ => 0)) = 5) : v ≤ 5 := by
  fsym_arith

/-- A numeral bound is not unfolded (`tsumSucc` only rewrites a bound written `n + 1`). -/
theorem numeral_bound (g : Nat → Nat) (h : tsum 5000 g = 7) : tsum 5000 g + 1 = 8 := by
  fsym_arith

set_option linter.unusedVariables false in
/-- A step of two is not a step of one: nothing is proved. -/
example (i x : BitVec 32) (hx : x.toNat = i.toNat + 2) : True := by
  fail_if_success
    have : tsum x.toNat (fun u => u) = tsum i.toNat (fun u => u) + i.toNat := by fsym_arith
  trivial

set_option linter.unusedVariables false in
/-- A bound on a sum is no difference: nothing is proved of the product. -/
example (t due d w : BitVec 32) (hd : d.toNat + due.toNat ≤ t.toNat + 1)
    (hfit : (t.toNat - due.toNat) * w.toNat < 2 ^ 32) : True := by
  fail_if_success
    have : d.toNat * w.toNat < 2 ^ 32 := by fsym_arith
  trivial

set_option linter.unusedVariables false in
/-- A bound is no equation: no congruence. -/
example (i x : BitVec 32) (hx : x.toNat ≤ i.toNat + 1) : True := by
  fail_if_success
    have : tsum x.toNat (fun u => u) = tsum i.toNat (fun u => u) + i.toNat := by fsym_arith
  trivial

set_option linter.unusedVariables false in
/-- Without the loop test the terms still to come may be none: the add may overflow. -/
example (v x w : BitVec 64) (i n i₀ : BitVec 32)
    (hfit : w.toNat + (tsum n.toNat (fun u => u) - tsum i₀.toNat (fun u => u)) < 2 ^ 64)
    (hinv : v.toNat + (tsum n.toNat (fun u => u) - tsum i.toNat (fun u => u)) =
      w.toNat + (tsum n.toNat (fun u => u) - tsum i₀.toNat (fun u => u)))
    (hx : x.toNat = (BitVec.ofInt 64 (Zig.val false i)).toNat) : True := by
  fail_if_success
    have : v.toNat + x.toNat < 2 ^ 64 := by fsym_arith
  trivial

structure Item where
  used : Bool
  size : BitVec 16
  deriving Inhabited

/-- A sum under a test of the item: the test of the read item is a fact, whose bound proof is another one. -/
theorem sum_of_tested_items (xs : Array Item) (i i' v w : BitVec 64) (h : i.toNat < xs.size)
    (hu : xs[i.toNat].used = true) (hi : i'.toNat = i.toNat + 1)
    (hv : v.toNat = tsum i.toNat fun u => if xs[u]!.used = true then xs[u]!.size.toNat else 0)
    (hw : w.toNat = v.toNat + xs[i.toNat].size.toNat) :
    w.toNat = tsum i'.toNat fun u => if xs[u]!.used = true then xs[u]!.size.toNat else 0 := by
  fsym_arith

/-- An index computed in two steps is the read at their sum. -/
theorem read_two_steps (xs : List (BitVec 32)) (i j k : BitVec 64) (hj : j.toNat = i.toNat + 1)
    (hk : k.toNat = j.toNat + 1) (h : k.toNat < xs.length) : xs[k.toNat] = xs[i.toNat + 2]'(by fsym_arith) := by
  fsym_arith

/-- A comparison of two items, under other names of both indices: the fact shares no atom with the goal, only the
list that it reads. -/
theorem compare_two_reads (xs : List (BitVec 32)) (i j k : BitVec 64) (hj : j.toNat = i.toNat + 1)
    (hk : k.toNat = j.toNat + 1) (h : k.toNat < xs.length) (hlt : xs[k.toNat].toNat < xs[j.toNat].toNat) :
    (xs[i.toNat + 2]'(by fsym_arith)).toNat < (xs[i.toNat + 1]'(by fsym_arith)).toNat := by
  fsym_arith

/-- A sum over two steps still takes both terms. -/
theorem sum_two_steps (g : Nat → Nat) (i j k : BitVec 64) (hj : j.toNat = i.toNat + 1)
    (hk : k.toNat = j.toNat + 1) : tsum k.toNat g = tsum i.toNat g + g i.toNat + g (i.toNat + 1) := by
  fsym_arith

set_option linter.unusedVariables false in
/-- The read at another index: nothing is proved. -/
example (xs : List (BitVec 32)) (i j k : BitVec 64) (hj : j.toNat = i.toNat + 1)
    (hk : k.toNat = j.toNat + 1) (h : i.toNat + 3 < xs.length) : True := by
  fail_if_success
    have : xs[k.toNat]'(by fsym_arith) = xs[i.toNat + 3] := by fsym_arith
  trivial

/-! ## A word inside an operation

A byte that a checksum widens is a word `w` with `w.toNat = b.toNat`; the step mixes `w` into its state by an operation
that `omega` does not read. -/

theorem widened_word (x w : BitVec 32) (b : BitVec 8) (hw : w.toNat = b.toNat) :
    (x ^^^ w).toNat = (x ^^^ BitVec.ofNat 32 b.toNat).toNat := by fsym_arith

/-- The widened byte is an item, read at another name of the place. -/
theorem widened_item (xs : List (BitVec 8)) (x w : BitVec 32) (i k : Nat) (h : i < xs.length) (hk : k = i)
    (hw : w.toNat = xs[i].toNat) : (x ^^^ w).toNat = (x ^^^ BitVec.ofNat 32 xs[k]!.toNat).toNat := by fsym_arith

set_option linter.unusedVariables false in
/-- Another byte, and a word that is only bounded, say nothing. -/
example (x w : BitVec 32) (b c : BitVec 8) (hw : w.toNat = c.toNat) : True := by
  fail_if_success
    have : (x ^^^ w).toNat = (x ^^^ BitVec.ofNat 32 b.toNat).toNat := by fsym_arith
  trivial

set_option linter.unusedVariables false in
example (x w : BitVec 32) (b : BitVec 8) (hw : w.toNat ≤ b.toNat) : True := by
  fail_if_success
    have : (x ^^^ w).toNat = (x ^^^ BitVec.ofNat 32 b.toNat).toNat := by fsym_arith
  trivial

/-- Two reads of a list at places that are equal by arithmetic (`getElem_eq_getElem_list`). -/
theorem same_item (xs : List (BitVec 16)) (n k : Nat) (h : n < xs.length) (hk : k = n + 3) : xs[n] = xs[k - 3]! := by
  fsym_arith

set_option linter.unusedVariables false in
example (xs : List (BitVec 16)) (n k : Nat) (h : n < xs.length) (hk : k = n + 2) : True := by
  fail_if_success have : xs[n] = xs[k - 3]! := by fsym_arith
  trivial

/-! ## The cost of reads at computed places (ledger #sift-down-list-cost)

The exit and one iteration of a sift down over a list: the children's places are computed, `r = l + 1` and
`l = 2 * i + 1`, and the rules name them by the item's. They take 2700 and 3000 heartbeats; with a comparison of the
reads' bound proofs by unfolding them it was 7500 and 5300, over the limit here. -/

set_option maxHeartbeats 4500 in
theorem sifted_down (xs ys : List (BitVec 32)) (n i l r : BitVec 64) (hn : ys.length = n.toNat)
    (hb : 2 * n.toNat < 2 ^ 64) (h : SiftDown (Zig.lt false) n.toNat (listAt xs) 0 (listAt ys) i.toNat)
    (hl : l.toNat = 2 * i.toNat + 1) (hr : r.toNat = l.toNat + 1) (hi : i.toNat < ys.length)
    (hln : l.toNat < ys.length) (hrn : r.toNat < ys.length) (h1 : Zig.lt false ys[l.toNat] ys[i.toNat] = false)
    (h2 : Zig.lt false ys[r.toNat] ys[i.toNat] = false) :
    SiftedDown (Zig.lt false) n.toNat (listAt xs) 0 (listAt ys) := by
  fsym_arith

set_option maxHeartbeats 4500 in
theorem sift_right (xs ys : List (BitVec 32)) (n i l r : BitVec 64) (hn : ys.length = n.toNat)
    (hb : 2 * n.toNat < 2 ^ 64) (h : SiftDown (Zig.lt false) n.toNat (listAt xs) 0 (listAt ys) i.toNat)
    (hl : l.toNat = 2 * i.toNat + 1) (hr : r.toNat = l.toNat + 1) (hi : i.toNat < ys.length)
    (hln : l.toNat < ys.length) (hrn : r.toNat < ys.length) (h1 : Zig.lt false ys[r.toNat] ys[i.toNat] = true)
    (h2 : Zig.lt false ys[r.toNat] ys[l.toNat] = true) :
    SiftDown (Zig.lt false) n.toNat (listAt xs) 0
      (listAt ((ys.set i.toNat ys[r.toNat]).set r.toNat ys[i.toNat])) r.toNat := by
  fsym_arith

set_option linter.unusedVariables false in
/-- With the right child unread, a sift down is not known to be done. -/
example (xs ys : List (BitVec 32)) (n i l : BitVec 64) (hn : ys.length = n.toNat) (hb : 2 * n.toNat < 2 ^ 64)
    (h : SiftDown (Zig.lt false) n.toNat (listAt xs) 0 (listAt ys) i.toNat) (hl : l.toNat = 2 * i.toNat + 1)
    (hi : i.toNat < ys.length) (hln : l.toNat < ys.length) (h1 : Zig.lt false ys[l.toNat] ys[i.toNat] = false) :
    True := by
  fail_if_success have : SiftedDown (Zig.lt false) n.toNat (listAt xs) 0 (listAt ys) := by fsym_arith
  trivial

end SepAuto.AtomCongr
