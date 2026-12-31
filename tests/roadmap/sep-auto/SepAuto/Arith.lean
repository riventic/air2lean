import ZigLean.Sep.Fsym.Auto
import ZigLean.Sep.Inv.TSum
import ZigLean.VecCast

/-!
# `fsym_arith`: the arithmetic solver of `fsym` (`docs/proof-automation.md`)

Word arithmetic of generated code as natural numbers: alignment masks against symbolic powers of
two, overflow bits, shifts, no wrap-around where it cannot happen.
-/

namespace SepAuto.Arith

open Zig

/-- `std.mem.alignForward` on a 64-bit address (`(x + (a - 1)) & ~(a - 1)` with `a = 1 << k`):
a multiple of `2 ^ k`. -/
theorem alignForward_aligned (x : BitVec 64) (k : Nat) (hk : k < 64) (h : x.toNat + 2 ^ k < 2 ^ 64) :
    ((x + (Zig.shl (1 : BitVec 64) (BitVec.ofNat 6 k) - 1)) &&&
      ~~~(Zig.shl (1 : BitVec 64) (BitVec.ofNat 6 k) - 1)).toNat % 2 ^ k = 0 := by
  fsym_arith

/-- … and at most `2 ^ k - 1` above `x`. -/
theorem alignForward_bound (x : BitVec 64) (k : Nat) (hk : k < 64) (h : x.toNat + 2 ^ k < 2 ^ 64) :
    ((x + (Zig.shl (1 : BitVec 64) (BitVec.ofNat 6 k) - 1)) &&&
      ~~~(Zig.shl (1 : BitVec 64) (BitVec.ofNat 6 k) - 1)).toNat < x.toNat + 2 ^ k := by
  fsym_arith

/-- `std.math.isPowerOfTwo` of `1 << k`. -/
theorem isPowerOfTwo_shl (k : Nat) (hk : k < 64) :
    (Zig.shl (1 : BitVec 64) (BitVec.ofNat 6 k) &&& (Zig.shl (1 : BitVec 64) (BitVec.ofNat 6 k) - 1)) = 0 := by
  fsym_arith

/-- The overflow bit of `@addWithOverflow` is clear when the sum fits. -/
theorem add_no_overflow (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (Zig.addWithOverflow false a b).snd = 0#1 ∧ (Zig.addWithOverflow false a b).fst.toNat = a.toNat + b.toNat := by
  constructor <;> fsym_arith

/-- A remainder by a nonzero divisor that is not a literal is below it and at most the dividend
(the rank step of the `gcd` recursion, `Proofs/Recursion/Proofs.lean`; ledger
#arith-rem-divisor-bound). -/
theorem rem_lt_divisor (x y r : BitVec 32) (hy : ¬y = 0#32) (hr : r.toNat = x.toNat % y.toNat) :
    r.toNat < y.toNat ∧ r.toNat ≤ x.toNat := by
  constructor <;> fsym_arith

/-- … also next to a fact with a remainder under a binder that names its variable (no bound is
stated for that one). -/
theorem rem_lt_divisor_binder (x y r : BitVec 32) (hy : ¬y = 0#32)
    (_hall : ∀ i : Nat, (x.toNat + i) % y.toNat ≤ x.toNat + i)
    (hr : r.toNat = x.toNat % y.toNat) : r.toNat < y.toNat := by
  fsym_arith

/-- … but a remainder by a divisor that may be zero is not below it. -/
example (x y r : BitVec 32) (_hr : r.toNat = x.toNat % y.toNat) : True := by
  fail_if_success
    have : r.toNat < y.toNat := by fsym_arith
  trivial

/-! ## Range conversions (the scenarios of the retired `zig_range`) -/

/-- A sum that fits does not wrap. -/
theorem add_fits (a b : BitVec 8) (h : a.toNat + b.toNat < 200) : (a + b).toNat = a.toNat + b.toNat := by
  fsym_arith

/-- A difference below the minuend does not wrap. -/
theorem sub_fits (a b : BitVec 32) (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := by
  fsym_arith

/-- A natural number below the width, through `Int`. -/
theorem ofInt_natCast (k : Nat) (h : k < 256) : (BitVec.ofInt 8 (k : Int)).toNat = k := by
  fsym_arith

open Zig Zig.FAssn in
/-- A narrowing unsigned `@intCast` of a value that fits succeeds and keeps the value. -/
theorem intCast_fits (P : FAssn) (a : BitVec 64) (h : a.toNat < 256) :
    FTotalTriple P (StateT.lift (Zig.intCast false false 8 a) : MemM (BitVec 8))
      (fun r => ⟪r.toNat = a.toNat⟫ ⋆ P) := by
  fsym

/-! ## Normal forms (`ZigLean/Sep/Fsym/AutoArith.lean`): signed values, width changes, casts -/

/-- Widening keeps the value. -/
theorem setWidth_widen (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  fsym_arith

/-- `@truncate` of a value that fits keeps it; any `@truncate` is below its width. -/
theorem trunc_fits (a : BitVec 64) (h : a.toNat < 256) :
    (Zig.trunc 8 a).toNat = a.toNat ∧ (Zig.trunc 8 a).toNat < 256 := by
  constructor <;> fsym_arith

/-- A value below the sign bit reads the same signed and unsigned. -/
theorem toInt_nonneg (a : BitVec 16) (h : a.toNat < 100) : a.toInt = (a.toNat : Int) := by
  fsym_arith

/-- The range of a signed value, and the unsigned reading of `-1`. -/
theorem toInt_range (a : BitVec 16) : -2 ^ 15 ≤ a.toInt ∧ a.toInt < 2 ^ 15 := by
  constructor <;> fsym_arith

theorem toInt_neg_one (a : BitVec 8) (h : a.toInt = -1) : a.toNat = 255 := by
  fsym_arith

/-- Sign extension through `Int` keeps the signed value. -/
theorem ofInt_toInt (a : BitVec 8) : (BitVec.ofInt 64 a.toInt).toInt = a.toInt := by
  fsym_arith

/-- Signed comparisons of generated code, and `Zig.val`. -/
theorem lt_signed (a b : BitVec 16) (h : Zig.lt true a b = true) (hb : b.toInt ≤ 0) : a.toInt < 0 := by
  fsym_arith

theorem val_nonneg (a : BitVec 16) (h : 0 ≤ Zig.val true a) : Zig.val true a = Zig.val false a := by
  fsym_arith

/-- No signed overflow for small nonnegative operands. -/
theorem sadd_no_overflow (a b : BitVec 32) (h1 : 0 ≤ a.toInt) (h2 : a.toInt < 100) (h3 : 0 ≤ b.toInt)
    (h4 : b.toInt < 100) : a.saddOverflow b = false := by
  fsym_arith

open Zig Zig.FAssn in
/-- A narrowing signed `@intCast` of a value that fits keeps the signed value. -/
theorem intCast_signed_fits (P : FAssn) (a : BitVec 64) (h1 : -128 ≤ a.toInt) (h2 : a.toInt < 128) :
    FTotalTriple P (StateT.lift (Zig.intCast true true 8 a) : MemM (BitVec 8))
      (fun r => ⟪r.toInt = a.toInt⟫ ⋆ P) := by
  fsym

open Zig Zig.FAssn in
/-- After a narrowing unsigned `@intCast`, the result's value is the operand's (an equation in
the context, usable beyond `omega`). -/
theorem intCast_then_eq (P : FAssn) (a : BitVec 64) (h : a.toNat < 256) :
    FTotalTriple P (do let r ← (StateT.lift (Zig.intCast false false 8 a) : MemM (BitVec 8)); pure r.toNat)
      (fun v => ⟪v = a.toNat⟫ ⋆ P) := by
  fsym

open Zig Zig.FAssn in
/-- An unsigned value cast to a signed type that holds it. -/
theorem intCast_to_signed (P : FAssn) (a : BitVec 8) (h : a.toNat < 100) :
    FTotalTriple P (StateT.lift (Zig.intCast false true 8 a) : MemM (BitVec 8))
      (fun r => ⟪r.toInt = (a.toNat : Int)⟫ ⋆ P) := by
  fsym

open Zig Zig.FAssn in
/-- A nonnegative signed value cast to an unsigned type. -/
theorem intCast_to_unsigned (P : FAssn) (a : BitVec 32) (h1 : 0 ≤ a.toInt) :
    FTotalTriple P (StateT.lift (Zig.intCast true false 64 a) : MemM (BitVec 64))
      (fun r => ⟪(r.toNat : Int) = a.toInt⟫ ⋆ P) := by
  fsym

/-- A sum of at most `2 ^ 32` items of width 32 fits in 64 bits (a plain lemma). -/
theorem sum_fits (xs : List (BitVec 32)) (h : xs.length ≤ 2 ^ 32) : (xs.map BitVec.toNat).sum < 2 ^ 64 :=
  sum_toNat_lt (k := 32) xs h

set_option linter.unusedVariables false in
/-- Without a range premise the sum may wrap: nothing is proved. -/
example (a b : BitVec 8) : True := by
  fail_if_success
    have : (a + b).toNat = a.toNat + b.toNat := by fsym_arith
  trivial

open Zig Zig.FAssn in
set_option linter.unusedVariables false in
/-- Without a range premise a narrowing `@intCast` may panic: no step. -/
example (P : FAssn) (a : BitVec 64) : True := by
  fail_if_success
    have : FTotalTriple P (StateT.lift (Zig.intCast false false 8 a) : MemM (BitVec 8))
        (fun r => ⟪r.toNat = a.toNat⟫ ⋆ P) := by
      fsym
  trivial

set_option linter.unusedVariables false in
/-- Above the sign bit the signed reading differs: nothing is proved. -/
example (a : BitVec 16) : True := by
  fail_if_success
    have : a.toInt = (a.toNat : Int) := by fsym_arith
  trivial

set_option linter.unusedVariables false in
/-- `@truncate` may drop bits. -/
example (a : BitVec 64) : True := by
  fail_if_success
    have : (Zig.trunc 8 a).toNat = a.toNat := by fsym_arith
  trivial

set_option linter.unusedVariables false in
/-- Signed `+` of arbitrary operands may overflow. -/
example (a b : BitVec 32) : True := by
  fail_if_success
    have : a.saddOverflow b = false := by fsym_arith
  trivial

open Zig Zig.FAssn in
set_option linter.unusedVariables false in
/-- A negative value cast to an unsigned type panics: no step. -/
example (P : FAssn) (a : BitVec 32) (h : a.toInt < 0) : True := by
  fail_if_success
    have : FTotalTriple P (StateT.lift (Zig.intCast true false 64 a) : MemM (BitVec 64))
        (fun _ => P) := by
      fsym
  trivial

open Zig Zig.FAssn in
set_option linter.unusedVariables false in
/-- `128` does not fit in `i8`: no step. -/
example (P : FAssn) (a : BitVec 16) (h : a.toNat = 128) : True := by
  fail_if_success
    have : FTotalTriple P (StateT.lift (Zig.intCast false true 8 a) : MemM (BitVec 8))
        (fun _ => P) := by
      fsym
  trivial

/-! Implications (a loop invariant's `⟪s.it = none → x0 = none⟫`, ledger #arith-implications):
the premise is a fact for the conclusion; an implication among the facts gives its conclusion
once its premise normalizes to `True`; a fact that is the target closes it without `omega`. -/

/-- A premise that the facts refute. -/
theorem implies_refuted (p : Ptr) (x : Option Ptr) : some p = none → x = none := by
  fsym_arith

/-- An implication among the facts whose premise holds. -/
theorem implies_fact (y : BitVec 64) (h : (none : Option Ptr) = none → y.toNat = 3) :
    y.toNat < 4 := by
  fsym_arith

/-- … with a conclusion that is no arithmetic. -/
theorem implies_fact_target (x : Option Ptr) (h : (none : Option Ptr) = none → x = none) :
    x = none := by
  fsym_arith

open Zig Zig.FAssn in
/-- A postcondition fact that is an implication (a loop invariant's, at the next iteration). -/
theorem implies_post (P : FAssn) (p : Ptr) (x : Option Ptr) :
    FTotalTriple P (pure (some p) : MemM (Option Ptr)) (fun r => ⟪r = none → x = none⟫ ⋆ P) := by
  fsym

/-! ## Disjunctions, user functions of constructors, constructor equations (ledger #21)

The measure goals of a dispatch loop (`FTotalTriple.loop_dispatch`, a lexicographic order written
as a disjunction), the rank of a state (a user `Nat` function by `match`, evaluated on a
constructor with no `fsym_arith` tag: `unfoldUserValue`), and an exit's value. -/

/-- A disjunction whose second side holds. -/
theorem or_goal (n : Nat) : n < n ∨ 1 < 2 := by
  fsym_arith

/-- A lexicographic step from an order hypothesis. -/
theorem or_goal_imp (m n : Nat) : m ≤ n → m < n ∨ m = n ∧ 1 < 2 := by
  fsym_arith

/-- The states of a small machine and their ranks. -/
inductive Ph where
  | idle | count | done

def rk : Ph → Nat
  | .done => 0 | .count => 1 | .idle => 2

/-- A user `Nat` function on constructors, untagged. -/
theorem rank_of_ctor : rk .count < rk .idle := by
  fsym_arith

/-- An exit that carries a value. -/
inductive Ex where
  | ret (n : Nat)
  | rep

/-- Constructors are injective for the solver: the fields' equation, by arithmetic. -/
theorem ctor_inj (acc N : Nat) (h : acc + 0 = N) : Ex.ret acc = Ex.ret N := by
  fsym_arith

open Zig Zig.FAssn in
/-- … in a return's entailment (a machine's exit `machExit.ret acc` against `.ret N`), and the
rank of the returned state. -/
theorem ctor_inj_post (P : FAssn) (acc N : Nat) (h : acc = N) :
    FTotalTriple P (pure (Ex.ret acc, Ph.count) : MemM (Ex × Ph))
      (fun r => ⟪r.1 = .ret N ∧ rk r.2 < rk .idle⟫ ⋆ P) := by
  fsym

/-! ## Casts and bit counts of word literals (ledger #21a)

`fsym_norm` evaluates `@intCast`, `@ctz`, `@clz`, `@popCount`, `@truncate` and `Zig.val` of a word
literal to a literal width (`reduceLitIntCast`, `reduceLitWordCore`). Each equation below is
closed by that simproc alone (no lemma of the cast): what it rewrites to is exactly the
definition's value, as a literal `v#w`; an `@intCast` out of range rewrites to its `throw` (with
the `safe` flag of the cast). Operands are word literals as the translator emits them (a negative
value is its two's-complement word: `0xff80 : BitVec 16` is `-128`). -/

section Lits
open Zig.Auto

/-- Unsigned to unsigned: in range, at the top boundary, one past it. -/
example : Zig.intCast false false 8 (255 : BitVec 16) = pure 255#8 := by
  simp only [reduceLitIntCast]
example : Zig.intCast false false 8 (256 : BitVec 16) = throw (.ifSafe true .overflow) := by
  simp only [reduceLitIntCast]
/-- … the unchecked form panics as illegal behaviour (`Error.ifSafe false`). -/
example : Zig.intCast false false 8 (256 : BitVec 16) false = throw (.ifSafe false .overflow) := by
  simp only [reduceLitIntCast]

/-- Signed to signed: both boundaries (`-128`, `127`) and one past each (`-129`, `128`). -/
example : Zig.intCast true true 8 (0xff80 : BitVec 16) = pure 128#8 := by
  simp only [reduceLitIntCast]
example : Zig.intCast true true 8 (127 : BitVec 16) = pure 127#8 := by
  simp only [reduceLitIntCast]
example : Zig.intCast true true 8 (0xff7f : BitVec 16) = throw (.ifSafe true .overflow) := by
  simp only [reduceLitIntCast]
example : Zig.intCast true true 8 (128 : BitVec 16) = throw (.ifSafe true .overflow) := by
  simp only [reduceLitIntCast]

/-- Across signedness: `-1` to an unsigned type, an unsigned value above the signed range, a
widening of `-1`. -/
example : Zig.intCast true false 64 (0xff : BitVec 8) = throw (.ifSafe true .overflow) := by
  simp only [reduceLitIntCast]
example : Zig.intCast false true 8 (200 : BitVec 8) = throw (.ifSafe true .overflow) := by
  simp only [reduceLitIntCast]
example : Zig.intCast false true 8 (127 : BitVec 8) = pure 127#8 := by
  simp only [reduceLitIntCast]
example : Zig.intCast true true 64 (0xff : BitVec 8) = pure 0xffffffffffffffff#64 := by
  simp only [reduceLitIntCast]

/-- Zero-width targets hold only `0`. -/
example : Zig.intCast false false 0 (0 : BitVec 8) = pure 0#0 := by simp only [reduceLitIntCast]
example : Zig.intCast true true 0 (1 : BitVec 8) = throw (.ifSafe true .overflow) := by
  simp only [reduceLitIntCast]

/-- Bit counts (zero counts the width), truncation and the value of literals. -/
example : Zig.ctz 7 (8 : BitVec 64) = 3#7 := by simp only [reduceLitCtz]
example : Zig.ctz 7 (0 : BitVec 64) = 64#7 := by simp only [reduceLitCtz]
example : Zig.clz 7 (1 : BitVec 64) = 63#7 := by simp only [reduceLitClz]
example : Zig.popcount 4 (0xff : BitVec 64) = 8#4 := by simp only [reduceLitPopcount]
example : Zig.trunc 8 (0x1ff : BitVec 16) = 255#8 := by simp only [reduceLitTrunc]
example : Zig.val true (0xff : BitVec 8) = -1 := by simp only [reduceLitVal]
example : Zig.val false (0xff : BitVec 8) = 255 := by simp only [reduceLitVal]

/-- `mem.Alignment.fromByteUnits 8`: `ctz`, then `intCast` to the `u6` log2. -/
example : Zig.intCast false false 6 (Zig.ctz 7 (8 : BitVec 64)) = pure 3#6 := by
  simp only [reduceLitCtz, reduceLitIntCast]

set_option linter.unusedVariables false in
/-- A symbolic operand is not evaluated. -/
example (a : BitVec 16) : True := by
  fail_if_success
    have : Zig.intCast false false 8 a = pure (a.setWidth 8) := by simp only [reduceLitIntCast]
  trivial

end Lits

/-! ## A probe's budget (`withBudget`, ledger #probe-case-budget)

A probe searches the case facts within a budget of heartbeats of its own. These checks spend the
budget at once (`IO.addHeartbeats`); a misbehaving engine fails the elaboration. -/

section Budget
open Lean Meta Elab Tactic Zig.Auto

/-- **A budget hit outside `omega`** (the rewrite of a split term, `omegaFactsOn`): the probe
fails with `none`; the heartbeat exception does not escape to end the run. -/
def budget_outside_omega : MetaM Unit :=
  withLocalDeclD `a (mkConst ``Nat) fun a => withLocalDeclD `b (mkConst ``Nat) fun b => do
  let sub ← mkAppM ``HSub.hSub #[a, b]
  withLocalDeclD `h (← mkAppM ``LE.le #[sub, mkNatLit 10]) fun h => do
  let ty ← mkAppM ``LE.le #[sub, mkNatLit 11]
  let r ← withBudget 1 do
    IO.addHeartbeats 2000
    omegaFactsOn #[(h, ← inferType h)] ty
  if r.isSome then throwError "budget_outside_omega: a proof past the budget"

run_meta budget_outside_omega

/-- **No failure cached past the budget**: a case probe of a split term (`detProbe`) that fails
because its budget ran out is not recorded; the same probe outside the budget, in the same run,
is tried and succeeds. -/
def budget_no_failure_cache : MetaM Unit := do
  let id ← fsymRunCounter.modifyGet fun n => (n + 1, n + 1)
  fsymRuns.modify (·.insert id (← RunCaches.new))
  try
    withOptions (·.set `fsym.run id) <|
    withLocalDeclD `a (mkConst ``Nat) fun a => withLocalDeclD `b (mkConst ``Nat) fun b => do
    let prop ← mkAppM ``LE.le #[b, a]
    withLocalDeclD `h prop fun h => do
    let key := mkApp2 (mkConst `fsym.det) (← mkAppM ``HSub.hSub #[a, b]) prop
    let r ← withBudget 1 do
      IO.addHeartbeats 2000
      detProbe key #[h] (omegaRaw #[h] prop)
    if r.isSome then throwError "budget_no_failure_cache: a proof past the budget"
    if (← detProbe key #[h] (omegaRaw #[h] prop)).isNone then
      throwError "budget_no_failure_cache: the failure past the budget was cached"
  finally fsymRuns.modify (·.erase id)

run_meta budget_no_failure_cache

/-- **The context's limit binds a budget**: a budget above what remains of `maxHeartbeats` ends
at that limit, and its exception is rethrown (the limit ends the run), not a probe's `none`. -/
def budget_within_limit : MetaM Unit := do
  let r ← tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := 5000 }) <| withCurrHeartbeats do
      some <$> withBudget 10000 do
        IO.addHeartbeats 100000
        Core.checkSystem "budget_within_limit"
        return some ())
    fun ex => if ex.isMaxHeartbeat then pure none else throw ex
  if r.isSome then throwError "budget_within_limit: the budget raised the context's limit"

run_meta budget_within_limit

/-- **A failed question is searched once per run** (`RunCaches.omegaFail`, ledger
#refuted-target-case-search): `omega` splits on the ten case facts before it gives up, and the same
question of the same facts, after a restore of the walk's arithmetic too, costs almost nothing.
Another fact makes another question, which is searched and proved; another run searches again. A failure
under a limit, of heartbeats or of the recursion depth, is not kept: with room the same question is proved. -/
def failed_question_once : MetaM Unit := do
  let nat := mkConst ``Nat
  let decls := (Array.range 10).map fun i => (Name.mkSimple s!"x{i}", nat)
  withLocalDeclsDND decls fun xs => do
    let case (x : Expr) : MetaM Expr := do
      return mkOr (← mkEq x (mkNatLit 0)) (← mkEq x (mkNatLit 3))
    let facts ← xs.mapIdxM fun i x => return (Name.mkSimple s!"h{i}", ← case x)
    withLocalDeclsDND facts fun hs => do
    withLocalDeclD `small (← mkAppM ``LT.lt #[xs[0]!, mkNatLit 1]) fun small => do
      let ty ← mkEq xs[0]! (mkNatLit 0)
      let ask (hs : Array Expr) : MetaM (Bool × Nat) := do
        let h0 ← IO.getNumHeartbeats
        let r ← omegaRaw hs ty
        return (r.isSome, (← IO.getNumHeartbeats) - h0)
      let run (x : MetaM Unit) : MetaM Unit := do
        let id ← fsymRunCounter.modifyGet fun n => (n + 1, n + 1)
        fsymRuns.modify (·.insert id (← RunCaches.new))
        try withOptions (·.set `fsym.run id) x finally fsymRuns.modify (·.erase id)
      let first ← IO.mkRef 0
      run do
        let restore ← (← caches).saveArith
        let (ok, cost) ← ask hs
        first.set cost
        restore
        let (ok', cost') ← ask hs
        if ok || ok' then throwError "failed_question_once: proved without the fact"
        unless 20 * cost' < cost do throwError "failed_question_once: searched again, {cost'} after {cost}"
        unless (← ask (hs.push small)).1 do throwError "failed_question_once: not asked again with another fact"
      run do
        let (_, cost) ← ask hs
        unless 2 * cost > (← first.get) do throwError "failed_question_once: a failure outlived its run"
      -- a provable question that a limit stops is asked again (one run for each limit)
      run do
        let r ← withBudget 1 do
          IO.addHeartbeats 2000
          omegaRaw #[small] ty
        if r.isSome then throwError "failed_question_once: a proof past the budget"
        unless (← ask #[small]).1 do throwError "failed_question_once: a failure past the budget was kept"
      run do
        let r ← withTheReader Core.Context (fun c => { c with currRecDepth := 19998, maxRecDepth := 20000 }) do
          omegaRaw #[small] ty
        if r.isSome then throwError "failed_question_once: a proof past the recursion depth"
        unless (← ask #[small]).1 do throwError "failed_question_once: a failure past the recursion depth was kept"
      -- a fact whose proof has an undeclared unknown is refused, and the same fact with a good proof is not
      run do
        let lt ← inferType small
        let s ← saveState
        let gone ← mkFreshExprMVar lt
        s.restore
        let bad ← mkExpectedTypeHint gone lt
        if (← ask #[bad]).1 then throwError "failed_question_once: a proof with an undeclared unknown"
        unless (← ask #[small]).1 do throwError "failed_question_once: the refusal was kept for the question"

run_meta failed_question_once

/-- **A disequality whose side the facts decide is a strict order** (ledger
#undecided-eq-branch-cost): `¬x = 24` with `24 ≤ x`, the negative branch of a test on a computed
size, decides the twelve case facts `x ≤ 24 ∨ y i ≤ 5`. With the disequality before them, the cost
of a goal that fails about doubles with each case fact for `omega` alone (22k heartbeats at ten of
them); as `24 < x` it prunes each. After them it costs nothing, so the order here matters. -/
example (x : Nat) (y : Fin 12 → Nat) (hc : ∀ i, x ≤ 24 ∨ y i ≤ 5) (hl : 24 ≤ x) (hn : ¬x = 24) :
    True := by
  run_tac withMainContext do withRunCaches do
    let [y, hc, hl, hn] ← [`y, `hc, `hl, `hn].mapM fun n =>
      return (← getLocalDeclFromUserName n).toExpr | failure
    let cs ← (Array.finRange 12).mapM fun i => do
      let pf := mkApp hc (toExpr i)
      return (pf, ← instantiateMVars (← inferType pf))
    let facts := #[(hl, ← inferType hl), (hn, ← inferType hn)] ++ cs
    let bound (n : Nat) := mkAppM ``LE.le #[mkApp y (toExpr (0 : Fin 12)), mkNatLit n]
    if (← omegaFactsOn facts (← bound 5)).isNone then throwError "a true goal was not proved"
    let h0 ← IO.getNumHeartbeats
    if (← omegaFactsOn facts (← bound 4)).isSome then throwError "a false goal was proved"
    let used := ((← IO.getNumHeartbeats) - h0) / 1000
    if used > 5000 then throwError "the case facts were searched: {used} heartbeats"
  trivial

end Budget

/-! ## Questions decided or avoided before `omega`'s search (ledger #refuted-target-case-search)

`omega` eliminates every variable of a consistent problem before it gives up or looks at the sides of a
disequality, so one needless question can cost more than the rest of a walk. The checks read off a run which
questions `omega` was asked (`RunCaches.omegaFail`, `RunCaches.omegaProved`). Beside each, a false statement
stays unproved. -/

section Avoided
open Lean Meta Elab Tactic Zig.Auto

/-- `x` in a run of its own. -/
def inRun {α : Type} (x : MetaM α) : MetaM α := do
  let id ← fsymRunCounter.modifyGet fun n => (n + 1, n + 1)
  fsymRuns.modify (·.insert id (← RunCaches.new))
  try withOptions (·.set `fsym.run id) x finally fsymRuns.modify (·.erase id)

/-- The questions that `omega` failed to prove in the run: the statement and the facts' propositions. -/
def failedQuestions : MetaM (List (Expr × Array Expr)) := do
  return (← (← caches).omegaFail.get).toList.map (·.2)

/-- `u % 2 ^ k = 0`. -/
def multiple (u k : Expr) : MetaM Expr := do
  mkEq (← mkAppM ``HMod.hMod #[u, ← mkAppM ``HPow.hPow #[mkNatLit 2, k]]) (mkNatLit 0)

/-- `x` with four naturals, an exponent and the facts that `facts` states of them. -/
def withFacts (facts : Array Expr → Expr → MetaM (Array Expr)) (x : Array Expr → Expr → Array Expr → MetaM Unit) :
    MetaM Unit :=
  withLocalDeclsDND ((Array.range 4).map fun i => (Name.mkSimple s!"x{i}", mkConst ``Nat)) fun xs =>
  withLocalDeclD `k (mkConst ``Nat) fun k => do
    let decls := (← facts xs k).mapIdx fun i t => (Name.mkSimple s!"h{i}", t)
    withLocalDeclsDND decls fun hs => inRun (x xs k hs)

/-- **A question is asked first from the facts about its own atoms** (`ownFacts`): the proof of an identity uses
no other fact, and no search through the others was made. -/
def own_facts_first : MetaM Unit :=
  withFacts (fun xs _ => return #[mkNatLE (mkNatAdd xs[0]! xs[2]!) xs[1]!, mkNatLE xs[3]! xs[2]!]) fun xs _ hs => do
    let sum := mkNatAdd xs[0]! xs[1]!
    if (← omegaFacts hs (← mkEq sum (mkNatAdd xs[1]! xs[0]!))).isNone then throwError "own_facts_first: not proved"
    unless (← (← caches).omegaProved.get).toList.all fun ((_, _, facts), _) => facts.isEmpty do
      throwError "own_facts_first: asked from every fact"
    -- (what needs a fact about another atom is still proved, and a false statement is not)
    if (← omegaFacts hs (mkNatLE xs[3]! xs[1]!)).isNone then throwError "own_facts_first: a proof is lost"
    if (← omegaFacts hs (← mkEq sum xs[0]!)).isSome then throwError "own_facts_first: proved a false statement"

run_meta own_facts_first

/-- **A question about an exponent is asked from the facts about the exponent** (`relevantFacts`), not from those
about its power, which do not decide it. The power's facts still give the exponent's bound. -/
def exponent_alone : MetaM Unit :=
  withFacts (fun xs k => do
      let p ← mkAppM ``HPow.hPow #[mkNatLit 2, k]
      return #[mkNatLE (mkNatAdd xs[0]! p) xs[1]!,
        ← mkEq (← mkAppM ``HMod.hMod #[xs[0]!, mkNatLit 8]) (mkNatLit 0)]) fun xs k hs => do
    discard <| extraFacts hs (mkNatLE xs[0]! xs[1]!)
    let asked := (← failedQuestions).filter fun (ty, _) => ty == mkNatLE (mkNatLit 3) k
    if asked.isEmpty then throwError "exponent_alone: the question was not asked"
    if asked.any fun (_, facts) => facts.any (·.containsFVar xs[0]!.fvarId!) then
      throwError "exponent_alone: asked from the facts about the power"

run_meta exponent_alone

example (z k : Nat) (hp : 8 ≤ 2 ^ k) (h : z % 2 ^ k = 0) : z % 8 = 0 := by fsym_arith
example (z k : Nat) (hp : 4 ≤ 2 ^ k) (h : z % 2 ^ k = 0) : True := by
  fail_if_success have : z % 8 = 0 := by fsym_arith
  trivial

/-- **Of a remainder that a fact says is `0` nothing is asked** but whether the number is positive. -/
def known_multiple : MetaM Unit :=
  withFacts (fun xs k => return #[← multiple xs[0]! k, mkNatLE xs[1]! xs[0]!]) fun xs k hs => do
    discard <| extraFacts hs (mkNatLE xs[0]! xs[1]!)
    let p ← mkAppM ``HPow.hPow #[mkNatLit 2, k]
    if (← failedQuestions).any fun (ty, _) => ty.isAppOfArity ``Eq 3 && ty.appArg! == p then
      throwError "known_multiple: asked whether the multiple is the power"

run_meta known_multiple

/-- A positive multiple of `2 ^ k` is at least `2 ^ k`, and one below it is `0`; one that may be `0` need not be. -/
example (z k : Nat) (h : z % 2 ^ k = 0) (hz : 0 < z) : 2 ^ k ≤ z := by fsym_arith
example (z k : Nat) (h : z % 2 ^ k = 0) (hz : z < 2 ^ k) : z = 0 := by fsym_arith
example (z k : Nat) (h : z % 2 ^ k = 0) : True := by
  fail_if_success have : 2 ^ k ≤ z := by fsym_arith
  trivial

/-- **The congruence of remainders asks first about the terms over the same atoms** (`modCongr`): not whether a
sum is another sum, which the facts do not decide. -/
def congr_same_atoms : MetaM Unit :=
  withFacts (fun xs k => return #[← multiple (mkNatAdd xs[2]! xs[3]!) k, ← multiple (mkNatAdd xs[0]! xs[1]!) k])
    fun xs k hs => do
      if (← modCongr hs (← multiple (mkNatAdd xs[1]! xs[0]!) k)).isNone then throwError "congr_same_atoms: not proved"
      unless (← failedQuestions).isEmpty do throwError "congr_same_atoms: asked about the other sum"
      if (← modCongr hs (← multiple (mkNatAdd xs[1]! xs[2]!) k)).isSome then
        throwError "congr_same_atoms: proved a false statement"

run_meta congr_same_atoms

set_option linter.unusedVariables false in
/-- **Another spelling of a known multiple is found before the solver's own questions** about the remainder
(`arithCore`): whether it is `0` because the number is the power. -/
example (a b c k : Nat) (hc : c ≤ a) (h : (a + 24 + b) % 2 ^ k = 0) : True := by
  run_tac withMainContext do
    let [a, b, k] ← [`a, `b, `k].mapM fun n => return (← getLocalDeclFromUserName n).toExpr | failure
    let ask (e : Expr) : TacticM (Bool × List (Expr × Array Expr)) := do
      let g ← mkFreshExprMVar (← multiple e k)
      withRunCaches do return (← arithCore g.mvarId!, ← failedQuestions)
    let sum := mkNatAdd (mkNatAdd b a) (mkNatLit 24)
    let (true, failed) ← ask sum | throwError "another spelling: not proved"
    let p ← mkAppM ``HPow.hPow #[mkNatLit 2, k]
    if failed.any fun (ty, _) => ty.isAppOfArity ``Eq 3 && ty.appArg! == p then
      throwError "another spelling: the solver's questions came first"
    if (← ask (mkNatAdd sum (mkNatLit 1))).1 then throwError "another spelling: proved a false statement"
  trivial

/-- **A proved question is proved once per run** (`RunCaches.omegaProved`), and its certificate is applied to the
proofs at hand. It is no answer to the question from other facts. -/
def proved_question_once : MetaM Unit :=
  withFacts (fun xs _ => return #[mkNatLE xs[2]! xs[3]!, mkNatLE xs[0]! xs[1]!, mkNatLE xs[0]! xs[1]!,
      mkNatLE xs[0]! (mkNatAdd xs[1]! (mkNatLit 1))]) fun xs _ hs => do
    let ty := mkNatLE xs[0]! (mkNatAdd xs[1]! (mkNatLit 0))
    let ask (i : Nat) := omegaRaw #[hs[0]!, hs[i]!] ty
    let entries : MetaM Nat := return (← (← caches).omegaProved.get).toList.length
    let some _ ← ask 1 | throwError "proved_question_once: not proved"
    unless (← entries) == 1 do throwError "proved_question_once: not kept"
    -- (without a search: one would exceed the budget, which is spent)
    let some pf ← withBudget 1 do
        IO.addHeartbeats 2000
        ask 2
      | throwError "proved_question_once: searched again"
    Meta.check pf
    unless ← isDefEq (← inferType pf) ty do throwError "proved_question_once: {pf} does not prove {ty}"
    if pf.containsFVar hs[1]!.fvarId! || !pf.containsFVar hs[2]!.fvarId! then
      throwError "proved_question_once: not from the facts at hand"
    -- (a weaker fact in its place, and no fact)
    if (← ask 3).isSome then throwError "proved_question_once: reused for another fact"
    if (← omegaRaw #[hs[0]!] ty).isSome then throwError "proved_question_once: reused without the fact"

run_meta proved_question_once

/-- **`carve` tries the region with the nearest start first**: for a part at `p + 24 + i` the region at `p + 24`
before those at `p + 16` and `p`, whatever the state's order. The others stay in the list. -/
def carve_order : MetaM Unit := do
  let bytes ← mkAppM ``Array #[mkConst ``Zig.Byte]
  withLocalDeclD `p (mkConst ``Zig.Ptr) fun p => withLocalDeclD `q (mkConst ``Zig.Ptr) fun q =>
    withLocalDeclD `i (mkConst ``Int) fun i => withLocalDeclD `K (mkConst ``Zig.BlockKind) fun K =>
    withLocalDeclD `bs bytes fun bs => inRun do
      let add (p : Expr) (n : Nat) := mkAppM ``Zig.Ptr.add #[p, mkIntLit n]
      let regionAt (p : Expr) := mkRegion p (mkNatLit 0) (mkNatLit 64) K (mkNatLit 1) bs
      let ats := #[← regionAt q, ← regionAt p, ← regionAt (← add p 16), ← regionAt (← add p 24),
        ← regionAt (← add p 32)]
      let order ← carveOrder ats (← mkAppM ``Zig.Ptr.add #[← add p 24, i])
      unless order == #[3, 2, 1, 0, 4] do throwError "carve_order: {order}"

run_meta carve_order

end Avoided

/-! ## Shared certificates (`omegaRaw`; docs/proof-automation.md, "`omega`'s certificates are
shared") -/

section Shared
open Lean Meta Zig.Auto

/-- **The certificates of a run are maximally shared**, each and together: hash-consing them
again finds no duplicate node. The problem chains four facts over five atoms, so a certificate
combines constraints in several steps over the same coefficient lists; the second goal of the
run uses the same facts and atoms. (Core `omega` alone: 2576 nodes for 739 distinct ones on the
first goal.) Nor does the run keep `omega`'s goals, which hold the certificate unshared. A
problem with an unknown is still proved. -/
def omega_proofs_shared : MetaM Unit := do
  let id ← fsymRunCounter.modifyGet fun n => (n + 1, n + 1)
  fsymRuns.modify (·.insert id (← RunCaches.new))
  try
    withOptions (·.set `fsym.run id) <|
    withLocalDeclD `a (mkConst ``Nat) fun a => withLocalDeclD `b (mkConst ``Nat) fun b =>
    withLocalDeclD `c (mkConst ``Nat) fun c => withLocalDeclD `d (mkConst ``Nat) fun d =>
    withLocalDeclD `e (mkConst ``Nat) fun e => do
    let le (x y : Expr) := mkAppM ``LE.le #[x, y]
    let add (x y : Expr) := mkAppM ``HAdd.hAdd #[x, y]
    let t1 ← le (← add a b) c
    let t2 ← le (← add c d) e
    let t3 ← le e (mkNatLit 10)
    let t4 ← le (mkNatLit 1) b
    let ty1 ← mkAppM ``LT.lt #[← add a d, mkNatLit 10]
    let ty2 ← le (← add (← add a b) d) (mkNatLit 10)
    withLocalDeclD `h1 t1 fun h1 => withLocalDeclD `h2 t2 fun h2 =>
    withLocalDeclD `h3 t3 fun h3 => withLocalDeclD `h4 t4 fun h4 => do
    let goals : MetaM Nat := return (← getMCtx).decls.foldl (fun n _ _ => n + 1) 0
    let before ← goals
    let some p1 ← omegaRaw #[h1, h2, h3, h4] ty1 | throwError "omega_proofs_shared: no proof"
    let some p2 ← omegaRaw #[h1, h2, h3, h4] ty2 | throwError "omega_proofs_shared: no proof"
    -- `omega`'s own goals hold the unshared certificate: none is kept
    let after ← goals
    unless after == before do
      throwError "omega_proofs_shared: {before} goals before omega, {after} after"
    for (p, ty) in [(p1, ty1), (p2, ty2)] do
      Meta.check p
      unless ← isDefEq (← inferType p) ty do throwError "omega_proofs_shared: {p} does not prove {ty}"
    -- facts that are proof terms, not locals, enter `omega` as locals and are substituted back:
    -- the proof type-checks in the context, states the target and mentions none of those locals
    let f1 ← mkAppM ``Nat.le_trans #[h1, ← mkAppM ``Nat.le_add_right #[c, d]]
    let f2 ← mkAppM ``Nat.le_trans #[h2, h3]
    let ty3 ← le (← add a b) (mkNatLit 10)
    let some p3 ← omegaRaw #[f1, h4, f2] ty3 | throwError "omega_proofs_shared: no proof from terms"
    Meta.check p3
    unless ← isDefEq (← inferType p3) ty3 do
      throwError "omega_proofs_shared: {p3} does not prove {ty3}"
    let lctx ← getLCtx
    if p3.hasAnyFVar (fun f => !lctx.contains f) then
      throwError "omega_proofs_shared: a local of `omega`'s context is left in {p3}"
    unless (p3.find? (· == f1)).isSome && (p3.find? (· == f2)).isSome do
      throwError "omega_proofs_shared: the facts' proofs are not in {p3}"
    unless (← goals) == before do throwError "omega_proofs_shared: goals kept (facts as terms)"
    for (what, x) in [("the first", p1), ("both", mkApp2 (mkConst ``Prod.mk) p1 p2)] do
      let n ← x.numObjs
      let m ← (ShareCommon.shareCommon' x).numObjs
      unless n == m do throwError "omega_proofs_shared: {what}: {n} term nodes, {m} distinct"
    -- a problem with an unknown is solved at the context's depth, as before the sharing
    let w ← mkFreshExprMVar (mkConst ``Nat)
    let some _ ← omegaRaw #[h1] (← le w (← add w (mkNatLit 1)))
      | throwError "omega_proofs_shared: no proof of ?w ≤ ?w + 1"
    -- terms that differ only in a binder's name or annotation stay apart
    let tbl ← IO.mkRef {}
    let fs := [(`x, .default), (`y, .default), (`x, .implicit)].map fun (n, bi) =>
      mkLambda n bi (mkConst ``Nat) (.bvar 0)
    for e in fs do
      unless (← internTerms tbl e).equal e do
        throwError "omega_proofs_shared: {e} interned as a different term"
    -- `Nat`, `#0` and the three functions
    let size ← (← tbl.get).foldM (fun n _ => pure (n + 1)) (0 : Nat)
    unless size == 5 do throwError "omega_proofs_shared: binder names or annotations merged: {size}"
  finally fsymRuns.modify (·.erase id)

run_meta omega_proofs_shared

end Shared

/-! ### A fact in normal form states it (`mpResult`, `normFacts`)

A simp result whose last steps have no proof (a `dsimproc`'s fold, `Nat.reduceSub`) keeps the
proof of the steps before: `pf : P = Q` with `r.expr` past `Q`. The fact must state `r.expr`, not
`Q`, or the second pass (`renormFacts`) reads `Q` and folds it again on every failed side goal
(PageSpec's `bs.size ≤ 18446744073709551616 - 4096`, 41 times in `remap_spec`). -/
section Stated
open Lean Meta Zig.Auto

run_meta do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
  let two64 := mkNatLit 18446744073709551616
  let q ← mkAppM ``LE.le #[x, ← mkAppM ``HSub.hSub #[two64, mkNatLit 4096]]
  let nf ← mkAppM ``LE.le #[x, mkNatLit 18446744073709547520]
  withLocalDeclD `h q fun h => do
  -- a proof of the steps with a proof (none here: `Q = Q`), the fold after it without one
  let r : Simp.Result := { expr := nf, proof? := some (← mkEqRefl q) }
  let p ← mpResult r h
  Meta.check p
  let ty ← inferType p
  unless ty == nf do throwError "mpResult: the fact states {ty}, not its normal form {nf}"
  -- a result whose proof states it keeps the proof as it is
  let r' : Simp.Result := { expr := q, proof? := some (← mkEqRefl q) }
  unless (← inferType (← mpResult r' h)) == q do throwError "mpResult: {q} not kept"

end Stated

/-! ## `Bool` results as propositions (`ZigLean/Range.lean`)

Two `Bool` results agree when their propositions are equivalent: a recursive step's parity
(`Proofs/Recursion/Proofs.lean`), a word comparison, a negated decision. A disagreement is not
proved. -/

section BoolResults

example (a b : Nat) (h : a + 1 = b) : (a % 2 == 1) = (b % 2 == 0) := by fsym_arith

example (x y : BitVec 32) (h : x.toNat + (1#32).toNat = y.toNat) :
    (x.toNat % 2 == 0) = (y.toNat % 2 == 1) := by fsym_arith

example (x y : BitVec 8) (h : x.toNat = y.toNat) : (x == y) = decide (y.toNat ≤ x.toNat ∧ x.toNat ≤ y.toNat) := by
  fsym_arith

example (a b : Nat) (h : a < b) : (!decide (b ≤ a)) = (a == a) := by fsym_arith

example (a b : Nat) (h : a + 1 = b) : True := by
  fail_if_success have : (a % 2 == 0) = (b % 2 == 0) := by fsym_arith
  trivial

end BoolResults

section Closing
open Zig Zig.FAssn

/-- The conclusion fixes `n` and `r`. Only the last premise determines `p`, and the
preceding one needs the arithmetic interpretation of a word literal. -/
example (P : FAssn) (f : BitVec 8 → BitVec 8) (n p r : BitVec 8)
    (step : ∀ a b x : BitVec 8, a.toNat ≤ 12 → b.toNat + 1 = a.toNat →
      x.toNat = a.toNat * (f b).toNat → x = f a)
    (hb : n.toNat ≤ 12) (hp : p.toNat + (1#8).toNat = n.toNat)
    (hr : r.toNat = n.toNat * (f p).toNat) :
    FTotalTriple P (pure r : MemM (BitVec 8)) (fun v => ⟪v = f n⟫ ⋆ P) := by
  fsym [step]

/-- The same step cannot close the goal without the bound. -/
example (P : FAssn) (f : BitVec 8 → BitVec 8) (n p r : BitVec 8)
    (step : ∀ a b x : BitVec 8, a.toNat ≤ 12 → b.toNat + 1 = a.toNat →
      x.toNat = a.toNat * (f b).toNat → x = f a)
    (hp : p.toNat + (1#8).toNat = n.toNat)
    (hr : r.toNat = n.toNat * (f p).toNat) : True := by
  fail_if_success
    have : FTotalTriple P (pure r : MemM (BitVec 8)) (fun v => ⟪v = f n⟫ ⋆ P) := by
      fsym [step]
      done
  trivial

end Closing

/-! ## Bounds of an exponent inside a conjunction (ledger #conjunct-power-bound) -/

section PowerBounds

/-- The refuted branch of a page allocator's `map`: `2 ^ k > 4096` against `k ≤ 12`. -/
example (len k N : Nat) (h : len + 2 ^ k ≤ N ∧ k ≤ 12) : 2 ^ k - min 4096 (2 ^ k) = 0 := by
  fsym_arith

/-- A strict bound, and one in a nested conjunction. -/
example (len k N : Nat) (h : len ≤ N ∧ k < 13 ∧ 0 < N) : 2 ^ k < 8192 := by fsym_arith

/-- The other way: a bound of the power bounds the exponent. -/
example (k N : Nat) (h : N ≠ 0 ∧ 2 ^ k ≤ 4096) : k ≤ 12 := by fsym_arith

/-- One of two bounds is no bound. -/
example (len k N : Nat) (h : len + 2 ^ k ≤ N ∧ (k ≤ 12 ∨ len = 0)) : True := by
  fail_if_success have : 2 ^ k ≤ 4096 := by fsym_arith
  trivial

example (len k N : Nat) (h : len + 2 ^ k ≤ N ∧ k ≤ 13) : True := by
  fail_if_success have : 2 ^ k ≤ 4096 := by fsym_arith
  trivial

end PowerBounds

/-! ## Facts under a premise that is no arithmetic (ledger #bool-premise-fact) -/

section PremiseFacts
open Zig Zig.FAssn

structure Locals where
  ok : Bool
  n : Nat

/-- The goal's premise is a projection of a structure literal, the hypothesis' its value. -/
example (ok : Bool) (n sz v : Nat) (h : ok = true → sz = 24 + v - v % 2) :
    ({ ok, n } : Locals).ok = true → sz = 24 + v - v % 2 := by fsym_arith

/-- The conclusion used by arithmetic, one conjunct of the fact's. -/
example (s : Locals) (sz c : Nat) (h : (s.ok = true → sz = 24 + c - c % 2) ∧ s.n ≤ c) :
    s.ok = true → sz - 24 = c - c % 2 := by fsym_arith

/-- A conjunction as the premise, and a conclusion with a premise of its own. -/
example (b : Bool) (o : Option Nat) (x y : Nat) (h : b = true ∧ o = none → (x = 0 → y = 3) ∧ x = 0)
    (hb : b = true) (ho : o = none) : y + x = 3 := by fsym_arith

example (a b : Bool) (x : Nat) (h : a = true → b = true → x ≤ 3) (h' : a = true → b = true)
    (ha : a = true) : x < 4 := by fsym_arith

/-- A postcondition over the returned structure, whose value `r = s'` fixes after the fact about
it was tried (the exit of a loop over its locals). -/
example (ok : Bool) (n c v : Nat) (X : Nat → FAssn) :
    FTotalTriple (FAssn.ex fun sz : Nat => ⟪(ok = true → sz = 24 + v - v % 2) ∧ sz ≤ c⟫ ⋆ X sz)
      (pure ⟨ok, n⟩ : MemM Locals)
      (fun r => FAssn.ex fun s' => ⟪r = s'⟫ ⋆ FAssn.ex fun sz : Nat =>
        ⟪(s'.ok = true → sz = 24 + v - v % 2) ∧ sz ≤ c⟫ ⋆ X sz) := by
  fsym

/-- The same with the premise of the other result. -/
example (ok : Bool) (n v : Nat) (X : Nat → FAssn) : True := by
  fail_if_success
    have : FTotalTriple (FAssn.ex fun sz : Nat => ⟪ok = true → sz = v⟫ ⋆ X sz)
        (pure ⟨!ok, n⟩ : MemM Locals)
        (fun r => FAssn.ex fun s' => ⟪r = s'⟫ ⋆ FAssn.ex fun sz : Nat =>
          ⟪s'.ok = true → sz = v⟫ ⋆ X sz) := by
      fsym
      done
  trivial

/-- A fact that denies the premise: the case is absurd. -/
example (b : Bool) (x : Nat) (h : b = true → x < x) (hb : b = true) : x = 7 := by fsym_arith

/-- The premise is no fact, or half of it is. -/
example (s : Locals) (b : Bool) (sz c : Nat) (h : s.ok = true → sz = c) (hb : b = true) : True := by
  fail_if_success have : sz = c := by fsym_arith
  fail_if_success have : b = true → sz = c := by fsym_arith
  trivial

example (a b : Bool) (x : Nat) (h : a = true ∧ b = true → x = 0) (ha : a = true) : True := by
  fail_if_success have : x = 0 := by fsym_arith
  trivial

end PremiseFacts

/-! ## A condition that is no arithmetic (`omegaDisch`)

The condition of an `if`, or a rewrite's side condition, over a Boolean term: it holds where it is a fact,
up to the proofs in it (the bound of an item's read). -/

section BoolConditions

structure Item where
  used : Bool
  size : BitVec 16
  deriving Inhabited

/-- The `if` of a fact, taken and not. -/
theorem if_taken (o : Item) (a b x : Nat) (h : o.used = true)
    (hfit : a + (if o.used = true then x else b) < 10) : a + x < 10 := by fsym_arith

theorem if_not_taken (o : Item) (a b x y : Nat) (h : ¬ o.used = true) (hy : y = a + b) :
    y = a + if o.used = true then x else b := by fsym_arith

set_option linter.unusedVariables false in
/-- Another item's test, and the test's negation, decide nothing. -/
example (o o' : Item) (a b x : Nat) (h : o'.used = true) (hn : a + b < 10)
    (hfit : a + (if o.used = true then x else b) < 10) : True := by
  fail_if_success have : a + x < 10 := by fsym_arith
  trivial

set_option linter.unusedVariables false in
example (o : Item) (a b x : Nat) (h : ¬ o.used = true)
    (hfit : a + (if o.used = true then x else b) < 10) : True := by
  fail_if_success have : a + x < 10 := by fsym_arith
  trivial

end BoolConditions

/-- `Zig.Auto.toNat_mul` rewrites the product in the proof term: with the definitional `BitVec.toNat_mul` the kernel
unfolded the multiplication by 16777619 (FNV-1a's prime) and ran out of memory. -/
theorem large_factor (x y : BitVec 32) (h : y = x * 16777619#32) : y.toNat = x.toNat * 16777619 % 2 ^ 32 := by
  fsym_arith

/-! ## The ≤0.16 casts between an integer and its lanes (`Zig.reprCastLanes`, ZigLean/VecCast.lean)

One rule for every width: the lanes are whole bytes, and neither side has padding. -/

section ReprCastLanes

example (v : Vector (BitVec 8) 32) : reprCast (BitVec 256) v = pure (BitCast.ofLanes v) := by simp only [reprCastLanes]
example (x : BitVec 256) : reprCast (Vector (BitVec 8) 32) x = pure (BitCast.toLanes x) := by simp only [reprCastLanes]
example (v : Vector (BitVec 32) 2) : reprCast (BitVec 64) v = pure (BitCast.ofLanes v) := by simp only [reprCastLanes]
example (v : Vector (BitVec 8) 1) : reprCast (BitVec 8) v = pure (BitCast.ofLanes v) := by simp only [reprCastLanes]

open Zig.FAssn in
/-- A walk reads a `u256` from its 32 bytes. -/
theorem word256 (v : Vector (BitVec 8) 32) :
    FTotalTriple FAssn.emp ((reprCast (BitVec 256) v : Result (BitVec 256)) : MemM (BitVec 256))
      (fun r => ⟪r = BitCast.ofLanes v⟫) := by
  fsym

/-- An integer of 24 bits has a byte of padding: no rule. -/
example (v : Vector (BitVec 8) 3) : True := by
  fail_if_success have : reprCast (BitVec 24) v = pure (BitCast.ofLanes v) := by simp only [reprCastLanes]
  trivial

/-- So have lanes of 24 bits. -/
example (x : BitVec 96) : True := by
  fail_if_success have : reprCast (Vector (BitVec 24) 4) x = pure (BitCast.toLanes x) := by simp only [reprCastLanes]
  trivial

end ReprCastLanes

end SepAuto.Arith
