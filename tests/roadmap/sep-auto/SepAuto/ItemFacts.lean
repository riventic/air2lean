import ZigLean.Sep.Fsym.Auto
import ZigLean.Sep.Fsym.AutoPrim

/-!
# Facts of items at their reads (`itemFacts`, `Auto.lean`; ledger #variants-specs-fsym)

A precondition about every item of an array or a list (`∀ x ∈ xs.toList, p x`, `∀ x ∈ xs`,
`∀ i (h : i < xs.size), p xs[i]`, a list's `∀ x ∈ l, p x`) is instantiated at the item that the
current command reads, with the read's own bound. Here `value` panics on an item whose payload is
undefined (`throw .unspecified`, a tagged union's undefined payload, MM-13), so each walk must
refute that case with the read item's fact: `fsym` splits the read item (a lifted `match`,
`StateT.lift (match xs[i] with …)`), and the case's constructor reaches the fact. A loop over all
items (`count`) needs it at each step. The rejected attempts: a precondition about another array,
about a part of the array that does not hold the read item, or under another bound, and a read
whose index may be past the end, each leave the panic unrefuted.
-/

namespace SepAuto.ItemFacts

open Zig Zig.FAssn Zig.Auto

/-- An item with a value, or one whose payload a retag left undefined. -/
inductive Item where
  | val (v : BitVec 8)
  | undef
  deriving Inhabited

/-- An item whose payload is defined. -/
def Item.Defined : Item → Prop
  | .val _ => True
  | .undef => False

/-- The item's value; an undefined payload is `.unspecified`. -/
def value (x : Item) : Result (BitVec 8) :=
  match x with
  | .val v => pure v
  | .undef => throw .unspecified

/-- The read of an item and its value. -/
def getAt (xs : Array Item) (i : usize) : MemM (BitVec 8) := do
  let x ← (StateT.lift (Zig.index xs i) : MemM Item)
  StateT.lift (value x)

/-- The items as a list (`∀ x ∈ xs.toList`). -/
theorem getAt_toList (P : FAssn) (xs : Array Item) (i : usize) (h : i.toNat < xs.size)
    (hd : ∀ x ∈ xs.toList, x.Defined) :
    FTotalTriple P (getAt xs i) (fun _ => P) := by
  fsym

/-- The array's own membership (`∀ x ∈ xs`). -/
theorem getAt_mem (P : FAssn) (xs : Array Item) (i : usize) (h : i.toNat < xs.size)
    (hd : ∀ x ∈ xs, x.Defined) :
    FTotalTriple P (getAt xs i) (fun _ => P) := by
  fsym

/-- The index form, with the read's own bound. -/
theorem getAt_index (P : FAssn) (xs : Array Item) (i : usize) (h : i.toNat < xs.size)
    (hd : ∀ j (hj : j < xs.size), xs[j].Defined) :
    FTotalTriple P (getAt xs i) (fun _ => P) := by
  fsym

/-- A list's item. -/
theorem get_list (P : FAssn) (l : List Item) (i : Nat) (h : i < l.length)
    (hd : ∀ x ∈ l, x.Defined) :
    FTotalTriple P (StateT.lift (value l[i]) : MemM (BitVec 8)) (fun _ => P) := by
  fsym

/-! ## A step about an item that it does not name

The command `k + y` reads no item: the context's fact `y.toNat = xs[i].toNat` does (or the test of the
item), and the hypothesis is instantiated there. -/

/-- `k` plus the widened item. -/
def addItem (xs : Array (BitVec 8)) (i : usize) (k : BitVec 32) : MemM (BitVec 32) := do
  let x ← (StateT.lift (Zig.index xs i) : MemM (BitVec 8))
  let y ← (StateT.lift (Zig.intCast false false 32 x) : MemM (BitVec 32))
  StateT.lift (Zig.add false k y)

theorem addItem_total (P : FAssn) (xs : Array (BitVec 8)) (i : usize) (k : BitVec 32) (h : i.toNat < xs.size)
    (hfit : ∀ j (hj : j < xs.size), k.toNat + xs[j].toNat < 2 ^ 32) :
    FTotalTriple P (addItem xs i k) (fun r => ⟪r.toNat = k.toNat + xs[i.toNat].toNat⟫ ⋆ P) := by
  fsym

/-- `k + 1` where the item is 0. -/
def addAtZero (xs : Array (BitVec 8)) (i : usize) (k : BitVec 32) : MemM (BitVec 32) := do
  let x ← (StateT.lift (Zig.index xs i) : MemM (BitVec 8))
  if Zig.lt false x 1#8 then StateT.lift (Zig.add false k 1#32) else pure k

theorem addAtZero_total (P : FAssn) (xs : Array (BitVec 8)) (i : usize) (k : BitVec 32) (h : i.toNat < xs.size)
    (hfit : ∀ j (hj : j < xs.size), xs[j].toNat < 1 → k.toNat + 1 < 2 ^ 32) :
    FTotalTriple P (addAtZero xs i k) (fun _ => P) := by
  fsym

/-! ## A loop over the items

`count` reads every item, takes its value (`value`) and counts it: a pure function's loop under
`StateT.lift`, by the body's registered invariant (`@[fsym_inv]`). -/

structure Locals where
  i : BitVec 64
  acc : BitVec 64
  deriving Inhabited

inductive Exit where
  | ret (v : BitVec 64)
  | brk
  | rep

def again : Exit → Bool
  | .rep => true
  | _ => false

/-- `for (xs) |x| { _ = value(x); acc += 1; }`. -/
def count.loop (xs : Array Item) (n : BitVec 64) : Zig.M Locals Exit := do
  let i ← pure ((← get).i)
  if Zig.lt false i n then (do
    let x ← Zig.call (Zig.index xs i)
    let _ ← Zig.call (value x)
    let a ← Zig.add false ((← get).acc) (1 : BitVec 64)
    modify (fun s => { s with acc := a })
    let i' ← Zig.add false i (1 : BitVec 64) (safe := false)
    modify (fun s => { s with i := i' })
    pure .rep)
  else (do
    pure .brk)

@[fsym_inv] def count.loop.inv (xs : Array Item) (_n : BitVec 64) (s : Locals) : FAssn :=
  ⟪s.i.toNat ≤ xs.size ∧ s.acc.toNat = s.i.toNat⟫

@[fsym_inv] def count.loop.meas (xs : Array Item) (_n : BitVec 64) (s : Locals) : Nat :=
  xs.size - s.i.toNat

@[fsym_inv] def count.loop.post (xs : Array Item) (_n : BitVec 64) (r : Exit × Locals) : FAssn :=
  ⟪r.1 = .brk ∧ r.2.acc.toNat = xs.size⟫

def count (xs : Array Item) : Result (BitVec 64) := do
  let e ← ((do
    modify (fun s => { s with i := (0 : BitVec 64) })
    modify (fun s => { s with acc := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (count.loop xs (Zig.len xs)) again) : Zig.M Locals Exit) with
    | .brk => (do
      let a ← pure ((← get).acc)
      pure (.ret a))
    | e => pure e) : Zig.M Locals Exit).run' (default : Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

/-- **Every item is read with its fact**: the step refutes the undefined payload of the item it
reads. -/
theorem count_total (R : FAssn) (xs : Array Item) (hs : xs.size < 2 ^ 64)
    (hd : ∀ x ∈ xs.toList, x.Defined) :
    FTotalTriple R (StateT.lift (count xs) : MemM (BitVec 64))
      (fun r => ⟪r.toNat = xs.size⟫ ⋆ R) := by
  fsym

/-! ## Rejected attempts

Each walk stops at a panic it cannot refute (`panic_not_refuted`, the read item's undefined
payload), or at the read's bound (an index past the end). The goals are inspected, never
admitted. -/

section
open Lean Meta Elab Tactic Zig.Auto.Report
set_option hygiene false
set_option linter.unusedVariables false

/-- The walk of `ty` leaves goals, one of them for `reason` (default: a panic it does not
refute). -/
def panicLeft (ty : Lean.Term) (reason := "panic_not_refuted") : TacticM Unit :=
    withMainContext do
  let g ← mkFreshExprSyntheticOpaqueMVar (← elabTerm ty none)
  let (gs, report) ← runReport g.mvarId!
  unless !gs.isEmpty && report.residuals.any (·.origin.reason == reason) do
    throwError "not rejected ({reason}): {line report}"

/-- A precondition about another array is not instantiated at `xs`'s item … -/
example (P : FAssn) (xs ys : Array Item) (i : usize) (h : i.toNat < xs.size)
    (hd : ∀ x ∈ ys.toList, x.Defined) : True := by
  run_tac panicLeft (← `(FTotalTriple P (getAt xs i) (fun _ => P)))
  trivial

/-- … nor one about a part of the array that need not hold the read item … -/
example (P : FAssn) (xs : Array Item) (i : usize) (h : i.toNat < xs.size)
    (hd : ∀ x ∈ xs.toList.drop 1, x.Defined) : True := by
  run_tac panicLeft (← `(FTotalTriple P (getAt xs i) (fun _ => P)))
  trivial

/-- … nor one under another bound (the items below `k`), which is not the read's … -/
example (P : FAssn) (xs : Array Item) (i : usize) (k : Nat) (h : i.toNat < xs.size)
    (hk : k ≤ xs.size) (hd : ∀ j (hj : j < k), (xs[j]'(Nat.lt_of_lt_of_le hj hk)).Defined) :
    True := by
  run_tac panicLeft (← `(FTotalTriple P (getAt xs i) (fun _ => P)))
  trivial

/-- … and an index that may be past the end reads no item: the read's own bound is the side
condition left. -/
example (P : FAssn) (xs : Array Item) (i : usize) (h : i.toNat ≤ xs.size)
    (hd : ∀ x ∈ xs.toList, x.Defined) : True := by
  run_tac panicLeft (← `(FTotalTriple P (getAt xs i) (fun _ => P))) "side_condition_not_proved"
  trivial

/-- A sum with the widened item, and a precondition about another array: the sum may overflow. -/
example (P : FAssn) (xs ys : Array (BitVec 8)) (i : usize) (k : BitVec 32) (h : i.toNat < xs.size)
    (hfit : ∀ j (hj : j < ys.size), k.toNat + ys[j].toNat < 2 ^ 32) : True := by
  run_tac panicLeft (← `(FTotalTriple P (addItem xs i k) (fun _ => P))) "side_condition_not_proved"
  trivial

/-- Items that are indices: the instance at `xs[i]` reads the item at that index, whose instance would read the
next one. A context fact that is an instance gives its own read only, so the walk ends, at the sum. -/
example (P : FAssn) (xs : Array (BitVec 8)) (i : usize) (k : BitVec 32) (h : i.toNat < xs.size)
    (hn : ∀ j (hj : j < xs.size), xs[j].toNat < xs.size)
    (ho : ∀ j (hj : j < xs.size), xs[j].toNat ≤ (xs[xs[j].toNat]'(hn j hj)).toNat) : True := by
  run_tac panicLeft (← `(FTotalTriple P (addItem xs i k) (fun _ => P))) "side_condition_not_proved"
  trivial

/-- The loop with a precondition about another array: its step leaves the panic. -/
example (R : FAssn) (xs ys : Array Item) (hs : xs.size < 2 ^ 64)
    (hd : ∀ x ∈ ys.toList, x.Defined) : True := by
  run_tac panicLeft (← `(FTotalTriple R (StateT.lift (count xs) : MemM (BitVec 64))
    (fun r => ⟪r.toNat = xs.size⟫ ⋆ R)))
  trivial

end

end SepAuto.ItemFacts
