import ZigLean.Sep.Full.Auto
import ZigLean.Sep.Full.AutoPrim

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

open Zig Zig.Full Zig.Full.FAssn Zig.Full.Auto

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
  unfold getAt; fsym

/-- The array's own membership (`∀ x ∈ xs`). -/
theorem getAt_mem (P : FAssn) (xs : Array Item) (i : usize) (h : i.toNat < xs.size)
    (hd : ∀ x ∈ xs, x.Defined) :
    FTotalTriple P (getAt xs i) (fun _ => P) := by
  unfold getAt; fsym

/-- The index form, with the read's own bound. -/
theorem getAt_index (P : FAssn) (xs : Array Item) (i : usize) (h : i.toNat < xs.size)
    (hd : ∀ j (hj : j < xs.size), xs[j].Defined) :
    FTotalTriple P (getAt xs i) (fun _ => P) := by
  unfold getAt; fsym

/-- A list's item. -/
theorem get_list (P : FAssn) (l : List Item) (i : Nat) (h : i < l.length)
    (hd : ∀ x ∈ l, x.Defined) :
    FTotalTriple P (StateT.lift (value l[i]) : MemM (BitVec 8)) (fun _ => P) := by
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

set_option linter.unusedVariables false

/-- A precondition about another array is not instantiated at `xs`'s item. -/
example (P : FAssn) (xs ys : Array Item) (i : usize) (h : i.toNat < xs.size)
    (hd : ∀ x ∈ ys.toList, x.Defined) : True := by
  fail_if_success
    have : FTotalTriple P (getAt xs i) (fun _ => P) := by
      unfold getAt; fsym
  trivial

/-- … nor one about a part of the array that need not hold the read item … -/
example (P : FAssn) (xs : Array Item) (i : usize) (h : i.toNat < xs.size)
    (hd : ∀ x ∈ xs.toList.drop 1, x.Defined) : True := by
  fail_if_success
    have : FTotalTriple P (getAt xs i) (fun _ => P) := by
      unfold getAt; fsym
  trivial

/-- … nor one under another bound (the items below `k`), which is not the read's … -/
example (P : FAssn) (xs : Array Item) (i : usize) (k : Nat) (h : i.toNat < xs.size)
    (hk : k ≤ xs.size) (hd : ∀ j (hj : j < k), (xs[j]'(Nat.lt_of_lt_of_le hj hk)).Defined) :
    True := by
  fail_if_success
    have : FTotalTriple P (getAt xs i) (fun _ => P) := by
      unfold getAt; fsym
  trivial

/-- … and an index that may be past the end reads no item. -/
example (P : FAssn) (xs : Array Item) (i : usize) (h : i.toNat ≤ xs.size)
    (hd : ∀ x ∈ xs.toList, x.Defined) : True := by
  fail_if_success
    have : FTotalTriple P (getAt xs i) (fun _ => P) := by
      unfold getAt; fsym
  trivial

/-- The loop with a precondition about another array: its step leaves the panic. -/
example (R : FAssn) (xs ys : Array Item) (hs : xs.size < 2 ^ 64)
    (hd : ∀ x ∈ ys.toList, x.Defined) : True := by
  fail_if_success
    have : FTotalTriple R (StateT.lift (count xs) : MemM (BitVec 64))
        (fun r => ⟪r.toNat = xs.size⟫ ⋆ R) := by
      fsym
  trivial

end SepAuto.ItemFacts
