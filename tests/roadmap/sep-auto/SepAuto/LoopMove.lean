import ZigLean.Sep.Full.AutoAll
import ZigLean.Sep.Full.ArrMove

/-!
# An invariant in closed form at its loop's entry (`@[fsym_inv]`, ledger #p09-closed-form-entry)

The item-move family (`ZigLean/Sep/Full/ArrMove.lean`, P09 S2e): a counted loop that copies the
item `i` of an array to the cell `i - 1` owns the array as `arr p (arrMove a0 s0.i.toNat 1 s.i.toNat)`
over its entry items `a0`, an unknown that the plan at the loop's entry assigns. There the state
holds `arr p w`, and the invariant's atom is `arr p (arrMove ?a0 1 1 1)`: the planner reads the
closed form in the list normal form (`fsym_arith`: the entry equation `arrMove_self`), takes
`?a0 := w` and proves the match in the same normal form.

* `entry_return`: the plan of a return, the closed form's items an existential.
* `shift_spec`: the loop by its registered invariant, the step and the exit by the library's
  updates `arrMove_upd` and `arrMove_exit_upd`.
* A closed form whose normal form is no state atom's is rejected.
-/

namespace SepAuto.LoopMove
open Zig Zig.Full Zig.Full.FAssn Zig.Full.Auto

/-- **An atom in closed form with unknown items**: `?a := w` from the normal form of
`arrMove ?a 1 1 1`. -/
theorem entry_return (p : Ptr) (w : List (BitVec 16)) :
    FTotalTriple (up (arr p w)) (pure () : MemM Unit)
      (fun _ => FAssn.ex fun a : List (BitVec 16) =>
        ⟪a.length = w.length⟫ ⋆ up (arr p (arrMove a 1 1 1))) := by
  fsym

set_option linter.unusedVariables false in
/-- Rejected: the closed form at a counter past its entry (`arrMove ?a 1 1 2`) has no normal form
that the state's array gives. -/
example (p : Ptr) (w : List (BitVec 16)) : True := by
  fail_if_success
    have : FTotalTriple (up (arr p w)) (pure () : MemM Unit)
        (fun _ => FAssn.ex fun a : List (BitVec 16) =>
          ⟪a.length = w.length⟫ ⋆ up (arr p (arrMove a 1 1 2))) := by
      fsym
      done
  trivial

structure Locals where
  i : BitVec 64
  deriving Inhabited

inductive Exit where
  | ret
  | brk
  | rep

def again : Exit → Bool
  | .rep => true
  | _ => false

/-- `while (i < n) : (i += 1) { a[i - 1] = a[i]; }`: the items `1 … n - 1` one cell down. -/
def shift.loop (p : Ptr) (n : BitVec 64) : MM Locals Exit := do
  let i ← pure ((← get).i)
  if Zig.lt false i n then (do
    let j ← Zig.sub false i (1 : BitVec 64)
    let v ← Zig.load (BitVec 16) 2 (p.elem 2 i)
    Zig.store (α := BitVec 16) 2 (p.elem 2 j) v
    let i' ← Zig.add false ((← get).i) (1 : BitVec 64)
    modify (fun s => { s with i := i' })
    pure .rep)
  else (do
    pure .brk)

/-- The invariant: the items `s0.i … s.i - 1` of the entry's array `a0` are one cell down. -/
@[fsym_inv] def shift.loop.inv (p : Ptr) (n : BitVec 64) (s0 : Locals) (a0 : List (BitVec 16))
    (s : Locals) : FAssn :=
  ⟪1 ≤ s0.i.toNat ∧ s0.i.toNat ≤ s.i.toNat ∧ s.i.toNat ≤ n.toNat ∧ n.toNat ≤ a0.length⟫ ⋆
    up (arr p (arrMove a0 s0.i.toNat 1 s.i.toNat)) ⋆ plain

@[fsym_inv] def shift.loop.meas (n : BitVec 64) (s : Locals) : Nat :=
  n.toNat - s.i.toNat

@[fsym_inv] def shift.loop.post (p : Ptr) (n : BitVec 64) (s0 : Locals) (a0 : List (BitVec 16))
    (r : Exit × Locals) : FAssn :=
  ⟪r.1 = .brk⟫ ⋆ up (arr p (arrMove a0 s0.i.toNat 1 n.toNat)) ⋆ plain

def shift (p : Ptr) (n : BitVec 64) : MemM Unit := do
  let e ← ((do
    modify (fun s => { s with i := (1 : BitVec 64) })
    match ← ((do
      Zig.loop (shift.loop p n) again) : MM Locals Exit) with
    | .brk => (do
      pure .ret)
    | e => pure e) : MM Locals Exit).run' (default : Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

/-- **The loop by its invariant in closed form**: at the entry the state's `arr p w` is the
invariant's `arr p (arrMove ?a0 1 1 1)` with `?a0 := w`. -/
theorem shift_spec (p : Ptr) (n : BitVec 64) (w : List (BitVec 16)) (h1 : 1 ≤ n.toNat)
    (hn : n.toNat ≤ w.length) :
    FTotalTriple (up (arr p w) ⋆ plain) (shift p n)
      (fun _ => up (arr p (arrMove w 1 1 n.toNat)) ⋆ plain) := by
  unfold shift
  fsym [arrMove_upd, arrMove_exit_upd]

end SepAuto.LoopMove
