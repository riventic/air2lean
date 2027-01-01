import ZigLean.Sep.Fsym.AutoAll

/-!
# List walks from their invariants (ledger #list-walk-step)

A linked list walked by a loop body in the shape the translator emits (`while (cur) |n| …` over
`?*Node`: a test `cur.isSome`, the payload, the node's `next` at offset 0 and its item at 8),
with the invariant registered by `@[fsym_inv]` over a **ghost measure** (`B.inv … s n`, the
nodes left; the loop rule is `loop_ghost_ex`). `fsym` proves the functions with no step or loop
lemma:

* at the cursor's test it splits the ghost list of the nodes left (`[]`: the cursor is `null`;
  `z :: zs`: the list unfolds to the node at the cursor and the rest), because each case decides
  the test (`ghostSplit?`);
* at a repetition it folds the node into the invariant's list (`lseg (some p) none ?ys` tried as
  `[]` and as `?z :: ?ys'`: a constructor fold of the planner), and at the entry the empty prefix
  (`?ys := []`);
* a node joins a segment at its end by the caller's update `lseg_snoc_upd`.

A wrong invariant is rejected by the walk of its step.
-/

namespace SepAuto.ListWalk
open Zig Zig.FAssn Zig.Auto

/-- A node at `p`: `next` at offset 0, the item at 8. -/
def node (p : Ptr) (v : BitVec 32) (q : Option Ptr) : FAssn :=
  up (pts p 8 q) ⋆ up (pts (p.add 8) 4 v)

/-- The segment from `hd` to `tl` holding `ys`. -/
def lseg : Option Ptr → Option Ptr → List (BitVec 32) → FAssn
  | hd, tl, [] => ⟪hd = tl⟫
  | hd, tl, v :: vs => FAssn.ex fun p => FAssn.ex fun q =>
      ⟪hd = some p⟫ ⋆ (node p v q ⋆ lseg q tl vs)

theorem lseg_snoc {q : Option Ptr} {p : Ptr} {v : BitVec 32} :
    ∀ {hd : Option Ptr} {ys : List (BitVec 32)} {r : Res},
      (lseg hd (some p) ys ⋆ node p v q) r → lseg hd q (ys ++ [v]) r
  | _, [], _, h => by
    obtain ⟨rfl, hn⟩ := sep_lift.mp h
    exact ⟨p, q, sep_lift.mpr ⟨rfl, sep_comm (sep_lift.mpr ⟨rfl, hn⟩)⟩⟩
  | _, y :: ys, _, h => by
    obtain ⟨p', h⟩ := sep_ex.mp h
    obtain ⟨q', h⟩ := sep_ex.mp h
    obtain ⟨hp, h⟩ := sep_lift.mp (sep_assoc h)
    exact ⟨p', q', sep_lift.mpr ⟨hp, sep_mono_right (fun _ h => lseg_snoc h) (sep_assoc h)⟩⟩

theorem lseg_snoc_upd {hd q : Option Ptr} {p : Ptr} {v : BitVec 32} {ys : List (BitVec 32)} :
    EUpd (lseg hd (some p) ys ⋆ node p v q) (lseg hd q (ys ++ [v])) :=
  EUpd.of_imp fun _ h => lseg_snoc h

structure RevLocals where
  prev : Option Ptr
  cur : Option Ptr
  deriving Inhabited

inductive Exit where
  | ret
  | brk
  | done
  | rep

def again : Exit → Bool
  | .rep => true
  | _ => false

/-- `while (cur) |n| { cur = n.next; n.next = prev; prev = n; }` -/
def rev.loop : MM RevLocals Exit := do
  match ← ((do
    let c ← pure ((← get).cur)
    if c.isSome then (do
      let n ← Zig.optPayload c
      let nx ← Zig.load (Option Ptr) 8 n
      modify (fun s => { s with cur := nx })
      let pr ← pure ((← get).prev)
      Zig.store (α := Option Ptr) 8 n pr
      modify (fun s => { s with prev := some n })
      pure .brk)
    else (do
      pure .done)) : MM RevLocals Exit) with
  | .brk => pure .rep
  | e => pure e

/-- `prev` holds the first items reversed, `cur` the other `n`. -/
@[fsym_inv] def rev.loop.inv (xs : List (BitVec 32)) (s : RevLocals) (n : Nat) : FAssn :=
  FAssn.ex fun ys => FAssn.ex fun zs =>
    ⟪xs = ys.reverse ++ zs ∧ zs.length = n⟫ ⋆ (lseg s.prev none ys ⋆ lseg s.cur none zs)

@[fsym_inv] def rev.loop.post (xs : List (BitVec 32)) (r : Exit × RevLocals) : FAssn :=
  ⟪r.1 = .done⟫ ⋆ lseg r.2.prev none xs.reverse

def rev (hd : Option Ptr) : MemM (Option Ptr) := do
  let e ← ((do
    modify (fun s => { s with prev := none })
    modify (fun s => { s with cur := hd })
    match ← ((do Zig.loop rev.loop again) : MM RevLocals Exit) with
    | .done => pure .ret
    | e => pure e) : MM RevLocals Exit).run (default : RevLocals)
  match e with
  | (.ret, s) => pure s.prev
  | _ => throw .panic

/-- **`rev` by its loop's registered invariant**: the cursor's test splits the ghost list, the
repetition folds the node into the list at `prev`, the entry the empty prefix. -/
theorem rev_total (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTotalTriple (lseg hd none xs) (rev hd) (fun r => lseg r none xs.reverse) := by
  unfold rev
  fsym

/-- The same loop in the partial logic (`FTriple.loop` with `∃ n, rev.loop.inv xs s n`). -/
theorem rev_partial (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTriple (lseg hd none xs) (rev hd) (fun r => lseg r none xs.reverse) := by
  unfold rev
  fsym

structure LenLocals where
  c : BitVec 64
  p : Option Ptr
  deriving Inhabited

/-- `while (p) |n| { c += 1; p = n.next; }` -/
def len.loop : MM LenLocals Exit := do
  match ← ((do
    let p ← pure ((← get).p)
    if p.isSome then (do
      let n ← Zig.optPayload p
      let c ← Zig.add false ((← get).c) (1 : BitVec 64)
      modify (fun s => { s with c := c })
      let nx ← Zig.load (Option Ptr) 8 n
      modify (fun s => { s with p := nx })
      pure .brk)
    else (do
      pure .done)) : MM LenLocals Exit) with
  | .brk => pure .rep
  | e => pure e

/-- The visited nodes are a segment from `hd` to the cursor, `c` counts them. -/
@[fsym_inv] def len.loop.inv (hd : Option Ptr) (xs : List (BitVec 32)) (s : LenLocals) (n : Nat) :
    FAssn :=
  FAssn.ex fun ys => FAssn.ex fun zs =>
    ⟪xs = ys ++ zs ∧ zs.length = n ∧ s.c.toNat = ys.length⟫ ⋆ (lseg hd s.p ys ⋆ lseg s.p none zs)

@[fsym_inv] def len.loop.post (hd : Option Ptr) (xs : List (BitVec 32)) (r : Exit × LenLocals) :
    FAssn :=
  ⟪r.1 = .done ∧ r.2.c.toNat = xs.length⟫ ⋆ lseg hd none xs

def len (hd : Option Ptr) : MemM (BitVec 64) := do
  let e ← ((do
    modify (fun s => { s with c := 0 })
    modify (fun s => { s with p := hd })
    match ← ((do Zig.loop len.loop again) : MM LenLocals Exit) with
    | .done => pure .ret
    | e => pure e) : MM LenLocals Exit).run (default : LenLocals)
  match e with
  | (.ret, s) => pure s.c
  | _ => throw .panic

/-- **A walk that keeps the visited prefix**: the node joins the segment by the caller's update
`lseg_snoc_upd`. -/
theorem len_total (hd : Option Ptr) (xs : List (BitVec 32)) (hfit : xs.length < 2 ^ 64) :
    FTotalTriple (lseg hd none xs) (len hd)
      (fun r => ⟪r.toNat = xs.length⟫ ⋆ lseg hd none xs) := by
  unfold len
  fsym [lseg_snoc_upd]

/-- A list from `hd` by cases on the list and the cursor together: no other case than `[]` at
`null` and a node at `some p`. -/
def chain : List (BitVec 32) → Option Ptr → FAssn
  | [], none => FAssn.emp
  | v :: vs, some p => FAssn.ex fun q => node p v q ⋆ chain vs q
  | _, _ => ⟪False⟫

/-- `while (p) |n| { p = n.next orelse return p; }`: stops at the last node. -/
def last.loop : MM LenLocals Exit := do
  match ← ((do
    let p ← pure ((← get).p)
    if p.isSome then (do
      let n ← Zig.optPayload p
      let nx ← Zig.load (Option Ptr) 8 n
      if nx.isSome then (do
        modify (fun s => { s with p := nx })
        pure .brk)
      else (do
        pure .ret))
    else (do
      pure .done)) : MM LenLocals Exit) with
  | .brk => pure .rep
  | e => pure e

/-- The nodes left are a list under a map (`zs.map f`), named as one atom at the cursor. -/
@[fsym_inv] def last.loop.inv (hd : Option Ptr) (f : BitVec 32 → BitVec 32) (xs : List (BitVec 32))
    (s : LenLocals) (n : Nat) : FAssn :=
  FAssn.ex fun ys => FAssn.ex fun zs : List (BitVec 32) =>
    ⟪xs = ys ++ zs.map f ∧ zs.length = n⟫ ⋆ (lseg hd s.p ys ⋆ chain (zs.map f) s.p)

/-- At `.ret`, the list up to its last node, and that node at `p`; at `.done`, the empty list. -/
@[fsym_inv] def last.loop.post (hd : Option Ptr) (xs : List (BitVec 32)) (r : Exit × LenLocals) :
    FAssn :=
  match r.1 with
  | .ret => FAssn.ex fun p => FAssn.ex fun ys => FAssn.ex fun v =>
      ⟪r.2.p = some p ∧ xs = ys ++ [v]⟫ ⋆ (lseg hd (some p) ys ⋆ node p v none)
  | .done => lseg hd none xs
  | _ => ⟪False⟫

/-- **A step whose tests fix the ghost list** (ledger #chain-case-unfold): at the cursor's test,
`chain (zs.map f) (some p)` has one case of `zs` left (`forcedSplit?`), which the load of `next`
unfolds; the test of `next` does the same to the rest, which is `[]` at the last node (the return
takes that case) and stays folded, as the invariant names it, at any other. -/
theorem last_total (hd : Option Ptr) (f : BitVec 32 → BitVec 32) (xs : List (BitVec 32)) :
    FTotalTriple (chain (xs.map f) hd) ((Zig.loop last.loop again).run { c := 0, p := hd })
      (last.loop.post hd (xs.map f)) := by
  fsym [lseg_snoc_upd]

/-- **A cursor that is only compared with `null`** (ledger #undef-ptr-null-test): the test observes
the pointer (`ptrObserve`), so it needs an address, which the node at the cursor has. The folded
list gives it in a side proof (`caseFact?`), and the walk keeps the list folded. -/
theorem cursor_tested (cur : Option Ptr) (f : BitVec 32 → BitVec 32) (zs : List (BitVec 32)) :
    FTotalTriple (chain (zs.map f) cur) (StateT.lift (Zig.optPtrIsSome cur) : MemM Bool)
      (fun b => ⟪b = cur.isSome⟫ ⋆ chain (zs.map f) cur) := by
  fsym
  rfl

/-- The planner's constructor fold on its own: the node and the list after it are the list from
the node, an unknown list (`?l := z :: ys`). -/
example (ys : List (BitVec 32)) (z : BitVec 32) (pr : Option Ptr) (p : Ptr) :
    EUpd (up (pts p 8 pr) ⋆ up (pts (p.add 8) 4 z) ⋆ lseg pr none ys)
      (FAssn.ex fun l => ⟪l = z :: ys⟫ ⋆ lseg (some p) none l) := by
  fsym_entail

/-- An unknown list next to items that the count takes away: the first `0` items at a loop's entry, where the state
says what the invariant's list is. -/
example (R : List (BitVec 32) → FAssn) (xs ys : List (BitVec 32)) :
    EUpd (R xs) (FAssn.ex fun zs => R (zs ++ ys.take (0#64).toNat)) := by
  fsym_entail

section
open Lean Meta Elab Tactic Zig.Auto.Report
-- The claims below are quoted inside `run_tac`: unhygienic, so they name the example's variables.
set_option hygiene false

set_option linter.unusedVariables false in
/-- No node at `p`: no constructor of the unknown list closes the update (`[]` needs
`some p = none`, `?z :: ?l'` a node at `p`). The goal is inspected, never admitted. -/
example (ys : List (BitVec 32)) (pr : Option Ptr) (p : Ptr) : True := by
  run_tac withMainContext do
    let ty ← elabTerm (← `(EUpd (lseg pr none ys) (FAssn.ex fun l => lseg (some p) none l))) none
    let g ← mkFreshExprSyntheticOpaqueMVar ty
    let gs ← evalTacticAt (← `(tactic| fsym_entail)) g.mvarId!
    if gs.isEmpty then throwError "the update without a node was closed"
  trivial

/-- A fact about a list that the arithmetic does not decide. -/
def Good (_ : List (BitVec 32)) : Prop := False

/-- The goals that `tac` leaves of `ty` are `want`. -/
def leaves (ty : Lean.Term) (tac : TSyntax `tactic) (want : Array Lean.Term) : TacticM Unit := withMainContext do
  let g ← mkFreshExprSyntheticOpaqueMVar (← elabTerm ty none)
  let gs ← evalTacticAt tac g.mvarId!
  let want ← want.mapM fun t => elabTerm t none
  unless gs.length == want.size && (← (gs.toArray.zip want).allM fun (m, t) => do
      withNewMCtxDepth <| withReducible <| isDefEq (← m.getType) t) do
    throwError "the goals left are {gs}"

set_option linter.unusedVariables false in
/-- **A fact that fails next to a constructor fold** (ledger #fold-hides-refuted-fact): only `?z :: ?l'` has a
plan, so the facts that fail are left, about the list that the fold chose, and not the update. -/
example (ys : List (BitVec 32)) (z : BitVec 32) (pr : Option Ptr) (p : Ptr) : True := by
  run_tac do
    leaves (← `(EUpd (up (pts p 8 pr) ⋆ up (pts (p.add 8) 4 z) ⋆ lseg pr none ys)
        (FAssn.ex fun l => ⟪l.length = ys.length + 1 ∧ Good l⟫ ⋆ lseg (some p) none l)))
      (← `(tactic| fsym_entail)) #[← `(Good (z :: ys))]
  trivial

set_option linter.unusedVariables false in
/-- The same at a return, next to a fact that fails and does not name the list. -/
example (ys : List (BitVec 32)) (z : BitVec 32) (pr : Option Ptr) (p : Ptr) : True := by
  run_tac do
    leaves (← `(FTotalTriple (up (pts p 8 pr) ⋆ up (pts (p.add 8) 4 z) ⋆ lseg pr none ys) (pure (some p) : MemM (Option Ptr))
        (fun r => FAssn.ex fun l => ⟪Good l ∧ Good ys⟫ ⋆ lseg r none l)))
      (← `(tactic| fsym)) #[← `(Good (z :: ys)), ← `(Good ys)]
  trivial

set_option linter.unusedVariables false in
/-- No node at `p`: `[]` needs `some p = none`, which is no fact to prove about a list, so the update is
left. -/
example (p : Ptr) : True := by
  run_tac do
    let upd ← `(EUpd FAssn.emp (FAssn.ex fun l => ⟪Good l⟫ ⋆ lseg (some p) none l))
    leaves upd (← `(tactic| fsym_entail)) #[upd]
  trivial

/-- A recursive type, and an assertion that owns nothing at two of its constructors. -/
inductive Tree
  | a | b | n (t : Tree)

def Tree.at : Tree → FAssn
  | .a | .b => FAssn.emp
  | .n _ => ⟪False⟫

def Tree.Good (_ : Tree) : Prop := False

/-- Two constructors have a plan: neither is the list of the fact that fails, so the update is left. -/
example : True := by
  run_tac do
    let upd ← `(EUpd FAssn.emp (FAssn.ex fun t => ⟪Tree.Good t⟫ ⋆ Tree.at t))
    leaves upd (← `(tactic| fsym_entail)) #[upd]
  trivial

set_option linter.unusedVariables false in
/-- The cursor's test without the list: nothing gives the pointer an address (`undefined` is
`some undefPtr`), so the walk leaves that condition. -/
example (cur : Option Ptr) : True := by
  run_tac withMainContext do
    let ty ← elabTerm (← `(FTotalTriple FAssn.emp (StateT.lift (Zig.optPtrIsSome cur) : MemM Bool)
      (fun b => ⟪b = cur.isSome⟫))) none
    let g ← mkFreshExprSyntheticOpaqueMVar ty
    let (gs, _) ← runReport g.mvarId!
    let address (g : MVarId) := return ((← instantiateMVars (← g.getType)).find?
      (·.isConstOf ``Zig.Ptr.isUndef)).isSome
    unless !gs.isEmpty && (← gs.allM address) do
      throwError "the null test did not stop at the pointer's address: {gs}"
  trivial

/-- The same body under another name … -/
def bad.loop : MM RevLocals Exit := rev.loop

/-- … whose invariant is wrong: `prev` holding the visited items in their order. It holds at the
entry, but the step does not keep it. -/
@[fsym_inv] def bad.loop.inv (xs : List (BitVec 32)) (s : RevLocals) (n : Nat) : FAssn :=
  FAssn.ex fun ys => FAssn.ex fun zs =>
    ⟪xs = ys ++ zs ∧ zs.length = n⟫ ⋆ (lseg s.prev none ys ⋆ lseg s.cur none zs)

@[fsym_inv] def bad.loop.post (xs : List (BitVec 32)) (r : Exit × RevLocals) : FAssn :=
  ⟪r.1 = .done⟫ ⋆ lseg r.2.prev none xs

set_option linter.unusedVariables false in
/-- **A wrong invariant is rejected**: it holds at the entry, and every residual is in the walk
of its step, whose postcondition is the invariant at the next iteration (the claim is false for a
list of two different items). -/
example (hd : Option Ptr) (xs : List (BitVec 32)) : True := by
  run_tac withMainContext do
    let ty ← elabTerm (← `(FTotalTriple (lseg hd none xs)
      ((Zig.loop bad.loop again).run { prev := none, cur := hd })
      (fun r => lseg r.2.prev none xs))) none
    let g ← mkFreshExprSyntheticOpaqueMVar ty
    let (gs, report) ← runReport g.mvarId!
    let inStep (r : Residual) := (r.origin.source.text.splitOn "bad.loop.inv").length > 1
    unless !gs.isEmpty && report.residuals.all inStep do
      throwError "the wrong invariant was not rejected by the walk of its step: {line report}"
  trivial

end

end SepAuto.ListWalk
