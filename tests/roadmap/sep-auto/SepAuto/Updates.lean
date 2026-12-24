import ZigLean.Sep.Fsym.Auto

/-!
# `fsym [u]`: the caller's updates at returns (`docs/proof-automation.md` §Updates)

A module states the step its invariant takes at a return as an update `EUpd P Q` over its own
variables (the arena's `free_last_upd`, `free_other_upd`: `tests/roadmap/alloc-arena`); `fsym`
applies it where the planner alone does not reach the postcondition: `P` is planned out of the
state, `Q` into the postcondition, the update's hypotheses are side goals. The variables may be
bundled in a structure (`v : FV`, here `W`): the planner unifies its fields. Facts of a user
structure (`Small x`) give their fields, and two owned regions of one block have its labels
(`facts_regions_labels`).
-/

namespace SepAuto.Updates

open Zig Zig.FAssn

/-- The variables of a two-word state, bundled. -/
structure W where
  p : Ptr
  v : BitVec 64
  q : Ptr

/-- The state over its variables. -/
def W.L (w : W) : FAssn := apts w.p w.v ⋆ apts w.q 0#64

/-- A published state: a raw predicate, which the planner does not unfold. -/
def Pub (p q : Ptr) : FAssn := fun r => (FAssn.ex fun v => apts p v ⋆ apts q 0#64) r

/-- The module's update: a small value publishes the state. -/
theorem pub_upd {w : W} (_h : w.v.toNat < 10) : EUpd w.L (Pub w.p w.q) :=
  EUpd.of_imp fun _ hr => ⟨w.v, hr⟩

/-- A fact of a user structure. -/
structure Small (x : BitVec 64) : Prop where
  lt : x.toNat < 5

/-- The return is closed by the update (its variables from the state, its hypothesis by
arithmetic from the fields of `Small x`). -/
theorem ret_by_update (p q : Ptr) (x : BitVec 64) :
    FTotalTriple (⟪Small x⟫ ⋆ apts q 0#64 ⋆ apts p x) (pure ()) (fun _ => Pub p q) := by
  fsym [pub_upd]

set_option linter.unusedVariables false in
/-- Rejected: the update's hypothesis does not hold. -/
example (p q : Ptr) (x : BitVec 64) (hx : x.toNat = 12) : True := by
  fail_if_success
    have : FTotalTriple (apts q 0#64 ⋆ apts p x) (pure ()) (fun _ => Pub p q) := by
      fsym [pub_upd]
  trivial

/-- A small word at `p`: a raw predicate, which the planner does not unfold. -/
def Lt10 (p : Ptr) : FAssn := fun r => (FAssn.ex fun v : BitVec 64 => ⟪v.toNat < 10⟫ ⋆ apts p v) r

/-- An update whose first hypothesis names a variable `n` that only its second fixes (the shifting
queue's count update: `len.toNat < cap.toNat` before `j = len.toNat`). -/
theorem lt10_upd {p : Ptr} {v n : BitVec 64} (h : n.toNat < 10) (hv : v = n) :
    EUpd (apts p v) (Lt10 p) :=
  EUpd.of_imp fun _ hr => ⟨v, sep_lift.mpr ⟨by subst hv; exact h, hr⟩⟩

/-- The hypothesis with the unknown is proved once the later one fixed it (ledger
#arith-word-ne-cons-length). -/
theorem ret_later_fixed (p : Ptr) (x : BitVec 64) (hx : x.toNat < 3) :
    FTotalTriple (apts p x) (pure ()) (fun _ => Lt10 p) := by
  fsym [lt10_upd]

set_option linter.unusedVariables false in
/-- Rejected: once fixed, the hypothesis does not hold. -/
example (p : Ptr) (x : BitVec 64) (hx : x.toNat = 12) : True := by
  fail_if_success
    have : FTotalTriple (apts p x) (pure ()) (fun _ => Lt10 p) := by
      fsym [lt10_upd]
      done
  trivial

/-- Two owned nonempty regions of one block: the same address and kind labels. -/
theorem region_labels (p q : Ptr) (b : BlockId) (A S A' S' : Nat) (K K' : BlockKind) (bs cs : Array Byte)
    (hp : p.block = some b) (hq : q.block = some b) (hb : 0 < bs.size) (hc : 0 < cs.size) :
    FTotalTriple (up (regionIn p A S K 1 bs) ⋆ up (regionIn q A' S' K' 1 cs)) (pure ())
      (fun _ => ⟪A = A' ∧ K.norm = K'.norm⟫ ⋆ up (regionIn p A S K 1 bs) ⋆ up (regionIn q A' S' K' 1 cs)) := by
  fsym

/-! ## The caller's terms across substitutions -/

/-- A command over a typed value (a stand-in that keeps it). -/
@[irreducible] def keep (_p : Ptr) : MemM Unit := pure ()

theorem keep_spec (q : Ptr) (v : BitVec 64) (_hv : v.toNat < 10) :
    FTotalTriple (up (pts q 8 v)) (keep q) (fun _ => up (pts q 8 v)) := by
  unfold keep; exact FTotalTriple.ret (Q := fun _ => _) ()

/-- The caller's rule names `q`, which the fact `p = q` substitutes away: the term's `q` becomes
an argument again (`refreshUser`), here `p` by unification. -/
theorem stale_local (p q : Ptr) (v : BitVec 64) (hv : v.toNat < 10) :
    FTotalTriple (⟪p = q⟫ ⋆ up (pts q 8 v)) (keep q) (fun _ => up (pts p 8 v)) := by
  fsym [keep_spec q v hv]

/-! ## Definitions of a state and of an update's result (ledger #43) -/

/-- An invariant whose unfolding opens a witness the planner cannot choose (the arena's `own`:
`∃ w : OV, …` over projections of `w`): its update says how to reach it. -/
def Inv (p q : Ptr) : FAssn := FAssn.ex fun w : W => ⟪w.p = p ∧ w.q = q ∧ w.v.toNat < 10⟫ ⋆ w.L

theorem inv_upd {p q : Ptr} {x : BitVec 64} (_h : x.toNat < 10) : EUpd (apts p x ⋆ apts q 0#64) (Inv p q) :=
  EUpd.of_imp fun _ hr => ⟨⟨p, x, q⟩, sep_lift.mpr ⟨⟨rfl, rfl, ‹_›⟩, hr⟩⟩

/-- The postcondition's `Inv` is the update's to close, not unfolded (its witness `w` would be
planned from the atoms' projections `?w.p`). -/
theorem upd_atom (p q : Ptr) (x : BitVec 64) (hx : x.toNat < 5) :
    FTotalTriple (apts q 0#64 ⋆ apts p x) (pure ()) (fun _ => Inv p q) := by
  fsym [inv_upd]

/-- A state of the module's definitions (`W.L`), in an entailment: unfolded, as a walk's
precondition. -/
theorem entail_def (w : W) : EUpd w.L (apts w.q 0#64 ⋆ apts w.p w.v) := by
  fsym_entail

/-! ## An update's halves through views (ledger #update-plan-views)

An invariant holds a word as a `wpts` (any tag constraint: the arena's node headers); an atomic op
leaves an `apts`. The plan of an update's precondition views the state's atom as the one that
plan did not find (`apts_wpts_view`), as a step's plan does, not as what other plans of the
return missed. -/

/-- A published word at `p`: with any tag constraint, or 16 bytes of a region (a raw predicate,
which the planner does not unfold). -/
def PubW (p : Ptr) : FAssn := fun r =>
  (FAssn.ex fun v => wpts p v) r ∨ ∃ A S K bs, bs.size = 16 ∧ up (regionIn p A S K 8 bs) r

/-- An update that this state does not meet: 16 bytes at `p`. -/
theorem pubR_upd (p : Ptr) {A S : Nat} {K : BlockKind} {bs : Array Byte} (h : bs.size = 16) :
    EUpd (up (regionIn p A S K 8 bs)) (PubW p) :=
  EUpd.of_imp fun _ hr => .inr ⟨A, S, K, bs, h, hr⟩

theorem pubW_upd (p : Ptr) {v : BitVec 64} : EUpd (wpts p v) (PubW p) :=
  EUpd.of_imp fun _ hr => .inl ⟨v, hr⟩

/-- The second update names a `wpts`, the state has the `apts`: viewed as it (`closePre`). The
first one's plan, which views the word as the bytes of a region and fails, leaves the state as it
was: each update's plan views only what that plan misses. -/
theorem upd_view (p : Ptr) (x : BitVec 64) :
    FTotalTriple (apts p x) (pure ()) (fun _ => PubW p) := by
  fsym [pubR_upd p, pubW_upd p]

/-- The other half: the word at `q`, which the update leaves alone, is an `apts` in the state and a `wpts` in
the return's postcondition. The plan of the postcondition views it as what that plan did not find
(`closeViewed`), not as the bytes that the first update's plan missed. -/
theorem upd_view_post (p q : Ptr) (x y : BitVec 64) :
    FTotalTriple (apts p x ⋆ apts q y) (pure ()) (fun _ => PubW p ⋆ wpts q y) := by
  fsym [pubR_upd p, pubW_upd p]

/- An update proof can have an assigned proposition metavariable as its raw type.
This checks that representation and the completed proof. Absence of the previously recovered
PANIC must also be checked in captured output from a fresh actual Full elaboration. -/
open Lean Meta Elab Tactic Zig.Auto in
example (P Q : FAssn) (h : EUpd P Q) : True := by
  run_tac do
    let value := (← getLocalDeclFromUserName `h).toExpr
    let rawType ← mkFreshExprMVar (mkSort Level.zero)
    rawType.mvarId!.assign (← inferType value)
    let update ← mkFreshExprSyntheticOpaqueMVar rawType
    update.mvarId!.assign value
    let observed ← inferType update
    unless observed.isMVar do throwError "control lost its raw type metavariable"
    unless ← observed.mvarId!.isAssigned do throwError "control type metavariable is not assigned"
    unless ← isUpd update do throwError "valid assigned-type update was not classified"
    let goalType ← elabTerm
      (← `(FTotalTriple $(mkIdent `P) (pure ()) (fun _ => $(mkIdent `Q)))) none
    let goal ← mkFreshExprSyntheticOpaqueMVar goalType
    let left ← run goal.mvarId! #[update]
    unless left.isEmpty do throwError "assigned-type update did not close the full-state goal"
    if (← instantiateMVars goal).hasExprMVar then
      throwError "assigned-type update left proof unknowns"
  trivial

/-! ## Several inferred frames (a caller contract's frame plus the walk's outer frame)

Only the first hole takes unconsumed resources; independent later holes are empty.
Shared holes and explicit spatial atoms retain their ordinary multiplicity. -/

example {α : Type} {φ : Prop} (hφ : φ) (x : MemM α) (X R : FAssn)
    (h : ∀ F, FTotalTriple ((⟪φ⟫ ⋆ X) ⋆ F) x (fun _ => F)) :
    FTotalTriple (X ⋆ R) x (fun _ => R) := by
  fsym [h]

open Lean Meta Elab Tactic Zig.Auto in
example {φ : Prop} (hφ : φ) (X R : FAssn) : True := by
  run_tac withRunCaches do
    discard arithSimpCtx
    let X := (← getLocalDeclFromUserName `X).toExpr
    let R := (← getLocalDeclFromUserName `R).toExpr
    let φ := (← getLocalDeclFromUserName `φ).toExpr
    for count in [2, 3] do
      let frames ← (List.range count).toArray.mapM fun _ => mkFreshExprMVar (mkConst ``FAssn)
      let target := sepOf (#[mkSep (mkApp (mkConst ``FAssn.lift) φ) X] ++ frames)
      let g ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``EUpd #[mkSep X R, target])
      unless (← closeEntail g.mvarId!).isEmpty do
        throwError "independent frame holes did not close"
      unless (← instantiateMVars frames[0]!) == R do
        throwError "first frame did not retain the exact remainder"
      for frame in frames.extract 1 frames.size do
        unless (← instantiateMVars frame).isConstOf ``FAssn.emp do
          throwError "later independent frame is not empty"
      if (← instantiateMVars g).hasExprMVar then
        throwError "independent frame proof has unknowns"
  trivial

open Lean Meta Elab Tactic Zig.Auto in
example (X R : FAssn) : True := by
  run_tac withRunCaches do
    discard arithSimpCtx
    let X := (← getLocalDeclFromUserName `X).toExpr
    let R := (← getLocalDeclFromUserName `R).toExpr
    let frame ← mkFreshExprMVar (mkConst ``FAssn)
    let g ← mkFreshExprSyntheticOpaqueMVar
      (← mkAppM ``EUpd #[mkSep X R, sepOf #[X, frame, frame]])
    let left ← closeEntail g.mvarId!
    unless left == [g.mvarId!] && !(← g.mvarId!.isAssigned) &&
        !(← frame.mvarId!.isAssigned) do
      throwError "shared frame duplicated resources or leaked its rejected choice"
    let later ← mkFreshExprMVar (mkConst ``FAssn)
    let good ← mkFreshExprSyntheticOpaqueMVar
      (← mkAppM ``EUpd #[mkSep X R, sepOf #[X, frame, later]])
    unless (← closeEntail good.mvarId!).isEmpty do
      throwError "a rejected shared frame spoiled a later independent choice"
    if (← instantiateMVars good).hasExprMVar then
      throwError "later frame proof has unknowns"
    let source ← mkFreshExprMVar (mkConst ``FAssn)
    let shared ← mkFreshExprMVar (mkConst ``FAssn)
    let alias ← mkFreshExprSyntheticOpaqueMVar
      (← mkAppM ``EUpd #[mkSep X source, sepOf #[X, shared, shared]])
    unless (← closeEntail alias.mvarId!) == [alias.mvarId!] &&
        !(← source.mvarId!.isAssigned) && !(← shared.mvarId!.isAssigned) do
      throwError "a shared frame forced its source remainder to empty"
  trivial

open Lean Meta Elab Tactic Zig.Auto in
example (X : FAssn) : True := by
  run_tac withRunCaches do
    discard arithSimpCtx
    let X := (← getLocalDeclFromUserName `X).toExpr
    let frame ← mkFreshExprMVar (mkConst ``FAssn)
    let later ← mkFreshExprMVar (mkConst ``FAssn)
    let g ← mkFreshExprSyntheticOpaqueMVar
      (← mkAppM ``EUpd #[X, sepOf #[X, frame, frame, later]])
    unless (← closeEntail g.mvarId!).isEmpty do
      throwError "empty shared and independent frames did not close"
    unless (← instantiateMVars frame).isConstOf ``FAssn.emp &&
        (← instantiateMVars later).isConstOf ``FAssn.emp do
      throwError "an empty remainder acquired resources"
    if (← instantiateMVars g).hasExprMVar then throwError "empty frame proof has unknowns"
  trivial

open Lean Meta Elab Tactic Zig.Auto in
example (X R : FAssn) (a b : Nat) : True := by
  run_tac withRunCaches do
    discard arithSimpCtx
    let X := (← getLocalDeclFromUserName `X).toExpr
    let R := (← getLocalDeclFromUserName `R).toExpr
    let a := (← getLocalDeclFromUserName `a).toExpr
    let b := (← getLocalDeclFromUserName `b).toExpr
    let fnType ← mkArrow (mkConst ``Nat) (mkConst ``FAssn)
    let first ← mkFreshExprMVar fnType
    let later ← mkFreshExprMVar fnType
    let g ← mkFreshExprSyntheticOpaqueMVar
      (← mkAppM ``EUpd #[mkSep X R, sepOf #[X, mkApp first a, mkApp later b]])
    unless (← closeEntail g.mvarId!).isEmpty do
      throwError "independent applied frames did not close"
    unless ← withNewMCtxDepth (isDefEq (← instantiateMVars (mkApp first a)) R) do
      throwError "applied first frame lost its remainder"
    unless ← withNewMCtxDepth
        (isDefEq (← instantiateMVars (mkApp later b)) (mkConst ``FAssn.emp)) do
      throwError "applied later frame is not empty"
    if (← instantiateMVars g).hasExprMVar then throwError "applied frame proof has unknowns"
    let dependent ← mkFreshExprMVar
      (← mkArrow (mkConst ``FAssn) (mkConst ``FAssn))
    let root ← mkFreshExprMVar (mkConst ``FAssn)
    let dep ← mkFreshExprSyntheticOpaqueMVar
      (← mkAppM ``EUpd #[mkSep X R, sepOf #[X, root, mkApp dependent root]])
    unless (← closeEntail dep.mvarId!).isEmpty do
      throwError "a dependent independent-head frame did not close"
    unless (← instantiateMVars root) == R do
      throwError "a dependent frame changed its input remainder"
    if (← instantiateMVars dep).hasExprMVar then
      throwError "dependent frame proof has unknowns"
    let shared ← mkFreshExprMVar fnType
    let bad ← mkFreshExprSyntheticOpaqueMVar
      (← mkAppM ``EUpd #[mkSep X R, sepOf #[X, mkApp shared a, mkApp shared b]])
    unless (← closeEntail bad.mvarId!) == [bad.mvarId!] &&
        !(← bad.mvarId!.isAssigned) && !(← shared.mvarId!.isAssigned) do
      throwError "a shared application head duplicated resources or leaked assignments"
  trivial

open Lean Meta Elab Tactic Zig.Auto in
example (X R : FAssn) : True := by
  run_tac withRunCaches do
    discard arithSimpCtx
    let X := (← getLocalDeclFromUserName `X).toExpr
    let R := (← getLocalDeclFromUserName `R).toExpr
    let frame ← mkFreshExprMVar (mkConst ``FAssn)
    let g ← mkFreshExprSyntheticOpaqueMVar
      (← mkAppM ``EUpd #[mkSep X R, sepOf #[X, R, frame]])
    unless (← closeEntail g.mvarId!).isEmpty do
      throwError "a determined explicit frame was not preserved"
    unless (← instantiateMVars frame).isConstOf ``FAssn.emp do
      throwError "a determined frame was overwritten"
    let extra ← mkFreshExprMVar (mkConst ``FAssn)
    let bad ← mkFreshExprSyntheticOpaqueMVar
      (← mkAppM ``EUpd #[mkSep X R, sepOf #[X, R, R, extra]])
    unless (← closeEntail bad.mvarId!) == [bad.mvarId!] &&
        !(← bad.mvarId!.isAssigned) && !(← extra.mvarId!.isAssigned) do
      throwError "an explicit spatial atom was duplicated or dropped"
    if (← instantiateMVars g).hasExprMVar then throwError "explicit frame proof has unknowns"
  trivial

open Lean Meta Elab Tactic Zig.Auto in
example (X R : FAssn) : True := by
  run_tac withRunCaches do
    discard arithSimpCtx
    let X := (← getLocalDeclFromUserName `X).toExpr
    let R := (← getLocalDeclFromUserName `R).toExpr
    let first ← mkFreshExprMVar (mkConst ``FAssn)
    let later ← mkFreshExprMVar (mkConst ``FAssn)
    let target := sepOf #[mkSep (mkApp (mkConst ``FAssn.lift) (mkConst ``False)) X,
      first, later]
    let g ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``EUpd #[mkSep X R, target])
    let left ← closeEntail g.mvarId!
    unless ← left.anyM fun m => return (← instantiateMVars (← m.getType)).isFalse do
      throwError "a false pure fact was not retained as an actual False obligation"
    unless (← instantiateMVars first) == R &&
        (← instantiateMVars later).isConstOf ``FAssn.emp do
      throwError "the false-fact residual changed the frame allocation"
  trivial

end SepAuto.Updates

namespace SepAuto.Updates

open Zig Zig.FAssn Lean Meta Elab Tactic Zig.Auto

/-- Matching a structured atom can introduce a live alias into a still-raw source atom. -/
example (U : FAssn → FAssn) (a : Nat) : True := by
  run_tac withRunCaches do
    discard arithSimpCtx
    let U := (← getLocalDeclFromUserName `U).toExpr
    let a := (← getLocalDeclFromUserName `a).toExpr
    let source ← mkFreshExprMVar (mkConst ``FAssn)
    let first ← mkFreshExprMVar (mkConst ``FAssn)
    let shared ← mkFreshExprMVar (← mkArrow (mkConst ``Nat) (mkConst ``FAssn))
    let value := mkApp shared a
    let g ← mkFreshExprSyntheticOpaqueMVar
      (← mkAppM ``EUpd #[mkSep (mkApp U source) source,
        sepOf #[mkApp U value, first, value]])
    unless (← closeEntail g.mvarId!) == [g.mvarId!] && !(← g.mvarId!.isAssigned) &&
        !(← source.mvarId!.isAssigned) && !(← first.mvarId!.isAssigned) &&
        !(← shared.mvarId!.isAssigned) do
      throwError "matching an atom forced its aliased source remainder to empty"
  trivial

/-- Positive direct API controls check their completed intermediate proofs with the kernel,
in addition to the public caller-contract theorem and Meta-level allocation/refusal checks. -/
example {φ : Prop} (hφ : φ) (X R : FAssn) (a b : Nat) : True := by
  run_tac withRunCaches do
    discard arithSimpCtx
    let X := (← getLocalDeclFromUserName `X).toExpr
    let R := (← getLocalDeclFromUserName `R).toExpr
    let φ := (← getLocalDeclFromUserName `φ).toExpr
    for count in [2, 3] do
      let frames ← (List.range count).toArray.mapM fun _ => mkFreshExprMVar (mkConst ``FAssn)
      let g ← mkFreshExprSyntheticOpaqueMVar
        (← mkAppM ``EUpd #[mkSep X R,
          sepOf (#[mkSep (mkApp (mkConst ``FAssn.lift) φ) X] ++ frames)])
      unless (← closeEntail g.mvarId!).isEmpty do
        throwError "independent frame proof did not close for kernel checking"
      checkWithKernel (← mkExpectedTypeHint (← instantiateMVars g)
        (← instantiateMVars (← g.mvarId!.getType)))
    let shared ← mkFreshExprMVar (mkConst ``FAssn)
    let later ← mkFreshExprMVar (mkConst ``FAssn)
    let empty ← mkFreshExprSyntheticOpaqueMVar
      (← mkAppM ``EUpd #[X, sepOf #[X, shared, shared, later]])
    unless (← closeEntail empty.mvarId!).isEmpty do
      throwError "empty shared frame proof did not close for kernel checking"
    checkWithKernel (← mkExpectedTypeHint (← instantiateMVars empty)
      (← instantiateMVars (← empty.mvarId!.getType)))
    let a := (← getLocalDeclFromUserName `a).toExpr
    let b := (← getLocalDeclFromUserName `b).toExpr
    let fnType ← mkArrow (mkConst ``Nat) (mkConst ``FAssn)
    let first ← mkFreshExprMVar fnType
    let second ← mkFreshExprMVar fnType
    let applied ← mkFreshExprSyntheticOpaqueMVar
      (← mkAppM ``EUpd #[mkSep X R, sepOf #[X, mkApp first a, mkApp second b]])
    unless (← closeEntail applied.mvarId!).isEmpty do
      throwError "applied frame proof did not close for kernel checking"
    checkWithKernel (← mkExpectedTypeHint (← instantiateMVars applied)
      (← instantiateMVars (← applied.mvarId!.getType)))
    let root ← mkFreshExprMVar (mkConst ``FAssn)
    let dependent ← mkFreshExprMVar (← mkArrow (mkConst ``FAssn) (mkConst ``FAssn))
    let dep ← mkFreshExprSyntheticOpaqueMVar
      (← mkAppM ``EUpd #[mkSep X R, sepOf #[X, root, mkApp dependent root]])
    unless (← closeEntail dep.mvarId!).isEmpty do
      throwError "dependent frame proof did not close for kernel checking"
    checkWithKernel (← mkExpectedTypeHint (← instantiateMVars dep)
      (← instantiateMVars (← dep.mvarId!.getType)))
    let explicit ← mkFreshExprMVar (mkConst ``FAssn)
    let determined ← mkFreshExprSyntheticOpaqueMVar
      (← mkAppM ``EUpd #[mkSep X R, sepOf #[X, R, explicit]])
    unless (← closeEntail determined.mvarId!).isEmpty do
      throwError "explicit frame proof did not close for kernel checking"
    checkWithKernel (← mkExpectedTypeHint (← instantiateMVars determined)
      (← instantiateMVars (← determined.mvarId!.getType)))
  trivial

/- An applied hole whose argument is a local out of the head's scope (`?Q v` at a return,
`v` introduced after `?Q`): a rest that names `v` is taken by abstracting it. -/
open Lean Meta Elab Tactic Zig.Auto in
example (X : FAssn) (F : Nat → FAssn) : True := by
  run_tac withRunCaches do
    discard arithSimpCtx
    let X := (← getLocalDeclFromUserName `X).toExpr
    let F := (← getLocalDeclFromUserName `F).toExpr
    let q ← mkFreshExprMVar (← mkArrow (mkConst ``Nat) (mkConst ``FAssn))
    withLocalDeclD `v (mkConst ``Nat) fun v => do
      let g ← mkFreshExprSyntheticOpaqueMVar
        (← mkAppM ``EUpd #[mkSep X (mkApp F v), mkSep X (mkApp q v)])
      unless (← closeEntail g.mvarId!).isEmpty do
        throwError "an out-of-scope argument's rest was not taken"
      unless (← instantiateMVars (mkApp q v)).headBeta == mkApp F v do
        throwError "the applied hole did not take the rest that names its argument"
      checkWithKernel (← mkExpectedTypeHint (← instantiateMVars g)
        (← instantiateMVars (← g.mvarId!.getType)))
  trivial

/-- An unavailable provider rejects the first rule after planning; the next rule keeps all
bytes and the arbitrary exclusive frame. A portable arithmetic proof may make this pass on
the old engine too; no disappearing declaration or exact cache contents are asserted. -/
theorem failed_rule_retry (op : MemM Unit) (b : BlockId) (A : Nat) (bs : Array Byte)
    (hsize : bs.size = 24) (R : FAssn)
    (bad : Within (cur 0) emp →
      FTotalTriple (up (bytesAt ⟨some b, 0⟩ A 24 .stack bs) ⋆ known b A)
        op (fun _ => up (bytesAt ⟨some b, 0⟩ A 24 .stack bs)))
    (good : FTotalTriple (up (bytesAt ⟨some b, 0⟩ A 24 .stack bs) ⋆ known b A)
      op (fun _ => up (bytesAt ⟨some b, 0⟩ A 24 .stack bs))) :
    FTotalTriple (up (bytesAt ⟨some b, 0⟩ A 24 .stack bs) ⋆ R)
      op (fun _ => up (bytesAt ⟨some b, 0⟩ A 24 .stack bs) ⋆ R) := by
  fsym [bad, good]

/-- A preceding contract atom forces the conditional's structural reorder before witness
selection. The opaque command prevents a pure-body bypass; the arbitrary exclusive frame
remains in both the precondition and postcondition. -/
example (F : Array Byte → FAssn) (base fee R : FAssn) (c : MemM Unit)
    (bytes : Array Byte) (hne : bytes.size ≠ 0)
    (rule : ∀ bs : Array Byte,
      FTotalTriple (base ⋆ (if bs.size = 0 then fee else F bs)) c
        (fun _ => base ⋆ (if bs.size = 0 then fee else F bs))) :
    FTotalTriple (base ⋆ F bytes ⋆ R) c (fun _ => base ⋆ F bytes ⋆ R) := by
  fsym [rule]

/-! ## Splits on a condition the facts do not decide

The walk splits the goal on a condition (each case with it, or its negation, as a fact) where one
case analysis inside a plan cannot serve: a rule's precondition with an `if` and a frame to infer
(ledger #61), a return whose state has an `if` that the caller's updates need decided (#64), and
a returned `Bool` that the postcondition matches on (#return-bool-split). -/

namespace Split

/-- The `if` behind a definition, as the allocators' `relBytes`. -/
def rel (A : FAssn) (n len : Nat) : FAssn := if n < len then A else emp

/-- The state holds `A`, the rule asks for `rel A n len`, the facts do not decide `n < len`: in
one case the frame is `emp`, in the other `A`. -/
theorem rule_if (c : MemM Nat) (P A : FAssn) (n len : Nat)
    (h : FTotalTriple (P ⋆ rel A n len) c (fun r => ⟪r = 0⟫ ⋆ P ⋆ rel A n len)) :
    FTotalTriple (A ⋆ P) (do let r ← c; pure r) (fun r => ⟪r = 0⟫ ⋆ P ⋆ A) := by
  fsym [h]

/-- The `if` of released bytes `tl` that only its first case mentions (`relBytes … tl`). -/
def relB (A : Array Byte → FAssn) (n len : Nat) (tl : Array Byte) : FAssn :=
  if n < len then A tl else emp

/-- The facts refute the case that mentions the rule's argument `tl`: no atom determines it, and
any value serves (the refined `resize` of a growth). -/
theorem rule_if_unused (c : MemM Nat) (P : FAssn) (A : Array Byte → FAssn) (n len : Nat)
    (h : ∀ tl, FTotalTriple (P ⋆ relB A n len tl) c (fun r => ⟪r = 0⟫ ⋆ P ⋆ relB A n len tl))
    (hn : ¬ n < len) :
    FTotalTriple P (do let r ← c; pure r) (fun r => ⟪r = 0⟫ ⋆ P) := by
  fsym [h]

/-- A cell with some value. -/
def Cell (p : Ptr) : FAssn := fun r => (FAssn.ex fun v => apts p v) r

theorem cell {p : Ptr} {v : BitVec 64} (_h : v.toNat < 10) : EUpd (apts p v) (Cell p) :=
  EUpd.of_imp fun _ hr => ⟨v, hr⟩

theorem cell_lt {p q : Ptr} {v w : BitVec 64} {n len : Nat} (_h : n < len) :
    EUpd (apts p v ⋆ apts q w) (Cell p ⋆ Cell q) :=
  EUpd.of_imp fun _ hr => by
    obtain ⟨r₁, r₂, hd, rfl, h1, h2⟩ := hr
    exact ⟨r₁, r₂, hd, rfl, ⟨v, h1⟩, ⟨w, h2⟩⟩

theorem cell_ge {p : Ptr} {v : BitVec 64} {n len : Nat} (_h : ¬ n < len) :
    EUpd (apts p v) (Cell p) :=
  EUpd.of_imp fun _ hr => ⟨v, hr⟩

/-- The two-cell rule matches the post's outer `⋆`, but only the one-cell rule under
a frame can reach the post. A head mismatch must leave the update available. -/
example (p : Ptr) (v : BitVec 64) (R : FAssn) (hv : v.toNat < 10) :
    FTotalTriple (apts p v ⋆ R) (pure ()) (fun _ => Cell p ⋆ R) := by
  fsym [cell, cell_lt (n := 0) (len := 1)]

set_option linter.unusedVariables false in
/-- The deferred update still has to prove its side condition. -/
example (p : Ptr) (v : BitVec 64) (R : FAssn) (hv : v.toNat = 12) : True := by
  fail_if_success
    have : FTotalTriple (apts p v ⋆ R) (pure ()) (fun _ => Cell p ⋆ R) := by
      fsym [cell, cell_lt (n := 0) (len := 1)]
      done
  trivial

/-- The state and the post have an undecided `if`; each case of the state's takes its update. -/
theorem state_if (p q : Ptr) (v w : BitVec 64) (n len : Nat) :
    FTotalTriple (apts p v ⋆ (if n < len then apts q w else emp)) (pure ())
      (fun _ => Cell p ⋆ (if n < len then Cell q else emp)) := by
  fsym [cell_lt (n := n) (len := len), cell_ge (n := n) (len := len)]

/-- A post by cases of the returned `Bool`. -/
def PostB (p : Ptr) (n len : Nat) : Bool → FAssn
  | true => ⟪n ≤ len⟫ ⋆ Cell p
  | false => ⟪len < n⟫ ⋆ Cell p

/-- The result is `decide (n ≤ len)`, undecided; the post matches on it. -/
theorem return_bool (p : Ptr) (v : BitVec 64) (n len : Nat) (hv : v.toNat < 10) :
    FTotalTriple (apts p v) (pure (decide (n ≤ len)) : MemM Bool) (fun r => PostB p n len r) := by
  fsym [cell (v := v) hv]

/-- … and without an update. -/
theorem return_bool_match (P : FAssn) (n len : Nat) :
    FTotalTriple P (pure (decide (n ≤ len)) : MemM Bool)
      (fun r => (match r with | true => ⟪n ≤ len⟫ | false => ⟪len < n⟫) ⋆ P) := by
  fsym

/-- A post that mentions the returned `Bool` without matching on it: no split, the goal
`f a = g a` is left as it is (`Proofs/Recursion/Proofs.lean`, `parity_total`). -/
theorem return_bool_mention (f g : Nat → Bool) (a : Nat) (h : f a = g a) :
    FTotalTriple emp (pure (f a) : MemM Bool) (fun v => ⟪v = g a⟫) := by
  fsym
  all_goals exact h

end Split

namespace Folded

/-! ## Definitions in an update's postcondition and around the return's (ledger #65, #67) -/

def Pub (p : Ptr) : FAssn := fun r => (FAssn.ex fun v : BitVec 64 => apts p v) r
def Fee (q : Ptr) : FAssn := apts q 0#64

theorem pub_fee {p q : Ptr} {v : BitVec 64} (_ : v.toNat < 10) :
    EUpd (apts p v ⋆ apts q 0#64) (Pub p ⋆ Fee q) :=
  EUpd.of_imp fun _ h => sep_mono_left (fun _ h => ⟨v, h⟩) h

/-- The update names `Fee q`, the return the word it stands for (#65). -/
theorem unfolded_post (p q : Ptr) (x : BitVec 64) (hx : x.toNat < 5) :
    FTotalTriple (apts q 0#64 ⋆ apts p x) (pure ()) (fun _ => Pub p ⋆ apts q 0#64) := by
  fsym [pub_fee]

theorem pub {p : Ptr} {v : BitVec 64} (_ : v.toNat < 10) : EUpd (apts p v) (Pub p) :=
  EUpd.of_imp fun _ h => ⟨v, h⟩

def Body (p : Ptr) : FAssn := Pub p ⋆ emp
def Own (p q : Ptr) : FAssn := apts q 0#64 ⋆ Body p

/-- The head that the update produces is under another definition of the return (#67). (The
update fits both words, so the caller names the one it is for.) -/
theorem nested_head (p q : Ptr) (x : BitVec 64) (hx : x.toNat < 5) :
    FTotalTriple (apts q 0#64 ⋆ apts p x) (pure ()) (fun _ => Own p q) := by
  fsym [pub (p := p)]

end Folded

end SepAuto.Updates
