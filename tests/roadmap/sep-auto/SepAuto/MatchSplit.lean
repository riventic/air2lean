import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Iface.AllocHolding
import ZigLean.Sep.Inv.NodeBump

/-!
# `fsym`: assertions by cases (`docs/proof-automation.md`, "Assertions by cases")

A loop of generated code returns a pair, its exit and its locals, so its exit post says
`match r.1 with | .at n => … | .done => …`:

* **a `match` that waits for a local or for a component of one** (`r.1`, `r.2.1`, a field of a
  structure, a tuple of such): where the plan of the unsplit goal fails, the local is split into the
  cases that the `match` waits for, in the state, the postcondition and the hypotheses (ledger
  #match-on-pair-component);
* **the branch of a state's `if`** is unfolded under its existentials too, as the postcondition's
  is (ledger #state-if-under-ex, #state-if-claim-under-ex).

The split is kept only if it gets the whole plan through: a goal that is false in one case stays open.

At the end, the run's caches: a proof that names an unknown is not reused where the unknown is gone.
-/

namespace SepAuto.MatchSplit
open Zig Zig.FAssn Zig.Auto

-- (the variables of a rejected statement are used in its proof only)
set_option linter.unusedVariables false

inductive Ex where
  | at (n : Nat)
  | done
  | other

/-- A word at `p`. -/
abbrev word (p : Ptr) (v : BitVec 32) : FAssn := up (pts p 4 v)

/-! ## A component of a returned pair -/

/-- The exit post of a loop, by its exit. -/
theorem exit_pair (p : Ptr) (c : MemM (Ex × Nat))
    (h : FTotalTriple emp c fun r =>
      (match r.1 with | .at n => ⟪n < 3⟫ | .done => ⟪True⟫ | .other => ⟪False⟫) ⋆ word p 0) :
    FTotalTriple emp c fun r => match r.1 with
      | .at n => ⟪n < 4⟫ ⋆ word p 0
      | .done => word p 0
      | .other => ⟪False⟫ := by
  fsym [h]

/-- Rejected: one exit's bound is not the state's. -/
example (p : Ptr) (c : MemM (Ex × Nat))
    (h : FTotalTriple emp c fun r =>
      (match r.1 with | .at n => ⟪n < 3⟫ | .done => ⟪True⟫ | .other => ⟪False⟫) ⋆ word p 0) : True := by
  fail_if_success
    have : FTotalTriple emp c fun r => match r.1 with
        | .at n => ⟪n < 2⟫ ⋆ word p 0
        | .done => word p 0
        | .other => ⟪False⟫ := by
      fsym [h]
  trivial

/-- Rejected: the last exit is possible and the postcondition excludes it; the others close. -/
example (p : Ptr) (c : MemM (Ex × Nat))
    (h : FTotalTriple emp c fun r =>
      (match r.1 with | .at n => ⟪n < 3⟫ | .done => ⟪True⟫ | .other => ⟪True⟫) ⋆ word p 0) : True := by
  fail_if_success
    have : FTotalTriple emp c fun r => match r.1 with
        | .at n => ⟪n < 4⟫ ⋆ word p 0
        | .done => word p 0
        | .other => ⟪False⟫ := by
      fsym [h]
  trivial

/-- A fact that `fsym` does not know is left, in its case, with the case's hypotheses. -/
theorem exit_fact_left (p : Ptr) (A : Nat → Prop) (hA : ∀ n, n < 3 → A n) (c : MemM (Ex × Nat))
    (h : FTotalTriple emp c fun r =>
      (match r.1 with | .at n => ⟪n < 3⟫ | .done => ⟪True⟫ | .other => ⟪False⟫) ⋆ word p 0) :
    FTotalTriple emp c fun r => match r.1 with
      | .at n => ⟪A n⟫ ⋆ word p 0
      | .done => word p 0
      | .other => ⟪False⟫ := by
  fsym [h]
  exact hA _ (by assumption)

/-- The value returned is not the pair: only the state is by cases on it. -/
theorem exit_dropped (p : Ptr) (c : MemM (Ex × Nat))
    (h : FTotalTriple emp c fun r => match r.1 with
      | .at n => ⟪n = 1⟫ ⋆ word p 0
      | .done => word p 0
      | .other => ⟪False⟫) :
    FTotalTriple emp (do let r ← c; pure (r.2 + 1)) fun _ => word p 0 := by
  fsym [h]

/-- The words of the exits differ, and a load reads them: the walk splits at the load. -/
theorem exit_load (p : Ptr) (b : BlockId) (hb : p.block = some b) (c : MemM (Ex × Nat))
    (h : FTotalTriple emp c fun r => match r.1 with
      | .at _ => word p 1
      | .done => word p 2
      | .other => ⟪False⟫) :
    FTotalTriple emp (do let _ ← c; Zig.load (BitVec 32) 4 p)
      fun v => ⟪v = 1 ∨ v = 2⟫ ⋆ word p v := by
  fsym [h]

/-- Rejected: the second exit's word. -/
example (p : Ptr) (b : BlockId) (hb : p.block = some b) (c : MemM (Ex × Nat))
    (h : FTotalTriple emp c fun r => match r.1 with
      | .at _ => word p 1
      | .done => word p 2
      | .other => ⟪False⟫) : True := by
  fail_if_success
    have : FTotalTriple emp (do let _ ← c; Zig.load (BitVec 32) 4 p) fun v => ⟪v = 1⟫ ⋆ word p v := by
      fsym [h]
  trivial

/-- An existential in a branch, and a catch-all arm. -/
theorem exit_ex (p : Ptr) (c : MemM (Ex × Nat))
    (h : FTotalTriple emp c fun r => match r.1 with
      | .at n => FAssn.ex fun v : BitVec 32 => ⟪v.toNat = n⟫ ⋆ word p v
      | _ => word p 0) :
    FTotalTriple emp c fun r => match r.1 with
      | .at n => FAssn.ex fun v : BitVec 32 => ⟪v.toNat < n + 1⟫ ⋆ word p v
      | .done => word p 0
      | _ => FAssn.ex fun v : BitVec 32 => word p v := by
  fsym [h]

/-! ## Nested components, structures, tuples -/

/-- A component of a component. -/
theorem nested_pair (p : Ptr) (c : MemM (Nat × (Ex × Nat)))
    (h : FTotalTriple emp c fun r =>
      (match r.2.1 with | .at n => ⟪n < r.1⟫ | .done => ⟪True⟫ | .other => ⟪False⟫) ⋆ word p 0) :
    FTotalTriple emp c fun r => match r.2.1 with
      | .at n => ⟪n ≤ r.1⟫ ⋆ word p 0
      | _ => word p 0 := by
  fsym [h]

structure Run where
  steps : Nat
  exit : Ex

structure Loc where
  run : Run
  cur : Option Ptr

/-- A field of a structure in a pair. -/
theorem nested_struct (p : Ptr) (c : MemM (Loc × Nat))
    (h : FTotalTriple emp c fun r => match r.1.run.exit with
      | .at n => ⟪n = r.1.run.steps⟫ ⋆ word p 0
      | .done => ⟪r.1.run.steps = 0⟫ ⋆ word p 0
      | .other => ⟪False⟫) :
    FTotalTriple emp c fun r => match r.1.run.exit with
      | .at n => ⟪r.1.run.steps ≤ n⟫ ⋆ word p 0
      | .done => ⟪r.1.run.steps < 1⟫ ⋆ word p 0
      | .other => ⟪False⟫ := by
  fsym [h]

/-- Two components at once, in two different `match`es. -/
theorem two_components (p q : Ptr) (l : Loc × Ex) :
    EUpd (match l.2, l.1.cur with
        | .at n, some _ => ⟪n = 0⟫ ⋆ word p 0
        | .at _, none => word p 1
        | _, _ => word q 2)
      (match l.1.cur with
        | some _ => (match l.2 with | .at _ => word p 0 | _ => word q 2)
        | none => (match l.2 with | .at _ => word p 1 | _ => word q 2)) := by
  fsym_entail

/-- A pattern on the pair itself. -/
theorem pair_pattern (p : Ptr) (c : MemM (Ex × Nat))
    (h : FTotalTriple emp c fun r => match r with
      | (.at n, k) => ⟪n < k⟫ ⋆ word p 0
      | (_, k) => ⟪k = 0⟫ ⋆ word p 0) :
    FTotalTriple emp c fun r => match r.1 with
      | .at n => ⟪n ≤ r.2⟫ ⋆ word p 0
      | _ => ⟪r.2 < 1⟫ ⋆ word p 0 := by
  fsym [h]

/-! ## Hypotheses, facts and updates -/

/-- The hypotheses about the pair are kept, by its components, and refute a case. -/
theorem hyps_kept (p : Ptr) (r : Ex × Nat) (hr : r.2 = 5) (hx : r.1 ≠ .other)
    (hm : match r.1 with | .at n => n < r.2 | _ => True) :
    EUpd (match r.1 with | .at _ => word p 0 | .done => word p 0 | .other => emp)
      (match r.1 with | .at n => ⟪n < 5⟫ ⋆ word p 0 | _ => word p 0) := by
  fsym_entail

/-- Rejected: without the hypothesis the last case is possible. -/
example (p : Ptr) (r : Ex × Nat) : True := by
  fail_if_success
    have : EUpd (match r.1 with | .at _ => word p 0 | .done => word p 0 | .other => emp) (word p 0) := by
      fsym_entail
  trivial

/-- A fact by cases on the component. -/
theorem fact_match (r : Ex × Nat) (hm : match r.1 with | .at n => n < 3 | _ => r.2 = 0) :
    EUpd emp ⟪match r.1 with | .at n => n < 4 | _ => r.2 < 1⟫ := by
  fsym_entail

/-- The caller's update applies in each case with its own atoms. -/
theorem upd_cases {Tok Big : Nat → FAssn} (hu : ∀ n, EUpd (Tok n) (Big n)) (c : MemM (Ex × Nat))
    (h : FTotalTriple emp c fun r => match r.1 with
      | .at n => ⟪n = r.2⟫ ⋆ Tok n
      | _ => Tok r.2) :
    FTotalTriple emp c fun r => Big r.2 := by
  fsym [h, hu]

/-- A command over owned bytes (a stand-in that keeps them). -/
@[irreducible] def touch (_p : Ptr) : MemM Unit := pure ()

theorem touch_spec {p : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte} :
    FTotalTriple (up (bytesAt p A S K bs)) (touch p) (fun _ => up (bytesAt p A S K bs)) := by
  unfold touch; exact FTotalTriple.ret (Q := fun _ => _) ()

/-- A command's rule wants the view of a region (its bytes), and an atom that it does not want is a `match`: the
view comes first and nothing is split, so the rest is walked once (one goal is left, not one per case). -/
theorem view_before_split (p : Ptr) (A S : Nat) (K : BlockKind) (bs : Array Byte) (x : Option Nat)
    (Has : Nat → FAssn) (F : Nat → Prop) (hF : ∀ n, n < 3 → F n) :
    FTotalTriple (up (regionIn p A S K 8 bs) ⋆ (match (generalizing := false) x with | some n => Has n | none => emp))
      (touch p) (fun _ => ⟪F 1⟫ ⋆ up (bytesAt p A S K bs) ⋆
        (match (generalizing := false) x with | some n => Has n | none => emp)) := by
  fsym [touch_spec]
  exact hF 1 (by decide)

/-- A `match` that is the same on both sides is an atom: nothing is split. -/
theorem same_match (p : Ptr) (r : Ex × Nat) (A : Nat → FAssn) (B : FAssn) :
    EUpd ((match r.1 with | .at n => A n | _ => B) ⋆ word p 0)
      (word p 0 ⋆ (match r.1 with | .at n => A n | _ => B)) := by
  fsym_entail

/-- Rejected: a number's `match` on a literal has no constructor to split into. -/
example (p : Ptr) (r : BitVec 32 × Nat) : True := by
  fail_if_success
    have : EUpd (match r.1 with | 0#32 => word p 0 | _ => word p 1) (word p 1) := by
      fsym_entail
  trivial

/-! ## The branch of a state's `if` -/

def someCell (p : Ptr) : FAssn := FAssn.ex fun v : BitVec 32 => word p v

def flagged (p : Ptr) : FAssn := FAssn.ex fun b : Bool => ⟪b = b⟫ ⋆ someCell p

/-- The definition under the branch's existential is unfolded, as the postcondition's. -/
theorem if_under_ex (p : Ptr) (n m : Nat) (h : n = m) :
    FTotalTriple (if n < 2 then flagged p else emp) (pure ())
      (fun _ => if m < 2 then flagged p else emp) := by
  fsym

/-- Two existentials deep, in both branches. -/
theorem if_under_two_ex (p q : Ptr) (n m : Nat) (h : n = m) :
    EUpd (if n < 2 then FAssn.ex fun k : Nat => ⟪k < n⟫ ⋆ flagged p else flagged q)
      (if m < 2 then FAssn.ex fun k : Nat => ⟪k < 2⟫ ⋆ flagged p else flagged q) := by
  fsym_entail

/-- The same without an `if`: a state's existential over a definition. -/
theorem ex_over_def (p : Ptr) : EUpd (flagged p) (flagged p ⋆ emp) := by
  fsym_entail

/-- An allocator's contract: the grown bytes' claim is below the existential of the `if` on the growth. The
allocator that holds `M` answers as its child does. -/
theorem resize_holding (CI : ChildAlloc) (M : FAssn) (p : Ptr) (k len n A S : Nat) (K : BlockKind)
    (q q' φ : Frac) (tl : Array Byte) :
    FTotalTriple (CI.rresizePost p k len n A S K q q' φ tl true ⋆ M) (pure ())
      (fun _ => (CI.holding M).rresizePost p k len n A S K q q' φ tl true) := by
  fsym

/-- Rejected: it holds another part. -/
example (CI : ChildAlloc) (M M' : FAssn) (p : Ptr) (k len n A S : Nat) (K : BlockKind) (q q' φ : Frac)
    (tl : Array Byte) : True := by
  fail_if_success
    have : FTotalTriple (CI.rresizePost p k len n A S K q q' φ tl true ⋆ M) (pure ())
        (fun _ => (CI.holding M').rresizePost p k len n A S K q q' φ tl true) := by
      fsym
  trivial

/-- A loop's exit under an existential in a branch: the `match` waits for a local of the branch only. -/
theorem if_ex_match (p : Ptr) (n : Nat) :
    FTotalTriple (if n < 2 then FAssn.ex fun r : Ex × Nat => match r.1 with
        | .at k => ⟪k < 3⟫ ⋆ word p 0
        | .done => word p 0
        | .other => ⟪False⟫
      else word p 0) (pure ()) (fun _ => word p 0) := by
  fsym

/-- Rejected: the last exit is possible, and it has no cell. -/
example (p : Ptr) (n : Nat) : True := by
  fail_if_success
    have : FTotalTriple (if n < 2 then FAssn.ex fun r : Ex × Nat => match r.1 with
          | .at k => ⟪k < 3⟫ ⋆ word p 0
          | .done => word p 0
          | .other => emp
        else word p 0) (pure ()) (fun _ => word p 0) := by
      fsym
  trivial

/-- Rejected: the other pointer's cell. -/
example (p q : Ptr) (n m : Nat) (h : n = m) : True := by
  fail_if_success
    have : FTotalTriple (if n < 2 then flagged p else emp) (pure ())
        (fun _ => if m < 2 then flagged q else emp) := by
      fsym
  trivial

/-! ## Facts about a returned value (ledger #joined-return-test) -/

/-- An exit that returns an error union, or goes on. -/
inductive Leave where
  | ret (r : Except Nat Unit)
  | on

/-- What the exit says of `n`. -/
abbrev Leave.says (A E : Nat → Prop) (n : Nat) : Leave → Prop
  | .ret (.ok _) => A n
  | .ret (.error _) => E n
  | .on => False

/-- The value of a fact on a local inside a constructor: the fact reduces when the local is known. -/
theorem known_inside (A E : Nat → Prop) (n : Nat) (r : Except Nat Unit) :
    FTotalTriple (⟪Leave.says A E n (.ret r)⟫ ⋆ ⟪r = .ok ()⟫) (pure ()) (fun _ => ⟪A n⟫) := by
  fsym

/-- The tag of an error union with the literal on the left, as a path's value has it: the one constructor
that passes the test, in all facts. -/
theorem tag_of_path (A E : Nat → Prop) (n : Nat) (r : Except Nat Unit) :
    FTotalTriple (⟪Leave.says A E n (.ret r)⟫ ⋆ ⟪true = !match r with | .error _ => true | .ok _ => false⟫)
      (pure ()) (fun _ => ⟪A n⟫) := by
  fsym

/-- The other tag. -/
theorem tag_of_path_error (A E : Nat → Prop) (n : Nat) (r : Except Nat Unit) :
    FTotalTriple (⟪Leave.says A E n (.ret r)⟫ ⋆ ⟪¬(!match r with | .error _ => true | .ok _ => false) = true⟫)
      (pure ()) (fun _ => ⟪E n⟫) := by
  fsym

/-- No constructor passes both facts: the case does not happen. -/
theorem no_tag (E : Nat → Prop) (n : Nat) (r : Except Nat Unit) :
    FTotalTriple (⟪Leave.says (fun _ => False) E n (.ret r)⟫ ⋆
        ⟪true = !match r with | .error _ => true | .ok _ => false⟫)
      (pure ()) (fun _ => ⟪n = 0⟫) := by
  fsym

/-- Rejected: what the other constructor says. -/
example (A E : Nat → Prop) (n : Nat) (r : Except Nat Unit) : True := by
  fail_if_success
    have : FTotalTriple (⟪Leave.says A E n (.ret r)⟫ ⋆
        ⟪true = !match r with | .error _ => true | .ok _ => false⟫) (pure ()) (fun _ => ⟪E n⟫) := by
      fsym
  trivial

/-! ## A cached proof with an unknown -/

/-- A probe's proof is reused while its unknown is declared, and not after a restore that drops the unknown
(ledger #arith-fact-foreign-unknown: `omega`'s facts asked for its type). -/
example : True := by
  run_tac withRunCaches do
    let key := Lean.mkConst ``True
    let other := Lean.mkConst ``True.intro
    let s ← Lean.Elab.Tactic.saveState
    let first ← probe key 0 (some <$> Lean.Meta.mkFreshExprMVar key)
    let again ← probe key 0 (return some other)
    unless again == first do Lean.throwError "the cached proof is not reused"
    s.restore
    let later ← probe key 0 (return some other)
    unless later == some other do Lean.throwError "a proof with an unknown that is gone is reused"
  trivial

/-- A returned value that a fact lists with a test each (a loop's exits): the fact is split, not the value. -/
theorem listed_values (a : Nat) (c : MemM (Except String Nat))
    (h : FTotalTriple emp c fun r => ⟪(a = 0 ∧ r = .error "none") ∨ (¬ a = 0 ∧ r = .error "some")⟫) :
    FTotalTriple emp c fun r => ⟪match r with
      | .ok _ => False
      | .error e => (a = 0 ∧ e = "none") ∨ (¬ a = 0 ∧ e = "some")⟫ := by
  fsym [h]

/-- A value without its test decides nothing. -/
example (a : Nat) (c : MemM (Except String Nat))
    (h : FTotalTriple emp c fun r => ⟪(a = 0 ∧ r = .error "none") ∨ r = .error "some"⟫) : True := by
  fail_if_success
    have : FTotalTriple emp c fun r => ⟪match r with
        | .ok _ => False
        | .error e => (a = 0 ∧ e = "none") ∨ (¬ a = 0 ∧ e = "some")⟫ := by
      fsym [h]
  trivial

end SepAuto.MatchSplit
