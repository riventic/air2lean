import ZigLean.Sep.Fsym.AutoWP
import ZigLean.Sep.Thread.ThreadCall

/-!
# Loops that a protocol's specification counts (P09, docs/invariant-synthesis.md)

A code structure (`Promises`) whose loops do one thing per iteration that only a hypothesis describes, a number of times
that the program fixes. `turns` runs in a protocol, in a function with a statement about its run: its invariant is what the
statement says of the number of iterations, at the count. `fill` runs before the protocol starts: its invariant is what the
protocol's start asks for (`start_ok`), at the count. `Proof.lean` walks both.

The other loops are outside the family (`Air2Lean/InvGenCountProtocol.lean`); the record of `Promises/Inv.lean` says why each
one is.
-/

namespace Promises

open Zig Zig.Conc Zig.Conc.Proto

section Forms

variable {Tgt σ E : Type}

/-- Below `n`, `turn` and one more in the local `i`. -/
def countOf (turn : ConcM Tgt Unit) (n : BitVec 64) (i : σ → BitVec 64) (setI : σ → BitVec 64 → σ) (rep stop : E) :
    CM Tgt σ E := do
  let s ← get
  if Zig.lt false (i s) n then do
    callC turn
    let i' ← Zig.add false (i s) (1 : BitVec 64) (safe := false)
    modify (fun s => setI s i')
    pure rep
  else pure stop

/-- A loop from the number `v` of the local, and the rest of the function. -/
def runOf [Inhabited σ] {α : Type} (setI : σ → BitVec 64 → σ) (v : BitVec 64) (body : CM Tgt σ E) (again : E → Bool)
    (rest : ConcM Tgt α) : ConcM Tgt α := do
  let _ ← StateT.run' (do
    modify (setI · v)
    let _ ← loop body again) default
  rest

end Forms

/-- The programs. -/
structure Promises (Tgt : Type) where
  σ : Type
  [inh : Inhabited σ]
  i : σ → BitVec 64
  setI : σ → BitVec 64 → σ
  i_setI : ∀ s v, i (setI s v) = v
  /-- A local that no iteration changes. -/
  h : σ → Ptr
  h_setI : ∀ s v, h (setI s v) = h s
  E : Type
  rep : E
  stop : E
  again : E → Bool
  again_rep : again rep = true
  again_stop : again stop = false
  turn : ConcM Tgt Unit
  prepare : ConcM Tgt Unit
  read : ConcM Tgt (BitVec 32)
  turns : CM Tgt σ E
  turns_eq : turns = countOf turn 3 i setI rep stop
  runTurns : ConcM Tgt Unit
  runTurns_eq : runTurns = runOf setI 0 turns again (pure ())
  fill : CM Tgt σ E
  fill_eq : fill = countOf prepare 4 i setI rep stop
  main : ConcM Tgt Unit
  main_eq : main = runOf setI 0 fill again (pure ())
  -- the statement has the number of iterations twice
  twice : CM Tgt σ E
  twice_eq : twice = countOf turn 3 i setI rep stop
  runTwice : ConcM Tgt Unit
  runTwice_eq : runTwice = runOf setI 0 twice again (pure ())
  -- the statement does not have it
  silent : CM Tgt σ E
  silent_eq : silent = countOf turn 3 i setI rep stop
  runSilent : ConcM Tgt Unit
  runSilent_eq : runSilent = runOf setI 0 silent again (pure ())
  -- the count starts at 1
  late : CM Tgt σ E
  late_eq : late = countOf turn 3 i setI rep stop
  runLate : ConcM Tgt Unit
  runLate_eq : runLate = runOf setI 1 late again (pure ())
  -- the statement says how many stops the run passes
  paid : CM Tgt σ E
  paid_eq : paid = countOf turn 3 i setI rep stop
  runPaid : ConcM Tgt Unit
  runPaid_eq : runPaid = runOf setI 0 paid again (pure ())
  -- the statement is about the value that the function returns
  valued : CM Tgt σ E
  valued_eq : valued = countOf turn 3 i setI rep stop
  runValued : ConcM Tgt (BitVec 32)
  runValued_eq : runValued = runOf setI 0 valued again read

attribute [instance] Promises.inh

section Statements

variable {Tgt γ : Type} (K : Promises Tgt) (P : Proto Tgt γ) (t : ThreadId) (I : Nat → (ThreadId → γ) → Mem → Prop)

/-- What `runTurns` promises: from `I 0` to `I 3`, for every fact `I k` of the protocol after `k` turns. -/
def TurnsStmt : Prop :=
  ∀ (G : ThreadId → γ) (m : Mem) (d : Nat), I 0 G m → m.current = t →
    P.WP t K.runTurns (fun _ G' m' d' => d' ≤ d ∧ m'.current = t ∧ I 3 G' m') G m d

/-- Two facts, each at the number of iterations. -/
def TwiceStmt (J : Nat → Mem → Prop) : Prop :=
  ∀ (G : ThreadId → γ) (m : Mem) (d : Nat), I 0 G m → J 3 m →
    P.WP t K.runTwice (fun _ G' m' _ => I 3 G' m' ∧ J 3 m') G m d

/-- The thread is the same. -/
def SilentStmt : Prop :=
  ∀ (G : ThreadId → γ) (m : Mem) (d : Nat), m.current = t → P.WP t K.runSilent (fun _ _ m' _ => m'.current = t) G m d

def LateStmt : Prop :=
  ∀ (G : ThreadId → γ) (m : Mem) (d : Nat), I 0 G m → P.WP t K.runLate (fun _ G' m' _ => I 3 G' m') G m d

/-- Three stops at least. -/
def PaidStmt : Prop :=
  ∀ (G : ThreadId → γ) (m : Mem) (d : Nat), I 0 G m → P.WP t K.runPaid (fun _ G' m' d' => d' + 3 ≤ d ∧ I 3 G' m') G m d

def ValuedStmt : Prop :=
  ∀ (G : ThreadId → γ) (m : Mem) (d : Nat), I 0 G m → P.WP t K.runValued (fun v G' m' _ => I v.toNat G' m') G m d

end Statements

/-- A protocol that needs four things done before it starts. -/
def after {Tgt : Type} (Ready : Nat → Mem → Prop) : Proto Tgt Nat where
  inv G m := G = (fun _ => 0) ∧ m.current = 0 ∧ ∀ k < 4, Ready k m
  init _ _ := False
  fin _ := True

/-- The start of `after`. -/
theorem start_ok {Tgt : Type} (Ready : Nat → Mem → Prop) {m : Mem} (hc : m.current = 0) (hr : ∀ k < 4, Ready k m) :
    (after Ready : Proto Tgt Nat).inv (fun _ => 0) m := ⟨rfl, hc, hr⟩

end Promises
