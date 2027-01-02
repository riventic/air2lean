import ZigLean.Sep.Fsym.AutoAll

/-!
# Loops with a registered invariant (`@[fsym_inv]`, P09-E4)

A loop body `B` in the shape the translator emits (`Zig.loop (B p n) again` over a locals
structure, its exit matched by the caller) with the invariant `B.inv`, the measure `B.meas` and
the exit post `B.post` registered by `@[fsym_inv]`. `fsym` proves the function that runs the loop
with no loop lemma: at the loop it applies `FLogic.loop_measure` (`FTriple.loop` in the
partial logic) with the registered definitions, plans the invariant at entry (the unknown `v0`,
the value at `p` there, and the frame) and walks the body's step.

A wrong invariant (one that the body does not keep) is rejected: the walk of the step fails.
-/

namespace SepAuto.LoopInv
open Zig Zig.FAssn Zig.Auto

structure Locals where
  i : BitVec 32
  deriving Inhabited

inductive Exit where
  | ret
  | brk
  | rep

def again : Exit → Bool
  | .rep => true
  | _ => false

/-- `while (i < n) : (i += 1) { *p += 1; }` -/
def fill.loop (p : Ptr) (n : BitVec 32) : MM Locals Exit := do
  let i ← pure ((← get).i)
  if Zig.lt false i n then (do
    let v ← Zig.load (BitVec 64) 8 p
    let v' ← Zig.add false v (1 : BitVec 64)
    Zig.store (α := BitVec 64) 8 p v'
    let i' ← Zig.add false ((← get).i) (1 : BitVec 32)
    modify (fun s => { s with i := i' })
    pure .rep)
  else (do
    pure .brk)

/-- The invariant: `*p` went up by `i` since the entry, where it was `v0`. -/
@[fsym_inv] def fill.loop.inv (p : Ptr) (n : BitVec 32) (v0 : BitVec 64) (s : Locals) : FAssn :=
  ⟪s.i.toNat ≤ n.toNat ∧ v0.toNat + n.toNat < 2 ^ 64⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + s.i.toNat⟫ ⋆ up (pts p 8 v))

/-- The iterations left. -/
@[fsym_inv] def fill.loop.meas (n : BitVec 32) (s : Locals) : Nat :=
  n.toNat - s.i.toNat

/-- At the exit `*p` went up by `n`. -/
@[fsym_inv] def fill.loop.post (p : Ptr) (n : BitVec 32) (v0 : BitVec 64) (r : Exit × Locals) :
    FAssn :=
  ⟪r.1 = .brk⟫ ⋆ (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + n.toNat⟫ ⋆ up (pts p 8 v))

def fill (p : Ptr) (n : BitVec 32) : MemM Unit := do
  let e ← ((do
    modify (fun s => { s with i := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (fill.loop p n) again) : MM Locals Exit) with
    | .brk => (do
      pure .ret)
    | e => pure e) : MM Locals Exit).run' (default : Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

/-- **The loop by its registered invariant**: no loop lemma, no `fsym` argument; the frame `R`
stays outside the loop. -/
theorem fill_total (R : FAssn) (p : Ptr) (n : BitVec 32) (v : BitVec 64)
    (hfit : v.toNat + n.toNat < 2 ^ 64) :
    FTotalTriple (up (pts p 8 v) ⋆ R) (fill p n)
      (fun _ => (FAssn.ex fun w : BitVec 64 => ⟪w.toNat = v.toNat + n.toNat⟫ ⋆ up (pts p 8 w)) ⋆ R) := by
  unfold fill
  fsym

/-- The same loop in the partial logic (`FTriple.loop`: the measure is not used). -/
theorem fill_partial (p : Ptr) (n : BitVec 32) (v : BitVec 64) (hfit : v.toNat + n.toNat < 2 ^ 64) :
    FTriple (up (pts p 8 v)) (fill p n)
      (fun _ => FAssn.ex fun w : BitVec 64 => ⟪w.toNat = v.toNat + n.toNat⟫ ⋆ up (pts p 8 w)) := by
  unfold fill
  fsym

/-- The same loop in a thread (`FTTotalTriple.loop_measure`: the body's steps with the locality
of their commands). -/
theorem fill_thread (p : Ptr) (n : BitVec 32) (v : BitVec 64) (hfit : v.toNat + n.toNat < 2 ^ 64) :
    FTTotalTriple (up (pts p 8 v)) (fill p n)
      (fun _ => FAssn.ex fun w : BitVec 64 => ⟪w.toNat = v.toNat + n.toNat⟫ ⋆ up (pts p 8 w)) := by
  unfold fill
  fsym

/-- `while (i > 0) : (i -= 1) { *p += 1; }` -/
def drain.loop (p : Ptr) : MM Locals Exit := do
  let i ← pure ((← get).i)
  if Zig.gt false i (0 : BitVec 32) then (do
    let v ← Zig.load (BitVec 64) 8 p
    let v' ← Zig.add false v (1 : BitVec 64)
    Zig.store (α := BitVec 64) 8 p v'
    let i' ← Zig.sub false ((← get).i) (1 : BitVec 32)
    modify (fun s => { s with i := i' })
    pure .rep)
  else (do
    pure .brk)

/-- The invariant from the locals `s0` at the entry: `*p` went up by the iterations so far. -/
@[fsym_inv] def drain.loop.inv (p : Ptr) (s0 : Locals) (v0 : BitVec 64) (s : Locals) : FAssn :=
  ⟪s.i.toNat ≤ s0.i.toNat ∧ v0.toNat + s0.i.toNat < 2 ^ 64⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + (s0.i.toNat - s.i.toNat)⟫ ⋆ up (pts p 8 v))

@[fsym_inv] def drain.loop.meas (s : Locals) : Nat :=
  s.i.toNat

@[fsym_inv] def drain.loop.post (p : Ptr) (s0 : Locals) (v0 : BitVec 64) (r : Exit × Locals) :
    FAssn :=
  ⟪r.1 = .brk⟫ ⋆ (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + s0.i.toNat⟫ ⋆ up (pts p 8 v))

def drain (p : Ptr) (n : BitVec 32) : MemM Unit := do
  let e ← ((do
    modify (fun s => { s with i := n })
    match ← ((do
      Zig.loop (drain.loop p) again) : MM Locals Exit) with
    | .brk => (do
      pure .ret)
    | e => pure e) : MM Locals Exit).run' (default : Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

/-- **An entry fact that only the whole plan determines**: the witness of `*p` at the entry is
fixed by the cell, after the planner has kept the fact `v = v + (n - n)`; it is proved then. -/
theorem drain_total (p : Ptr) (n : BitVec 32) (v : BitVec 64) (hfit : v.toNat + n.toNat < 2 ^ 64) :
    FTotalTriple (up (pts p 8 v)) (drain p n)
      (fun _ => FAssn.ex fun w : BitVec 64 => ⟪w.toNat = v.toNat + n.toNat⟫ ⋆ up (pts p 8 w)) := by
  unfold drain
  fsym

/-- The same body under another name … -/
def bad.loop (p : Ptr) (n : BitVec 32) : MM Locals Exit := fill.loop p n

/-- … whose registered invariant is wrong: it holds at the entry, but the step does not keep it
(`*p` goes up by 1 per iteration, not by 2). -/
@[fsym_inv] def bad.loop.inv (p : Ptr) (n : BitVec 32) (v0 : BitVec 64) (s : Locals) : FAssn :=
  ⟪s.i.toNat ≤ n.toNat ∧ v0.toNat + 2 * n.toNat < 2 ^ 64⟫ ⋆
    (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + 2 * s.i.toNat⟫ ⋆ up (pts p 8 v))

@[fsym_inv] def bad.loop.meas (n : BitVec 32) (s : Locals) : Nat :=
  n.toNat - s.i.toNat

@[fsym_inv] def bad.loop.post (p : Ptr) (n : BitVec 32) (v0 : BitVec 64) (r : Exit × Locals) :
    FAssn :=
  ⟪r.1 = .brk⟫ ⋆ (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + 2 * n.toNat⟫ ⋆ up (pts p 8 v))

def bad (p : Ptr) (n : BitVec 32) : MemM Unit := do
  let e ← ((do
    modify (fun s => { s with i := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (bad.loop p n) again) : MM Locals Exit) with
    | .brk => (do
      pure .ret)
    | e => pure e) : MM Locals Exit).run' (default : Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

/-- `while (i < n) : (i += 1) { if (*p == 0) return; }`: a loop with two exits. -/
def find.loop (p : Ptr) (n : BitVec 32) : MM Locals Exit := do
  let i ← pure ((← get).i)
  if Zig.lt false i n then (do
    let v ← Zig.load (BitVec 64) 8 p
    if v == 0 then (do
      pure .ret)
    else (do
      let i' ← Zig.add false ((← get).i) (1 : BitVec 32)
      modify (fun s => { s with i := i' })
      pure .rep))
  else (do
    pure .brk)

@[fsym_inv] def find.loop.inv (p : Ptr) (n : BitVec 32) (v0 : BitVec 64) (s : Locals) : FAssn :=
  ⟪s.i.toNat ≤ n.toNat⟫ ⋆ up (pts p 8 v0)

@[fsym_inv] def find.loop.meas (n : BitVec 32) (s : Locals) : Nat :=
  n.toNat - s.i.toNat

/-- The exit post names each exit by a `match` on it (no equation for `r.1`). -/
@[fsym_inv] def find.loop.post (p : Ptr) (n : BitVec 32) (v0 : BitVec 64) (r : Exit × Locals) :
    FAssn :=
  ⟪match r.1 with
   | .ret => v0 = 0
   | .brk => True
   | .rep => False⟫ ⋆ up (pts p 8 v0)

def find (p : Ptr) (n : BitVec 32) : MemM Bool := do
  let e ← ((do
    modify (fun s => { s with i := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (find.loop p n) again) : MM Locals Exit) with
    | .brk => (do
      pure .brk)
    | e => pure e) : MM Locals Exit).run' (default : Locals)
  match e with
  | .ret => pure true
  | .brk => pure false
  | .rep => throw .panic

/-- **A continuation that matches the exit**, after an exit post that names several exits: the
walk splits the `match` that the continuation runs from the loop's result (`StateT.run (match
x.fst with …) x.snd`), one case per exit. -/
theorem find_total (p : Ptr) (n : BitVec 32) (v : BitVec 64) :
    FTotalTriple (up (pts p 8 v)) (find p n) (fun b => ⟪b = true → v = 0⟫ ⋆ up (pts p 8 v)) := by
  unfold find
  fsym

section
open Lean Meta Elab Tactic Zig.Auto.Report
-- The claims below are quoted inside `run_tac`: unhygienic, so they name the example's variables.
set_option hygiene false

set_option linter.unusedVariables false in
/-- **A wrong invariant is rejected**: `fsym` does not prove the (false) claim of `bad` with it.
It applies the loop rule (the invariant holds at the entry) and leaves goals: the walk of the step
does not reach the invariant at the next iteration. The goal is inspected, never admitted. -/
example (p : Ptr) (n : BitVec 32) (v : BitVec 64) (hfit : v.toNat + 2 * n.toNat < 2 ^ 64) :
    True := by
  run_tac withMainContext do
    let ty ← elabTerm (← `(FTotalTriple (up (pts p 8 v)) (bad p n) (fun _ =>
      FAssn.ex fun w : BitVec 64 => ⟪w.toNat = v.toNat + 2 * n.toNat⟫ ⋆ up (pts p 8 w)))) none
    let g ← mkFreshExprSyntheticOpaqueMVar (← deltaExpand ty (· == ``bad))
    let (gs, report) ← runReport g.mvarId!
    -- every residual is in the walk of the step, whose postcondition is the measure's decrease
    -- and the invariant at the next iteration
    let inStep (r : Residual) := (r.origin.source.text.splitOn "bad.loop.meas").length > 1
    unless !gs.isEmpty && report.residuals.all inStep do
      throwError "the wrong invariant was not rejected by the walk of its step: {line report}"
  trivial

/-- A body whose invariant does not hold at the entry (`*p` would be `v0 + 1` there). -/
def early.loop (p : Ptr) (n : BitVec 32) : MM Locals Exit := bad.loop p n

@[fsym_inv] def early.loop.inv (p : Ptr) (n : BitVec 32) (v0 : BitVec 64) (s : Locals) : FAssn :=
  ⟪s.i.toNat ≤ n.toNat⟫ ⋆ (FAssn.ex fun v : BitVec 64 => ⟪v.toNat = v0.toNat + s.i.toNat + 1⟫ ⋆ up (pts p 8 v))

@[fsym_inv] def early.loop.meas (n : BitVec 32) (s : Locals) : Nat :=
  n.toNat - s.i.toNat

set_option linter.unusedVariables false in
/-- **An invariant that does not hold at the entry** is reported as such: one residual, the loop
with `invariant_not_established` at `loop_entry`. -/
example (p : Ptr) (n : BitVec 32) (v : BitVec 64) : True := by
  run_tac withMainContext do
    let ty ← elabTerm (← `(FTotalTriple (up (pts p 8 v))
      ((Zig.loop (early.loop p n) again).run { i := 0 }) (fun _ => up (pts p 8 v)))) none
    let g ← mkFreshExprSyntheticOpaqueMVar ty
    let (gs, report) ← runReport g.mvarId!
    unless gs.length == 1 && report.residuals.size == 1 &&
        report.residuals[0]!.origin.reason == "invariant_not_established" &&
        report.residuals[0]!.origin.condition == "loop_entry" do
      throwError "the entry was not reported: {line report}"
  trivial

end

/-- The loop concurrently: a body of `CM` over the locals `Nat` that counts down, its invariant
for every target (`CTriple.loop`) and no registered exit post (the strongest post of the step's
exits, inferred: P09-E2). -/
def cdown {Tgt : Type} : CM Tgt Nat Bool := do
  callMC Zig.tick
  let n ← get
  if n == 0 then pure false
  else
    set (n - 1)
    pure true

set_option linter.unusedVariables false in
@[fsym_inv] def cdown.inv (Tgt : Type) (s : Nat) : FAssn := plain

theorem cdown_loop {Tgt : Type} (R : FAssn) (s : Nat) :
    CTriple (Tgt := Tgt) (R ⋆ plain) ((Zig.loop cdown fun b : Bool => b).run s) (fun _ => R ⋆ plain) := by
  fsym

/-- A step that substitutes a parameter of the body (the function pointer of a call, decided by its test)
reverts it in the unknown exit post's context, which is then assigned through a new unknown. -/
def choose (f : Ptr) : MM Nat Bool := do
  callM Zig.tick
  if f == (⟨some 1, 0⟩ : Ptr) then pure false
  else
    let n ← get
    if n == 0 then pure false
    else
      set (n - 1)
      pure true

set_option linter.unusedVariables false in
@[fsym_inv] def choose.inv (f : Ptr) (s : Nat) : FAssn := plain

theorem choose_loop (f : Ptr) (s : Nat) :
    FTriple plain ((Zig.loop (choose f) fun b : Bool => b).run s) (fun r => ⟪r.1 = false⟫ ⋆ plain) := by
  fsym

/-- Two paths of the step that join: the exit post is then an unknown over the whole context. -/
def pick (f : Ptr) : MM Nat Bool := do
  let n ← get
  let b ← if f == (⟨some 1, 0⟩ : Ptr) then callM (do tick; pure true) else callM (do tick; tick; pure true)
  if n == 0 then pure false
  else
    set (n - 1)
    pure b

set_option linter.unusedVariables false in
@[fsym_inv] def pick.inv (f : Ptr) (s : Nat) : FAssn := plain

section

variable {f : Ptr} {s : Nat}

/-- Under section variables, which the theorem's own auxiliary declaration depends on: an exit post over it
would state the theorem itself, so `fsym` clears it first. -/
theorem pick_loop :
    FTriple plain ((Zig.loop (pick f) fun b : Bool => b).run s) (fun r => ⟪r.1 = false⟫ ⋆ plain) := by
  fsym

end

inductive Scan
  | next
  | done
  | found (n : Nat)

def scan (k : Nat) : MM Nat Scan := do
  callM tick
  let n ← get
  if n == k then pure .done
  else if n == 7 then pure (.found n)
  else
    set (n + 1)
    pure .next

def scanAll (k : Nat) : MemM Nat := do
  let r ← (Zig.loop (scan k) fun | .next => true | _ => false).run 0
  match r.1 with
  | .next => pure 0
  | .done => pure k
  | .found n => pure n

set_option linter.unusedVariables false in
@[fsym_inv] def scan.inv (k : Nat) (s : Nat) : FAssn := plain

/-- The exits `(label, s)` of the loop against the label in each case of its continuation: an equation of
pairs, split into its components. -/
theorem scanAll_spec {k : Nat} :
    FTriple plain (scanAll k) (fun r => if r = k then plain else ⟪r = 7⟫ ⋆ plain) := by
  fsym [scanAll]

/-- The same where no path leaves the loop: its exit post is `⟪False⟫`. -/
def stay (f : Ptr) : MM Nat Bool := do
  callM Zig.tick
  if f == (⟨some 1, 0⟩ : Ptr) then pure true
  else
    set 0
    pure true

set_option linter.unusedVariables false in
@[fsym_inv] def stay.inv (f : Ptr) (s : Nat) : FAssn := plain

theorem stay_loop (f : Ptr) (s : Nat) :
    FTriple plain ((Zig.loop (stay f) fun b : Bool => b).run s) (fun _ => ⟪False⟫) := by
  fsym

/-- Registrations that are not a loop body's invariant are rejected when they are added. -/
def notALoop : Nat := 0

/-- error: @[fsym_inv] SepAuto.LoopInv.notALoop.invariant: its name does not end in `inv`, `meas` or `post`; expected the definition `B.inv`, `B.meas` or `B.post` of a loop body `B` -/
#guard_msgs in
@[fsym_inv] def notALoop.invariant (s : Locals) : FAssn := emp

/-- error: @[fsym_inv] SepAuto.LoopInv.fill.loop.post2: its name does not end in `inv`, `meas` or `post`; expected the definition `B.inv`, `B.meas` or `B.post` of a loop body `B` -/
#guard_msgs in
@[fsym_inv] def fill.loop.post2 (r : Exit × Locals) : FAssn := emp

set_option linter.unusedVariables false in
/--
error: @[fsym_inv] SepAuto.LoopInv.early.loop.post: its last parameter is not of type Exit ×
  Locals; expected the definition `B.inv`, `B.meas` or `B.post` of a loop body `B`
-/
#guard_msgs in
@[fsym_inv] def early.loop.post (s : Locals) : FAssn := emp

/-- (`fsym` binds the locals at the loop's entry by the name `s0`.) -/
def misnamed.loop (p : Ptr) (n : BitVec 32) : MM Locals Exit := fill.loop p n

set_option linter.unusedVariables false in
/-- error: @[fsym_inv] SepAuto.LoopInv.misnamed.loop.inv: its parameter init of the locals' type is not named s0 (the locals at the loop's entry); expected the definition `B.inv`, `B.meas` or `B.post` of a loop body `B` -/
#guard_msgs in
@[fsym_inv] def misnamed.loop.inv (p : Ptr) (n : BitVec 32) (init : Locals) (s : Locals) : FAssn :=
  emp

/-! ## A pure function's loop, lifted into memory

A pure function (`Zig.Result`) runs its loop over `Zig.M σ ε`; a caller that inlines it has the
command `StateT.lift ((Zig.loop (B xs) again).run s₀)`. `fsym` applies the lifted loop rule
(`FLogic.liftLoop_measure`, `FTriple.liftLoop`, `FTTotalTriple.liftLoop_measure`) with the
body's registered invariant, as for a memory loop. -/

structure CLocals where
  i : BitVec 32
  acc : BitVec 32
  deriving Inhabited

inductive CExit where
  | ret (v : BitVec 32)
  | brk
  | rep

def cagain : CExit → Bool
  | .rep => true
  | _ => false

/-- `while (i < n) : (i += 1) { acc += 2; }` in a pure function. -/
def twice.loop (n : BitVec 32) : Zig.M CLocals CExit := do
  let i ← pure ((← get).i)
  if Zig.lt false i n then (do
    let a ← pure ((← get).acc)
    let a' ← Zig.add false a (2 : BitVec 32)
    modify (fun s => { s with acc := a' })
    let i' ← Zig.add false ((← get).i) (1 : BitVec 32)
    modify (fun s => { s with i := i' })
    pure .rep)
  else (do
    pure .brk)

@[fsym_inv] def twice.loop.inv (n : BitVec 32) (s : CLocals) : FAssn :=
  ⟪s.i.toNat ≤ n.toNat ∧ s.acc.toNat = 2 * s.i.toNat⟫

@[fsym_inv] def twice.loop.meas (n : BitVec 32) (s : CLocals) : Nat :=
  n.toNat - s.i.toNat

@[fsym_inv] def twice.loop.post (n : BitVec 32) (r : CExit × CLocals) : FAssn :=
  ⟪r.1 = .brk ∧ r.2.acc.toNat = 2 * n.toNat⟫

/-- The pure function: `2 * n`, by the loop. -/
def twice (n : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    modify (fun s => { s with i := (0 : BitVec 32) })
    modify (fun s => { s with acc := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (twice.loop n) cagain) : Zig.M CLocals CExit) with
    | .brk => (do
      let a ← pure ((← get).acc)
      pure (.ret a))
    | e => pure e) : Zig.M CLocals CExit).run' (default : CLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

/-- **A pure loop by its registered invariant**, inlined under `StateT.lift`; the frame `R` stays
outside the loop. -/
theorem twice_total (R : FAssn) (n : BitVec 32) (h : 2 * n.toNat < 2 ^ 32) :
    FTotalTriple R (StateT.lift (twice n) : MemM (BitVec 32))
      (fun r => ⟪r.toNat = 2 * n.toNat⟫ ⋆ R) := by
  fsym

/-- The same in the partial logic (`FTriple.liftLoop`). -/
theorem twice_partial (R : FAssn) (n : BitVec 32) (h : 2 * n.toNat < 2 ^ 32) :
    FTriple R (StateT.lift (twice n) : MemM (BitVec 32)) (fun r => ⟪r.toNat = 2 * n.toNat⟫ ⋆ R) := by
  fsym

/-- The same in a thread (`FTTotalTriple.liftLoop_measure`: a pure step is local). -/
theorem twice_thread (R : FAssn) (n : BitVec 32) (h : 2 * n.toNat < 2 ^ 32) :
    FTTotalTriple R (StateT.lift (twice n) : MemM (BitVec 32))
      (fun r => ⟪r.toNat = 2 * n.toNat⟫ ⋆ R) := by
  fsym

/-- A mutated body (`acc += 3`) under the same invariant … -/
def thrice.loop (n : BitVec 32) : Zig.M CLocals CExit := do
  let i ← pure ((← get).i)
  if Zig.lt false i n then (do
    let a ← pure ((← get).acc)
    let a' ← Zig.add false a (3 : BitVec 32)
    modify (fun s => { s with acc := a' })
    let i' ← Zig.add false ((← get).i) (1 : BitVec 32)
    modify (fun s => { s with i := i' })
    pure .rep)
  else (do
    pure .brk)

@[fsym_inv] def thrice.loop.inv (n : BitVec 32) (s : CLocals) : FAssn :=
  ⟪s.i.toNat ≤ n.toNat ∧ s.acc.toNat = 2 * s.i.toNat⟫

@[fsym_inv] def thrice.loop.meas (n : BitVec 32) (s : CLocals) : Nat :=
  n.toNat - s.i.toNat

@[fsym_inv] def thrice.loop.post (n : BitVec 32) (r : CExit × CLocals) : FAssn :=
  ⟪r.1 = .brk ∧ r.2.acc.toNat = 2 * n.toNat⟫

/-- … and the right body with a measure that does not decrease. -/
def climb.loop (n : BitVec 32) : Zig.M CLocals CExit := twice.loop n

@[fsym_inv] def climb.loop.inv (n : BitVec 32) (s : CLocals) : FAssn :=
  ⟪s.i.toNat ≤ n.toNat ∧ s.acc.toNat = 2 * s.i.toNat⟫

@[fsym_inv] def climb.loop.meas (s : CLocals) : Nat :=
  s.i.toNat

@[fsym_inv] def climb.loop.post (n : BitVec 32) (r : CExit × CLocals) : FAssn :=
  ⟪r.1 = .brk ∧ r.2.acc.toNat = 2 * n.toNat⟫

section
open Lean Meta Elab Tactic Zig.Auto.Report
set_option hygiene false

set_option linter.unusedVariables false in
/-- **A mutated pure body and a measure that does not decrease are rejected**: the lifted loop
rule applies (each invariant holds at the entry) and the walk of the step leaves goals, all in the
step (whose postcondition names the measure). The goals are inspected, never admitted. -/
example (n : BitVec 32) (h : 2 * n.toNat < 2 ^ 32) : True := by
  run_tac withMainContext do
    for (B, meas) in [(``thrice.loop, "thrice.loop.meas"), (``climb.loop, "climb.loop.meas")] do
      let ty ← elabTerm (← `(FTotalTriple emp
        (StateT.lift ((Zig.loop ($(mkIdent B) n) cagain).run { i := 0, acc := 0 }) :
          MemM (CExit × CLocals))
        (fun r => ⟪r.1 = .brk ∧ r.2.acc.toNat = 2 * n.toNat⟫))) none
      let g ← mkFreshExprSyntheticOpaqueMVar ty
      let (gs, report) ← runReport g.mvarId!
      let inStep (r : Residual) := (r.origin.source.text.splitOn meas).length > 1
      unless !gs.isEmpty && report.residuals.all inStep do
        throwError "{B}: the wrong loop was not rejected by the walk of its step: {line report}"
  trivial

end

/-! ## A body that is a member of a recursive group

A function that calls itself in its loop is one recursive group with the loop's body
(`partial_fixpoint`), which ordinary inlining leaves. The step of the registered loop opens the body once,
by its unfold equation; a call of the group in it takes a contract, here the recursion's own. -/

mutual
/-- `fn nest(n: usize) void { var i = n; while (i != 0) : (i -= 1) nest(n - 1); }` -/
def nest (n : Nat) : MemM Unit := do
  let _ ← (Zig.loop (nest.loop n) fun b => b).run n
  pure ()
partial_fixpoint

def nest.loop (n : Nat) : MM Nat Bool := do
  let i ← get
  if i == 0 then pure false else do
    let _ ← callM (nest (n - 1))
    set (i - 1)
    pure true
partial_fixpoint
end

@[fsym_inv] def nest.loop.inv (n : Nat) (i : Nat) : FAssn := ⟪i ≤ n⟫ ⋆ FAssn.emp
@[fsym_inv] def nest.loop.meas (i : Nat) : Nat := i
@[fsym_inv] def nest.loop.post (r : Bool × Nat) : FAssn := ⟪r = (false, 0)⟫ ⋆ FAssn.emp

theorem nest_total (n : Nat) : FTotalTriple FAssn.emp (nest n) (fun _ => FAssn.emp) := by
  refine FTotalTriple.rec_group nest (fun _ => FAssn.emp) (fun _ _ => FAssn.emp) id ?_ n
  intro a smaller
  fsym

mutual
/-- Concurrently, with an atom of the state: with `d` the loop ends in a call of the function without it. -/
def spin {Tgt : Type} (p : Ptr) (d : Bool) : ConcM Tgt Nat := do
  let r ← (Zig.loop (spin.loop p d) fun b => b).run 3
  pure r.2
partial_fixpoint

def spin.loop {Tgt : Type} (p : Ptr) (d : Bool) : CM Tgt Nat Bool := do
  callMC Zig.tick
  let i ← get
  if i == 0 then do
    if d then do
      let m ← callC (spin p false)
      set m
      pure false
    else pure false
  else do
    set (i - 1)
    pure true
partial_fixpoint
end

set_option linter.unusedVariables false in
@[fsym_inv] def spin.loop.inv (Tgt : Type) (p : Ptr) (d : Bool) (v : BitVec 64) (i : Nat) : FAssn :=
  plain ⋆ up (pts p 8 v)

@[fsym_inv] def spin.loop.post (p : Ptr) (v : BitVec 64) (r : Bool × Nat) : FAssn :=
  ⟪r = (false, 0)⟫ ⋆ (plain ⋆ up (pts p 8 v))

theorem spin_ct {Tgt : Type} (p : Ptr) (d : Bool) (v : BitVec 64)
    (h : CTriple (Tgt := Tgt) (plain ⋆ up (pts p 8 v)) (spin p false) fun r => ⟪r = 0⟫ ⋆ (plain ⋆ up (pts p 8 v))) :
    CTriple (Tgt := Tgt) (plain ⋆ up (pts p 8 v)) (spin p d) fun r => ⟪r = 0⟫ ⋆ (plain ⋆ up (pts p 8 v)) := by
  unfold spin
  fsym [h]

section
open Lean Meta Elab Tactic Zig.Auto.Report
set_option hygiene false

set_option linter.unusedVariables false in
/-- **Without a contract the call of the group stops the walk**, also the call of the function whose loop
this is: the body is opened at the step only, never at a call. -/
example {Tgt : Type} (p : Ptr) (v : BitVec 64) : True := by
  run_tac withMainContext do
    let ty ← elabTerm (← `(CTriple (Tgt := Tgt) (plain ⋆ up (pts p 8 v))
      ((Zig.loop (spin.loop p true) fun b => b).run 3) (fun r => ⟪r.2 = 0⟫ ⋆ (plain ⋆ up (pts p 8 v))))) none
    Term.synthesizeSyntheticMVarsNoPostponing
    let g ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars ty)
    let (gs, report) ← runReport g.mvarId!
    unless !gs.isEmpty && report.residuals.any (·.origin.reason == "no_rule") do
      throwError "the call without a contract was not reported: {line report}"
    unless ← gs.anyM fun g => return ((← g.getType).find? (·.isConstOf ``spin)).isSome do
      throwError "no residual at the call: {gs}"
  trivial
end

set_option linter.unusedVariables false in
/-- A wrong exit of the opened body is rejected. -/
example {Tgt : Type} (p : Ptr) (v : BitVec 64) : True := by
  fail_if_success
    have : CTriple (Tgt := Tgt) (plain ⋆ up (pts p 8 v)) (spin p false) fun r =>
        ⟪r = 1⟫ ⋆ (plain ⋆ up (pts p 8 v)) := by
      unfold spin
      fsym
      done
  trivial

end SepAuto.LoopInv
