import ZigLean.Sep.Fsym.Auto

/-!
# `fsym` on concurrent programs (`CTriple`, `docs/proof-automation.md`)

Programs written by hand in the shape the translator generates for a concurrent function (the
body monad `CM`, run from its locals): an atomic load and a `cmpxchg` (oracle picks, the
sequential atomic rules), an indirect call through a table of candidates (folded into
`callIndirect`, executed by a `CTriple` rule for the table call or by the arm the facts select;
for an open function type the last arm is the environment's call, `Table.callOr`), and a loop read with its invariant (`CTriple.loop`).
-/

namespace SepAuto.Conc

open Zig Zig.FAssn Zig.Auto

variable {Tgt : Type}

/-- Publish `q` in the hint word at `w` if it holds `none`: load, then `cmpxchg`. -/
def publish (w q : Ptr) : ConcM Tgt (Option Ptr) :=
  (do
    let v ← atomicLoadUnorderedEncC (Option Ptr) 8 w
    if v.isNone then
      let _ ← cmpxchgPtrC (α := Option Ptr) .relaxed .relaxed 8 w v (some q)
      pure (some q)
    else pure v : CM Tgt Unit (Option Ptr)).run' ()

theorem publish_spec (w q : Ptr) :
    CTriple (Tgt := Tgt) (aptsE w (none : Option Ptr)) (publish w q)
      (fun r => ⟪r = some q⟫ ⋆ aptsE w (some q)) := by
  unfold publish
  fsym

/-- Publish `q` with a weak `cmpxchg`: a success, or a spurious failure that reads `none`. -/
def publishWeak (w q : Ptr) : ConcM Tgt (Option (Option Ptr)) :=
  (cmpxchgWeakPtrC (α := Option Ptr) .relaxed .relaxed 8 w none (some q) : CM Tgt Unit _).run' ()

/-- Both choices of the oracle (`CTriple.weakCasPtr_bind`: the pick and the op together, the
spurious failure from `Mem.MsgCov` at the pick's resumption): a bind rule of the pick step, whose
premises (one per outcome) the walk goes on with. -/
theorem publishWeak_spec (w q : Ptr) :
    CTriple (Tgt := Tgt) (aptsE w (none : Option Ptr)) (publishWeak w q)
      (fun r => match r with
        | none => aptsE w (some q)
        | some x => ⟪x = none⟫ ⋆ aptsE w (none : Option Ptr)) := by
  unfold publishWeak
  fsym

/-- The same with a frame: the bind rule's frame takes the rest of the state. -/
theorem publishWeak_frame (w q : Ptr) (u : BitVec 64) :
    CTriple (Tgt := Tgt) (aptsE w (none : Option Ptr) ⋆ apts (w.add 8) u) (publishWeak w q)
      (fun r => match r with
        | none => aptsE w (some q) ⋆ apts (w.add 8) u
        | some x => ⟪x = none⟫ ⋆ aptsE w (none : Option Ptr) ⋆ apts (w.add 8) u) := by
  unfold publishWeak
  fsym

/-- Two candidates of one function type. -/
def inc (x : BitVec 64) : ConcM Tgt (BitVec 64) := pure (x + 1)
def dbl (x : BitVec 64) : ConcM Tgt (BitVec 64) := pure (x + x)

/-- The program's table for that type. -/
def tbl : Table Tgt (BitVec 64) (BitVec 64) := [(⟨some 1, 0⟩, inc), (⟨some 2, 0⟩, dbl)]

/-- A call through the function pointer `f`, as generated: one arm per candidate. -/
def callVia (f : Ptr) (x : BitVec 64) : ConcM Tgt (BitVec 64) :=
  (do
    let r ← (if f == (⟨some 1, 0⟩ : Ptr) then callC (inc x)
      else if f == (⟨some 2, 0⟩ : Ptr) then callC (dbl x) else throw .illegal)
    pure (r + 0) : CM Tgt Unit (BitVec 64)).run' ()

/-- By a specification of the table call (any pointer the table serves): `CTriple.tableCall`'s
reading, as a `CTriple` rule. -/
theorem callVia_rule (f : Ptr) (x : BitVec 64) (R : FAssn)
    (h : ∀ y, CTriple (Tgt := Tgt) R (tbl.call f y) (fun _ => R)) :
    CTriple (Tgt := Tgt) R (callVia f x) (fun _ => R) := by
  unfold callVia
  fsym [h]

/-- By the arm that the facts select. -/
theorem callVia_arm (x : BitVec 64) (R : FAssn) :
    CTriple (Tgt := Tgt) R (callVia ⟨some 2, 0⟩ x) (fun r => ⟪r = x + x⟫ ⋆ R) := by
  unfold callVia dbl
  fsym

/-- A call through `f` of an open function type (`docs/interfaces.md`), as generated: the
program's arms, then the environment `e` for any other pointer. -/
def callOpen (e : EnvFn Tgt (BitVec 64) (BitVec 64)) (f : Ptr) (x : BitVec 64) :
    ConcM Tgt (BitVec 64) :=
  (do
    let r ← (if f == (⟨some 1, 0⟩ : Ptr) then callC (inc x)
      else if f == (⟨some 2, 0⟩ : Ptr) then callC (dbl x) else callC (extCall (e f x)))
    pure (r + 0) : CM Tgt Unit (BitVec 64)).run' ()

/-- By a specification of the call with the environment (`Table.callOr`), whichever arm runs. -/
theorem callOpen_rule (e : EnvFn Tgt (BitVec 64) (BitVec 64)) (f : Ptr) (x : BitVec 64)
    (R : FAssn) (h : ∀ y, CTriple (Tgt := Tgt) R (tbl.callOr e f y) (fun _ => R)) :
    CTriple (Tgt := Tgt) R (callOpen e f x) (fun _ => R) := by
  unfold callOpen
  fsym [h]

/-- A pointer of the program runs its arm, whatever the environment. -/
theorem callOpen_arm (e : EnvFn Tgt (BitVec 64) (BitVec 64)) (x : BitVec 64) (R : FAssn) :
    CTriple (Tgt := Tgt) R (callOpen e ⟨some 2, 0⟩ x) (fun r => ⟪r = x + x⟫ ⋆ R) := by
  unfold callOpen dbl
  fsym

/-- Any other pointer runs the environment, by its contract. -/
theorem callOpen_env (e : EnvFn Tgt (BitVec 64) (BitVec 64)) (f : Ptr) (x : BitVec 64)
    (R : FAssn) (h1 : f ≠ ⟨some 1, 0⟩) (h2 : f ≠ ⟨some 2, 0⟩)
    (he : ∀ y, CTriple (Tgt := Tgt) R (extCall (e f y)) (fun _ => R)) :
    CTriple (Tgt := Tgt) R (callOpen e f x) (fun _ => R) := by
  unfold callOpen
  fsym [he]

/-- A table whose first function is a step on shared state (a registry model). -/
def tblShared : Table Tgt (BitVec 64) (BitVec 64) :=
  [(⟨some 1, 0⟩, fun x => ConcM.shared (pure (x + 1))), (⟨some 2, 0⟩, dbl)]

/-- The call through that table as the translator emits it: the first arm stops before its step. -/
def callShared (e : EnvFn Tgt (BitVec 64) (BitVec 64)) (f : Ptr) (x : BitVec 64) :
    ConcM Tgt (BitVec 64) :=
  (do
    let r ← (if f == (⟨some 1, 0⟩ : Ptr) then callSharedC (pure (x + 1))
      else if f == (⟨some 2, 0⟩ : Ptr) then callC (dbl x) else callC (extCall (e f x)))
    pure (r + 0) : CM Tgt Unit (BitVec 64)).run' ()

/-- An arm of two commands (the stop, the step) and the others have one common continuation, so the
call is one command that a specification of the table call covers. -/
theorem callShared_rule (e : EnvFn Tgt (BitVec 64) (BitVec 64)) (f : Ptr) (x : BitVec 64)
    (R : FAssn) (h : ∀ y, CTriple (Tgt := Tgt) R (tblShared.callOr e f y) (fun _ => R)) :
    CTriple (Tgt := Tgt) R (callShared e f x) (fun _ => R) := by
  unfold callShared
  fsym [h]

/-- The arm with the stop, when the facts select it. -/
theorem callShared_arm (e : EnvFn Tgt (BitVec 64) (BitVec 64)) (x : BitVec 64) (R : FAssn) :
    CTriple (Tgt := Tgt) R (callShared e ⟨some 1, 0⟩ x) (fun r => ⟪r = x + 1⟫ ⋆ R) := by
  unfold callShared
  fsym

/-- An environment's function of three arguments as the generated `Ext.call<i>` is one: its
`EnvFn` reads the call's argument tuple by projections (as `drainEnv` of `std.Io.Writer`). -/
def tupleEnv (k : Ptr → Ptr → BitVec 64 → BitVec 64 → ConcM Tgt (BitVec 64)) :
    EnvFn Tgt (Ptr × BitVec 64 × BitVec 64) (BitVec 64) :=
  fun f a => k f a.1 a.2.1 a.2.2

/-- A call of the environment with the arguments `w`, `n`, `1` written out, as generated. -/
def callTuple (k : Ptr → Ptr → BitVec 64 → BitVec 64 → ConcM Tgt (BitVec 64)) (f w : Ptr)
    (n : BitVec 64) : ConcM Tgt (BitVec 64) :=
  (do
    let r ← callC (extCall (k f w n 1))
    pure r : CM Tgt Unit (BitVec 64)).run' ()

/-- **A contract about the argument tuple** (an interface's `FnSpec`, `∀ a, CTriple (P a) (g a)
(Q a)`): its tuple `a` is the call's arguments, component by component (`etaTupleArgs`). -/
theorem callTuple_spec (k : Ptr → Ptr → BitVec 64 → BitVec 64 → ConcM Tgt (BitVec 64))
    (f w : Ptr) (n v : BitVec 64)
    (h : ∀ (v : BitVec 64) (a : Ptr × BitVec 64 × BitVec 64), CTriple (Tgt := Tgt)
      (up (pts a.1 8 v)) (extCall (tupleEnv k f a)) (fun r => ⟪r = v + a.2.1⟫ ⋆ up (pts a.1 8 v))) :
    CTriple (Tgt := Tgt) (up (pts w 8 v)) (callTuple k f w n)
      (fun r => ⟪r = v + n⟫ ⋆ up (pts w 8 v)) := by
  unfold callTuple
  fsym [h]

set_option linter.unusedVariables false in
/-- Rejected: the contract's result is `v + n`, not `v + n + 1`. -/
example (k : Ptr → Ptr → BitVec 64 → BitVec 64 → ConcM Tgt (BitVec 64)) (f w : Ptr)
    (n v : BitVec 64)
    (h : ∀ (v : BitVec 64) (a : Ptr × BitVec 64 × BitVec 64), CTriple (Tgt := Tgt)
      (up (pts a.1 8 v)) (extCall (tupleEnv k f a)) (fun r => ⟪r = v + a.2.1⟫ ⋆ up (pts a.1 8 v))) :
    True := by
  fail_if_success
    have : CTriple (Tgt := Tgt) (up (pts w 8 v)) (callTuple k f w n)
        (fun r => ⟪r = v + n + 1⟫ ⋆ up (pts w 8 v)) := by
      unfold callTuple
      fsym [h]
  trivial

/-- Count a word down to zero: `while (n != 0) n -= 1`, as a generated loop over its locals. -/
def body (_ : Unit) : CM Tgt (BitVec 64) Bool := do
  let n ← get
  if n == 0 then pure false
  else
    let n' ← callRC (Zig.sub false n 1)
    set n'
    pure true

/-- The loop body keeps the invariant `R` (the loop rule `CTriple.loop`). -/
theorem body_spec (R : FAssn) :
    ∀ s : BitVec 64, CTriple (Tgt := Tgt) R ((body ()).run s)
      (fun r => if (fun b : Bool => b) r.1 then R else R) := by
  unfold body
  fsym

/-- The loop, by its invariant. -/
theorem loop_spec (R : FAssn) (s : BitVec 64) :
    CTriple (Tgt := Tgt) R ((Zig.loop (body ()) (fun b : Bool => b)).run s) (fun _ => R) :=
  CTriple.loop (fun _ => R) (fun _ => R) (body_spec R) s

/-- A loop's exits, one with a value (`.br77 N` of arena `reset`). -/
inductive Exit where
  | rep
  | brk
  | brv (n : Nat)

def again : Exit → Bool
  | .rep => true
  | _ => false

def xbody : CM Tgt Nat Exit := do
  let s ← get
  if s == 0 then pure .brk else pure (.brv s)

def xrun (n : Nat) : ConcM Tgt Nat :=
  (do
    match ← ((do Zig.loop xbody again) : CM Tgt Nat Exit) with
    | .brk => pure 0
    | .brv k => pure k
    | .rep => throw .panic : CM Tgt Nat Nat).run' n

/-- **A `match` on a loop's exit** (ledger #56): the loop rule's post names the exit by an equation
of the result, `StateT.run (match e with …) s'` is split on `e`. -/
theorem exit_match (n : Nat) (X : FAssn)
    (hl : ∀ k, CTriple (Tgt := Tgt) X ((Zig.loop xbody again).run k)
      (fun r => FAssn.ex fun e => FAssn.ex fun s' => ⟪r = (e, s')⟫ ⋆
        match e with
        | .rep => ⟪False⟫
        | _ => X)) :
    CTriple (Tgt := Tgt) X (xrun n) (fun _ => X) := by
  unfold xrun
  fsym [hl]

/-- A concurrent body's slicing (`s[start..][0..len]`): the sequential bounds check. -/
def chk (srcLen start len : BitVec 64) : ConcM Tgt Unit :=
  (do
    StateT.lift (ConcM.liftMem (checkSliceEnd srcLen start len 0) : ConcM Tgt Unit)
    pure () : CM Tgt Unit Unit).run' ()

/-- **A sequential check in a concurrent body** (`ConcM.liftMem (checkSliceEnd …)`, lists'
`ensureTotalCapacity`): its rule by `ofSeq` with the locality of its unfolded definition. -/
theorem chk_spec {T : Type} [Enc T] {q : Ptr} {a : Nat} {v : T} (srcLen start len : BitVec 64)
    (h : start.toNat + len.toNat ≤ srcLen.toNat) :
    CTriple (Tgt := Tgt) (up (pts q a v)) (chk srcLen start len) (fun _ => up (pts q a v)) := by
  unfold chk
  fsym

/-! ## A deadline (`ConcM.deadline`, `Core/Deadline.lean`): the total statement of a call -/

/-- The load's pick and the `cmpxchg`'s: two stops. -/
theorem publish_total (w q : Ptr) :
    CTriple (Tgt := Tgt) (aptsE w (none : Option Ptr)) ((publish w q).deadline 2)
      (fun r => ⟪r = some q⟫ ⋆ aptsE w (some q)) := by
  unfold publish
  fsym

set_option linter.unusedVariables false in
/-- Rejected: one stop is not enough. -/
example (w q : Ptr) : True := by
  fail_if_success
    have : CTriple (Tgt := Tgt) (aptsE w (none : Option Ptr)) ((publish w q).deadline 1)
        (fun r => ⟪r = some q⟫ ⋆ aptsE w (some q)) := by
      unfold publish
      fsym
  trivial

/-- Two calls of one callee. -/
def twice (k : ConcM Tgt Unit) : ConcM Tgt Unit :=
  (do callC k; callC k : CM Tgt Unit Unit).run' ()

/-- A callee's contract takes its own deadline of the caller's. -/
theorem twice_total (k : ConcM Tgt Unit) (w : Ptr) (u : BitVec 64)
    (h : CTriple (apts w u) (k.deadline 2) (fun _ => apts w u)) :
    CTriple (apts w u) ((twice k).deadline 4) (fun _ => apts w u) := by
  unfold twice
  fsym [h]

/-- Any deadline of the callee, read off a sum: two calls take `2 * d` of `3 * d + e`. -/
theorem twice_total_any (k : ConcM Tgt Unit) (w : Ptr) (u : BitVec 64) (d e : Nat)
    (h : CTriple (apts w u) (k.deadline d) (fun _ => apts w u)) :
    CTriple (apts w u) ((twice k).deadline (3 * d + e)) (fun _ => apts w u) := by
  unfold twice
  fsym [h]

set_option linter.unusedVariables false in
/-- Rejected: the deadline pays for one call. -/
example (k : ConcM Tgt Unit) (w : Ptr) (u : BitVec 64) (d : Nat)
    (h : CTriple (apts w u) (k.deadline d) (fun _ => apts w u)) : True := by
  fail_if_success
    have : CTriple (apts w u) ((twice k).deadline (d + 1)) (fun _ => apts w u) := by
      unfold twice
      fsym [h]
  trivial

set_option linter.unusedVariables false in
/-- Rejected: a callee's partial contract does not say that it returns. -/
example (k : ConcM Tgt Unit) (w : Ptr) (u : BitVec 64)
    (h : CTriple (apts w u) k (fun _ => apts w u)) : True := by
  fail_if_success
    have : CTriple (apts w u) ((twice k).deadline 4) (fun _ => apts w u) := by
      unfold twice
      fsym [h]
  trivial

/-! ### Loops -/

structure Left where
  n : BitVec 64

/-- A body that calls `k` once per run, `n` times. -/
def drain (k : ConcM Empty Unit) : CM Empty Left Bool := do
  let n := (← get).n
  if n == 0 then pure false
  else
    callC k
    let n' ← callRC (Zig.sub false n 1)
    set (Left.mk n')
    pure true

@[fsym_inv] def drain.inv (_k : ConcM Empty Unit) (w : Ptr) (u : BitVec 64) (_s : Left) : FAssn :=
  apts w u

@[fsym_inv] def drain.meas (_k : ConcM Empty Unit) (s : Left) : Nat := s.n.toNat

def drainAll (k : ConcM Empty Unit) (n : BitVec 64) : ConcM Empty Unit :=
  (do let _ ← Zig.loop (drain k) (fun b => b) : CM Empty Left Unit).run' ⟨n⟩

/-- **A loop takes the stops of one run of its body, found by the walk, for each run.** -/
theorem drainAll_total (k : ConcM Empty Unit) (w : Ptr) (u n : BitVec 64) (d : Nat)
    (h : CTriple (apts w u) (k.deadline d) (fun _ => apts w u)) :
    CTriple (apts w u) ((drainAll k n).deadline (d * (n.toNat + 1))) (fun _ => apts w u) := by
  unfold drainAll
  fsym [h]

/-- The deadline pays by a fact about the measure. -/
theorem drainAll_total_le (k : ConcM Empty Unit) (w : Ptr) (u n : BitVec 64) (hn : n.toNat ≤ 3)
    (h : CTriple (apts w u) (k.deadline 2) (fun _ => apts w u)) :
    CTriple (apts w u) ((drainAll k n).deadline 8) (fun _ => apts w u) := by
  unfold drainAll
  fsym [h]

set_option linter.unusedVariables false in
/-- Rejected: `n` runs of the body are not paid for all of them. -/
example (k : ConcM Empty Unit) (w : Ptr) (u n : BitVec 64) (d : Nat)
    (h : CTriple (apts w u) (k.deadline d) (fun _ => apts w u)) : True := by
  fail_if_success
    have : CTriple (apts w u) ((drainAll k n).deadline n.toNat) (fun _ => apts w u) := by
      unfold drainAll
      fsym [h]
  trivial

/-- A body with a loop, two paths and calls after the loop. -/
def rounds (k : ConcM Empty Unit) : CM Empty Left Bool := do
  let n := (← get).n
  if n == 0 then pure false
  else
    callC (drainAll k 3)
    if n == 1 then callC k
    let n' ← callRC (Zig.sub false n 1)
    set (Left.mk n')
    pure true

@[fsym_inv] def rounds.inv (_k : ConcM Empty Unit) (w : Ptr) (u : BitVec 64) (_s : Left) : FAssn :=
  apts w u

@[fsym_inv] def rounds.meas (_k : ConcM Empty Unit) (s : Left) : Nat := s.n.toNat

def roundsAll (k : ConcM Empty Unit) (n : BitVec 64) : ConcM Empty Unit :=
  (do let _ ← Zig.loop (rounds k) (fun b => b) : CM Empty Left Unit).run' ⟨n⟩

/-- Nested loops: the inner one takes `4 * d`, the path after it `d`. -/
theorem roundsAll_total (k : ConcM Empty Unit) (w : Ptr) (u n : BitVec 64) (d : Nat)
    (h : CTriple (apts w u) (k.deadline d) (fun _ => apts w u)) :
    CTriple (apts w u) ((roundsAll k n).deadline (5 * d * (n.toNat + 1))) (fun _ => apts w u) := by
  unfold roundsAll
  fsym [h, drainAll_total k w u 3 d h]

/-- `drain`'s body once more, with a ghost measure. -/
def drainG (k : ConcM Empty Unit) : CM Empty Left Bool := drain k

@[fsym_inv] def drainG.inv (_k : ConcM Empty Unit) (w : Ptr) (u : BitVec 64) (s : Left) (n : Nat) : FAssn :=
  ⟪n = s.n.toNat⟫ ⋆ apts w u

@[fsym_inv] def drainG.post (_k : ConcM Empty Unit) (w : Ptr) (u : BitVec 64) (_r : Bool × Left) : FAssn :=
  apts w u

/-- **A ghost measure** (`CTriple.deadline_loop`): its value at the entry is in the loop's deadline. -/
theorem drainG_total (k : ConcM Empty Unit) (w : Ptr) (u n : BitVec 64) (d : Nat)
    (h : CTriple (apts w u) (k.deadline d) (fun _ => apts w u)) :
    CTriple (apts w u) (((do let _ ← Zig.loop (drainG k) (fun b => b) : CM Empty Left Unit).run' ⟨n⟩).deadline
      (d * (n.toNat + 1))) (fun _ => apts w u) := by
  fsym [h]

/-- A body that calls `k n` in the run that finds `n`. -/
def countdown (k : Nat → ConcM Empty Unit) : CM Empty Left Bool := do
  let n := (← get).n
  if n == 0 then pure false
  else
    callC (k n.toNat)
    let n' ← callRC (Zig.sub false n 1)
    set (Left.mk n')
    pure true

@[fsym_inv] def countdown.inv (_k : Nat → ConcM Empty Unit) (w : Ptr) (u : BitVec 64) (_s : Left) : FAssn :=
  apts w u

@[fsym_inv] def countdown.meas (_k : Nat → ConcM Empty Unit) (s : Left) : Nat := s.n.toNat

set_option linter.unusedVariables false in
/-- Rejected: the stops of a run of the body depend on its locals, so no one number bounds each run. -/
example (k : Nat → ConcM Empty Unit) (w : Ptr) (u n : BitVec 64)
    (h : ∀ j, CTriple (apts w u) ((k j).deadline j) (fun _ => apts w u)) : True := by
  fail_if_success
    have : CTriple (apts w u) (((do let _ ← Zig.loop (countdown k) (fun b => b) : CM Empty Left Unit).run'
        ⟨n⟩).deadline (n.toNat * (n.toNat + 1))) (fun _ => apts w u) := by
      fsym [h]
  trivial

end SepAuto.Conc
