import Proofs.Shared.MutexCounter.Protocol
import ZigLean.Sep.Fsym.AutoWP

/-!
# Counted loops over the protocol of `mutexCounter` (P09, docs/invariant-synthesis.md)

A code structure (`Counts`) whose loops add 1 to a counter under a mutex (`Proofs/Shared/MutexCounter/`), in place of a
translation. Each iteration moves the thread's place, and a local says where it is: `Proof.lean` walks `run` (one local) and
`runPair` (two locals that count together). The other loops are outside the family (`Air2Lean/InvGenProtocol.lean`); the
record of `Counts/Inv.lean` says why each one is.
-/

namespace Counts

open Zig Zig.Conc Zig.Conc.Proto Zig.MutexCounter

section Forms

variable {Tgt σ E : Type}

/-- The counter's increment under the mutex. -/
def addOf (lock unlock : Ptr → Io → ConcM Tgt Unit) (p : Ptr) : CM Tgt σ Unit := do
  callC (lock p ⟨⟩)
  let q ← callMC (ptrProject p (·.add 4))
  let n ← Zig.load (BitVec 32) 4 q
  let n' ← Zig.add false n (1 : BitVec 32)
  Zig.store (α := BitVec 32) 4 q n'
  callC (unlock p ⟨⟩)

/-- Below 2, an increment of the counter; then the local `i` is `d` more. -/
def countOf (lock unlock : Ptr → Io → ConcM Tgt Unit) (i : σ → BitVec 64) (setI : σ → BitVec 64 → σ) (d : BitVec 64)
    (rep stop : E) (p : Ptr) : CM Tgt σ E := do
  callMC tick
  let s ← get
  if Zig.lt false (i s) (2 : BitVec 64) then do
    addOf lock unlock p
    let i' ← Zig.add false (i s) d (safe := false)
    modify (fun s => setI s i')
    pure rep
  else pure stop

/-- As `countOf` with two locals, which are both 1 more after the increment; the test reads `i`, and the sum of `j` is one
that must not overflow. -/
def pairOf (lock unlock : Ptr → Io → ConcM Tgt Unit) (i : σ → BitVec 64) (setI : σ → BitVec 64 → σ)
    (j : σ → BitVec 32) (setJ : σ → BitVec 32 → σ) (rep stop : E) (p : Ptr) : CM Tgt σ E := do
  callMC tick
  let s ← get
  if Zig.lt false (i s) (2 : BitVec 64) then do
    addOf lock unlock p
    let j' ← Zig.add false (j (← get)) (1 : BitVec 32)
    modify (fun s => setJ s j')
    let i' ← Zig.add false (i s) (1 : BitVec 64) (safe := false)
    modify (fun s => setI s i')
    pure rep
  else pure stop

/-- An increment of the counter for each iteration, which no local counts. -/
def looseOf (lock unlock : Ptr → Io → ConcM Tgt Unit) (i : σ → BitVec 64) (rep stop : E) (p : Ptr) : CM Tgt σ E := do
  callMC tick
  let s ← get
  if Zig.lt false (i s) (2 : BitVec 64) then do
    addOf lock unlock p
    pure rep
  else pure stop

/-- A loop after the start `init` of the locals. -/
def runOf [Inhabited σ] (init : CM Tgt σ Unit) (body : Ptr → CM Tgt σ E) (again : E → Bool) (p : Ptr) : ConcM Tgt Unit :=
  StateT.run' (do
    init
    let _ ← loop (body p) again) default

end Forms

/-- The programs. -/
structure Counts (Tgt : Type) where
  M : MutexImpl Tgt
  c_ok : M.c = 1 ∨ M.c = 2 ∨ M.c = 3
  σ : Type
  [inh : Inhabited σ]
  i : σ → BitVec 64
  setI : σ → BitVec 64 → σ
  i_setI : ∀ s v, i (setI s v) = v
  j : σ → BitVec 32
  setJ : σ → BitVec 32 → σ
  j_setJ : ∀ s v, j (setJ s v) = v
  j_setI : ∀ s v, j (setI s v) = j s
  i_setJ : ∀ s v, i (setJ s v) = i s
  E : Type
  rep : E
  stop : E
  again : E → Bool
  again_rep : again rep = true
  again_stop : again stop = false
  count : Ptr → CM Tgt σ E
  count_eq : ∀ p, count p = countOf M.lock M.unlock i setI 1 rep stop p
  run : Ptr → ConcM Tgt Unit
  run_eq : ∀ p, run p = runOf (modify (setI · 0)) count again p
  pair : Ptr → CM Tgt σ E
  pair_eq : ∀ p, pair p = pairOf M.lock M.unlock i setI j setJ rep stop p
  runPair : Ptr → ConcM Tgt Unit
  runPair_eq : ∀ p, runPair p = runOf (do modify (setI · 0); modify (setJ · 0)) pair again p
  -- the local grows by another number than the place
  skip : Ptr → CM Tgt σ E
  skip_eq : ∀ p, skip p = countOf M.lock M.unlock i setI 2 rep stop p
  runSkip : Ptr → ConcM Tgt Unit
  runSkip_eq : ∀ p, runSkip p = runOf (modify (setI · 0)) skip again p
  -- no local counts
  loose : Ptr → CM Tgt σ E
  loose_eq : ∀ p, loose p = looseOf M.lock M.unlock i rep stop p
  runLoose : Ptr → ConcM Tgt Unit
  runLoose_eq : ∀ p, runLoose p = runOf (modify (setI · 0)) loose again p
  -- the local starts at an argument
  sinceArg : Ptr → CM Tgt σ E
  sinceArg_eq : ∀ p, sinceArg p = countOf M.lock M.unlock i setI 1 rep stop p
  runSinceArg : BitVec 64 → Ptr → ConcM Tgt Unit
  runSinceArg_eq : ∀ n p, runSinceArg n p = runOf (modify (setI · n)) sinceArg again p
  -- the local does not start at the thread's place
  ahead : Ptr → CM Tgt σ E
  ahead_eq : ∀ p, ahead p = countOf M.lock M.unlock i setI 1 rep stop p
  runAhead : Ptr → ConcM Tgt Unit
  runAhead_eq : ∀ p, runAhead p = runOf (do Zig.store (α := BitVec 64) 8 p 0; modify (setI · 1)) ahead again p

attribute [instance] Counts.inh

/-- A statement for the refusal of `Counts.ahead` alone, which nothing proves: a store over the mutex and the counter that
leaves the thread at the place of no increment. -/
def ResetStep (Lo : Layout) {Tgt : Type} (workOf : Tgt → Option Ptr) : Prop :=
  ∀ {p : Ptr} {v : BitVec 64} {t : ThreadId} {G : ThreadId → Gh} {m : Mem} {d : Nat} {ids : Array (BlockId × BlockId)}
    {rp : Res} {k : Nat}, (proto Lo workOf).inv (upd G t (gOut ids rp k)) m →
    (proto Lo workOf).WP t (ConcM.liftMem (store 8 p v)) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      (proto Lo workOf).inv (upd G' t (gOut ids rp 0)) m') G m d

end Counts
