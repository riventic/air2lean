import ZigLean

/-!
# Code shapes shared by the Sync clients

Two pieces of generated code that more than one client of `examples/sync` has, as code
structures (the pattern of `Proofs/Handoff/IoCode.lean`): a program's functions with their
unfolding equations over a normal form, its locals and exits as fields, and the generated matches
on its exits as continuations with their equations at the exits the code takes, so `fsym` walks
the shape from the field equations alone. They name no translation and no protocol; a client's
code structure (`Proofs/SemCounter/IoCode.lean`, `Proofs/RwRead/IoCode.lean`) has them as fields
and its walks prove them against its protocol.

- `CountWorker acq rel lo no`: a worker that adds 1 two times to the counter at `p + no`, each
  time between `acq` and `rel` of the sync object at `p + lo` (`semWork` with an `Io.Semaphore`'s
  `waitUncancelable`/`post`, `writer` with an `Io.RwLock`'s `lockUncancelable`/`unlock`).
- `MainFrame`: a `main`'s locals with its block's pointer, its exits and the match on its exit.
-/

namespace Zig
namespace Client

variable {Tgt σ E : Type}

namespace CountWorker

/-- One run of the worker's loop in normal form: the loop-entry tick, the count `get1`; below 2,
`acq` at `p + lo`, the increment of the counter at `p + no`, `rel` at `p + lo`, the count's
increment (`set1`) and a repeat; else the loop's end (`stop`). The `io` of each call is read from
the block. -/
def bodyOf (acq rel : Ptr → Io → ConcM Tgt Unit) (lo no : Int) (get1 : σ → BitVec 64)
    (set1 : σ → BitVec 64 → σ) (rep stop : E) (p : Ptr) : CM Tgt σ E := do
  callMC tick
  let s ← get
  if Zig.lt false (get1 s) (2 : BitVec 64) then do
    let pl ← callMC (ptrProject p (·.add lo))
    let io ← Zig.load Io 8 p
    let _ ← callC (acq pl io)
    let pn ← callMC (ptrProject p (·.add no))
    let v ← Zig.load (BitVec 32) 4 pn
    let w ← Zig.add false v (1 : BitVec 32)
    Zig.store (α := BitVec 32) 4 pn w
    let pl ← callMC (ptrProject p (·.add lo))
    let io ← Zig.load Io 8 p
    let _ ← callC (rel pl io)
    let j ← Zig.add false (get1 s) (1 : BitVec 64) (safe := false)
    modify (fun s => set1 s j)
    pure rep
  else pure stop

/-- The worker in normal form: the count 0, the loop, then `k`, the generated match after the
loop; `fin` is the match on the function's exit. -/
def workOf [Inhabited σ] (set1 : σ → BitVec 64 → σ) (body : Ptr → CM Tgt σ E)
    (again : E → Bool) (k : E → CM Tgt σ E) (fin : E → ConcM Tgt Unit) (p : Ptr) :
    ConcM Tgt Unit := do
  let e ← StateT.run' (do
      modify (fun s => set1 s (0 : BitVec 64))
      let y ← loop (body p) again
      k y) default
  fin e

end CountWorker

/-- The worker's code in a program's generated code (module doc): `acq` and `rel` are the calls
of the sync object at `p + lo`, the counter is at `p + no`. -/
structure CountWorker (Tgt : Type) (acq rel : Ptr → Io → ConcM Tgt Unit) (lo no : Int) where
  /-- The locals with the count, and their accessors. -/
  σ : Type
  [inh : Inhabited σ]
  get1 : σ → BitVec 64
  set1 : σ → BitVec 64 → σ
  get_set : ∀ s v, get1 (set1 s v) = v := by intros; rfl
  /-- The exits: the return, the loop's end, its repeat. -/
  E : Type
  ret : E
  stop : E
  rep : E
  again : E → Bool
  again_rep : again rep = true := by rfl
  again_stop : again stop = false := by rfl
  /-- The loop's body. -/
  body : Ptr → CM Tgt σ E
  body_eq : ∀ p, body p = CountWorker.bodyOf acq rel lo no get1 set1 rep stop p
  /-- The generated match after the loop: at the loop's end, the return. -/
  k : E → CM Tgt σ E
  k_stop : k stop = pure ret := by rfl
  /-- The generated match on the function's exit. -/
  fin : E → ConcM Tgt Unit
  fin_ret : fin ret = pure () := by rfl
  /-- The worker. -/
  work : Ptr → ConcM Tgt Unit
  work_eq : ∀ p, work p = CountWorker.workOf set1 body again k fin p

attribute [instance] CountWorker.inh

/-- A `main`'s frame in a program's generated code: its locals (`init` holds the pointer of its
block, `bOf` reads it), its exits (`ret`: the return) and the generated match on its exit. -/
structure MainFrame (Tgt : Type) where
  σ : Type
  init : Ptr → σ
  bOf : σ → Ptr
  b_init : ∀ p, bOf (init p) = p := by intros; rfl
  E : Type
  ret : Except ErrName (BitVec 32) → E
  fin : E → ConcM Tgt (Except ErrName (BitVec 32))
  fin_ret : ∀ v, fin (ret v) = pure v := by intros; rfl

end Client
end Zig
