import ZigLean.Sep.Full.AutoWP

/-!
# A counted loop of guarded increments, as generated code

The worker of `examples/sync`'s counter clients (`semWork` of `semaphoreCounter`, `writer` of
`rwLockRead` and `rwLockSnapshotPair`): a loop that two times enters a critical section
(`enter`), adds 1 to a counter `n` of the shared struct, and leaves the section (`leave`), with
the number of runs in the function's locals. These are the generated functions' normal forms
(`bodyOf`, `stepOf`, `workOf`), which a client's code structure states its code equations over
(`Proofs/SemCounter/Code.lean`, `Proofs/RwRead/Code.lean`); the sync object's offset `so` and the
counter's offset `no` in the struct, and the section's two operations, are parameters.

The generated matches on a block's exit (`kB` after the loop body's block, `kW` after the loop,
`fin` on the function's exit) are parameters too: a code structure has them as fields, with
their equations at the exits the code reaches, so `fsym` walks the normal forms with no case
split on a translation's exit type.
-/

namespace Zig
namespace Counted

open Conc

variable {Tgt σ E : Type}

/-- The loop body in normal form: the loop-entry tick and the run counter (`cnt` of the
locals); below 2, `enter` (the sync object at `p + so`), the increment of `n` (at `p + no`) and
`leave`, to the block's exit `mid`; else the loop's end (`stop`). `kB` is the generated match on
the block's exit. The `io` of each call is read from the struct. -/
def bodyOf (enter leave : Ptr → Io → ConcM Tgt Unit) (so no : Int) (cnt : σ → BitVec 64)
    (mid stop : E) (kB : BitVec 64 → E → CM Tgt σ E) (p : Ptr) : CM Tgt σ E := do
  callMC tick
  let s ← get
  let x ← ((do
    if Zig.lt false (cnt s) (2 : BitVec 64) then (do
      let po ← callMC (ptrProject p (·.add so))
      let io ← Zig.load Io 8 p
      let _ ← callC (enter po io)
      let pn ← callMC (ptrProject p (·.add no))
      let n ← Zig.load (BitVec 32) 4 pn
      let n' ← Zig.add false n (1 : BitVec 32)
      Zig.store (α := BitVec 32) 4 pn n'
      let po ← callMC (ptrProject p (·.add so))
      let io ← Zig.load Io 8 p
      let _ ← callC (leave po io)
      pure mid)
    else pure stop) : CM Tgt σ E)
  kB (cnt s) x

/-- The loop body's exit `mid` in normal form: the run counter's increment (`setCnt`) and the
loop's repeat. -/
def stepOf (setCnt : BitVec 64 → σ → σ) (rep : E) (i : BitVec 64) : CM Tgt σ E := do
  let j ← Zig.add false i (1 : BitVec 64) (safe := false)
  modify (setCnt j)
  pure rep

/-- The worker in normal form: the run counter starts at 0, the loop, then `kW`, the generated
match after the loop, and `fin`, the match on the function's exit. -/
def workOf [Inhabited σ] (setCnt : BitVec 64 → σ → σ) (body : Ptr → CM Tgt σ E)
    (again : E → Bool) (kW : E → CM Tgt σ E) (fin : E → ConcM Tgt Unit) (p : Ptr) :
    ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      modify (setCnt (0 : BitVec 64))
      let y ← loop (body p) again
      kW y) : CM Tgt σ E) default
  fin e

/-- The worker in a program's generated code: its locals (with the run counter), its exits (the
return, the block's exit of one run, the loop's end and its repeat), the generated matches with
their equations, and the code equations over the normal forms. -/
structure Code (Tgt : Type) (enter leave : Ptr → Io → ConcM Tgt Unit) (so no : Int) where
  σ : Type
  [inh : Inhabited σ]
  cnt : σ → BitVec 64
  setCnt : BitVec 64 → σ → σ
  cnt_set : ∀ v s, cnt (setCnt v s) = v := by intros; rfl
  E : Type
  ret : E
  mid : E
  stop : E
  rep : E
  again : E → Bool
  again_rep : again rep = true := by rfl
  again_stop : again stop = false := by rfl
  /-- The generated match on the loop body's block exit. -/
  kB : BitVec 64 → E → CM Tgt σ E
  kB_mid : ∀ i, kB i mid = stepOf setCnt rep i := by intros; rfl
  kB_stop : ∀ i, kB i stop = pure stop := by intros; rfl
  body : Ptr → CM Tgt σ E
  body_eq : ∀ p, body p = bodyOf enter leave so no cnt mid stop kB p
  /-- The generated match after the loop, and the one on the worker's exit. -/
  kW : E → CM Tgt σ E
  kW_stop : kW stop = pure ret := by rfl
  fin : E → ConcM Tgt Unit
  fin_ret : fin ret = pure () := by rfl
  work : Ptr → ConcM Tgt Unit
  work_eq : ∀ p, work p = workOf setCnt body again kW fin p

attribute [instance] Code.inh

end Counted
end Zig
