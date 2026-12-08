import ZigLean.Sep.Full.AutoWP

/-!
# A counter struct with a worker thread, as generated code

The shape of `examples/sync`'s counter clients (`semaphoreCounter`; `rwLockRead` and
`rwLockSnapshotPair`): `main` puts a struct on its stack (an `io`, a sync object at the offset
`so`, a counter `n` at the offset `no`), spawns a worker on it, and goes on with the client's own
code. The worker (`semWork`, `writer`) is a loop that two times enters a critical section
(`enter`), adds 1 to `n`, and leaves the section (`leave`), with the number of runs in the
function's locals. These are the generated functions' normal forms (`bodyOf`, `stepOf`,
`workOf`, `mainOf`) and the structures of a translation's names and code equations over them
(`Code`: the worker; `Main`: a `main`), which a client's code structure has as fields
(`Proofs/SemCounter/Code.lean`, `Proofs/RwRead/Code.lean`). The offsets, the struct's size, the
section's two operations and `main`'s code after the spawn are parameters.

The generated matches on a block's exit (`kB` after the loop body's block, `kW` after the loop,
`fin` on a function's exit) are fields with their equations at the exits the code reaches, so
`fsym` walks the normal forms with no case split on a translation's exit type.

`Code.work_wp` is the worker's walk for every protocol: two runs of the loop, given the client's
walk of one run of the body.
-/

namespace Zig
namespace Counted

open Conc

variable {Tgt σ E μ : Type}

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
def stepOf (setCnt : σ → BitVec 64 → σ) (rep : E) (i : BitVec 64) : CM Tgt σ E := do
  let j ← Zig.add false i (1 : BitVec 64) (safe := false)
  modify (fun s => setCnt s j)
  pure rep

/-- The worker in normal form: the run counter starts at 0, the loop, then `kW`, the generated
match after the loop, and `fin`, the match on the function's exit. -/
def workOf [Inhabited σ] (setCnt : σ → BitVec 64 → σ) (body : Ptr → CM Tgt σ E)
    (again : E → Bool) (kW : E → CM Tgt σ E) (fin : E → ConcM Tgt Unit) (p : Ptr) :
    ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      modify (fun s => setCnt s (0 : BitVec 64))
      let y ← loop (body p) again
      kW y) : CM Tgt σ E) default
  fin e

/-- A `main` in normal form: the struct (a stack block of `size` bytes; the locals `init` hold
its pointer, `cOf`), the stores of its fields (`io`; `z`, the sync object's start value, at
`so`; `n = 0` at `no`), the spawn of the worker (`sw`; its failure is the result), then the
client's `tail`; the free of the struct, and `fin`, the match on the function's exit. -/
def mainOf [Enc μ] (size : Nat) (so no : Int) (sw : Ptr → Tgt) (z : μ)
    (ret : Except ErrName (BitVec 32) → E) (tail : Io → Ptr → ThreadId → CM Tgt σ E)
    (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (init : Ptr → σ) (cOf : σ → Ptr)
    (io : Io) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack size 8
  let e ← StateT.run' ((do
      let s ← get
      Zig.store (α := Io) 8 (cOf s) io
      let po ← callMC (ptrProject (cOf s) (·.add so))
      Zig.store (α := μ) 8 po z
      let pn ← callMC (ptrProject (cOf s) (·.add no))
      Zig.store (α := BitVec 32) 4 pn (0 : BitVec 32)
      let t ← spawnC (sw (cOf s))
      match t with
      | .error _ => do
        let n ← callRC (unwrapErr t)
        pure (ret (.error n))
      | .ok tid => tail io (cOf s) tid) : CM Tgt σ E) (init s1)
  Zig.free s1
  fin e

/-- The worker in a program's generated code: its locals (with the run counter), its exits (the
return, the block's exit of one run, the loop's end and its repeat), the generated matches with
their equations, and the code equations over the normal forms. -/
structure Code (Tgt : Type) (enter leave : Ptr → Io → ConcM Tgt Unit) (so no : Int) where
  σ : Type
  [inh : Inhabited σ]
  cnt : σ → BitVec 64
  setCnt : σ → BitVec 64 → σ
  cnt_setCnt : ∀ s v, cnt (setCnt s v) = v := by intros; rfl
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

/-- A `main` in a program's generated code: its locals (with the struct's pointer), its exit,
the generated match on it, and the code equation over `mainOf` with the client's `tail`. -/
structure Main (Tgt : Type) {μ : Type} [Enc μ] (size : Nat) (so no : Int) (sw : Ptr → Tgt)
    (z : μ) (tail : ∀ {σ E : Type}, (Except ErrName (BitVec 32) → E) → Io → Ptr → ThreadId →
      CM Tgt σ E) where
  σ : Type
  init : Ptr → σ
  cOf : σ → Ptr
  c_init : ∀ p, cOf (init p) = p := by intros; rfl
  E : Type
  ret : Except ErrName (BitVec 32) → E
  fin : E → ConcM Tgt (Except ErrName (BitVec 32))
  fin_ret : ∀ v, fin (ret v) = pure v := by intros; rfl
  main : Io → ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : ∀ io, main io = mainOf size so no sw z ret (tail ret) fin init cOf io

attribute [instance] Code.inh

namespace Code

open Conc.Proto

-- Unification must not unfold `WP` into the program (as in `Proofs/Sync/Mutex.lean`).
attribute [local irreducible] Proto.WP

variable {γ : Type} {enter leave : Ptr → Io → ConcM Tgt Unit} {so no : Int}
  (K : Code Tgt enter leave so no)

/-- The loop's invariant, from a client's fact `I k` of the worker `t` after `k` runs: the run
counter is `k`, at most 2. -/
def Inv (t : ThreadId) (I : Nat → (ThreadId → γ) → Mem → Prop) (s : K.σ) (G : ThreadId → γ)
    (m : Mem) (_ : Nat) : Prop :=
  m.current = t ∧ ∃ k, I k G m ∧ (K.cnt s).toNat = k ∧ k ≤ 2

/-- The loop ends after 2 runs. -/
def Post (t : ThreadId) (I : Nat → (ThreadId → γ) → Mem → Prop) (r : K.E × K.σ)
    (G : ThreadId → γ) (m : Mem) (_ : Nat) : Prop :=
  r.1 = K.stop ∧ m.current = t ∧ ∃ k, I k G m ∧ k = 2

/-- One run of the loop body keeps the invariant or ends the loop (`WP.loop`'s step, with no
measure but the depth): what a client proves by its walk of the body with its protocol's
rules. -/
def BodyWP (P : Proto Tgt γ) (t : ThreadId) (I : Nat → (ThreadId → γ) → Mem → Prop) (p : Ptr) :
    Prop :=
  ∀ (s : K.σ) (G : ThreadId → γ) (m : Mem) (d : Nat), K.Inv t I s G m d →
    P.WP t ((K.body p).run s) (fun r G' m' d' =>
      if K.again r.1 then K.Inv t I r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : K.σ) => 0) s)
      else K.Post t I r G' m' d') G m d

/-- **The worker**, for every protocol and every client fact `I`: two runs of its loop, given
one run of the loop body (`hbody`). -/
theorem work_wp (P : Proto Tgt γ) (t : ThreadId) (I : Nat → (ThreadId → γ) → Mem → Prop)
    (p : Ptr) (hbody : K.BodyWP P t I p)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : I 0 G m) (hc : m.current = t) :
    P.WP t (K.work p) (fun _ G' m' _ => m'.current = t ∧ I 2 G' m') G m d := by
  rw [K.work_eq, workOf]
  fsym [WP.loop _ _ (K.Inv t I) (fun _ => 0) (K.Post t I) hbody,
    K.cnt_setCnt, K.kW_stop, K.fin_ret, Inv, Post]

end Code

end Counted
end Zig
