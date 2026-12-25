import ZigLean.Sep.Fsym.AutoWP

/-!
# A counter struct with a worker thread, as generated code

The shape of `examples/sync`'s counter clients (`mutexCounter`, `semaphoreCounter`;
`rwLockRead` and `rwLockSnapshotPair`): `main` puts a struct on its stack (an `io`, a sync object
at the offset `so`, a counter `n` at the offset `no`), spawns a worker on it, and goes on with the
client's own code. The same clients over `std.Thread`'s sync objects have no `io`: the sync object is
at offset 0, so the generated code passes the struct's own pointer (`objPtr`), its calls take no `Io`
(`ioOf` gives the contract's argument), and `main` stores the whole struct at once (`initOf`). The worker (`work`, `semWork`, `writer`) is a loop that two times enters a
critical section (`enter`), adds 1 to `n`, and leaves the section (`leave`), with the number of
runs in the function's locals. These are the generated functions' normal forms (`bodyOf`,
`stepOf`, `workOf`, `mainOf`) and the structures of a translation's names and code equations over
them (`Code`: the worker; `Main`: a `main`), which a client's code structure has as fields
(`Proofs/Shared/MutexCounter/IoCode.lean`, `Proofs/Sync/SemCounter/Code.lean`, `Proofs/Sync/RwRead/Code.lean`).
The offsets, the struct's size, the sync object's alignment, the section's two operations and
`main`'s code after the spawn are parameters.

The generated matches on a block's exit (`kB` after the loop body's block, `kW` after the loop,
`fin` on a function's exit) are fields with their equations at the exits the code reaches, so
`fsym` walks the normal forms with no case split on a translation's exit type.

`Code.work_wp` is the worker's walk for every protocol: two runs of the loop, given the client's
walk of one run of the body.
-/

namespace Zig
namespace Counted

open Conc

variable {Tgt ι σ E μ : Type}

/-- The pointer of the sync object at the offset `so` of the struct at `p`: a field pointer, or at
offset 0 (no `io` before it) the struct's own pointer. -/
def objPtr (so : Nat) (p : Ptr) : MemM Ptr :=
  match so with
  | 0 => pure p
  | n + 1 => ptrProject p (·.add ((n + 1 : Nat) : Int))

/-- The `io` of a call on the sync object: read from the struct, whose bytes before the object it
fills; a struct with no such bytes has no `io`, and the call's code uses none. -/
def ioOf [Enc ι] [Inhabited ι] (so : Nat) (p : Ptr) : MemM ι :=
  match so with
  | 0 => pure default
  | _ + 1 => load ι 8 p

/-- The stores of the struct at `p` before the code `k`: field by field (`io`; `z`, the sync object's
start value, at `so` with the alignment `za` of that field; `n = 0` at `no`), or, with no `io`, one
store of the whole struct `z`. -/
def initOf [Enc ι] [Enc μ] (so : Nat) (no : Int) (za : Nat) (z : μ) (p : Ptr) (io : ι)
    (k : CM Tgt σ E) : CM Tgt σ E :=
  match so with
  | 0 => do
    Zig.store (α := μ) za p z
    k
  | n + 1 => do
    Zig.store (α := ι) 8 p io
    let po ← callMC (ptrProject p (·.add ((n + 1 : Nat) : Int)))
    Zig.store (α := μ) za po z
    let pn ← callMC (ptrProject p (·.add no))
    Zig.store (α := BitVec 32) 4 pn (0 : BitVec 32)
    k

section Heads

variable [Enc ι] [Enc μ] (p : Ptr)

/-! The two heads in use: none, and `std.Io`'s 16 bytes. -/

@[fsym_norm, zig_run] theorem objPtr_zero : objPtr 0 p = pure p := rfl
@[fsym_norm, zig_run] theorem objPtr_io : objPtr 16 p = ptrProject p (·.add 16) := rfl
@[fsym_norm, zig_run] theorem ioOf_zero [Inhabited ι] : (ioOf 0 p : MemM ι) = pure default := rfl
@[fsym_norm, zig_run] theorem ioOf_io [Inhabited ι] : (ioOf 16 p : MemM ι) = load ι 8 p := rfl

@[fsym_norm, zig_run] theorem initOf_zero (no : Int) (za : Nat) (z : μ) (io : ι)
    (k : CM Tgt σ E) :
    initOf 0 no za z p io k = (do Zig.store (α := μ) za p z; k) := rfl

@[fsym_norm, zig_run] theorem initOf_io (no : Int) (za : Nat) (z : μ) (io : ι)
    (k : CM Tgt σ E) :
    initOf 16 no za z p io k = (do
      Zig.store (α := ι) 8 p io
      let po ← callMC (ptrProject p (·.add 16))
      Zig.store (α := μ) za po z
      let pn ← callMC (ptrProject p (·.add no))
      Zig.store (α := BitVec 32) 4 pn (0 : BitVec 32)
      k) := rfl

end Heads

/-- The loop body in normal form: the loop-entry tick and the run counter (`cnt` of the
locals); below 2, `enter` (the sync object at `p + so`), the increment of `n` (at `p + no`) and
`leave`, to the block's exit `mid`; else the loop's end (`stop`). `kB` is the generated match on
the block's exit. The type `ι` of the `io` of each call is the handle `Io`, or the program's own
translated `std.Io`. -/
def bodyOf [Enc ι] [Inhabited ι] (enter leave : Ptr → ι → ConcM Tgt Unit) (so : Nat) (no : Int)
    (cnt : σ → BitVec 64) (mid stop : E) (kB : BitVec 64 → E → CM Tgt σ E) (p : Ptr) : CM Tgt σ E := do
  callMC tick
  let s ← get
  let x ← ((do
    if Zig.lt false (cnt s) (2 : BitVec 64) then (do
      let po ← callMC (objPtr so p)
      let io ← callMC (ioOf so p)
      let _ ← callC (enter po io)
      let pn ← callMC (ptrProject p (·.add no))
      let n ← Zig.load (BitVec 32) 4 pn
      let n' ← Zig.add false n (1 : BitVec 32)
      Zig.store (α := BitVec 32) 4 pn n'
      let po ← callMC (objPtr so p)
      let io ← callMC (ioOf so p)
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
its pointer, `cOf`) and its stores (`initOf`), the spawn of the worker (`sw`; its
failure is the result), then the client's `tail`; the free of the struct, and `fin`, the match on
the function's exit. -/
def mainOf [Enc ι] [Enc μ] (size so : Nat) (no : Int) (za : Nat) (sw : Ptr → Tgt) (z : μ)
    (ret : Except ErrName (BitVec 32) → E) (tail : ι → Ptr → ThreadId → CM Tgt σ E)
    (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (init : Ptr → σ) (cOf : σ → Ptr)
    (io : ι) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack size 8
  let e ← StateT.run' ((do
      let s ← get
      initOf so no za z (cOf s) io (do
        let t ← spawnC (sw (cOf s))
        match t with
        | .error _ => do
          let n ← callRC (unwrapErr t)
          pure (ret (.error n))
        | .ok tid => tail io (cOf s) tid)) : CM Tgt σ E) (init s1)
  Zig.free s1
  fin e

/-- The worker in a program's generated code: its locals (with the run counter), its exits (the
return, the block's exit of one run, the loop's end and its repeat), the generated matches with
their equations, and the code equations over the normal forms. -/
structure Code (Tgt : Type) {ι : Type} [Enc ι] [Inhabited ι]
    (enter leave : Ptr → ι → ConcM Tgt Unit) (so : Nat) (no : Int) where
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
structure Main (Tgt : Type) {ι μ : Type} [Enc ι] [Enc μ] (size so : Nat) (no : Int) (za : Nat)
    (sw : Ptr → Tgt) (z : μ) (tail : ∀ {σ E : Type}, (Except ErrName (BitVec 32) → E) → ι →
      Ptr → ThreadId → CM Tgt σ E) where
  σ : Type
  init : Ptr → σ
  cOf : σ → Ptr
  c_init : ∀ p, cOf (init p) = p := by intros; rfl
  E : Type
  ret : Except ErrName (BitVec 32) → E
  fin : E → ConcM Tgt (Except ErrName (BitVec 32))
  fin_ret : ∀ v, fin (ret v) = pure v := by intros; rfl
  main : ι → ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : ∀ io, main io = mainOf size so no za sw z ret (tail ret) fin init cOf io

attribute [instance] Code.inh

/-- The code equation with the layout's numbers replaced by equal ones (a walk at one of the heads,
`initOf`); the program's `tail` keeps its own. -/
theorem Main.main_eq_at [Enc ι] [Enc μ] {size so : Nat} {no : Int} {za : Nat} {sw : Ptr → Tgt} {z : μ}
    {tail : ∀ {σ E : Type}, (Except ErrName (BitVec 32) → E) → ι → Ptr → ThreadId → CM Tgt σ E}
    (K : Main Tgt size so no za sw z tail) {size' so' : Nat} {no' : Int} (hs : size = size')
    (ho : so = so') (hn : no = no') {tail' : ι → Ptr → ThreadId → CM Tgt K.σ K.E}
    (ht : tail K.ret = tail') (io : ι) :
    K.main io = mainOf size' so' no' za sw z K.ret tail' K.fin K.init K.cOf io := by
  subst hs ho hn ht; exact K.main_eq io

/-- The loop body's code equation with the layout's numbers replaced by equal ones. -/
theorem Code.body_eq_at [Enc ι] [Inhabited ι] {enter leave : Ptr → ι → ConcM Tgt Unit} {so : Nat}
    {no : Int} (K : Code Tgt enter leave so no) {so' : Nat} {no' : Int} (ho : so = so')
    (hn : no = no') (p : Ptr) :
    K.body p = bodyOf enter leave so' no' K.cnt K.mid K.stop K.kB p := by
  subst ho hn; exact K.body_eq p

namespace Code

open Conc.Proto

variable {γ : Type} [Enc ι] [Inhabited ι] {enter leave : Ptr → ι → ConcM Tgt Unit} {so : Nat}
  {no : Int}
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

/-- **The worker**, for every protocol and every client fact `I`: two runs of its loop, given
one run of the loop body (`hbody`: `WP.loop`'s step with no measure but the depth, which a
client proves by its walk of the body with its protocol's rules). -/
theorem work_wp (P : Proto Tgt γ) (t : ThreadId) (I : Nat → (ThreadId → γ) → Mem → Prop)
    (p : Ptr)
    (hbody : ∀ (s : K.σ) (G : ThreadId → γ) (m : Mem) (d : Nat), K.Inv t I s G m d →
      P.WP t ((K.body p).run s) (fun r G' m' d' =>
        if K.again r.1 then K.Inv t I r.2 G' m' d' ∧
          (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : K.σ) => 0) s)
        else K.Post t I r G' m' d') G m d)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : I 0 G m) (hc : m.current = t) :
    P.WP t (K.work p) (fun _ G' m' _ => m'.current = t ∧ I 2 G' m') G m d := by
  rw [K.work_eq, workOf]
  fsym [WP.loop _ _ (K.Inv t I) (fun _ => 0) (K.Post t I) hbody,
    K.cnt_setCnt, K.kW_stop, K.fin_ret, Inv, Post]

end Code

end Counted
end Zig
