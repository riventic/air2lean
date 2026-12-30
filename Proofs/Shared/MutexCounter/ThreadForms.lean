import Proofs.Shared.MutexCounter.Protocol

/-!
# The `std.Thread` `mutexCounter`, once for every translation and every implementation

`mutexCounter` of `examples/threadsync` as a code structure (`ThreadMutexCounterCode`), as
`ThreadHandoffCode` (`Proofs/Shared/Handoff/ThreadCode.lean`) is for its hand-off: the program's
generated functions with their unfolding equations over a normal form (`bodyOf`, `workFn`,
`mainOf`), and the mutex the code calls as its contract (`MutexImpl`). The walks (`work_wp`,
`main_wp`) and the results (`run_spec`, `run_safe`) are stated once, for every instance: they use
only the contract's rules and the protocol's steps (`Proofs/Shared/MutexCounter/Protocol.lean`) and never
unfold an implementation. An instance supplies a translation's names (its spawn target, locals,
exits, the `Counter` value its `main` stores, whose bytes are `cnt0`, and the `Counter`'s decoding)
and the code equations; it proves nothing about the protocol.

The `std.Thread` `Counter` has no `io`: the mutex at 0, the counter at 4 (`threadLo`, whose
contended value is the mutex's: Linux `FutexImpl` 3, macOS `os_unfair_lock` 1); its calls pass no
`Io` (the contract's `Io` argument is `⟨⟩`). `main` stores the whole `Counter` and reads it back
after its join. The program starts with its globals `gs`, whose memory holds the mutex's
environment (`MutexImpl.env`), as in `Proofs/Shared/MutexCounter/IoCode.lean`; a mutex that asks for
nothing runs from no globals.
-/

namespace Zig
namespace MutexCounter

open Conc Conc.Proto Zig Zig.FAssn

/-- The `Counter`'s layout with no `io` (module doc), in the block `b`, for a mutex with the
contended value `c` and the environment `env`. -/
def threadLo (b : BlockId) (env : FAssn) (c : Nat) (hc : c = 1 ∨ c = 2 ∨ c = 3) : Layout where
  size := 8
  align := 4
  io := 0
  mo := 0
  b := b
  env := env
  c := c
  c_ok := hc
  ok := by decide

namespace ThreadMutexCounterCode

/-- The `Counter`'s bytes after `main`'s store: the mutex and the counter are 0. -/
def cnt0 : Array Byte :=
  Enc.fields 8 [(0, Enc.encode (0 : BitVec 32)), (4, Enc.encode (0 : BitVec 32))]

/-- The `Counter`'s block after `main`'s store. -/
abbrev bs0 : Array Byte := writeBytes (Array.replicate 8 Byte.undef) 0 cnt0

/-- `bs0` field by field, as `inv_start` reads it (the kernel computes `Enc.fields`). -/
theorem bs0_facts : bs0.size = 8 ∧ (bs0.extract 0 bs0.size).extract 0 4 = Enc.encode (0 : BitVec 32) ∧
    (bs0.extract 0 bs0.size).extract 4 (bs0.extract 0 bs0.size).size =
      Enc.encode (0 : BitVec 32) := by
  decide +kernel

variable {Tgt σ E μC : Type}

/-- `work`'s loop body in normal form: the loop-entry tick, the read of the local count `i`; below
2 the mutex's `lock` (at `p`), the increment of the counter (at `p + 4`), `unlock` and the count's
increment (`set1`), then a repeat; else the loop's end (`stop`). -/
def bodyOf (lock unlock : Ptr → Io → ConcM Tgt Unit) (get1 : σ → BitVec 64)
    (set1 : σ → BitVec 64 → σ) (rep stop : E) (p : Ptr) : CM Tgt σ E := do
  callMC tick
  let i ← pure (get1 (← get))
  if Zig.lt false i (2 : BitVec 64) then do
    let _ ← callC (lock p ⟨⟩)
    let pn ← callMC (ptrProject p (·.add 4))
    let n ← Zig.load (BitVec 32) 4 pn
    let n' ← Zig.add false n (1 : BitVec 32)
    Zig.store (α := BitVec 32) 4 pn n'
    let _ ← callC (unlock p ⟨⟩)
    let i' ← Zig.add false i (1 : BitVec 64) (safe := false)
    modify (fun s => set1 s i')
    pure rep
  else pure stop

/-- `work` in normal form: the count starts at 0, the loop, then `k`, the generated match after the
loop, and `fin`, the match on the function's exit. -/
def workFn [Inhabited σ] (set1 : σ → BitVec 64 → σ) (body : Ptr → CM Tgt σ E)
    (again : E → Bool) (k : E → CM Tgt σ E) (fin : E → ConcM Tgt Unit) (p : Ptr) :
    ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      modify (fun s => set1 s 0)
      let y ← loop (body p) again
      k y) : CM Tgt σ E) default
  fin e

/-- `main` in normal form: the `Counter` (a stack block; the locals `init` hold its pointer, `bOf`)
and the store of its start value `zC`, the spawn of the kid (`sw`; its failure is the result),
`work`, the join of the kid and the load of the whole `Counter`, whose counter (`nOf`) is the
result; the free of the `Counter`, and `fin`, the match on the function's exit. -/
def mainOf [Enc μC] (sw : Ptr → Tgt) (zC : μC) (work : Ptr → ConcM Tgt Unit)
    (nOf : μC → BitVec 32) (ret : Except ErrName (BitVec 32) → E)
    (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (init : Ptr → σ) (bOf : σ → Ptr) :
    ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 8 4
  let e ← StateT.run' ((do
      let s ← get
      Zig.store (α := μC) 4 (bOf s) zC
      let t ← spawnC (sw (bOf s))
      match t with
      | .error _ => do
        let n ← callRC (unwrapErr t)
        pure (ret (.error n))
      | .ok tid => do
        let _ ← callC (work (bOf s))
        let _ ← joinC tid
        let c ← Zig.load μC 4 (bOf s)
        pure (ret (.ok (nOf c)))) : CM Tgt σ E) (init s1)
  Zig.free s1
  fin e

end ThreadMutexCounterCode

/-- The `std.Thread` `mutexCounter`'s code in a program's generated code (module doc). -/
structure ThreadMutexCounterCode (Tgt : Type) where
  /-- The mutex the code calls. -/
  M : MutexImpl Tgt
  c_ok : M.c = 1 ∨ M.c = 2 ∨ M.c = 3
  /-- The `Counter`: its start value, which `main` stores (its bytes are `cnt0`), its counter, and
  its decoding from a mutex word and the counter 4. -/
  μC : Type
  [encC : Enc μC]
  zC : μC
  zC_bytes : Enc.encode zC = ThreadMutexCounterCode.cnt0
  nOf : μC → BitVec 32
  size_eq : Enc.size μC = 8
  decode : ∀ {bs : Array Byte} {w : BitVec 32}, bs.size = 8 →
    (intOfBytes 32 (bs.extract 0 4)).run = some (.ok w) →
    (intOfBytes 32 (bs.extract 4 8)).run = some (.ok (BitVec.ofNat 32 4)) →
    ∃ v, Enc.decode (α := μC) (bs.extract 0 (0 + Enc.size μC)) = pure v ∧
      nOf v = BitVec.ofNat 32 4
  /-- The kid's spawn target and its reader. -/
  sw : Ptr → Tgt
  workOf : Tgt → Option Ptr
  hsw : ∀ p, workOf (sw p) = some p := by intros; rfl
  /-- `work`: its locals (with the count) and exits (the loop's repeat and end, the return). -/
  σw : Type
  [inhw : Inhabited σw]
  get1 : σw → BitVec 64
  set1 : σw → BitVec 64 → σw
  get_set : ∀ s v, get1 (set1 s v) = v := by intros; rfl
  Ew : Type
  rep : Ew
  stop : Ew
  wret : Ew
  again : Ew → Bool
  again_rep : again rep = true := by rfl
  again_stop : again stop = false := by rfl
  /-- The loop's body. -/
  body : Ptr → CM Tgt σw Ew
  body_eq : ∀ p, body p = ThreadMutexCounterCode.bodyOf M.lock M.unlock get1 set1 rep stop p
  /-- The generated match after the loop, and the one on `work`'s exit. -/
  kw : Ew → CM Tgt σw Ew
  kw_stop : kw stop = pure wret := by rfl
  wfin : Ew → ConcM Tgt Unit
  wfin_ret : wfin wret = pure () := by rfl
  work : Ptr → ConcM Tgt Unit
  work_eq : ∀ p, work p = ThreadMutexCounterCode.workFn set1 body again kw wfin p
  /-- The spawn targets: the kid's target runs `work`. -/
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt p, workOf tgt = some p → dispatch tgt = (fun _ => ()) <$> work p
  /-- `main`: its locals (with the `Counter`'s pointer) and exits. -/
  σ : Type
  init : Ptr → σ
  bOf : σ → Ptr
  b_init : ∀ p, bOf (init p) = p := by intros; rfl
  E : Type
  ret : Except ErrName (BitVec 32) → E
  /-- The generated match on `main`'s exit. -/
  fin : E → ConcM Tgt (Except ErrName (BitVec 32))
  fin_ret : ∀ v, fin (ret v) = pure v := by intros; rfl
  main : ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : main = ThreadMutexCounterCode.mainOf sw zC work nOf ret fin init bOf

namespace ThreadMutexCounterCode

attribute [instance] ThreadMutexCounterCode.encC ThreadMutexCounterCode.inhw

variable {Tgt : Type} (K : ThreadMutexCounterCode Tgt) (b : BlockId)

/-- The `Counter`'s layout of the instance in the block `b`: its mutex's contended value and
environment. -/
abbrev lo : Layout := threadLo b (K.M.env ⟨⟩) K.M.c K.c_ok

/-- The instance's protocol. -/
abbrev P : Proto Tgt Gh := proto (K.lo b) K.workOf

end ThreadMutexCounterCode

end MutexCounter
end Zig
