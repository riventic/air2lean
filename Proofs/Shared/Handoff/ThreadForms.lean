import Proofs.Shared.Handoff.Ops
import ZigLean.Sep.Fsym.AutoWP

/-!
# The `std.Thread` hand-off, once for every translation and every implementation

`handoff`/`handoffAll` of `examples/threadsync` as a code structure (`ThreadHandoffCode`), as
`IoHandoffCode` (`Proofs/Shared/Handoff/IoCode.lean`) is for `examples/sync`: the program's generated
functions with their unfolding equations over a normal form (`producerOf`, `bodyOf`, `tailOf`,
`mainOf`), and the sync objects the code calls as contracts (`MutexImpl`, `CondImpl`,
`EventImpl`). The walks (`producer_wp`, `main_wp`) and the results (`run_spec`, `run_safe`) are
stated once, for every instance: they use only the contracts' rules (through the hand-off's
operations, `Proofs/Shared/Handoff/Ops.lean`) and never unfold an implementation. An instance supplies a
translation's names (its spawn target, locals, exits, the `Box` value its `main` stores, whose
bytes are `box0`) and the code equations; it proves nothing about the protocol.

The `std.Thread` code differs from the `Io` code in its `Box`: no `io`, the mutex at 0, the
condition's state and epoch at 4 and 8, the event at 12, `v` at 16, `ready` at 20 (`threadLo`,
whose contended value is the mutex's: Linux `FutexImpl` 3, macOS `os_unfair_lock` 1), stored by
`main` as one value; and in its calls, which pass no `Io` (the contracts' `Io` argument is `⟨⟩`).
The producer wakes `main` with the condition's `signal` or its `broadcast` (`wake`, `hwake`).
-/

namespace Zig
namespace Handoff

open Conc Conc.Proto Zig Zig.FAssn

/-- The `Box`'s layout with no `io` (module doc), for the mutex's contended value `c`, the
translation's `bool` encoding `eb` and `main`'s `threadlocal` instances `tls`. Reducible, as
`Handoff.ioLo`. -/
abbrev threadLo (b : BlockId) (env : FAssn) (c : Nat) (hc : c = 1 ∨ c = 2 ∨ c = 3) (eb : BoolEnc)
    (tls : Array (BlockId × BlockId) := #[]) : Layout where
  b := b
  env := env
  size := 24
  align := 4
  io := 0
  mo := 0
  so := 4
  vo := 12
  xo := 16
  ro := 20
  c := c
  c_ok := hc
  eb := eb
  ok := by decide
  fits := by decide
  tls := tls

namespace ThreadHandoffCode

/-- The `Box`'s bytes after `main`'s store: the mutex, the condition's two words and the event
are 0, `v` is 0 and `ready` is `false` of the encoding `eb` (the padding after `ready` is
undefined). -/
def box0 (eb : BoolEnc) : Array Byte :=
  Enc.fields 24 [(0, Enc.encode (0 : BitVec 32)), (4, Enc.encode (0 : BitVec 64)),
    (20, eb.enc.encode false), (12, Enc.encode (0 : BitVec 32)), (16, Enc.encode (0 : BitVec 32))]

/-- The `Box`'s block after `main`'s store. -/
abbrev bs0 (eb : BoolEnc) : Array Byte := writeBytes (Array.replicate 24 Byte.undef) 0 (box0 eb)

/-- `box0`'s parts fit the `Box` and do not overlap, for every one-byte encoding of `ready`. -/
theorem box0_layout (eb : BoolEnc) : LayoutOk 24 (partSizes [(0, Enc.encode (0 : BitVec 32)),
    (4, Enc.encode (0 : BitVec 64)), (20, eb.enc.encode false), (12, Enc.encode (0 : BitVec 32)),
    (16, Enc.encode (0 : BitVec 32))]) = true :=
  layoutOk_of_eq (L := [(0, 4), (4, 8), (20, 1), (12, 4), (16, 4)])
    (by simp only [partSizes, List.map_cons, List.map_nil, LawfulEnc.size_encode, eb.size_eq]; rfl)
    (by decide)

theorem box0_size (eb : BoolEnc) : (box0 eb).size = 24 := fields_size (box0_layout eb)

/-- `bs0` field by field, as `inv_of_box` reads it (`fields_extract`). -/
theorem bs0_facts (eb : BoolEnc) : (bs0 eb).size = 24 ∧
    (bs0 eb).extract 0 4 = Enc.encode (0 : BitVec 32) ∧
    (bs0 eb).extract 4 12 = Enc.encode (0 : BitVec 64) ∧
    (bs0 eb).extract 12 16 = Enc.encode (0 : BitVec 32) ∧
    (bs0 eb).extract 16 20 = Enc.encode (0 : BitVec 32) ∧
    (bs0 eb).extract 20 21 = eb.enc.encode false := by
  have hL := box0_layout eb
  rw [bs0, writeBytes_all (by rw [box0_size, Array.size_replicate])]
  exact ⟨box0_size eb, fields_extract_sz (pre := []) (n := 4) hL (LawfulEnc.size_encode _),
    fields_extract_sz (pre := [_]) (n := 8) hL (LawfulEnc.size_encode _),
    fields_extract_sz (pre := [_, _, _]) (n := 4) hL (LawfulEnc.size_encode _),
    fields_extract_sz (pre := [_, _, _, _]) (n := 4) hL (LawfulEnc.size_encode _),
    fields_extract_sz (pre := [_, _]) (n := 1) hL (eb.size_encode false)⟩

variable {Tgt σ E μB : Type}

/-- The producer in normal form: under the mutex (`lock`, `unlock` at `p`) `v = 7` and
`ready = true` (a `bool` of the encoding `eb`); then the condition's wake-up (`wake`, at `p + 4`)
and the event's `set` (at `p + 12`). `fin` is the generated match on the function's exit. -/
def producerOf [Inhabited σ] (eb : BoolEnc) (lock unlock wake set : Ptr → Io → ConcM Tgt Unit)
    (ret : E) (fin : E → ConcM Tgt Unit) (p : Ptr) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let _ ← callC (lock p ⟨⟩)
      let pv ← callMC (ptrProject p (·.add 16))
      Zig.store (α := BitVec 32) 4 pv (7 : BitVec 32)
      let pr ← callMC (ptrProject p (·.add 20))
      (letI := eb.enc; Zig.store (α := Bool) 1 pr true)
      let _ ← callC (unlock p ⟨⟩)
      let pc ← callMC (ptrProject p (·.add 4))
      let _ ← callC (wake pc ⟨⟩)
      let pe ← callMC (ptrProject p (·.add 12))
      let _ ← callC (set pe ⟨⟩)
      pure ret) : CM Tgt σ E) default
  fin e

/-- `main`'s `ready` loop body in normal form: the loop-entry tick, the load of `ready` (a `bool`
of the encoding `eb`); at `false` the condition's wait (`wait`, at `p + 4` with the mutex `p`) and
a repeat, else the loop's end (`stop`). -/
def bodyOf (eb : BoolEnc) (wait : Ptr → Io → Ptr → ConcM Tgt Unit) (rep stop : E) (p : Ptr) :
    CM Tgt σ E := do
  callMC tick
  let pr ← callMC (ptrProject p (·.add 20))
  let r ← (letI := eb.enc; Zig.load Bool 1 pr)
  if !r then do
    let pc ← callMC (ptrProject p (·.add 4))
    let _ ← callC (wait pc ⟨⟩ p)
    pure rep
  else pure stop

/-- `main` after its loop's end, in normal form: the load of `v`, the mutex's `unlock`, the
event's wait, the join of the producer; the result is `v`. -/
def tailOf (unlock ewait : Ptr → Io → ConcM Tgt Unit)
    (ret : Except ErrName (BitVec 32) → E) (p : Ptr) (tid : ThreadId) : CM Tgt σ E := do
  let pv ← callMC (ptrProject p (·.add 16))
  let v ← Zig.load (BitVec 32) 4 pv
  let _ ← callC (unlock p ⟨⟩)
  let pe ← callMC (ptrProject p (·.add 12))
  let _ ← callC (ewait pe ⟨⟩)
  let _ ← joinC tid
  pure (ret (.ok v))

/-- `main` in normal form: the `Box` (a stack block; the locals `init` hold its pointer, `bOf`)
and the store of its start value `zB`, the spawn of the producer (`sw`; its failure is the
result), the mutex's `lock`, the `ready` loop, then `k`, the generated match after the loop; the
free of the `Box`, and `fin`, the match on the function's exit. -/
def mainOf [Enc μB] (sw : Ptr → Tgt) (zB : μB) (lock : Ptr → Io → ConcM Tgt Unit)
    (body : Ptr → CM Tgt σ E) (again : E → Bool) (ret : Except ErrName (BitVec 32) → E)
    (k : Ptr → ThreadId → E → CM Tgt σ E) (fin : E → ConcM Tgt (Except ErrName (BitVec 32)))
    (init : Ptr → σ) (bOf : σ → Ptr) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 24 4
  let e ← StateT.run' ((do
      let s ← get
      Zig.store (α := μB) 4 (bOf s) zB
      let t ← spawnC (sw (bOf s))
      match t with
      | .error _ => do
        let n ← callRC (unwrapErr t)
        pure (ret (.error n))
      | .ok tid => do
        let _ ← callC (lock (bOf s) ⟨⟩)
        let y ← loop (body (bOf s)) again
        k (bOf s) tid y) : CM Tgt σ E) (init s1)
  Zig.free s1
  fin e

end ThreadHandoffCode

/-- The `std.Thread` hand-off's code in a program's generated code (module doc). -/
structure ThreadHandoffCode (Tgt : Type) where
  /-- The sync objects the code calls; the condition's contended value is the mutex's. -/
  M : MutexImpl Tgt
  C : CondImpl Tgt
  Ev : EventImpl Tgt
  c_ok : M.c = 1 ∨ M.c = 2 ∨ M.c = 3
  hC : M.c = C.c
  /-- The translation's `bool` encoding, of `ready`. -/
  eb : BoolEnc
  /-- The `Box`'s start value, which `main` stores: its bytes are `box0`. -/
  μB : Type
  [encB : Enc μB]
  zB : μB
  zB_bytes : Enc.encode zB = ThreadHandoffCode.box0 eb
  /-- The producer's spawn target and its reader. -/
  sw : Ptr → Tgt
  prodOf : Tgt → Option Ptr
  hsw : ∀ p, prodOf (sw p) = some p := by intros; rfl
  /-- The producer: its locals and exit, the generated match on its exit, its wake-up. -/
  σp : Type
  [inhp : Inhabited σp]
  Ep : Type
  pret : Ep
  pfin : Ep → ConcM Tgt Unit
  pfin_ret : pfin pret = pure () := by rfl
  wake : Ptr → Io → ConcM Tgt Unit
  hwake : wake = C.signal ∨ wake = C.broadcast
  producer : Ptr → ConcM Tgt Unit
  producer_eq : ∀ p, producer p =
    ThreadHandoffCode.producerOf (σ := σp) eb M.lock M.unlock wake Ev.set pret pfin p
  /-- The spawn targets: the producer's target runs the producer. -/
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt p, prodOf tgt = some p → dispatch tgt = (fun _ => ()) <$> producer p
  /-- `main`: its locals (with the `Box`'s pointer) and exits (the return, the loop's end, its
  repeat). -/
  σ : Type
  init : Ptr → σ
  bOf : σ → Ptr
  b_init : ∀ p, bOf (init p) = p := by intros; rfl
  E : Type
  ret : Except ErrName (BitVec 32) → E
  stop : E
  rep : E
  again : E → Bool
  again_rep : again rep = true := by rfl
  again_stop : again stop = false := by rfl
  /-- The `ready` loop's body. -/
  body : Ptr → CM Tgt σ E
  body_eq : ∀ p, body p = ThreadHandoffCode.bodyOf eb C.wait rep stop p
  /-- The generated match after the loop: at the loop's end, the tail. -/
  k : Ptr → ThreadId → E → CM Tgt σ E
  k_stop : ∀ p tid, k p tid stop = ThreadHandoffCode.tailOf M.unlock Ev.wait ret p tid := by
    intros; rfl
  /-- The generated match on `main`'s exit. -/
  fin : E → ConcM Tgt (Except ErrName (BitVec 32))
  fin_ret : ∀ v, fin (ret v) = pure v := by intros; rfl
  main : ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : main = ThreadHandoffCode.mainOf sw zB M.lock body again ret k fin init bOf

end Handoff
end Zig
