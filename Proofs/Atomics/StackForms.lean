import Proofs.Atomics.StackInv

/-!
# The code of the lock-free stack of `examples/atomics`, for every translation

`stackPush` as a code structure (`StackCode`): the generated functions with their unfolding equations over a normal form
(`bodyOf`, `pusherOf`, `mainOf`, `tailPtrOf`, `tailValOf`). The generated invariant of the pusher's loop
(`Proofs/Atomics/StackLoopInv.lean`) is read off it; `Proofs/Atomics/StackCode.lean` has the walks.
-/

namespace Atomics
namespace Stack

open Zig Zig.Conc Zig.Conc.Proto

namespace StackCode

variable {Tgt σ E AV : Type}

/-- A pusher's loop body in normal form: the loop-entry tick; `&s.next[node]` (the item pointer,
with its bounds check) and the plain write `next[node] := h` of the head it read (`hOf`, a
local); the `cmpxchg` of the head from `h` to `node`. On failure the local is the value read
(`setH`) and the loop repeats (`rep`), else it ends (`stop`). -/
def bodyOf (hOf : σ → BitVec 32) (setH : BitVec 32 → σ → σ) (rep stop : E) (p : Ptr) :
    CM Tgt σ E := do
  callMC tick
  let q ← Zig.load Ptr 8 p
  let nx ← callMC (ptrProject q (·.add 4))
  let pn ← callMC (ptrProject p (·.add 8))
  let node ← Zig.load (BitVec 32) 4 pn
  let i ← Zig.intCast false false 64 node (safe := false)
  if Zig.lt false i (3 : BitVec 64) then do
    let pk ← callMC (checkIndex (3 : BitVec 64) i) >>= fun _ => callMC (ptrProject nx (·.elem 4 i))
    let s ← get
    Zig.store (α := BitVec 32) 4 pk (hOf s)
    let q' ← Zig.load Ptr 8 p
    let s' ← get
    let pn' ← callMC (ptrProject p (·.add 8))
    let node' ← Zig.load (BitVec 32) 4 pn'
    let r ← Zig.cmpxchgWeakC AtomicOrder.release AtomicOrder.relaxed 4 q' (hOf s') node'
    if r.isSome then do
      let v ← Zig.optPayload r
      modify (setH v)
      pure rep
    else pure stop
  else throw .outOfBounds

/-- A pusher in normal form: the `Stack`'s pointer from its `PushCtx`, the relaxed load of the
head into the local (`setH`), the loop, then `k`, the generated match after the loop, and `fin`,
the match on the function's exit. -/
def pusherOf [Inhabited σ] (setH : BitVec 32 → σ → σ) (body : Ptr → CM Tgt σ E) (again : E → Bool)
    (k : E → CM Tgt σ E) (fin : E → ConcM Tgt Unit) (p : Ptr) : ConcM Tgt Unit := do
  let e ← StateT.run' ((do
      let q ← Zig.load Ptr 8 p
      let v ← Zig.atomicLoadC (n := 32) AtomicOrder.relaxed 4 q
      modify (setH v)
      let y ← Zig.loop (body p) again
      k y) : CM Tgt σ E) default
  fin e

/-- `main`'s end in normal form, reading `next` through item pointers into the `Stack`
(`&s.next[i]`, each with its bounds check): `100 * top + 10 * next[top] + next[next[top]]`. -/
def tailPtrOf (ret : Except ErrName (BitVec 32) → E) (s : Ptr) (top : BitVec 32) : CM Tgt σ E := do
  let a ← Zig.mul false (100 : BitVec 32) top
  let pn ← callMC (ptrProject s (·.add 4))
  let i ← Zig.intCast false false 64 top (safe := false)
  if Zig.lt false i (3 : BitVec 64) then do
    let x ← callMC (checkIndex (3 : BitVec 64) i >>= fun _ => load (BitVec 32) 4 (pn.elem 4 i))
    let b ← Zig.mul false (10 : BitVec 32) x
    let c ← Zig.add false a b
    let pn1 ← callMC (ptrProject s (·.add 4))
    let pn2 ← callMC (ptrProject s (·.add 4))
    let i' ← Zig.intCast false false 64 top (safe := false)
    if Zig.lt false i' (3 : BitVec 64) then do
      let y ← callMC (checkIndex (3 : BitVec 64) i' >>= fun _ => load (BitVec 32) 4 (pn2.elem 4 i'))
      let j ← Zig.intCast false false 64 y (safe := false)
      if Zig.lt false j (3 : BitVec 64) then do
        let z ← callMC (checkIndex (3 : BitVec 64) j >>= fun _ => load (BitVec 32) 4 (pn1.elem 4 j))
        let r ← Zig.add false c z
        pure (ret (.ok r))
      else throw .outOfBounds
    else throw .outOfBounds
  else throw .outOfBounds

/-- `main`'s end in normal form, reading `next` from the loaded `Stack` (`nextOf`: the field of
the value of each load, indexed with its bounds check). -/
def tailValOf {Stk : Type} [Enc Stk] (nextOf : Stk → Vector (BitVec 32) 3)
    (ret : Except ErrName (BitVec 32) → E) (s : Ptr) (top : BitVec 32) : CM Tgt σ E := do
  let a ← Zig.mul false (100 : BitVec 32) top
  let st ← Zig.load Stk 4 s
  let i ← Zig.intCast false false 64 top (safe := false)
  if Zig.lt false i (3 : BitVec 64) then do
    let x ← callRC (vindex (nextOf st) i)
    let b ← Zig.mul false (10 : BitVec 32) x
    let c ← Zig.add false a b
    let st1 ← Zig.load Stk 4 s
    let st2 ← Zig.load Stk 4 s
    let i' ← Zig.intCast false false 64 top (safe := false)
    if Zig.lt false i' (3 : BitVec 64) then do
      let y ← callRC (vindex (nextOf st2) i')
      let j ← Zig.intCast false false 64 y (safe := false)
      if Zig.lt false j (3 : BitVec 64) then do
        let z ← callRC (vindex (nextOf st1) j)
        let r ← Zig.add false c z
        pure (ret (.ok r))
      else throw .outOfBounds
    else throw .outOfBounds
  else throw .outOfBounds

/-- `main` in normal form: the three blocks (the `Stack`, the two `PushCtx`; the locals `init`
hold their pointers, `sOf`, `c1Of`, `c2Of`), the stores of their fields (`avInit 0`: the head's
start value), the two spawns (`sw`; a failure is the result), the two joins, the acquire load of
the head, then `tail`, the reads of `next`; the frees, and `fin`, the match on the function's
exit. -/
def mainOf [Enc AV] (sw : Ptr → Tgt) (avInit : BitVec 32 → Result AV)
    (ret : Except ErrName (BitVec 32) → E) (tail : Ptr → BitVec 32 → CM Tgt σ E)
    (fin : E → ConcM Tgt (Except ErrName (BitVec 32))) (init : Ptr → Ptr → Ptr → σ)
    (sOf c1Of c2Of : σ → Ptr) : ConcM Tgt (Except ErrName (BitVec 32)) := do
  let s0 ← Zig.allocStack 16 4
  let s1 ← Zig.allocStack 16 8
  let s2 ← Zig.allocStack 16 8
  let e ← StateT.run' ((do
      let l ← get
      let a ← callRC (avInit (0 : BitVec 32))
      Zig.store (α := AV) 4 (sOf l) a
      let pn ← callMC (ptrProject (sOf l) (·.add 4))
      Zig.store (α := BitVec 32) 4 pn (0 : BitVec 32)
      let p1 ← callMC (ptrProject pn (·.elem 4 (1 : BitVec 64)))
      Zig.store (α := BitVec 32) 4 p1 (0 : BitVec 32)
      let p2 ← callMC (ptrProject pn (·.elem 4 (2 : BitVec 64)))
      Zig.store (α := BitVec 32) 4 p2 (0 : BitVec 32)
      let l1 ← get
      Zig.store (α := Ptr) 8 (c1Of l1) (sOf l)
      let q1 ← callMC (ptrProject (c1Of l1) (·.add 8))
      Zig.store (α := BitVec 32) 4 q1 (1 : BitVec 32)
      let l2 ← get
      Zig.store (α := Ptr) 8 (c2Of l2) (sOf l)
      let q2 ← callMC (ptrProject (c2Of l2) (·.add 8))
      Zig.store (α := BitVec 32) 4 q2 (2 : BitVec 32)
      let t1 ← spawnC (sw (c1Of l1))
      match t1 with
      | .error _ => do
        let n ← callRC (unwrapErr t1)
        pure (ret (.error n))
      | .ok tid1 => do
        let t2 ← spawnC (sw (c2Of l2))
        match t2 with
        | .error _ => do
          let n ← callRC (unwrapErr t2)
          let _ ← joinC tid1
          pure (ret (.error n))
        | .ok tid2 => do
          let _ ← joinC tid1
          let _ ← joinC tid2
          let top ← Zig.atomicLoadC (n := 32) AtomicOrder.acquire 4 (sOf l)
          tail (sOf l) top) : CM Tgt σ E) (init s0 s1 s2)
  Zig.free s2
  Zig.free s1
  Zig.free s0
  fin e

end StackCode

/-- The lock-free stack's code in a program's generated code (module doc). -/
structure StackCode (Tgt : Type) where
  /-- A pusher's spawn target and its reader. -/
  sw : Ptr → Tgt
  pushOf : Tgt → Option Ptr
  hsw : ∀ p, pushOf (sw p) = some p := by intros; rfl
  /-- A pusher: its locals (the head it read) and exits (the return, the loop's end, its
  repeat). -/
  σp : Type
  [inhp : Inhabited σp]
  hOf : σp → BitVec 32
  setH : BitVec 32 → σp → σp
  Ep : Type
  pret : Ep
  pstop : Ep
  prep : Ep
  pagain : Ep → Bool
  pagain_rep : pagain prep = true := by rfl
  pagain_stop : pagain pstop = false := by rfl
  /-- The loop's body. -/
  pbody : Ptr → CM Tgt σp Ep
  pbody_eq : ∀ p, pbody p = StackCode.bodyOf hOf setH prep pstop p
  /-- The generated match after the loop: at the loop's end, the return. -/
  pk : Ep → CM Tgt σp Ep
  pk_stop : pk pstop = pure pret := by rfl
  /-- The generated match on a pusher's exit. -/
  pfin : Ep → ConcM Tgt Unit
  pfin_ret : pfin pret = pure () := by rfl
  push : Ptr → ConcM Tgt Unit
  push_eq : ∀ p, push p = StackCode.pusherOf setH pbody pagain pk pfin p
  /-- The spawn targets: a pusher's target runs the pusher. -/
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt p, pushOf tgt = some p → dispatch tgt = (fun _ => ()) <$> push p
  /-- The head's type (`atomic.Value(u32)`) and its start value, whose bytes are those of 0. -/
  AV : Type
  [encAV : Enc AV]
  avInit : BitVec 32 → Result AV
  av0 : AV
  avInit_zero : avInit 0#32 = pure av0
  av0_bytes : Enc.encode av0 = Enc.encode (0 : BitVec 32)
  /-- `main`: its locals (with the three blocks' pointers) and its return. -/
  σ : Type
  init : Ptr → Ptr → Ptr → σ
  sOf : σ → Ptr
  c1Of : σ → Ptr
  c2Of : σ → Ptr
  s_init : ∀ a b c, sOf (init a b c) = a := by intros; rfl
  c1_init : ∀ a b c, c1Of (init a b c) = b := by intros; rfl
  c2_init : ∀ a b c, c2Of (init a b c) = c := by intros; rfl
  E : Type
  ret : Except ErrName (BitVec 32) → E
  /-- `main`'s end, after the load of the head: the reads of `next`, through item pointers, or
  from the loaded `Stack` of a type `Stk` that decodes as one (`StackDec`). -/
  tail : Ptr → BitVec 32 → CM Tgt σ E
  tail_eq : tail = StackCode.tailPtrOf ret ∨
    ∃ (Stk : Type) (_ : Enc Stk) (nextOf : Stk → Vector (BitVec 32) 3),
      StackDec Stk nextOf ∧ tail = StackCode.tailValOf nextOf ret
  /-- The generated match on `main`'s exit. -/
  fin : E → ConcM Tgt (Except ErrName (BitVec 32))
  fin_ret : ∀ v, fin (ret v) = pure v := by intros; rfl
  main : ConcM Tgt (Except ErrName (BitVec 32))
  main_eq : main = StackCode.mainOf sw avInit ret tail fin init sOf c1Of c2Of

end Stack
end Atomics
