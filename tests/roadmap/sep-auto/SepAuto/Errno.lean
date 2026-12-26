import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Os.Mmap
import ZigLean.Sep.Os.Errno
import ZigLean.Sep.Thread.ThreadOwned

/-!
# The program's accesses to `errno` (`ZigLean/Sep/Os/Errno.lean`, premise OSK-02)

`Os.errnoPtr` gives the fact `errnoAt p t`: `p` is the running thread's cell. `fsym` walks a store
through it, which keeps every assertion, and a load, which returns some value: in sequential code,
in a thread, in a concurrent function and in a step of a protocol. Rejected (mutations): a cell that
keeps its value, right after the store or across `mmap`; an access to another thread's cell; an
access without the running thread's token; a store of `undefined`.
-/

namespace SepAuto.Errno

open Zig Zig.FAssn Zig.Auto Zig.Conc Zig.Conc.Proto

/-- The shape of `nomem` (`lib/c/malloc.zig`, Zig 0.17.1) with macOS's `__error`: `ENOMEM` in `errno`,
then `null`. The translated function, with musl's `__errno_location`, is in
`tests/roadmap/c-libc/Errno.lean`. -/
def nomem : MemM (Option Ptr) := do
  let p ← Os.Darwin.__error
  Zig.store 4 p (12 : BitVec 32)
  pure none

theorem nomem_spec (t : ThreadId) : FTriple (cur t) nomem (fun x => ⟪x = none⟫ ⋆ cur t) := by
  unfold nomem
  fsym

/-- **Every assertion stays**: a value that the caller holds is the same after it. -/
theorem nomem_frame (t : ThreadId) (q : Ptr) (v : BitVec 64) :
    FTriple (up (pts q 8 v) ⋆ cur t) nomem (fun x => ⟪x = none⟫ ⋆ (up (pts q 8 v) ⋆ cur t)) := by
  unfold nomem
  fsym

/-- **In a thread**: the same walk by the same rules, with the locality of their steps. -/
theorem nomem_thread (t : ThreadId) : FTTriple (cur t) nomem (fun x => ⟪x = none⟫ ⋆ cur t) := by
  unfold nomem
  fsym

/-- A program that clears `errno`, maps memory and reads what the call left. -/
def mapped (os : Os.Target) (len : BitVec 64) : MemM (Except ErrName Slice × BitVec 32) := do
  let p ← Os.errnoPtr
  Zig.store 4 p (0 : BitVec 32)
  let r ← Os.mmap os none len os.protReadWrite os.mapPrivateAnonymous Os.noFd 0
  let e ← Zig.load (BitVec 32) 4 p
  pure (r, e)

/-- **The read after the call returns**, on every target, with the mapping or the error of `mmap`.
Nothing is said of the value. -/
theorem mapped_spec (os : Os.Target) (len : BitVec 64) (hlen : 0 < len.toNat) (t : ThreadId) :
    FTriple (cur t) (mapped os len) (fun x => fmmapPostC os.pageSize os.addrLimit len x.1 ⋆ cur t) := by
  unfold mapped
  fsym

theorem mapped_thread (os : Os.Target) (len : BitVec 64) (hlen : 0 < len.toNat) (t : ThreadId) :
    FTTriple (cur t) (mapped os len) (fun x => fmmapPostC os.pageSize os.addrLimit len x.1 ⋆ cur t) := by
  unfold mapped
  fsym

/-- With the address known, the accesses are total. -/
def swap (p : Ptr) (v : BitVec 32) : MemM (BitVec 32) := do
  let e ← Zig.load (BitVec 32) 4 p
  Zig.store 4 p v
  pure e

theorem swap_total (p : Ptr) (v : BitVec 32) (t : ThreadId) :
    FTotalTriple (cur t ⋆ errnoAt p t) (swap p v) (fun _ => cur t ⋆ errnoAt p t) := by
  unfold swap
  fsym

theorem swap_thread (p : Ptr) (v : BitVec 32) (t : ThreadId) :
    FTTotalTriple (cur t ⋆ errnoAt p t) (swap p v) (fun _ => cur t ⋆ errnoAt p t) := by
  unfold swap
  fsym

/-- **In a concurrent function.** -/
theorem swap_conc {Tgt : Type} (p : Ptr) (v : BitVec 32) (t : ThreadId) :
    CTriple (cur t ⋆ errnoAt p t) (ConcM.liftMem (swap p v) : ConcM Tgt (BitVec 32))
      (fun _ => cur t ⋆ errnoAt p t) := by
  unfold swap
  fsym

/-- **In a step of a protocol**: the thread's part keeps the fact, and `WP.liftMem_fownedCurS`
lends the token to the step. -/
theorem swap_wp {Tgt γ : Type} {P : Proto Tgt γ} (hP : P.Partial) {own : ThreadId → Res}
    {rO : Res} {m : Mem} {t : ThreadId} {G : ThreadId → γ} {n : Nat} (p : Ptr) (v : BitVec 32)
    {Q : BitVec 32 → (ThreadId → γ) → Mem → Nat → Prop} (ho : FOwned own rO m)
    (hc : m.current = t) (ht : t < m.threads.size) (hp : errnoAt p t (own t))
    (hq : ∀ e m' r', FOwned (upd own t r') rO m' → errnoAt p t r' → Q e G m' n) :
    P.WP t (ConcM.liftMem (swap p v) : ConcM Tgt (BitVec 32)) Q G m n :=
  WP.liftMem_fownedCurS (Pa := errnoAt p t) (Qa := fun _ => errnoAt p t)
    (by unfold swap; fsym) ho hc ht hp (fun e m' r' _ _ ho' hr _ => hq e m' r' ho' hr) (.inl hP)

/-! ## Mutations: rejected -/

set_option linter.unusedVariables false in
/-- **The cell does not keep its value across `mmap`.** The claim is false: `tests/roadmap/os-mmap/Check.lean`
runs such a program and reads the call's value. -/
example (os : Os.Target) (len : BitVec 64) (hlen : 0 < len.toNat) (t : ThreadId) : True := by
  fail_if_success
    have : FTriple (cur t) (mapped os len)
        (fun x => ⟪x.2 = 0⟫ ⋆ (fmmapPostC os.pageSize os.addrLimit len x.1 ⋆ cur t)) := by
      unfold mapped; fsym
  trivial

set_option linter.unusedVariables false in
/-- No assertion names the value, so none is known right after the store either. -/
example (p : Ptr) (v : BitVec 32) (t : ThreadId) : True := by
  fail_if_success
    have : FTotalTriple (cur t ⋆ errnoAt p t)
        (do Zig.store 4 p v; Zig.load (BitVec 32) 4 p : MemM (BitVec 32))
        (fun x => ⟪x = v⟫ ⋆ (cur t ⋆ errnoAt p t)) := by fsym
  trivial

set_option linter.unusedVariables false in
/-- **Another thread's cell**: no rule. -/
example (p : Ptr) (v : BitVec 32) (t u : ThreadId) (h : t ≠ u) : True := by
  fail_if_success
    have : FTTriple (cur t ⋆ errnoAt p u) (swap p v) (fun _ => cur t ⋆ errnoAt p u) := by
      unfold swap; fsym
  trivial

set_option linter.unusedVariables false in
/-- Without the running thread's token the cell may be another thread's: no rule. -/
example (p : Ptr) (v : BitVec 32) (t : ThreadId) : True := by
  fail_if_success
    have : FTTriple (errnoAt p t) (swap p v) (fun _ => errnoAt p t) := by unfold swap; fsym
  trivial

set_option linter.unusedVariables false in
/-- A store of `undefined` would end the fact that the cell holds a value: no rule. -/
example (p : Ptr) (t : ThreadId) : True := by
  fail_if_success
    have : FTotalTriple (cur t ⋆ errnoAt p t) (Zig.storeBytes p 4 (Array.replicate 4 .undef))
        (fun _ => cur t ⋆ errnoAt p t) := by fsym
  trivial

end SepAuto.Errno
