import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Sync.StructRest

/-!
# A client's struct before its protocol starts (`StructLo.BlkOk.of_fowned`)

`main` allocates its shared struct, stores its fields and only then starts the protocol, so the
struct's block (`S.BlkOk m`, the premise of a field pointer, `StructLo.proj`, and of the free,
`StructLo.BlkOk.freeable`) comes from the extent that `main` owns. The rule holds for every layout
`S`, in any block and of any size, with the extent anywhere in the thread's part (the planner finds
it).

* `blk_owned`: any layout; `blk_apart`: the extent beside the struct's bytes in two parts, with no
  plain mode; `field_owned`: a field pointer of a layout given by a definition.
* Rejected: an extent smaller than the struct, another block's extent, an extent of another kind,
  the bytes with no extent, an extent that is no part of the thread's.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

namespace SepAuto.StructStart

/-- A struct of 24 bytes in block `b`, with no futex word in the protocol's rest. -/
def box (b : BlockId) : StructLo where
  size := 24
  align := 8
  io := 16
  b := b
  W _ := False
  dec _ := instDecidableFalse
  w_in _ h := h.elim

variable {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ) (m : Mem) (k : Nat)
  (own : ThreadId → Res) (r rO : Res) (A : Nat) (bs cs : Array Byte)

/-- **The struct's block from the owned extent**, for every layout, thread and block. -/
theorem blk_owned (S : StructLo) (_ho : FOwned (upd own t r) rO m) (_hc : m.current = t)
    (_ht : t < m.threads.size)
    (_hp : ((up (bytesAt S.ptr A S.size .stack bs) ⋆ bext S.b S.size .stack) ⋆ plain) r) :
    P.WP t (pure ()) (fun _ _ m' _ => S.BlkOk m') G m k := by
  fsym [StructLo.BlkOk.of_fowned]

/-- The extent between the struct's bytes in two parts, in a thread with no plain mode. -/
theorem blk_apart (S : StructLo) (_ho : FOwned (upd own t r) rO m) (_hc : m.current = t)
    (_ht : t < m.threads.size)
    (_hp : (up (bytesAt S.ptr A S.size .stack bs) ⋆ (bext S.b S.size .stack ⋆
      up (bytesAt (S.ptr.add S.io) A S.size .stack cs))) r) :
    P.WP t (pure ()) (fun _ _ m' _ => S.BlkOk m') G m k := by
  fsym [StructLo.BlkOk.of_fowned]

/-- **A field pointer of the struct before the protocol starts**: the premise of `StructLo.proj`
at a layout given by a definition, whose size and block the extent states as values. -/
theorem field_owned (b : BlockId) (_ho : FOwned (upd own t r) rO m) (_hc : m.current = t)
    (_ht : t < m.threads.size)
    (_hp : ((up (bytesAt ⟨some b, 0⟩ A 24 .stack bs) ⋆ bext b 24 .stack) ⋆ plain) r) :
    P.WP t (ConcM.liftMem (ptrProject ⟨some b, 0⟩ (·.add 16)))
      (fun p _ m' _ => p = (⟨some b, 0⟩ : Ptr).add 16 ∧ (box b).BlkOk m') G m k := by
  fsym [WP.liftMem_pure (StructLo.proj (S := box b) _ _) rfl, StructLo.BlkOk.of_fowned]

/-! ## Rejected attempts

`blk_box` is the accepted goal; each case changes only the hypothesis about the thread's part. -/

/-- The accepted goal of the cases below: `box b` from its extent. -/
theorem blk_box (b : BlockId) (_ho : FOwned (upd own t r) rO m) (_hc : m.current = t)
    (_ht : t < m.threads.size)
    (_hp : ((up (bytesAt ⟨some b, 0⟩ A 24 .stack bs) ⋆ bext b 24 .stack) ⋆ plain) r) :
    P.WP t (pure ()) (fun _ _ m' _ => (box b).BlkOk m') G m k := by
  fsym [StructLo.BlkOk.of_fowned]

include P t G m k in
/-- A block that is too small for the struct. -/
theorem blk_small (b : BlockId) (_ho : FOwned (upd own t r) rO m) (_hc : m.current = t)
    (_ht : t < m.threads.size)
    (_hp : ((up (bytesAt ⟨some b, 0⟩ A 16 .stack bs) ⋆ bext b 16 .stack) ⋆ plain) r) : True := by
  fail_if_success
    have : P.WP t (pure ()) (fun _ _ m' _ => (box b).BlkOk m') G m k := by
      fsym [StructLo.BlkOk.of_fowned]
  trivial

include P t G m k in
/-- The extent of another block. -/
theorem blk_other (b c : BlockId) (_hbc : b ≠ c) (_ho : FOwned (upd own t r) rO m)
    (_hc : m.current = t) (_ht : t < m.threads.size)
    (_hp : ((up (bytesAt ⟨some c, 0⟩ A 24 .stack bs) ⋆ bext c 24 .stack) ⋆ plain) r) : True := by
  fail_if_success
    have : P.WP t (pure ()) (fun _ _ m' _ => (box b).BlkOk m') G m k := by
      fsym [StructLo.BlkOk.of_fowned]
  trivial

include P t G m k in
/-- The extent of a heap block: the struct is on the stack. -/
theorem blk_heap (b : BlockId) (_ho : FOwned (upd own t r) rO m) (_hc : m.current = t)
    (_ht : t < m.threads.size)
    (_hp : ((up (bytesAt ⟨some b, 0⟩ A 24 .heap bs) ⋆ bext b 24 .heap) ⋆ plain) r) : True := by
  fail_if_success
    have : P.WP t (pure ()) (fun _ _ m' _ => (box b).BlkOk m') G m k := by
      fsym [StructLo.BlkOk.of_fowned]
  trivial

include P t G m k in
/-- The struct's bytes with no extent: the thread does not own the block. -/
theorem blk_not_owned (b : BlockId) (_ho : FOwned (upd own t r) rO m) (_hc : m.current = t)
    (_ht : t < m.threads.size)
    (_hp : (up (bytesAt ⟨some b, 0⟩ A 24 .stack bs) ⋆ plain) r) : True := by
  fail_if_success
    have : P.WP t (pure ()) (fun _ _ m' _ => (box b).BlkOk m') G m k := by
      fsym [StructLo.BlkOk.of_fowned]
  trivial

include P t G m k in
/-- The extent in a resource that is not the thread's part. -/
theorem blk_no_part (b : BlockId) (r' : Res) (_ho : FOwned (upd own t r) rO m)
    (_hc : m.current = t) (_ht : t < m.threads.size)
    (_hp : ((up (bytesAt ⟨some b, 0⟩ A 24 .stack bs) ⋆ bext b 24 .stack) ⋆ plain) r') : True := by
  fail_if_success
    have : P.WP t (pure ()) (fun _ _ m' _ => (box b).BlkOk m') G m k := by
      fsym [StructLo.BlkOk.of_fowned]
  trivial

end SepAuto.StructStart
