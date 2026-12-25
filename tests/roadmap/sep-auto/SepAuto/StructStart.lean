import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Sync.StructRest

/-!
# A client's struct before its protocol starts (`StructLo.BlkOk.of_fowned`)

`main` allocates its shared struct, stores its fields and only then starts the protocol, so the
struct's block (`S.BlkOk m`, the premise of a field pointer, `StructLo.proj`, and of the free,
`StructLo.BlkOk.freeable`) comes from the extent that `main` owns. The rule holds for every layout
`S`, at any block and of any size (ledger structlo-blkok-start).

* `blk_owned`: the rule from the owned extent, for any layout; `field_owned`: a field pointer of
  a layout given by a definition.
* Rejected: an extent smaller than the struct, another block's extent, the bytes with no extent,
  another thread's part.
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
  (own : ThreadId → Res) (r rO : Res) (A : Nat) (bs : Array Byte)

/-- **The struct's block from the owned extent**, for every layout, thread and block. -/
theorem blk_owned (S : StructLo) (_ho : FOwned (upd own t r) rO m) (_ht : t < m.threads.size)
    (_hp : ((up (bytesAt S.ptr A S.size .stack bs) ⋆ bext S.b S.size .stack) ⋆ plain) r) :
    P.WP t (pure ()) (fun _ _ m' _ => S.BlkOk m') G m k := by
  fsym

/-- **A field pointer of the struct before the protocol starts**: the premise of `StructLo.proj`
at a layout given by a definition, whose size and block the extent states as values. -/
theorem field_owned (b : BlockId) (_ho : FOwned (upd own t r) rO m) (_ht : t < m.threads.size)
    (_hp : ((up (bytesAt ⟨some b, 0⟩ A 24 .stack bs) ⋆ bext b 24 .stack) ⋆ plain) r) :
    P.WP t (ConcM.liftMem (ptrProject ⟨some b, 0⟩ (·.add 16)))
      (fun p _ m' _ => p = (⟨some b, 0⟩ : Ptr).add 16 ∧ (box b).BlkOk m') G m k := by
  fsym [WP.liftMem_pure (StructLo.proj (S := box b) _ _) rfl]

/-! ## Rejected attempts -/

/-- A block that is too small for the struct. -/
theorem blk_small (b : BlockId) (_ho : FOwned (upd own t r) rO m) (_ht : t < m.threads.size)
    (_hp : ((up (bytesAt ⟨some b, 0⟩ A 16 .stack bs) ⋆ bext b 16 .stack) ⋆ plain) r) : True := by
  fail_if_success
    have : P.WP t (pure ()) (fun _ _ m' _ => (box b).BlkOk m') G m k := by fsym
  trivial

/-- The extent of another block. -/
theorem blk_other (b c : BlockId) (_hbc : b ≠ c) (_ho : FOwned (upd own t r) rO m)
    (_ht : t < m.threads.size)
    (_hp : ((up (bytesAt ⟨some c, 0⟩ A 24 .stack bs) ⋆ bext c 24 .stack) ⋆ plain) r) : True := by
  fail_if_success
    have : P.WP t (pure ()) (fun _ _ m' _ => (box b).BlkOk m') G m k := by fsym
  trivial

/-- The struct's bytes with no extent: the thread does not own the block. -/
theorem blk_not_owned (b : BlockId) (_ho : FOwned (upd own t r) rO m) (_ht : t < m.threads.size)
    (_hp : (up (bytesAt ⟨some b, 0⟩ A 24 .stack bs) ⋆ plain) r) : True := by
  fail_if_success
    have : P.WP t (pure ()) (fun _ _ m' _ => (box b).BlkOk m') G m k := by fsym
  trivial

/-- The extent in a resource that is no thread's part in this memory. -/
theorem blk_no_part (b : BlockId) (r' : Res) (_ho : FOwned (upd own t r) rO m)
    (_ht : t < m.threads.size)
    (_hp : ((up (bytesAt ⟨some b, 0⟩ A 24 .stack bs) ⋆ bext b 24 .stack) ⋆ plain) r') : True := by
  fail_if_success
    have : P.WP t (pure ()) (fun _ _ m' _ => (box b).BlkOk m') G m k := by fsym
  trivial

end SepAuto.StructStart
