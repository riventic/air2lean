import ZigLean.Sep.Fsym.AutoAll

/-!
# Host requests in a thread (`ZigLean/Sep/Os/EnvHostThread.lean`)

The generated calls of `write`, `read` and `close` in a concurrent program: the claim of the
buffer's block (EXT-04), then the request. `fsym` walks them in a thread with the sequential host
rules and their locality, for any host that meets ENV-01's contract. Without the host fragment, or
with a write claim of a `const` global, there is no walk.
-/

namespace SepAuto.EnvHostThread

open Zig Zig.FAssn Zig.Env Zig.Env.Linux

variable {H : Host} {errs : List IoError} {fd : BitVec 32} {h : Handle} {q : Ptr} {A : Nat}
  {b : BlockId} {x : UInt8}

/-- **A request with a buffer it reads, then `close`**: the host after both, the buffer unchanged. -/
theorem write_close (hC : Contract H.ops errs) (hfd : handle? fd = some h)
    (ho : H.ops.isOpen H.env h = true) (hb : q.block = some b) (h0 : q.off = 0) :
    FTTriple (hostOwn H ⋆ (up (bytesAt q A 1 .stack (received [x])) ⋆ bext b 1 .stack))
      ((External.claim q .read *> Env.Linux.write (fd, q, 1)) >>= fun _ => Env.Linux.close fd)
      (fun v => ⟪v = 0⟫ ⋆ (hostOwn ((H.afterWrite h (offered [x] q q 1)).2.afterClose h) ⋆
        (up (bytesAt q A 1 .stack (received [x])) ⋆ bext b 1 .stack))) := by
  have ho' : (H.afterWrite h (offered [x] q q (1#64).toNat)).2.ops.isOpen
      (H.afterWrite h (offered [x] q q (1#64).toNat)).2.env h = true := by
    rw [Host.afterWrite_ops, Host.afterWrite_isOpen hC ho]; exact ho
  fsym

set_option linter.unusedVariables false

/-- Rejected: a request without the host fragment, and the write claim of a `const` global. -/
example (hC : Contract H.ops errs) (hfd : handle? fd = some h)
    (ho : H.ops.isOpen H.env h = true) (hb : q.block = some b) (h0 : q.off = 0) : True := by
  fail_if_success
    have : FTTriple (up (bytesAt q A 1 .stack (received [x])) ⋆ bext b 1 .stack)
        (Env.Linux.close fd) (fun _ => up (bytesAt q A 1 .stack (received [x])) ⋆
          bext b 1 .stack) := by
      fsym
  fail_if_success
    have : FTTriple (up (bytesAt q A 1 .constGlobal (received [x])) ⋆ bext b 1 .constGlobal)
        (External.claim q .write) (fun _ => up (bytesAt q A 1 .constGlobal (received [x])) ⋆
          bext b 1 .constGlobal) := by
      fsym
  trivial

/-- The read claim of a `const` global records nothing and passes. -/
theorem claim_const (hb : q.block = some b) (h0 : q.off = 0) :
    FTTriple (up (bytesAt q A 1 .constGlobal (received [x])) ⋆ bext b 1 .constGlobal)
      (External.claim q .read) (fun _ => up (bytesAt q A 1 .constGlobal (received [x])) ⋆
        bext b 1 .constGlobal) := by
  fsym

end SepAuto.EnvHostThread
