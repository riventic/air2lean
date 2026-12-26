import ZigLean.Sep.Fsym.AutoAll

/-!
# Host requests in a thread (`ZigLean/Sep/Os/EnvHostThread.lean`)

The generated calls of `write`, `read` and `close` in a concurrent program: the claim of the
buffer's block (EXT-04), then the request. `fsym` walks them in a thread with the sequential host
rules and their locality, for any host that meets ENV-01's contract. Without the host fragment, or
with a write claim of a `const` global, there is no walk.

The same for the host shared between its files (`ZigLean/Sep/Os/EnvFiles.lean`): a close takes the
token of its file, and no other one.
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

include A x in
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

/-! ## The host's files -/

variable {γ : Nat} {fd' : BitVec 32} {l l' : FileLog}

/-- **Two open files, the second closed first**: each close takes its own token. -/
theorem close_two :
    FTTotalTriple (hostFiles errs γ ⋆ openFile γ fd l ⋆ openFile γ fd' l')
      (Env.Linux.close fd' >>= fun _ => Env.Linux.close fd)
      (fun v => ⟪v = 0⟫ ⋆ (hostFiles errs γ ⋆ closedFile γ fd l ⋆ closedFile γ fd' l')) := by
  fsym

/-- **From the host to a closed file**: a program that holds a host with an open descriptor. -/
theorem share_close (hC : Contract H.ops errs) (h0 : 0 ≤ fd.toInt)
    (ho : H.ops.isOpen H.env fd.toNat = true) :
    FTotalTriple (hostOwn H) (Env.Linux.close fd)
      (fun _ => FAssn.ex fun γ => hostFiles errs γ ⋆ closedFile γ fd (fileLog fd.toNat H.log)) := by
  have hs := hostOwn_files (fds := [fd]) hC ⟨by simp, fun x hx => by
    rw [List.mem_singleton.mp hx]; exact ⟨h0, ho⟩⟩
  simp only [openFiles, eachFile, List.map_cons, List.map_nil, Zig.sep_emp_eq] at hs
  refine .eupd hs (.ex fun γ => ?_)
  fsym

include errs fd fd' l l' γ in
/-- Rejected: the close of a file that is closed, and of a file with no token. -/
example : True := by
  fail_if_success
    have : FTTotalTriple (hostFiles errs γ ⋆ closedFile γ fd l) (Env.Linux.close fd)
        (fun _ => hostFiles errs γ ⋆ closedFile γ fd l) := by
      fsym
  fail_if_success
    have : FTTotalTriple (hostFiles errs γ ⋆ openFile γ fd' l') (Env.Linux.close fd)
        (fun _ => hostFiles errs γ ⋆ openFile γ fd' l') := by
      fsym
  trivial

end SepAuto.EnvHostThread
