import CLibc.Gen
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Os.Errno

/-! `nomem` of Zig 0.17.1's `lib/c/malloc.zig`, the function by which its `malloc`, `calloc` and
`realloc` report a failure: `ENOMEM` into the calling thread's `errno`, then a null pointer. Proved on
its translation, with the pointer that musl's `__errno_location` returns (premise OSK-02,
`ZigLean/Sep/Os/Errno.lean`). -/

namespace CLibc.ErrnoProof

open Zig Zig.FAssn CLibc

/-- `nomem` returns null and changes nothing that its caller owns or knows. Partial: the first use of
`errno` in a thread makes its cell, for which the stack may have no room. -/
theorem nomem_spec (t : ThreadId) :
    FTriple (cur t) zigc_c_malloc_nomem (fun r => ⟪r = none⟫ ⋆ cur t) := by
  unfold zigc_c_malloc_nomem
  fsym

/-- The same in any thread of a concurrent program. -/
theorem nomem_thread (t : ThreadId) :
    FTTriple (cur t) zigc_c_malloc_nomem (fun r => ⟪r = none⟫ ⋆ cur t) := by
  unfold zigc_c_malloc_nomem
  fsym

end CLibc.ErrnoProof
