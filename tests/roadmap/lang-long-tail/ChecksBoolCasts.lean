import LangLongTail.BoolCasts

/-! L09: the 65- and 129-lane results of `bool_casts.zig` (`ModelBoolCasts.lean`), kernel-checked
on the translation of every version: `check.sh` elaborates this file against each retained
translation. The values are the ones the stock compilers printed (`native/bool_casts-*.txt`).

Each theorem is a kernel-run witness (docs/proof-automation.md): six single passes of `zig_run`
reach every loop, `Zig.loop_eq_unroll 300` rewrites each loop to 300 unrolled iterations (more
than the 129 + 1 a loop here runs), and the kernel runs the result. A plain `decide +kernel`
cannot run a loop, a `partial_fixpoint`. The 257-lane results are checked only by the compiled
run of `ModelBoolCasts.lean` against the native lines: a 257-lane witness of the same shape takes
5 GB (`fromInt257`) to more than 6 GB (`toInt257`) to elaborate. -/

open BoolCasts Zig

/-- The result of `r` run from the program's start memory (as in `ModelBoolCasts.lean`). -/
def memoryValue {α : Type} (r : MemM α) : Option α :=
  ((r.run (mem0 .fresh)).run.bind Except.toOption).map Prod.fst

-- The unfolded 129-lane vector literals are deeper than the default limit.
set_option maxRecDepth 8000

theorem toInt65_0 : (memoryValue (toInt65 0 0)).map BitVec.toNat = some 17043 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel
theorem toInt129_0 : (memoryValue (toInt129 0 0)).map BitVec.toNat = some 141401 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel
theorem fromInt65_0 : (memoryValue (fromInt65 0 0)).map BitVec.toNat = some 0 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel
theorem fromInt129_0 : (memoryValue (fromInt129 0 0)).map BitVec.toNat = some 0 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel
theorem toInt65_1 : (memoryValue (toInt65 0xffffffffffffffff 0)).map BitVec.toNat = some 72397 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel
theorem toInt129_1 : (memoryValue (toInt129 0xffffffffffffffff 0)).map BitVec.toNat = some 213396 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel
theorem fromInt65_1 : (memoryValue (fromInt65 0xffffffffffffffff 0)).map BitVec.toNat = some 89440 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel
theorem fromInt129_1 : (memoryValue (fromInt129 0xffffffffffffffff 0)).map BitVec.toNat = some 106081 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel
theorem toInt65_2 : (memoryValue (toInt65 0x0123456789abcdef 0xfedcba9876543210)).map BitVec.toNat =
    some 53527 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel
theorem toInt129_2 : (memoryValue (toInt129 0x0123456789abcdef 0xfedcba9876543210)).map BitVec.toNat =
    some 413258 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel
theorem fromInt65_2 : (memoryValue (fromInt65 0x0123456789abcdef 0xfedcba9876543210)).map BitVec.toNat =
    some 28752 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel
theorem fromInt129_2 : (memoryValue (fromInt129 0x0123456789abcdef 0xfedcba9876543210)).map BitVec.toNat =
    some 400993 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel
