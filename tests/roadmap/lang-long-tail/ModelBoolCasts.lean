import LangLongTail.BoolCasts

/-! L09: the translated `bool_casts.zig` against `probe_bool_casts.zig`'s native output.

    lake env lean --run tests/roadmap/lang-long-tail/ModelBoolCasts.lean <native output>

(with the compiled `LangLongTail.BoolCasts` of a version on `LEAN_PATH`, as `check.sh` does)
prints the probe's lines from the translation: `@bitCast` between `@Vector(n, bool)` and `uN`
at 65, 129 and 257 lanes, both ways, as a checksum that weighs lane or bit `i` by `(i + 1)^2`.
It fails unless the native file has exactly these lines (the stock compilers' output, LLVM
backend: x86_64-linux 0.14.1–0.17.1, Debug and ReleaseSafe; aarch64-macos 0.17.1).

The theorems are the 65- and 129-lane results, kernel-checked on the translation of every version
(`check.sh` elaborates this file against each). They are kernel-run witnesses
(docs/proof-automation.md): each loop is rewritten to its unrolling (`Zig.loop_eq_unroll`), which
the kernel runs; a plain `decide +kernel` cannot run a loop, a `partial_fixpoint`. The 257-lane
results are checked only by the compiled run of `modelLines` against the native lines: a
257-lane witness of the same shape takes 5 GB (`fromInt257`) to more than 6 GB (`toInt257`) to
elaborate. -/

open BoolCasts Zig

/-- The result of `r` run from the program's start memory (the functions hold their lanes in memory). -/
def memoryValue {α : Type} (r : MemM α) : Option α :=
  ((r.run (mem0 .fresh)).run.bind Except.toOption).map Prod.fst

def hexNat (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

-- Each witness: 6 single passes of `zig_run` reach every loop (`loop_eq_unroll` rewrites it to
-- 300 unrolled iterations, more than the 129 + 1 a loop here runs), then the kernel runs it.
set_option maxRecDepth 8000 in
theorem toInt65_0 : (memoryValue (toInt65 0 0)).map BitVec.toNat = some 17043 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel
set_option maxRecDepth 8000 in
theorem toInt129_0 : (memoryValue (toInt129 0 0)).map BitVec.toNat = some 141401 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel
set_option maxRecDepth 8000 in
theorem fromInt65_0 : (memoryValue (fromInt65 0 0)).map BitVec.toNat = some 0 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel
set_option maxRecDepth 8000 in
theorem fromInt129_0 : (memoryValue (fromInt129 0 0)).map BitVec.toNat = some 0 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel
set_option maxRecDepth 8000 in
theorem toInt65_1 : (memoryValue (toInt65 0xffffffffffffffff 0)).map BitVec.toNat = some 72397 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel
set_option maxRecDepth 8000 in
theorem toInt129_1 : (memoryValue (toInt129 0xffffffffffffffff 0)).map BitVec.toNat = some 213396 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel
set_option maxRecDepth 8000 in
theorem fromInt65_1 : (memoryValue (fromInt65 0xffffffffffffffff 0)).map BitVec.toNat = some 89440 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel
set_option maxRecDepth 8000 in
theorem fromInt129_1 : (memoryValue (fromInt129 0xffffffffffffffff 0)).map BitVec.toNat = some 106081 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel
set_option maxRecDepth 8000 in
theorem toInt65_2 : (memoryValue (toInt65 0x0123456789abcdef 0xfedcba9876543210)).map BitVec.toNat =
    some 53527 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel
set_option maxRecDepth 8000 in
theorem toInt129_2 : (memoryValue (toInt129 0x0123456789abcdef 0xfedcba9876543210)).map BitVec.toNat =
    some 413258 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel
set_option maxRecDepth 8000 in
theorem fromInt65_2 : (memoryValue (fromInt65 0x0123456789abcdef 0xfedcba9876543210)).map BitVec.toNat =
    some 28752 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel
set_option maxRecDepth 8000 in
theorem fromInt129_2 : (memoryValue (fromInt129 0x0123456789abcdef 0xfedcba9876543210)).map BitVec.toNat =
    some 400993 := by
  iterate 6 (try simp (config := { singlePass := true, unfoldPartialApp := true })
    only [Zig.loop_eq_unroll 300, zig_run])
  decide +kernel

def decimal (r : Option (BitVec 64)) : String :=
  match r with
  | some v => toString v.toNat
  | none => "model-error"

def modelLines : List String :=
  [(0, 0), (0xffffffffffffffff, 0), (0x0123456789abcdef, 0xfedcba9876543210)].flatMap
    fun ((a, b) : Nat × Nat) =>
      let a' := BitVec.ofNat 64 a
      let b' := BitVec.ofNat 64 b
      [("toInt65", memoryValue (toInt65 a' b')), ("toInt129", memoryValue (toInt129 a' b')),
       ("toInt257", memoryValue (toInt257 a' b')), ("fromInt65", memoryValue (fromInt65 a' b')),
       ("fromInt129", memoryValue (fromInt129 a' b')),
       ("fromInt257", memoryValue (fromInt257 a' b'))].map
        fun (name, r) => s!"{name} {hexNat a} {hexNat b} {decimal r}"

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: ModelBoolCasts.lean <native output>"; return 2
  let native := (← IO.FS.lines path).toList.filter (· ≠ "")
  if native == modelLines then
    IO.println s!"bool_casts: {modelLines.length} native lines match the model"
    return 0
  IO.eprintln "bool_casts: the native output differs from the model"
  for m in modelLines do IO.eprintln s!"  model:  {m}"
  for n in native do IO.eprintln s!"  native: {n}"
  return 1
