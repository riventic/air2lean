import LangLongTail.BoolCasts

/-! L09: the translated `bool_casts.zig` against `probe_bool_casts.zig`'s native output.

    lake env lean --run tests/roadmap/lang-long-tail/ModelBoolCasts.lean <native output>

(with the compiled `LangLongTail.BoolCasts` of a version on `LEAN_PATH`, as `check.sh` does)
prints the probe's lines from the translation: `@bitCast` between `@Vector(n, bool)` and `uN`
at 65, 129 and 257 lanes, both ways, as a checksum that weighs lane or bit `i` by `(i + 1)^2`.
The theorems are the same results, kernel-checked on the translation: they hold for every
version's translation (`check.sh` elaborates this file against each), with the results that the
stock compilers printed (LLVM backend: x86_64-linux 0.14.1–0.17.1, Debug and ReleaseSafe;
aarch64-macos 0.17.1). It fails unless the native file has exactly these lines. Two results are not
kernel-checked: `fromInt129` and `fromInt257` with a nonzero second word (lanes 64–127 set from the
integer) evaluate to the native value (`modelLines`), but `decide +kernel` gets stuck on them
(every `fromInt` run with lanes 64–127 set does, at every version; the cause is open: see the PR). -/

open BoolCasts Zig

/-- The result of `r` run from the program's start memory (the functions hold their lanes in memory). -/
def memoryValue {α : Type} (r : MemM α) : Option α :=
  ((r.run (mem0 .fresh)).run.bind Except.toOption).map Prod.fst

def hexNat (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

theorem toInt65_0 : (memoryValue (toInt65 0 0)).map BitVec.toNat = some 17043 := by decide +kernel
theorem toInt129_0 : (memoryValue (toInt129 0 0)).map BitVec.toNat = some 141401 := by decide +kernel
theorem toInt257_0 : (memoryValue (toInt257 0 0)).map BitVec.toNat = some 1151462 := by decide +kernel
theorem fromInt65_0 : (memoryValue (fromInt65 0 0)).map BitVec.toNat = some 0 := by decide +kernel
theorem fromInt129_0 : (memoryValue (fromInt129 0 0)).map BitVec.toNat = some 0 := by decide +kernel
theorem fromInt257_0 : (memoryValue (fromInt257 0 0)).map BitVec.toNat = some 0 := by decide +kernel
theorem toInt65_1 : (memoryValue (toInt65 0xffffffffffffffff 0)).map BitVec.toNat = some 72397 := by
  decide +kernel
theorem toInt129_1 : (memoryValue (toInt129 0xffffffffffffffff 0)).map BitVec.toNat = some 213396 := by
  decide +kernel
theorem toInt257_1 : (memoryValue (toInt257 0xffffffffffffffff 0)).map BitVec.toNat = some 2260315 := by
  decide +kernel
theorem fromInt65_1 : (memoryValue (fromInt65 0xffffffffffffffff 0)).map BitVec.toNat = some 89440 := by
  decide +kernel
theorem fromInt129_1 : (memoryValue (fromInt129 0xffffffffffffffff 0)).map BitVec.toNat = some 106081 := by
  decide +kernel
theorem fromInt257_1 : (memoryValue (fromInt257 0xffffffffffffffff 0)).map BitVec.toNat = some 1825985 := by
  decide +kernel
theorem toInt65_2 : (memoryValue (toInt65 0x0123456789abcdef 0xfedcba9876543210)).map BitVec.toNat =
    some 53527 := by decide +kernel
theorem toInt129_2 : (memoryValue (toInt129 0x0123456789abcdef 0xfedcba9876543210)).map BitVec.toNat =
    some 413258 := by decide +kernel
theorem toInt257_2 : (memoryValue (toInt257 0x0123456789abcdef 0xfedcba9876543210)).map BitVec.toNat =
    some 3053611 := by decide +kernel
theorem fromInt65_2 : (memoryValue (fromInt65 0x0123456789abcdef 0xfedcba9876543210)).map BitVec.toNat =
    some 28752 := by decide +kernel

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
