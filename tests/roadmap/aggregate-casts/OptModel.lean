import AggregateCasts.OptPointers

/-! L07: the translated optional-pointer conversions of `AggregateCasts.OptPointers` (the 0.17.1
export of `opt_pointers.zig`; the 0.16.0, 0.15.2 and 0.14.1 exports translate to the same text
apart from the profile header) against `opt_probe.zig` and `opt_panic.zig` run natively.

    lake env lean --run tests/roadmap/aggregate-casts/OptModel.lean

The model prints one line per case, `<case> <value>`, or `<case> panic` when the function throws
`.panic` (Zig's safety panic). `check.sh` requires them to equal the retained native output of
every version (`opt-native/<version>.txt`), and `check.sh --native VERSION` requires a fresh
native run to equal that file. `opt-native/wrong.txt` lists results of wrong models, which must
differ from it. -/

open AggregateCasts.OptPointers Zig

def runMem {α : Type} (x : MemM α) : Result α := do
  let (v, _) ← x.run (mem0 .fresh)
  pure v

def valueLine (name : String) (r : Result String) : String :=
  match r.run with
  | some (.ok v) => s!"{name} {v}"
  | some (.error .panic) => s!"{name} panic"
  | some (.error e) => s!"{name} error {repr e}"
  | none => s!"{name} none"

/-- A pointer to a `u32` (aligned, nonzero address), as `&x` in the probe. -/
def x : Ptr := ⟨none, 0x1000⟩

/-- A `?*u8` at a misaligned address for `u32` (the probe's `@ptrFromInt(0x1001)`). -/
def misaligned : Ptr := ⟨none, 0x1001⟩

def modelLines : List String := [
  valueLine "opt_null_addr" (runMem do pure (toString (← optAddr none).toNat)),
  valueLine "opt_from_zero_null" (runMem do pure (toString ((← optFromAddr 0) == none))),
  valueLine "opt_from_addr" (runMem do pure (toString (← optAddr (← optFromAddr 0x1000)).toNat)),
  valueLine "opt_unwrap_same" (runMem do
    pure (toString ((← ptrAddr (← optUnwrap (some x))) == (← ptrAddr x)))),
  valueLine "opt_wrap_addr_same" (runMem do
    pure (toString ((← optAddr (← ptrWrap x)).toNat == (← ptrAddr x).toNat))),
  valueLine "opt_align_unwrap_same" (runMem do
    pure (toString ((← ptrAddr (← optAlignUnwrap (some x))) == (← ptrAddr x)))),
  valueLine "opt_panic_misaligned_from" (runMem do let _ ← optFromAddr 0x1001; pure "returned"),
  valueLine "opt_panic_null_unwrap" (runMem do let _ ← optUnwrap none; pure "returned"),
  valueLine "opt_panic_null_align_unwrap" (runMem do let _ ← optAlignUnwrap none; pure "returned"),
  valueLine "opt_panic_misaligned_align_unwrap" (runMem do
    let _ ← optAlignUnwrap (some misaligned); pure "returned")]

def main : IO Unit :=
  modelLines.forM IO.println
