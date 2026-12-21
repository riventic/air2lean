import EncExactness.V0_15_2.OptError

/-! `opt_error.zig` from the translation of one Zig version's export
(`EncExactness.V0_15_2.OptError`): kernel-checked results, then `main` prints the lines of
`opt_error_native.zig`'s cases (`unspecified` matches any native value). Up to 0.16.0 the LLVM
backend stores and loads a `?E` and an `E!void` as the error integer, as it stores an `E`, so a
`?E` read through its payload pointer is the stored error. It is written for Zig 0.16.0; the
modules of 0.14.1 and 0.15.2 are that one with the version renamed (`check.sh`,
`scripts/fixtures.py instance`). Zig 0.17.1 has no module: its LLVM backend sign-extends a `?E`
where it zero-extends an `E`, its ReleaseSafe code compares the two bytes (`sameOptAndErr: 0x0`,
`expected/opt-error-0.17.1-*-ReleaseSafe.txt`), and the translator rejects the file
(`checkErrIntStorage`, docs/architecture-audit/enc-exactness.md, row `?E`). -/

open Zig EncExactness.V0_15_2.OptError

namespace EncExactness.V0_15_2.OptErrorModel

/-- The result of running `f` from the translation's initial memory. -/
def result {α : Type} (f : MemM α) : Option (Except Error α) :=
  ((f.run (mem0 .fresh)).run).map (·.map Prod.fst)

/-- An error stored as a `?E` and as an `E` reads back equal through `*E`. -/
theorem sameOptAndErr_true : result (sameOptAndErr "E39") = some (.ok true) := by decide +kernel

/-- An error stored as an `E!void` reads back as that error. -/
theorem unionRoundTrip_true :
    result (do unionRoundTrip (← allocStack 1 1) "E39") = some (.ok true) := by
  decide +kernel

def fmt : Option (Except Zig.Error Bool) → String
  | some (.ok b) => if b then "0x1" else "0x0"
  | some (.error .unspecified) => "unspecified"
  | some (.error e) => s!"error {repr e}"
  | none => "none"

def main : IO Unit := do
  -- The compilation's error numbering is not in a `build-obj` export: any code.
  IO.println "optErrorCode: unspecified"
  IO.println s!"sameOptAndErr: {fmt (result (sameOptAndErr "E39"))}"
  IO.println s!"unionRoundTrip: {fmt (result (do unionRoundTrip (← allocStack 1 1) "E39"))}"

end EncExactness.V0_15_2.OptErrorModel
