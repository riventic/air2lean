import Air2Lean.AsmIdentity
import Air2Lean.Air.Normalize

/-!
# The identity of an assembly definition (`Air2Lean/AsmIdentity.lean`)

    lake env lean --run tests/roadmap/asm-identity/Identity.lean

Two blocks share a generated definition only if everything that determines it is equal. Here: one
change of each field gives another key and another name, an uninterpreted block (`airAsm_<hash>`; no
allowlist entry is one today) included; the exports of `pack.zig` and `divide.zig` give two
definitions each; two identities with one hash (`collide.zig`) are reported, never merged.

The mutants of `mutations.py` change the identity; the checks named there must fail.
-/

open Air2Lean

def base : AsmIdentity :=
  { arch := "x86_64", source := "op %[a], %[b]"
    outputs := [⟨"r", "=r", 64, false⟩], inputs := [⟨"a", "r", 64, false⟩, ⟨"b", "r", 64, false⟩]
    clobbers := ["cc"], regions := [], isa := false }

/-- `base` with one field changed. -/
def variants : List (String × AsmIdentity) := [
  ("arch", { base with arch := "aarch64" }),
  ("source", { base with source := "op %[b], %[a]" }),
  ("names", { base with inputs := [⟨"b", "r", 64, false⟩, ⟨"a", "r", 64, false⟩] }),
  ("output-name", { base with outputs := [⟨"s", "=r", 64, false⟩] }),
  ("constraint", { base with inputs := [⟨"a", "0", 64, false⟩, ⟨"b", "r", 64, false⟩] }),
  ("read-write", { base with outputs := [⟨"r", "+r", 64, false⟩] }),
  ("width", { base with inputs := [⟨"a", "r", 32, false⟩, ⟨"b", "r", 64, false⟩] }),
  ("pointer", { base with inputs := [⟨"a", "r", 64, true⟩, ⟨"b", "r", 64, false⟩] }),
  ("clobbers", { base with clobbers := [] }),
  ("regions", { base with regions := [{ base := 0, len := { operand := 1 }, access := .read }] }),
  ("isa", { base with isa := true }),
  -- The same characters, divided between the fields in another way.
  ("boundary", { base with inputs := [⟨"ar", "", 64, false⟩, ⟨"b", "r", 64, false⟩] }),
  ("moved-operand", { base with
    outputs := [⟨"r", "=r", 64, false⟩, ⟨"a", "r", 64, false⟩], inputs := [⟨"b", "r", 64, false⟩] })]

/-- The functions of an exported directory (parsed and normalized as the translator does). -/
def load (dir : System.FilePath) : IO (Array Func) := do
  let entries := (← dir.readDir).filter (·.path.extension == some "json")
  (entries.qsort (·.fileName < ·.fileName)).filterMapM fun e => do
    match Raw.parseFile (← IO.FS.readFile e.path) >>= normalize with
    | .ok f => return some f
    | .error m => throw <| IO.userError s!"{e.path}: {m}"

def exported (source version : String) : IO (Array Func) :=
  load s!"tests/roadmap/asm-identity/air/{source}/{version}"

def main : IO UInt32 := do
  let mut checks : Array (String × Bool) := #[]
  for (field, v) in variants do
    checks := checks.push (s!"key.{field}", v.key != base.key && v.name != base.name)
  -- Two uninterpreted blocks that differ in the names only: two definitions of two names.
  let swapped := { base with inputs := [⟨"b", "r", 64, false⟩, ⟨"a", "r", 64, false⟩] }
  let opaques := #[base, swapped].filterMap (·.def?)
  checks := checks.push ("opaque.pair", opaques.size == 2 && opaques.all (·.isa.isNone) &&
    opaques.all (·.name.startsWith "airAsm_") && (asmNameCollision? opaques).isNone)
  for version in ["0.17.1", "0.16.0", "0.15.2"] do
    for source in ["pack", "divide"] do
      let defs := collectAsmOps (← exported source version)
      checks := checks.push (s!"{source}.{version}", defs.size == 2 && defs.all (·.isa.isSome) &&
        (asmNameCollision? defs).isNone)
    -- Collected twice, the blocks of one program are still one definition each.
    let funcs ← exported "pack" version
    checks := checks.push (s!"shared.{version}", (collectAsmOps (funcs ++ funcs)).size == 2)
    let defs := collectAsmOps (← exported "collide" version)
    checks := checks.push (s!"collision.{version}", defs.size == 2 &&
      (asmNameCollision? defs).isSome && !(checkAsmNames defs).isOk)
  for (name, ok) in checks do
    IO.println s!"check {if ok then "ok" else "FAILED"} {name}"
  let failed := (checks.filter (!·.2)).size
  IO.println s!"checks: {checks.size}, failed: {failed}"
  return if failed == 0 then 0 else 1
