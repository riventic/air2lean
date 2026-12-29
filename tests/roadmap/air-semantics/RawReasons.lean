import Air2Lean
import Air2Lean.Air.Anon
import Air2Lean.Emit
import Air2Lean.RawCertificate

/-!
A certificate is kept whatever its section about the exported functions (`RawCertificate.extend`,
docs/air-semantics.md §The theorem about the exported function) cannot state: a function without its theorem has a
reason there, with its callers, and a fault of the whole section is the reason of each function.

The certificate is the committed one of `basic`, without its section; the exported functions are the canonical ones.
`lean --run` prints one `check ok <name>` or `check FAILED <name>` line per check and fails when any check failed.
-/

namespace RawReasons

open Air2Lean RawCertificate

def path := "Proofs/Basic/AirCert.lean"
def golden : System.FilePath := "tests/golden/basic/air"
def ending := "end basic.AirCert\n"

/-- The lines of the section's report. -/
def report (cert : String) : List String :=
  (cert.splitOn "\n").filter fun l => (l.splitOn " raw: ").length == 2

def theorems (cert : String) : Nat := ((cert.splitOn "\n").filter fun l => (l.splitOn "_raw ").length == 2 &&
  l.startsWith "theorem ").length

def main : IO UInt32 := do
  let whole ← IO.FS.readFile path
  let some section_ := (whole.splitOn "/-! ## The exported functions")[0]? | return 1
  let text := section_.replace "\nimport Air2Lean.CanonChain" "" ++ ending
  let files := (← golden.readDir).filter (·.fileName.endsWith ".json")
  let (_, texts) := Anon.renumberAllWithNames (← files.mapM (IO.FS.readFile ·.path))
  let funcs ← texts.mapM fun t => IO.ofExcept (Raw.parseFile t >>= normalize)
  let program : Program := ⟨funcs, #[]⟩
  let run (text : String) (exported : Except String (Array Exported)) : String :=
    extend text program exported "basic" (emitParts funcs "basic.") (funcs.map fun f => (f.name, #[], #[]))
  let same : Array Exported := funcs.map fun func => { func, steps := .ok ([], []) }
  let certified := (report whole).length
  let good := run text (.ok same)
  -- The certificate, the reason of every function, and no theorem.
  let kept (cert text reason : String) : Bool := cert.startsWith text && theorems cert == 0 &&
    (report cert).length == certified && (report cert).all (·.endsWith s!"no theorem ({reason})")
  let noFinal := run (text.replace "theorem tardiness_" "theorem other_") (.ok same)
  let reason (cert name : String) : Option String :=
    (report cert).findSome? fun l => if l.startsWith s!"* `{name}` raw: " then (l.splitOn " raw: ")[1]? else none
  let missing := run text (.ok (same.pop))
  let elsewhere := run (text.dropEnd ending.length).toString (.ok same)
  let types := run text (.ok (same.modify 0 fun e => { e with func := { e.func with types := e.func.types.push .void } }))
  let steps := run text (.ok (same.map fun e =>
    if e.func.name == "basic.tardiness" then { e with steps := .error "a rewrite without a binding" } else e))
  let checks : List (String × Bool) := [
    ("raw.all", certified > 0 && theorems good == certified),
    ("raw.function.reason", reason noFinal "basic.tardiness" ==
      some "no theorem (the certificate has no final theorem that this section knows)"),
    ("raw.function.others", theorems noFinal > 0 && (report noFinal).length == certified),
    ("raw.steps.reason", reason steps "basic.tardiness" == some "no theorem (a rewrite without a binding)"),
    ("raw.steps.caller", (report steps).any (·.endsWith "no theorem (calls `basic.tardiness`)")),
    -- `weightedTardiness` calls it, and `totalWeightedTardiness` that one.
    ("raw.steps.others", theorems steps + 3 == certified),
    ("raw.missing.kept", missing.startsWith text && theorems missing == 0 && (report missing).length == certified),
    ("raw.ending.kept", kept elsewhere (text.dropEnd ending.length).toString "the certificate has another end"),
    ("raw.types.kept", types.startsWith text && theorems types == 0 && (report types).length == certified),
    ("raw.error.kept", kept (run text (.error "no input")) text "no input")]
  for (name, ok) in checks do IO.println s!"check {if ok then "ok" else "FAILED"} {name}"
  return if checks.all (·.2) then 0 else 1

end RawReasons

def main : IO UInt32 := RawReasons.main
