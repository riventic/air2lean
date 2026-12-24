/- The Lake facet `rejection` of the mutant workspaces (scripts/fixtures.py `mutant --reuse`,
docs/build-cache.md#proof-fixtures): only those workspaces require this package. -/
import Lake
open Lake DSL System

package rejection

/-- Texts of a located error that depends on the machine, not on the module's inputs. Lean's
deterministic limits (heartbeats, recursion depth) are functions of the inputs. -/
def machineErrors : List String :=
  ["deep recursion", "stack overflow", "excessive memory", "interrupted", "object file"]

/-- `lake build M:rejection` succeeds when M's imports build and Lean rejects M itself: exit code 1
with located errors in M's source, and nothing else logged as an error. The file holds Lean's
messages as `lake build M` prints them. Its trace is the one Lake keeps for M's own build, and this
file: the same inputs under the same rules give the recorded rejection, any change elaborates M
again. Every other outcome (M builds, a killed Lean, an error that depends on the machine) fails
the target, and Lake stores no failed target. -/
module_facet rejection mod : FilePath := do
  let presetup ← mod.presetup.fetch
  let setup ← mod.setup.fetch
  presetup.bindM fun pre => setup.mapM fun setup => do
    setTrace pre.trace
    addPureTrace (include_str "lakefile.lean") "rejection"
    let file := mod.irPath "rejection"
    let source := relPathFrom mod.pkg.dir pre.srcFile
    buildFileUnlessUpToDate' (text := true) file do
      let start ← getLogPos
      let builds ←
        try
          compileLeanModule pre.srcFile source setup (mod.irPath "rejection.setup.json") {}
            (mod.weakLeanArgs ++ mod.leanArgs) (← getLeanPath) (← getLean) (← getLeanir)
          pure true
        catch _ => pure false
      let log ← takeLogFrom start
      let errors := log.entries.filter (·.level == .error)
      if builds || errors.isEmpty then
        error s!"{mod.name}: not rejected"
      for entry in errors do
        unless entry.message.startsWith s!"{mkRelPathString source}:" do
          error s!"{mod.name}: no verdict of Lean: {entry.message}"
        if let some text := machineErrors.find? fun text => (entry.message.splitOn text).length > 1 then
          error s!"{mod.name}: rejected by a limit of this machine ({text})"
      IO.FS.writeFile file ("\n".intercalate (log.entries.map toString).toList ++ "\n")
    return file
