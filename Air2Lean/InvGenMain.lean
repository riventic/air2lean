import Air2Lean.InvGenState
import Air2Lean.InvGenBranch
import Air2Lean.InvGenConsume
import Air2Lean.InvGenKeep
import Air2Lean.InvGenSwept
import Air2Lean.InvGenIndexed
import Air2Lean.InvGenHeap
import Air2Lean.InvGenContents
import Air2Lean.InvGenDigest
import Air2Lean.InvGenCalls
import Air2Lean.InvGenRetry
import Air2Lean.InvGenCount
import Air2Lean.InvGenCountProtocol
import Air2Lean.InvGenWait
import Air2Lean.InvGenSwap
import Air2Lean.InvGenSwitch
import Air2Lean.InvGenFollow
import Air2Lean.InvGenJoin
import Air2Lean.Revision

/-!
The invariant generator as an executable (`lake build air2lean-invgen`):

    air2lean-invgen MODULE NAMESPACE --source FILE [--spec MODULE FILE]... [--contract NAME]...
      [--joins NAME]... --fingerprints FILE [--headers FILE] [-o FILE]

`--fingerprints FILE` (a JSON list of `[definition, fingerprint]`, `scripts/invgen.py`) gives the
semantic fingerprints of the translated functions; the record names, per loop, the function that
runs it and its fingerprint. `--headers FILE` (`scripts/invgen.py`, from the compiler's types of
the functions' parameters) gives, per function, each parameter that points to a struct, with its
alignment and the struct's fields by offset: a loop parameter that is one is a header
(`Air2Lean.InvGen.headerOf`).

It imports the translated `MODULE`, whose source is `--source FILE` (a path relative to the
repository root), and the library `ZigLean.Sep.Fsym.AutoAll`, whose `fsym` prunes the candidate
invariants, with `ZigLean.Sep.Core.Cost`, whose counted loop rule states the step of the credit
mode (all on the lookup path of `LEAN_PATH`: run it under `lake env` after
`lake build ZigLean.Sep.Fsym.AutoAll ZigLean.Sep.Core.Cost`). `--spec MODULE FILE` imports a hand-written specification
module too (its source `FILE` is recorded as an input), and `--contract NAME` names a theorem of
it, the contract of a function that a loop calls or of an inner loop that it runs
(`Air2Lean/InvGenSwept.lean`, `Air2Lean/InvGenWait.lean`), or a definition: a list node's assertion, a condition on a loop's
parameters or a sum over a list's items (`Air2Lean/InvGenKeep.lean`), the specification of a loop's items (`Zig.ItemSpec`),
what is left to compute from a state of a `switch` (`Air2Lean/InvGenSwitch.lean`) or from the contents of a structure
(`Air2Lean/InvGenContents.lean`), the
statement of a function that runs a loop (`Air2Lean/InvGenRetry.lean`, `Air2Lean/InvGenCount.lean`,
`Air2Lean/InvGenCountProtocol.lean`), a step of a protocol
(`Air2Lean/InvGenProtocol.lean`), a theorem that starts one (`Air2Lean/InvGenCountProtocol.lean`), or an equation between
places of a thread (`Air2Lean/InvGenFollow.lean`). `--joins NAME` names the statement of a function: the output is then the
states at the joins of its body and of its loops' (`Air2Lean/InvGenJoin.lean`), with the contracts of its calls and, as
definitions, what is known of its variables where it reaches a loop.
`MODULE` may also be a module of code structures, which stand for the
generated code of several translations: the output is about their loops then. With contracts, the output holds the loops that
use one of them (the others are in the module's file generated without contracts). It reads the module's loops and
allocator states (`Air2Lean.InvGen.statesOf`), and writes the generated
invariants and measures (`Air2Lean.InvGen.generate`) to `-o FILE` (default: stdout). The first line records the generator's revision (`translator_revision%`: this
file and the `Air2Lean` modules it imports) and the source's SHA-256, which
`scripts/gen-integrity.py invgen` checks against the checkout: the caller builds `MODULE`'s olean
from that source (`scripts/invgen.py` compiles it fresh), since only the source is hashed. Each loop it cannot handle is named
on stderr with the reason; it gets no definition. An error is printed on stderr, with exit code 1.
-/

open Lean Meta

/-- The generator's revision record. -/
def generatorRecord : Json := toJson translator_revision%

/-- The options after `MODULE NAMESPACE --source FILE`. -/
structure CliOptions where
  /-- The specification modules with their sources (`--spec MODULE FILE`). -/
  specs : Array (String × String) := #[]
  /-- The contracts (`--contract NAME`). -/
  contracts : Array String := #[]
  /-- The statements of the functions whose joins get states (`--joins NAME`); the file then holds nothing else. -/
  joins : Array String := #[]
  /-- The semantic fingerprints of the translated functions (`--fingerprints FILE`, required). -/
  fingerprints : Option String := none
  /-- What the translated functions' pointer parameters point to (`--headers FILE`). -/
  headers : Option String := none
  /-- The output (`-o FILE`). -/
  out : Option String := none

/-- The options after `MODULE NAMESPACE --source FILE`; `none`: not an option list. -/
def options : List String → Option CliOptions
  | [] => some {}
  | "--spec" :: m :: f :: rest => (options rest).map fun o => { o with specs := #[(m, f)] ++ o.specs }
  | "--contract" :: c :: rest => (options rest).map fun o => { o with contracts := #[c] ++ o.contracts }
  | "--joins" :: c :: rest => (options rest).map fun o => { o with joins := #[c] ++ o.joins }
  | "--fingerprints" :: f :: rest => (options rest).map fun o => { o with fingerprints := some f }
  | "--headers" :: f :: rest => (options rest).map fun o => { o with headers := some f }
  | ["-o", f] => some { out := some f }
  | _ => none

unsafe def main (argv : List String) : IO UInt32 := do
  let usage : IO UInt32 := do
    IO.eprintln "usage: air2lean-invgen MODULE NAMESPACE --source FILE \
      [--spec MODULE FILE]... [--contract NAME]... [--joins NAME]... --fingerprints FILE [--headers FILE] [-o FILE]"
    return 2
  let module :: ns :: "--source" :: source :: rest := argv | usage
  let some { specs, contracts, joins, fingerprints := some fps, headers, out } := options rest | usage
  try
    -- `[[definition, fingerprint], …]` of the translated functions
    let fingerprints ← IO.ofExcept <|
      (Json.parse (← IO.FS.readFile fps)).bind (fromJson? (α := Array (String × String)))
    -- (`Air2Lean.InvGen.Pointees`)
    let pointees : Air2Lean.InvGen.Pointees ← match headers with
      | some f => IO.ofExcept <| (Json.parse (← IO.FS.readFile f)).bind fromJson?
      | none => pure {}
    let mut inputs : Array Json := #[]
    let files : Array String := #[source] ++ specs.map fun (spec : String × String) => spec.2
    for file in files do
      inputs := inputs.push
        (Json.arr #[Json.str file, Json.str (Air2Lean.Revision.sha256 (← IO.FS.readBinFile file))])
    initSearchPath (← findSysroot)
    -- The `match` and structure tables are environment extensions. Loading them
    -- (`loadExts := true`) requires initializer execution, as in `lean` itself: the imported
    -- modules' initializers run here as they do when a proof imports the same module.
    enableInitializersExecution
    -- With the library and `fsym`, for the pruning walks (`Air2Lean.InvGen.houdini`), and the
    -- counted loop rule's step (`ZigLean.Sep.Core.Cost`), for the check of the credit mode.
    let specNames : Array Name := specs.map fun (spec : String × String) => spec.1.toName
    let imports : Array Import :=
      #[{ module := module.toName }, { module := `ZigLean.Sep.Fsym.AutoAll },
        { module := `ZigLean.Sep.Core.Cost }, { module := `ZigLean.Sep.Inv.ArrMove },
          { module := `ZigLean.Sep.Inv.ArrFlip },
          { module := `ZigLean.Sep.Iface.AllocHolding },
          { module := `ZigLean.Sep.Inv.NodeBump }, { module := `ZigLean.Sep.Inv.Walked },
          { module := `ZigLean.Sep.Inv.Swept }, { module := `ZigLean.Sep.Inv.Consumed },
          { module := `ZigLean.Sep.Inv.Fold }, { module := `ZigLean.Sep.Inv.Fill },
          { module := `ZigLean.Sep.Inv.Prefix }, { module := `ZigLean.Sep.Inv.Sift },
          { module := `ZigLean.Sep.Inv.TSum }, { module := `ZigLean.Sep.Inv.Switch },
          { module := `ZigLean.Sep.Inv.Contents }] ++
        specNames.map fun (m : Name) => ({ module := m } : Import)
    let env ← importModules imports {} (loadExts := true)
    -- The default heartbeat limit: a run is bounded and deterministic, never timed.
    let ((text, skipped), _) ←
      (do
        if !joins.isEmpty then
          return ← Air2Lean.InvGen.Join.generate module.toName ns.toName generatorRecord (Json.arr inputs) specNames
            (contracts.map fun (c : String) => c.toName) (joins.map fun (c : String) => c.toName) fingerprints
        -- (a file generated with contracts holds the loops that call by them only)
        let states ← if contracts.isEmpty then
            Air2Lean.InvGen.statesOf module.toName ns.toName pointees else pure #[]
        -- The loops of code structures: each one's structure stands for the function that runs it, with the
        -- hash of the module as its fingerprint.
        let shared ← if contracts.isEmpty then pure #[]
          else Air2Lean.InvGen.Protocol.structureLoops module.toName
        let source := match inputs[0]? with
          | some (Json.arr #[_, Json.str h]) => h
          | _ => ""
        let own : Array (String × String) := shared.map fun (s : Name × Name × Name) =>
          (Air2Lean.InvGen.relName ns.toName s.2.2, source)
        let fingerprints := fingerprints ++ own
        Air2Lean.InvGen.generate module.toName ns.toName generatorRecord (Json.arr inputs)
          specNames (contracts.map fun (c : String) => c.toName) fingerprints pointees states
          (shared := shared.map fun (s : Name × Name × Name) => (s.1, s.2.1))
          #[Air2Lean.InvGen.countProtocolFamily, Air2Lean.InvGen.protocolFamily,
            Air2Lean.InvGen.switchFamily, Air2Lean.InvGen.countFamily, Air2Lean.InvGen.retryFamily, Air2Lean.InvGen.waitFamily,
            Air2Lean.InvGen.sweptFamily,
            Air2Lean.InvGen.keepFamily, Air2Lean.InvGen.offerFamily, Air2Lean.InvGen.consumeFamily,
            Air2Lean.InvGen.contentsFamily, Air2Lean.InvGen.heapFamily, Air2Lean.InvGen.swapFamily, Air2Lean.InvGen.branchFamily,
            Air2Lean.InvGen.indexedFamily, Air2Lean.InvGen.callsFamily]
          (last := #[Air2Lean.InvGen.digestFamily])).run'.toIO
        -- (the depth: a loop's code may have a table of some hundred items, which is a nested term)
        { fileName := "<air2lean-invgen>", fileMap := default, options := maxRecDepth.set {} 8192, maxRecDepth := 8192 }
        { env }
    for (item, why) in skipped do
      IO.eprintln s!"air2lean-invgen: {item}: no invariant: {why}"
    match out with
    | some f => IO.FS.writeFile f text
    | none => IO.print text
    return 0
  catch error =>
    IO.eprintln s!"air2lean-invgen: {error}"
    return 1
