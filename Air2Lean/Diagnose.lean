import Air2Lean.UndefFlow
import Air2Lean.Emit
import Air2Lean.Air.Normalize
import Air2Lean.Air.Anon
import Air2Lean.Device
import Air2Lean.FastMath

/-! Check-only diagnostic collection. No compiler or proof checker runs here. The emitter runs
only on a fully accepted program, so that an arm the checker failed to exclude is rejected here
as in the CLI (`EMITTER_PLACEHOLDER`), and so is a recursive group that no split fits
(`RECURSIVE_GROUP_LIMIT`); its output is discarded. -/
namespace Air2Lean.Diagnostics
open Lean

/-- The one bound on the selected input: an aggregate of actual reader bytes. Every selected file
is inspected within it. Exceeding it rejects the run. -/
def maxInputBytes : Nat := 64 * 1024 * 1024

structure CheckArgs where
  directory : System.FilePath
  profile : Option String := none
  limit : Nat := 256
  unitLimit : Nat := 64
  spawnPolicy : SpawnSemantics := .available
  /-- `--device-contract <json>` (L13): check volatile integer accesses as device events. -/
  deviceContract : Option String := none
  allowUnqualified : Bool := false
  allocatorModel : AllocatorModel := .default
  allocatorModelSeen : Bool := false
  ioModel : IoModel := .std
  ioModelSeen : Bool := false
  /-- `--assume-no-lb`: do not report the load-buffering shape (premise ORD-02). -/
  assumeNoLb : Bool := false
  /-- `--assume-weak-exports`: bind extern calls to weak definitions (premise EXT-07). -/
  assumeWeakExports : Bool := false
  /-- `--assume-asm-cpu-features <f,...>`: the CPU features admitted for inline asm (premise
  ASM-09), as in translation. -/
  asmCpuFeatures : Option (List String) := none

private partial def parseOptions (args : List String) (out : CheckArgs)
    (spawnPolicySeen : Bool := false) : Except String CheckArgs := do
  match args with
  | [] => return out
  | "--allocator-model" :: value :: rest =>
    if out.allocatorModelSeen then throw "duplicate --allocator-model"
    let allocatorModel ← parseAllocatorModel value
    parseOptions rest { out with allocatorModel, allocatorModelSeen := true } spawnPolicySeen
  | ["--allocator-model"] => throw "missing value for --allocator-model"
  | "--io-model" :: value :: rest =>
    if out.ioModelSeen then throw "duplicate --io-model"
    let ioModel ← parseIoModel value
    parseOptions rest { out with ioModel, ioModelSeen := true } spawnPolicySeen
  | ["--io-model"] => throw "missing value for --io-model"
  | "--profile" :: p :: rest =>
    unless p == BuildProfile.legacyName || p == BuildProfile.currentName do throw "invalid --profile"
    if out.profile.isSome then throw "duplicate --profile"
    parseOptions rest { out with profile := some p } spawnPolicySeen
  | "--allow-unqualified-build-mode" :: rest =>
    parseOptions rest { out with allowUnqualified := true } spawnPolicySeen
  | "--diagnostic-limit" :: value :: rest =>
    let some limit := value.toNat? | throw "--diagnostic-limit must be an integer"
    unless 1 ≤ limit && limit ≤ 4096 do throw "--diagnostic-limit must be from 1 through 4096"
    parseOptions rest { out with limit } spawnPolicySeen
  | "--unit-diagnostic-limit" :: value :: rest =>
    let some unitLimit := value.toNat? | throw "--unit-diagnostic-limit must be an integer"
    unless 1 ≤ unitLimit && unitLimit ≤ 4096 do throw "--unit-diagnostic-limit must be from 1 through 4096"
    parseOptions rest { out with unitLimit } spawnPolicySeen
  | "--spawn-policy" :: value :: rest =>
    if spawnPolicySeen then throw "duplicate --spawn-policy"
    let spawnPolicy ← parseSpawnPolicy value
    parseOptions rest { out with spawnPolicy } true
  | ["--spawn-policy"] => throw "missing value for --spawn-policy"
  | "--device-contract" :: path :: rest =>
    if out.deviceContract.isSome then throw "duplicate --device-contract"
    parseOptions rest { out with deviceContract := some path } spawnPolicySeen
  | ["--device-contract"] => throw "missing value for --device-contract"
  | "--assume-no-lb" :: rest =>
    if out.assumeNoLb then throw "duplicate --assume-no-lb"
    parseOptions rest { out with assumeNoLb := true } spawnPolicySeen
  | "--assume-weak-exports" :: rest =>
    if out.assumeWeakExports then throw "duplicate --assume-weak-exports"
    parseOptions rest { out with assumeWeakExports := true } spawnPolicySeen
  | "--assume-asm-cpu-features" :: value :: rest =>
    if out.asmCpuFeatures.isSome then throw "duplicate --assume-asm-cpu-features"
    let features ← parseAsmCpuFeatures value
    parseOptions rest { out with asmCpuFeatures := some features } spawnPolicySeen
  | ["--assume-asm-cpu-features"] => throw "missing value for --assume-asm-cpu-features"
  | _ => throw "check-only mode accepts only <air-dir>, --profile, --allow-unqualified-build-mode, --diagnostic-limit, --unit-diagnostic-limit, --spawn-policy, --assume-no-lb, --assume-weak-exports, --assume-asm-cpu-features, --device-contract and --allocator-model; emission flags are incompatible"

def parseCheckArgs (args : List String) : Except String CheckArgs := do
  match args with
  | "--diagnostics-json" :: directory :: options =>
    if directory.startsWith "-" then throw "missing <air-dir>"
    if directory.length > 1024 then throw "AIR directory path exceeds 1024 characters"
    parseOptions (splitModelFlags options) { directory := directory }
  | _ => throw "usage: air2lean --diagnostics-json <air-dir> [--profile <name>] [--allow-unqualified-build-mode] [--diagnostic-limit 1..4096] [--unit-diagnostic-limit 1..4096] [--spawn-policy available|fallible] [--assume-no-lb] [--assume-weak-exports] [--assume-asm-cpu-features <f,...>] [--device-contract <json>] [--allocator-model std|translated] [--io-model std|translated]"

structure FileResult where
  file : String
  function : Option String := none
  decodedProfile : Option BuildProfile := none
  normalized : Option Func := none
  index : Option OperandTypes := none
  structureValid : Bool := false
  localPassed : Bool := false
  /-- Individually normalized direct calls of a canonical function that is blocked before
  full normalization. They contribute dependency edges only; no partial function is built. -/
  blockedCalls : Array Inst := #[]
  /-- A function with flagged float operations: its strict twin, for the region analysis only
  (`FastMath.regions`). -/
  flagged : Option FastMath.Member := none

def FileResult.toJson (u : FileResult) : Json := Json.mkObj [
  ("file", Lean.toJson u.file), ("function", Lean.toJson u.function),
  ("normalized", Lean.toJson u.normalized.isSome), ("structure_valid", Lean.toJson u.structureValid),
  ("local_check", Lean.toJson (if u.localPassed then "passed" else "blocked_or_rejected"))]

private def FileResult.operandIndex (u : FileResult) (f : Func) : OperandTypes :=
  match u.index with
  | some index => index
  | none => f.operandTypes

structure Edge where
  caller : String
  callee : String
  instruction : Nat
  file : String

/-- Only named direct calls and explicit comptime spawn workers are observed.
Recognized runtime models do not need an AIR definition. -/
def edges (units : Array FileResult) (mode : AllocatorModel := .std) (io : IoModel := .std) :
    Array Edge := Id.run do
  let mut result := #[]
  for u in units do
    let source := if u.structureValid then
        u.normalized.map fun f => (f.name, (u.operandIndex f).insts)
      else u.function.map (·, u.blockedCalls)
    if let some (caller, insts) := source then
      for i in insts do
        if let .call (.func callee false worker) _ := i.op then
          -- An extern call is bound or reported by `resolveExternsCollect`.
          if !modelledStdFn callee mode io && (externSymbol? callee).isNone then
            result := result.push { caller, callee, instruction := i.id, file := u.file }
          if ((threadFn? callee io).bind (·.spawnArgs?)).isSome then
            if let some callee := worker then
              result := result.push { caller, callee, instruction := i.id, file := u.file }
  return result

private def adjacency (graph : Array Edge) : Std.HashMap String (Array String) := Id.run do
  let mut reversed : Std.HashMap String (List String) := {}
  let mut seen : Std.HashMap String (Std.HashSet String) := {}
  for edge in graph do
    let neighbors := seen.getD edge.caller {}
    if neighbors.contains edge.callee then continue
    seen := seen.insert edge.caller (neighbors.insert edge.callee)
    reversed := reversed.insert edge.caller (edge.callee :: reversed.getD edge.caller [])
  return reversed.fold (init := ({} : Std.HashMap String (Array String))) fun index caller callees =>
    index.insert caller callees.reverse.toArray

/-- Reversed paths share tails. Each discovered name costs one list cell even when
the graph is a long chain. Only reported paths need a forward array. -/
private def reversedPathsFrom (index : Std.HashMap String (Array String)) (start : String)
    (maxNodes : Nat) (goal : Option String := none) : Std.HashMap String (List String) := Id.run do
  let mut queue : Array String := #[start]
  let mut paths := ({} : Std.HashMap String (List String)).insert start [start]
  let mut cursor := 0
  while h : cursor < queue.size do
    let current := queue[cursor]
    cursor := cursor + 1
    let some path := paths[current]? | return paths
    for callee in index[current]?.getD #[] do
      -- Terminal names cannot lead to another caller. Keep an explicitly requested
      -- terminal goal, but do not let missing leaf symbols exhaust coverage BFS.
      if (index.contains callee || goal == some callee) && !paths.contains callee then
        if queue.size ≥ maxNodes then return paths
        paths := paths.insert callee (callee :: path)
        queue := queue.push callee
  return paths

/-- A bound on the names a search of `graph` queues: only callers (at most one per edge), the
start and the goal enter the queue, so a search within it is never cut. -/
def chainNames (graph : Array Edge) : Nat := graph.size + 2

/-- Deterministic shortest named-call path; cycles and terminal symbols are bounded. The
default bound (`chainNames`) never cuts a chain. Absence is unavailable evidence, not a claim
that no dependency exists. -/
def shortestChain (graph : Array Edge) (start goal : String) (maxNodes : Nat := chainNames graph) :
    Option (Array String) :=
  ((reversedPathsFrom (adjacency graph) start maxNodes (some goal))[goal]?).map (·.reverse.toArray)

private def boundary (file : String) (function : Option String) (code : Code)
    (phase : Phase) (category : Category) (message : String := "") : Diagnostic :=
  { file := some file, function, code, phase, category, message }

/-- Explicit exporter and fast-math markers, reported with exported IDs before canonicalization. -/
private def marked (i : Raw.RawInst) : Bool :=
  isFlaggedTag i.tag || i.unsupported

/-- One instruction without its nested bodies; those are flattened and inspected separately. -/
private def shallow (i : Raw.RawInst) : Raw.RawInst :=
  { i with body := #[], thenBody := #[], elseBody := #[],
           cases := i.cases.map fun c => { c with body := #[] } }

/-- A location in `src`'s scope: the statement of a `dbg_stmt` (line relative to the
declaration, 1 = the declaration line) or, without one, the declaration itself. -/
def spanAt (src : Raw.RawSrc) (stmt : Option (Nat × Option Nat)) : SourceSpan :=
  match stmt with
  | some (line, column) =>
    { file := src.file, module := src.module, line := src.declLine + line - 1, column,
      granularity := "statement" }
  | none =>
    { file := src.file, module := src.module, line := src.declLine, granularity := "declaration" }

/-- An instruction's statement scope: the `src` of its inline scope (none: the export has no
`src` for it), its nearest preceding `dbg_stmt` there (line relative to that scope's
declaration) and how many `dbg_inline_block`s enclose it (0: the function's own body). -/
structure StmtScope where
  src : Option Raw.RawSrc
  stmt : Option (Nat × Option Nat)
  inlineDepth : Nat

/-- The scope's span: only an export with `src` has one. -/
def StmtScope.span? (scope : StmtScope) : Option SourceSpan :=
  scope.src.map (spanAt · scope.stmt)

/-- Every instruction's nearest preceding `dbg_stmt` in its own inline scope. Branch bodies
start from their parent's statement and do not leak into siblings; `block`/`loop` bodies
continue lexically; an inlined body starts from its callee's declaration (its `src`, none
when the export has none for it). -/
partial def stmtMap (src : Option Raw.RawSrc) (body : Array Raw.RawInst)
    (stmt : Option (Nat × Option Nat)) (depth : Nat) (acc : Std.HashMap Nat StmtScope) :
    Option (Nat × Option Nat) × Std.HashMap Nat StmtScope := Id.run do
  let mut stmt := stmt
  let mut acc := acc
  for i in body do
    if i.tag == "dbg_stmt" then
      if let some line := i.line then
        if line ≥ 1 then stmt := some (line, i.column)
    acc := acc.insert i.id { src, stmt, inlineDepth := depth }
    if i.tag == "dbg_inline_block" then
      acc := (stmtMap i.src i.body none (depth + 1) acc).2
    else if i.tag == "block" || i.tag == "loop" then
      let (inner, nested) := stmtMap src i.body stmt depth acc
      stmt := inner
      acc := nested
    else
      for nested in #[i.body, i.thenBody, i.elseBody] ++ i.cases.map (·.body) do
        acc := (stmtMap src nested stmt depth acc).2
  return (stmt, acc)

/-- The source span of every instruction whose inline scope has `src` (`stmtMap`). -/
def spanMap (src : Option Raw.RawSrc) (body : Array Raw.RawInst) : Std.HashMap Nat SourceSpan :=
  (stmtMap src body none 0 {}).2.fold (init := {}) fun acc id scope =>
    match scope.span? with
    | some span => acc.insert id span
    | none => acc

/-- Every live instruction of `raw`'s canonical function (the IDs the generated Lean names `i<id>`)
with its location (P08, docs/counterexamples.md §Residual goals): `tag`, the I05 `source_span`
and `source_span_status` (`statement`, `declaration`, or `unavailable_in_AIR` when the export
has no `src` for its inline scope), and the AIR's own hint `nearest_dbg_line` (line relative to
the declaration of its inline scope, `inline_depth` 0 being the function's own). Without `src`
no absolute line is derived: nothing in the AIR gives the declaration line. -/
def siteTable (raw : Raw.RawFunc) : Except String Json := do
  let canonical ← Raw.canonicalize raw
  let scopes := (stmtMap raw.src canonical.body none 0 {}).2
  let sites := (Raw.flatten canonical.body).filter (!Raw.isDbgTag ·.tag) |>.map fun i =>
    let scope := scopes[i.id]?
    let stmt := scope.bind (·.stmt)
    let span := scope.bind (·.span?)
    Json.mkObj [("id", toJson i.id), ("tag", toJson i.tag),
      ("source_span", (span.map SourceSpan.toJson).getD Json.null),
      ("source_span_status", toJson ((span.map (·.granularity)).getD "unavailable_in_AIR")),
      ("nearest_dbg_line", toJson (stmt.map (·.1))),
      ("inline_depth", toJson ((scope.map (·.inlineDepth)).getD 0))]
  return Json.arr sites

private def register (log : Log) (file : String) (index : SpanIndex) : Log :=
  { log with spans := log.spans.insert file index }

/-- After the composed normalizer failed, normalize each canonical instruction on its own so
one rejected tag cannot hide independent siblings. Only the version gate is unit-wide. Marked
instructions were already reported. Successfully normalized direct calls are retained for
dependency edges; no partial function, SSA value or replacement instruction is built. -/
def collectNormalization (file : String) (canonical : Raw.RawFunc) (hasMarkers : Bool)
    (whole : Except String Func) (initial : Log) : Array Inst × Log := Id.run do
  let name := some canonical.name
  let context := boundary file name .normalizationFailure .normalize .validationFailure
  if canonical.version?.isNone then
    return (#[], initial.record { context with fatal := true } whole)
  let mut log := initial
  let mut calls : Array Inst := #[]
  let mut found := false
  for raw in Raw.flatten canonical.body do
    if marked raw then continue
    match normalizeInst canonical.name (shallow raw) with
    | .ok i => if let .call (.func ..) _ := i.op then calls := calls.push i
    | .error message =>
      found := true
      log := log.add { context with
        message
        category := if (stateTagReason? raw.tag).isSome then .unsupportedSemantics else .validationFailure
        anchor := { idSpace := .canonical, instruction := some raw.id }
        firstErrorInUnit := true }
  -- Defensive: never let an unexplained composed failure pass silently.
  if !found && !hasMarkers then log := log.record context whole
  return (calls, log)

/-- The flagged float regions of the program, each with the reason for its rejection. The marker of
each flagged instruction rejects the program already. -/
def collectRegions (units : Array FileResult) (initial : Log) : Log := Id.run do
  let mut log := initial
  let some first := units.find? (·.flagged.isSome) | return log
  let members := units.filterMap fun u =>
    u.flagged <|> (if u.structureValid then u.normalized.map ({ func := · }) else none)
  unless members.size == units.size do
    return log.add (skipped first.file first.function .program "every_selected_function_normalized")
  let fileOf (name : String) := ((units.find? (·.function == some name)).map (·.file)).getD first.file
  for region in FastMath.regions members do
    for (inst, message) in region.rejections do
      log := log.add { (boundary (fileOf region.function) (some region.function) .optimizedUnsupported
          .program .unsupportedSemantics message) with
        anchor := { idSpace := .canonical, instruction := some inst } }
  return log

/-- Pure per-file boundary used by both the CLI and kernel-checked regressions. Fatal
malformed input (JSON syntax, undecodable AIR, a structurally unusable profile, invalid
references) stops the unit; within each phase, independent findings are all reported. -/
def inspect (file contents : String) (initial : Log) (device : Option DeviceContract := none)
    (mode : AllocatorModel := .std) (errorTable : Option Raw.ErrorTableFile := none)
    (io : IoModel := .std) : FileResult × Log := Id.run do
  let mut log := initial
  let empty : FileResult := { file }
  let parsed := StrictJson.parse contents
  let .ok json := parsed
    | log := log.record { boundary file none .jsonSyntax .decode .malformedInput with fatal := true } parsed
      return (empty, log.add (skipped file none .normalize "decoded_AIR"))
  let name := (json.getObjValAs? String "name").toOption.map fun _ => Identity.fileKey json
  if (name.map (fun n => decide (n.length > 1024))).getD false then
    log := log.add { (boundary file none .inputLimit .decode .resourceLimit "function name exceeds 1024 characters") with
      fatal := true }
    return (empty, log.add (skipped file none .normalize "bounded_function_identity"))
  let unit := { empty with function := name }
  let decodeFailure := { boundary file name .airDecode .decode .validationFailure with fatal := true }
  let identified := Raw.identify json
  let .ok (json, identities) := identified
    | log := log.record decodeFailure identified
      return (unit, log.add (skipped file name .normalize "decoded_AIR"))
  let header := Raw.parseHeader json
  let .ok (fnName, schema, zigVersion) := header
    | log := log.record decodeFailure header
      return (unit, log.add (skipped file name .normalize "decoded_AIR"))
  let src := Raw.parseSrc? json
  log := register log file { declaration := src.map (spanAt · none) }
  -- Every independent profile violation; a structurally unusable profile is fatal. Otherwise
  -- the body is still inspected under a placeholder of the valid fields, but the unit can
  -- neither pass nor join the cross-file profile comparison.
  let (profile?, profileErrors) := (BuildProfile.collect json schema zigVersion).run #[]
  for message in profileErrors do
    log := log.add { (boundary file name .profileFailure .profile .validationFailure s!"{fnName}: {message}") with
      fatal := profile?.isNone }
  let some profile := profile?
    | return (unit, log.add (skipped file name .normalize "decoded_AIR_profile"))
  let decoded := (Raw.parseFuncWith json profile mode io).map ({ · with identities })
  let .ok raw := decoded
    | log := log.record decodeFailure decoded
      return (unit, log.add (skipped file name .normalize "decoded_AIR"))
  let profileValid := profileErrors.isEmpty
  let mut unit := { unit with function := some raw.name,
                              decodedProfile := if profileValid then some raw.profile else none }
  log := register log file { declaration := src.map (spanAt · none),
                             exported := spanMap src raw.body }
  let mut hasMarkers := false
  for i in Raw.flatten raw.body do
    if marked i then
      hasMarkers := true
      let message := match stateTagReason? i.tag with
        | some reason => s!"{raw.name}: inst {i.id}: tag '{i.tag}': {reason}"
        | none => s!"instruction tag '{i.tag}' is explicitly unsupported{markedTagGuidance i.tag}"
      log := log.add { (boundary file name
        (if isFlaggedTag i.tag then .optimizedUnsupported else .exporterUnsupported)
        .normalize .unsupportedSemantics message) with
        anchor := { idSpace := .exported, instruction := some i.id } }
  -- Malformed references and parameter ranks: each independent finding is reported, and the
  -- unit stops (no canonical function exists to inspect further).
  let violations := Raw.refViolations raw ++ Raw.argViolations raw
  unless violations.isEmpty do
    for v in violations do
      log := log.add { (boundary file name .canonicalFailure .canonicalize .malformedInput v.message) with
        anchor := { idSpace := if v.inst.isSome then .exported else .unavailable, instruction := v.inst }
        fatal := true }
    return (unit, log.add (skipped file name .check "canonicalized_AIR"))
  -- Markers do not stop canonicalization (its rewrites match specific supported tags). A
  -- remaining canonical failure (a rewrite invariant) stays one fatal error.
  let rewritten := Raw.canonicalize raw
  let .ok canonical := rewritten
    | log := log.record { boundary file name .canonicalFailure .canonicalize .validationFailure with fatal := true } rewritten
      return (unit, log.add (skipped file name .check "canonicalized_AIR"))
  log := register log file { (log.spans.getD file {}) with canonical := spanMap src canonical.body }
  if (Raw.flatten canonical.body).any (isFlaggedTag ·.tag) then
    match flaggedTwin canonical with
    | .ok (func, flagged) => unit := { unit with flagged := some { func, flagged } }
    | .error message => log := log.add { (skipped file name .normalize "flagged_operands") with message }
  -- With the compilation's error numbering, as the translator applies it (`withErrorTable`).
  let normalized := normalizeCanonical canonical >>= (withErrorTable · errorTable)
  let .ok f := normalized
    | let (blockedCalls, collected) := collectNormalization file canonical hasMarkers normalized log
      return ({ unit with blockedCalls }, collected.add (skipped file name .check "fully_normalized_function"))
  let before := log.observed
  let checked := collectFunctionChecksDetailed file f log device
  log := checked.log
  -- A final compatibility check catches any checks not decomposed above. It is
  -- skipped only when rejection is already established, never when accepting.
  if log.observed == before then
    log := log.record (boundary file name .instructionFailure .check .validationFailure) (check f device)
  return ({ unit with
    normalized := some f
    index := some checked.index
    structureValid := checked.structureValid
    localPassed := profileValid && checked.structureValid && log.observed == before }, log)

def collectProgram (units : Array FileResult) (initial : Log)
    (spawnPolicy : SpawnSemantics := .available) (assumeNoLb : Bool := false)
    (mode : AllocatorModel := .std) (profile : Option BuildProfile := none)
    (asmCpuFeatures : List String := []) (exportTable : Option Raw.ExportTableFile := none)
    (assumeWeakExports : Bool := false) (device : Option DeviceContract := none)
    (io : IoModel := .std) : Log := Id.run do
  let mut log := initial
  -- Bind extern calls first (`docs/air-json.md` §Extern calls): a bound call is a direct call
  -- of its definition below; each unbound one is its own diagnostic.
  let mut units := units
  let normalized := (units.filter (·.structureValid)).filterMap (·.normalized)
  match exportRecordsFor normalized exportTable >>=
      (resolveExternsCollect normalized #[] · assumeWeakExports) with
  | .error message =>
    log := log.add { code := .programFailure, phase := .program, category := .validationFailure,
                     message, prerequisites := #["structurally_valid_selected_functions"] }
  | .ok (resolved, unbound) =>
    -- `resolved` is `normalized` rewritten, in the same order.
    let mut next := 0
    let mut updated := #[]
    for u in units do
      if u.structureValid && u.normalized.isSome then
        updated := updated.push { u with normalized := resolved[next]? }
        next := next + 1
      else updated := updated.push u
    units := updated
    for (caller, message) in unbound do
      let file := ((units.find? (·.function == some caller)).map (·.file)).getD ""
      log := log.add (boundary file (some caller) .calleeExternUnbound .program .unsupportedSemantics message)
  log := collectRegions units log
  let safe := units.filter (·.structureValid)
  let funcs := safe.filterMap (·.normalized)
  let snapshot := CallChecksSnapshot.build funcs
  let mut selected : Std.HashMap String (Array FileResult) := {}
  for u in units do
    if let some name := u.function then
      selected := selected.insert name ((selected[name]?.getD #[]).push u)
  let mut names : Std.HashSet String := {}
  for u in units do
    if let some name := u.function then
      if !names.contains name then
        names := names.insert name
        if (selected[name]?.getD #[]).size > 1 then
          log := log.add (boundary u.file (some name) .duplicateFunction .program .malformedInput "function identity occurs in multiple selected files")
  for u in safe do
    if let some f := u.normalized then
      log := collectCallChecksIndexed u.file f (u.operandIndex f) snapshot log
  if !log.exhausted then
    let graph := edges units mode io
    let mut blockers : Array (Edge × Code × Option String) := #[]
    for edge in graph do
      let targets := selected[edge.callee]?.getD #[]
      let unsupported := if targets.isEmpty then rejectedThreadFn? edge.callee io else none
      let code := if unsupported.isSome then some Code.modelFailure
        else if targets.isEmpty then some Code.calleeMissing
        else if targets.size > 1 then some Code.calleeAmbiguous
        else if !(targets[0]?.map (·.localPassed)).getD false then some Code.calleeBlocked else none
      if let some code := code then
        blockers := blockers.push (edge, code, unsupported)
    if !blockers.isEmpty then
      let index := adjacency graph
      for root in units do
        if log.exhausted then break
        if let some name := root.function then
          let paths := reversedPathsFrom index name (chainNames graph)
          for (edge, code, unsupported) in blockers do
            if log.exhausted then break
            if let some chain := paths[edge.caller]? then
              log := log.add { (boundary edge.file (some edge.caller) code .program
                (if unsupported.isSome then .unsupportedSemantics else .validationFailure)
                (unsupported.getD "named dependency is absent, ambiguous or blocked; see diagnostic code")) with
                anchor := { idSpace := .canonical, instruction := some edge.instruction }
                dependencyChain := (edge.callee :: chain).reverse.toArray }
  -- The authoritative whole-program validator, collected: every independent shared
  -- definition, call site and memory item finding. A finding of a kind the per-call
  -- collection above already reports is skipped when that call site already has a
  -- program-phase diagnostic, so one blocker is not reported twice.
  if !funcs.isEmpty then
    let issues := programIssues (UndefFlow.apply funcs)
    let reported := log.programAnchors
    let mut fileOf : Std.HashMap String String := {}
    for u in safe do
      if let some f := u.normalized then
        if !fileOf.contains f.name then fileOf := fileOf.insert f.name u.file
    for issue in issues do
      if issue.kind.collectedPerCall then
        if let (some function, some instruction) := (issue.function, issue.instruction) then
          if reported.contains (function, instruction) then continue
      let undefArg := issue.kind == .undefArgument
      log := log.add {
        code := if undefArg then .constantFailure else .programFailure
        phase := .program
        category := if undefArg then .unsupportedSemantics else .validationFailure
        message := issue.message
        file := issue.function.bind (fileOf[·]?)
        function := issue.function
        anchor := match issue.instruction with
          | some instruction => { idSpace := .canonical, instruction := some instruction }
          | none => {}
        prerequisites := #["structurally_valid_selected_functions"]
        firstErrorInUnit := true }
    if spawnPolicy == .fallible then
      if issues.isEmpty then
        for issue in fallibleSpawnIssues funcs do
          log := log.add {
            code := .modelFailure
            phase := .program
            category := .unsupportedSemantics
            message := issue.message
            file := issue.function.bind (fileOf[·]?)
            function := issue.function
            anchor := { idSpace := .canonical, instruction := issue.instruction }
            prerequisites := #["validated_selected_program"]
            firstErrorInUnit := true }
      else
        log := log.add {
          code := .prerequisiteSkipped
          phase := .program
          category := .skipped
          message := "not inspected: fallible spawn policy requires a valid selected program"
          prerequisites := #["validated_selected_program"]
          firstErrorInUnit := true }
    -- The load-buffering shape, as in translation (unless `--assume-no-lb`).
    if issues.isEmpty && !assumeNoLb then
      log := log.record {
        code := .modelFailure
        phase := .program
        category := .unsupportedSemantics
        message := ""
        prerequisites := #["validated_selected_program"] } (checkLoadBuffering funcs)
    -- The CPU features of inline asm against the program's profile, as in translation
    -- (`checkAsmCpuFeatures`, premise ASM-09). Like the CLI, only for a program whose every
    -- function passed its own check: an asm that no rule accepts is already reported.
    if let some profile := profile then
      if !log.failed && units.all (·.localPassed) then
        log := log.record {
          code := .modelFailure
          phase := .program
          category := .unsupportedSemantics
          message := ""
          prerequisites := #["validated_selected_program"] }
          (checkAsmCpuFeatures funcs profile asmCpuFeatures)
    -- The CLI's emission gates (`EmitParts.checkGroupLimits`, `checkPlaceholders`), so that
    -- both modes agree. Like the CLI, it runs only once every check has passed. Diagnostics
    -- mode takes no emission flags, so this is the default emission (IEEE floats, no std
    -- models, no proof API, the default `SplitBound`) under the declared device, which the
    -- lowering reads; the namespace and prefix only name declarations.
    if !log.failed && units.all (·.localPassed) then
      let parts := emitParts funcs "" #[] spawnPolicy (device := device)
      log := log.record {
        code := .recursiveGroupLimit
        phase := .program
        category := .resourceLimit
        message := ""
        prerequisites := #["validated_selected_program"] } parts.checkGroupLimits
      log := log.record {
        code := .emitterPlaceholder
        phase := .program
        category := .validationFailure
        message := ""
        prerequisites := #["validated_selected_program"] } (checkPlaceholders (parts.render "Diagnostics"))
  if units.any (!·.localPassed) then
    log := { log with complete := false }
  return log

/-- Every bound that can drop or truncate reported diagnostics, stated in the report. -/
def caps (log : Log) : Json := Json.mkObj [
  ("diagnostics", Lean.toJson log.limit), ("diagnostics_per_unit", Lean.toJson log.unitLimit),
  ("payload_bytes", Lean.toJson maxPayloadBytes), ("message_chars", Lean.toJson maxMessageChars),
  ("input_bytes", Lean.toJson maxInputBytes),
  ("function_name_chars", Lean.toJson (1024 : Nat))]

def report (units : Array FileResult) (log : Log) : Json := Json.mkObj [
  ("schema", Lean.toJson (2 : Nat)), ("kind", Lean.toJson "air2lean-check-diagnostics"),
  ("status", Lean.toJson (if log.failed then "rejected" else "checked")),
  ("complete", Lean.toJson log.complete), ("truncated", Lean.toJson log.truncated),
  ("diagnostic_limit", Lean.toJson log.limit), ("diagnostics_observed", Lean.toJson log.observed),
  ("diagnostic_payload_bytes", Lean.toJson log.payloadBytes),
  ("caps", caps log),
  ("capped_units", Json.arr (log.cappedUnits.map fun (file, dropped) =>
    Json.mkObj [("file", Lean.toJson file), ("dropped", Lean.toJson dropped)])),
  ("diagnostics", Json.arr (log.items.map Diagnostic.toJson)),
  ("files", Json.arr (units.map FileResult.toJson)),
  ("scope", Lean.toJson "selected AIR validation; first error within opaque prerequisite units"),
  ("proof_status", Lean.toJson "not_run"), ("runtime_outcomes", Lean.toJson "not_observed"),
  ("dependency_completeness", Lean.toJson "not_attested; direct normalized calls and explicit spawn workers only"),
  ("source_correspondence", Lean.toJson "not_attested")]

/-- Report the exceeded input budget and the size reached, in bytes. -/
def budgetExceeded (budget reached : Nat) : String :=
  s!"AIR input reaches {reached} bytes, over the aggregate input budget of {budget} bytes; \
    the run is not checked"

/-- Charge every returned chunk before decoding or a later I/O failure. The shared counter
survives rejected files. Readers follow `Handle.read`'s requested-size contract; across
serial calls only one byte beyond the aggregate budget is read to detect growth. -/
def readCharged (read : USize → IO ByteArray) (charged : IO.Ref Nat)
    (budget : Nat := maxInputBytes) : IO String := do
  let total ← charged.get
  if total > budget then
    throw (IO.userError (budgetExceeded budget total))
  let bytes ← tryCatch
    (StrictJson.readBounded (fun request => do
      let chunk ← read request
      charged.modify (· + chunk.size)
      return chunk) (budget - total))
    fun error => do
      let reached ← charged.get
      throw (if reached > budget then IO.userError (budgetExceeded budget reached) else error)
  let some contents := String.fromUTF8? bytes | throw (IO.userError "non UTF-8 AIR input")
  return contents

private inductive InputFailure where
  | limit (reached : Nat)
  | read (message : String)

private def readInput (path : System.FilePath) (charged : IO.Ref Nat) : IO (Except InputFailure String) := do
  try
    -- One fresh pre-open metadata snapshot; preserve size-before-kind classification.
    let metadata ← path.metadata
    let reached := (← charged.get) + metadata.byteSize.toNat
    if reached > maxInputBytes then
      return .error (.limit reached)
    unless metadata.type == .file do throw (IO.userError "AIR input must be a regular file")
    match ← (IO.FS.withFile path .read fun handle => readCharged handle.read charged).toBaseIO with
    | .ok contents => return .ok contents
    | .error error =>
      -- A file that grew past the budget while it was read is a limit, as one that was too large.
      let reached ← charged.get
      return .error (if reached > maxInputBytes then .limit reached else .read error.toString)
  catch error => return .error (.read error.toString)

private def scan (a : CheckArgs) : IO (Array FileResult × Log) := do
  let mut log : Log := { limit := a.limit, unitLimit := a.unitLimit }
  let device ← match a.deviceContract with
    | none => pure none
    | some path =>
      match DeviceContract.parse (← StrictJson.readFile path) with
      | .ok contract => pure (some contract)
      | .error message => throw (IO.userError s!"{path}: {message}")
  let entries ← a.directory.readDir
  let paths := ((entries.filter fun e => e.fileName.endsWith ".json").qsort
    (fun x y => decide (x.fileName < y.fileName))).map (·.path)
  if paths.isEmpty then
    return (#[], log.add { (boundary a.directory.toString none .inputRead .input .ioFailure "no *.json files found") with
      fatal := true })
  -- Every selected file is inspected. Exceeding the byte budget is fatal.
  let charged ← IO.mkRef (0 : Nat)
  let mut files : Array String := #[]
  let mut texts : Array String := #[]
  let mut units : Array FileResult := #[]
  for path in paths do
    match ← readInput path charged with
    | .error (.limit reached) =>
      log := log.add { (boundary path.toString none .inputLimit .input .resourceLimit
        (budgetExceeded maxInputBytes reached)) with
        firstErrorInUnit := true, fatal := true }
      units := units.push { file := path.toString }
      log := log.add (skipped path.toString none .decode "readable_input_within_aggregate_budget")
    | .error (.read message) =>
      log := log.add { (boundary path.toString none .inputRead .input .ioFailure message) with
        firstErrorInUnit := true, fatal := true }
      units := units.push { file := path.toString }
      log := log.add (skipped path.toString none .decode "readable_UTF8_input")
    | .ok contents =>
      files := files.push path.toString
      texts := texts.push contents
  let (_, renamed, exportTableText) :=
    Anon.renumberAllWithTable texts (← readExportTableText a.directory)
  let errorTable ← readErrorTable a.directory
  let mut firstProfile : Option BuildProfile := none
  for (file, contents) in files.zip renamed do
    let result := inspect file contents log device a.allocatorModel errorTable a.ioModel
    log := result.2
    if let some profile := result.1.decodedProfile then
      let baseline := firstProfile.getD profile
      firstProfile := some baseline
      for message in BuildProfile.programViolations #[baseline, profile] a.profile a.allowUnqualified do
        log := log.add (boundary file result.1.function .profileFailure .profile .validationFailure message)
    units := units.push { result.1 with decodedProfile := none }
  units := units.qsort (fun x y => decide (x.file < y.file))
  let exportTable ← parseExportTableOf a.directory exportTableText
  return (units, collectProgram units log a.spawnPolicy a.assumeNoLb a.allocatorModel firstProfile
    (a.asmCpuFeatures.getD []) exportTable a.assumeWeakExports device a.ioModel)

def runCheck (args : List String) : IO UInt32 := do
  let result ← match parseCheckArgs args with
    | .error message => pure (#[], ({ } : Log).add {
        code := .cliArguments
        phase := .cli
        category := .malformedInput
        message
        firstErrorInUnit := true
        fatal := true })
    | .ok a =>
      try scan a catch error =>
        pure (#[], ({ limit := a.limit, unitLimit := a.unitLimit } : Log).add {
          code := .inputRead
          phase := .input
          category := .ioFailure
          message := error.toString
          firstErrorInUnit := true
          fatal := true })
  IO.println (report result.1 result.2).compress
  return if result.2.failed then 1 else 0

end Air2Lean.Diagnostics
