import Air2Lean
import Air2Lean.UndefFlow
import Air2Lean.Emit
import Air2Lean.Air.Anon
import Air2Lean.Diagnose
import Air2Lean.SourceMap
import Air2Lean.ModuleSplit
import Air2Lean.RuntimeRevision
import Air2Lean.Device
import Air2Lean.Certificate
import Air2Lean.CanonCertificate
import Air2Lean.RawCertificate
import Air2Lean.Census
import Air2Lean.LibmLink
import Air2Lean.OpTable

/-!
# CLI

`air2lean <air-dir> -o <out.lean> --namespace <Ns> [--prefix <p>]` reads every `*.json` file in
`<air-dir>` (`docs/air-json.md`), parses + normalizes + checks each into a `Func`
(`Air2Lean/Air/{Json,Normalize}.lean`, `Air2Lean/Check.lean`), then emits them all as one Lean
file (`Air2Lean/Emit.lean`) importing `ZigLean`, under `namespace <Ns>`. Before parsing, each
`__anon_<n>` of a generic instance gets a stable number (`Air2Lean/Air/Anon.lean`).

Exits 1 with a message on any error at any stage: a bad flag, an unparsable/unsupported AIR
file, or a function outside the checked subset.

`--timing-json <path>` additionally writes per-phase monotonic wall times after a successful
run (`docs/perf-budgets.md`). It only observes the stages; the Lean output is unchanged.
`--source-map-json <path>` likewise writes a per-function source map and canonical bodies
for semantic fingerprints (`docs/stable-generation.md`, `Air2Lean/SourceMap.lean`).
`--split-modules <Root>` writes the same declarations as one module per call group under
`<out>/` plus an umbrella `-o` module (`docs/modular-output.md`, `Air2Lean/ModuleSplit.lean`).
`--air-certificate <path> --air-certificate-import <Module>` likewise writes a Lean file of
AIR semantics certificates against the generated module `<Module>`
(`docs/air-semantics.md`, `Air2Lean/Certificate.lean`).
-/

namespace Air2Lean

/-- The sources this CLI was built from (`Air2Lean/Revision.lean`). -/
def translator : Revision.Translator := translator_revision%

def usage : String :=
  "usage: air2lean <air-dir> -o <out.lean> --namespace <Ns> [--prefix <p>] " ++
    "[--float-semantics ieee|compiler-rt] [--spawn-policy available|fallible] [--profile legacy-abi64-le|abi64-le-v1|abi64-be-v1] [--allow-unqualified-build-mode] [--assume-no-libc] [--assume-platform-libm] [--assume-asm-cpu-features <f,...>] [--assume-weak-exports] [--model-registry <json>] [--model-registry-template] [--proof-api] [--name-bool-enc] [--assume-no-lb] [--timing-json <json>] [--source-map-json <json>] [--split-modules <Module>] [--split-weight <n>] [--split-group-weight <n>] [--split-group-members <n>] [--device-contract <json>] [--air-certificate <lean> --air-certificate-import <Module>] [--canon-certificate] [--canon-trace-json <json>] [--semantics-census-json <json>] [--io-model std|translated]\n" ++
    "       air2lean --diagnostics-json <air-dir> [--profile <name>] [--allow-unqualified-build-mode] [--diagnostic-limit 1..4096] [--unit-diagnostic-limit 1..4096] [--spawn-policy available|fallible] [--assume-no-lb] [--assume-weak-exports] [--assume-asm-cpu-features <f,...>] [--device-contract <json>] [--io-model std|translated]\n" ++
    "       air2lean --print-op-table\n" ++
    "       air2lean --print-asm-feature-table\n" ++
    "       air2lean --print-asm-isa-table\n" ++
    "       air2lean --print-asm-backend-probes"

def help : String :=
  "Translate exported Zig AIR JSON into Lean definitions.\n\n" ++ usage ++
  "\n\nArguments:\n" ++
  "  <air-dir>                    Directory of JSON files from the patched Zig compiler.\n" ++
  "  -o <out.lean>                Lean file to write (required).\n" ++
  "  --namespace <Ns>             Lean namespace, such as My.Program (required).\n" ++
  "  --prefix <p>                 Trim this prefix from emitted function names.\n" ++
  "  --float-semantics <mode>      ieee (default) or compiler-rt; see docs/floats.md.\n" ++
  "  --spawn-policy <policy>      available (default) or fallible; see docs/spawn-failure.md.\n" ++
  "  --profile <name>             Require this input build profile; see docs/profiles.md.\n" ++
  "                               AIR schemas 1-11 need --profile legacy-abi64-le.\n" ++
  "  --allow-unqualified-build-mode  Also translate AIR of a build mode/backend that\n" ++
  "                               docs/build-modes.md does not qualify (recorded in the header).\n" ++
  "  --assume-no-libc             The program links no libc: admit the f128 ops that call long double\n" ++
  "                               libm routines where c_longdouble is f128 (recorded in the header).\n" ++
  "  --assume-platform-libm       The platform's f32/f64 transcendental routines meet LibmContract\n" ++
  "                               (premise MTH-08; recorded in the header); see docs/floats.md.\n" ++
  "  --assume-asm-cpu-features <f,...>  Admit inline asm that needs these CPU features (lzcnt,popcnt)\n" ++
  "                               although the profile's CPU lacks them: the running CPU has them\n" ++
  "                               (premise ASM-09; recorded in the header). Other asm whose feature\n" ++
  "                               the profile lacks stays rejected; see docs/volatile-effects.md.\n" ++
  "  --assume-weak-exports        Bind an extern call to the program's weak definition of the symbol: the\n" ++
  "                               image links no other definition (premise EXT-07; recorded in the header).\n" ++
  "  --model-registry <json>      Bind external calls to user models; see docs/external-models.md.\n" ++
  "  --model-registry-template    Write a registry template to -o instead of Lean.\n" ++
  "  --proof-api                  Emit stable model/unfold/loop-step lemmas; see docs/generated-code.md.\n" ++
  "  --name-bool-enc              Declare `boolEnc`, the translation's `bool` encoding, for statements\n" ++
  "                               about `bool` memory; see docs/generated-code.md#the-bool-encoding.\n" ++
  "  --split-weight <n>           Split bodies heavier than n into part definitions (default: the\n" ++
  "                               measured bound); see docs/generated-code.md#split-bodies.\n" ++
  "  --split-group-weight <n>     Reject a recursive declaration group (one mutual block) whose total\n" ++
  "                               weight exceeds n (default: the measured bound); see\n" ++
  "                               docs/generated-code.md#split-bodies.\n" ++
  "  --split-group-members <n>    Reject a recursive declaration group of more than n definitions\n" ++
  "                               (default: the measured bound).\n" ++
  "  --device-contract <json>     Model volatile integer accesses as device events; see docs/volatile-effects.md.\n" ++
  "  --io-model <mode>            std (default) or translated: std.Io as an open interface; see\n" ++
  "                               docs/interfaces.md.\n" ++
  "  --assume-no-lb               Accept relaxed load-then-store code (premise ORD-02); see docs/std-models.md.\n" ++
  "  --diagnostics-json           Check only and print JSON diagnostics; see docs/diagnostics.md.\n" ++
  "  --diagnostic-limit <n>       Diagnostics to report in that mode (1..4096).\n" ++
  "  --unit-diagnostic-limit <n>  Diagnostics to report per input file in that mode (1..4096).\n" ++
  "  --timing-json <json>         Also write per-phase wall times; see docs/perf-budgets.md.\n" ++
  "  --source-map-json <json>     Also write source maps for fingerprints; see docs/stable-generation.md.\n" ++
  "  --split-modules <Module>     Write one module per call group; -o is the umbrella <Module>.\n" ++
  "                               See docs/modular-output.md.\n" ++
  "  --air-certificate <lean>     Also write AIR semantics certificates; see docs/air-semantics.md.\n" ++
  "                               If it cannot be built, the translation fails before any write.\n" ++
  "  --air-certificate-import <M> The module the certificates import (the generated -o file).\n" ++
  "  --canon-certificate          Check native debug-ID binding; print JSON evidence, no files.\n" ++
  "  --canon-certificate-with-source  Print that JSON line followed by the generated Lean source.\n" ++
  "  --canon-trace-json <json>    Also write each function's Canon rewrites that changed it (JSON).\n" ++
  "  --semantics-census-json <json>  Also write why each function is outside the AIR semantics or has no\n" ++
  "                               certificate (JSON); see docs/air-semantics.md.\n" ++
  "  --print-op-table             Print every known AIR tag's op, effect class and emitter route (JSON).\n" ++
  "  --print-asm-feature-table    Print the CPU features of every inline-asm instruction (JSON).\n" ++
  "  --print-asm-isa-table        Print which inline-asm allowlist entries the instruction model covers (JSON).\n" ++
  "  --print-asm-backend-probes   Print the probe instances of every modelled instruction form and the\n" ++
  "                               backend table's qualified shapes (JSON).\n" ++
  "  -h, --help                  Show this help.\n\n" ++
  "Supported AIR: Zig " ++ ZigVersion.helpList ++ ", a checked subset only;\n" ++
  "see docs/support-matrix.md for versions, examples and open requirements.\n\n" ++
  "Example:\n" ++
  "  lake exe air2lean out -o MyGen.lean --namespace My --prefix myfile.\n\n" ++
  "To translate a Zig source file, use scripts/translate.sh instead.\n" ++
  "Check setup with scripts/doctor.sh; start with docs/getting-started.md.\n" ++
  "Generated definitions describe the program; properties need separate proofs."

structure Args where
  airDir : System.FilePath
  outPath : System.FilePath
  ns : String
  prefix_ : String
  /-- `--float-semantics` (default `ieee`; `docs/floats.md` §Semantics, `Air2Lean/Emit.lean`'s
  `FloatSemantics`). -/
  floatSemantics : FloatSemantics
  spawnSemantics : SpawnSemantics := .available
  profile : Option String
  modelRegistry : Option String
  registryTemplate : Bool := false
  proofApi : Bool := false
  /-- `--name-bool-enc`: declare the `bool` dictionary as `boolEnc` (`emitBoolEnc`). -/
  nameBoolEnc : Bool := false
  /-- `--allow-unqualified-build-mode`: admit a profile outside `BuildProfile.qualifiedBuilds`
  (`docs/build-modes.md`); recorded in the generated header. -/
  allowUnqualified : Bool := false
  /-- `--assume-no-lb`: accept the load-buffering shape (`checkLoadBuffering`, premise ORD-02). -/
  assumeNoLb : Bool := false
  /-- `--assume-no-libc` (`Dialect.noLibc`); recorded in the generated header. -/
  assumeNoLibc : Bool := false
  /-- `--assume-platform-libm` (`BuildProfile.platformLibm`, premise MTH-08); recorded in the
  generated header with the platform's libm. -/
  assumePlatformLibm : Bool := false
  /-- `--assume-asm-cpu-features <f,...>`: the features that `checkAsmCpuFeatures` admits
  although the profile lacks them (premise ASM-09; `parseAsmCpuFeatures`); recorded in the
  generated header. -/
  asmCpuFeatures : Option (List String) := none
  /-- `--assume-weak-exports`: `resolveExterns` binds an extern call to a weak definition
  (premise EXT-07); recorded in the generated header. -/
  assumeWeakExports : Bool := false
  /-- `--timing-json`: per-phase timing report path (`docs/perf-budgets.md`). -/
  timingJson : Option String := none
  /-- `--source-map-json`: per-function source map sidecar (`docs/stable-generation.md`). -/
  sourceMapJson : Option String := none
  /-- `--split-modules`: the umbrella module name (`docs/modular-output.md`). -/
  splitModules : Option String := none
  /-- `--split-weight`: the weight above which a body is split into `part` definitions
  (`SplitBound`, `docs/generated-code.md` §Split bodies); default the measured bound. -/
  splitWeight : Option Nat := none
  /-- `--split-group-weight`: the bound on a recursive declaration group's total weight
  (`SplitBound.groupWeight`, `groupConcWeight`); default the measured bound. -/
  splitGroupWeight : Option Nat := none
  /-- `--split-group-members`: the bound on a recursive declaration group's number of definitions
  (`SplitBound.groupMembers`); default the measured bound. -/
  splitGroupMembers : Option Nat := none
  /-- `--device-contract`: the declared device (`docs/volatile-effects.md`, L13). -/
  deviceContract : Option String := none
  /-- `--air-certificate`: AIR semantics certificate path (`docs/air-semantics.md`). -/
  airCertificate : Option String := none
  /-- `--air-certificate-import`: the Lean module of the `-o` output, for the certificate. -/
  airCertificateImport : Option String := none
  /-- Print only the final canonicalization step's certificate, relative to `Sem`. -/
  canonCertificate : Bool := false
  canonSource : Bool := false
  /-- `--canon-trace-json`: each function's fired Canon rewrites (`Raw.canonicalizeTraced`) and
  the whole rewrite list, for `scripts/gen-integrity.py`'s coverage of the rewrites. -/
  canonTraceJson : Option String := none
  /-- `--semantics-census-json`: what `Sem` and the certificates leave out (`Census.report`), for
  `tests/roadmap/air-semantics/census.py`. -/
  semanticsCensusJson : Option String := none
  /-- `--io-model` (default `std`; `docs/interfaces.md` §`std.Io`). -/
  ioModel : IoModel := .std

/-- Remove `--<flag> V` (or `--<flag>=V`) from `args`; at most once. -/
private def takeModelFlag {α : Type} (flag : String) (parse : String → Except String α)
    (args : List String) : Except String (Option α × List String) := do
  let rec go (args : List String) (seen : Option α) (acc : List String) :
      Except String (Option α × List String) := do
    match args with
    | [] => pure (seen, acc.reverse)
    | a :: rest =>
      if a != flag then go rest seen (a :: acc) else
      match rest with
      | [] => throw s!"missing value for {flag}\n{usage}"
      | v :: rest =>
        if seen.isSome then throw s!"duplicate {flag}\n{usage}"
        let mode ← (parse v).mapError (fun message => s!"{message}\n{usage}")
        go rest (some mode) acc
  go (splitModelFlags args) none []

private partial def parseArgsGo (args : List String)
    (airDir outPath ns prefix_ floatSemantics profile modelRegistry spawnPolicy : Option String)
    (registryTemplate : Bool) : Except String Args :=
  match args with
  | [] =>
    match airDir, outPath, ns with
    | some airDir, some outPath, some ns => do
      let spawning ← match spawnPolicy with
        | none => pure .available
        | some value => (parseSpawnPolicy value).mapError (fun message => s!"{message}\n{usage}")
      let word := floatSemantics.getD FloatSemantics.ieee.name
      let some floatSemantics := FloatSemantics.ofName? word
        | .error s!"invalid --float-semantics '{word}' (want 'ieee' or 'compiler-rt')\n{usage}"
      .ok { airDir, outPath, ns, prefix_ := prefix_.getD "", floatSemantics, spawnSemantics := spawning, profile, modelRegistry, registryTemplate }
    | none, _, _ => .error s!"missing <air-dir>\n{usage}"
    | _, none, _ => .error s!"missing -o <out.lean>\n{usage}"
    | _, _, none => .error s!"missing --namespace <Ns>\n{usage}"
  | "-o" :: v :: rest => parseArgsGo rest airDir (some v) ns prefix_ floatSemantics profile modelRegistry spawnPolicy registryTemplate
  | "--namespace" :: v :: rest => parseArgsGo rest airDir outPath (some v) prefix_ floatSemantics profile modelRegistry spawnPolicy registryTemplate
  | "--prefix" :: v :: rest => parseArgsGo rest airDir outPath ns (some v) floatSemantics profile modelRegistry spawnPolicy registryTemplate
  | "--float-semantics" :: v :: rest => parseArgsGo rest airDir outPath ns prefix_ (some v) profile modelRegistry spawnPolicy registryTemplate
  | "--spawn-policy" :: v :: rest =>
    if spawnPolicy.isSome then .error s!"duplicate --spawn-policy\n{usage}"
    else parseArgsGo rest airDir outPath ns prefix_ floatSemantics profile modelRegistry (some v) registryTemplate
  | "--profile" :: v :: rest => parseArgsGo rest airDir outPath ns prefix_ floatSemantics (some v) modelRegistry spawnPolicy registryTemplate
  | "--model-registry" :: v :: rest => parseArgsGo rest airDir outPath ns prefix_ floatSemantics profile (some v) spawnPolicy registryTemplate
  | "--proof-api" :: rest =>
    (parseArgsGo rest airDir outPath ns prefix_ floatSemantics profile modelRegistry spawnPolicy registryTemplate).map
      (fun a => { a with proofApi := true })
  | "--name-bool-enc" :: rest =>
    (parseArgsGo rest airDir outPath ns prefix_ floatSemantics profile modelRegistry spawnPolicy registryTemplate).map
      (fun a => { a with nameBoolEnc := true })
  | "--allow-unqualified-build-mode" :: rest =>
    (parseArgsGo rest airDir outPath ns prefix_ floatSemantics profile modelRegistry spawnPolicy registryTemplate).map
      (fun a => { a with allowUnqualified := true })
  | "--assume-no-lb" :: rest =>
    (parseArgsGo rest airDir outPath ns prefix_ floatSemantics profile modelRegistry spawnPolicy registryTemplate).map
      (fun a => { a with assumeNoLb := true })
  | "--assume-no-libc" :: rest =>
    (parseArgsGo rest airDir outPath ns prefix_ floatSemantics profile modelRegistry spawnPolicy registryTemplate).map
      (fun a => { a with assumeNoLibc := true })
  | "--assume-platform-libm" :: rest =>
    (parseArgsGo rest airDir outPath ns prefix_ floatSemantics profile modelRegistry spawnPolicy registryTemplate).map
      (fun a => { a with assumePlatformLibm := true })
  | "--assume-weak-exports" :: rest =>
    (parseArgsGo rest airDir outPath ns prefix_ floatSemantics profile modelRegistry spawnPolicy registryTemplate).map
      (fun a => { a with assumeWeakExports := true })
  | "--assume-asm-cpu-features" :: v :: rest => do
    let features ← (parseAsmCpuFeatures v).mapError (fun message => s!"{message}\n{usage}")
    let a ← parseArgsGo rest airDir outPath ns prefix_ floatSemantics profile modelRegistry spawnPolicy registryTemplate
    if a.asmCpuFeatures.isSome then .error s!"duplicate --assume-asm-cpu-features\n{usage}"
    else .ok { a with asmCpuFeatures := some features }
  | "--model-registry-template" :: rest => parseArgsGo rest airDir outPath ns prefix_ floatSemantics profile modelRegistry spawnPolicy true
  | "--timing-json" :: v :: rest => do
    let a ← parseArgsGo rest airDir outPath ns prefix_ floatSemantics profile modelRegistry spawnPolicy registryTemplate
    if a.timingJson.isSome then .error s!"duplicate --timing-json\n{usage}"
    else .ok { a with timingJson := some v }
  | "--source-map-json" :: v :: rest => do
    let a ← parseArgsGo rest airDir outPath ns prefix_ floatSemantics profile modelRegistry spawnPolicy registryTemplate
    if a.sourceMapJson.isSome then .error s!"duplicate --source-map-json\n{usage}"
    else .ok { a with sourceMapJson := some v }
  | "--split-modules" :: v :: rest => do
    let a ← parseArgsGo rest airDir outPath ns prefix_ floatSemantics profile modelRegistry spawnPolicy registryTemplate
    if a.splitModules.isSome then .error s!"duplicate --split-modules\n{usage}"
    else .ok { a with splitModules := some v }
  | "--split-weight" :: v :: rest => do
    let a ← parseArgsGo rest airDir outPath ns prefix_ floatSemantics profile modelRegistry spawnPolicy registryTemplate
    let some n := v.toNat? | .error s!"invalid --split-weight '{v}' (want a number of at least 2)\n{usage}"
    if n < 2 then .error s!"invalid --split-weight '{v}' (want a number of at least 2)\n{usage}"
    else if a.splitWeight.isSome then .error s!"duplicate --split-weight\n{usage}"
    else .ok { a with splitWeight := some n }
  | "--split-group-weight" :: v :: rest => do
    let a ← parseArgsGo rest airDir outPath ns prefix_ floatSemantics profile modelRegistry spawnPolicy registryTemplate
    let some n := v.toNat? | .error s!"invalid --split-group-weight '{v}' (want a number of at least 2)\n{usage}"
    if n < 2 then .error s!"invalid --split-group-weight '{v}' (want a number of at least 2)\n{usage}"
    else if a.splitGroupWeight.isSome then .error s!"duplicate --split-group-weight\n{usage}"
    else .ok { a with splitGroupWeight := some n }
  | "--split-group-members" :: v :: rest => do
    let a ← parseArgsGo rest airDir outPath ns prefix_ floatSemantics profile modelRegistry spawnPolicy registryTemplate
    let some n := v.toNat? | .error s!"invalid --split-group-members '{v}' (want a number of at least 1)\n{usage}"
    if n < 1 then .error s!"invalid --split-group-members '{v}' (want a number of at least 1)\n{usage}"
    else if a.splitGroupMembers.isSome then .error s!"duplicate --split-group-members\n{usage}"
    else .ok { a with splitGroupMembers := some n }
  | "--device-contract" :: v :: rest => do
    let a ← parseArgsGo rest airDir outPath ns prefix_ floatSemantics profile modelRegistry spawnPolicy registryTemplate
    if a.deviceContract.isSome then .error s!"duplicate --device-contract\n{usage}"
    else .ok { a with deviceContract := some v }
  | "--air-certificate" :: v :: rest => do
    let a ← parseArgsGo rest airDir outPath ns prefix_ floatSemantics profile modelRegistry spawnPolicy registryTemplate
    if a.airCertificate.isSome then .error s!"duplicate --air-certificate\n{usage}"
    else .ok { a with airCertificate := some v }
  | "--air-certificate-import" :: v :: rest => do
    let a ← parseArgsGo rest airDir outPath ns prefix_ floatSemantics profile modelRegistry spawnPolicy registryTemplate
    if a.airCertificateImport.isSome then .error s!"duplicate --air-certificate-import\n{usage}"
    else .ok { a with airCertificateImport := some v }
  | "--canon-certificate" :: rest | "--canon-certificate-with-source" :: rest => do
    let a ← parseArgsGo rest airDir outPath ns prefix_ floatSemantics profile modelRegistry spawnPolicy registryTemplate
    if a.canonCertificate then .error s!"duplicate --canon-certificate\n{usage}"
    else .ok { a with canonCertificate := true, canonSource := args.head? == some "--canon-certificate-with-source" }
  | "--canon-trace-json" :: v :: rest => do
    let a ← parseArgsGo rest airDir outPath ns prefix_ floatSemantics profile modelRegistry spawnPolicy registryTemplate
    if a.canonTraceJson.isSome then .error s!"duplicate --canon-trace-json\n{usage}"
    else .ok { a with canonTraceJson := some v }
  | "--semantics-census-json" :: v :: rest => do
    let a ← parseArgsGo rest airDir outPath ns prefix_ floatSemantics profile modelRegistry spawnPolicy registryTemplate
    if a.semanticsCensusJson.isSome then .error s!"duplicate --semantics-census-json\n{usage}"
    else .ok { a with semanticsCensusJson := some v }
  | ["--device-contract"] | ["--assume-asm-cpu-features"] | ["-o"] | ["--namespace"] | ["--prefix"] | ["--float-semantics"] | ["--profile"] | ["--model-registry"] | ["--spawn-policy"] | ["--timing-json"] | ["--source-map-json"] | ["--split-modules"] | ["--split-weight"] | ["--split-group-weight"] | ["--split-group-members"] | ["--air-certificate"] | ["--air-certificate-import"] | ["--canon-trace-json"] | ["--semantics-census-json"] =>
    .error s!"missing value for {args.head!}\n{usage}"
  | v :: rest =>
    if v.startsWith "-" then .error s!"unknown option: '{v}'\n{usage}"
    else if airDir.isNone then parseArgsGo rest (some v) outPath ns prefix_ floatSemantics profile modelRegistry spawnPolicy registryTemplate
    else .error s!"unexpected argument: '{v}'\n{usage}"

def parseArgs (args : List String) : Except String Args := do
  let (ioModel, args) ← takeModelFlag "--io-model" parseIoModel args
  let a ← parseArgsGo args none none none none none none none none false
  let a := { a with ioModel := ioModel.getD .std }
  if a.registryTemplate && a.modelRegistry.isSome then
    throw "--model-registry-template cannot be combined with --model-registry"
  if a.registryTemplate && a.spawnSemantics == .fallible then
    throw "--model-registry-template cannot be combined with --spawn-policy fallible"
  if a.timingJson == some a.outPath.toString then
    throw s!"--timing-json must not name the -o output '{a.outPath}'\n{usage}"
  if let some path := a.sourceMapJson then
    if path == a.outPath.toString || a.timingJson == some path then
      throw s!"--source-map-json must not name the -o output or the --timing-json report\n{usage}"
    if a.registryTemplate then
      throw "--source-map-json cannot be combined with --model-registry-template"
  if let some root := a.splitModules then
    if a.registryTemplate then
      throw "--split-modules cannot be combined with --model-registry-template"
    unless ModuleSplit.validRoot root do
      throw s!"invalid --split-modules '{root}': use a dot-separated module name, such as Proofs.Ex.Gen\n{usage}"
    -- The parts import each other by module name, so the umbrella must sit at that module's path.
    unless ModuleSplit.matchesOutput root a.outPath.toString do
      throw s!"--split-modules {root} needs -o ending in {root.replace "." "/"}.lean\n{usage}"
    let manifest := (ModuleSplit.manifestPath a.outPath).toString
    if a.timingJson == some manifest || a.sourceMapJson == some manifest then
      throw s!"--timing-json and --source-map-json must not name the module manifest {manifest}\n{usage}"
  if a.registryTemplate && a.deviceContract.isSome then
    throw "--device-contract cannot be combined with --model-registry-template"
  if a.airCertificate.isSome != a.airCertificateImport.isSome then
    throw s!"--air-certificate and --air-certificate-import go together\n{usage}"
  if let some genModule := a.airCertificateImport then
    unless ModuleSplit.validRoot genModule do
      throw s!"invalid --air-certificate-import '{genModule}': use a dot-separated module name\n{usage}"
    if let some root := a.splitModules then
      unless genModule == root do
        throw "--air-certificate-import must name the --split-modules umbrella"
  if let some path := a.airCertificate then
    if path == a.outPath.toString || a.timingJson == some path || a.sourceMapJson == some path then
      throw s!"--air-certificate must not name another output\n{usage}"
    if a.registryTemplate then
      throw "--air-certificate cannot be combined with --model-registry-template"
  if let some path := a.canonTraceJson then
    if path == a.outPath.toString || a.timingJson == some path || a.sourceMapJson == some path ||
        a.airCertificate == some path then
      throw s!"--canon-trace-json must not name another output\n{usage}"
    if a.registryTemplate || a.canonCertificate then
      throw "--canon-trace-json cannot be combined with --model-registry-template or --canon-certificate"
  if let some path := a.semanticsCensusJson then
    if #[some a.outPath.toString, a.timingJson, a.sourceMapJson, a.airCertificate, a.canonTraceJson].contains
        (some path) then
      throw s!"--semantics-census-json must not name another output\n{usage}"
    if a.registryTemplate || a.canonCertificate || a.splitModules.isSome then
      throw "--semantics-census-json cannot be combined with --model-registry-template, \
        --canon-certificate or --split-modules"
  unless (a.ns.splitOn ".").all (fun part => !part.isEmpty && mangleField part == part) do
    throw s!"invalid --namespace '{a.ns}': use dot-separated Lean identifiers, such as My.Program\n{usage}"
  if let some p := a.profile then
    unless p == BuildProfile.legacyName || p == BuildProfile.currentName || p == BuildProfile.bigEndianName do
      throw s!"invalid --profile '{p}'\n{usage}"
  pure a

/-- Shared checked path for parsed AIR; metadata remains available to the CLI. -/
def processRaw (raw : Raw.RawFunc) : Except String Func := do
  let f ← normalize raw
  check f
  pure f

/-- Parse, normalize, and check one AIR JSON file's contents into a `Func`. -/
def processOne (contents : String) : Except String Func := do
  processRaw (← Raw.parseFile contents)

/-- Evaluate one pure stage between two monotonic clock reads; returns elapsed nanoseconds.
Observation only: the value is exactly `fn ()`. -/
@[noinline] private def timed (fn : Unit → α) : IO (α × Nat) := do
  let start ← IO.monoNanosNow
  let value ← IO.lazyPure fn
  let stop ← IO.monoNanosNow
  pure (value, stop - start)

/-- Per-phase totals for `--timing-json` (nanoseconds, summed over AIR files). -/
structure PhaseTimes where
  read : Nat := 0
  renumber : Nat := 0
  parse : Nat := 0
  normalize : Nat := 0
  check : Nat := 0
  emit : Nat := 0
  write : Nat := 0

private def writeTiming (path : String) (t : PhaseTimes) (files functions inputBytes outputBytes : Nat) :
    IO Unit := do
  let ns (n : Nat) : Lean.Json := Lean.toJson n
  let report := Lean.Json.mkObj [("schema", .str "air2lean-timing/1"),
    ("files", ns files), ("functions", ns functions),
    ("input_bytes", ns inputBytes), ("output_bytes", ns outputBytes),
    ("phases_ns", Lean.Json.mkObj [("read", ns t.read), ("renumber", ns t.renumber),
      ("parse", ns t.parse), ("normalize", ns t.normalize), ("check", ns t.check),
      ("emit", ns t.emit), ("write", ns t.write)])]
  try IO.FS.writeFile path (report.compress ++ "\n") catch e =>
    throw (IO.userError s!"writing timing report {path}: {e}")

def die (msg : String) : IO UInt32 := do
  IO.eprintln msg
  pure 1

/-- A requested certificate that cannot be built fails the whole translation closed, before any
output is written: neither the Lean output nor any sidecar appears. Functions outside the
certificate fragment are not failures (the certificate lists them with their reasons); this is
for a certificate that cannot be built at all. (A later file-system error writing an output is
reported as such and may leave the outputs written before it.) -/
private def certificateFailure (reason : String) : String :=
  s!"--air-certificate: cannot build the AIR certificate, nothing written: {reason}"

/-- Construction data from the current renderer's fresh compiled modules. It is never an
assurance admission; the resulting certificate still goes through the kernel. -/
private def certificateMetadata (genModule : String) (modules : Array Lean.Json) : IO Lean.Json := do
  let app ← IO.appPath
  let nativeRoot := (List.range 4).foldl (fun (p : System.FilePath) _ => p.parent.getD p) app
  let cwd ← IO.currentDir
  let root ← if ← (nativeRoot / "scripts/certificate-query.py").pathExists then pure nativeRoot
    else pure cwd
  let script := root / "scripts/certificate-query.py"
  unless ← script.pathExists do
    throw (IO.userError "AIR certificates require the air2lean Lean workspace and scripts/certificate-query.py")
  let input := Lean.Json.mkObj [("module", .str genModule), ("modules", .arr modules),
    ("translator", Lean.toJson translator), ("runtime", Lean.toJson runtime)]
  let result ← IO.Process.output { cmd := "python3", args := #["-B", script.toString], cwd := some root }
    (some input.compress)
  unless result.exitCode == 0 do
    throw (IO.userError result.stderr)
  match Lean.Json.parse result.stdout with
  | .ok metadata => pure metadata
  | .error error => throw (IO.userError s!"invalid certificate compiler metadata: {error}")

/-- Resolve existing aliases and missing output suffixes without creating directories. -/
private partial def outputIdentity (path : System.FilePath) : IO System.FilePath := do
  try
    let identity ← IO.FS.realPath path
    let metadata ← path.metadata
    if metadata.type == .file && metadata.numLinks > 1 then
      throw (IO.userError s!"cannot publish a hard-linked output {path}")
    pure identity
  catch error =>
    match error with
    | .noFileOrDirectory .. =>
      -- A dangling alias may acquire a target when another planned output is written.
      let metadata ← try pure (some (← path.symlinkMetadata)) catch e =>
        match e with
        | .noFileOrDirectory .. => pure none
        | _ => throw e
      if metadata.isSome then
        throw (IO.userError s!"cannot resolve output alias {path}")
      let some parent := path.parent | throw error
      let some name := path.fileName | throw error
      let parent ← outputIdentity parent
      pure (if name == "." then parent else if name == ".." then parent.parent.getD parent else parent / name)
    | _ => throw error

private def run (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error e => die e
  | .ok a =>
    let entries ← try a.airDir.readDir catch e =>
      throw (IO.userError s!"reading AIR directory {a.airDir}: {e}")
    let jsonPaths :=
      ((entries.filter fun e => e.fileName.endsWith ".json").qsort
        (fun a b => decide (a.fileName < b.fileName))).map (·.path)
    if jsonPaths.isEmpty then
      die (s!"no *.json files found in {a.airDir}\n" ++
        "Export AIR with the patched Zig compiler first, or use scripts/translate.sh.\n" ++
        "Check the dump filter and make functions reachable with export fn or comptime references.")
    else
      let mut times : PhaseTimes := {}
      let readStart ← IO.monoNanosNow
      let texts ← jsonPaths.mapM fun path => do
        try StrictJson.readFile path catch e =>
          throw (IO.userError s!"reading AIR file {path}: {e}")
      let errorTable ← readErrorTable a.airDir
      let exportTableText ← readExportTableText a.airDir
      let (models, interfaces) ← match a.modelRegistry with
        | none => pure (#[], #[])
        | some path =>
          let contents ← StrictJson.readFile path
          match ModelRegistry.parse contents, ModelRegistry.parseInterfaces contents with
          | .ok models, .ok interfaces => pure (models, interfaces)
          | .error error, _ | _, .error error => throw (IO.userError error)
      -- The generated proof lemmas do not take the environment (`Ext`).
      if !interfaces.isEmpty && a.proofApi then
        throw (IO.userError "--proof-api does not support open interfaces \
          (the model registry's 'interfaces', docs/interfaces.md)")
      let device ← match a.deviceContract with
        | none => pure none
        | some path =>
          match DeviceContract.parse (← StrictJson.readFile path) with
          | .ok contract => pure (some contract)
          | .error error => throw (IO.userError s!"{path}: {error}")
      times := { times with read := (← IO.monoNanosNow) - readStart }
      -- Preserve the historical <full name>.json emission order even when storage
      -- uses hashes or project staging names. Cache before anonymous renumbering.
      -- The export table names functions too: it is renumbered with them.
      let ((originalNames, rewrittenTexts, exportTableText), renumberNs) ←
        timed fun _ => Anon.renumberAllWithTable texts exportTableText
      let exportTable ← parseExportTableOf a.airDir exportTableText
      times := { times with renumber := renumberNs }
      let mut profiles : Array BuildProfile := #[]
      let mut funcs : Array Func := #[]
      let mut canonSnapshots : Array (Nat × Func × Func) := #[]
      -- Each function's fired Canon rewrites, for the AIR certificate's report (on its two lines,
      -- `CanonCertificate.reportLines`) and for `--canon-trace-json` (all of them).
      let mut canonFired : Array (String × Array String × Array String) := #[]
      let mut canonTrace : Array (String × Array String) := #[]
      -- Each function before its rewrites, for the certificate's theorems about it (`RawCertificate`).
      let mut exported : Array (Except String RawCertificate.Exported) := #[]
      let mut err : Option String := none
      for (path, contents) in jsonPaths.zip rewrittenTexts do
        if err.isNone then
          -- Same stage order as `processRaw` (normalize, check), timed separately.
          let (parsed, parseNs) ← timed fun _ => Raw.parseFile contents a.ioModel
          times := { times with parse := times.parse + parseNs }
          match parsed with
          | .error e => err := some s!"{path}: {e}"
          | .ok raw =>
            profiles := profiles.push raw.profile
            let (normalized, normalizeNs) ← timed fun _ => (do
              if a.canonCertificate then
                let (offset, before, after) ← normalizeDebugTrace raw
                let before ← withErrorTable before errorTable
                let after ← withErrorTable after errorTable
                pure (after, some (offset, before, after), #[], #[], #[], .error "")
              else
                let certifies := a.airCertificate.isSome || a.semanticsCensusJson.isSome
                let (f, steps) ← normalizeTraced raw (track := certifies || a.canonTraceJson.isSome)
                let f ← withErrorTable f errorTable
                let (trusted, ubRefined) := if certifies then
                  CanonCertificate.reportLines (withErrorTable · errorTable) steps else (#[], #[])
                -- Each fired rewrite's input is the output of the one before it.
                let first : Except String Func := match steps[0]? with
                  | some (name, pair) => (pair.map (·.1)).elim (.error s!"the input of `{name}` does not decode")
                      (withErrorTable · errorTable)
                  | none => .ok f
                pure (f, none, steps.map (·.1), trusted, ubRefined,
                  if a.airCertificate.isNone then .error "no certificate" else first.map fun func =>
                    ({ func, steps := CanonCertificate.chainSteps steps } : RawCertificate.Exported))
              : Except String (Func × Option (Nat × Func × Func) × Array String × Array String × Array String ×
                  Except String RawCertificate.Exported))
            times := { times with normalize := times.normalize + normalizeNs }
            match normalized with
            | .error e => err := some s!"{path}: {e}"
            | .ok (f, snapshot, fired, trusted, ubRefined, before) =>
              if let some pair := snapshot then canonSnapshots := canonSnapshots.push pair
              else
                canonFired := canonFired.push (f.name, trusted, ubRefined)
                canonTrace := canonTrace.push (f.name, fired)
              -- The options that select the model travel with the function (`Dialect`): the
              -- emitter and the AIR interpreter (`Sem`) read them there.
              let f := { f with dialect := f.dialect.withOptions a.assumeNoLibc a.floatSemantics }
              exported := exported.push <| before.map fun e =>
                { e with func := { e.func with dialect := f.dialect } }
              let (checkedOne, checkNs) ← timed fun _ => check f device
              times := { times with check := times.check + checkNs }
              match checkedOne with
              | .error e => err := some s!"{path}: {e}"
              | .ok () => funcs := funcs.push f
      let (checked, programNs) ← timed fun _ => (do
        match err with | some e => throw e | none => pure ()
        -- A template lists the extern calls that bind to no definition as model symbols.
        let exports ← exportRecordsFor funcs exportTable
        if a.registryTemplate && !a.canonCertificate then
          return (← resolveExternsCollect funcs models exports a.assumeWeakExports).1
        let resolved ← resolveExterns funcs models exports a.assumeWeakExports
        -- docs/interfaces.md: the open function types, before every whole-program analysis
        -- (a function that calls the environment is concurrent).
        let openTys ← ModelRegistry.openFnTypes interfaces resolved
        let resolved := resolved.map ({ · with openFnTys := openTys })
        -- The values with undefined parts (`Func.raw`), which the program check reads.
        let resolved ← carryUndefined resolved (fun name => models.any (·.symbol == name)) device
        checkProgram resolved models profiles[0]?
        if a.spawnSemantics == .fallible then checkFallibleSpawnCalls resolved
        unless a.assumeNoLb do checkLoadBuffering resolved
        -- After every check: these read the types that the AIR states.
        FastMath.lower resolved
        : Except String (Array Func))
      times := { times with check := times.check + programNs }
      let inputBytes := texts.foldl (fun n text => n + text.utf8ByteSize) 0
      match checked with
      | .error e => die e
      | .ok resolved =>
        funcs := resolved
        match BuildProfile.checkProgram profiles a.profile a.allowUnqualified with
        | .error e => die e
        | .ok profile =>
          if a.assumeNoLibc && profile.linkLibc == some true then
            return ← die "--assume-no-libc contradicts profile.link_libc = true"
          let platformLibm ← if !a.assumePlatformLibm then pure none else
            match profile.platformLibm with
            | .error e => return ← die e
            | .ok platform => pure (some platform)
          if platformLibm.isSome && !funcs.any (·.allInsts.any (·.op matches .libm ..)) then
            return ← die "--assume-platform-libm: the program calls no transcendental function"
          if !a.registryTemplate || a.canonCertificate then
            if let .error e := checkAsmCpuFeatures funcs profile (a.asmCpuFeatures.getD []) then
              return ← die e
          if a.registryTemplate && !a.canonCertificate then
            match ModelRegistry.template profile funcs with
            | .error error => die error
            | .ok template =>
              IO.FS.writeFile a.outPath (template.pretty ++ "\n")
              if let some path := a.timingJson then
                writeTiming path times jsonPaths.size funcs.size inputBytes 0
              pure 0
          else
            -- Reads and every validation guard retain their original path order.
            -- Only successful emission depends on identity rather than storage keys. With
            -- content-addressed instances (docs/air-json.md §Instances), the renamed identity:
            -- the compiler's instance numbers must not order the definitions.
            let keyed := funcs.any (·.identities.any (·.instanceKey.isSome))
            let emissionKeys := (if keyed then funcs.map (·.name) else originalNames).map (· ++ ".json")
            let emissionFuncs := ((emissionKeys.zip funcs).qsort
              (fun a b => decide (a.1 < b.1))).map (·.2)
            -- One complete original program supplies emission and exact reference semantics;
            -- helper extraction and certificate fragmentation cannot select another graph.
            let program : Program := { funcs := emissionFuncs, models }
            let semantics := a.floatSemantics.name
            -- An admission opt-in is part of the claim scope: the header records it.
            let optIns := (if a.allowUnqualified then ["unqualified-build-mode"] else []) ++
              (if a.assumeNoLibc then ["no-libc"] else []) ++
              (if a.asmCpuFeatures.isSome then ["asm-cpu-features"] else []) ++
              (if a.assumeWeakExports then ["weak-exports"] else []) ++
              (if platformLibm.isSome then ["platform-libm"] else [])
            let admission := if optIns.isEmpty then [] else
              [("admission", Lean.Json.str (",".intercalate optIns))]
            -- ASM-09 names its features: the claim is about exactly these.
            let admission := admission ++ match a.asmCpuFeatures with
              | some features => [("asm_cpu_features", Lean.toJson features)]
              | none => []
            -- MTH-08 names the platform's libm.
            let admission := admission ++ match platformLibm with
              | some platform => [("platform_libm", Lean.Json.str platform)]
              | none => []
            let admission := admission ++ if a.ioModel == .translated then
              [("io_model", Lean.Json.str "translated")] else []
            let metadata := Lean.Json.mkObj ([("profile", profile.toJson),
              ("float_semantics", .str semantics), ("correspondence", .str "model")] ++ admission)
            let header := "-- air2lean-profile: " ++ metadata.compress ++ "\n" ++
              (if models.isEmpty then "" else
                "-- air2lean-models: " ++ (ModelRegistry.report models).compress ++ "\n") ++
              (if interfaces.isEmpty then "" else
                "-- air2lean-interfaces: " ++ (ModelRegistry.interfaceReport interfaces
                  ((funcs[0]?.map (·.openFnTys)).getD #[])).compress ++ "\n") ++
              (match device with
                | none => ""
                | some c => "-- air2lean-device: " ++ c.report.compress ++ "\n")
            let split : SplitBound := {}
            let split := a.splitWeight.elim split fun weight => { split with weight, concWeight := weight }
            let split := a.splitGroupWeight.elim split fun weight =>
              { split with groupWeight := weight, groupConcWeight := weight }
            let split := a.splitGroupMembers.elim split fun groupMembers => { split with groupMembers }
            let ((src, parts), emitNs) ← timed fun _ =>
              let parts := emitProgramParts program a.prefix_ a.spawnSemantics
                a.proofApi device split a.nameBoolEnc
              (header ++ parts.render a.ns, parts)
            let declNames := parts.declNames
            times := { times with emit := emitNs }
            -- Fail closed: two assembly blocks of one name, a recursive declaration group above a
            -- bound, or an emitter placeholder (MM-6); nothing is written.
            if let Except.error message := parts.check *> checkPlaceholders src then
              return ← die message
            -- Fail closed: a 32-bit translation uses only width-parameterized runtime names.
            if profile.pointerBits != 64 then
              if let some name := width64Leak src then
                throw (IO.userError s!"internal error: the {profile.pointerBits}-bit translation \
                  uses the 64-bit runtime name '{name}'")
            if a.canonCertificate then
              match CanonCertificate.emit canonSnapshots with
              | .ok binding =>
                IO.print binding
                if a.canonSource then IO.print src
              | .error error => throw (IO.userError error)
              return 0
            -- The exact output plan is reused for private compilation and publication.
            let stem := (a.outPath.fileName.getD "").dropEnd ".lean".length |>.toString
            let split := a.splitModules.map fun root =>
              ModuleSplit.modules parts a.ns root stem header
            if let some path := a.airCertificate then
              let base := a.outPath.parent.getD "."
              let generated := match split with
                  | none => #[a.outPath]
                  | some mods => mods.map (fun m => base / m.file) ++ #[ModuleSplit.manifestPath a.outPath]
              let outputs := generated ++
                (a.timingJson.toArray ++ a.sourceMapJson.toArray ++ #[path]).map System.FilePath.mk
              let cwd ← IO.currentDir
              let mut identities : Array String := #[]
              for output in outputs do
                -- The split allocator already requires portable case-insensitive names.
                -- Apply the same uniqueness discipline to every published sidecar.
                let identity := (← outputIdentity (cwd / output)).toString.toLower
                if identities.contains identity then
                  throw (IO.userError "--air-certificate and sidecars must not name a generated module, manifest or another output")
                identities := identities.push identity
            -- Reify and validate the complete certificate before public output writes.
            -- Compiler metadata is read only from a fresh private copy of these exact bytes.
            let certificate ← match (a.airCertificate, a.airCertificateImport) with
              | (some path, some genModule) => do
                let metadata ← if parts.declGroups.any (·.recursive) then
                    let modules := match split with
                      | none => #[Lean.Json.mkObj [("name", .str genModule), ("source", .str src),
                          ("imports", .arr (parts.headerImports.toArray.map Lean.Json.str))]]
                      | some mods => mods.map fun m => Lean.Json.mkObj [("name", .str m.name),
                          ("source", .str m.text), ("imports", .arr (m.imports.map Lean.Json.str))]
                    try certificateMetadata genModule modules catch error =>
                      throw (IO.userError (certificateFailure s!"compiler metadata: {error}"))
                  else pure (Lean.Json.mkObj [("fixpoint_groups", .arr #[])])
                -- The exported functions, linked as the canonical ones are (`checked`).
                let before : Except String (Array RawCertificate.Exported) := do
                  let before ← exported.mapM id
                  let fs := before.map (·.func)
                  let fs ← resolveExterns fs models (← exportRecordsFor fs exportTable) a.assumeWeakExports
                  let fs := fs.map ({ · with openFnTys := (funcs[0]?.map (·.openFnTys)).getD #[] })
                  let fs ← FastMath.lower (← carryUndefined fs (fun name => models.any (·.symbol == name)) device)
                  -- In the order of the program.
                  program.funcs.mapM fun f => match (before.zip fs).find? (·.2.name == f.name) with
                    | some (e, func) => pure { e with func }
                    | none => throw s!"no exported function of {f.name}"
                match (Certificate.emit program a.ns parts genModule metadata canonFired).map
                    (RawCertificate.extend · program before a.ns parts canonFired) with
                | .ok cert => pure (some (path, cert))
                | .error error => throw (IO.userError (certificateFailure error))
              | _ => pure none
            let writeStart ← IO.monoNanosNow
            match split with
            | none =>
              try IO.FS.writeFile a.outPath src catch e =>
                throw (IO.userError s!"writing Lean output {a.outPath}: {e}")
            | some mods =>
              -- The same parts as `src`, one module per call group (`Air2Lean/ModuleSplit.lean`).
              let base := a.outPath.parent.getD "."
              ModuleSplit.write (base / stem) base mods
              let root := a.splitModules.getD ""
              let manifest := ModuleSplit.manifest a.ns root metadata (Lean.toJson translator)
                (Lean.toJson runtime) mods
              let manifestPath := ModuleSplit.manifestPath a.outPath
              try IO.FS.writeFile manifestPath (manifest.pretty ++ "\n") catch e =>
                throw (IO.userError s!"writing module manifest {manifestPath}: {e}")
            times := { times with write := (← IO.monoNanosNow) - writeStart }
            if let some path := a.timingJson then
              writeTiming path times jsonPaths.size funcs.size inputBytes src.utf8ByteSize
            if let some (path, cert) := certificate then
              try IO.FS.writeFile path cert catch e =>
                throw (IO.userError s!"writing AIR certificate {path}: {e}")
            if let some path := a.canonTraceJson then
              -- Every rewrite in pipeline order, so a reader needs no list of its own.
              let trace := Lean.Json.mkObj [("format", .str "air2lean-canon-trace-v1"),
                ("rewrites", Lean.toJson ((Raw.rewrites.map (·.1)).push "renumber")),
                ("functions", .arr (canonTrace.map fun (name, fired) =>
                  Lean.Json.mkObj [("name", .str name), ("fired", Lean.toJson fired)]))]
              try IO.FS.writeFile path (trace.compress ++ "\n") catch e =>
                throw (IO.userError s!"writing Canon trace {path}: {e}")
            if let some path := a.semanticsCensusJson then
              let files := funcs.zipWith (fun f path => (f.name, path.fileName.getD "")) jsonPaths
              let census := Census.report program device files a.ns parts canonFired
              try IO.FS.writeFile path (census.compress ++ "\n") catch e =>
                throw (IO.userError s!"writing semantics census {path}: {e}")
            if let some path := a.sourceMapJson then
              -- Path order matches `funcs`: every file reached emission. Records follow
              -- the same identity order as emission.
              let entries := ((emissionKeys.zip (jsonPaths.zip (originalNames.zip (rewrittenTexts.zip funcs)))).qsort
                (fun x y => decide (x.1 < y.1))).map (·.2)
              let declOf : Std.HashMap String String := declNames.foldl (fun m (k, v) => m.insert k v) {}
              let records ← entries.mapM fun (airPath, airName, text, f) => do
                let doc ← match StrictJson.parse text with
                  | .ok doc => pure doc
                  | .error e => throw (IO.userError s!"{airPath}: {e}")
                let definition := declOf.getD f.name f.name
                let api := if a.proofApi then some (proofLemmaIndex f) else none
                let sites ← match Raw.parseFile text a.ioModel >>= Diagnostics.siteTable with
                  | .ok sites => pure sites
                  | .error e => throw (IO.userError s!"{airPath}: {e}")
                let locals := localsStructName definition
                pure (SourceMap.record doc airName (airPath.fileName.getD airPath.toString) definition api
                  locals sites)
              let spawn := match a.spawnSemantics with | .available => "available" | .fallible => "fallible"
              let sidecar := Lean.Json.mkObj [("format", .str "air2lean-source-map-v4"),
                ("namespace", .str a.ns), ("metadata", metadata),
                ("translator", Lean.toJson translator), ("runtime", Lean.toJson runtime),
                ("options", Lean.Json.mkObj ([("spawn_policy", .str spawn),
                  ("models", if models.isEmpty then .null else ModelRegistry.report models)] ++
                  (match device with | none => [] | some c => [("device", c.report)]))),
                ("functions", .arr records)]
              try IO.FS.writeFile path (sidecar.compress ++ "\n") catch e =>
                throw (IO.userError s!"writing source map {path}: {e}")
            pure 0

/-- `--print-asm-feature-table`: the CPU-feature table of inline-asm instructions
(`Air2Lean/AsmFeatures.lean`) and, for every entry of the reviewed allowlist, the instructions of
its template with their features (or the error that rejects it). -/
def asmFeatureTableJson : Lean.Json :=
  let instrs (found : Except String (List (String × List String))) : List (String × Lean.Json) :=
    match found with
    | .ok instrs => [("instructions", .arr (instrs.toArray.map fun (mnemonic, features) =>
        Lean.Json.mkObj [("mnemonic", .str mnemonic), ("features", Lean.toJson features)]))]
    | .error e => [("error", .str e)]
  Lean.Json.mkObj [
    ("format", Lean.toJson (1 : Nat)),
    ("unknown_instructions", .str "rejected"),
    ("features", Lean.toJson asmKnownFeatures),
    ("targets", Lean.Json.mkObj (asmFeatureTable.map fun (arch, rows) =>
      (arch, .arr (rows.toArray.map fun row => Lean.Json.mkObj [
        ("mnemonics", Lean.toJson row.mnemonics), ("sized", Lean.toJson row.sized),
        ("prefix_of", Lean.toJson row.prefixOf), ("features", Lean.toJson row.features)])))),
    ("allowlist", .arr (asmAllowlist.toArray.map fun e => Lean.Json.mkObj ([
      ("template", .str e.template), ("target", .str e.target),
      ("constraints", Lean.toJson e.constraints), ("clobbers", Lean.toJson e.clobbers)] ++
      instrs e.instrs)))]

/-- `--print-asm-isa-table`: the coverage of the reviewed allowlist by the instruction model
(`Air2Lean/AsmIsa.lean`, A02). For every entry: its semantics and whether the model covers its
template (`asmIsaStmts`), with the modelled instructions or the reason it is not covered. An
`isa` entry is covered; an `opaque` entry is not (no covered entry stays an opaque). -/
def asmIsaTableJson : Lean.Json :=
  Lean.Json.mkObj [
    ("format", Lean.toJson (1 : Nat)),
    ("model", .str "ZigLean/Isa/X86.lean"),
    ("instructions", Lean.toJson asmIsaStems),
    ("vector_instructions", Lean.toJson x86VecMnemonics),
    ("string_model", .str "ZigLean/Isa/X86String.lean"),
    ("string_instructions", Lean.toJson asmIsaStrMnemonics),
    ("aarch64_model", .str "ZigLean/Isa/A64.lean"),
    ("aarch64_instructions", Lean.toJson asmIsaA64Mnemonics),
    ("allowlist", .arr (asmAllowlist.toArray.map fun e => Lean.Json.mkObj ([
      ("template", .str e.template), ("target", .str e.target),
      ("constraints", Lean.toJson e.constraints), ("clobbers", Lean.toJson e.clobbers),
      ("semantics", .str (match e.semantics with
        | .isa => "isa" | .opaque => "opaque" | .spinHint => "spinHint" | .envRead => "envRead"))] ++
      match asmIsaStmts e.target e.template e.regions with
      | .ok stmts => [("covered", Lean.toJson true),
          ("modelled", Lean.toJson (stmts.map (·.mnemonic)))]
      | .error err => [("covered", Lean.toJson false), ("reason", .str err.message)])))]

/-- `--print-asm-backend-probes`: the input of `tests/roadmap/asm-semantics/check-assembler.py`
(`Air2Lean/AsmBackends.lean`). Every instance of every instruction form (template, operands,
the disassembly it must give) or the error of one that does not decode back to its form, and
the shapes that `asmBackendTable` qualifies, one `"<version> <backend> <mode> <shape>"` each. -/
def asmBackendProbesJson (forms : List Zig.Isa.X86.Instr) : Lean.Json :=
  let instances := asmIsaInstances forms
  let shapes := asmIsaShapes instances
  let operand (o : AsmIsaProbeOperand) : Lean.Json := Lean.Json.mkObj [("name", .str o.name),
    ("constraint", .str o.constraint), ("bits", Lean.toJson o.bits)]
  let arg : AsmIsaExpectArg → Lean.Json
    | .reg name => Lean.Json.mkObj [("reg", .str name)]
    | .vreg k bits => Lean.Json.mkObj [("vreg", Lean.toJson k), ("bits", Lean.toJson bits)]
    | .mem k => Lean.Json.mkObj [("mem", Lean.toJson k)]
    | .imm v bits => Lean.Json.mkObj [("imm", Lean.toJson v), ("bits", Lean.toJson bits)]
  let inst : String × Except String AsmIsaInstance → Lean.Json
    | (form, .error e) => Lean.Json.mkObj [("form", .str form), ("error", .str e)]
    | (form, .ok i) => Lean.Json.mkObj [("form", .str form),
        ("shape", .str i.shape.key), ("stem", .str i.shape.stem),
        ("features", Lean.toJson ((asmIsaStemFeatures i.shape.stem).getD [])),
        ("template", .str i.template), ("outputs", .arr (i.outputs.toArray.map operand)),
        ("inputs", .arr (i.inputs.toArray.map operand)), ("clobbers", Lean.toJson i.clobbers),
        ("zeroed", Lean.toJson i.zeroed), ("mnemonic", .str i.mnemonic),
        ("expect", .arr (i.expect.toArray.map arg)), ("commutative", Lean.toJson i.commutative)]
  let backends := (asmBackendTable.map (·.backend)).eraseDups
  let qualified := ZigVersion.all.flatMap fun v => backends.flatMap fun b =>
    [AsmCpuMode.has, .lacks].flatMap fun m => shapes.filterMap fun s =>
      if asmIsaQualified v b m s then some s!"{v} {b} {m.name} {s.key}" else none
  Lean.Json.mkObj [
    ("format", Lean.toJson (1 : Nat)),
    ("model", .str "ZigLean/Isa/X86.lean"),
    ("versions", Lean.toJson (ZigVersion.all.map toString)),
    ("shapes", Lean.toJson (shapes.map (·.key))),
    ("instances", .arr (instances.toArray.map inst)),
    ("qualified", Lean.toJson qualified)]

-- Keep the compiler from hoisting the entire probe enumeration and JSON rendering
-- into module initialization. Only the probe command needs this work.
set_option compiler.extract_closed false in
@[noinline] private def printAsmBackendProbes : IO Unit :=
  IO.println (asmBackendProbesJson (asmIsaForms ++ asmIsaVecForms)).compress

def main (args : List String) : IO UInt32 := do
  if args == ["--print-asm-isa-table"] then
    IO.println asmIsaTableJson.pretty
    pure 0
  else if args == ["--print-asm-backend-probes"] then
    printAsmBackendProbes
    pure 0
  else if args.head? == some "--diagnostics-json" then
    Diagnostics.runCheck args
  else if args == ["--print-op-table"] then
    IO.println opTableJson.pretty
    pure 0
  else if args == ["--print-asm-feature-table"] then
    IO.println asmFeatureTableJson.pretty
    pure 0
  else if args == ["--help"] || args == ["-h"] then
    IO.println help
    pure 0
  else
    try run args catch e => die e.toString

end Air2Lean

def main (args : List String) : IO UInt32 := Air2Lean.main args
