import Lean.Data.Json
import Std.Data.HashSet
import Air2Lean.Air.Dialect

/-! Target/build metadata is an input contract, not a binary correspondence theorem.
Admitted: the targets of `Target.qualified` (`Air2Lean/Air/Dialect.lean`): the little-endian
memory model with 64-bit pointers (x86_64-linux, aarch64-macos, aarch64-linux) or 32-bit pointers
(wasm32-freestanding, wasm32-wasi; `ZigLean/Mem/Width.lean`), and the 64-bit big-endian model
(s390x-linux, mips64-linux; `ZigLean/Endian.lean`). Schema 12 makes the facts mandatory; schemas 1–11 retain
the explicitly named, unverified legacy 64-bit little-endian profile. A validated profile
determines the translation's `Dialect` (`Dialect.ofProfile`). -/
namespace Air2Lean

open Lean (Json)

structure BuildProfile where
  name : String
  schema : Nat
  zigVersion : String
  targetTriple : String := "unverified"
  pointerBits : Nat := 64
  endian : String := "little"
  abi : String := "unverified"
  backend : String := "unverified"
  cpu : String := "unverified"
  features : Array String := #[]
  buildMode : String := "unverified"
  floatMode : String := "unverified"
  errorSetBits : Nat := 16
  errorLayout : String := "reference-model"
  errorTracing : Option Bool := none
  /-- `link_libc`: the compilation links libc (`-lc`). Additive: an export from an exporter
  before it has `none`, and every reader that needs the fact rejects `none` (fail closed). -/
  linkLibc : Option Bool := none
  /-- Static or dynamic linkage, when the exporter recorded it. -/
  linkMode : Option String := none
  exportStage : String := "unverified"
  deriving BEq, Repr

namespace BuildProfile

/-- The value of every profile field that a schema 1–11 file leaves unnamed. -/
def unverified : String := "unverified"
def legacyName : String := "legacy-abi64-le"
def currentName : String := "abi64-le-v1"
/-- The big-endian model profile (T03). The exporter names a profile by its byte order
(`zig-patch/air-json/json.zig`), so a raw profile, a generated header and `--profile` all
distinguish the two models. -/
def bigEndianName : String := "abi64-be-v1"

/-- The schema-12 profile name of a byte order. -/
def nameOf : Endian → String
  | .little => currentName
  | .big => bigEndianName

/-- The profile's byte order is big endian (`profile.endian`). -/
def isBigEndian (p : BuildProfile) : Bool := Endian.ofString? p.endian == some .big

/-- The profile's Zig version, if supported. -/
def version? (p : BuildProfile) : Option ZigVersion := ZigVersion.ofString? p.zigVersion

/-- The model key of a static artifact's transcendental functions (`Zig.LibmImpl`, MTH-02).
The export describes compilation, not a loaded runtime. A dynamic link can resolve the same
symbol to different libraries without changing any profile field. Even a static object can
later be linked against a system library, so this key never certifies the final binding.
Two profiles with different keys have unrelated
transcendental functions (docs/architecture-audit/2026-12-17-libm-one-function-all-targets.md).
Build mode and backend can affect folding (`Dialect.libmFolds`). Without linkage facts (including legacy AIR),
the checker rejects transcendental calls. Encode fields structurally to preserve boundaries. -/
def libmKey (p : BuildProfile) : Option String := do
  guard (p.targetTriple != unverified)
  let libc ← p.linkLibc
  let mode ← p.linkMode
  guard (mode == "static")
  return (Json.arr #[.str p.zigVersion, .str p.targetTriple, .str p.abi, .str p.cpu,
    Lean.toJson p.features, .str p.buildMode, .str p.backend, .bool libc, .str mode]).compress

/-- The OS name of a Zig `arch-os-abi` triple without its version suffix (`linux`, `macos`);
empty unless the triple has exactly three components (a legacy profile). -/
def tripleOs (triple : String) : String :=
  match triple.splitOn "-" with
  | [_, os, _] => (os.splitOn ".").head!
  | _ => ""

private def strField (j : Json) (k : String) : Except String String := do
  let v ← ((j.getObjVal? k).bind Json.getStr?).mapError fun e => s!"profile.{k}: {e}"
  unless !v.isEmpty do throw s!"profile.{k}: must not be empty"
  pure v

private def natField (j : Json) (k : String) : Except String Nat :=
  ((j.getObjVal? k).bind Json.getNat?).mapError fun e => s!"profile.{k}: {e}"

/-- The build mode in its 0.16.0 spelling. A version may rename the exporter's tags
(`ZigVersion.buildModeRenames`); a profile of such a version may carry either spelling, older
ones only their own, and the parsed profile always holds the 0.16.0 spelling. -/
def canonicalBuildMode (zigVersion mode : String) : Except String String :=
  let renamed := ((ZigVersion.ofString? zigVersion).map (·.buildModeRenames)).getD [] |>.lookup mode
  match renamed with
  | some m => pure m
  | none =>
    if ["Debug", "ReleaseSafe", "ReleaseFast", "ReleaseSmall"].contains mode then pure mode
    else throw s!"unsupported profile.build_mode '{mode}'"

private abbrev Collect := StateM (Array String)

private def report (message : String) : Collect Unit := modify (·.push message)

/-- The value of a check, or `none` after recording its error. -/
private def take? (result : Except String α) : Collect (Option α) :=
  match result with
  | .ok value => pure (some value)
  | .error message => do report message; pure none

/-- Central fail-closed schema policy, collecting every independent violation in the order
`parse` reports them; a check that needs a failed field is skipped. Legacy schemas cannot
carry a schema-12 profile. An unsupported schema or a missing/non-object `profile` is
structural: it yields no profile. Otherwise invalid fields keep their legacy defaults, so the
returned profile is a best-effort placeholder whenever any violation was recorded. -/
def collect (j : Json) (schema : Nat) (zigVersion : String) : Collect (Option BuildProfile) := do
  unless 1 ≤ schema && schema ≤ 12 do
    report s!"unsupported AIR schema {schema} (supported: 1–12)"
    return none
  if let .ok endian := j.getObjVal? "target_endian" then
    if let some endian ← take? endian.getStr? then
      -- Big endian needs a schema-12 profile of a qualified big-endian target (below).
      unless endian == "little" || (endian == "big" && schema == 12) do
        report s!"target_endian '{endian}' is outside the little-endian memory model"
  if schema < 12 then
    if (j.getObjVal? "profile").toOption.isSome then
      report "profile metadata requires AIR schema 12"
      return none
    return some { name := legacyName, schema, zigVersion }
  let some p ← take? ((j.getObjVal? "profile").mapError fun _ => "schema 12 requires 'profile' metadata")
    | return none
  let some fields ← take? (p.getObj? |>.mapError fun e => s!"profile: {e}") | return none
  let allowed := ["name", "target_triple", "pointer_bits", "endian", "abi", "zig_version",
    "backend", "cpu", "features", "build_mode", "float_mode", "error_set_bits",
    "error_layout", "error_tracing", "link_libc", "link_mode", "export_stage"]
  for (key, _) in fields.toArray do
    unless allowed.contains key do report s!"unsupported profile field '{key}'"
  let name ← take? (strField p "name")
  let targetTriple ← take? (strField p "target_triple")
  let pointerBits ← take? (natField p "pointer_bits")
  if let some pointerBits := pointerBits then
    unless pointerBits == 64 || pointerBits == 32 do
      report s!"profile.pointer_bits {pointerBits} is outside the 32/64-bit memory model"
  let endian ← take? (strField p "endian")
  if let some endian := endian then
    unless (Endian.ofString? endian).isSome do
      report s!"profile.endian '{endian}' is outside the little/big-endian memory model"
  let abi ← take? (strField p "abi")
  -- The qualified target: its byte order names the profile (`nameOf`), and the fields parsed
  -- below (`features`) are checked against it.
  let mut qualifiedTarget : Option Target := none
  if let some triple := targetTriple then
    -- Zig triples have arch-os-abi components (version suffixes are permitted).
    match triple.splitOn "-" with
    | [arch, os, tripleAbi] =>
      let osName := (os.splitOn ".").head!
      let abiName := (tripleAbi.splitOn ".").head!
      if let some abi := abi then
        unless !arch.isEmpty && !os.isEmpty && abiName == abi do
          report "profile.target_triple: empty component or ABI differs from profile.abi"
      match Target.find? arch osName with
      | none => report s!"profile.target_triple: outside the {Target.scope} model ABI scope"
      | some target =>
        qualifiedTarget := some target
        let name := s!"{arch}-{osName}"
        unless target.abis.isEmpty || target.abis.contains abiName do
          report s!"profile.target_triple: the {name} model is qualified for the \
            {", ".intercalate target.abis} ABI only"
        if let some version := ZigVersion.ofString? zigVersion then
          unless target.versions.contains version do
            report s!"profile.target_triple: the {name} model is qualified for Zig \
              {", ".intercalate (target.versions.map toString)} only (no native probe record \
              for {version}; docs/aarch64-abi.md)"
        if let some pointerBits := pointerBits then
          unless pointerBits == target.pointerBits do
            report s!"profile.pointer_bits {pointerBits} differs from the {arch} target's \
              {target.pointerBits}-bit pointer width"
        if let some endian := endian then
          unless endian == target.endian.toString do
            report s!"profile.endian '{endian}' differs from the {arch} target's {target.endian}-endian byte order"
    | _ => report "profile.target_triple: expected arch-os-abi"
  if let (.ok te, some endian) := (j.getObjVal? "target_endian", endian) then
    unless (match te.getStr? with | .ok s => s == endian | .error _ => false) do
      report "target_endian differs from profile.endian"
  -- The exporter names the profile by its target's byte order (`nameOf`); without a qualified
  -- target, by the declared one. A conflicting `endian` was reported above.
  if let some name := name then
    let want := nameOf ((qualifiedTarget.map (·.endian) <|> endian.bind Endian.ofString?).getD .little)
    unless name == want do report s!"unsupported profile '{name}' (want '{want}')"
  if let some profileVersion ← take? (strField p "zig_version") then
    unless profileVersion == zigVersion do
      report "profile.zig_version differs from top-level zig_version"
  let backend ← take? (strField p "backend")
  -- Only a code generator Zig names; the lowerings key on it (`Dialect.backendKind`).
  if let some backend := backend then
    unless Target.zigBackends.contains backend do
      report s!"profile.backend '{backend}' is not a Zig code generator \
        ({", ".intercalate Target.zigBackends})"
  -- The big-endian bit-pointer host is the `(bits + 7) / 8`-byte integer of the LLVM backend
  -- (`Zig.loadBitsOf`), and its vector lanes are LLVM's; other backends are not qualified there.
  if let (some "big", some backend) := (endian, backend) then
    unless backend == Target.llvmBackend do
      report s!"profile.backend '{backend}' is outside the big-endian model ({Target.llvmBackend} only)"
  let cpu ← take? (strField p "cpu")
  let features ← take? do
    let fs ← ((p.getObjVal? "features").bind Json.getArr?).mapError fun e => s!"profile.features: {e}"
    fs.mapM fun f => f.getStr? |>.mapError fun e => s!"profile.features: {e}"
  let mut seen : Std.HashSet String := {}
  for f in features.getD #[] do
    unless !f.isEmpty && !seen.contains f do report "profile.features: empty or duplicate feature"
    seen := seen.insert f
  -- The target's rules need these CPU features (`Target.requiredFeatures`): fail closed.
  if let (some t, some fs) := (qualifiedTarget, features) then
    for f in t.requiredFeatures do
      unless fs.contains f do
        report s!"profile.features: the {t.arch}-{t.os} model needs the CPU feature {f} \
          (docs/floats.md §Targets)"
  let buildMode ← take? (do canonicalBuildMode zigVersion (← strField p "build_mode"))
  let floatMode ← take? (strField p "float_mode")
  if let some floatMode := floatMode then
    unless floatMode == "per-instruction" do
      report "profile.float_mode: expected 'per-instruction'; optimized AIR remains unsupported"
  -- `Zcu.errorSetBits`: `log2(--error-limit) + 1` (16 by default), 0 for `--error-limit 0`.
  -- The error model is parameterized by this width (`ZigLean/Mem/ErrWidth.lean`); only the
  -- default 16 bits has native evidence (`docs/profiles.md` §Error-code width).
  let errorSetBits ← take? (natField p "error_set_bits")
  if let some errorSetBits := errorSetBits then
    unless 0 < errorSetBits && errorSetBits ≤ 32 do
      report s!"profile.error_set_bits {errorSetBits} is outside the 1..32-bit error model \
        (`--error-limit 0` has no error storage; the error integer is at most u32)"
  let errorLayout ← take? (strField p "error_layout")
  if let some errorLayout := errorLayout then
    unless errorLayout == "type-table" do report "profile.error_layout: expected 'type-table'"
  let errorTracing ← take? (((p.getObjVal? "error_tracing").bind Json.getBool?).mapError
    fun e => s!"profile.error_tracing: {e}")
  -- Optional (additive): absent in an export from an exporter before it.
  let linkLibc ← match p.getObjVal? "link_libc" with
    | .error _ => pure none
    | .ok v => take? (v.getBool?.mapError fun e => s!"profile.link_libc: {e}")
  let linkMode ← match p.getObjVal? "link_mode" with
    | .error _ => pure none
    | .ok _ => take? (strField p "link_mode")
  if let some mode := linkMode then
    unless mode == "static" || mode == "dynamic" do
      report "profile.link_mode: expected 'static' or 'dynamic'"
  let exportStage ← take? (strField p "export_stage")
  if let some exportStage := exportStage then
    unless exportStage == "analyzed-air" do
      report "profile.export_stage: only 'analyzed-air' is supported; binary correspondence is unqualified"
  let base : BuildProfile := { name := legacyName, schema, zigVersion }
  return some {
    name := name.getD base.name
    schema
    zigVersion
    targetTriple := targetTriple.getD base.targetTriple
    pointerBits := pointerBits.getD base.pointerBits
    endian := endian.getD base.endian
    abi := abi.getD base.abi
    backend := backend.getD base.backend
    cpu := cpu.getD base.cpu
    features := features.getD base.features
    buildMode := buildMode.getD base.buildMode
    floatMode := floatMode.getD base.floatMode
    errorSetBits := errorSetBits.getD base.errorSetBits
    errorLayout := errorLayout.getD base.errorLayout
    errorTracing
    linkLibc
    linkMode
    exportStage := exportStage.getD base.exportStage
  }

/-- Fail-fast form of `collect`: its first violation. -/
def parse (j : Json) (schema : Nat) (zigVersion : String) : Except String BuildProfile :=
  match (collect j schema zigVersion).run #[] with
  | (some p, #[]) => .ok p
  | (_, errors) => .error (errors[0]?.getD "invalid profile metadata")

private def fields (p : BuildProfile) : List (String × Json) :=
  [("name", .str p.name), ("schema", Lean.toJson p.schema),
    ("zig_version", .str p.zigVersion), ("target_triple", .str p.targetTriple),
    ("pointer_bits", Lean.toJson p.pointerBits), ("endian", .str p.endian),
    ("abi", .str p.abi), ("backend", .str p.backend), ("cpu", .str p.cpu),
    ("features", .arr (p.features.map Json.str)), ("build_mode", .str p.buildMode),
    ("float_mode", .str p.floatMode), ("error_set_bits", Lean.toJson p.errorSetBits),
    ("error_layout", .str p.errorLayout), ("error_tracing", Lean.toJson p.errorTracing), ("export_stage", .str p.exportStage)]

/-- Stable generated header. Legacy assumptions remain explicit. -/
def toJson (p : BuildProfile) : Json := Json.mkObj p.fields

/-- Exact model bindings retain the optional linkage fields when present. -/
def exactJson (p : BuildProfile) : Json :=
  Json.mkObj (p.fields ++ p.linkLibc.toList.map (fun v => ("link_libc", .bool v)) ++
    p.linkMode.toList.map (fun v => ("link_mode", .str v)))

/-- The CPU features of `-mcpu=baseline` on x86_64 (Zig's `x86_64` model), sorted, as the
exporters of 0.15.2, 0.16.0 and 0.17.1 list them (`scripts/normalize-generated.py`
`BASELINE_FEATURES` is the same list). -/
def x86BaselineFeatures : Array String :=
  #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea",
    "slow_incdec", "sse", "sse2", "vzeroupper", "x87"]

/-- A build whose AIR `assurance/build-modes.json` qualifies: its build mode and backend, the Zig
versions (`none`: every version) and the targets (`target`, named by `targetText`) its evidence
covers. -/
structure QualifiedBuild where
  mode : String
  backend : String
  versions : Option (List String) := none
  target : BuildProfile → Bool := fun _ => true
  targetText : String := ""

/-- The qualified builds: the reference build on every version and target; the self-hosted x86_64
backend at the versions with a native x86_64-linux run record of its own translations,
ReleaseSafe and Debug (`assurance/build-mode-runs/<version>--x86_64-linux--*--stage2_x86_64.json`,
docs/build-modes.md §stage2_x86_64), on the target those runs cover: x86_64-linux with the GNU
ABI at `-mcpu=baseline` (the `x86_64` CPU model with exactly its features). Another OS, ABI, CPU
or feature set (an AVX lowering, `Dialect.x86VecAvx`) was not run, so its AIR needs the opt-in. -/
def qualifiedBuilds : List QualifiedBuild :=
  [{ mode := "ReleaseSafe", backend := Target.llvmBackend },
   { mode := "ReleaseSafe", backend := "stage2_x86_64",
     versions := some (Target.x86Stage2Recorded.map ZigVersion.toString),
     target := fun p => p.targetTriple.startsWith "x86_64-" && tripleOs p.targetTriple == "linux" &&
       p.abi == "gnu" && p.cpu == "x86_64" && p.features.qsort (· < ·) == x86BaselineFeatures,
     targetText := " on x86_64-linux-gnu at -mcpu=baseline" }]

def qualified (p : BuildProfile) : Bool :=
  qualifiedBuilds.any fun q =>
    q.mode == p.buildMode && q.backend == p.backend && q.versions.all (·.contains p.zigVersion) &&
      q.target p

/-- `qualifiedBuilds` as a diagnostic names it. -/
def qualifiedText : String :=
  ", ".intercalate <| qualifiedBuilds.map fun q =>
    s!"{q.mode}/{q.backend}" ++ (q.versions.map (fun vs => s!" (Zig {", ".intercalate vs})")).getD "" ++
      q.targetText

/-- Admission (deny by default): a legacy profile needs `--profile legacy-abi64-le`, and a
current profile (either byte order) outside `qualifiedBuilds` needs
`--allow-unqualified-build-mode`, which the generated header records (`Air2Lean/Main.lean`). -/
def admit (p : BuildProfile) (expected : Option String) (allowUnqualified : Bool) :
    Except String Unit := do
  if p.name == legacyName && expected != some legacyName then
    throw s!"AIR schema {p.schema} has no target profile: translating it assumes an \
      unverified 64-bit little-endian ABI; pass --profile {legacyName} to accept that \
      assumption explicitly (docs/profiles.md)"
  if p.name != legacyName && !p.qualified && !allowUnqualified then
    throw s!"build mode {p.buildMode} with backend {p.backend} is not qualified \
      at Zig {p.zigVersion} (docs/build-modes.md); only {qualifiedText} AIR is translated by default. \
      Pass --allow-unqualified-build-mode to translate it anyway; the generated header \
      records the opt-in"

/-- Exact agreement includes schema, Zig version, CPU feature order, and all build facts.
Every differing field of every profile is a separate violation, after a selected-name
mismatch; the agreed (first) profile must then pass `admit`. Their order matches the fail-fast
`checkProgram`. -/
def programViolations (profiles : Array BuildProfile) (expected : Option String := none)
    (allowUnqualified : Bool := false) : Array String := Id.run do
  let some first := profiles[0]? | return #["no AIR profiles supplied"]
  let mut errors := #[]
  if let some expected := expected then
    unless first.name == expected do
      errors := errors.push s!"selected profile '{expected}' differs from input profile '{first.name}'"
  -- Compare linkage even when absent from the first file. Emission uses one key per program.
  let fields := first.fields ++ [("link_libc", Lean.toJson first.linkLibc),
    ("link_mode", Lean.toJson first.linkMode)]
  for p in profiles do
    unless p == first do
      let current := p.exactJson
      for (key, value) in fields do
        let other := current.getObjValD key
        unless value == other do
          errors := errors.push s!"mixed AIR profiles: field '{key}' differs ({value.compress} vs {other.compress})"
  if let .error e := admit first expected allowUnqualified then errors := errors.push e
  return errors

def checkProgram (profiles : Array BuildProfile) (expected : Option String := none)
    (allowUnqualified : Bool := false) : Except String BuildProfile := do
  let some first := profiles[0]? | throw "no AIR profiles supplied"
  if let some error := (programViolations profiles expected allowUnqualified)[0]? then throw error
  pure first

end BuildProfile

/-- The dialect of a program of Zig `version` (the raw record's parsed `zig_version`,
`Raw.RawFunc.version?`) under profile `p`. The normalizer, checker and emitter read the target
and build facts here, not from the profile (admission and the timed preflight read the profile
itself). The target facts are those that `BuildProfile.collect` validated against
`Target.qualified`; the diagnostics path also inspects a body under the placeholder profile of an
invalid one (its violations already reported), whose recorded facts are kept as they are. A legacy
profile (`unverified` triple) has no target architecture: the unverified 64-bit little-endian reference
model. -/
def Dialect.ofProfile (version : ZigVersion) (p : BuildProfile) : Dialect :=
  let parts := if p.targetTriple == "unverified" then [] else p.targetTriple.splitOn "-"
  { version
    arch := parts.headD ""
    os := ((parts.getD 1 "").splitOn ".").headD ""
    ptrBytes := p.pointerBits / 8
    endian := (Endian.ofString? p.endian).getD .little
    errorSetBits := p.errorSetBits, backend := p.backend, buildMode := p.buildMode
    features := p.features, linkLibc := p.linkLibc }

/-- The platform's libm that `--assume-platform-libm` is about (premise MTH-08), for a profile whose
`f32` and `f64` transcendental calls it serves. Rejected:
* a program without libc: its routines are compiler_rt's, whose translated code needs no premise;
* a build whose compiler may compute a call itself (`Dialect.libmFolds`), with the compiler host's
  libm, which is not the platform's;
* a program with libc that Zig still links to compiler_rt's routines. compiler_rt exports the
  same names, and in a Debug build it wins on glibc at every version and everywhere from 0.16.0 on
  (docs/floats.md §Contract of a transcendental function; `tests/roadmap/libm-contract/native.json`);
* a target whose routines no native row covers: a libm has other code per architecture.
A dynamically linked program has no transcendental call to assume anything about (`BuildProfile.libmKey`). -/
def BuildProfile.platformLibm (p : BuildProfile) : Except String String := do
  let flag := "--assume-platform-libm"
  unless p.linkLibc == some true do
    throw s!"{flag} contradicts the profile: without profile.link_libc = true the transcendental \
      functions are compiler_rt's, not the platform's"
  if p.version?.any fun version => (Dialect.ofProfile version p).libmFolds then
    throw s!"{flag}: the compiler of a {p.buildMode} build with {p.backend} may compute a \
      transcendental call itself with the compiler host's libm, which premise MTH-08 does not cover; \
      only an LLVM Debug build or a self-hosted backend leaves every call to a linked routine"
  match p.version?, (p.targetTriple.splitOn "-").head!, tripleOs p.targetTriple, p.abi with
  | some .v0_14_1, "aarch64", "macos", _ | some .v0_15_2, "aarch64", "macos", _ => return "libsystem"
  | some .v0_14_1, "aarch64", "linux", "musl" | some .v0_14_1, "x86_64", "linux", "musl" => return "musl"
  | _, _, _, _ =>
    throw s!"{flag}: Zig {p.zigVersion} is not recorded to link the platform's libm into a \
      {p.targetTriple} program (docs/floats.md)"

end Air2Lean
