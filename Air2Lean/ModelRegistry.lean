import Std.Data.HashMap
import Std.Data.HashSet
import Air2Lean.Memory
import Air2Lean.Air.Profile
import Lean.Data.Json
import Air2Lean.Air.StrictJson

/-! Exact direct-call project bindings. Built-in std models live in the single typed table of
`Air2Lean/StdModels.lean`; a project binding cannot reuse one of its qualified names.
The registry supplies identifiers, never executable Lean source fragments. A generated typed
alias and contract obligation are checked by Lean after translation. -/
namespace Air2Lean
open Lean (Json)

/-- Declared memory footprint. -/
inductive ModelFootprint where
  /-- Zero-based indices of pointer/slice parameters whose blocks a call may read (`reads`) or read
  and write (`writes`). -/
  | params (reads writes : Array Nat)
  /-- `"recorded"`: no parameter names the bytes, and the entries that the call itself adds to the
  access log do (`Zig.External.Contract.Recorded`). -/
  | recorded
  deriving BEq, Repr

/-- The parameters listed as written. -/
def ModelFootprint.writes : ModelFootprint → Array Nat
  | .params _ writes => writes
  | .recorded => #[]

/-- The trust cut of an extern-function binding (`docs/external-models.md` §Extern functions):
the library the symbol must be declared with, and the premise that states the model's
correspondence to the real (OS or libc) primitive. -/
structure ExternBinding where
  library : Option String
  premise : String
  deriving BEq, Repr

structure ModelBinding where
  symbol : String
  profile : BuildProfile
  params : Array Json
  ret : Json
  importModule : String
  implementation : String
  contract : String
  proof : Option String
  termination : String
  errors : Array String
  effects : String
  dependencies : Array String
  /-- `none`: no declared footprint; only the contract's own `access`/`frame` apply. -/
  footprint : Option ModelFootprint := none
  /-- `some`: `symbol` is an extern callee (`externCallee`), bound at its linker identity. -/
  externBinding : Option ExternBinding := none
  /-- `pointer_width: "target"`: `implementation`, `contract` and `proof` are families over
  `Zig.PtrWidth`, taken at the profile's width. Otherwise they are stated for 64-bit pointers. -/
  widthFamily : Bool := false

/-- An open interface (`docs/interfaces.md`): the function types whose calls through a pointer
that no function of the program serves go to the environment, under `contract` (premise
`premise`, EXT-05). `struct`: every function-pointer field of that struct type (a vtable, or an
interface struct such as `Random`); `function`: one function type (a bare callback). -/
structure InterfaceDecl where
  interface : String
  struct : Option String
  function : Option String
  contract : String
  premise : String
  deriving BEq, Repr, Inhabited

instance : Inhabited ModelBinding := ⟨{
  symbol := "", profile := {name := "", schema := 0, zigVersion := ""},
  params := #[], ret := .null, importModule := "", implementation := "", contract := "",
  proof := none, termination := "", errors := #[], effects := "", dependencies := #[] }⟩

namespace ModelRegistry
private def require {α : Type} (v : Option α) (message : String) : Except String α :=
  match v with | some value => pure value | none => throw message
private def field (j : Json) (k : String) : Except String Json := j.getObjVal? k
private def str (j : Json) (k : String) : Except String String := do
  let s ← (← field j k).getStr?
  unless !s.isEmpty do throw s!"model registry: '{k}' must not be empty"
  pure s
private def strings (j : Json) (k : String) : Except String (Array String) := do
  (← (← field j k).getArr?).mapM Json.getStr?

private def identifier (s : String) : Bool :=
  (s.splitOn ".").all fun part => !part.isEmpty &&
    (part.toList.head?.map fun c => c.isAlpha || c == '_').getD false &&
    part.toList.all (fun c => c.isAlphanum || c == '_' || c == '\'')

/-- A premise ID of `docs/premises.md`: three capital letters, a hyphen, two digits. -/
private def premiseId (s : String) : Bool :=
  match s.toList with
  | [a, b, c, '-', d, e] => [a, b, c].all Char.isUpper && [d, e].all Char.isDigit
  | _ => false

private def keys (j : Json) (allowed : List String) : Except String Unit := do
  for (k, _) in (← j.getObj?).toArray do
    unless allowed.contains k do throw s!"model registry: unsupported field '{k}'"

/-- Bounds apply to expanded schema-1 JSON, including repeated DAG edges. -/
def maxShapeNodes : Nat := 65536
def maxShapeBytes : Nat := 1048576
def maxShapeDepth : Nat := 256
/-- Two containers per type node plus room for registry/profile envelopes. -/
def maxJsonDepth : Nat := 2 * maxShapeDepth + 16

private structure Shape where
  json : Json
  nodes : Nat
  bytes : Nat
  height : Nat
  deriving Inhabited

private structure ShapeState where
  done : Std.HashMap TyId Shape := {}
  active : Std.HashSet TyId := {}
  deriving Inhabited

private partial def jsonNodes : Json → Nat
  | .arr values => 1 + values.foldl (fun n value => n + jsonNodes value) 0
  | .obj fields => 1 + fields.toArray.foldl (fun n (_, value) => n + jsonNodes value) 0
  | _ => 1

private def withinBudget (nodes bytes : Nat) : Except String Unit := do
  unless nodes ≤ maxShapeNodes && bytes ≤ maxShapeBytes do
    throw s!"model registry: expanded signature budget exceeded (limit {maxShapeNodes} JSON nodes, {maxShapeBytes} UTF-8 bytes)"

private def shapeHead (t : Ty) : Ty := match t with
  | .ptr s c _ => .ptr s c 0
  | .array n _ s => .array n 0 s
  | .vector n _ => .vector n 0
  | .optional _ => .optional 0
  | .errorUnion _ _ => .errorUnion 0 0
  | .struct n s fs => .struct n s (fs.map fun (n, _) => (n, 0))
  | .enum n _ e fs => .enum n 0 e fs
  | .union n s tag fs => .union n s (tag.map fun _ => 0) (fs.map fun (n, _) => (n, 0))
  | .tuple fs => .tuple (fs.map fun _ => 0)
  | t => t

private def shapeJson (t : Ty) (l : Layout) (children : Array Json) : Json :=
  Json.mkObj [("type", .str (reprStr (shapeHead t))), ("children", .arr children),
    ("layout", Json.mkObj ([("size", Lean.toJson l.size), ("align", Lean.toJson l.align),
      ("offsets", Lean.toJson l.offsets), ("pointer_align", Lean.toJson l.ptrAlign),
      ("sentinel", .bool l.sentinel), ("volatile", .bool l.isVolatile),
      ("allowzero", .bool l.allowzero), ("host_size", Lean.toJson l.hostSize),
      ("bit_offset", Lean.toJson l.bitOffset)] ++
      l.sentinelByte.toList.map (fun byte => ("sentinel_byte", Lean.toJson byte))))]

private partial def shapeGo (types : Array Ty) (layouts : Array Layout) (id : TyId) :
    StateT ShapeState (Except String) Shape := do
  let state : ShapeState ← get
  if let some cached := state.done[id]? then
    if state.active.size + cached.height > maxShapeDepth then
      throw s!"model registry: signature nesting exceeds {maxShapeDepth} type nodes"
    return cached
  if state.active.contains id then
    throw "model registry: recursive signature is outside the extension API"
  if state.active.size ≥ maxShapeDepth then
    throw s!"model registry: signature nesting exceeds {maxShapeDepth} type nodes"
  let some t := types[id]? | throw s!"model registry: unknown type {id}"
  modify fun state => {state with active := state.active.insert id}
  let children ← (childTys t).mapM (shapeGo types layouts)
  let height := 1 + children.foldl (fun h child => max h child.height) 0
  if height > maxShapeDepth then
    throw s!"model registry: signature nesting exceeds {maxShapeDepth} type nodes"
  let l := layouts[id]?.getD {}
  let base := shapeJson t l #[]
  let nodes := jsonNodes base + children.foldl (fun n child => n + child.nodes) 0
  let bytes := base.compress.utf8ByteSize +
    children.foldl (fun n child => n + child.bytes) 0 + (children.size - 1)
  -- Check costs before attaching repeated child JSON; never serialize an oversized DAG.
  match withinBudget nodes bytes with
  | .error error => throw error
  | .ok () => pure ()
  let shape : Shape := {
    json := base.setObjVal! "children" (.arr (children.map (·.json)))
    nodes := nodes
    bytes := bytes
    height := height
  }
  modify fun state => {state with done := state.done.insert id shape, active := state.active.erase id}
  return shape

/-- Completed memoization avoids retraversing shared types. Expanded-node/byte accounting
also bounds serialization/equality: memoization alone cannot bound expanded schema-1 JSON. -/
private def typeShapesWith (types : Array Ty) (layouts : Array Layout) (roots : Array TyId)
    (state : ShapeState := {}) : Except String (Array Json × ShapeState) := do
  let action : StateT ShapeState (Except String) (Array Json) := do
    let mut shapes : Array Json := #[]
    let mut nodes := 0
    let mut bytes := 0
    for root in roots do
      let shape ← shapeGo types layouts root
      nodes := nodes + shape.nodes
      bytes := bytes + shape.bytes
      match withinBudget nodes bytes with
      | .error error => throw error
      | .ok () => pure ()
      shapes := shapes.push shape.json
    return shapes
  action.run state

/-- What a value of the shape's type is: the types down to the pointers. A type that a signature names can lack its
layout and what it points to (docs/air-json.md §Function types). -/
private partial def valueShape (shape : Json) : Json :=
  let ptrHead := ((reprStr (Ty.ptr "" false 0)).splitOn " ").head!
  let head := shape.getObjValD "type"
  let ptr := match head with | .str s => s.startsWith ptrHead | _ => false
  let children := match shape.getObjValD "children" with | .arr cs => if ptr then #[] else cs | _ => #[]
  .arr #[head, .arr (children.map valueShape)]

def typeShapes (types : Array Ty) (layouts : Array Layout) (roots : Array TyId) : Except String (Array Json) := do
  pure (← typeShapesWith types layouts roots).1

def typeShape (types : Array Ty) (layouts : Array Layout) (id : TyId) : Except String Json := do
  pure (← typeShapes types layouts #[id])[0]!

structure ValueTypeIndex where
  instructions : Std.HashMap InstId TyId := {}
  boolType : Option TyId := none
  voidType : Option TyId := none

def valueTypeIndex (types : Array Ty) (insts : Array Inst) : ValueTypeIndex := Id.run do
  let mut instructions : Std.HashMap InstId TyId := {}
  for i in insts do
    unless instructions.contains i.id do instructions := instructions.insert i.id i.ty
  return {
    instructions := instructions
    boolType := types.findIdx? (· == Ty.bool)
    voidType := types.findIdx? (· == Ty.void)
  }

/-- Shared by the checker and emitter. First instruction occurrence retains the old lookup
semantics; diagnostics remain the same for missing or untyped arguments. -/
def argumentTypeIds (index : ValueTypeIndex) (args : Array Val) : Except String (Array TyId) :=
  args.mapM fun arg => match arg with
    | .inst id => require index.instructions[id]? "model registry: missing argument instruction"
    | .bool _ => require index.boolType "model registry: missing bool type"
    | .void => require index.voidType "model registry: missing void type"
    | v => require v.constTy? "model registry: untyped/function-valued argument is unsupported"

private def signatureWith (f : Func) (index : ValueTypeIndex) (args : Array Val) (ret : TyId)
    (state : ShapeState := {}) : Except String ((Array Json × Json) × ShapeState) := do
  let ids ← argumentTypeIds index args
  let (shapes, state) ← typeShapesWith f.types f.layouts (ids.push ret) state
  pure ((shapes.extract 0 ids.size, shapes[ids.size]!), state)

def signature (f : Func) (args : Array Val) (ret : TyId) : Except String (Array Json × Json) := do
  pure (← signatureWith f (valueTypeIndex f.types f.allInsts) args ret).1

structure CallSite where
  functionIndex : Nat := 0
  function : Func
  values : ValueTypeIndex
  args : Array Val
  ret : TyId
  noreturn : Bool
  spawnFn : Option String

/-- The parameter and return shapes of the model symbol `symbol` at `site`. The bounds and the
cycle check cover the types that this signature reaches. The caller's other types stay outside
the registry, as in a program without one. `state` holds the finished shapes of
`site.function`'s types. -/
private def CallSite.signature (site : CallSite) (symbol : String) (state : ShapeState := {}) :
    Except String ((Array Json × Json) × ShapeState) :=
  (signatureWith site.function site.values site.args site.ret state).mapError
    fun error => s!"{site.function.name}: model '{symbol}': {error}"

/-- Prepend into lists, then reverse each bucket once to retain traversal order. -/
def callIndex (funcs : Array Func) : Std.HashMap String (Array CallSite) := Id.run do
  let mut calls : Std.HashMap String (List CallSite) := {}
  for (f, functionIndex) in funcs.zipIdx do
    let insts := f.allInsts
    let values := valueTypeIndex f.types insts
    for i in insts do
      if let .call (.func name noreturn spawnFn) args := i.op then
        let site : CallSite := {
          functionIndex := functionIndex
          function := f
          values := values
          args := args
          ret := i.ty
          noreturn := noreturn
          spawnFn := spawnFn
        }
        calls := calls.insert name (site :: calls.getD name [])
  return calls.fold (fun buckets name sites => buckets.insert name sites.reverse.toArray)
    ({} : Std.HashMap String (Array CallSite))

/-- The call sites of each model symbol (E02): its direct calls, then every call through a
function pointer of a type at which the program takes the symbol's address (`fnRefs`): the
emitted indirect call dispatches such a pointer to the model (`Emit.lean`, L11). Each site
fixes the argument and result types that the binding's signature must match. -/
def modelCallIndex (funcs : Array Func) : Std.HashMap String (Array CallSite) := Id.run do
  let direct := callIndex funcs
  let mut byType : Std.HashMap String (Array CallSite) := {}
  for (f, functionIndex) in funcs.zipIdx do
    let insts := f.allInsts
    let mut values : Option ValueTypeIndex := none
    for i in insts do
      if let .call callee args := i.op then
        if let some tn := f.calleeValFnTy? callee then
          let index := values.getD (valueTypeIndex f.types insts)
          values := some index
          byType := byType.insert tn ((byType.getD tn #[]).push
            { functionIndex, function := f, values := index, args, ret := i.ty,
              noreturn := false, spawnFn := none })
  let mut sites := direct
  for (tn, name) in fnRefs funcs do
    sites := sites.insert name (sites.getD name #[] ++ byType.getD tn #[])
  return sites

/-- Profile uses the same parser and equality policy as AIR. Legacy bindings must explicitly
select legacy metadata; there is no implicit default or wildcard. -/
def parse (contents : String) : Except String (Array ModelBinding) := do
  let j ← StrictJson.parse contents maxJsonDepth
  keys j ["schema", "models", "interfaces"]
  unless (← (← field j "schema").getNat?) == 1 do throw "unsupported model registry schema"
  (← (← field j "models").getArr?).mapM fun m => do
    keys m ["symbol", "profile", "signature", "import", "implementation", "contract", "trust",
      "proof", "termination", "errors", "effects", "dependencies", "footprint", "extern",
      "pointer_width"]
    let symbol ← str m "symbol"
    -- An extern function is bound by its linker identity, never by a Zig declaration name;
    -- that trust cut must name its premise.
    let externBinding ← match m.getObjVal? "extern", externSymbol? symbol with
      | .error _, none => pure none
      | .ok e, some _ => do
        keys e ["library", "premise"]
        let library ← match (← field e "library") with
          | .null => pure none
          | l => some <$> l.getStr?
        let premise ← str e "premise"
        unless premiseId premise do
          throw s!"model registry: '{symbol}': premise '{premise}' is not a premise ID (docs/premises.md, e.g. OSM-01)"
        pure (some { library, premise : ExternBinding })
      | .error _, some _ => throw s!"model registry: extern binding '{symbol}' needs an 'extern' object with its library and premise"
      | .ok _, none => throw s!"model registry: '{symbol}' is not an extern callee (extern:<symbol>), so it cannot carry 'extern'"
    let p ← field m "profile"
    let schema ← (← field p "schema").getNat?
    let version ← str p "zig_version"
    let facts := (← p.getObj?).toArray.filter fun (k, _) => k != "schema"
    let raw := Json.mkObj <| [("zig_version", .str version)] ++
      (if schema < 12 then [] else [("profile", Json.mkObj facts.toList)])
    let profile ← BuildProfile.parse raw schema version
    unless profile.exactJson == p do throw "model registry: profile must be the complete normalized profile record"
    let sig ← field m "signature"
    keys sig ["params", "return"]
    let params ← (← field sig "params").getArr?
    let ret ← field sig "return"
    let importModule ← str m "import"
    let implementation ← str m "implementation"
    let contract ← str m "contract"
    for name in #[importModule, implementation, contract] do
      unless identifier name do throw s!"model registry: invalid Lean identifier '{name}'"
    let trust ← str m "trust"
    let proof ← match trust with
      | "proved" =>
        let name ← str m "proof"
        unless identifier name do throw "model registry: invalid proof identifier"
        pure (some name)
      | "assumed" =>
        if (m.getObjVal? "proof").isOk then throw "model registry: assumed binding cannot carry proof"
        pure none
      | _ => throw "model registry: trust must be 'proved' or 'assumed'"
    let termination ← str m "termination"
    unless ["total", "partial"].contains termination do throw "model registry: unsupported termination"
    let effects ← str m "effects"
    unless ["preserves", "tracked"].contains effects do throw "model registry: unsupported effects"
    let errors ← strings m "errors"
    for e in errors do
      unless ["overflow", "outOfBounds", "divByZero", "unreachable", "panic", "unspecified",
        "illegal", "deadlock", "unsupportedTimer", "trap", "stackOverflow"].contains e do
        throw s!"model registry: unknown safety error '{e}'"
    let dependencies ← strings m "dependencies"
    unless dependencies.all (fun s => !s.isEmpty) do throw "model registry: empty semantic dependency"
    let footprint ← match m.getObjVal? "footprint" with
      | .error _ => pure none
      | .ok (.str "recorded") => do
        -- The call claims nothing for such a row, so the evidence is never an assumption (EXT-04).
        if proof.isNone then
          throw s!"model registry: '{symbol}': a recorded footprint needs trust 'proved' (its proof \
            shows Zig.External.Contract.Recorded, premise EXT-04)"
        pure (some .recorded)
      | .ok fp => do
        keys fp ["reads", "writes"]
        let indices (k : String) : Except String (Array Nat) := do
          let values ← (← (← field fp k).getArr?).mapM Json.getNat?
          for (index, position) in values.zipIdx do
            unless index < params.size do
              throw s!"model registry: footprint {k} index {index} is not a parameter"
            if (values.extract 0 position).contains index then
              throw s!"model registry: duplicate footprint {k} index {index}"
          pure values
        let reads ← indices "reads"
        let writes ← indices "writes"
        if reads.any writes.contains then
          throw "model registry: footprint index listed as both read and write"
        if effects == "preserves" && !(reads.isEmpty && writes.isEmpty) then
          throw "model registry: preserves binding cannot declare footprint accesses"
        pure (some (.params reads writes))
    -- The pointer width that the Lean declarations are stated for. A row without the field is of
    -- the 64-bit model; at another width only a family over `Zig.PtrWidth` is accepted (`check`),
    -- so Lean itself refuses a 64-bit declaration there, also one whose type names no `usize`.
    let widthFamily ← match (m.getObjVal? "pointer_width").toOption with
      | none => pure false
      | some w =>
        if w == .str "target" then pure true
        else if w == Lean.toJson (64 : Nat) then pure false
        else throw s!"model registry: '{symbol}': unsupported pointer_width {w.compress}: 64 \
          (declarations of the 64-bit model) or \"target\" (families over Zig.PtrWidth)"
    pure {
      symbol := symbol
      profile := profile
      params := params
      ret := ret
      importModule := importModule
      implementation := implementation
      contract := contract
      proof := proof
      termination := termination
      effects := effects
      errors := errors
      dependencies := dependencies
      footprint := footprint
      externBinding := externBinding
      widthFamily := widthFamily
    }

/-- The registry's open interfaces (`docs/interfaces.md`); none without an `interfaces` array. -/
def parseInterfaces (contents : String) : Except String (Array InterfaceDecl) := do
  let j ← StrictJson.parse contents maxJsonDepth
  let .ok entries := j.getObjVal? "interfaces" | return #[]
  (← entries.getArr?).mapM fun e => do
    keys e ["interface", "struct", "function", "contract", "premise"]
    let interface ← str e "interface"
    let struct := (str e "struct").toOption
    let function := (str e "function").toOption
    unless struct.isSome != function.isSome do
      throw s!"model registry: interface '{interface}' needs exactly one of 'struct' and 'function'"
    let contract ← str e "contract"
    unless identifier contract do throw s!"model registry: invalid Lean identifier '{contract}'"
    let premise ← str e "premise"
    -- One premise states the environment's side of every interface (`docs/premises.md`).
    unless premise == "EXT-05" do
      throw s!"model registry: interface '{interface}': premise must be EXT-05 (docs/premises.md)"
    pure { interface, struct, function, contract, premise }

/-- The function types that `decls` open, in declaration order (the generated `Ext`'s field
order), checked against the program: a struct must have function-pointer fields, every opened
type must be called through a pointer somewhere, and no type is opened twice. -/
def openFnTypes (decls : Array InterfaceDecl) (funcs : Array Func) : Except String (Array String) := do
  let called : Std.HashSet String := funcs.foldl (init := {}) fun acc f =>
    f.allInsts.foldl (init := acc) fun acc i => match i.op with
      | .call v _ => match f.calleeValFnTy? v with | some tn => acc.insert tn | none => acc
      | _ => acc
  let mut out : Array String := #[]
  for d in decls do
    -- A struct: its function-pointer fields, in field order, as any function sees them.
    let fieldsOf (s : String) (f : Func) : Option (Array String) := f.types.findSome? fun t =>
      match t with
      | .struct n _ fs => if n == s then some (fs.filterMap fun (_, c) => fnPtrTyName? f.types c) else none
      | _ => none
    let tys : Array String := match d.struct, d.function with
      | some s, _ => (funcs.findSome? (fieldsOf s)).getD #[]
      | none, some fn => #[fn]
      | none, none => #[]
    if tys.isEmpty then
      throw s!"model registry: interface '{d.interface}' names no struct of the program with function-pointer fields"
    -- Fields of one type (a vtable's `start` and `stop`) open it once.
    let used := tys.toList.eraseDups.toArray.filter called.contains
    if used.isEmpty then
      throw s!"model registry: interface '{d.interface}' opens no call through a pointer of the program"
    for tn in used do
      if out.contains tn then throw s!"model registry: function type '{tn}' is opened twice"
      out := out.push tn
  return out

/-- The open interfaces and the function type of each generated `Ext.call<i>`, for the header
of the generated module (`-- air2lean-interfaces:`). -/
def interfaceReport (decls : Array InterfaceDecl) (openTys : Array String) : Json :=
  Json.mkObj [("interfaces", .arr <| decls.map fun d => Json.mkObj ([("interface", .str d.interface)] ++
      (d.struct.map ("struct", .str ·)).toList ++ (d.function.map ("function", .str ·)).toList ++
      [("contract", .str d.contract), ("premise", .str d.premise)])),
    ("ext", .arr <| openTys.mapIdx fun i tn => Json.mkObj [("field", .str s!"call{i}"), ("type", .str tn)])]

/-- Each semantic dependency names another binding, a modelled built-in std model qualified
for the binding's Zig version, or a project Lean declaration. Dependencies are unique, and
those between bindings are acyclic. This checks the declared inventory, not an inferred
proof-dependency closure. -/
def checkDependencies (models : Array ModelBinding) : Except String Unit := do
  let bindings := models.foldl (fun index m => index.insert m.symbol m) ({} : Std.HashMap String ModelBinding)
  for m in models do
    let mut seen : Std.HashSet String := {}
    for d in m.dependencies do
      if seen.contains d then throw s!"model '{m.symbol}': duplicate semantic dependency '{d}'"
      seen := seen.insert d
      if bindings.contains d then continue
      match anyStdModel? d with
      | some std =>
        if let .rejected reason := std.kind then
          throw s!"model '{m.symbol}': semantic dependency '{d}' is outside the subset: {reason}"
        unless m.profile.version?.any std.qualifies do
          throw s!"model '{m.symbol}': semantic dependency '{d}' is not qualified for Zig {m.profile.zigVersion}"
        if let some why := m.profile.version?.bind (std.targetGap? <| Dialect.ofProfile · m.profile) then
          throw s!"model '{m.symbol}': semantic dependency '{d}' is not qualified for this target: {why}"
        if m.profile.pointerBits != 64 then
          if let some why := std.widthGap? then
            throw s!"model '{m.symbol}': semantic dependency '{d}' is outside the \
              {m.profile.pointerBits}-bit pointer model ({why})"
      | none =>
        unless identifier d do
          throw s!"model '{m.symbol}': semantic dependency '{d}' is not a binding, built-in std model or Lean identifier"
  -- Binding-to-binding edges: reject any cycle, including a self-dependency.
  for m in models do
    let mut frontier := m.dependencies.filter bindings.contains
    let mut reached : Std.HashSet String := {}
    while !frontier.isEmpty do
      let d := frontier.back!
      frontier := frontier.pop
      if d == m.symbol then throw s!"model '{m.symbol}': cyclic semantic dependency"
      unless reached.contains d do
        reached := reached.insert d
        frontier := frontier ++ ((bindings[d]?.map (·.dependencies)).getD #[]).filter bindings.contains

/-- The module of the callee whose identity key is `key` (`Func.identities`, B1), or `none` for
a legacy export without module identity. -/
def calleeModule (funcs : Array Func) (key : String) : Option String :=
  funcs.findSome? fun f => (f.identities.find? (·.key == key)).bind (·.module)

/-- Where the program's signature (`params`, `ret`) and the row's first differ: the position, with
the type and size of each (a `usize` that the row states for another pointer width). -/
private def signatureDifference (params : Array Json) (ret : Json) (m : ModelBinding) : String :=
  let describe (shape : Json) : String :=
    let type := match shape.getObjVal? "type" with | .ok (.str t) => t | _ => "no type"
    s!"{type} of size {((shape.getObjValD "layout").getObjValD "size").compress}"
  if params.size != m.params.size then
    s!": {params.size} parameters in the program, {m.params.size} in the row"
  else
    let sides := (params.zip m.params).mapIdx fun i (p, q) => (s!"parameter {i}", p, q)
    match (sides.push ("the result", ret, m.ret)).find? fun (_, p, q) => p != q with
    | some (what, p, q) => s!": {what} is {describe p} in the program, {describe q} in the row"
    | none => ""

/-- All registry entries must bind an actual direct call and cannot override AIR/built-ins.
Function pointers and concurrent clients remain outside this selected extension fragment. -/
def check (models : Array ModelBinding) (profile : BuildProfile) (funcs : Array Func) :
    Except String Unit := do
  if models.isEmpty then return
  unless funcs.all (some ·.dialect.version == profile.version?) do
    throw "model registry: function Zig version differs from checked profile"
  let mut shapes : Std.HashMap Nat ShapeState := {}
  let calls := modelCallIndex funcs
  let refs := fnRefs funcs
  let functionNames := funcs.foldl (fun names f => names.insert f.name) ({} : Std.HashSet String)
  let mut seen : Std.HashSet String := {}
  for m in models do
    if seen.contains m.symbol then throw s!"duplicate model symbol '{m.symbol}'"
    seen := seen.insert m.symbol
    unless m.profile == profile do
      let width := if m.profile.pointerBits == profile.pointerBits then "" else
        s!": the row is for {m.profile.pointerBits}-bit pointers, the program has \
          {profile.pointerBits}-bit pointers"
      throw s!"model '{m.symbol}': exact profile/version mismatch{width}"
    unless m.widthFamily || profile.pointerBits == 64 do
      throw s!"model '{m.symbol}': its declarations are stated for 64-bit pointers, but the target \
        has {profile.pointerBits}-bit pointers: state them over Zig.PtrWidth and set \
        \"pointer_width\": \"target\" (docs/external-models.md §Pointer width)"
    -- Any mode's row: a project binding never shadows a built-in model, the OS boundary included.
    if functionNames.contains m.symbol || (anyStdModel? m.symbol).isSome then
      throw s!"model '{m.symbol}' conflicts with translated AIR or a built-in model"
    let module := calleeModule funcs m.symbol
    if let some reason := projectStdBinding? m.symbol module then throw reason
    if profile.pointerBits != 64 && Identity.stdDeclared module (stdModelBase m.symbol) then
      throw s!"model '{m.symbol}': the OS primitives are modelled for 64-bit targets only"
    -- E02: an address-taken binding is also checked at every call through a pointer of its
    -- type (`modelCallIndex`): that call may dispatch to the model.
    let sites := calls.getD m.symbol #[]
    if sites.isEmpty then
      throw s!"model '{m.symbol}' has no supported direct call and no call through its address"
    for site in sites do
      unless !site.noreturn && site.spawnFn.isNone do
        throw s!"model '{m.symbol}': noreturn/comptime-worker calls are outside the extension API"
      let ((params, ret), state) ← site.signature m.symbol (shapes.getD site.functionIndex {})
      shapes := shapes.insert site.functionIndex state
      unless params == m.params && ret == m.ret do
        throw s!"{site.function.name}: model '{m.symbol}' has incompatible signature/layout\
          {signatureDifference params ret m}"
      let ids ← argumentTypeIds site.values site.args
      let types := site.function.types
      let layouts := site.function.layouts
      if let some (.params reads writes) := m.footprint then
        for index in reads ++ writes do
          unless (match types[ids[index]!]? with | some (.ptr ..) => true | _ => false) do
            throw s!"model '{m.symbol}': footprint parameter {index} is not a pointer or slice"
      -- L13: a volatile parameter is a device effect. Its explicit contract is a write
      -- footprint (a read may change device state); no nested volatile capability.
      for (id, index) in ids.zipIdx do
        let nested := match types[id]? with
          | some (.ptr _ _ child) => containsVolatilePtr types layouts child
          | _ => containsVolatilePtr types layouts id
        if nested then
          throw s!"model '{m.symbol}': parameter {index} has a nested volatile pointer (VOLATILE_ACCESS; only a direct volatile pointer parameter can carry a device contract)"
        if volatilePtrTy types layouts id &&
            !((m.footprint.map (·.writes.contains index)).getD false) then
          throw s!"model '{m.symbol}': volatile pointer parameter {index} must be listed in footprint.writes (VOLATILE_ACCESS: a device access is an observable effect, not a pure repeatable read)"
    -- The exported signature of the symbol's address gives the interpreter the type of its calls
    -- (`Program.takenRet?`), so its values have to be the binding's too.
    let taken := (refs.filter (·.2 == m.symbol)).map (·.1)
    for (f, index) in if taken.isEmpty then #[] else funcs.zipIdx do
      for tn in taken do
        let some ret := f.sigRet? tn | continue
        let (shape, state) ← (typeShapesWith f.types f.layouts #[ret] (shapes.getD index {})).mapError
          fun error => s!"{f.name}: model '{m.symbol}': {error}"
        shapes := shapes.insert index state
        unless shape.map valueShape == #[valueShape m.ret] do
          throw s!"{f.name}: model '{m.symbol}': the function type of its address has another result than the binding"
  checkDependencies models
  -- E02 (premise EXT-04): in a concurrent program a model call is one scheduler step, and the
  -- emitted call claims each declared footprint block first, so a conflicting access of another
  -- thread is a race. That needs the footprint. A `recorded` one is claimed by the model's own
  -- entries, as its evidence proves.
  unless (concFunctions funcs (models.map (·.symbol))).isEmpty do
    for m in models do
      if m.footprint.isNone then
        throw s!"model '{m.symbol}': a model in a concurrent program needs a declared 'footprint' \
          (its blocks are claimed for race detection before each call, premise EXT-04)"

/-- Authoring template: missing implementation/contract/policy fields intentionally make
this invalid as a registry until the project supplies and reviews its own declarations. -/
def template (profile : BuildProfile) (funcs : Array Func) : Except String Json := do
  let mut names : Array String := #[]
  let mut entries : Array Json := #[]
  -- The only form that `check` accepts at another width than 64 bits.
  let width := if profile.pointerBits == 64 then [] else [("pointer_width", Json.str "target")]
  for f in funcs do
    let insts := f.allInsts
    let values := valueTypeIndex f.types insts
    for i in insts do
      if let .call (.func name false none) args := i.op then
        unless names.contains name || funcs.any (·.name == name) || (anyStdModel? name).isSome ||
            (projectStdBinding? name (calleeModule funcs name)).isSome do
          names := names.push name
          let site : CallSite :=
            { function := f, values, args, ret := i.ty, noreturn := false, spawnFn := none }
          let ((params, ret), _) ← site.signature name
          -- An extern callee keeps its declared library; its premise is the author's to name.
          let library := (externSymbol? name).map fun symbol =>
            ("extern", Json.mkObj [("library", Lean.toJson
              ((f.externs.find? (·.name == symbol)).bind (·.library)))])
          entries := entries.push <| Json.mkObj ([("symbol", .str name),
            ("profile", profile.exactJson),
            ("signature", Json.mkObj [("params", .arr params), ("return", ret)])] ++
            library.toList ++ width)
  -- E02: an address-taken symbol without AIR (`&ext_visit`), typed by its first call through a
  -- pointer of its type.
  let sites := modelCallIndex funcs
  for (_, name) in fnRefs funcs do
    unless names.contains name || funcs.any (·.name == name) do
      let some site := (sites.getD name #[])[0]? | continue
      names := names.push name
      let ((params, ret), _) ← site.signature name
      let library := (externSymbol? name).map fun _ =>
        ("extern", Json.mkObj [("library", .null)])
      entries := entries.push <| Json.mkObj ([("symbol", .str name),
        ("profile", profile.exactJson),
        ("signature", Json.mkObj [("params", .arr params), ("return", ret)])] ++
        library.toList ++ width)
  pure <| Json.mkObj [("schema", Lean.toJson (1 : Nat)), ("models", .arr entries)]

/-- Report trust separately from the qualified runtime semantics. No proved label is evidence
until the generated obligation has passed Lean kernel checking. -/
def report (models : Array ModelBinding) : Json :=
  Json.mkObj [("schema", Lean.toJson (1 : Nat)),
    ("qualification", .str "selected-sequential-direct-MemM-models"),
    ("bindings", .arr <| models.map fun m => Json.mkObj <| [
      ("symbol", .str m.symbol), ("profile", m.profile.exactJson),
      ("signature", Json.mkObj [("params", .arr m.params), ("return", m.ret)]),
      ("implementation", .str m.implementation), ("contract", .str m.contract),
      ("trust", .str (if m.proof.isSome then "proved-obligation" else "assumed")),
      ("proof", Lean.toJson m.proof), ("termination", .str m.termination),
      ("errors", Lean.toJson m.errors), ("effects", .str m.effects),
      ("dependencies", Lean.toJson m.dependencies),
      ("footprint", match m.footprint with
        | some (.params reads writes) =>
          Json.mkObj [("reads", Lean.toJson reads), ("writes", Lean.toJson writes)]
        | some .recorded => .str "recorded"
        | none => .null)] ++
      -- Only an extern binding has the field: other reports are unchanged.
      (m.externBinding.map fun e => ("extern", Json.mkObj [("library", Lean.toJson e.library),
        ("premise", .str e.premise)])).toList ++
      -- Likewise only a width family.
      (if m.widthFamily then [("pointer_width", Json.str "target")] else [])),
    ("assumptions", Lean.toJson <| (models.filter (·.proof.isNone)).map (·.symbol))]
end ModelRegistry
end Air2Lean
