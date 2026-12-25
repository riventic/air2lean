import Air2Lean.Air.ComptimeFields
import Air2Lean.Air.StrictJson
import Air2Lean.Air.Op
import Air2Lean.Air.Profile
import Air2Lean.Air.Schema

/-!
# AIR JSON parser

Parses one exported function file (`docs/air-json.md`) into `RawFunc`: a literal,
tag-agnostic mirror of the JSON. `Normalize.lean` turns a `RawFunc` into a version-independent
`Func` (`Air2Lean/Air/Op.lean`).

The `types` table and `Ref` shapes do not depend on the Zig version (`docs/air-json.md`), so
this file builds `Air2Lean.Ty` and `Air2Lean.Val` directly. Only instruction *tags* are
version-specific, so `RawInst` keeps `tag` as a raw string for `Normalize.lean` to interpret.
-/

namespace Air2Lean.Raw

open Lean (Json)

/-- One operand of an `assembly` instruction: its constraint, its ZIR-source name, and (for an
input, always; for an output, unless it is the asm expression's own result) the operand `Val`
(`docs/air-json.md`). -/
structure RawAsmOperand where
  constraint : String
  name : String
  ref : Option Val

/-- The `assembly` instruction's asm-specific fields (`docs/air-json.md`). Not a variant of
`RawInst` itself: `id`/`ty` already cover the result, and every other AIR tag has no use for
these fields, so keeping them optional on `RawInst` (like `body`/`callee`/...) matches the
existing shape. -/
structure RawAsm where
  source : String
  isVolatile : Bool
  clobbers : Array String
  outputs : Array RawAsmOperand
  inputs : Array RawAsmOperand

/-- A function's declaration site (`src`, additive exporter metadata): its file relative to the
owning module's root, the module name and the 1-based declaration line. Provenance only:
translation never reads it. -/
structure RawSrc where
  file : String
  module : String
  declLine : Nat
  deriving BEq, Repr

mutual

structure RawInst where
  id : InstId
  tag : String
  /-- Missing only for `inferred_alloc*`, which is outside the subset. -/
  ty : Option TyId
  args : Array Val
  /-- `block`, `loop`, `dbg_inline_block`. -/
  body : Array RawInst
  /-- `cond_br`. -/
  thenBody : Array RawInst
  /-- `cond_br`'s `else`, or `switch_br`/`loop_switch_br`'s `else`. -/
  elseBody : Array RawInst
  /-- `switch_br`, `loop_switch_br`. -/
  cases : Array RawCase
  /-- `br`, `switch_dispatch`: a block id. `repeat`: a loop id. -/
  target : Option InstId
  /-- `arg`: ZIR parameter index. -/
  param : Option Nat
  /-- `call*`. -/
  callee : Option Val
  /-- `struct_field_val`, `struct_field_ptr`, `union_init`. -/
  index : Option Nat
  /-- `dbg_var_ptr`, `dbg_var_val`, `dbg_arg_inline`. -/
  name : Option String
  /-- `dbg_stmt`. -/
  line : Option Nat
  /-- `dbg_stmt`: 1-based column (additive provenance; absent in older exports). -/
  column : Option Nat := none
  /-- `dbg_inline_block`: the inlined function's declaration site (additive provenance). -/
  src : Option RawSrc := none
  /-- `atomic_load`, `atomic_rmw`'s ordering. -/
  order : Option String
  /-- `atomic_rmw`'s `AtomicRmwOp`. -/
  rmwOp : Option String
  /-- `cmpxchg_weak`/`cmpxchg_strong`. -/
  successOrder : Option String
  failureOrder : Option String
  /-- `reduce`'s (`std.builtin.ReduceOp`) or `cmp_vector`'s (`std.math.CompareOperator`) operator
  name. -/
  op : Option String
  /-- `shuffle_one`, `shuffle_two` (0.15.2+), `shuffle` (0.14.1): the mask, in lane order. -/
  mask : Array ShuffleLane
  /-- `assembly`. -/
  asm : Option RawAsm
  /-- `runtime_nav_ptr`: the global's entry in the `globals` table. -/
  global : Option Nat := none
  /-- A call: the type `?*StackTrace` of the error return trace the callee also receives
  (`err_trace`), or `some none` when the exporter could not resolve it (`err_trace_unresolved`).
  `save_err_return_trace_index`: `ptrTy` is its field pointer type (§Error return trace). -/
  errTrace : Option (Option TyId) := none
  ptrTy : Option TyId := none
  unsupported : Bool

/-- One case of a `switch_br`/`loop_switch_br`, before tag interpretation. -/
structure RawCase where
  items : Array Val
  ranges : Array (Val × Val)
  body : Array RawInst

end

deriving instance BEq for RawAsmOperand, RawAsm, RawInst, RawCase

structure RawFunc where
  schema : Nat
  /-- `zig_version`, parsed once; `none` for a version outside `ZigVersion.all`, which
  `normalize` rejects. Its spelling is `profile.zigVersion` (`BuildProfile.collect` checks the
  profile's against the top-level one). -/
  version? : Option ZigVersion
  profile : BuildProfile
  name : String
  params : Array TyId
  ret : TyId
  body : Array RawInst
  types : Array Ty
  layouts : Array Layout
  globals : Array Global
  /-- The function's declaration site (additive provenance; absent in older exports). -/
  src : Option RawSrc := none
  /-- The file's identities (`Identity.rewrite`), its own first. -/
  identities : Array Identity.Record := #[]
  externs : Array ExternDecl := #[]
  exportDecl : Option ExportDecl := none
  /-- The hidden error-return-trace parameter (`err_trace`, §Error return trace): its type
  `?*StackTrace`, or `some none` for `err_trace_unresolved`. `Canon.errTraces` resolves it. -/
  errTrace : Option (Option TyId) := none
  /-- The indices of the `noalias` parameters (`noalias`, schema 12; legacy schemas have none). -/
  noalias : Array Nat := #[]
  /-- `unchecked_ib`: the illegal behaviours that the patched compiler's Sema lowers to `unreach`
  where it has no safety check (`zig-patch/<version>/hook.patch`); empty in older exports. -/
  uncheckedIb : Array String := #[]
  /-- `projections`: how each constant pointer got its offset; empty in older exports. -/
  projections : Array ConstProjection := #[]
  /-- `fn_types`: the signatures of the function types; empty in older exports. -/
  fnTypes : Array FnSig := #[]
  /-- `--allocator-model` of this parse (`AllocatorModel`). -/
  allocatorModel : AllocatorModel := .std
  /-- `--io-model` of this parse (`IoModel`). -/
  ioModel : IoModel := .std
  deriving BEq

/-- `some j` if `j`'s object has a non-null value at `k`, `none` if the key is absent (or
`null`). -/
def optField (j : Json) (k : String) : Option Json :=
  let v := j.getObjValD k
  if v.isNull then none else some v

/-- Optional flags default only when absent; malformed supplied flags are errors. -/
def boolField (j : Json) (k : String) : Except String Bool :=
  match j.getObjVal? k with
  | .ok v => v.getBool?
  | .error _ => pure false

/-- Presence markers must be the literal `true`. -/
def trueMarker (j : Json) (k : String) : Except String Bool := do
  match j.getObjVal? k with
  | .ok v =>
    unless (← v.getBool?) do throw s!"'{k}' must be true when supplied"
    pure true
  | .error _ => pure false

/-- Nested constants must match their fields. SSA refs are rejected later with the
canonicalizer's contextual diagnostic. Bool, void, and function refs have no stored type ID. -/
def checkConstType (fnName : String) (types : Array Ty) (expected : TyId) (v : Val) :
    Except String Unit := do
  let some t := types[expected]? | throw s!"{fnName}: unknown type id {expected}"
  let compatible : Bool := match v with
    | .inst _ => true
    | .bool _ => t == .bool
    | .void => t == .void
    | .func .. => match t with
      | .other n => n.startsWith "fn ("
      | .ptr "one" _ c => match types[c]? with
        | some (.other n) => n.startsWith "fn ("
        | _ => false
      | _ => false
    | _ => (v.constTy?.bind (types[·]?)) == some t
  unless compatible do throw s!"{fnName}: constant does not match type {expected}"

/-- An integer constant as `fmtValue` prints it: optional leading `-`, then decimal digits. -/
def parseIntLit (fnName : String) (s : String) : Except String Int := do
  if s.length > 32768 then throw s!"{fnName}: integer literal exceeds 32768 characters"
  if s.startsWith "-" then
    match (s.drop 1).toNat? with
    | some n => return (-(n : Int))
    | none => throw s!"{fnName}: not an integer literal: {s}"
  else
    match s.toNat? with
    | some n => return (n : Int)
    | none => throw s!"{fnName}: not an integer literal: {s}"

def parseTy (j : Json) (allocatorModel : AllocatorModel := .std) (ioModel : IoModel := .std) :
    Except String Ty := do
  let k ← (← j.getObjVal? "k").getStr?
  match k with
  | "int" =>
    let signed ← (← j.getObjVal? "signed").getBool?
    let bits ← (← j.getObjVal? "bits").getNat?
    return .int signed bits
  | "float" =>
    let bits ← (← j.getObjVal? "bits").getNat?
    return .float bits
  | "bool" => return .bool
  | "void" => return .void
  | "noreturn" => return .noreturn
  | "ptr" =>
    let size ← (← j.getObjVal? "size").getStr?
    let isConst ← (← j.getObjVal? "const").getBool?
    let child ← (← j.getObjVal? "child").getNat?
    return .ptr size isConst child
  | "array" =>
    let len ← (← j.getObjVal? "len").getNat?
    let child ← (← j.getObjVal? "child").getNat?
    return .array len child (← boolField j "sentinel")
  | "vector" =>
    let len ← (← j.getObjVal? "len").getNat?
    let child ← (← j.getObjVal? "child").getNat?
    return .vector len child
  | "optional" =>
    let child ← (← j.getObjVal? "child").getNat?
    return .optional child
  | "struct" =>
    let name ← (← j.getObjVal? "name").getStr?
    -- `--allocator-model translated`: `mem.Allocator` is the ordinary struct `{ptr, vtable}`.
    if name == "mem.Allocator" && allocatorModel == .std then return .allocator
    if name == "Thread" then return .thread
    -- `--io-model translated`: `Io`, `Io.Group` and `Io.Future(T)` are ordinary structs.
    if name == "Io" && ioModel == .std then return .io
    -- The model owns the whole group (`Ty.ioGroup`): the type is taken by its name, and its
    -- size by `Check.lean`'s `modelLayout`. Its one constant, `Io.Group.init`, is recognised by
    -- the shape of the 0.16.0/0.17.1 fields (`ioGroupInit`); any other constant is rejected.
    if name == "Io.Group" && ioModel == .std then return .ioGroup
    -- A struct that is only behind a pointer can have no known fields (`no_fields`).
    if (← trueMarker j "no_fields") then return .other name
    -- `Io.Future(T)`: exactly `any_future: ?*Io.AnyFuture` then `result: T` (Zig 0.16.0, 0.17.1).
    if ioModel == .std && name.startsWith "Io.Future(" && name.endsWith ")" then
      let fieldsJ ← (← j.getObjVal? "fields").getArr?
      let names ← fieldsJ.mapM fun fj => do (← fj.getObjVal? "name").getStr?
      unless names == #["any_future", "result"] do
        throw s!"{name}: unexpected fields {names}"
      return .future (← (← fieldsJ[1]!.getObjVal? "ty").getNat?)
    let layout ← (← j.getObjVal? "layout").getStr?
    let fieldsJ ← (← j.getObjVal? "fields").getArr?
    let fields ← fieldsJ.mapM fun fj => do
      let fname ← (← fj.getObjVal? "name").getStr?
      let fty ← (← fj.getObjVal? "ty").getNat?
      return (fname, fty)
    return .struct name layout fields
  | "tuple" =>
    let fieldsJ ← (← j.getObjVal? "fields").getArr?
    let fields ← fieldsJ.mapM fun fj => do
      let fty ← fj.getObjVal? "ty"
      fty.getNat?
    return .tuple fields
  | "enum" =>
    let name ← (← j.getObjVal? "name").getStr?
    let tag ← (← j.getObjVal? "tag").getNat?
    let exhaustive ← (← j.getObjVal? "exhaustive").getBool?
    let fieldsJ ← (← j.getObjVal? "fields").getArr?
    let fields ← fieldsJ.mapM fun fj => do
      let fname ← (← fj.getObjVal? "name").getStr?
      let v ← (← fj.getObjVal? "value").getStr?
      return (fname, ← parseIntLit name v)
    return .enum name tag exhaustive fields
  | "union" =>
    let name ← (← j.getObjVal? "name").getStr?
    if (← trueMarker j "no_fields") then return .other name
    let layout ← (← j.getObjVal? "layout").getStr?
    -- A bare union's hidden tag (`safety_tag`) is a tag like the one of a `union(enum)`: the
    -- layout, the ops and the safety checks are the same.
    let tag ← match optField j "tag" <|> optField j "safety_tag" with
      | some tj => some <$> tj.getNat?
      | none => pure none
    let fieldsJ ← (← j.getObjVal? "fields").getArr?
    let fields ← fieldsJ.mapM fun fj => do
      let fname ← (← fj.getObjVal? "name").getStr?
      let fty ← (← fj.getObjVal? "ty").getNat?
      return (fname, fty)
    return .union name layout tag fields
  -- A declared `opaque {}` (exporters that mark it; an older export writes it as `other`,
  -- which stays outside the subset). The primitive has only its `other` entry.
  | "opaque" =>
    let name ← (← j.getObjVal? "name").getStr?
    if name == Ty.anyopaqueName then
      throw s!"a declared opaque type cannot have the primitive's name '{name}'"
    opaqueEntry name
  | "other" =>
    let name ← (← j.getObjVal? "name").getStr?
    if name == Ty.anyopaqueName then opaqueEntry name else return .other name
  | "error_union" =>
    let set ← (← j.getObjVal? "error").getNat?
    let payload ← (← j.getObjVal? "payload").getNat?
    return .errorUnion set payload
  | "error_set" =>
    -- `inferred`: an inferred set not yet resolved; like `anyerror`, its names are unknown.
    let any ← trueMarker j "any"
    let inferred ← trueMarker j "inferred"
    if any || inferred then return .errorSet none
    else
      let errsJ ← (← j.getObjVal? "errors").getArr?
      let errs ← errsJ.mapM Json.getStr?
      return .errorSet (some errs)
  | other => throw s!"unknown type kind: {other}"
where
  /-- An opaque type has no layout: an entry that states one is not an export of it. -/
  opaqueEntry (name : String) : Except String Ty := do
    if (optField j "abi_size").isSome || (optField j "abi_align").isSome then
      throw s!"opaque type '{name}' has no size, alignment or values: its entry cannot state a layout"
    return .opaque name

/-- The memory facts of a type entry (schema 6): `abi_size`, `abi_align`, the fields' `offset`,
`sentinel`, and a pointer's `ptr_align`, `volatile`, `allowzero`, `host_size`, `bit_offset`,
`vector_index`. -/
def parseLayout (j : Json) : Except String Layout := do
  let nat? (k : String) : Except String (Option Nat) :=
    match optField j k with
    | some v => some <$> v.getNat?
    | none => pure none
  let bool := boolField j
  let offsets ← match optField j "fields" with
    | some (.arr fs) => fs.filterMapM fun fj => match optField fj "offset" with
      | some o => some <$> o.getNat?
      | none => pure none
    | _ => pure #[]
  let hostSize := (← nat? "host_size").getD 0
  let bitOffset ← nat? "bit_offset"
  let sentinelByte ← match optField j "sentinel_byte" with
    | none => pure none
    | some v => do
      let text ← v.getStr?
      let some n := text.toNat? | throw "sentinel_byte must be decimal byte text"
      unless n < 256 do throw "sentinel_byte must be in 0..255"
      unless (← bool "sentinel") do throw "sentinel_byte requires sentinel=true"
      pure (some n)
  if hostSize != 0 && bitOffset.isNone then
    throw "a bit-pointer needs 'bit_offset' (schema ≥ 11)"
  -- `null`: not a lane pointer. Absent: an older export, which did not tell the two apart.
  let vectorIndexExported := (j.getObjVal? "vector_index").toOption.isSome
  let (vectorIndex, runtimeLane) ← match optField j "vector_index" with
    | none => pure (none, false)
    | some (.str "runtime") => pure (none, true)
    | some v => match v.getNat? with
      | .ok i => pure (some i, false)
      | .error _ => throw "vector_index must be null, a lane index or \"runtime\""
  return { size := ← nat? "abi_size", align := ← nat? "abi_align", offsets,
           ptrAlign := ← nat? "ptr_align", sentinel := ← bool "sentinel", sentinelByte,
           isVolatile := ← bool "volatile",
           allowzero := ← bool "allowzero", hostSize,
           bitOffset := bitOffset.getD 0, vectorIndex, runtimeLane, vectorIndexExported,
           comptimeFields := ← bool ComptimeFields.erasedKey, unmodeled := Schema.unmodeled j }

/-- A hex digit's value, `0`-`9`/`a`-`f`/`A`-`F`. -/
def hexDigitVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- A float's bits as `"0x"` + exactly `bits / 4` hex digits: an `fbits` constant
(`docs/air-json.md`) or a diff-protocol value (`tests/diff/Diff.lean`). -/
def parseHexNat (fnName : String) (bits : Nat) (s : String) : Except String Nat := do
  unless supportedFloatWidth bits do
    throw s!"{fnName}: unsupported float width {bits} (only 16, 32, 64, 80, 128)"
  if !s.startsWith "0x" then throw s!"{fnName}: not a hex literal: {s}"
  let digits := (s.drop 2).toString.toList
  if digits.length != bits / 4 then
    throw s!"{fnName}: {s} has {digits.length} hex digits, expected {bits / 4} for {bits} bits"
  digits.foldlM (fun acc c => do
    let some d := hexDigitVal c
      | throw s!"{fnName}: invalid hex digit '{c}' in {s}"
    return acc * 16 + d) 0

/-- A constant's `val` string, given its already-resolved type: decimal integer, `true`/`false`,
or `{}`. Shared between a top-level constant and an optional's payload (below): the exporter's
`fmtValue` reuses this same string format for the payload, disambiguated only by `ty`. -/
def parseLeafVal (fnName : String) (tyId : TyId) (ty : Ty) (s : String) : Except String Val := do
  match ty with
  | .int signed bits =>
    let n ← parseIntLit fnName s
    unless integerFits signed bits n do
      throw s!"{fnName}: integer constant does not fit type {tyId}"
    return .int tyId n
  | .bool =>
    match s with
    | "true" => return .bool true
    | "false" => return .bool false
    | _ => throw s!"{fnName}: not a boolean literal: {s}"
  | .void =>
    if s == "{}" then return .void
    else throw s!"{fnName}: not a void literal: {s}"
  | other => throw s!"{fnName}: constant of unsupported type {repr other}"

private inductive PackedVisit where
  | unseen | active | done (width : Nat)
  deriving Inhabited

/-- The bit width of an integer, bool, float, enum tag, packed struct (sum), packed union
(widest field) or vector (`len` lanes) (the `packedBits` model in `Memory.lean`, which this file
cannot import). Memoized explicit DFS completes shared
field types once; cycles/unknown widths return `none` even for direct API calls that did not run `validateTypeGraph`. -/
def packedWidth (types : Array Ty) (id : TyId) : Option Nat := Id.run do
  match types[id]? with
  | some (.int _ bits) | some (.float bits) => return some bits
  | some .bool => return some 1
  | some (.enum ..) | some (.struct _ "packed" _) | some (.union _ "packed" none _)
  | some (.vector ..) => pure ()
  | _ => return none
  let mut states : Array PackedVisit := Array.replicate types.size .unseen
  let mut tasks : List (TyId × Bool) := [(id, false)]
  while !tasks.isEmpty do
    let (current, finish) := tasks.head!
    tasks := tasks.tail!
    let some t := types[current]? | return none
    if finish then
      let children : Array TyId := match t with
        | .enum _ tag _ _ | .vector _ tag => #[tag]
        | .struct _ "packed" fs | .union _ "packed" none fs =>
          fs.map (fun (field : String × TyId) => field.2)
        | _ => #[]
      let mut width : Nat := 0
      for child in children do
        let some (PackedVisit.done w) := states[child]? | return none
        -- A packed union is its widest field; a vector `len` lanes.
        width := match t with
          | .union .. => Nat.max width w
          | .vector len _ => len * w
          | _ => width + w
      states := states.set! current (.done width)
    else
      match states[current]? with
      | some (.done _) => pure ()
      | some .active | none => return none
      | some .unseen =>
        match t with
        | .int _ bits | .float bits => states := states.set! current (.done bits)
        | .bool => states := states.set! current (.done 1)
        | .enum _ tag _ _ | .vector _ tag =>
          states := states.set! current .active
          tasks := (tag, false) :: (current, true) :: tasks
        | .union _ "packed" none fs =>
          if fs.isEmpty then return none
          states := states.set! current .active
          tasks := fs.toList.map (fun (field : String × TyId) => (field.2, false)) ++ ((current, true) :: tasks)
        | .struct _ "packed" fs =>
          states := states.set! current .active
          tasks := fs.toList.map (fun (field : String × TyId) => (field.2, false)) ++ ((current, true) :: tasks)
        | _ => return none
  match states[id]? with
  | some (.done width) => return some width
  | _ => return none

/-- A packed struct constant written as `.{ .f = v, … }` (the exporter's `fmtValue` for some
constants): its backing integer, field 0 in the lowest bits. A field value is an integer or
`true`/`false`. -/
def parsePackedLit (fnName : String) (types : Array Ty) (fields : Array (String × TyId)) (s : String) :
    Except String Int := do
  unless s.startsWith ".{" && s.endsWith "}" do
    throw s!"{fnName}: malformed packed constant: {s}"
  let body := ((s.drop 2).dropEnd 1).toString
  let parts := (body.splitOn ",").map (·.trimAscii.toString) |>.filter (· != "")
  let mut acc : Nat := 0
  let mut off : Nat := 0
  for ((name, fty), part) in fields.toList.zip parts do
    let some w := packedWidth types fty
      | throw s!"{fnName}: packed field {name} has no bit width"
    if off + w > 65535 then throw s!"{fnName}: packed integer width exceeds 65535 bits"
    let v ← match (part.splitOn "=").map (·.trimAscii.toString) with
      | [lhs, rhs] =>
        if lhs != "." ++ name then throw s!"{fnName}: packed constant {s}: field {lhs}, expected .{name}"
        match types[fty]? with
        | some .bool =>
          if rhs == "true" then pure (1 : Int) else if rhs == "false" then pure 0
          else throw s!"{fnName}: packed field {name} requires true or false"
        | some (.int signed bits) =>
          let v ← parseIntLit fnName rhs
          unless integerFits signed bits v do
            throw s!"{fnName}: packed field {name} value {v} does not fit its integer type"
          pure v
        | some (.enum _ tag exhaustive tags) =>
          let some (.int signed bits) := types[tag]?
            | throw s!"{fnName}: packed field {name} has a non-integer enum tag"
          let v ← parseIntLit fnName rhs
          unless integerFits signed bits v do
            throw s!"{fnName}: packed field {name} value {v} does not fit its enum tag type"
          if exhaustive && !tags.any (fun (_, value) => value == v) then
            throw s!"{fnName}: packed field {name} value {v} is not a declared enum tag"
          pure v
        | some (.struct _ "packed" _) =>
          let v ← parseIntLit fnName rhs
          unless integerFits false w v do
            throw s!"{fnName}: packed field {name} value {v} does not fit its packed backing type"
          pure v
        | _ => throw s!"{fnName}: packed field {name} has an unsupported value type"
      | _ => throw s!"{fnName}: packed constant {s}: cannot read {part}"
    acc := acc + (v % (2 ^ w : Nat)).toNat * 2 ^ off
    off := off + w
  if parts.length != fields.size then
    throw s!"{fnName}: packed constant {s} has {parts.length} fields, expected {fields.size}"
  pure acc

/-- A packed union constant of `w` bits as Zig 0.16+ prints it from its backing integer
(`print_value.zig`, `bitpack`): `@bitCast(@as(T, k))` with `T` the backing `uW` or `iW`, or (0.17,
an explicit backing integer `packed union(T)`) `@fromBackingInt(k)`. The result is the `w` bits of
`k`. The printed backing type must have the union's width, and `k` must fit it (a
`@fromBackingInt` names no type: `k` must fit `uW` or `iW`). -/
def parsePackedUnionLit (fnName : String) (w : Nat) (s : String) : Except String Nat := do
  let (signed?, lit) ← if s.startsWith "@bitCast(@as(" && s.endsWith "))" then
      match (((s.drop 13).dropEnd 2).toString.splitOn ", ") with
      | [t, k] =>
        if t == s!"u{w}" then pure (some false, k)
        else if t == s!"i{w}" then pure (some true, k)
        else throw s!"{fnName}: packed union constant {s}: backing type {t}, expected u{w} or i{w}"
      | _ => throw s!"{fnName}: malformed packed union constant: {s}"
    else if s.startsWith "@fromBackingInt(" && s.endsWith ")" then
      pure (none, ((s.drop 16).dropEnd 1).toString)
    else throw s!"{fnName}: malformed packed union constant: {s}"
  let k ← parseIntLit fnName lit
  let fits := match signed? with
    | some signed => integerFits signed w k
    | none => integerFits false w k || integerFits true w k
  unless fits do throw s!"{fnName}: packed union constant {s} does not fit {w} bits"
  pure (k % (2 ^ w : Nat)).toNat

/-- The one value of a zero-bit type: `u0`, `void`, an `enum(u0)`'s tag, an array or vector with
no items or of zero-bit items, a struct or tuple of zero-bit fields; `none` for any other type.
Such a type has no bits, so an `undefined` of it is not undefined: it is that value. (Zig 0.15.2
exports a `u0` field of a packed struct constant as `undef`; 0.15.2–0.17.1 a `u0`, `void` or
`[n]u0` field of an ordinary struct constant.) The value counterpart of `Canon.lean`'s
`onePossibleValue` (Zig's), for the types that have a constant form here: a union or optional
with one value gives `none`, and the constant stays `undef` (fail closed). -/
def zeroBitVal? (types : Array Ty) (id : TyId) : Option Val :=
  go types.size id
where
  /-- `fuel` bounds the depth: a malformed type graph with a cycle gives `none`. -/
  go : Nat → TyId → Option Val
    | 0, _ => none
    | fuel + 1, id =>
      -- `n` items of type `c`: none at all, or each the one value of `c`.
      let items (n c : Nat) : Option Val :=
        if n == 0 then some (.agg id #[]) else (go fuel c).map fun v => .agg id (Array.replicate n v)
      match types[id]? with
      | some (.int _ 0) => some (.int id 0)
      | some .void => some .void
      -- The tag `0` is a value unless the enum is exhaustive without a field of tag `0`.
      | some (.enum _ tag exhaustive fields) =>
        if types[tag]? matches some (.int _ 0) && (!exhaustive || fields.any (·.2 == 0)) then
          some (.enumTag id 0)
        else none
      | some (.array n c s) => items (n + if s then 1 else 0) c
      | some (.vector n c) => items n c
      | some (.struct _ _ fs) => (fs.mapM fun (f : String × TyId) => go fuel f.2).map (.agg id)
      | some (.tuple fs) => (fs.mapM (go fuel)).map (.agg id)
      | _ => none

/-- The `elems` of the constant `Io.Group.init`: `token` is an `atomic.Value(?*anyopaque)` whose
`raw` is `null`, and `state` is `0`. -/
def ioGroupInit (elems : Array Json) : Bool :=
  let isNull (j : Json) := optField j "null" == some (.bool true)
  let isZero (j : Json) := optField j "val" == some (.str "0")
  let tokenNull (j : Json) := match optField j "elems" with
    | some (.arr #[raw]) => isNull raw
    | _ => false
  match elems with
  | #[token, state] => tokenNull token && isZero state
  | _ => false

/-- A `Ref`: `{"inst": id}`, `{"ty", "val"}`, `{"ty", "undef": true}`, `{"ty", "func",
"noreturn"}`, `{"ty", "err"}` (an error value, or an error-union constant in the error state —
`ty`'s `k` disambiguates) / `{"ty", "payload"}` (an error-union constant in the ok state; nested
`Ref`, recursively), `{"ty", "fbits"}` (a float constant, schema 3), or `{"ty", "some"}` (an
optional constant holding a payload; nested `Ref`, recursively) / `{"ty", "null": true}` (an
optional constant, `null`) (`docs/air-json.md`). -/
partial def parseVal (fnName : String) (types : Array Ty) (j : Json) : Except String Val := do
  let forms := ["inst", "func", "extern", "undef", "err", "payload", "some", "null", "enum",
    "uval", "elems", "ptr", "slice_ptr", "fbits", "val"]
  unless (forms.filter fun k => (j.getObjVal? k).toOption.isSome).length == 1 do
    throw s!"{fnName}: a reference must have exactly one value form"
  if let some instJ := optField j "inst" then
    return .inst (← instJ.getNat?)
  else if let some externJ := optField j "extern" then
    -- An extern function: its symbol; the function's `externs` table declares it.
    return .func (externCallee (← externJ.getStr?)) (← boolField j "noreturn")
  else if let some funcJ := optField j "func" then
    let name ← funcJ.getStr?
    let noreturn ← boolField j "noreturn"
    let spawnFn ← match optField j "comptime_fn" with
      | some sj => some <$> sj.getStr?
      | none => pure none
    return .func name noreturn spawnFn
  else
    let tyId ← (← j.getObjVal? "ty").getNat?
    let some ty := types[tyId]?
      | throw s!"{fnName}: unknown type id {tyId} in constant ref"
    if (← trueMarker j "undef") then
      return .undef tyId
    else if let some errJ := optField j "err" then
      let name ← errJ.getStr?
      match ty with
      | .errorSet _ => return .err tyId name
      | .errorUnion .. => return .errUnionErr tyId name
      | other => throw s!"{fnName}: 'err' constant of unexpected type {repr other}"
    else if let some payloadJ := optField j "payload" then
      match ty with
      | .errorUnion _ p =>
        let v ← parseVal fnName types payloadJ
        checkConstType fnName types p v
        return .errUnionOk tyId v
      | other => throw s!"{fnName}: 'payload' constant of unexpected type {repr other}"
    else if let some someJ := optField j "some" then
      match ty with
      | .optional p =>
        let v ← parseVal fnName types someJ
        checkConstType fnName types p v
        return .optSome tyId v
      | other => throw s!"{fnName}: 'some' constant of unexpected type {repr other}"
    else if (← trueMarker j "null") then
      match ty with
      | .optional .. => return .optNull tyId
      | other => throw s!"{fnName}: 'null' constant of unexpected type {repr other}"
    else if let some enumJ := optField j "enum" then
      match ty with
      | .enum name tag exhaustive fields =>
        let n ← parseIntLit fnName (← enumJ.getStr?)
        let some (.int signed bits) := types[tag]?
          | throw s!"{fnName}: enum '{name}' has a non-integer tag type"
        unless integerFits signed bits n do
          throw s!"{fnName}: enum constant '{name}' does not fit its tag type"
        if exhaustive && !fields.any (·.2 == n) then
          throw s!"{fnName}: enum constant '{name}' has no field with tag {n}"
        return .enumTag tyId n
      | other => throw s!"{fnName}: 'enum' constant of unexpected type {repr other}"
    else if let some uvalJ := optField j "uval" then
      match ty with
      | .union _ _ _ fields =>
        -- The active field is the tag enum constant's position among the union fields; the
        -- tag enum lists its names in the same order (`docs/air-json.md`). An `extern` or
        -- `packed` union constant has a `utag` too, unless the compiler made it from bytes.
        let some tagJ := optField j "utag"
          | match ty with
            | .union _ "packed" none _ =>
              -- A `packed` union constant made from bits (`@bitCast`): its backing integer,
              -- `uval` of the integer type (`Emit.lean` writes `Zig.Packed.ofBits`).
              let n ← parseIntLit fnName (← (← uvalJ.getObjVal? "val").getStr?)
              let some w := packedWidth types tyId
                | throw s!"{fnName}: packed union constant of type {tyId} has no bit width"
              unless integerFits false w n do
                throw s!"{fnName}: packed union constant does not fit type {tyId}"
              return .int tyId n
            | _ => throw s!"{fnName}: union constant without 'utag' (an `extern` union \
                constant without an active field is outside the subset)"
        let .enumTag tagTy v ← parseVal fnName types tagJ
          | throw s!"{fnName}: union constant: 'utag' is not an enum constant"
        let some (.enum _ _ _ tagFields) := types[tagTy]?
          | throw s!"{fnName}: union constant: bad tag type {tagTy}"
        let some fname := (tagFields.find? (·.2 == v)).map (·.1)
          | throw s!"{fnName}: union constant: no tag field with value {v}"
        let some idx := fields.findIdx? (·.1 == fname)
          | throw s!"{fnName}: union constant: no field {fname}"
        if let .union _ _ (some tag) _ := ty then
          checkConstType fnName types tag (.enumTag tagTy v)
        if uninhabitedTy types fields[idx]!.2 then
          throw s!"{fnName}: union constant with the noreturn variant '{fname}' active (the \
            variant has no values)"
        let payload ← parseVal fnName types uvalJ
        checkConstType fnName types fields[idx]!.2 payload
        return .unionVal tyId idx payload
      | other => throw s!"{fnName}: 'uval' constant of unexpected type {repr other}"
    else if let some elemsJ := optField j "elems" then
      let elemsJ ← elemsJ.getArr?
      -- `Io.Group` is a model handle (`Ty.ioGroup`): its only constant is `Io.Group.init`
      -- (`.{ .token = .init(null), .state = 0 }`), which the model's value stands for.
      if ty == .ioGroup then
        unless ioGroupInit elemsJ do
          throw s!"{fnName}: a constant of `std.Io.Group` other than `Io.Group.init` is outside \
            the subset (the group's fields are the model's, docs/std-models.md §Opaque std handles)"
        return .agg tyId #[]
      let (count, fields) ← match ty with
        | .array n _ sentinel => pure (n + (if sentinel then 1 else 0), #[])
        | .vector n _ => pure (n, #[])
        | .struct _ _ fs => pure (fs.size, fs.map (·.2))
        | .tuple fs => pure (fs.size, fs)
        -- The hand-written allocator model has no value for the fields of a constant.
        | .allocator => throw s!"{fnName}: a constant `std.mem.Allocator` has no value in the \
            hand-written allocator model; use --allocator-model translated (docs/allocator-model.md)"
        | .io => throw s!"{fnName}: a constant `std.Io` has no value in the hand-written Io model; \
            use --io-model translated (docs/interfaces.md §std.Io)"
        | _ => throw s!"{fnName}: 'elems' constant of unexpected type {repr ty}"
      unless elemsJ.size == count do
        throw s!"{fnName}: aggregate has {elemsJ.size} elements, expected {count}"
      -- An `undefined` item of a zero-bit type is that type's one value (`zeroBitVal?`), not
      -- an undefined part of the constant.
      let elems ← elemsJ.mapM fun ej => do
        match ← parseVal fnName types ej with
        | .undef t => pure ((zeroBitVal? types t).getD (.undef t))
        | v => pure v
      for (v, k) in elems.zipIdx do
        let t := match ty with | .array _ c _ | .vector _ c => c | _ => fields[k]!
        checkConstType fnName types t v
      return .agg tyId elems
    else if let some ptrJ := optField j "ptr" then
      unless (match ty with | .ptr "one" .. | .ptr "many" .. | .ptr "c" .. => true | _ => false) do
        throw s!"{fnName}: 'ptr' constant of unexpected type {repr ty}"
      if let some nullJ := optField ptrJ "null" then
        unless (← nullJ.getBool?) do throw s!"{fnName}: pointer null marker must be true"
        if (optField ptrJ "global").isSome || (optField ptrJ "unsupported").isSome then
          throw s!"{fnName}: ambiguous null pointer constant"
        unless (← (← ptrJ.getObjVal? "off").getNat?) == 0 do
          throw s!"{fnName}: null pointer constant has a nonzero offset"
        return .ptrNull tyId
      if let some k := optField ptrJ "unsupported" then
        let kind ← k.getStr?
        -- An integer address (`@ptrFromInt` at comptime): `off` is the address. `Check.lean`
        -- rejects it exactly as `ptrOther` outside `--allocator-model translated`.
        if kind == "int" then
          if let some offJ := optField ptrJ "off" then
            if let .ok addr := offJ.getNat? then return .ptrInt tyId addr
        return .ptrOther tyId kind
      return .ptrConst tyId (← (← ptrJ.getObjVal? "global").getNat?) (← (← ptrJ.getObjVal? "off").getNat?)
    else if let some pJ := optField j "slice_ptr" then
      let .ptr "slice" _ child := ty
        | throw s!"{fnName}: 'slice_ptr' constant of unexpected type {repr ty}"
      let p ← parseVal fnName types pJ
      let n ← parseVal fnName types (← j.getObjVal? "slice_len")
      unless (match p.constTy?.bind (types[·]?) with
        | some (.ptr "many" _ c) => types[c]? == types[child]?
        | _ => false) do throw s!"{fnName}: slice constant has an incompatible pointer"
      -- The profile's exact `usize` width is checked with the normalized layouts (`Check.lean`).
      unless (match n.constTy?.bind (types[·]?) with
        | some (.int false 64) | some (.int false 32) => true | _ => false) do
        throw s!"{fnName}: slice constant length is not a 32- or 64-bit unsigned integer"
      return .sliceConst tyId p n
    else if let some fbitsJ := optField j "fbits" then
      let s ← fbitsJ.getStr?
      match ty with
      | .float n => return .float tyId (← parseHexNat fnName n s)
      | other => throw s!"{fnName}: 'fbits' constant of unexpected type {repr other}"
    else
      let s ← (← j.getObjVal? "val").getStr?
      match ty with
      | .struct _ "packed" fields =>
        -- A packed struct constant is its backing integer (`Emit.lean` writes
        -- `Zig.Packed.ofBits`), as `.{ .f = v, … }` or as the integer itself.
        if s.startsWith ".{" then return .int tyId (← parsePackedLit fnName types fields s)
        let n ← parseIntLit fnName s
        let some w := packedWidth types tyId
          | throw s!"{fnName}: packed constant of type {tyId} has no bit width"
        unless integerFits false w n do
          throw s!"{fnName}: packed integer constant does not fit type {tyId}"
        return .int tyId n
      | .union _ "packed" none _ =>
        -- Its backing integer (`Emit.lean` writes `Zig.Packed.ofBits`), as Zig 0.16+ prints it.
        let some w := packedWidth types tyId
          | throw s!"{fnName}: packed union constant of type {tyId} has no bit width"
        return .int tyId (← parsePackedUnionLit fnName w s)
      | _ => parseLeafVal fnName tyId ty s

/-- The `sentinel_value` of type entry `id` (`docs/air-json.md`) into its layout
(`Layout.sentinelValue`): on an array with a sentinel only, a constant of the item type of a
form the exporter writes there (an integer, float, `bool`, enum, error or `null`), kept without
its type id (`SentinelItem`). -/
def parseSentinelValue (fnName : String) (types : Array Ty) (id : TyId) (j : Json) (l : Layout) :
    Except String Layout := do
  let some sj := optField j "sentinel_value" | return l
  let some (.array _ item true) := types[id]?
    | throw s!"{fnName}: type {id}: 'sentinel_value' on a type other than an array with a sentinel"
  let v ← parseVal fnName types sj
  let some s := SentinelItem.ofVal? v
    | throw s!"{fnName}: type {id}: 'sentinel_value' must be an integer, float, bool, enum, error \
        or null constant"
  checkConstType fnName types item v
  return { l with sentinelValue := some s }

/-- One lane of a shuffle mask: `{"a": i}`, `{"b": i}`, `{"u": true}`, or `{"v": Ref}`
(`docs/air-json.md`). -/
def parseMaskLane (fnName : String) (types : Array Ty) (j : Json) : Except String ShuffleLane := do
  unless (["a", "b", "u", "v"].filter fun k => (j.getObjVal? k).toOption.isSome).length == 1 do
    throw s!"{fnName}: a shuffle lane must have exactly one value form"
  if let some aJ := optField j "a" then return .a (← aJ.getNat?)
  else if let some bJ := optField j "b" then return .b (← bJ.getNat?)
  else if (← trueMarker j "u") then return .undef
  else if let some vJ := optField j "v" then return .value (← parseVal fnName types vJ)
  else throw s!"{fnName}: bad shuffle mask lane"

/-- One `outputs`/`inputs` entry of an `assembly` instruction. -/
def parseAsmOperand (fnName : String) (types : Array Ty) (j : Json) : Except String RawAsmOperand := do
  let constraint ← (← j.getObjVal? "constraint").getStr?
  let name ← (← j.getObjVal? "name").getStr?
  let ref ← match optField j "ref" with
    | some rj => some <$> parseVal fnName types rj
    | none => pure none
  return { constraint, name, ref }

/-- `assembly`'s asm-specific fields, given the instruction already carries `source`
(`docs/air-json.md`). -/
def parseAsm (fnName : String) (types : Array Ty) (j : Json) : Except String RawAsm := do
  let source ← (← j.getObjVal? "source").getStr?
  let isVolatile ← boolField j "volatile"
  let clobbersJ ← (← j.getObjVal? "clobbers").getArr?
  let clobbers ← clobbersJ.mapM Json.getStr?
  let outputsJ ← (← j.getObjVal? "outputs").getArr?
  let outputs ← outputsJ.mapM (parseAsmOperand fnName types)
  let inputsJ ← (← j.getObjVal? "inputs").getArr?
  let inputs ← inputsJ.mapM (parseAsmOperand fnName types)
  return { source, isVolatile, clobbers, outputs, inputs }

/-- Provenance fields are read leniently: a missing or malformed `src`/`column` yields no
source span, never a translation error or a guessed location. -/
def parseSrc? (j : Json) : Option RawSrc := do
  let s ← optField j "src"
  let file ← (s.getObjValAs? String "file").toOption
  let module ← (s.getObjValAs? String "module").toOption
  let declLine ← (s.getObjValAs? Nat "decl_line").toOption
  guard (declLine ≥ 1 && !file.isEmpty && file.length ≤ 4096 && !module.isEmpty && module.length ≤ 1024)
  pure { file, module, declLine }

/-- `err_trace` (a type id) or `err_trace_unresolved` of a function or call (§Error return
trace). -/
def errTraceField (j : Json) : Except String (Option (Option TyId)) := do
  if let some t := optField j "err_trace" then return some (some (← t.getNat?))
  if (← trueMarker j "err_trace_unresolved") then return some none
  return none

mutual

partial def parseInst (fnName : String) (types : Array Ty) (j : Json) : Except String RawInst := do
  let id ← (← j.getObjVal? "id").getNat?
  let tag ← (← j.getObjVal? "tag").getStr?
  let ty ← match optField j "ty" with
    | some tyJ => some <$> tyJ.getNat?
    | none => pure none
  let args ← match optField j "args" with
    | some (.arr a) => a.mapM (parseVal fnName types)
    | some _ => throw s!"{fnName}: inst {id}: 'args' must be an array"
    | none => pure #[]
  let body ← match optField j "body" with
    | some (.arr a) => a.mapM (parseInst fnName types)
    | some _ => throw s!"{fnName}: inst {id}: 'body' must be an array"
    | none => pure #[]
  let thenBody ← match optField j "then" with
    | some (.arr a) => a.mapM (parseInst fnName types)
    | some _ => throw s!"{fnName}: inst {id}: 'then' must be an array"
    | none => pure #[]
  let elseBody ← match optField j "else" with
    | some (.arr a) => a.mapM (parseInst fnName types)
    | some _ => throw s!"{fnName}: inst {id}: 'else' must be an array"
    | none => pure #[]
  let cases ← match optField j "cases" with
    | some (.arr a) => a.mapM (parseCase fnName types)
    | some _ => throw s!"{fnName}: inst {id}: 'cases' must be an array"
    | none => pure #[]
  let target ← match optField j "target" with
    | some tj => some <$> tj.getNat?
    | none => pure none
  let param ← match optField j "param" with
    | some pj => some <$> pj.getNat?
    | none => pure none
  let callee ← match optField j "callee" with
    | some cj => some <$> parseVal fnName types cj
    | none => pure none
  let index ← match optField j "index" with
    | some ij => some <$> ij.getNat?
    | none => pure none
  let name ← match optField j "name" with
    | some nj => some <$> nj.getStr?
    | none => pure none
  let line ← match optField j "line" with
    | some lj => some <$> lj.getNat?
    | none => pure none
  let order ← match optField j "order" with
    | some oj => some <$> oj.getStr?
    | none => pure none
  let rmwOp ← match optField j "op" with
    | some oj => some <$> oj.getStr?
    | none => pure none
  let successOrder ← match optField j "success_order" with
    | some oj => some <$> oj.getStr?
    | none => pure none
  let failureOrder ← match optField j "failure_order" with
    | some oj => some <$> oj.getStr?
    | none => pure none
  let op ← match optField j "op" with
    | some oj => some <$> oj.getStr?
    | none => pure none
  let mask ← match optField j "mask" with
    | some (.arr a) => a.mapM (parseMaskLane fnName types)
    | some _ => throw s!"{fnName}: inst {id}: 'mask' must be an array"
    | none => pure #[]
  let asm ← match optField j "source" with
    | some _ => some <$> parseAsm fnName types j
    | none => pure none
  let global ← match optField j "global" with
    | some gj => some <$> gj.getNat?
    | none => pure none
  let unsupported ← boolField j "unsupported"
  let errTrace ← errTraceField j
  let ptrTy ← match optField j "ptr_ty" with
    | some pj => some <$> pj.getNat?
    | none => pure none
  let column := (optField j "column").bind (·.getNat?.toOption) |>.filter (· ≥ 1)
  return { id, tag, ty, args, body, thenBody, elseBody, cases, target, param, callee, index, name,
           line, column, src := parseSrc? j, order, rmwOp, successOrder, failureOrder, op, mask,
           asm, global, errTrace, ptrTy, unsupported }

partial def parseCase (fnName : String) (types : Array Ty) (j : Json) : Except String RawCase := do
  let itemsJ ← (← j.getObjVal? "items").getArr?
  let items ← itemsJ.mapM (parseVal fnName types)
  let rangesJ ← (← j.getObjVal? "ranges").getArr?
  let ranges ← rangesJ.mapM fun rj => do
    let pair ← rj.getArr?
    let #[a, b] := pair | throw s!"{fnName}: switch range needs 2 elements"
    return (← parseVal fnName types a, ← parseVal fnName types b)
  let bodyJ ← (← j.getObjVal? "body").getArr?
  let body ← bodyJ.mapM (parseInst fnName types)
  return { items, ranges, body }

end

/-- One entry of the `globals` table (`docs/air-json.md`). -/
def parseGlobal (fnName : String) (types : Array Ty) (j : Json) : Except String Global := do
  let bool := boolField j
  let name ← match optField j "name" with
    | some n => some <$> n.getStr?
    | none => pure none
  let ty ← (← j.getObjVal? "ty").getNat?
  let init ← match optField j "init" with
    | some v =>
      let v ← parseVal fnName types v
      checkConstType fnName types ty v
      pure (some v)
    | none => pure none
  return { name, ty, isConst := ← bool "const",
           threadlocal := ← bool "threadlocal", isExtern := ← bool "extern", init }

/-- `--allocator-model translated` translates `ret_addr` (`Op.retAddr`): drop the exporter's
`unsupported` marker on that one tag, recursively. Every other marker stays. -/
partial def admitRetAddr (body : Array RawInst) : Array RawInst :=
  body.map fun i =>
    { i with
      unsupported := i.unsupported && i.tag != "ret_addr"
      body := admitRetAddr i.body, thenBody := admitRetAddr i.thenBody,
      elseBody := admitRetAddr i.elseBody,
      cases := i.cases.map fun c => { c with body := admitRetAddr c.body } }

/-- The identity fields every later decode step needs. -/
def parseHeader (j : Json) : Except String (String × Nat × String) := do
  let name ← (← j.getObjVal? "name").getStr?
  let schema ← (← j.getObjVal? "schema").getNat?
  let zigVersion ← (← j.getObjVal? "zig_version").getStr?
  return (name, schema, zigVersion)

/-- One entry of the `projections` table. -/
def parseProjection (j : Json) : Except String ConstProjection := do
  let path ← (← j.getObjValAs? (Array Json) "path").mapM fun s => do
    let field ← match optField s "field" with
      | some k => some <$> k.getNat?
      | none => pure none
    return { off := ← s.getObjValAs? Nat "off", ty := ← s.getObjValAs? Nat "ty", field : ProjectionStep }
  return { global := ← j.getObjValAs? Nat "global", off := ← j.getObjValAs? Nat "off", path,
           tail := ← j.getObjValAs? Nat "tail" }

/-- The `fn_types` table over the type table `types`: one entry per function type, by ascending ID. -/
def parseFnTypes (types : Array Ty) (j : Json) : Except String (Array FnSig) := do
  let typeId (what : String) (k : Json) : Except String (Option TyId) := do
    if k.isNull then return none
    let t ← k.getNat?
    unless t < types.size do throw s!"fn_types: {what}: unknown type id {t}"
    return some t
  let mut sigs : Array FnSig := #[]
  for e in ← j.getArr? do
    let ty ← e.getObjValAs? Nat "ty"
    unless types[ty]? matches some (.other _) do throw s!"fn_types: type {ty} is no function type"
    if sigs.back?.any (ty ≤ ·.ty) then throw s!"fn_types: type {ty} is not in ascending order"
    let cc ← e.getObjValAs? String "cc"
    let (params, ret) ← if cc == "auto" then pure (#[], none) else do
      let params ← (← e.getObjValAs? (Array Json) "params").mapM fun p => do
        return { ty := ← typeId s!"a parameter of type {ty}" (← p.getObjVal? "ty"),
                 isNoalias := ← p.getObjValAs? Bool "noalias",
                 isComptime := ← p.getObjValAs? Bool "comptime" : FnSigParam }
      pure (params, ← typeId s!"the result of type {ty}" (← e.getObjVal? "ret"))
    let sig : FnSig :=
      { ty, cc, isC := ← e.getObjValAs? Bool "c", varargs := ← e.getObjValAs? Bool "varargs",
        params, ret }
    -- The conventions of every target that no C convention is.
    if sig.isC && ["auto", "async", "naked", "inline"].contains sig.cc then
      throw s!"fn_types: type {ty} has the calling convention '{sig.cc}' and is marked as C's"
    sigs := sigs.push sig
  return sigs

/-- The global and offset of every pointer constant of the file at a nonzero offset. -/
partial def offsetPtrs (j : Json) (acc : Array (Nat × Nat) := #[]) : Array (Nat × Nat) :=
  match j with
  | .arr vs => vs.foldl (fun acc v => offsetPtrs v acc) acc
  | .obj fields =>
    let acc := match (j.getObjVal? "ptr").toOption with
      | some p => match p.getObjValAs? Nat "global", p.getObjValAs? Nat "off" with
        | .ok g, .ok off => if off == 0 || acc.contains (g, off) then acc else acc.push (g, off)
        | _, _ => acc
      | none => acc
    fields.foldl (fun acc _ v => offsetPtrs v acc) acc
  | _ => acc

/-- Decode everything but the profile, given an already validated (or, for diagnostics, a
placeholder) profile. -/
def parseFuncWith (j : Json) (profile : BuildProfile) (allocatorModel : AllocatorModel := .std)
    (ioModel : IoModel := .std) : Except String RawFunc := do
  let (name, schema, zigVersion) ← parseHeader j
  -- Deny by default: every key of a current-schema file is in the schema table.
  if schema ≥ 12 then Schema.validate j |>.mapError fun e => s!"{name}: {e}"
  let j ← (ComptimeFields.erase j).mapError fun e => s!"{name}: {e}"
  let typesJ ← (← j.getObjVal? "types").getArr?
  let types ← typesJ.mapM (parseTy · allocatorModel ioModel)
  let version? := ZigVersion.ofString? zigVersion
  -- Zig 0.17.0 removed the `i0` type; one in a 0.17.1 file is a malformed export.
  if let some v := version? then
    if !v.hasI0 && types.any (· matches .int true 0) then
      throw s!"{name}: type i0 does not exist in Zig {v}"
  validateTypeGraph name types
  let layouts ← typesJ.mapM parseLayout
  let layouts ← (typesJ.zip layouts).zipIdx.mapM fun ((tj, l), id) =>
    parseSentinelValue name types id tj l
  let paramsJ ← (← j.getObjVal? "params").getArr?
  let params ← paramsJ.mapM Json.getNat?
  let noalias ← match optField j "noalias" with
    | some n => (← n.getArr?).mapM Json.getNat?
    | none => pure #[]
  for (p, k) in noalias.zipIdx do
    unless p < params.size && (k == 0 || noalias[k - 1]! < p) do
      throw s!"{name}: noalias: {p} is not a parameter index in increasing order"
  let ret ← (← j.getObjVal? "ret").getNat?
  let bodyJ ← (← j.getObjVal? "body").getArr?
  let body ← bodyJ.mapM (parseInst name types)
  let body := if allocatorModel == .translated then admitRetAddr body else body
  let globalsJ ← match optField j "globals" with
    | some g => g.getArr?
    | none => pure #[]
  let globals ← globalsJ.mapM (parseGlobal name types)
  let typeId (k : String) (tj : Json) : Except String TyId := do
    let t ← tj.getNat?
    unless t < types.size do throw s!"{name}: {k}: unknown type id {t}"
    pure t
  let externsJ ← match optField j "externs" with
    | some e => e.getArr?
    | none => pure #[]
  let externs ← externsJ.mapM fun ej => do
    let symbol ← (← ej.getObjVal? "name").getStr?
    let library ← match optField ej "library" with
      | some l => some <$> l.getStr?
      | none => pure none
    let params ← (← (← ej.getObjVal? "params").getArr?).mapM (typeId s!"extern '{symbol}'")
    return { name := symbol, library, cc := ← (← ej.getObjVal? "cc").getStr?, params,
             ret := ← typeId s!"extern '{symbol}'" (← ej.getObjVal? "ret"),
             varargs := ← (← ej.getObjVal? "varargs").getBool? : ExternDecl }
  for (e, k) in externs.zipIdx do
    if (externs.extract 0 k).any (·.name == e.name) then
      throw s!"{name}: extern '{e.name}' is declared twice in 'externs'"
  let exportDecl ← match optField j "export" with
    | some ej => pure (some { name := ← (← ej.getObjVal? "name").getStr?,
                              cc := ← (← ej.getObjVal? "cc").getStr? : ExportDecl })
    | none => pure none
  let uncheckedIb ← match optField j "unchecked_ib" with
    | some u => (← u.getArr?).mapM Json.getStr?
    | none => pure #[]
  let projections ← match optField j "projections" with
    | some p => (← p.getArr?).mapM parseProjection
    | none => pure #[]
  let fnTypes ← match optField j "fn_types" with
    | some t => (parseFnTypes types t).mapError (s!"{name}: {·}")
    | none => pure #[]
  -- A legacy export has no table: its offsets are the exporter's word.
  if schema ≥ 12 then
    let listed := projections.map fun p => (p.global, p.off)
    if let some (g, off) := (offsetPtrs j).find? (!listed.contains ·) then
      throw s!"{name}: the pointer constant at offset {off} of global {g} has no `projections` \
        entry, so nothing checks its offset; re-export with a compiler built from zig-patch"
  return {
    schema
    version?
    profile
    name
    params
    ret
    body
    types
    layouts
    globals
    src := parseSrc? j
    externs
    exportDecl
    errTrace := ← errTraceField j
    noalias
    uncheckedIb
    projections
    fnTypes
    allocatorModel
    ioModel
  }

def parseFunc (j : Json) (allocatorModel : AllocatorModel := .std) (ioModel : IoModel := .std) :
    Except String RawFunc := do
  let (name, schema, zigVersion) ← parseHeader j
  let profile ← (BuildProfile.parse j schema zigVersion).mapError fun e => s!"{name}: {e}"
  parseFuncWith j profile allocatorModel ioModel

/-- The file with every identity replaced by its module-qualified key, and its identity
records (`Identity.rewrite`). -/
def identify (j : Json) : Except String (Json × Array Identity.Record) :=
  (Identity.rewrite j).mapError fun e =>
    s!"{(j.getObjValAs? String "name").toOption.getD "AIR file"}: {e}"

/-- `parseFunc` after every identity becomes its module-qualified key (`Identity.rewrite`). -/
def parseIdentifiedFunc (j : Json) (allocatorModel : AllocatorModel := .std)
    (ioModel : IoModel := .std) : Except String RawFunc := do
  let (j, identities) ← identify j
  return { ← parseFunc j allocatorModel ioModel with identities }

/-- Parse one `<fqn>.json` file's contents (`docs/air-json.md`). -/
def parseFile (contents : String) (allocatorModel : AllocatorModel := .std)
    (ioModel : IoModel := .std) : Except String RawFunc := do
  parseIdentifiedFunc (← StrictJson.parse contents) allocatorModel ioModel

/-- The file of the compilation's error numbering beside the AIR files (`docs/air-json.md`
§Error table, L10). -/
def errorTableFileName : String := "error-table.air2lean"

/-- The compilation's error numbering: code `i + 1` is `names[i]`. -/
structure ErrorTableFile where
  zigVersion : String
  errorSetBits : Nat
  names : Array String

/-- Parse `error-table.air2lean`: schema 12, the Zig version, the error width and the names in
code order, each once. -/
def parseErrorTable (contents : String) : Except String ErrorTableFile := do
  let j ← StrictJson.parse contents
  let schema ← j.getObjValAs? Nat "schema"
  unless schema == 12 do throw s!"error table: schema {schema}, expected 12"
  let names ← j.getObjValAs? (Array String) "names"
  let unique := names.foldl (fun (seen : Std.HashSet String) n => seen.insert n) {}
  unless unique.size == names.size do throw "error table: an error name occurs twice"
  return { zigVersion := ← j.getObjValAs? String "zig_version",
           errorSetBits := ← j.getObjValAs? Nat "error_set_bits", names }

/-- The file of the compilation's export records beside the AIR files (`docs/air-json.md`
§Export table). -/
def exportTableFileName : String := "export-table.air2lean"

/-- The linker symbols the compilation defines. -/
structure ExportTableFile where
  zigVersion : String
  records : Array ExportRecord

/-- Parse `export-table.air2lean`: schema 12, the Zig version and one record per export. A
linkage other than `strong` or `weak` is rejected, never read as one of them. -/
def parseExportTable (contents : String) : Except String ExportTableFile := do
  let j ← StrictJson.parse contents
  let schema ← j.getObjValAs? Nat "schema"
  unless schema == 12 do throw s!"export table: schema {schema}, expected 12"
  let records ← (← j.getObjValAs? (Array Json) "exports").mapM fun r => do
    let name ← r.getObjValAs? String "name"
    if name.isEmpty then throw "export table: an export without a symbol name"
    let weak ← match ← r.getObjValAs? String "linkage" with
      | "strong" => pure false
      | "weak" => pure true
      | other => throw s!"export table: symbol '{name}' has the unknown linkage '{other}'"
    let _ ← r.getObjValAs? String "visibility"
    let function ← match ← r.getObjVal? "function" with
      | .null => pure none
      | f => do
        let module ← f.getObjValAs? String "module"
        if module.isEmpty then throw s!"export table: symbol '{name}': 'module' must not be empty"
        pure (some (Identity.key (some module) (← f.getObjValAs? String "name"),
                    ← f.getObjValAs? String "cc"))
    pure ({ name, weak, function } : ExportRecord)
  return { zigVersion := ← j.getObjValAs? String "zig_version", records }

end Air2Lean.Raw
