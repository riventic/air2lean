import Std.Data.HashSet
import Air2Lean.Check
import Air2Lean.Air.FloatRoutes
import Air2Lean.Names
import Air2Lean.Program
import Air2Lean.ProofApi
import Air2Lean.Device

/-!
# Emitter

`emit : Array Func → String → String → String` turns a list of already-checked functions into
one Lean source file: `import ZigLean`, one `namespace <ns>`, struct types once (deduplicated
by Zig name), `mem0` and the `@tagName`/`@errorName` defs if a function uses memory (§Globals),
then per function a generated `<Fn>Locals` structure (one field per `alloc`), a
generated `<Fn>Exit` inductive (`ret` / `br<targetId>` / `rep<targetId>`, one constructor per
distinct branch target reachable in the function), and the function itself as a
`Zig.M <Fn>Locals <Fn>Exit` do-block wrapped by a top-level `def` that unwraps `.ret`.

Assumes its input already passed `Check.lean`: it does not re-validate the subset. An arm that
`Check.lean` makes unreachable writes `placeholder`, never a term with a value: a `panic!` or a
`default` is a successful no-op in the logic (`docs/architecture-audit/memory-model.md`, MM-6).
`emitWithNamesChecked` (the CLI's entry point) rejects any output that contains one, and the
placeholder does not elaborate either. An exit other than `.ret` leaving a function's outermost
body is `throw .panic`.
-/

namespace Air2Lean

/-- The identifier of an emitter placeholder. It is bound nowhere, so generated Lean that still
contains one does not elaborate; `emitWithNamesChecked` rejects it before writing. -/
def placeholderMarker : String := "air2lean_emitter_placeholder"

/-- The term an emitter arm writes for input that `Check.lean` should have rejected (MM-6). -/
def placeholder (what : String) : String := s!"({placeholderMarker} {what.quote})"

/-- The literal `#v[items]` of a `Vector`. Its length proof unfolds the item list one level
per item, past Lean's default `maxRecDepth` (512) at a few hundred items (a `@Vector(300, bool)`
or `[300]u8` constant), so a literal of more than 64 items raises the limit for this term
only, in proportion to its length. -/
def vectorLit (items : Array String) : String :=
  let lit := s!"#v[{", ".intercalate items.toList}]"
  if items.size ≤ 64 then lit else s!"(set_option maxRecDepth {512 + 8 * items.size} in {lit})"

/-- The term of a tuple value: the right-nested tuple of its fields (`emitTy`), `()` for none,
ascribed the type `ty` when given (a constant, whose numeric fields need it). -/
def tupleLit (items : Array String) (ty : Option String := none) : String :=
  if items.isEmpty then "()"
  else
    let lit := s!"({", ".intercalate items.toList})"
    match ty with
    | some t => s!"({lit} : {t})"
    | none => lit

/-- The locals structure of the function declared as `leanName` (`«at»` gives `atLocals`). -/
def localsStructName (leanName : String) : String :=
  mangleField s!"{plainName leanName}Locals"

/-- Preserve the preferred spelling unless it is already occupied. -/
def freshName (raw : String) (used : Array String) : String := Id.run do
  let base := mangleField raw
  if !used.contains base then return base
  let mut k := 1
  while used.contains (mangleField (suffixed raw k)) do k := k + 1
  return mangleField (suffixed raw k)

def mangleName (prefix_ : String) (raw : String) : String :=
  let stripped : String :=
    if prefix_.length > 0 && raw.startsWith prefix_ then (raw.drop prefix_.length).toString
    else raw
  -- A generic instance has its arguments in the name: `array_list.Aligned(u32,null)` gives
  -- `array_list_Aligned_u32_null`.
  let underscored := String.ofList (stripped.toList.filterMap fun c =>
    if c.isAlphanum || c == '_' then some c else if c == ')' then none else some '_')
  mangleField underscored

/-- Names Lean itself generates below a structure or inductive. -/
def typeCoreNames : Array String :=
  #["rec", "recOn", "casesOn", "below", "brecOn", "binductionOn", "noConfusion",
    "noConfusionType", "ctorIdx", "ctorElim", "ctorElimType", "sparseCasesOn"]

/-- Unqualified runtime names in the emitted source must not be shadowed by program defs. -/
def runtimeNames : Array String :=
  #["BitVec", "Bool", "Unit", "Vector", "Array", "Option", "Except", "StateT", "Int",
    "Nat", "String", "List", "Prod", "Repr", "Inhabited", "DecidableEq",
    "Zig", "default", "pure", "get", "modify", "discard", "id", "dispatchValue", "dispatchExit"]

def memberNames (ty : Ty) (reserved : Array String := #[]) : Array (String × String) := Id.run do
  let fields : Array String := match ty with
    | .struct _ _ fs | .union _ _ _ fs => fs.map (fun (p : String × TyId) => p.1)
    | .enum _ _ _ fs => fs.map (fun (p : String × Int) => p.1)
    | _ => #[]
  let mut used := typeCoreNames ++ runtimeNames ++ reserved
  if let .struct .. := ty then used := used.push "mk"
  let mut out := #[]
  for raw in fields do
    let name := freshName raw used
    used := used.push name
    out := out.push (raw, name)
  return out

/-- Capture the collision table once for every member emitted in the same type scope. -/
def memberLookup (ty : Ty) (reserved : Array String := #[]) : String → String :=
  let names := memberNames ty reserved
  fun raw => (names.find? (·.1 == raw)).map (·.2) |>.getD (mangleField raw)

def memberName (ty : Ty) (raw : String) (reserved : Array String := #[]) : String := memberLookup ty reserved raw

/-- Generated helpers share their type's namespace with source members. Allocate them after
those members, so a constructor named `toBits` or `get_a` keeps its source spelling. -/
def helperNames (ty : Ty) (reserved : Array String := #[]) : Array (String × String) := Id.run do
  let stems := match ty with
    | .enum _ _ exhaustive _ =>
      (if exhaustive then #[] else #["bits", "mk"]) ++ #["toBits", "ofInt?", "isNamed", "tagName", "tags"]
    | .union _ _ tag fs =>
      -- An `extern` or `packed` union writes a field whole (`set_f`), never reading it.
      (if tag.isSome then #["tag"] else #[]) ++ (fs.flatMap fun (p : String × TyId) =>
        if tag.isSome then #[s!"get_{p.1}", s!"modify_{p.1}", s!"setTag_{p.1}"]
        else #[s!"get_{p.1}", s!"set_{p.1}"]) ++
      -- A retagged payload (MM-13): its constructor and the writes that define it.
      (if tag.isSome && fs.size > 1 then fs.flatMap fun (p : String × TyId) =>
        #[s!"undef_{p.1}", s!"set_{p.1}", s!"setField_{p.1}"] else #[]) ++
      -- Its storage dictionary's arms (`Zig.Enc.Arms`, `emitEnc`).
      (if tag.isSome then #["encArms"] else #[])
    | _ => #[]
  let mut used := typeCoreNames ++ runtimeNames ++ reserved ++ (memberNames ty reserved).map (·.2)
  let mut out := #[]
  for stem in stems do
    let name := freshName stem used
    used := used.push name
    out := out.push (stem, name)
  return out

def helperLookup (ty : Ty) (reserved : Array String := #[]) : String → String :=
  let names := helperNames ty reserved
  fun raw => (names.find? (·.1 == raw)).map (·.2) |>.getD (mangleField raw)

def helperName (ty : Ty) (raw : String) (reserved : Array String := #[]) : String := helperLookup ty reserved raw

/-- Field `idx` of the tagged union `uty` gets an undefined payload when a retag activates it
(MM-13): the union has another field that can be active, and the payload has bits (not `void`,
not `noreturn`, not a struct without fields). `idx` is the AIR field index (`noreturn` fields
included). `some (some names)`: the payload is a struct with the Lean member `names`; it
becomes defined once each of them is written. `some none`: only a whole-payload write defines
it. -/
def unionFreshPayload (types : Array Ty) (uty : Ty) (idx : Nat) (reserved : Array String := #[]) :
    Option (Option (Array String)) :=
  match uty with
  | .union _ _ (some _) fields =>
    if (inhabitedFields types fields).size ≤ 1 then none else do
    let (_, id) ← fields[idx]?
    match types[id]? with
    | some .void | some .noreturn | none => none
    | some t@(.struct _ _ sfs) =>
      if sfs.isEmpty then none else some (some (sfs.map (memberName t ·.1 reserved)))
    | some _ => some none
  | _ => none

/-! ## Types (`docs/generated-code.md` §Types) -/

/-- The `Zig.FN` format term for an `n`-bit float type (`ZigLean/Float/Format.lean`). `n` is
always one of `16 32 64 80 128` (`Check.lean`). -/
def floatFmtName (n : Nat) : String :=
  match n with
  | 16 => "Zig.F16" | 32 => "Zig.F32" | 64 => "Zig.F64" | 80 => "Zig.F80" | 128 => "Zig.F128"
  | _ => s!"Zig.Float .f{n}" -- unreachable: Check.lean restricts `n`

/-- The `FloatFmt` term of an `n`-bit float type. -/
def floatFmtCtor (n : Nat) : String := s!".f{n}"

/-- The Lean type of a slice for a profile with `ptrBits`-bit pointers. -/
def sliceTyName (ptrBits : Nat) : String :=
  if ptrBits == 64 then "Zig.Slice" else s!"Zig.Slice{ptrBits}"

/-- `TyId → Lean type` as source text. `structNames` maps the Zig name of a struct, enum or
union to its Lean name. `pureSlice`: `ty` is the type of a value of a pure function, where a
`[]const T` is an `Array` (`docs/generated-code.md` §Memory); everywhere else a slice is a
`Zig.Slice`, or `Zig.Slice32` for a 32-bit profile (`ptrBits`, `ZigLean/Mem/Width.lean`). -/
partial def emitTy (structNames : Array (String × String)) (types : Array Ty) (ty : Ty)
    (pureSlice : Bool := false) (ptrBits : Nat := 64) : String :=
  let emitTy (structNames : Array (String × String)) (types : Array Ty) (ty : Ty) :=
    emitTy structNames types ty (ptrBits := ptrBits)
  let slice := sliceTyName ptrBits
  match ty with
  | .int _ bits => s!"BitVec {bits}"
  | .float bits => floatFmtName bits
  | .floatExpr bits => s!"Zig.FExpr {floatFmtCtor bits}"
  | .bool => "Bool"
  | .void => "Unit"
  | .noreturn => "Empty"
  | .ptr "slice" true child =>
    if pureSlice then s!"Array ({emitTy structNames types types[child]!})" else slice
  | .ptr "slice" .. => slice
  | .ptr .. => "Zig.Ptr"
  | .array len child s =>
    s!"Vector ({emitTy structNames types types[child]!}) {len + if s then 1 else 0}"
  | .vector len child => s!"Zig.Vec ({emitTy structNames types types[child]!}) {len}"
  | .optional child => s!"Option ({emitTy structNames types types[child]!})"
  | .errorUnion _set payload => s!"Except Zig.ErrName ({emitTy structNames types types[payload]!})"
  | .errorSet _ => "Zig.ErrName"
  | .struct name _ _ | .enum name .. | .union name .. =>
    (structNames.find? (·.1 == name)).map (·.2) |>.getD name
  | .tuple fields =>
    -- A field that is itself a tuple of two or more fields is one component: parenthesized.
    let part (fid : TyId) : String :=
      let s := emitTy structNames types types[fid]!
      match types[fid]! with
      | .tuple fs => if fs.size ≥ 2 then s!"({s})" else s
      | _ => s
    let parts := (fields.map part).toList
    if parts.isEmpty then "Unit" else String.intercalate " × " parts
  | .thread => "Zig.ThreadId"
  | .io => "Zig.Io"
  | .ioGroup => "Zig.IoGroup"
  | .future r => s!"Zig.Future ({emitTy structNames types types[r]!})"
  | .opaque name | .other name => name

/-- A finite declared name table, with checked capacity and uniqueness. These positions
are not ABI error ordinals; storage retains the shared symbolic `errFrag` identity. -/
def emitErrorDomain (names : Array String) : String :=
  s!"(⟨#[{String.intercalate ", " (names.toList.map String.quote)}], by decide, by decide⟩ : Zig.ErrorDomain)"

/-- The error-storage operation `name` of `ZigLean/Mem/Enc.lean` at the profile's
`error_set_bits`: the default 16 bits keeps the original 2-byte definitions (byte-identical
output); any other width selects the width-parameterized `<name>W bits` of
`ZigLean/Mem/ErrWidth.lean`. -/
def errOp (errBits : Nat) (name : String) : String :=
  if errBits == 16 then s!"Zig.{name}" else s!"Zig.{name}W {errBits}"

/-- The profile's alignment cap of the type `id` (`Layout.alignCap`) where it is below the type's
natural alignment `natural`, else `none` (the reference encoding; `Zig.capAlign`). -/
def alignCapBelow (layouts : Array Layout) (id : TyId) (natural : Nat) : Option Nat :=
  (layouts[id]?.bind (·.alignCap)).filter (· < natural)

/-- The cap argument of an encoding (`Zig.intEncOf o n c`, …): empty for none. -/
def capArg : Option Nat → String
  | some c => s!" (some {c})"
  | none => ""

/-- The cap and the words (`Layout.floatWords`) of the `bits`-bit float type `id`, as the last arguments of
`Zig.floatEncOf` and `Zig.wordsEncOf`; `none` for a float stored as one integer. -/
def floatWordArgs? (layouts : Array Layout) (id : TyId) (bits : Nat) : Option String :=
  match ((layouts[id]?).map (·.floatWords)).getD [] with
  | [] => none
  | ws =>
    let cap := match alignCapBelow layouts id (Zig.intAlign bits) with | some c => s!"(some {c})" | none => "none"
    some s!"{cap} {ws}"

/-- The storage dictionary of an integer with padding bits (`bits ≠ 8 * intSizeAt cap bits`) where
the dialect stores it extended (`Dialect.intExtOrder?`, Zig 0.17.1): `Zig.intEncExt`. -/
def intExtEnc (intExt : Option String) (signed : Bool) (bits : Nat) (cap : Option Nat := none) :
    Option String :=
  match intExt with
  | some o => if bits != 8 * Zig.intSizeAt cap bits then
      some s!"Zig.intEncExt {o} {signed} {bits}{capArg cap}" else none
  | none => none

/-- The dictionary of a `bits`-bit integer at byte order `order` under the alignment cap `cap`
(`Zig.intEncOf`); `none` without a cap: the registered instance. -/
def intCapEnc (order : String) (bits : Nat) (cap : Option Nat) : Option String :=
  cap.map fun c => s!"Zig.intEncOf {order} {bits} (some {c})"

/-- The `encode`/`decode` functions of an explicit dictionary `enc`, else the registered
instance's. -/
def encDecOf : Option String → String × String
  | some enc => (s!"({enc}).encode", s!"({enc}).decode")
  | none => ("Zig.Enc.encode", "Zig.Enc.decode")

/-- The storage dictionary of the integer type `id` (`uN`/`iN`): `intExtEnc`, or under the
profile's alignment cap (`alignCapBelow`) `intCapEnc`; `none`: the registered instance. -/
def intStorageEnc (intExt : Option String) (order : String) (layouts : Array Layout) (id : TyId)
    (signed : Bool) (bits : Nat) : Option String :=
  let cap := alignCapBelow layouts id (Zig.intAlign bits)
  (intExtEnc intExt signed bits cap).orElse fun _ => intCapEnc order bits cap

/-- The storage dictionary of `bool`. Where the dialect does not store integers extended (Zig ≤0.16
with LLVM, an unknown backend): `store i1`, bit 0 defined (`Zig.boolEncLoose`,
`ZigLean/Endian.lean`); `none`: the registered instance. -/
def boolStorageEnc (intExt : Option String) : Option String :=
  if intExt.isNone then some "Zig.boolEncLoose" else none

/-- The name that `--name-bool-enc` gives the translation's `bool` dictionary (`emitBoolEnc`). -/
def boolEncName : String := "boolEnc"

/-- Whether the memory model lays out `id` outside a representation cast (`modelLayout` without
`reprCast`): only then does a named struct get a registered `Zig.Enc` instance (`memNamed`). A
struct that holds an `anyerror` has none; `emitStorageEnc` decodes it with `Zig.Enc.record`. A
struct that holds a tuple has one, with the tuple's dictionary (`Zig.Enc.tupleCons`) at its
field. -/
def hasRegisteredEnc (types : Array Ty) (layouts : Array Layout) (errBits : Nat) (id : TyId) :
    Bool :=
  (modelLayout types layouts id errBits).toOption.isSome

/-- The fields of a tagged union with a payload (not `void`, not `noreturn`), in field order: the
arguments of its arms (`encArms`, `Zig.Enc.Arms`), each a payload dictionary. -/
def unionPayloadFields (types : Array Ty) (fields : Array (String × TyId)) :
    Array (String × TyId) :=
  (inhabitedFields types fields).filter fun (_, t) => types[t]? != some .void

/-- The `i`-th payload dictionary's binder in a union's arms (`d₀`, `d₁`, …, `d₁₂`): subscript
digits, which no mangled Zig name holds. -/
def armDictName (i : Nat) : String :=
  "d" ++ String.ofList ((toString i).toList.map fun c => Char.ofNat (0x2080 + (c.toNat - '0'.toNat)))

/-- The storage dictionary `Zig.Enc.record` (`ZigLean/Mem/Tuple.lean`) of the struct `name` of
`size` bytes and alignment `align` over its fields `(name, offset, dictionary)` in declaration
order: their right-nested tuple `(v.f₀, v.f₁, …)`, the struct of a tuple (field `i` is
`t.2.….2.1`) and the fields' `Zig.Enc.Parts`. `none` for a struct without fields (no
`Enc.Parts`). -/
def recordEnc (name : String) (size align : Nat) (fields : Array (String × Nat × String)) :
    Option String := do
  let some (_, lastOff, lastEnc) := fields.back? | none
  let ps := fields.pop.foldr (fun (_, o, e) rest => s!"Zig.Enc.Parts.cons {o} {e} ({rest})")
    s!"Zig.Enc.Parts.last {lastOff} {lastEnc}"
  let n := fields.size
  let proj (i : Nat) : String :=
    "t" ++ String.join (List.replicate i ".2") ++ (if i + 1 == n then "" else ".1")
  let toFields := String.intercalate ", " (fields.toList.map fun (f, _) => s!"v.{f}")
  let ofFields := String.intercalate ", " ((fields.toList.zip (List.range n)).map fun ((f, _), i) =>
    s!"{f} := {proj i}")
  some s!"Zig.Enc.record {size} {align} (fun (v : {name}) => ({toFields})) \
    (fun t => (\{ {ofFields} } : {name})) ({ps})"

/-- An explicit type-indexed storage dictionary. No instance for `String` is registered.
Named aggregate dictionaries choose these recursively for their fields. At a non-default
error width every error union also gets an explicit dictionary, since the registered
`Enc (Except ErrName α)` instance is the 16-bit one. A C/allowzero pointer (`layouts` gives
allowzero) is stored with `Zig.nullablePtrEnc`: null is eight zero bytes; a nullable slice
(`[]allowzero T`) with `Zig.nullableSliceEnc` (`Zig.nullableSliceEncAt .big` at big endian);
on a 32-bit profile with their width-generic forms at `.w32` (`Zig.nullablePtrEncOf`,
`Zig.nullableSliceEncOf`: null is four zero bytes).
An optional of either has a flag after the payload (`Zig.Enc.optionWith`), never the scalar `Enc (Option Zig.Ptr)`.

`reprOpt` (the operands of a Zig ≤0.16 representation cast): an optional below an array item
(through optional and error union payloads and the fields of tuples and `auto` structs) is
`Zig.Enc.optionRepr`, whose flag byte other than 0 or 1 is `.unspecified` (`reprBitSize` admits
an optional nowhere else in such a cast). Its error storage (an error set, `?E`, `E!T`) is the
error integer holding the code in the compilation's numbering (`Zig.errorCodeEnc` & co. over
`errorTable`, which the checker requires). A tuple, an `auto` struct or a tagged union holding
either is decoded with these field and payload dictionaries (`Zig.Enc.tupleCons`,
`Zig.Enc.record`, `Zig.Enc.tagged`); an `extern` container keeps its registered instance. -/
partial def emitStorageEnc (structNames : Array (String × String)) (types : Array Ty)
    (errBits : Nat) (id : TyId) (layouts : Array Layout := #[]) (ptrBits : Nat := 64)
    (intExt : Option String := none) (reprOpt : Bool := false) (order : String := ".little") :
    Option String :=
  let emitStorageEnc (structNames : Array (String × String)) (types : Array Ty) (errBits : Nat)
      (id : TyId) (layouts : Array Layout) :=
    emitStorageEnc structNames types errBits id layouts (ptrBits := ptrBits) (intExt := intExt)
      (reprOpt := reprOpt) (order := order)
  -- A representation cast's error storage: the error integer over the compilation's numbering
  -- (`errorTable`), within the declared set (`none`: `anyerror`; `ZigLean/Mem/ErrRepr.lean`), at the
  -- profile's byte order.
  let codeEnc (name : String) (set : TyId) : Option String :=
    let dom := match types[set]? with
      | some (.errorSet (some names)) => s!"(some {emitErrorDomain names})"
      | _ => "none"
    let orderArg := if order == ".little" then "" else s!" (o := {order})"
    some s!"Zig.{name} {errBits} errorTable {dom}{orderArg}"
  -- A tuple's or struct's field (with `reprOpt`): its storage dictionary, else its registered
  -- instance.
  let enc (t : TyId) : String := match emitStorageEnc structNames types errBits t layouts with
    | some e => s!"({e})"
    | none => s!"(inferInstance : Zig.Enc ({emitTy structNames types types[t]! (ptrBits := ptrBits)}))"
  -- A tuple's or struct's exported size, alignment and an offset for each of its `n` fields.
  let fieldLayout (n : Nat) : Option (Nat × Nat × Array Nat) := do
    let l ← layouts[id]?
    let (size, align) ← (do pure (← l.size, ← l.align) : Option (Nat × Nat))
    unless l.offsets.size == n && 0 < n do none
    pure (size, align, l.offsets)
  match types[id]? with
  | some (.int signed bits) => intStorageEnc intExt order layouts id signed bits
  | some .bool => boolStorageEnc intExt
  -- A float, a vector under the profile's alignment cap (`Layout.alignCap`): the encoding at the
  -- profile's byte order with that cap (`Zig.capAlign`, `ZigLean/Endian.lean`).
  -- An `f80` stored as integer words (`Layout.floatWords`) names them after the cap.
  | some (.float bits) =>
    match floatWordArgs? layouts id bits with
    | none => (alignCapBelow layouts id (Zig.intAlign bits)).map fun c =>
      s!"Zig.floatEncOf {order} .f{bits} (some {c})"
    | some args => some s!"Zig.floatEncOf {order} .f{bits} {args}"
  | some (.ptr size ..) =>
    if !nullablePtrTy types layouts id then none
    else if ptrBits != 64 then
      some s!"(Zig.{if size == "slice" then "nullableSliceEncOf" else "nullablePtrEncOf"} .w{ptrBits})"
    else if size != "slice" then some "Zig.nullablePtrEnc"
    -- The length half has the profile's byte order.
    else if order == ".little" then some "Zig.nullableSliceEnc"
    else some s!"(Zig.nullableSliceEncAt {order})"
  | some (.errorSet names?) =>
    if reprOpt then codeEnc "errorCodeEnc" id
    else names?.map fun names => s!"{errOp errBits "errorEnc"} {emitErrorDomain names}"
  | some (.optional c) =>
    match types[c]? with
    | some (.errorSet names?) =>
      if reprOpt then codeEnc "optionalErrorCodeEnc" c
      else names?.map fun names => s!"{errOp errBits "optionalErrorEnc"} {emitErrorDomain names}"
    | _ =>
      let payloadEnc := emitStorageEnc structNames types errBits c layouts
      if reprOpt && !(types[c]? matches some (.ptr ..)) then
        some s!"Zig.Enc.optionRepr ({payloadEnc.getD
          s!"(inferInstance : Zig.Enc ({emitTy structNames types types[c]! (ptrBits := ptrBits)}))"})"
      else payloadEnc.map fun enc => s!"Zig.Enc.optionWith ({enc})"
  | some (.array n c sentinel) =>
    (emitStorageEnc structNames types errBits c layouts).map fun enc =>
      s!"Zig.Enc.vectorWith {n + if sentinel then 1 else 0} ({enc})"
  | some (.errorUnion set payload) =>
    let payloadEnc := emitStorageEnc structNames types errBits payload layouts
    let enc := payloadEnc.getD
      s!"(inferInstance : Zig.Enc ({emitTy structNames types types[payload]! (ptrBits := ptrBits)}))"
    if reprOpt then (codeEnc "errorUnionCodeEnc" set).map (s!"{·} ({enc})") else
    match types[set]? with
    | some (.errorSet (some names)) => some s!"{errOp errBits "errorUnionEnc"} {emitErrorDomain names} ({enc})"
    | _ =>
      if errBits == 16 then payloadEnc.map fun _ => s!"Zig.Enc.errorUnionWith ({enc})"
      else some s!"Zig.Enc.errorUnionWithW {errBits} ({enc})"
  | some (.future r) =>
    (emitStorageEnc structNames types errBits r layouts).map fun enc =>
      s!"@Zig.Future.instEnc ({emitTy structNames types types[r]! (ptrBits := ptrBits)}) ({enc})"
  | some (.tuple fields) => do
    -- The exporter's layout, built from the last field (`Zig.Enc.tupleCons`); `Unit` (no
    -- fields) has its own instance. Its fields keep `reprOpt`: `Check.reprBitSize` admits in
    -- them what it admits in an item, and only below an item.
    let (size, align, offsets) ← fieldLayout fields.size
    let fieldsOffs := fields.zip offsets
    let some (lastTy, lastOff) := fieldsOffs.back? | none
    some <| fieldsOffs.pop.foldr (fun (t, o) rest => s!"Zig.Enc.tupleCons {o} {enc t} ({rest})")
      s!"Zig.Enc.tupleLast {size} {align} {lastOff} {enc lastTy}"
  | some ty@(.struct _ "auto" fields) => do
    -- Below a representation cast's item (`reprOpt`): the struct's registered instance with the
    -- cast's field dictionaries (`Zig.Enc.record`, `ZigLean/Mem/Tuple.lean`); `Check.reprBitSize`
    -- admits in its fields what it admits in an item. Also the registered instance's form for a
    -- struct that has none (`memNamed`: it holds an `anyerror`, stored by casts only).
    unless reprOpt || !hasRegisteredEnc types layouts errBits id do none
    let (size, align, offsets) ← fieldLayout fields.size
    let fm := memberLookup ty (structNames.map (·.2))
    recordEnc (emitTy structNames types ty (ptrBits := ptrBits)) size align
      ((fields.zip offsets).map fun ((f, t), o) => (fm f, o, enc t))
  | some ty@(.union _ _ (some tag) fields) => do
    -- Below a representation cast's item (`reprOpt`): the union's registered instance, which is
    -- `Zig.Enc.tagged` at its arms (`encArms`, `emitEnc`), with the cast's payload dictionaries;
    -- `Check.reprBitSize` admits in a payload what it admits in an item.
    unless reprOpt do none
    let l ← layouts[id]?
    let (size, align) ← (do pure (← l.size, ← l.align) : Option (Nat × Nat))
    let (to, _) ← unionOffsets types layouts tag (fields.map (·.2)) errBits (tuples := true)
    let hn := helperLookup ty (structNames.map (·.2))
    let name := emitTy structNames types ty (ptrBits := ptrBits)
    let tagTy := emitTy structNames types types[tag]! (ptrBits := ptrBits)
    let dicts := (unionPayloadFields types fields).toList.map fun (_, t) => s!" {enc t}"
    some s!"Zig.Enc.tagged {size} {align} {to} (inferInstance : Zig.Enc {tagTy}) {name}.{hn "tag"} \
      ({name}.{hn "encArms"}{String.join dicts})"
  -- A vector of the self-hosted x86_64 or the C backend (`Layout.stridedLanes`): integer and
  -- float lanes at their ABI stride, each in its storage encoding (`Zig.Vec.stridedEnc` at
  -- `Zig.VecStride.align`); `bool` lanes bit-packed at the x86_64 backend's size
  -- (`Zig.Vec.x86BoolEnc`), a byte each on the C backend. `Check.lean`'s `modelLayout` gives the
  -- same size and alignment.
  | some (.vector n c) =>
    let l := layouts[id]?.getD {}
    if !l.stridedLanes then
      -- The natural alignment (`Check.modelLayout`) and the capped encoding.
      let capped : Option (Nat × String) := match types[c]? with
        | some .bool => some (Zig.boolVecLayout n, s!"Zig.Vec.boolEncOf {order} {n}")
        | some (.int _ bits) =>
          some (Zig.packedVecLayout n bits, s!"Zig.Vec.packedEncOf {order} {n} {bits} id id")
        | some (.float bits) =>
          some (Zig.packedVecLayout n bits, s!"Zig.Vec.floatEncOf {order} .f{bits} {n}")
        | _ => none
      capped.bind fun (natural, enc) =>
        (alignCapBelow layouts id natural).map fun k => s!"{enc} (some {k})"
    else l.vecStride?.bind fun r =>
      match types[c]?, r with
      | some .bool, .x86 cpu => some s!"Zig.Vec.x86BoolEnc {n} {Zig.x86BoolVecAlign cpu n}"
      -- The C backend: a `bool` lane in a byte (`Enc Bool`).
      | some .bool, .array => some s!"@Zig.Vec.stridedEnc Bool (inferInstance : Zig.Enc Bool) {n} {r.align n 1 1}"
      | some (.int _ bits), _ | some (.float bits), _ =>
        let lane := emitTy structNames types types[c]! (ptrBits := ptrBits)
        let laneEnc := (emitStorageEnc structNames types errBits c layouts).getD
          s!"(inferInstance : Zig.Enc ({lane}))"
        let cap := layouts[c]?.bind (·.alignCap)
        some s!"@Zig.Vec.stridedEnc ({lane}) ({laneEnc}) {n} \
          {r.align n (Zig.intSizeAt cap bits) (Zig.intAlignAt cap bits)}"
      | _, _ => none
  | _ => none

/-- Bind a dictionary only around the storage operation that needs it. This preserves the
public semantic types (`ErrName`, `Option ErrName`, `Except ErrName`) and pure APIs. -/
def withStorageEnc (structNames : Array (String × String)) (types : Array Ty) (errBits : Nat)
    (id : TyId) (expr : String) (layouts : Array Layout := #[]) (ptrBits : Nat := 64)
    (intExt : Option String := none) (reprOpt : Bool := false) (order : String := ".little") :
    String :=
  match emitStorageEnc structNames types errBits id layouts (ptrBits := ptrBits) (intExt := intExt)
      (reprOpt := reprOpt) (order := order) with
  | none => expr
  | some enc =>
    s!"(letI : Zig.Enc ({emitTy structNames types types[id]! (ptrBits := ptrBits)}) := {enc}; {expr})"

/-! ## Named types: emit each distinct Zig struct, enum and union once -/

structure NamedType where
  zigName : String
  leanName : String
  ty : Ty
  srcTypes : Array Ty
  /-- `srcLayouts[i]` is the layout of `srcTypes[i]`. -/
  srcLayouts : Array Layout
  /-- The layout of `ty`. -/
  layout : Layout
  /-- The source function's `error_set_bits`. -/
  errBits : Nat := 16
  /-- The source function's `Dialect.intExtOrder?`. -/
  intExt : Option String := none
  /-- The source function's profile is big endian (`Dialect.bigEndian`). -/
  bigEndian : Bool := false
  /-- The source function's `Dialect.packedExt`. -/
  packedExt : Bool := false
  deriving Inhabited

/-- A packed union's op `name` (`Zig.PackedU.get`, …, `ZigLean/Union.lean`), or for a big-endian
profile its byte-order form at `.big` for a union of `w` bits (`Zig.PackedU.getOf .big w`, …,
`ZigLean/PackedRepr.lean`). -/
def packedUOp (bigEndian : Bool) (w : Nat) (name : String) : String :=
  if bigEndian then s!"Zig.PackedU.{name}Of .big {w}" else s!"Zig.PackedU.{name}"

/-- The bit width of a packed union: its widest field (every field's, from Zig 0.16 on). -/
def packedUnionBits (types : Array Ty) (fields : Array (String × TyId)) : Option Nat :=
  fields.foldlM (init := 0) fun acc (_, t) => Nat.max acc <$> packedBits types t

/-- A backing integer of `w` bits in `size` bytes whose stored image puts padding bytes before the
value bytes: the profile stores packed types extended at big endian (`Dialect.packedExt`,
`ext`), and the integer has padding bytes. -/
def packedPadFirst (ext : Bool) (w size : Nat) : Bool := ext && (w + 7) / 8 < size

/-- The width that the ops of a big-endian packed union of `w` bits and `size` bytes take
(`packedUOp`): the union's, or the stored integer's where the padding comes first. -/
def packedUWidth (ext : Bool) (w size : Nat) : Nat := if packedPadFirst ext w size then 8 * size else w

/-- The bytes that a packed value `v` of `w` bits is stored as in `size` bytes, at the byte order
`order` and the alignment cap `cap` (`ZigLean/PackedRepr.lean`, `ZigLean/PackedExt.lean`). -/
def packedEncode (ext : Bool) (w size : Nat) (order : String) (cap : Option Nat) : String :=
  s!"Zig.Packed.{if packedPadFirst ext w size then "encodeExt" else "encodeOf"} {order} v{capArg cap}"

/-- The Lean name of a named Zig type. The tag enum of `union(enum)` has the Zig name
`@typeInfo(U).@"union".tag_type.?`; its Lean name is `<U>Tag`. -/
def namedLeanName (prefix_ : String) (zigName : String) : String :=
  let pre := "@typeInfo("
  let post := ").@\"union\".tag_type.?"
  if zigName.startsWith pre && zigName.endsWith post then
    let u := ((zigName.drop pre.length).dropEnd post.length).toString
    mangleName prefix_ (u ++ "Tag")
  else mangleName prefix_ zigName

/-- The named types that `ty` refers to directly or through arrays, pointers, optionals, error
unions and tuples (not through another named type). -/
partial def namedDeps (types : Array Ty) (ty : Ty) : Array String :=
  let go (id : TyId) : Array String :=
    match types[id]? with
    | some t@(.struct name ..) | some t@(.enum name ..) | some t@(.union name ..) =>
      let _ := t; #[name]
    | some t => namedDeps types t
    | none => #[]
  match ty with
  | .struct _ _ fields | .union _ _ none fields => fields.flatMap (go ·.2)
  | .union _ _ (some tag) fields => go tag ++ fields.flatMap (go ·.2)
  | .enum .. => #[]
  | .ptr "slice" _ c | .array _ c _ | .optional c | .future c => go c
  | .errorUnion _ p => go p
  | .tuple fs => fs.flatMap go
  | _ => #[]

/-- The types of `f` that its translation uses: those of the parameters, the result, each
instruction, each constant operand and each global, and every type that these name. A type that
is only in the file's type table is not used: `std.Thread`'s fields (its implementation, which
differs by host OS) are behind the model type `Zig.ThreadId`, which has no children. -/
def usedTys (f : Func) : Array Bool := Id.run do
  let insts := f.allInsts
  let consts := insts.flatMap fun i => (valueOperands i.op).filterMap Val.constTy?
  let mut used := Array.replicate f.types.size false
  let mut todo : List TyId :=
    (f.params ++ #[f.ret] ++ insts.map (·.ty) ++ consts ++ f.globals.map (·.ty)).toList
  while !todo.isEmpty do
    match todo with
    | [] => pure ()
    | id :: rest =>
      todo := rest
      if used[id]?.getD true then continue
      used := used.set! id true
      todo := ((f.types[id]?.map childTys).getD #[]).toList ++ todo
  return used

/-- Every named type that `funcs` use (`usedTys`), each after the named types its fields use. -/
def collectNamed (funcs : Array Func) (prefix_ : String) : Array NamedType := Id.run do
  let mut found : Array NamedType := #[]
  for f in funcs do
    let used := usedTys f
    for (ty, i) in f.types.zipIdx do
      if !used[i]?.getD false then continue
      match ty with
      | .struct name .. | .enum name .. | .union name .. =>
        let entry : NamedType := { zigName := name, leanName := namedLeanName prefix_ name, ty,
                                   srcTypes := f.types, srcLayouts := f.layouts,
                                   layout := f.layouts[i]?.getD {}, errBits := f.errorSetBits,
                                   intExt := f.dialect.intExtOrder?,
                                   bigEndian := f.dialect.bigEndian,
                                   packedExt := f.dialect.packedExt }
        match found.findIdx? (·.zigName == name) with
        | none => found := found.push entry
        -- Another function's file can have the layout that this one does not.
        | some k =>
          if found[k]!.layout.size.isNone && entry.layout.size.isSome then
            found := found.set! k entry
      | _ => pure ()
  -- Depth-first: a type after its dependencies. Zig types cannot contain themselves by value,
  -- and `Check.lean` rejects a pointer inside a type; `open` still keeps a cycle finite.
  -- `found`'s own order follows the AIR type table, which the compiler does not dump in a
  -- stable order across runs; sort by name first so two types with no dependency on each
  -- other still come out in the same relative order every time.
  found := found.qsort (·.zigName < ·.zigName)
  let mut done : Array String := #[]
  let mut «open» : Array String := #[]
  let mut order : Array NamedType := #[]
  let mut stack : List (String × Bool) := (found.toList.map (·.zigName, false)).reverse
  while !stack.isEmpty do
    match stack with
    | [] => pure ()
    | (n, expanded) :: rest =>
      stack := rest
      if done.contains n then continue
      let some info := found.find? (·.zigName == n) | continue
      if expanded then
        done := done.push n
        order := order.push info
      else if !«open».contains n then
        «open» := «open».push n
        stack := (namedDeps info.srcTypes info.ty).toList.map (·, false) ++ (n, true) :: stack
  return order

/-- An integer as a `BitVec` literal (a constant, or an enum's tag value). -/
def tagLit (bits : Nat) (v : Int) : String :=
  if v < 0 then s!"(-({(-v).toNat} : BitVec {bits}))" else s!"({v.toNat} : BitVec {bits})"

/-- The balanced search tree (`Zig.TagTree`, `ZigLean/TagTree.lean`) of `items`, each a tag and the
text of what it names: sorted by tag, the middle item at each root, so the term's depth and a
lookup are logarithmic in the number of items, at every size (`docs/generated-code.md` §Enums). -/
def tagTreeText (items : Array (Int × String)) : String :=
  let sorted := items.qsort (·.1 < ·.1)
  let rec go (lo hi : Nat) : String :=
    if h : lo < hi then
      let (t, a) := sorted[(lo + hi) / 2]!
      let t := if t < 0 then s!"({t})" else toString t
      s!"(.node {go lo ((lo + hi) / 2)} {t} {a} {go ((lo + hi) / 2 + 1) hi})"
    else ".nil"
  termination_by hi - lo
  decreasing_by all_goals omega
  go 0 sorted.size

/-- The `Zig.Raw` (`extern`) or `Zig.PackedU` (`packed`) namespace of an `extern` or `packed`
union (`ZigLean/Union.lean`). -/
def rawUnionNs (layout : String) : String := if layout == "packed" then "Zig.PackedU" else "Zig.Raw"

/-- `union_init` of an `extern` or `packed` union `u` (`size` bytes) with the value `v` of the
field type `t`. `bigBits`: the union's `packedUWidth` if it is a packed union of a big-endian
profile (`packedUOp`). -/
def rawUnionInit (u layout : String) (size : Nat) (v t : String) (bigBits : Option Nat := none) :
    String :=
  let init := match layout, bigBits with
    | "packed", some w => packedUOp true w "init"
    | _, _ => s!"{rawUnionNs layout}.init"
  s!"(⟨{init} {size} ({v} : {t})⟩ : {u})"

/-- The `Zig.Enc` instance of a struct or enum that can be in memory (`ZigLean/Mem/Enc.lean`):
the size, alignment and field offsets from the exporter. A struct's is `Zig.Enc.record` at its
fields' storage dictionaries (`recordEnc`, `ZigLean/Mem/Tuple.lean`), whose laws are stated once
in the library (`Enc.record_decode_of_reads`, `Enc.record_lawful`); a representation cast binds
`Zig.Enc.record` at its own field dictionaries (`emitStorageEnc`). A tagged union's is
`Zig.Enc.tagged` at its arms (`encArms`), which the cast binds at its own payload dictionaries. -/
def emitEnc (structNames : Array (String × String)) (s : NamedType) : String :=
  let ptrBits := 8 * ptrBytesOf s.srcLayouts
  let order := Dialect.orderTermOf s.bigEndian
  let emitTy (structNames : Array (String × String)) (types : Array Ty) (ty : Ty) :=
    emitTy structNames types ty (ptrBits := ptrBits)
  let n := s.leanName
  let fm := memberLookup s.ty (structNames.map (·.2))
  let hn := helperLookup s.ty (structNames.map (·.2))
  let size := s.layout.size.getD 0
  let head := [s!"instance : Zig.Enc {n} where", s!"  size := {size}",
               s!"  align := {s.layout.align.getD 1}"]
  match s.ty with
  | .union _ layout none fields =>
    -- `extern`, `packed`: the bytes (`ZigLean/Union.lean`). A packed union with padding bits is
    -- stored as its backing integer: natively a store writes the value bits and its own padding,
    -- never the padding of the union it was loaded from.
    let bytes := s!"  decode bs := pure ⟨Zig.Raw.ofArray {size} bs⟩"
    let (encode, decode) := match layout, packedUnionBits s.srcTypes fields with
      | "packed", some w =>
        if w == 8 * size then ("v.bytes.toArray", bytes)
        else
          (packedEncode s.packedExt w size order ((s.layout.alignCap).filter (· < Zig.intAlign w)),
            if packedPadFirst s.packedExt w size then
              s!"  decode bs := do pure ⟨← Zig.PackedU.decodeExt {order} {w} {size} bs⟩"
            else bytes)
      | _, _ => ("v.bytes.toArray", bytes)
    String.intercalate "\n" (head ++ [s!"  encode v := {encode}", decode])
  | .union _ _ (some tag) fields =>
    -- `Zig.Enc.tagged` (`ZigLean/Mem/Tuple.lean`): the tag and the active field's payload at
    -- `unionOffsets` (M20), the payloads by the union's arms `encArms`, a function of the
    -- payloads' dictionaries. A representation cast binds the same arms at its own dictionaries
    -- (`emitStorageEnc`'s `reprOpt`). A union whose payload has no registered dictionary (a
    -- struct that holds a tuple or an `anyerror`, `hasRegisteredEnc`; in memory only as a cast's
    -- operand) has its arms only.
    let tys := fields.map (·.2)
    let offsets? := unionOffsets s.srcTypes s.srcLayouts tag tys s.errBits (tuples := true)
    let (to, po) := offsets?.getD (0, 0)
    let registered := (unionOffsets s.srcTypes s.srcLayouts tag tys s.errBits).isSome
    let tagTy := emitTy structNames s.srcTypes s.srcTypes[tag]!
    let payloads := (unionPayloadFields s.srcTypes fields).toList.zipIdx
    let dictOf (f : String) : String :=
      ((payloads.find? (·.1.1 == f)).map (armDictName ·.2)).getD "_"
    let isVoid (id : TyId) : Bool := s.srcTypes[id]! == .void
    let params := payloads.map fun ((_, id), i) =>
      s!" ({armDictName i} : Zig.Enc ({emitTy structNames s.srcTypes s.srcTypes[id]!}))"
    let parts := (inhabitedFields s.srcTypes fields).toList.map fun (f, id) =>
      if isVoid id then s!"    | .{fm f} => []"
      -- `x₀`: in the union's namespace a plain `x` could name a constructor (a field `x`).
      else s!"    | .{fm f} x₀ => [({po}, {dictOf f}.encode x₀)]"
    -- A retagged payload that is not defined yet: its bytes are undefined (MM-13).
    let partsUndef := (List.range fields.size).filterMap fun i =>
      (unionFreshPayload s.srcTypes s.ty i (structNames.map (·.2))).map fun _ =>
        s!"    | .{hn s!"undef_{fields[i]!.1}"} _ _ => []"
    -- The tag of a `noreturn` variant names no value: its bytes are illegal, like an enum tag
    -- without a name.
    let dec := fields.toList.map fun (f, id) =>
      if uninhabitedTy s.srcTypes id then s!"    | .{fm f} => throw .illegal"
      else if isVoid id then s!"    | .{fm f} => pure .{fm f}"
      else s!"    | .{fm f} => do pure (.{fm f} (← @Zig.Enc.decodeAt _ {dictOf f} bs {po}))"
    let arms := [s!"/-- The arms of `{n}`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' \
        dictionaries. -/",
      s!"@[instance_reducible] def {n}.{hn "encArms"}{String.join params} : Zig.Enc.Arms {n} {tagTy} where",
      "  parts v := match v with"] ++ parts ++ partsUndef ++ ["  decode t bs := match t with"] ++ dec
    -- The registered payload dictionaries: a payload's storage dictionary, else its instance.
    let regDicts := payloads.map fun ((_, id), _) =>
      match emitStorageEnc structNames s.srcTypes s.errBits id s.srcLayouts (ptrBits := ptrBits)
          (intExt := s.intExt) (order := order) with
      | some e => s!" ({e})"
      | none => s!" (inferInstance : Zig.Enc ({emitTy structNames s.srcTypes s.srcTypes[id]!}))"
    let inst := [s!"instance : Zig.Enc {n} :=",
      s!"  Zig.Enc.tagged {size} {s.layout.align.getD 1} {to} (inferInstance : Zig.Enc {tagTy}) \
        {n}.{hn "tag"} ({n}.{hn "encArms"}{String.join regDicts})"]
    if offsets?.isNone then "" else
    String.intercalate "\n" (arms ++ if registered then [""] ++ inst else [])
  | .struct _ "packed" fields =>
    -- Its backing integer (`Zig.Packed`). With a field whose bits can be undetermined (a
    -- float's NaN, a packed union's undefined bits), those bits are undefined bytes
    -- (`Zig.Packed.encodeOf`, `ZigLean/PackedRepr.lean`, at the profile's byte order).
    -- Under the profile's alignment cap (`Layout.alignCap`) the backing integer's size is
    -- `Zig.intSizeAt` of it. Where its padding comes first (`packedPadFirst`), it is
    -- `Zig.backingEncExt` (`ZigLean/PackedExt.lean`).
    let bits := fields.foldl (fun acc (_, t) => acc + (packedBits s.srcTypes t).getD 0) 0
    let cap := (s.layout.alignCap).filter (· < Zig.intAlign bits)
    let (encF, decF) := encDecOf <|
      if packedPadFirst s.packedExt bits size then some s!"Zig.backingEncExt {order} {bits}{capArg cap}"
      else intCapEnc order bits cap
    let encode := if fields.any (packedHasMask s.srcTypes ·.2) then
        packedEncode s.packedExt bits size order cap
      else s!"{encF} (Zig.Packed.toBits v)"
    String.intercalate "\n" (head ++
      [s!"  encode v := {encode}", "  decode bs := do",
       s!"    let b : BitVec {bits} ← {decF} bs", "    Zig.Packed.ofBits? b"])
  | .struct _ _ fields =>
    -- `Zig.Enc.record` at the fields' storage dictionaries (each its registered instance
    -- otherwise; the checker gives an in-memory struct an offset for each field); a struct
    -- without fields has no `Enc.Parts`: no bytes to write, its one value.
    let enc (id : TyId) : String :=
      match emitStorageEnc structNames s.srcTypes s.errBits id s.srcLayouts (ptrBits := ptrBits)
          (intExt := s.intExt) (order := order) with
      | some e => s!"({e})"
      | none => s!"(inferInstance : Zig.Enc ({emitTy structNames s.srcTypes s.srcTypes[id]!}))"
    match recordEnc n size (s.layout.align.getD 1)
        ((fields.zip s.layout.offsets).map fun ((f, id), o) => (fm f, o, enc id)) with
    | some r => s!"instance : Zig.Enc {n} :=\n  {r}"
    | none =>
      String.intercalate "\n" (head ++
        [s!"  encode v := Zig.Enc.fields {size} []", "  decode bs := do pure {}"])
  | .enum _ tag exhaustive _ =>
    let (signed, bits) := match s.srcTypes[tag]! with | .int sg b => (sg, b) | _ => (false, 0)
    let dec := if exhaustive then
        -- A tag value without a name is not a value of the enum: illegal behaviour.
        [s!"    match {n}.{hn "ofInt?"} (Zig.val {signed} b) with",
         "    | some v => pure v", "    | none => throw .illegal"]
      else ["    pure ⟨b⟩"]
    -- A tag with padding bits that the dialect stores extended (`Zig.intEncExt`), or under the
    -- profile's alignment cap (`intStorageEnc`).
    let (encF, decF) := encDecOf (intStorageEnc s.intExt order s.srcLayouts tag signed bits)
    String.intercalate "\n" (head ++
      [s!"  encode v := {encF} v.{hn "toBits"}", "  decode bs := do",
       s!"    let b : BitVec {bits} ← {decF} bs"] ++ dec)
  | _ => ""

def emitNamedType (structNames : Array (String × String)) (s : NamedType) : String :=
  let ptrBits := 8 * ptrBytesOf s.srcLayouts
  let emitTy (structNames : Array (String × String)) (types : Array Ty) (ty : Ty) :=
    emitTy structNames types ty (ptrBits := ptrBits)
  let withStorageEnc (structNames : Array (String × String)) (types : Array Ty) (errBits : Nat)
      (id : TyId) (expr : String) (layouts : Array Layout) :=
    withStorageEnc structNames types errBits id expr layouts (ptrBits := ptrBits) (intExt := s.intExt)
      (order := Dialect.orderTermOf s.bigEndian)
  let tyStr (id : TyId) : String := emitTy structNames s.srcTypes s.srcTypes[id]!
  let n := s.leanName
  let fm := memberLookup s.ty (structNames.map (·.2))
  let hn := helperLookup s.ty (structNames.map (·.2))
  match s.ty with
  | .enum _ tag exhaustive fields =>
    let (signed, bits) := match s.srcTypes[tag]! with | .int sg b => (sg, b) | _ => (false, 0)
    let lo : Int := if signed then -(2 ^ (bits - 1)) else 0
    let hi : Int := if signed then 2 ^ (bits - 1) - 1 else 2 ^ bits - 1
    -- The named tags as a balanced search tree (`Zig.TagTree`): its depth, and so the
    -- elaboration and a lookup, is logarithmic in the number of names.
    let tags := [s!"def {n}.{hn "tags"} : Zig.TagTree {n} :=",
      s!"  {tagTreeText (fields.map fun (f, v) => (v, s!".{fm f}"))}", ""]
    if exhaustive then
      let ctors := fields.toList.map fun (f, _) => s!"  | {fm f}"
      let toBits := fields.toList.map fun (f, v) => s!"  | .{fm f} => {tagLit bits v}"
      String.intercalate "\n"
        ([s!"inductive {n} where"] ++ ctors ++ ["  deriving Repr, Inhabited, DecidableEq", "",
          s!"def {n}.{hn "toBits"} : {n} → BitVec {bits}"] ++ toBits ++ [""] ++ tags ++ [
          s!"def {n}.{hn "ofInt?"} (v : Int) : Option {n} := Zig.TagTree.find? {n}.{hn "tags"} v", "",
          s!"def {n}.{hn "isNamed"} (_ : {n}) : Bool := true", "",
          -- A field of a packed struct (`ZigLean/Packed.lean`): a tag value without a name is
          -- not `valid`.
          s!"instance : Zig.Packed {n} {bits} where", s!"  toBits := {n}.{hn "toBits"}",
          s!"  ofBits b := ({n}.{hn "ofInt?"} (Zig.val {signed} b)).getD default",
          s!"  valid b := ({n}.{hn "ofInt?"} (Zig.val {signed} b)).isSome"])
    else
      let named := fields.toList.map fun (f, v) => s!"def {n}.{fm f} : {n} := ⟨{tagLit bits v}⟩"
      String.intercalate "\n"
        ([s!"structure {n} where"] ++ (if hn "mk" == "mk" then [] else [s!"  {hn "mk"} ::"]) ++ [s!"  {hn "bits"} : BitVec {bits}", "  deriving Repr, Inhabited, DecidableEq", ""]
          ++ named ++ ["",
          s!"def {n}.{hn "toBits"} (e : {n}) : BitVec {bits} := e.{hn "bits"}", "",
          s!"def {n}.{hn "ofInt?"} (v : Int) : Option {n} :=",
          s!"  if {lo} ≤ v ∧ v ≤ {hi} then Option.some ⟨BitVec.ofInt {bits} v⟩ else Option.none", ""] ++ tags ++ [
          s!"def {n}.{hn "isNamed"} (e : {n}) : Bool :=",
          s!"  (Zig.TagTree.find? {n}.{hn "tags"} (Zig.val {signed} e.{hn "bits"})).isSome", "",
          s!"instance : Zig.Packed {n} {bits} where", s!"  toBits := {n}.{hn "toBits"}", "  ofBits b := ⟨b⟩"])
  | .union _ layout none fields =>
    -- `extern`, `packed`: the bytes; every field at byte 0 (`ZigLean/Union.lean`).
    let size := s.layout.size.getD 0
    let width : Option Nat := packedUnionBits s.srcTypes fields
    -- A packed union of a big-endian profile: its ops at `.big` (`packedUOp`).
    let (get, set) := match layout, width with
      | "packed", some w =>
        let w := packedUWidth s.packedExt w size
        (packedUOp s.bigEndian w "get", packedUOp s.bigEndian w "set")
      | _, _ => let ns := rawUnionNs layout; (s!"{ns}.get", s!"{ns}.set")
    -- A field write is whole (`set_f`): it does not read the field, so bytes that are no value
    -- of the field's type never become a value. A place inside a field is memory
    -- (`Air2Lean/Memory.lean`'s `rawFieldPtrs`).
    let perField := fields.toList.flatMap fun (f, id) =>
      let t := tyStr id
      ["", s!"def {n}.{hn s!"get_{f}"} (u : {n}) : Zig.Result ({t}) := {withStorageEnc structNames s.srcTypes s.errBits id s!"{get} ({t}) u.bytes" s.srcLayouts}", "",
       s!"def {n}.{hn s!"set_{f}"} (v : {t}) (u : {n}) : {n} :=",
       s!"  {withStorageEnc structNames s.srcTypes s.errBits id s!"⟨{set} u.bytes v⟩" s.srcLayouts}"]
    -- A packed union is also a packable value (`Zig.Packed`, `ZigLean/PackedRepr.lean`): a
    -- field of a packed struct, a bit-pointer target, a logical `@bitCast` operand.
    let packedInst := match layout, width with
      | "packed", some w =>
        -- The union's bytes in little-endian order where its padding comes first
        -- (`packedPadFirst`): the value bits are the first ones there.
        let le (bs : String) := s!"(Zig.PackedU.leBytes .big {8 * size} {bs})"
        let (bitsOf, maskOf, bytes, ofBytes) := if packedPadFirst s.packedExt w size
          then (s!"Zig.PackedU.bitsOf {w}", s!"Zig.PackedU.maskOf {w}", le "u.bytes.toArray",
            le s!"(Zig.padTo {size} (Zig.intBytes b))")
          else if s.bigEndian
          then (s!"Zig.PackedU.bitsAt .big {w}", s!"Zig.PackedU.maskAt .big {w}", "u.bytes.toArray",
            "(Zig.intBytesOf .big b)")
          else (s!"Zig.PackedU.bitsOf {w}", s!"Zig.PackedU.maskOf {w}", "u.bytes.toArray",
            "(Zig.intBytes b)")
        ["", s!"instance : Zig.Packed {n} {w} where",
         s!"  toBits u := {bitsOf} {bytes}",
         s!"  ofBits b := ⟨Zig.Raw.ofArray {size} {ofBytes}⟩",
         s!"  mask u := {maskOf} {bytes}"]
      | _, _ => []
    String.intercalate "\n"
      ([s!"structure {n} where", s!"  bytes : Vector Zig.Byte {size}",
        "  deriving Repr, Inhabited, DecidableEq"] ++ perField ++ packedInst)
  | .union _ _ tag fields =>
    let tagName := match tag.bind (s.srcTypes[·]?) with
      | some t => emitTy structNames s.srcTypes t
      | none => "Unit"
    let isVoid (id : TyId) : Bool := s.srcTypes[id]! == .void
    -- A `noreturn` variant has no constructor and no accessors (`uninhabitedTy`).
    let airFields := fields
    let fields := inhabitedFields s.srcTypes fields
    -- An inactive field: illegal behaviour. With safety Sema checks the tag in ordinary AIR
    -- before the access (`inactiveUnionField`, tagged and bare unions alike), so a read that
    -- reaches the accessor is unchecked: `.illegal` (`docs/illegal-behavior.md` row 21).
    let wild := if fields.size > 1 then ["  | _ => throw .illegal"] else []
    -- A retag leaves a payload with bits undefined (MM-13): `undef_f v written` holds `f`'s
    -- payload while it is not defined, `v` with the struct fields `written` (`setField_f`).
    -- `unionFreshPayload` takes the AIR index of each inhabited field.
    let fresh := airFields.zipIdx.toList.filterMap fun ((_, id), i) =>
      if uninhabitedTy s.srcTypes id then none
      else some (unionFreshPayload s.srcTypes s.ty i (structNames.map (·.2)))
    let undefCtors := (fields.toList.zip fresh).filterMap fun ((f, id), fr) =>
      fr.map fun _ => s!"  | {hn s!"undef_{f}"} (v : {tyStr id}) (written : List String)"
    let ctors := fields.toList.map fun (f, id) =>
      if isVoid id then s!"  | {fm f}" else s!"  | {fm f} (v : {tyStr id})"
    let tagArms := (fields.toList.zip fresh).flatMap fun ((f, id), fr) =>
      let pat := if isVoid id then s!".{fm f}" else s!".{fm f} _"
      [s!"  | {pat} => .{fm f}"] ++ (fr.map fun _ => s!"  | .{hn s!"undef_{f}"} _ _ => .{fm f}").toList
    let perField := (fields.toList.zip fresh).flatMap fun ((f, id), fr) =>
      let fm := fm f
      let (pat, val, pty) :=
        if isVoid id then (s!".{fm}", "()", "Unit") else (s!".{fm} v", "v", tyStr id)
      match fr with
      | some names =>
        let u := s!".{hn s!"undef_{f}"}"
        let complete (v w : String) : String := match names with
          | some ns =>
            let lit := String.intercalate ", " (ns.toList.map fun k => s!"\"{k}\"")
            s!"if [{lit}].all ({w}).contains then .{fm} ({v}) else {u} ({v}) ({w})"
          | none => s!"{u} ({v}) ({w})"
        ["", s!"def {n}.{hn s!"get_{f}"} : {n} → Zig.Result ({pty})", s!"  | {pat} => pure {val}",
         s!"  | {u} _ _ => throw .unspecified"] ++ wild ++
        ["", s!"def {n}.{hn s!"modify_{f}"} (g : {pty} → {pty}) : {n} → {n}", s!"  | {pat} => .{fm} (g v)",
         s!"  | {u} v w => {u} (g v) w", s!"  | _ => {u} (g default) []"] ++
        ["", s!"def {n}.{hn s!"setTag_{f}"} : {n} → {n}", s!"  | {pat} => .{fm} v",
         s!"  | {u} v w => {u} v w", s!"  | _ => {u} default []"] ++
        ["", s!"def {n}.{hn s!"set_{f}"} (v : {pty}) (_ : {n}) : {n} := .{fm} v"] ++
        (if names.isSome then
          ["", s!"def {n}.{hn s!"setField_{f}"} (k : String) (g : {pty} → {pty}) : {n} → {n}",
           s!"  | {pat} => .{fm} (g v)", s!"  | {u} v w => {complete "g v" "k :: w"}",
           s!"  | _ => {complete "g default" "[k]"}"] else [])
      | none =>
      -- Void, or the only field: a retag keeps or makes the value.
      let (keep, apply, fresh, applyFresh, g) :=
        if isVoid id then (s!".{fm}", s!".{fm}", s!".{fm}", s!".{fm}", "_g")
        else (s!".{fm} v", s!".{fm} (g v)", s!".{fm} default", s!".{fm} (g default)", "g")
      let multi (l : String) : List String := if fields.size > 1 then [l] else []
      ["", s!"def {n}.{hn s!"get_{f}"} : {n} → Zig.Result ({pty})", s!"  | {pat} => pure {val}"] ++ wild ++
      ["", s!"def {n}.{hn s!"modify_{f}"} ({g} : {pty} → {pty}) : {n} → {n}", s!"  | {pat} => {apply}"] ++
        multi s!"  | _ => {applyFresh}" ++
      ["", s!"def {n}.{hn s!"setTag_{f}"} : {n} → {n}", s!"  | {pat} => {keep}"] ++ multi s!"  | _ => {fresh}"
    String.intercalate "\n"
      ([s!"inductive {n} where"] ++ ctors ++ undefCtors ++ ["  deriving Repr, Inhabited, DecidableEq", "",
        s!"def {n}.{hn "tag"} : {n} → {tagName}"] ++ tagArms ++ perField)
  | .struct _ layout fields =>
    let fieldLines := (fields.map fun (fname, fty) => s!"  {fm fname} : {tyStr fty}").toList
    let decl := [s!"structure {n} where"] ++ fieldLines ++ ["  deriving Repr, Inhabited, DecidableEq"]
    if layout != "packed" then String.intercalate "\n" decl else
    -- `Zig.Packed`: field 0 in the lowest bits (`ZigLean/Packed.lean`).
    let bits := fields.foldl (fun acc (_, t) => acc + (packedBits s.srcTypes t).getD 0) 0
    let offs := (List.range fields.size).map (packedFieldBit s.srcTypes fields)
    let toBits := (fields.toList.zip offs).map fun ((f, _), o) =>
      s!"((Zig.Packed.toBits v.{fm f}).setWidth {bits} <<< {o})"
    let ofBits := (fields.toList.zip offs).map fun ((f, _), o) =>
      s!"{fm f} := Zig.Packed.get b {o}"
    -- `valid`: the fields that can hold bits that are not a value (an enum, in any depth).
    let valid := (fields.toList.zip offs).filterMap fun ((_, t), o) =>
      if packedHasEnum s.srcTypes t then some s!"Zig.Packed.validAt ({tyStr t}) b {o}" else none
    -- `mask`: the fields whose bits can be undetermined (a float's NaN, a packed union's
    -- undefined bits; `ZigLean/PackedRepr.lean`), each at its offset; the others are all ones.
    let mask := (fields.toList.zip offs).map fun ((f, t), o) =>
      if packedHasMask s.srcTypes t then s!"((Zig.Packed.mask v.{fm f}).setWidth {bits} <<< {o})"
      else s!"((BitVec.allOnes {(packedBits s.srcTypes t).getD 0}).setWidth {bits} <<< {o})"
    let hasMask := fields.any (packedHasMask s.srcTypes ·.2)
    String.intercalate "\n" (decl ++ ["",
      s!"instance : Zig.Packed {n} {bits} where",
      s!"  toBits {if toBits.isEmpty then "_" else "v"} := {if toBits.isEmpty then "(0 : BitVec 0)" else String.intercalate " ||| " toBits}",
      s!"  ofBits {if ofBits.isEmpty then "_" else "b"} := \{ {String.intercalate ", " ofBits} }"] ++
      (if valid.isEmpty then [] else [s!"  valid b := {String.intercalate " && " valid}"]) ++
      (if hasMask then [s!"  mask v := {String.intercalate " ||| " mask}"] else []))
  | _ => ""

/-- The named types reachable from `id` through struct and tuple fields, optionals and arrays,
that the memory model encodes (`modelLayout`; `reprCast`: a representation cast's operand). -/
partial def memNamed (types : Array Ty) (layouts : Array Layout) (errBits : Nat) (acc : Array String)
    (id : TyId) (reprCast : Bool := false) : Array String :=
  let recur (acc : Array String) (t : TyId) := memNamed types layouts errBits acc t reprCast
  if (modelLayout types layouts id errBits reprCast).toOption.isNone then acc else
  match types[id]? with
  | some (.struct name _ fs) =>
    -- A struct that holds an `anyerror` (`reprCast`) is in memory only as a representation cast's
    -- operand, decoded by `Zig.Enc.record` (`emitStorageEnc`): no instance.
    if acc.contains name then acc
    else
      let acc := if hasRegisteredEnc types layouts errBits id then acc.push name else acc
      fs.foldl (fun a (_, t) => recur a t) acc
  | some (.enum name ..) => if acc.contains name then acc else acc.push name
  | some (.union name _ tag fs) =>
    if acc.contains name then acc
    else (tag.toArray ++ fs.map (·.2)).foldl recur (acc.push name)
  | some (.optional c) | some (.array _ c _) => recur acc c
  | some (.errorUnion _ c) => recur acc c
  | some (.tuple fs) => fs.foldl recur acc
  | _ => acc

/-- The named types that get a `Zig.Enc` instance: those that a pointer of a function that uses
memory can point to, the types of the globals, and every `extern` or `packed` union with its
field types. A v0 function never has one, so v0 translations do not change. -/
def encTypeNames (funcs : Array Func) (memFuncs : Array String) : Array String :=
  funcs.foldl (init := #[]) fun acc f =>
    -- An `extern` or `packed` union reads its fields with `Zig.Enc`, also in a pure function.
    let acc := f.types.zipIdx.foldl (init := acc) fun acc (t, id) => match t with
      | .union _ _ none _ => memNamed f.types f.layouts f.errorSetBits acc id
      | _ => acc
    -- Instruction and operand types come from the checker's index (`Check.lean` `valTy?`).
    let operands := f.operandTypes
    -- A byte local (`Zig.Bytes T`) encodes its value, also in a pure function.
    let acc := (byteLocals f).foldl (init := acc) fun acc aid =>
      match operands.instructions[aid]?.bind (ptrChild f.types) with
      | some c => memNamed f.types f.layouts f.errorSetBits acc c
      | none => acc
    -- So does every other value that is carried as its bytes (`RawValues`).
    let acc := (f.raw.insts.filterMap (operands.instructions[·]?) ++ if f.raw.ret then #[f.ret] else #[]).foldl
      (init := acc) (memNamed f.types f.layouts f.errorSetBits)
    -- A Zig ≤0.16 representation `@bitCast` (`Zig.reprCast`) encodes and decodes both sides.
    let acc := operands.insts.foldl (init := acc) fun acc i => match i.op with
      | .bitcast _ a =>
        match operands.valTy? a with
        | some s =>
          if reprCastApplies f.dialect.bitCast f.types s i.ty then
            memNamed f.types f.layouts f.errorSetBits
              (memNamed f.types f.layouts f.errorSetBits acc s (reprCast := true)) i.ty (reprCast := true)
          else acc
        | none => acc
      | _ => acc
    -- `mem0` (emitted when any function uses memory) encodes the globals of every function
    -- (`collectGlobals`), also of a pure one.
    let acc := if memFuncs.isEmpty then acc else
      f.globals.foldl (fun acc g => memNamed f.types f.layouts f.errorSetBits acc g.ty) acc
    if !memFuncs.contains f.name then acc
    else
      f.types.foldl (init := acc) fun acc t => match t with
        | .ptr _ _ c => memNamed f.types f.layouts f.errorSetBits acc c
        | _ => acc

/-- A named type, and its `Zig.Enc` instance if it is in `encNames`. -/
def emitNamed (structNames : Array (String × String)) (encNames : Array String)
    (s : NamedType) : String :=
  let body := emitNamedType structNames s
  if encNames.contains s.zigName then s!"{body}\n\n{emitEnc structNames s}" else body

/-! ## Per-function static context -/

/-- One step from a local to a place inside it: a struct field, or the payload of a union
field. -/
inductive PathStep where
  | field (name : String)
  /-- `union`: the union's Lean name; `getName`/`modifyName`: the field's accessors
  (`FCtx.unionField?`). `fresh`: for a field whose payload a retag leaves undefined (MM-13), the
  helpers that write the whole payload (`set_f`) and one whole field of a struct payload
  (`setField_f`, `none` if the payload is not a struct). `raw`: an `extern` or `packed` union,
  whose `modifyName` is its `set_f`, a whole-field write; the path ends at such a field
  (`Air2Lean/Memory.lean`'s `rawFieldPtrs`). -/
  | ufield (union : String) (getName modifyName : String)
      (fresh : Option (String × Option String) := none) (raw : Bool := false)
  deriving Inhabited

/-- The identity of an executable declaration after loop extraction and body splitting.
Original function identities remain separate from their generated Lean names. A `part` is the
continuation of a statement list from instruction `id` on, or of switch `id`'s cases from
`tail` on (`FCtx.cutPart`). A `prefix` is a statement list's straight-line head from instruction
`id` on, which returns to the rest of the list (`lowerPrefix`). -/
inductive DeclId where
  | function (source : String)
  | loop (source : String) (id : InstId)
  | part (source : String) (id : InstId) (tail : Option Nat)
  | «prefix» (source : String) (id : InstId)
  deriving BEq, DecidableEq, Hashable, Repr

def DeclId.sourceName : DeclId → String
  | .function source | .loop source _ | .part source _ _ | .prefix source _ => source

/-- A definition split off a body: a continuation `part` or a returning `prefix`. -/
def DeclId.isSplit : DeclId → Bool
  | .part .. | .prefix .. => true
  | _ => false

/-- One actual lowered definition, including its source-bound signature and unwrapped body. -/
structure EmittedDecl where
  id : DeclId
  name : String
  params : Array (String × String)
  body : String
  code : String
  refs : Array DeclId
  /-- Its body's weight (`EmittedCode.weight`, `SplitBound`). -/
  weight : Nat
  /-- A `prefix` part's constructor of the function's `Exit`, which carries its live values back
  to the rest of its list (`lowerPrefix`). -/
  resume : Option String := none

/-- Source text and the executable declarations referenced by that exact lowering. References
are accumulated while choosing emitted arms, so discarded continuations contribute nothing. -/
structure EmittedCode where
  code : String
  /-- `none` is opaque code supplied to a code-only rendering API. It cannot authorize a
  declaration graph; full-program emission constructs only known references. -/
  refs : Option (List DeclId)
  /-- The effects of the code's statements and its `do`-nesting depth, which bound the cost of
  compiling the definition that contains it (`SplitBound`). -/
  weight : Nat := 0
  depth : Nat := 0
  /-- The `part` definitions split off this code (`FCtx.cutPart`), callees first. -/
  parts : Array EmittedDecl := #[]
  deriving Inhabited

instance : Coe String EmittedCode := ⟨fun code => { code, refs := none }⟩

def EmittedCode.literal (code : String) : EmittedCode := { code, refs := some [] }

def EmittedCode.withRefs (code : String) (refs : Array DeclId) : EmittedCode :=
  { code, refs := some refs.toList }

def EmittedCode.combine (code : String) (parts : Array EmittedCode) : EmittedCode :=
  { code, refs := (parts.toList.mapM EmittedCode.refs).map List.flatten,
    parts := parts.flatMap (·.parts) }

def EmittedCode.mapCode (f : String → String) (body : EmittedCode) : EmittedCode :=
  { body with code := f body.code }

/-- The code alone, for a code-only rendering: a placeholder if it calls split-off `part`
definitions, which only whole-program emission writes. -/
def EmittedCode.codeOnly (body : EmittedCode) : String :=
  if body.parts.isEmpty then body.code
  else placeholder "a split body (its part definitions need whole-program emission)"

def EmittedCode.declaration (body : EmittedCode) (id : DeclId) (name : String)
    (params : Array (String × String)) (header : String) : Except String EmittedDecl := do
  let some refs := body.refs
    | throw s!"opaque custom code in executable declaration '{name}' has no reference graph"
  pure { id, name, params, body := body.code, code := header ++ body.code, refs := refs.toArray,
         weight := body.weight }

/-- An executable SCC in rendered declaration order. This order does not assert the order
of Lean's indexed induction motives after elaboration. -/
structure DeclGroup where
  members : Array EmittedDecl
  recursive : Bool

/-- The size of one generated definition above which its statement lists are split off into
`<fn>.part<id>` definitions (`FCtx.cutPart`, `docs/generated-code.md` §Split bodies). Lean's
code generator spends time quadratic in the number of effectful statements of one definition
(its first `simp` pass), and its elaborator recurses once per nested `do` block: `weight` bounds
the first (`Rhs.weight`), `depth` the second. The defaults are measured against Lean's default
`maxHeartbeats` (200000) and `maxRecDepth` (512), with margin below the smallest failing shape:
in `Zig.M`/`Zig.MM` a chain of 128 loads (weight 256) fails, 112 (224) passes; in `Zig.CM`, whose
binds cost less, nested ifs of weight about 345 pass and 690 fail; a nesting depth of about 104
passes and 112 fails. Every committed translation is within them (largest weights 107 in `MM`,
459 in `CM`, depth 97) and so is emitted whole.

A recursive declaration group is one `mutual` block of `partial_fixpoint` definitions, which Lean
elaborates and compiles as one command under one heartbeat budget: its definitions do not each
get their own. Its cost is that of one definition of their total weight, not the sum of their
costs (`groupWeight`), and the fixpoint construction adds a cost that grows with the number of
members alone (`groupMembers`). A continuation `part` does not help: it keeps its weight and
joins the block when it tail-calls the group, so a finer split keeps the total and adds members.
So a source group whose block is above either bound is lowered again with the head of each
statement list that calls no group member split off into a `prefix` part (`lowerPrefix`), which
lies outside the block; the block keeps the rest, the code around the recursive calls. A group
still above a bound is rejected (`DeclGroup.overLimit`, `EmitParts.checkGroupLimits`). This is a
conservative over-approximation: the bounds lie below the smallest measured failing shape
(`tests/roadmap/emit-large/measure_groups.py`), and a group between them and that shape may
still compile. -/
structure SplitBound where
  /-- The weight bound in `Zig.M` and `Zig.MM`. -/
  weight : Nat := 200
  /-- The weight bound in `Zig.CM`. -/
  concWeight : Nat := 480
  /-- The nesting bound: no statement is deeper (`EmittedCode.depth`), since a child at this
  depth is split off. -/
  depth : Nat := 97
  /-- The group weight bound: the total weight of a recursive declaration group (one `mutual`
  block) in `Zig.M` and `Zig.MM`. It is independent of `weight`: lowering `weight`
  (`--split-weight`) splits more, but Lean's heartbeat budget for one command stays the same.
  Measured: the smallest failing group weighs 298 (one `MM` member, split in 6 definitions;
  rings of 2, 4, 8 members fail at 314, 336, 376; `Zig.M` rings at 837 or more). -/
  groupWeight : Nat := 256
  /-- The group weight bound in `Zig.CM` (a group with a member in `Zig.CM`). Measured: the
  smallest failing group weighs 608 (a ring of 8 members; 1, 2, 4 members fail at 613, 658,
  628). -/
  groupConcWeight : Nat := 520
  /-- The member bound: the number of definitions of a recursive declaration group. Measured:
  the smallest failing ring of members with one statement has 78 definitions (`Zig.CM`, weight
  770; 84 in `Zig.MM`, 93 in `Zig.M`), and 64 such members pass in each. -/
  groupMembers : Nat := 64
  deriving Inhabited, Repr

/-- A recursive declaration group above a bound of `SplitBound`: the source functions it lowers,
its total weight and member count, and the bounds it was checked against. -/
structure GroupLimit where
  functions : Array String
  weight : Nat
  members : Nat
  weightBound : Nat
  memberBound : Nat

/-- The bound that a recursive declaration group exceeds, if any (`SplitBound`); `conc` says
whether a source function runs in `Zig.CM`. A non-recursive group is a sequence of commands of its own
and is bounded per definition. -/
def DeclGroup.overLimit (group : DeclGroup) (split : SplitBound) (conc : String → Bool) :
    Option GroupLimit := do
  guard group.recursive
  let weight := group.members.foldl (· + ·.weight) 0
  let weightBound :=
    if group.members.any (conc ·.id.sourceName) then split.groupConcWeight else split.groupWeight
  guard (weight > weightBound || group.members.size > split.groupMembers)
  pure { functions := (group.members.toList.map (·.id.sourceName)).eraseDups.toArray, weight,
         members := group.members.size, weightBound, memberBound := split.groupMembers }

structure FCtx where
  types : Array Ty
  structNames : Array (String × String)
  funcNames : Array (String × String)
  /-- `alloc` inst id → its `<Fn>Locals` field name. -/
  allocFields : Array (InstId × String)
  /-- Place (pointer into a local) inst id → its `alloc` and the path from it (`FCtx.places`). -/
  places : Array (InstId × InstId × Array PathStep)
  /-- `block`/`loop` inst id → its declared `ty`. -/
  blockTys : Array (InstId × TyId)
  allInsts : Array Inst
  /-- Branch targets, deduplicated in first-use order. -/
  brT : Array InstId
  /-- Ordinary repeat targets in first-use order; dispatch exits remain separate. -/
  repT : Array InstId
  /-- Actual emitted value uses across the entire function, including nested bodies.
  `none` preserves the scan fallback for bare public expression-emission contexts. -/
  instUses : Option (Std.HashSet InstId) := none
  /-- Membership of actual `br` targets, prepared once for normal and bare contexts.
  `none` lets a public bare `emitStmts` call prepare it before recursive emission. -/
  branchTargetSet : Option (Std.HashSet InstId) := none
  /-- Outward-terminal block certificates from one uniqueness-guarded body traversal.
  Bare contexts default to no certificate; recursive emission does not rescan bodies. -/
  outwardBlocks : Std.HashMap InstId Bool := {}
  retTy : TyId
  /-- The original canonical function, before name mangling or helper extraction. -/
  sourceName : String
  /-- This function's own generated (mangled) name, for naming its extracted loop-body defs
  (`<fnName>.loop<k>`, see `emitLoopDef`). -/
  fnName : String
  /-- This function's generated `<Fn>Locals`/`<Fn>Exit` names, for ascribing nested do-blocks
  (see `FCtx.ascribedDo`). -/
  localsName : String
  exitName : String
  spawnSemantics : SpawnSemantics := .available
  /-- Typed caller execution of each complete capture, including pure slice adapters. -/
  spawnFallbacks : Array (String × EmittedCode) := #[]
  /-- First-match fallback lookup, prepared after assigning `spawnFallbacks`. Public callers
  changing that array must reset this cache to `none`; bare contexts retain array lookup. -/
  spawnFallbackMap : Option (Std.HashMap String EmittedCode) := none
  /-- The function's version and target facts (`Func.dialect`): the `@bitCast` semantics, the
  float ops whose result differs by version (`docs/floats.md` §Per-version differences), the byte
  order of bit-pointer accesses and the architecture of the asm allowlist. -/
  dialect : Dialect
  /-- `Func.ioModel` (`--io-model`). -/
  ioModel : IoModel := .std
  /-- `Func.targetOs`: the trusted OS model's target (`Zig.Os.Target`). -/
  targetOs : String := ""
  /-- This function uses memory (`Air2Lean/Memory.lean`): it returns `Zig.MemM`, and its body
  runs in `Zig.MM`. -/
  mem : Bool
  /-- The names of the functions that use memory. -/
  memFuncs : Array String
  /-- This function reaches a sync op (`Air2Lean/Memory.lean`'s `concFunctions`): it returns
  `Zig.ConcM Tgt`, and its body runs in `Zig.CM Tgt`. -/
  conc : Bool := false
  /-- The names of the concurrent functions. -/
  concFuncs : Array String := #[]
  /-- The program's registry models (`Program.modelNames`): the call of one is a step on shared
  state (`sharedMName`). -/
  models : Array String := #[]
  /-- `Func.openFnTys`: the program's open function types (`docs/interfaces.md`). Nonempty: the
  module declares `Ext`, and every concurrent definition takes `[Ext]`. -/
  openFnTys : Array String := #[]
  /-- `Func.abiCalls`: the C-ABI conversions of the calls that extern declarations bound, and of
  those through a function pointer that such a call converted (`FCtx.convertedCall`). -/
  abiCalls : Array AbiCall := #[]
  /-- This function reaches an OS primitive that takes the OS environment (`envFunctions`): it
  takes `[Zig.Os.HasEnv]`. -/
  osEnv : Bool := false
  layouts : Array Layout
  /-- The `alloc`s whose address escapes: stack blocks, not places. -/
  escaping : Array InstId
  /-- The block of each global of `Func.globals`: its index in the program's globals
  (`emitGlobals`). -/
  globalIds : Array Nat := #[]
  /-- The functions whose address the program takes (`fnRefs`), as `(function type name,
  function name, block)`: an indirect call compares its pointer with these blocks. -/
  fnBlocks : Array (String × String × Nat) := #[]
  /-- The byte locals (`Air2Lean/Memory.lean`'s `byteLocals`): `Locals` fields of type
  `Zig.Bytes T`, the bytes of a value with undefined parts. -/
  byteLocals : Array InstId := #[]
  /-- Each place of a byte local: `(place, alloc, byte offset)`. -/
  bytePlaces : Array (InstId × InstId × Nat) := #[]
  /-- The values that are `Zig.Bytes T` (`Func.raw`). -/
  raw : RawValues := {}
  /-- `--device-contract` was given: `air2lean_device` is declared (L13). -/
  deviceContract : Bool := false
  /-- The device contract (L13): an asm it declares is a device event even when the allowlist
  makes it an environment read (A01). -/
  deviceAsms : Option DeviceContract := none
  /-- The float `div_trunc`s that are the safety-checked lowering of `@divExact`
  (`exactFloatDivs`). -/
  exactFloatDivs : Array InstId := #[]
  /-- The sentinel slicings that a Sema check compares (`sentinelCheckedSlices`). -/
  sentinelChecked : Array InstId := #[]
  /-- The instruction list of the body and of each nested body (`bodyLists`). -/
  bodies : Array (Array Inst) := #[]
  /-- This function is in a recursive call group (`callGroups`): its call depth is not bounded
  by the call graph, so a function that uses memory charges its frame to the stack budget
  (`Zig.enterFrame`, MM-5). -/
  recursive : Bool := false
  /-- The step ticks of this function, as `Sem` charges them (`Program.tickPolicies`). Program
  emission sets it from that table; a context built alone gets the policy of its own flags. -/
  ticks : TickPolicy := TickPolicy.of recursive mem conc
  /-- `some`: the function has `noalias` parameters, or one that has them may call it; the roots
  of the reads and writes of each instruction that can touch memory (`Air2Lean/Noalias.lean`),
  or why the function is rejected. Each such instruction is followed by its `Zig.naMark`. -/
  noalias : Option (Except String Noalias.Marks) := none
  /-- The function has `noalias` parameters: each call opens a scope (`Zig.naEnter`). -/
  naScope : Bool := false
  /-- The bound above which a statement list is split off into a `part` definition. -/
  split : SplitBound := {}
  /-- The source functions of this function's recursive group, when that group's `mutual` block
  is above a group bound (`DeclGroup.overLimit`): each statement list's head that calls none of
  them is split off into a `prefix` part outside the block (`lowerPrefix`). Empty: none. -/
  returning : Array String := #[]
  /-- While lowering a `prefix` part's statements: the instruction it ends after, its `Exit`
  constructor and the values that constructor returns to the rest of the list (`lowerPrefix`). -/
  resumeAfter : Option (InstId × String × List InstId) := none

private def prepareSpawnFallbackMap (fallbacks : Array (String × EmittedCode)) :
    Std.HashMap String EmittedCode :=
  let empty : Std.HashMap String EmittedCode := {}
  fallbacks.foldl (fun lookup (worker, body) =>
    if lookup.contains worker then lookup else lookup.insert worker body) empty

/-- The profile's `error_set_bits` (`Dialect.errorSetBits`), for error storage (`errOp`). -/
def FCtx.errBits (fc : FCtx) : Nat := fc.dialect.errorSetBits

/-- The profile is big endian (`Dialect.bigEndian`): bit-pointer accesses take `.big`. -/
def FCtx.bigEndian (fc : FCtx) : Bool := fc.dialect.bigEndian

/-- The width of the ops of the packed union `tid` if the profile is big endian (`packedUWidth`,
`rawUnionInit`). -/
def FCtx.packedUBigBits (fc : FCtx) (tid : TyId) : Option Nat :=
  if !fc.bigEndian then none else match fc.types[tid]? with
    | some (.union _ "packed" none fields) => (packedUnionBits fc.types fields).map
        (packedUWidth fc.dialect.packedExt · ((fc.layouts[tid]?.bind (·.size)).getD 0))
    | _ => none

/-- `Dialect.arch`: an asm op off the allowlist is a device event (`Op.isDeviceAsm`). -/
def FCtx.targetArch (fc : FCtx) : String := fc.dialect.arch

/-- Prepare the fallback lookup once, preserving the public array's first-match rule. -/
def FCtx.prepareSpawnFallbacks (fc : FCtx) : FCtx :=
  { fc with spawnFallbackMap := some (prepareSpawnFallbackMap fc.spawnFallbacks) }

def FCtx.lowerSpawnFallback (fc : FCtx) (worker : String) : EmittedCode :=
  match fc.spawnFallbackMap with
  | some lookup => lookup[worker]?.getD (EmittedCode.literal "")
  | none => (fc.spawnFallbacks.find? (·.1 == worker)).map (·.2)
      |>.getD (EmittedCode.literal "")

def FCtx.spawnFallback (fc : FCtx) (worker : String) : String :=
  (fc.lowerSpawnFallback worker).code

def FCtx.memberLookup (fc : FCtx) (ty : Ty) : String → String :=
  Air2Lean.memberLookup ty (fc.structNames.map (·.2))
def FCtx.memberName (fc : FCtx) (ty : Ty) (raw : String) : String :=
  fc.memberLookup ty raw
def FCtx.helperName (fc : FCtx) (ty : Ty) (raw : String) : String :=
  Air2Lean.helperName ty raw (fc.structNames.map (·.2))

/-- The profile's pointer width in bits (`Layout.ptrBytes`): 64, or 32 for wasm32. -/
def FCtx.ptrBits (fc : FCtx) : Nat := 8 * ptrBytesOf fc.layouts

/-- The 64-bit runtime name `name`, or its width-parameterized form (`ZigLean/Mem/Width.lean`)
for another pointer width. -/
def FCtx.widthFn (fc : FCtx) (name wide : String) : String :=
  if fc.ptrBits == 64 then name else wide

/-- The `Zig.PtrWidth` term of the profile. -/
def FCtx.ptrWidthTerm (fc : FCtx) : String := if fc.ptrBits == 64 then ".w64" else ".w32"

/-- The right side of a generated `let x ← e`, or a statement `e`, with the effects it costs a
definition (`SplitBound`): one, unless it is a value `pure …`, and one per bind `(← …)` nested
in it. Its producer states them where it writes the code: `val` writes the `pure` itself. -/
structure Rhs where
  code : String
  isPure : Bool := false
  nested : Nat := 0
  deriving Inhabited

/-- The value `e` (`pure e`). -/
def Rhs.val (e : String) (nested : Nat := 0) : Rhs := { code := s!"pure {e}", isPure := true, nested }

/-- An action `e` of the function's monad. -/
def Rhs.act (e : String) (nested : Nat := 0) : Rhs := { code := e, nested }

def Rhs.weight (r : Rhs) : Nat := r.nested + if r.isPure then 0 else 1

/-- The action `f r` around `r`: its nested binds stay, it is no value. -/
def Rhs.wrap (r : Rhs) (f : String → String) : Rhs := .act (f r.code) r.nested

def FCtx.tyOfId (fc : FCtx) (tid : TyId) : Ty := fc.types[tid]!
/-- The item that follows the items of a value of type `tid` made from them alone: the exported
sentinel of an array with one (`arraySentinel?`), nothing otherwise. -/
def FCtx.sentinelItem (fc : FCtx) (tid : TyId) : Array Val :=
  match arraySentinel? fc.types fc.layouts tid with
  | some (some s) => #[s]
  | _ => #[]
def FCtx.emitTyOf (fc : FCtx) (tid : TyId) : String :=
  emitTy (ptrBits := fc.ptrBits) fc.structNames fc.types (fc.tyOfId tid) (pureSlice := !fc.mem)
def FCtx.storageExpr (fc : FCtx) (tid : TyId) (expr : String) (reprOpt : Bool := false) : String :=
  withStorageEnc (ptrBits := fc.ptrBits) (intExt := fc.dialect.intExtOrder?) (order := fc.dialect.orderTerm) fc.structNames fc.types
    fc.errBits tid expr fc.layouts (reprOpt := reprOpt)

/-- `storageExpr` of `r`: under a dictionary binding it is no value `pure …`. -/
def FCtx.storageRhs (fc : FCtx) (tid : TyId) (r : Rhs) (reprOpt : Bool := false) : Rhs :=
  match emitStorageEnc (ptrBits := fc.ptrBits) (intExt := fc.dialect.intExtOrder?) (order := fc.dialect.orderTerm) fc.structNames
      fc.types fc.errBits tid fc.layouts (reprOpt := reprOpt) with
  | none => r
  | some _ => r.wrap (fc.storageExpr tid · (reprOpt := reprOpt))

/-- The dictionary of the bits of the `w`-bit float type `ty` where it is stored as integer words
(`Zig.wordsEncOf`); `none` where the instance of an integer of the width gives its bytes. -/
def FCtx.floatBitsEnc? (fc : FCtx) (ty : TyId) (w : Nat) : Option String :=
  (floatWordArgs? fc.layouts ty w).map fun args => s!"Zig.wordsEncOf {fc.dialect.orderTerm} {w} {args}"

/-- The bytes `enc` of the constant `v` with the exact bits of each NaN constant in it written
over its undefined bits (`nanConstParts`, `docs/floats.md` §NaN in memory); `none` if `v` has no
NaN constant. -/
def FCtx.nanConstBytes? (fc : FCtx) (v : Val) (enc : String) : Option String :=
  let bitsBytes (ty : TyId) (w bits : Nat) := match fc.floatBitsEnc? ty w with
    | none => s!"(Zig.Enc.encode ({bits} : BitVec {w}))"
    | some enc => s!"(({enc}).encode ({bits} : BitVec {w}))"
  match v, nanConstParts fc.types fc.layouts v with
  | _, #[] => none
  -- A NaN constant itself: the bytes of its bits, an integer of its width (same `Enc` size).
  | .float .., #[(_, ty, w, bits)] => some (bitsBytes ty w bits)
  | _, parts => some <| parts.foldl (init := enc) fun acc (off, ty, w, bits) =>
    s!"(Zig.writeBytes ({acc}) {off} {bitsBytes ty w bits})"

/-- The bytes `bytes` of the constant `v` of type `tid` with each `undefined` part of it undefined
(`undefParts`); `none` if a part has no known place, which `Check.lean` rejects. `bytes` has any
filler in their places (`resolveVal`'s `undefFill`). -/
def FCtx.undefPartBytes? (fc : FCtx) (tid : TyId) (v : Val) (bytes : String) : Option String := do
  let parts ← undefParts fc.dialect fc.types fc.layouts tid v
  let order := fc.dialect.orderTerm
  return parts.foldl (init := bytes) fun acc p => match p.bits with
    | none => s!"(Zig.writeBytes ({acc}) {p.off} (Array.replicate {p.size} .undef))"
    | some (o, n) =>
      -- The bits of the host integer, as a store of `undefined` through a bit-pointer
      -- (`Zig.storeUndefBitsOf`) leaves them.
      s!"(let bs := {acc}; Zig.writeBytes bs {p.off} (Zig.ByteOrder.arrange {order} (Zig.writeField \
        (Zig.ByteOrder.arrange {order} (bs.extract {p.off} {p.off + p.size})) {o} (none : Option (BitVec {n})))))"

def FCtx.tyBits (fc : FCtx) (tid : TyId) : Nat := match fc.tyOfId tid with | .int _ b => b | _ => 0
def FCtx.tySigned (fc : FCtx) (tid : TyId) : Bool :=
  match fc.tyOfId tid with | .int s _ => s | _ => false

def FCtx.instTyId (fc : FCtx) (id : InstId) : TyId :=
  (fc.allInsts.find? (·.id == id)).map (·.ty) |>.getD 0

def FCtx.valTy (fc : FCtx) (v : Val) : Ty :=
  match v with
  | .inst id => fc.tyOfId (fc.instTyId id)
  | .int tid _ => fc.tyOfId tid
  | .float tid _ => fc.tyOfId tid
  | .bool _ => .bool
  | .void => .void
  | .func .. => .void
  | .undef tid | .optNull tid | .optSome tid _ | .err tid _ | .errUnionErr tid _
  | .errUnionOk tid _ | .enumTag tid _ | .unionVal tid .. | .agg tid _ | .ptrConst tid ..
  | .ptrNull tid | .ptrOther tid _ | .ptrInt tid _ | .sliceConst tid .. => fc.tyOfId tid

/-- The type ID of `v`; `none` for a constant without a type. -/
def FCtx.valTyId? (fc : FCtx) (v : Val) : Option TyId :=
  match v with
  | .inst id => some (fc.instTyId id)
  | v => v.constTy?

def FCtx.valSigned (fc : FCtx) (v : Val) : Bool := match fc.valTy v with | .int s _ => s | _ => false

def FCtx.isFloatTy (fc : FCtx) (tid : TyId) : Bool :=
  match fc.tyOfId tid with | .float _ => true | _ => false

/-- Is `v`'s type a float? Dispatches the shared ops (`add`/`div`/`min`/`max`/`cmp`/`neg`/…)
between the int and float `ZigLean` functions. -/
def FCtx.isFloat (fc : FCtx) (v : Val) : Bool := match fc.valTy v with | .float _ => true | _ => false

def FCtx.isPtrTy (fc : FCtx) (tid : TyId) : Bool := match fc.tyOfId tid with | .ptr .. => true | _ => false

/-- Is `v`'s type a (non-optional) pointer? A `bitcast` to/from an int (`@intFromPtr`,
`@ptrFromInt`) picks this side by it (M20). -/
def FCtx.isPtr (fc : FCtx) (v : Val) : Bool := match fc.valTy v with | .ptr .. => true | _ => false

/-- `"Rt"` in `compiler-rt` mode (`Dialect.floatSemantics`, which the AIR interpreter `Sem`
selects by as well): the model ops that differ from IEEE on the reference target
(`Zig.Float.divRt`, `fmaRtChk`, …; `docs/floats.md` §`--float-semantics`). -/
def FCtx.rtSuffix (fc : FCtx) : String :=
  match fc.dialect.floatSemantics with | .ieee => "" | .compilerRt => "Rt"

/-- Before 0.16.0, compiler_rt rounded the `f128` square root through `f64` (`sqrt.zig`) and
flushed a subnormal `f128` quotient to zero (`divtf3.zig`). 0.16.0 rounds the square root
correctly, and rounds a subnormal quotient in its own way (`Float.divRt016`). -/
def FCtx.zigBefore016 (fc : FCtx) : Bool := fc.dialect.version.compilerRt == .legacy

/-- `rtSuffix` for the float divisions: `divRt` before 0.16.0, `divRt016` from 0.16.0. -/
def FCtx.divRtSuffix (fc : FCtx) : String :=
  if fc.rtSuffix == "" || fc.zigBefore016 then fc.rtSuffix else "Rt016"

/-- `rtSuffix` for `@mulAdd`: `fmaRt` before 0.17.1, `fmaRt017` (0.17.1's `fma.zig`) from it. -/
def FCtx.fmaRtSuffix (fc : FCtx) : String :=
  if fc.rtSuffix == "" then "" else
  match fc.dialect.version.compilerRt with
  | .legacy | .v016 => fc.rtSuffix
  | .v017 => "Rt017"

/-- The profile targets aarch64 (`Dialect.floatRules`, `docs/floats.md` §Targets): `f80` is
soft-float (`Zig.Float.softF80Chk`, and in `compiler-rt` mode `__divxf3`), and `@mulAdd` on
`f32`/`f64` is the fused instruction (`mulAddExpr`). A legacy profile and the other targets keep
the reference x86_64 rules. -/
def FCtx.aarch64Floats (fc : FCtx) : Bool := fc.dialect.floatRules == .aarch64

/-- A route of a `@mulAdd` (`Dialect.mulAddRoutes?`) as a function term. -/
def FCtx.mulAddRouteFn (fc : FCtx) : MulAddRoute → String
  | .direct rt => s!"Zig.Float.fma{if rt then fc.fmaRtSuffix else ""}Chk"
  | .viaF64 rt => s!"(Zig.Float.viaF64 Zig.Float.fma{if rt then fc.fmaRtSuffix else ""}Chk)"
  | .viaF64MulAdd => "(Zig.Float.viaF64 Zig.Float.mulThenAdd)"

/-- `@mulAdd` on `fmt`-bit floats `a`, `b`, `c` (terms), as a `Result` term (`docs/floats.md`
§Targets, §Routes):

* where the build has several routes (`Dialect.mulAddRoutes?`): `fmaRoutes`, a value only where
  they agree;
* aarch64 `f32`/`f64`, and `f16` on a CPU with `fullfp16`: the fused instruction
  (`fmaFused`/`fmaRtFused`, which delegate `f80`/`f128` to compiler_rt as on every target);
* the reference rule (`fmaChk`/`fmaRtChk`, whose `f16` case rounds through `f32`) elsewhere.

Group C's guard (`…Chk`) applies in both modes; on aarch64 the `f80` operands are guarded by
`softF80Chk` instead. -/
def FCtx.mulAddExpr (fc : FCtx) (fmt : Nat) (a b c : String) : Rhs :=
  match fc.dialect.mulAddRoutes? fmt with
  | some (first, others) =>
    let list := ", ".intercalate (others.map fc.mulAddRouteFn)
    .act s!"Zig.Float.fmaRoutes {fc.mulAddRouteFn first} [{list}] {a} {b} {c}"
  | none =>
    if (if fmt == 16 then fc.dialect.f16MulAdd == .fused else fc.aarch64Floats) then
      .val s!"(Zig.Float.fma{fc.fmaRtSuffix}Fused {a} {b} {c})"
    else .act s!"Zig.Float.fma{fc.fmaRtSuffix}Chk {a} {b} {c}"

/-- Is `v` an `f80` or a vector of `f80`? -/
def FCtx.isF80Val (fc : FCtx) (v : Val) : Bool :=
  match fc.valTy v with
  | .float 80 => true
  | .vector _ c => fc.tyOfId c == .float 80
  | _ => false

/-- The `f80` operands that an op reads through a compiler_rt soft-float routine on aarch64:
every float op except the sign-bit ops (`neg`, `abs`) and the bit reinterpretations. Empty off
aarch64. -/
def FCtx.softF80Reads (fc : FCtx) (op : Op) : Array Val :=
  if !fc.aarch64Floats then #[] else
  let vals := match op with
    | .arith _ _ a b | .div _ a b | .divFloat a b | .minMax _ a b | .cmp _ a b => #[a, b]
    | .floatRound _ a | .sqrt a | .libm _ a | .floatConv a | .intFromFloat _ a | .reduce _ a => #[a]
    | .mulAdd a b c => #[a, b, c]
    | _ => #[]
  vals.filter fc.isF80Val

/-- `op` on `v`, a float or a vector of them, has several native routes (`Dialect.severalRoutes`). -/
def FCtx.severalRoutes (fc : FCtx) (op : HelperOp) (v : Val) : Bool :=
  match fc.valTy v with
  | .float n => fc.dialect.severalRoutes op n
  | .vector _ c => match fc.tyOfId c with | .float n => fc.dialect.severalRoutes op n | _ => false
  | _ => false

/-- `divRtSuffix` for a division of `a`: aarch64 `f80` in `compiler-rt` mode is `__divxf3`
(`Zig.Float.divXf3`, all versions). -/
def FCtx.floatDivSuffix (fc : FCtx) (a : Val) : String :=
  if fc.aarch64Floats && fc.rtSuffix != "" && fc.valTy a == .float 80 then "Xf3"
  else fc.divRtSuffix

/-- The `FloatFmt` term (`.f16` … `.f128`) for the type at `tid`, for the ops whose target format
is not otherwise inferable (`Zig.Float.conv`/`Zig.Float.ofInt`'s explicit `fmt` argument). -/
def FCtx.floatFmtTerm (fc : FCtx) (tid : TyId) : String :=
  match fc.tyOfId tid with
  | .float n => floatFmtCtor n
  | _ => ".f64" -- unreachable: only called on a float-typed instruction result

def FCtx.targetTy (fc : FCtx) (target : InstId) : Ty :=
  match fc.blockTys.find? (·.1 == target) with
  | some (_, t) => fc.tyOfId t
  | none => .void

/-- The lift of a call to a function that uses memory (`Zig.MemM`). -/
def FCtx.callMName (fc : FCtx) : String := if fc.conc then "Zig.callMC" else "Zig.callM"

/-- The lift of a memory operation on state that other threads change and no race check covers (an
allocation, a mapping, their frees, a device event, the call of a registry model). In a concurrent
function a stop comes first (`Zig.ConcM.shared`). -/
def FCtx.sharedMName (fc : FCtx) : String := if fc.conc then "Zig.callSharedC" else "Zig.callM"

/-- A device event (L13) as a statement: the device is shared with every thread (`sharedMName`). -/
def FCtx.deviceStep (fc : FCtx) (term : String) : String :=
  if fc.conc then s!"{fc.sharedMName} ({term})" else term

/-- `v` is a packed struct or union that can hold undetermined bits (`packedHasMask`: a float or
packed-union field, or a packed union). Its `==` (and a `switch` on it) compares bits, through
`Zig.Packed.eq?`: the structure's own equality would compare the model's canonical NaN, or a
packed union's padding bits, which native code does not. -/
def FCtx.packedEqByBits (fc : FCtx) (v : Val) : Bool :=
  match fc.valTyId? v with
  | some t => match fc.tyOfId t with
    | .struct _ "packed" _ | .union _ "packed" none _ => packedHasMask fc.types t
    | _ => false
  | none => false

/-- The `Zig.Result Bool` term of `a == b` (texts) for operands of `v`'s type, if it is compared
by bits (`FCtx.packedEqByBits`); `none`: structural equality. -/
def FCtx.packedEq? (fc : FCtx) (v : Val) (a b : String) : Option String :=
  if fc.packedEqByBits v then some s!"Zig.Packed.eq? {a} {b}" else none

/-- A pointer of any kind but a slice: `==` and `switch` compare it by address (`Zig.ptrEqAddr`, MM-4),
since two pointers with different provenance can have the same address. -/
def addrPtr : Ty → Bool
  | .ptr "slice" .. => false
  | .ptr .. => true
  | _ => false

/-- The value of an instruction of type `void` that binds no name: a `void` block, an asm without
a result output. The environment maps the instruction to this term. -/
def voidValue : String := "()"

/-- The term of the operand `v`. An `undefined` operand is outside the subset
(`checkUndefOperands`) and resolves to a `placeholder`, except under `undefFill`: the value of a
store or global whose undefined parts are written separately (`undefParts`), or that no read observes
(`deadUndefStores`), where `undefined` is filler (`0`, `false`, `default`), and an `undefined`
single/many-item pointer operand: a pointer without an address (`Zig.undefPtr`). An `undefined`
call argument is `callArg`'s. -/
partial def FCtx.resolveVal (fc : FCtx) (env : Array (InstId × String)) (v : Val)
    (undefFill : Bool := false) : String :=
  let resolve (v : Val) := fc.resolveVal env v undefFill
  match v with
  | .inst id => (env.find? (·.1 == id)).map (·.2) |>.getD (placeholder s!"unbound inst {id}")
  | .int tid n =>
    match fc.tyOfId tid with
    | .struct _ "packed" _ | .union _ "packed" none _ =>
      let bits := (packedBits fc.types tid).getD 0
      s!"(Zig.Packed.ofBits {tagLit bits n} : {fc.emitTyOf tid})"
    | _ => tagLit (fc.tyBits tid) n
  | .float tid bits =>
    let n := match fc.tyOfId tid with | .float b => b | _ => 0
    s!"(Zig.Float.ofBits ({bits} : BitVec {n}) : {fc.emitTyOf tid})"
  | .bool b => if b then "true" else "false"
  | .void => "()"
  | .undef tid =>
    match fc.tyOfId tid, undefFill with
    | .int _ b, true => s!"(0#{b})"
    | .bool, true => "false"
    | _, true => "default"
    | .ptr "one" .., false | .ptr "many" .., false => s!"(← {fc.callMName} Zig.undefPtr)"
    | _, false => placeholder "an `undefined` operand"
  | .func name .. => (fc.funcNames.find? (·.1 == name)).map (·.2) |>.getD name
  | .optNull _ => "none"
  | .optSome _ v => s!"(some {resolve v})"
  | .err _ name => name.quote
  | .errUnionErr tid name => s!"(.error {name.quote} : {fc.emitTyOf tid})"
  | .errUnionOk tid p => s!"(.ok {resolve p} : {fc.emitTyOf tid})"
  | .enumTag tid v =>
    let e := fc.emitTyOf tid
    match fc.tyOfId tid with
    | .enum _ tag _ fields =>
      match fields.find? (·.2 == v) with
      | some (f, _) => s!"{e}.{fc.memberName (fc.tyOfId tid) f}"
      | none => s!"({e}.{fc.helperName (fc.tyOfId tid) "mk"} (BitVec.ofInt {fc.tyBits tag} ({v})))"
    | _ => placeholder "an enum constant of another type"
  | .unionVal tid idx p =>
    let u := fc.emitTyOf tid
    match fc.tyOfId tid with
    | .union _ layout none fields =>
      match fields[idx]? with
      | some (_, fty) =>
        fc.storageExpr fty (rawUnionInit u layout ((fc.layouts[tid]?.bind (·.size)).getD 0)
          (resolve p) (fc.emitTyOf fty) (fc.packedUBigBits tid))
      | none => placeholder "a union constant with no such field"
    | .union _ _ _ fields =>
      match fields[idx]? with
      | some (f, fty) =>
        if fc.tyOfId fty == .void then s!"{u}.{fc.memberName (fc.tyOfId tid) f}"
        else s!"({u}.{fc.memberName (fc.tyOfId tid) f} {resolve p})"
      | none => placeholder "a union constant with no such field"
    | _ => placeholder "a union constant of another type"
  | .agg tid elems =>
    let items (xs : Array Val) := vectorLit (xs.map resolve)
    match fc.tyOfId tid with
    -- A sentinel is the last item of the value (`Ty.array`).
    | .array len _ s =>
      s!"({items (elems.extract 0 (len + if s then 1 else 0))} : {fc.emitTyOf tid})"
    -- A vector has no sentinel (`docs/air-json.md`'s `elems`).
    | .vector len _ => s!"((⟨{items (elems.extract 0 len)}⟩) : {fc.emitTyOf tid})"
    | .struct _ _ fields =>
      let fm := fc.memberLookup (fc.tyOfId tid)
      let assigns := (fields.zip elems).toList.map fun ((f, _), e) =>
        s!"{fm f} := {resolve e}"
      s!"(\{ {", ".intercalate assigns} } : {fc.emitTyOf tid})"
    | .tuple _ => tupleLit (elems.map resolve) (some (fc.emitTyOf tid))
    -- The type's only constant (`Json.lean`'s `parseVal`).
    | .ioGroup => "Zig.IoGroup.init"
    | _ => placeholder "an aggregate constant of another type"
  | .ptrConst _ g off =>
    if fc.globalIds[g]! == noGlobalBlock then placeholder "a pointer to a constant without a block"
    else s!"(⟨some {fc.globalIds[g]!}, {off}⟩ : Zig.Ptr)"
  | .ptrNull _ => "Zig.Ptr.null"
  | .ptrOther .. => placeholder "a pointer constant without a global"
  -- An admitted one (`admitIntPtr`): no block, every access `.illegal`.
  | .ptrInt _ addr => s!"(⟨none, {addr}⟩ : Zig.Ptr)"
  | .sliceConst _ p len => s!"(⟨{resolve p}, {resolve len}⟩ : {sliceTyName fc.ptrBits})"

/-- The binds `resolveVal` writes for `v` (`Rhs.nested`): one per `undefined` single/many-item
pointer in it (`Zig.undefPtr`). -/
partial def FCtx.undefPtrBinds (fc : FCtx) (v : Val) : Nat :=
  match v with
  | .undef tid =>
    match fc.tyOfId tid with
    | .ptr "one" .. | .ptr "many" .. => 1
    | _ => 0
  | .agg _ elems => elems.foldl (· + fc.undefPtrBinds ·) 0
  | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => fc.undefPtrBinds v
  | .sliceConst _ p len => fc.undefPtrBinds p + fc.undefPtrBinds len
  | _ => 0

/-- `undefPtrBinds` of the operands `vs`, each written once. -/
def FCtx.operandBinds (fc : FCtx) (vs : Array Val) : Nat := vs.foldl (· + fc.undefPtrBinds ·) 0

def FCtx.resolveCallee (fc : FCtx) (v : Val) : Bool × String :=
  match v with
  | .func name noreturn .. =>
    (noreturn, (fc.funcNames.find? (·.1 == name)).map (·.2) |>.getD name)
  | _ => (false, placeholder "an indirect call")


/-- A right-associated tuple projection, empty for the single-field representation. -/
def tupleProjection (size index : Nat) : String :=
  String.join (List.replicate index ".2") ++ (if index + 1 < size then ".1" else "")

/-- The projection suffix for `struct_field_val s index`. -/
def FCtx.structFieldName (fc : FCtx) (s : Val) (index : Nat) : String :=
  match fc.valTy s with
  | .struct _ _ fields =>
    "." ++ ((fields[index]?).map (fun (n, _) => fc.memberName (fc.valTy s) n) |>.getD s!"fld{index}")
  | .tuple fields => tupleProjection fields.size index
  | _ => if index == 0 then ".1" else ".2"

def FCtx.structFieldNamesFor (fc : FCtx) (ty : Ty) : Array String :=
  match ty with
  | .struct _ _ fields =>
    let fm := fc.memberLookup ty
    fields.map (fun (n, _) => fm n)
  | _ => #[]

/-- The Lean type of `v`. -/
def FCtx.emitValTy (fc : FCtx) (v : Val) : String :=
  emitTy (ptrBits := fc.ptrBits) fc.structNames fc.types (fc.valTy v) (pureSlice := !fc.mem)

def isEnumTy (t : Ty) : Bool := match t with | .enum .. => true | _ => false

/-- The trailing argument of a runtime op whose failure is Sema's panic only in its `_safe` AIR
form (`Zig.Error.ifSafe`): none for the safe form (the default), `(safe := false)` otherwise. -/
def safeArg (safe : Bool) : String := if safe then "" else " (safe := false)"

/-- `@enumFromInt`, `@intFromEnum` (an `intcast` or `bitcast` with an enum on one side), and
`@intCast` between integers. `safe`: the AIR op checks the result (`intcast_safe`,
`bit_cast_safe`), so a failure is its panic; otherwise it is `.illegal`. -/
def FCtx.enumIntCast (fc : FCtx) (safe : Bool) (a : Val) (dstId : TyId) (av : String) : Rhs :=
  let dst := fc.tyOfId dstId
  match fc.valTy a, dst with
  | .enum _ tag _ _, .enum .. =>
    .act s!"Zig.enumOf ({fc.emitTyOf dstId}.{fc.helperName dst "ofInt?"} (Zig.val {fc.tySigned tag} ({fc.emitValTy a}.{fc.helperName (fc.valTy a) "toBits"} {av}))){safeArg safe}"
  | _, .enum .. =>
    -- An unnamed value of an exhaustive enum: `invalidEnumValue` (`.panic`) or `.illegal`.
    .act s!"Zig.enumOf ({fc.emitTyOf dstId}.{fc.helperName dst "ofInt?"} (Zig.val {fc.valSigned a} {av})){safeArg safe}"
  | .enum _ tag _ _, _ =>
    let bits := s!"({fc.emitValTy a}.{fc.helperName (fc.valTy a) "toBits"} {av})"
    if fc.tyOfId tag == dst then .val bits
    else .act s!"Zig.intCast {fc.tySigned tag} {fc.tySigned dstId} {fc.tyBits dstId} {bits}{safeArg safe}"
  | _, _ => .act s!"Zig.intCast {fc.valSigned a} {fc.tySigned dstId} {fc.tyBits dstId} {av}{safeArg safe}"

/-- Zig 0.17's logical-order `@bitCast` (`Air2Lean/BitCast.lean`, `ZigLean/BitCast.lean`) of
`a` (Lean value `av`) to `dst`: the source's logical bits, then the destination made from them,
as a `Zig.Result`. `none` outside that path: ≤0.16 input, identical types, or no array, vector,
enum or `void` on either side (the existing `bitcast` rules then apply). An exhaustive enum
result checks the tag (`Zig.enumOf`): `invalidEnumValue` for 0.17's `bit_cast_safe` (`safe`),
`.illegal` for the unchecked `bit_cast`. -/
def FCtx.logicalBitCastExpr? (fc : FCtx) (safe : Bool) (a : Val) (dst : TyId) (av : String) :
    Option String := do
  let src ← fc.valTyId? a <|> voidConstTy? fc.types a
  unless logicalBitCastApplies fc.dialect.bitCast fc.types src dst do none
  let (s, d) ← (logicalBitCastShapes fc.types src dst).toOption
  -- An enum and exactly its tag type (`@intFromEnum`, `@enumFromInt`-style): the ≤0.16 text
  -- (`enumIntCast`) is already this cast, so 0.16 and 0.17 translations stay identical.
  let tagOf (t : TyId) : Option Ty := match fc.tyOfId t with
    | .enum _ tag _ _ => some (fc.tyOfId tag) | _ => none
  if tagOf src == some (fc.tyOfId dst) || tagOf dst == some (fc.tyOfId src) then none
  let dstTy := fc.emitTyOf dst
  let toBits (v : String) : String := match s with
    | .int _ => s!"pure ({v})"
    | .bool => s!"pure (if {v} then 1#1 else 0#1)"
    | .float _ => s!"Zig.Float.toBits? ({v})"
    -- A packed struct with a float or packed-union field can have undetermined bits.
    | .packed _ => if packedHasMask fc.types src then s!"Zig.Packed.toBits? ({v})"
      else s!"pure (Zig.Packed.toBits ({v}))"
    | .enum .. => s!"pure ({fc.emitTyOf src}.{fc.helperName (fc.tyOfId src) "toBits"} ({v}))"
    | .intLanes true .. => s!"pure (Zig.BitCast.ofLanes ({v}).lanes)"
    | .intLanes false .. => s!"pure (Zig.BitCast.ofLanes ({v}))"
    | .boolLanes true _ => s!"pure (Zig.BitCast.ofBools ({v}).lanes)"
    | .boolLanes false _ => s!"pure (Zig.BitCast.ofBools ({v}))"
    | .value _ => s!"Zig.Packed.toBits? ({v})"
  let fromBits (b : String) : String := match d with
    | .int _ => s!"pure ({b})"
    | .bool => s!"pure ({b} == 1#1)"
    | .float _ => s!"pure (Zig.Float.ofBits ({b}))"
    | .packed _ => s!"Zig.Packed.ofBits? (α := {dstTy}) ({b})"
    | .enum _ signed =>
      s!"Zig.enumOf ({dstTy}.{fc.helperName (fc.tyOfId dst) "ofInt?"} (Zig.val {signed} ({b}))){safeArg safe}"
    | .intLanes true n w => s!"pure ⟨Zig.BitCast.toLanes (n := {n}) (w := {w}) ({b})⟩"
    | .intLanes false n w => s!"pure (Zig.BitCast.toLanes (n := {n}) (w := {w}) ({b}))"
    | .boolLanes true _ => s!"pure ⟨Zig.BitCast.toBools ({b})⟩"
    | .boolLanes false _ => s!"pure (Zig.BitCast.toBools ({b}))"
    | .value _ => s!"Zig.Packed.ofBits? (α := {dstTy}) ({b})"
  -- An integer side needs no conversion; otherwise compose through `BitVec (bits)`.
  let body := match s, d with
    | .int _, _ => fromBits av
    | _, .int _ => toBits av
    | _, _ => s!"(({toBits av} : Zig.Result (BitVec {s.bits})) >>= fun bits => {fromBits "bits"})"
  pure s!"({body} : Zig.Result ({dstTy}))"

/-- The Lean name of a union type, and its field `idx`: the Zig name (in accessor names
`get_f`, `modify_f` or `set_f`, `setTag_f`; `mangleField` for the constructor) and whether it has no
payload. -/
def FCtx.unionField? (fc : FCtx) (uty : Ty) (idx : Nat) : Option (String × String × Bool) :=
  match uty with
  | .union name _ _ fields =>
    let u := (fc.structNames.find? (·.1 == name)).map (·.2) |>.getD name
    (fields[idx]?).map fun (f, fty) => (u, f, fc.tyOfId fty == .void)
  | _ => none

/-- The field of union type `uty` whose tag has the value of the enum constant `tag`. -/
def FCtx.unionFieldOfTag? (fc : FCtx) (uty : Ty) (tag : Val) : Option (String × String × Bool) :=
  match uty, tag with
  | .union _ _ (some tagTy) fields, .enumTag _ v =>
    match fc.tyOfId tagTy with
    | .enum _ _ _ tagFields => do
      let (fname, _) ← tagFields.find? (·.2 == v)
      let idx ← fields.findIdx? (·.1 == fname)
      fc.unionField? uty idx
    | _ => none
  | _, _ => none

/-- The child type of a pointer-typed instruction. -/
def FCtx.pointee (fc : FCtx) (id : InstId) : Ty :=
  match fc.tyOfId (fc.instTyId id) with
  | .ptr _ _ c => fc.tyOfId c
  | t => t

/-- The child type of the pointer `v`. -/
def FCtx.pointeeOf (fc : FCtx) (v : Val) : Ty :=
  match fc.valTy v with
  | .ptr _ _ c => fc.tyOfId c
  | _ => .void

/-- Every place of the function (`Check.lean`): an `alloc` with the empty path, a field pointer
of a place with one more step, a validated parent pointer with the terminal step removed,
a `bitcast` of a place with the same path. -/
def FCtx.computePlaces (fc : FCtx) : Array (InstId × InstId × Array PathStep) :=
  fc.allInsts.foldl (init := #[]) fun acc i =>
    match i.op with
    | .alloc =>
      if fc.escaping.contains i.id || fc.byteLocals.contains i.id then acc
      else acc.push (i.id, i.id, #[])
    | .fieldPtr (.inst b) idx =>
      match acc.find? (·.1 == b) with
      | some (_, root, path) =>
        let base := fc.pointee b
        -- A tuple is nested pairs (`emitTy`): item `idx` of `n` is `.snd` `idx` times, then
        -- `.fst` unless it is the last (`tupleProjection`).
        if let .tuple fs := base then
          let steps := (List.replicate idx (PathStep.field "snd")) ++
            (if idx + 1 < fs.size then [PathStep.field "fst"] else [])
          acc.push (i.id, root, path ++ steps.toArray)
        else
        let step := match base with
          | .struct _ _ fields =>
            PathStep.field ((fields[idx]?).map (fc.memberName base ·.1) |>.getD s!"fld{idx}")
          | .union _ _ tag _ =>
            match fc.unionField? base idx with
            | some (u, f, _) =>
              if tag.isNone then
                .ufield u (fc.helperName base s!"get_{f}") (fc.helperName base s!"set_{f}") (raw := true)
              else
              let fresh := (unionFreshPayload fc.types base idx (fc.structNames.map (·.2))).map fun structFields =>
                (fc.helperName base s!"set_{f}",
                 structFields.map fun _ => fc.helperName base s!"setField_{f}")
              .ufield u (fc.helperName base s!"get_{f}") (fc.helperName base s!"modify_{f}") fresh
            | none => .field s!"fld{idx}"
          | _ => .field s!"fld{idx}"
        -- A tuple is a right-nested `Prod`: field `idx` of `n` is `snd` `idx` times, then
        -- `fst` unless it is the last (`tupleProjection`).
        let steps := match base with
          | .tuple fields =>
            (Array.replicate idx (PathStep.field "snd")) ++
              (if idx + 1 < fields.size then #[PathStep.field "fst"] else #[])
          | _ => #[step]
        acc.push (i.id, root, path ++ steps)
      | none => acc
    | .fieldParentPtr (.inst b) _ =>
      -- The checker proved the exact terminal struct field and result pointee type.
      match acc.find? (·.1 == b) with
      | some (_, root, path) => acc.push (i.id, root, path.pop)
      | none => acc
    | .sliceFieldPtr len (.inst b) =>
      match acc.find? (·.1 == b) with
      | some (_, root, path) => acc.push (i.id, root, path.push (.field (if len then "len" else "ptr")))
      | none => acc
    | .bitcast _ (.inst b) =>
      match acc.find? (·.1 == b) with
      | some (_, root, path) =>
        if samePointee fc.types (fc.instTyId b) i.ty then acc.push (i.id, root, path) else acc
      | none => acc
    | _ => acc

def FCtx.place? (fc : FCtx) (v : Val) : Option (String × Array PathStep) :=
  match v with
  | .inst id => do
    let (_, root, path) ← fc.places.find? (·.1 == id)
    let (_, field) ← fc.allocFields.find? (·.1 == root)
    pure (field, path)
  | _ => none

def FCtx.isPlace (fc : FCtx) (v : Val) : Bool := (fc.place? v).isSome

/-- Every place of a byte local, with its byte offset: the `alloc` at 0, a field pointer at the
field's offset (`byteLocalOk` admits only these). -/
def FCtx.computeBytePlaces (fc : FCtx) : Array (InstId × InstId × Nat) :=
  fc.allInsts.foldl (init := #[]) fun acc i =>
    match i.op with
    | .alloc => if fc.byteLocals.contains i.id then acc.push (i.id, i.id, 0) else acc
    | .fieldPtr (.inst b) idx =>
      match acc.find? (·.1 == b) with
      | some (_, root, off) =>
        let base := (ptrChild fc.types (fc.instTyId b)).getD 0
        acc.push (i.id, root, off + (structFieldOffset? fc.types fc.layouts base idx).getD 0)
      | none => acc
    | _ => acc

/-- A place of a byte local: its `Locals` field and byte offset. -/
def FCtx.bytePlace? (fc : FCtx) (v : Val) : Option (String × Nat) :=
  match v with
  | .inst id => do
    let (_, root, off) ← fc.bytePlaces.find? (·.1 == id)
    let (_, field) ← fc.allocFields.find? (·.1 == root)
    pure (field, off)
  | _ => none

def FCtx.isBytePlace (fc : FCtx) (v : Val) : Bool := (fc.bytePlace? v).isSome

/-- The Lean type of a value of type `tid`: `Zig.Bytes T` if it is carried as its bytes (`raw`). -/
def FCtx.valueLeanTy (fc : FCtx) (tid : TyId) (raw : Bool) : String :=
  if raw then s!"Zig.Bytes ({fc.emitTyOf tid})" else fc.emitTyOf tid

/-- The Lean type of the value of `id`. -/
def FCtx.instLeanTy (fc : FCtx) (id : InstId) : String :=
  fc.valueLeanTy (fc.instTyId id) (fc.raw.insts.contains id)

/-- The Lean type of parameter `k`, of type `tid`. -/
def FCtx.paramLeanTy (fc : FCtx) (k : Nat) (tid : TyId) : String :=
  fc.valueLeanTy tid (fc.raw.params.contains k)

/-- The body monad: `Zig.M` (pure) or `Zig.MM` (uses memory). -/
def FCtx.monad (fc : FCtx) : String :=
  if fc.conc then "Zig.CM Tgt" else if fc.mem then "Zig.MM" else "Zig.M"

/-- The environment binders of a definition, each with a trailing space: `[Ext]` for a
concurrent definition in a module with open interfaces (`docs/interfaces.md`), and
`[Zig.Os.HasEnv]` for one that reaches an OS primitive taking the OS environment
(`envFunctions`). -/
def FCtx.extBinder (fc : FCtx) : String :=
  (if fc.conc && !fc.openFnTys.isEmpty then "[Ext] " else "") ++
    (if fc.osEnv then "[Zig.Os.HasEnv] " else "")

/-- The lift of a call to a pure function (`Zig.Result`). -/
def FCtx.callRName (fc : FCtx) : String :=
  if fc.conc then "Zig.callRC" else if fc.mem then "Zig.callR" else "Zig.call"

/-- The call `term` of the function `name`, lifted to this function's monad. -/
def FCtx.callOf (fc : FCtx) (name term : String) (memCallee : Bool) : String :=
  if fc.concFuncs.contains name then s!"Zig.callC ({term})"
  else if fc.models.contains name then s!"{fc.sharedMName} ({term})"
  else if memCallee then s!"{fc.callMName} ({term})"
  else s!"{fc.callRName} ({term})"

/-- A `Zig.Result` term called from the body. -/
def FCtx.liftR (fc : FCtx) (e : String) : String :=
  s!"{fc.callRName} ({e})"

/-- The payload of the optional type of `v`, where `null` is address 0: a plain pointer or slice
(`?*T`, `?[]T`). An optional C or `allowzero` pointer has a flag byte. -/
def FCtx.addrOpt? (fc : FCtx) (payload : TyId) : Option Ty :=
  match fc.tyOfId payload with
  | t@(.ptr ..) => if nullablePtrTy fc.types fc.layouts payload then none else some t
  | _ => none

/-- `FCtx.addrOpt?` of the type of the operand `v`. -/
def FCtx.addrOptOf? (fc : FCtx) (v : Val) : Option Ty :=
  match fc.valTy v with
  | .optional c => fc.addrOpt? c
  | _ => none

/-- The operand of `Zig.optPtrIsSome` for the optional `o` with the payload type `t`
(`FCtx.addrOpt?`): the optional pointer, or the pointer half of an optional slice. -/
def optAddrTerm (t : Ty) (o : String) : String :=
  if t matches .ptr "slice" .. then s!"({o}.map (·.ptr))" else o

/-- The value at a place, as a term inside a `do` block. -/
def FCtx.loadPlace (fc : FCtx) (v : Val) : String × Nat :=
  match fc.place? v with
  | some (field, path) =>
    path.foldl (init := (s!"(← get).{field}", 1)) fun (e, binds) step =>
      match step with
      | .field f => (s!"({e}).{f}", binds)
      | .ufield u g _ _ _ => (s!"(← {fc.callRName} ({u}.{g} {e}))", binds + 1)
  | none => (placeholder "load through a pointer that is not a place", 0)

/-- `base` with the value `old` at `path` replaced by `new old`. -/
def setPath (path : List PathStep) (new : String → String) (base : String) : String :=
  match path with
  | [] => new base
  | .field f :: rest => s!"\{ {base} with {f} := {setPath rest new s!"({base}).{f}"} }"
  -- An `extern` or `packed` union field: written whole, its old bytes never read. A place
  -- inside the field, or a write that reads the old value, is outside this form
  -- (`Air2Lean/Memory.lean`'s `rawFieldPtrs` makes such a local memory).
  | .ufield u _ set _ true :: rest =>
    if rest.isEmpty && new "a" == new "b" then s!"({u}.{set} ({new "_"}) {base})"
    else placeholder "a write of part of an extern or packed union field to a local"
  | .ufield u _ m fresh _ :: rest =>
    let inner := setPath rest new "x"
    let whole := inner == setPath rest new "y"
    let modify := s!"({u}.{m} (fun {if whole then "_" else "x"} => {inner}) {base})"
    -- A write that defines the whole payload, or one whole field of a struct payload, of a
    -- union whose retag leaves the payload undefined (MM-13).
    match fresh, rest with
    | none, _ => modify
    | some (set, _), _ =>
      if whole then s!"({u}.{set} ({inner}) {base})" else
      match fresh, rest with
      | some (_, some setField), [.field k] =>
        if new "a" == new "b" then s!"({u}.{setField} \"{k}\" (fun x => {inner}) {base})" else modify
      | _, _ => modify

/-- The statement that replaces the value `old` at a place by `new old`. -/
def FCtx.modifyPlace (fc : FCtx) (ptr : Val) (new : String → String) : String :=
  match fc.place? ptr with
  | some (field, path) =>
    s!"modify (fun s => \{ s with {field} := {setPath path.toList new s!"s.{field}"} })"
  | none => placeholder "store through a pointer that is not a place"

/-- The statement that writes `v` to a place. -/
def FCtx.storePlace (fc : FCtx) (ptr : Val) (v : String) : String :=
  fc.modifyPlace ptr fun _ => v

/-! ## Memory (`docs/generated-code.md` §Memory) -/

/-- The alignment of an access through the pointer `v`: its type's `align(N)`. -/
def FCtx.ptrAlign (fc : FCtx) (v : Val) : Nat :=
  ((fc.valTyId? v).bind fun t => fc.layouts[t]?.bind (·.ptrAlign)).getD 1

/-- The op that defines `v`, if `v` is an instruction. -/
def FCtx.opOf? (fc : FCtx) (v : Val) : Option Op :=
  match v with
  | .inst id => (fc.allInsts.find? (·.id == id)).map (·.op)
  | _ => none

/-- The alignment of the pointer type `tid`, or of an optional pointer's child. -/
def FCtx.ptrAlignOf (fc : FCtx) (tid : TyId) : Nat :=
  let t := match fc.tyOfId tid with | .optional c => c | _ => tid
  (fc.layouts[t]?.bind (·.ptrAlign)).getD 1

/-- `Zig.checkAddr … >>= fun _ => ` for `@ptrFromInt` of `n` to the pointer type `tid` (empty
if no address can be illegal): the prefix of the conversion it guards. -/
def FCtx.checkAddr (fc : FCtx) (tid : TyId) (nonNull : Bool) (n : String) : String :=
  let align := fc.ptrAlignOf tid
  if align ≤ 1 && !nonNull then "" else
  s!"Zig.checkAddr {align} {nonNull} ({n}).toNat >>= fun _ => "

/-- The Lean term of an atomic ordering (`Zig.AtomicOrder`). An `unordered` load or store has its
own op without an order, so its term is not used; `Check.lean` rejects any other `unordered` op. -/
def orderTerm : AtomicOrder → String
  | .unordered | .monotonic => "Zig.AtomicOrder.relaxed"
  | .acquire => "Zig.AtomicOrder.acquire"
  | .release => "Zig.AtomicOrder.release"
  | .acqRel => "Zig.AtomicOrder.acqRel"
  | .seqCst => "Zig.AtomicOrder.seqCst"

/-- An atomic op through `ptr` on an enum, a `bool` or a packed struct: the typed op (`Zig.atomicLoadAs`, …, on
the value's `Zig.Packed` bits), not the integer op. -/
def FCtx.atomicTyped (fc : FCtx) (ptr : Val) : Bool :=
  match fc.pointeeOf ptr with
  | .enum .. | .bool | .struct _ "packed" _ => true
  | _ => false

/-- An atomic op through `ptr` on a pointer (`*T`, `?*T`): the pointer op (`Zig.atomicLoadPtrC`,
…, `ZigLean/Conc/PtrAtomic.lean`), whose message keeps the pointer's block. -/
def FCtx.atomicPtr (fc : FCtx) (ptr : Val) : Bool :=
  match fc.valTy ptr with
  | .ptr _ _ c => atomicPtrPointee fc.types fc.layouts c
  | _ => false

/-- The Lean type of the value that the pointer `v` points to. -/
def FCtx.pointeeTy (fc : FCtx) (v : Val) : String := emitTy (ptrBits := fc.ptrBits) fc.structNames fc.types (fc.pointeeOf v)

/-- The byte offset of field `idx` of the struct that the pointer `base` points to. `baseBit`:
the bit offset of `base` if it is a bit-pointer (its address is its host's). -/
def FCtx.fieldOffsetIn (fc : FCtx) (c : TyId) (idx : Nat) (baseBit : Nat := 0) : Nat :=
  match fc.tyOfId c with
  -- A byte-aligned field of a packed struct that is a whole number of bytes: its pointer is
  -- not a bit-pointer, at its byte in the host (`Check.lean`'s `packedFieldPtr?`).
  | .struct _ "packed" fields => (baseBit + packedFieldBit fc.types fields idx) / 8
  -- Every field of a tagged union is its payload.
  | .union _ _ (some tag) fields =>
    ((unionOffsets fc.types fc.layouts tag (fields.map (·.2)) fc.errBits).map (·.2)).getD 0
  -- Every field of an `extern` or `packed` union is at offset 0.
  | .union _ _ none _ => 0
  | _ => (fc.layouts[c]?.bind (·.offsets[idx]?)).getD 0

/-- A bit-pointer type's host integer size in bytes; 0 for every other type. -/
def FCtx.hostSize (fc : FCtx) (ptrTy : TyId) : Nat := (fc.layouts[ptrTy]?.map (·.hostSize)).getD 0

/-- The integer atomic or futex op `name` (`ZigLean/Conc/Call.lean`), or its byte-order form at
`.big` (`ZigLean/Conc/Endian.lean`) for a big-endian profile. -/
def FCtx.atomicFn (fc : FCtx) (name : String) : String :=
  if fc.bigEndian then s!"Zig.{name}Of .big" else s!"Zig.{name}"

/-- The ABI integer that an atomic load or store through `ptr` accesses where the value comes last
in it: a padded integer at big endian (`atomicCell?`). -/
def FCtx.atomicCell? (fc : FCtx) (ptr : Val) : Option (Bool × Nat) := do
  guard fc.bigEndian
  Air2Lean.atomicCell? fc.types fc.layouts (← (fc.valTyId? ptr).bind (ptrChild fc.types))

/-- The bit-pointer access `name` (`ZigLean/Packed.lean`), or its byte-order form at `.big`
(`ZigLean/Endian.lean`) for a big-endian profile. -/
def FCtx.bitsFn (fc : FCtx) (name : String) : String :=
  if fc.bigEndian then s!"Zig.{name}Of .big" else s!"Zig.{name}"

/-- The access `name` (`loadBits`, `storeBits`, `storeUndefBits`) through the bit-pointer type
`ptrTy`, with its byte order, and the size argument of that access: the host's bytes, or the ABI
integer's where that is larger (`extHostSize?`: `Zig.loadBitsExt .big {host}`, …,
`ZigLean/PackedExt.lean`). -/
def FCtx.hostAccess (fc : FCtx) (ptrTy : TyId) (name : String) : String × Nat :=
  let host := fc.hostSize ptrTy
  match extHostSize? fc.dialect fc.layouts ptrTy with
  | some size => (s!"Zig.{name}Ext .big {host}", size)
  | none => (fc.bitsFn name, host)

/-- A bit-pointer type's bit offset in its host; 0 for every other type. -/
def FCtx.bitOffset (fc : FCtx) (ptrTy : TyId) : Nat := (fc.layouts[ptrTy]?.map (·.bitPtrOffset)).getD 0

def FCtx.fieldOffset (fc : FCtx) (base : Val) (idx : Nat) : Nat :=
  match fc.valTy base with
  | .ptr _ _ c => fc.fieldOffsetIn c idx (((fc.valTyId? base).map fc.bitOffset).getD 0)
  | _ => 0

/-- `ptrTy` is a lane pointer into a bit-packed vector (`Layout.laneBitPtr`). -/
def FCtx.laneBitPtr (fc : FCtx) (ptrTy : TyId) : Bool := laneBitPtrTy fc.layouts ptrTy

/-- The byte offset of field `idx` of the struct that the pointer type `ptrTy` points to
(`field_parent_ptr`'s own result type, unlike `fieldOffset`'s operand type). -/
def FCtx.fieldOffsetOfPtrTy (fc : FCtx) (ptrTy : TyId) (idx : Nat) : Nat :=
  match fc.tyOfId ptrTy with
  | .ptr _ _ c => fc.fieldOffsetIn c idx (fc.bitOffset ptrTy)
  | _ => 0

/-- The item type of the slice, many-pointer or array pointer `v`. -/
def FCtx.itemTyId (fc : FCtx) (v : Val) : TyId :=
  ((fc.valTyId? v).bind (itemTy fc.types)).getD 0

/-- The size in bytes of the type `tid` (the exporter's `abi_size`). -/
def FCtx.sizeOf (fc : FCtx) (tid : TyId) : Nat := (fc.layouts[tid]?.bind (·.size)).getD 0

/-- The lane pointer type `ptrTy` into an element-stride vector (`Layout.laneStridePtr`): the byte
offset of its lane's cell from the vector's address, `i * @sizeOf(T)`, and the alignment of that
cell at the pointer's `align(a)`: `gcd a off` (`a` at offset 0). -/
def FCtx.laneCell? (fc : FCtx) (ptrTy : TyId) : Option (Nat × Nat) := do
  let l ← fc.layouts[ptrTy]?
  let i ← if l.laneStridePtr then l.vectorIndex else none
  let off := i * fc.sizeOf ((ptrChild fc.types ptrTy).getD 0)
  pure (off, Nat.gcd (l.ptrAlign.getD 1) off)

/-- The address and alignment of an access through `ptr` (the term `p`): the lane's cell for a
lane pointer into an element-stride vector (`laneCell?`; the pointer is the vector's address),
else `p` at the pointer's `align(N)`. -/
def FCtx.accessAt (fc : FCtx) (ptr : Val) (p : String) : String × Nat :=
  match (fc.valTyId? ptr).bind fc.laneCell? with
  | some (off, align) => (if off == 0 then p else s!"({p}.add {off})", align)
  | none => (p, fc.ptrAlign ptr)

/-- The alignment of an access to an item of `v`: the pointer's `align(N)`, at most the item's own
alignment (item 1 of an `align(8)` pointer to `u32` is only 4-aligned). -/
def FCtx.itemAlign (fc : FCtx) (v : Val) : Nat :=
  Nat.min (fc.ptrAlign v) ((fc.layouts[fc.itemTyId v]?.bind (·.align)).getD 1)

/-- `v` is a slice (not a many-pointer or an array pointer). -/
def FCtx.isSlice (fc : FCtx) (v : Val) : Bool :=
  match fc.valTy v with | .ptr "slice" .. => true | _ => false

/-- A sentinel follows the items of the slice or pointer type `t` (`[:s]T`, `[*:s]T`). -/
def FCtx.tySentinel (fc : FCtx) (t : TyId) : Bool := (fc.layouts[t]?).any (·.sentinel)

/-- The count of the array or vector that the single-item pointer `v` points to, and whether a
sentinel follows its items (`*[n:s]T`). -/
def FCtx.pointeeCount? (fc : FCtx) (v : Val) : Option (Nat × Bool) :=
  match fc.valTy v with
  | .ptr "one" _ c => match fc.tyOfId c with
    | .array n _ sentinel => some (n, sentinel)
    | .vector n _ => some (n, false)
    | _ => none
  | _ => none

/-- The number of items of an operand: the length of a slice, or a number. -/
inductive ItemCount where
  | len (slice : Val)
  | lit (n : Nat)

/-- The item count of the slice, array pointer or vector pointer `v`, and whether a sentinel follows
the items (`[:s]T`, `*[n:s]T`). `none` for a many-item or C pointer: it has no length. -/
def FCtx.count? (fc : FCtx) (v : Val) : Option (ItemCount × Bool) :=
  if fc.isSlice v then some (.len v, (fc.valTyId? v).any fc.tySentinel)
  else (fc.pointeeCount? v).map fun (n, sentinel) => (.lit n, sentinel)

/-- The count `c` as a term (`rv`: the term of an operand). -/
def FCtx.countTerm (fc : FCtx) (rv : Val → String) : ItemCount → String
  | .len v => if v matches .inst _ then s!"{rv v}.len" else s!"({rv v}).len"
  | .lit n => s!"({n} : BitVec {fc.ptrBits})"

/-- `FCtx.count?` as a term, from the term `rv` of `v`. -/
def FCtx.itemCount? (fc : FCtx) (v : Val) (rv : String) : Option (String × Bool) :=
  (fc.count? v).map fun (c, sentinel) => (fc.countTerm (fun _ => rv) c, sentinel)

/-- The item count of the array or vector pointer `a` as the many-item pointer `m`
that `a` was cast to. Its own items, `[*]T` of `*[n]T` (how Sema lowers slicing an array
pointer), have `a`'s count (`FCtx.count?`). Items of another type (a `@ptrCast`, `*[64]u128`
as `[*]u8`) count the whole items of `m` that fit in `a`'s bytes (1024), without a sentinel.
`none` if either size is unknown or `m`'s items have none, and for a pointer to anything but an
array or a vector, which has no count (a header followed by its allocation's other bytes,
`std.heap.ArenaAllocator`'s `BufNode`). -/
def FCtx.castCount? (fc : FCtx) (m a : Val) : Option (ItemCount × Bool) :=
  match fc.valTy m, fc.valTy a with
  | .ptr "many" _ c, .ptr "one" _ arr =>
    let item? := match fc.tyOfId arr with
      | .array _ item _ | .vector _ item => some item
      | _ => none
    match item? with
    | some item =>
      if item == c then fc.count? a
      else match fc.layouts[arr]?.bind (·.size), fc.layouts[c]?.bind (·.size) with
        | some bytes, some (size + 1) => some (.lit (bytes / (size + 1)), false)
        | _, _ => none
    | none => none
  | _, _ => none

/-- What the slicing of `p` (AIR `slice`) slices: the start (none for `0`), and the source's item count with
whether a sentinel follows its items. Sema lowers `x[start..end]` to `slice(ptr_add(base, start), end - start)`,
where `base` is the `slice_ptr` of a slice or an array pointer cast to a many-pointer. Any other many-item
pointer has no count. -/
def FCtx.sliceSource (fc : FCtx) (p : Val) : Option Val × Option (ItemCount × Bool) :=
  let (base, start) := match fc.opOf? p with
    | some (.ptrAdd false b s) => (b, some s)
    | _ => (p, none)
  (start, match fc.opOf? base with
    | some (.slicePtr s) => fc.count? s
    | some (.bitcast _ a) => fc.castCount? base a
    | _ => none)

/-- The items that a slicing to the type `ty` needs beyond its length: a sentinel slicing reads the item at
its end, which must be an item of the source unless the source's own sentinel (`srcSentinel`) is there. -/
def FCtx.sliceExtra (fc : FCtx) (ty : TyId) (srcSentinel : Bool) : Nat :=
  if fc.tySentinel ty && !srcSentinel then 1 else 0

/-- The byte that the emitted code compares with the item at the end of the slicing `id` to the type `ty`.
`none` without a sentinel, and when Sema's own check does it: that one comes after the slicing and panics
first. -/
def FCtx.sentinelCheck? (fc : FCtx) (id : InstId) (ty : TyId) : Option Nat :=
  if fc.sentinelChecked.contains id then none else (fc.layouts[ty]?).bind (·.sentinelByte)

/-- The item count of the source `src` of a copy that is the `slice_ptr` of a slice, as Sema passes one. -/
def FCtx.copyCount? (fc : FCtx) (src : Val) : Option ItemCount :=
  match fc.opOf? src with
  | some (.slicePtr sl) => (fc.count? sl).map (·.1)
  | _ => none

/-- The item pointer and the item count of the slice or array pointer `v`, as terms. -/
def FCtx.itemsOf (fc : FCtx) (v : Val) (rv : String) : String × String :=
  (if fc.isSlice v then s!"{rv}.ptr" else rv,
   ((fc.itemCount? v rv).map (·.1)).getD (placeholder "items of a pointer without a length"))

/-- The bounds check of item `i` of `v` (`slice_elem_val`, `slice_elem_ptr`, `ptr_elem_val`,
`ptr_elem_ptr`): `Zig.checkIndex` of `v`'s item count, `Zig.checkSentinelIndex` if a sentinel
follows the items (Sema's check is then `i ≤ len`). `none` for a many-item or C pointer, which
has no length, and for a constant index in bounds of an array or vector (Sema checked it). -/
def FCtx.indexCheck? (fc : FCtx) (v i : Val) (rv : Val → String) : Option String :=
  let constInBounds := match i, fc.pointeeCount? v with
    | .int _ k, some (n, sentinel) => 0 ≤ k && k < n + (if sentinel then 1 else 0)
    | _, _ => false
  if constInBounds then none
  else (fc.itemCount? v (rv v)).map fun (len, sentinel) =>
    s!"{if sentinel then "Zig.checkSentinelIndex" else "Zig.checkIndex"} {len} {rv i}"

/-- `body` after the bounds check of item `i` of `v` (`FCtx.indexCheck?`): a memory term, or
with `lift` a term of the function's monad, which then lifts the check (`FCtx.callMName`). -/
def FCtx.guardIndex (fc : FCtx) (v i : Val) (rv : Val → String) (body : Rhs)
    (lift : Bool := false) : Rhs :=
  match fc.indexCheck? v i rv with
  | some check => body.wrap fun b => if lift then s!"{fc.callMName} ({check}) >>= fun _ => {b}"
    else s!"{check} >>= fun _ => {b}"
  | none => body

/-- `v` is a pointer to memory: not a place. -/
def FCtx.isMemPtr (fc : FCtx) (v : Val) : Bool :=
  !fc.isPlace v && !fc.isBytePlace v && match fc.valTy v with | .ptr .. => true | _ => false

/-- `v`'s type is a C/allowzero pointer (address zero is a value). -/
def FCtx.nullableVal (fc : FCtx) (v : Val) : Bool :=
  (fc.valTyId? v |>.map (nullablePtrTy fc.types fc.layouts)).getD false

/-- `t` is an ordinary optional single/many pointer (`?*T`, `?[*]T`), `Option Zig.Ptr`. -/
def FCtx.isOptScalarPtr (fc : FCtx) (t : Ty) : Bool := optScalarPtr fc.types t

/-- Sema's shift-amount safety check of this shift's own `count` against the width `w` guards
the shift instruction `shift`. The check is a safety check (`Inst.safetyCheck?`) of
`count < w` with the `shiftRhsTooBig` panic handler.
It guards the shift in two places of the shift's own instruction list:

* before it (`<<`): control reaches the instructions after the block only through its true
  branch, so the shift runs with `count < w`;
* right after it, with only the comparison between (`>>`): the out-of-range result is LLVM
  poison that nothing uses before the panic.

A check anywhere else in the function (another scope, another branch, later with other
instructions between) does not guard this shift
(`docs/architecture-audit/2026-11-26-shift-count-guard.md`). The comparison is the unsigned
one, and the shift reads the same number, only because the checker requires an unsigned count
(`CheckCtx.checkShiftCount`). -/
def FCtx.shiftCountGuarded (fc : FCtx) (shift : InstId) (count : Val) (w : Nat) : Bool :=
  let isCompare (op : Op) : Bool := match op with
    | .cmp .lt x (.int _ k) => x == count && k == w
    | _ => false
  let guards (i : Inst) : Bool := i.safetyCheck?.any fun check =>
    check.member == "shiftRhsTooBig" && (fc.opOf? check.ok).any isCompare
  fc.bodies.any fun body => (body.findIdx? (·.id == shift)).any fun k =>
    (body.extract 0 k).any guards ||
      -- The shift first (`>>`): nothing but the comparison is between it and the check.
      ((withoutDebug (body.extract (k + 1) body.size)).find? (!isCompare ·.op)).any guards

/-- `v` is a volatile pointer (L13: a device access with `--device-contract`). -/
def FCtx.isVolatileVal (fc : FCtx) (v : Val) : Bool :=
  (fc.valTyId? v |>.map (volatilePtrTy fc.types fc.layouts)).getD false

/-- The item pointer function for the index `i` of the pointer `base` (`sub`: items before it). The
offset of a C pointer is signed (`Zig.Ptr.elemSigned`, any width); a constant index that is
nonnegative as signed is the unsigned one. -/
def FCtx.itemPtrFn (fc : FCtx) (base i : Val) (sub : Bool := false) : String :=
  let nonneg := match i with
    | .int _ k => 0 ≤ k && k < 2 ^ (fc.ptrBits - 1)
    | _ => false
  if ((fc.valTyId? base).any (cPtrTy fc.types)) && !nonneg then
    if sub then "elemSubSigned" else "elemSigned"
  else if sub then fc.widthFn "elemSub" "elemSubOf" else fc.widthFn "elem" "elemOf"

/-- A derived pointer: the projection `project` (a `Ptr → Ptr` term such as `·.add off` or an
item projection `FCtx.itemPtrFn`) of the pointer `base`, whose term is `p`, with result type `result`. It is
`Zig.ptrProject` (`getelementptr inbounds`: `.illegal` unless base and result are in bounds of
the base's block; MM-3), and the base itself for a constant offset 0 (`zero`; no instruction
natively). From a C/allowzero base whose result the compiler types as a nonnullable pointer
(Zig ≤0.15 `struct_field_ptr`) it is `Zig.ptrProjectNonnull`: address zero is also illegal. From a
volatile base under `--device-contract` it is `Zig.ptrProjectDevice`: formed inside the declared
register window (L13, DEV-01). Without a contract, forming a volatile pointer is address metadata
only (`CheckCtx.checkVolatile`) and no `air2lean_device` exists: MM-3's `ptrProject`. -/
def FCtx.projectExpr (fc : FCtx) (base : Val) (result : TyId) (p project : String)
    (zero : Bool := false) : Rhs :=
  let nonnull := fc.nullableVal base && !nullablePtrTy fc.types fc.layouts result
  if zero && !nonnull then .val p
  else if !zero && fc.deviceContract && fc.isVolatileVal base then
    .act s!"{fc.callMName} (Zig.ptrProjectDevice {deviceDefName} {p} ({project}))"
  else if nonnull then .act s!"{fc.callMName} (Zig.ptrProjectNonnull {p} ({project}))"
  else .act s!"{fc.callMName} (Zig.ptrProject {p} ({project}))"

/-- The pointer `base`, whose term is `p`, with result type `result` and unchanged address
(`array_to_slice`, `optional_payload_ptr`). From a C/allowzero base to a nonnullable result
address zero is `.illegal`, as in a `bitcast` between the two types (`Zig.ptrRequireNonNull`). -/
def FCtx.sameAddrExpr (fc : FCtx) (base : Val) (result : TyId) (p : String) : Rhs :=
  if fc.nullableVal base && !nullablePtrTy fc.types fc.layouts result then
    .act s!"{fc.callMName} (Zig.ptrRequireNonNull {p})"
  else .val p

/-- Bind the exact pointee's dictionary at a memory boundary. -/
def FCtx.pointeeStorageExpr (fc : FCtx) (ptr : Val) (expr : String) : String :=
  match (fc.valTyId? ptr).bind (ptrChild fc.types) with
  | some tid => fc.storageExpr tid expr
  | none => expr

/-- The bit width of `ptr`'s integer pointee (a device register access). -/
def FCtx.pointeeBits (fc : FCtx) (ptr : Val) : Nat :=
  ((fc.valTyId? ptr).bind (ptrChild fc.types)).map fc.tyBits |>.getD 0

/-- A load through a pointer to memory. -/
def FCtx.loadMem (fc : FCtx) (ptr : Val) (p : String) : String :=
  match fc.valTyId? ptr with
  | some t =>
    if fc.hostSize t != 0 then
      let (f, size) := fc.hostAccess t (if fc.laneBitPtr t then "loadLane" else "loadBits")
      s!"{f} ({fc.pointeeTy ptr}) {size} {fc.ptrAlign ptr} \
        {fc.bitOffset t} {p}"
    else
      let (p, align) := fc.accessAt ptr p
      fc.pointeeStorageExpr ptr s!"Zig.load ({fc.pointeeTy ptr}) {align} {p}"
  | none => s!"Zig.load ({fc.pointeeTy ptr}) {fc.ptrAlign ptr} {p}"

/-- The value of `v` is `Zig.Bytes T`, the bytes of a value that can have undefined parts. -/
def FCtx.isRaw (fc : FCtx) (v : Val) : Bool :=
  match v with
  | .inst x => fc.raw.insts.contains x
  | _ => false

/-- The value `v` of type `tid` as its bytes (`Zig.Bytes T`): those that `v` is carried as, or the
encoding of `v` with each `undefined` part undefined (`undefPartBytes?`) and the bytes of each
operand carried as bytes copied to its place (`madeParts?`: `v` can be an optional, error union,
union or aggregate that an instruction makes of its operands, `Op.madeValue?`). -/
def FCtx.rawBytes (fc : FCtx) (env : Array (InstId × String)) (tid : TyId) (v : Val) : String :=
  if fc.isRaw v then fc.resolveVal env v else
  let raw := ((madeParts? fc.types fc.layouts fc.errBits v).getD #[]).filter (fc.isRaw <| .inst ·.1)
  -- Filler in the undefined parts and the places of the operands carried as bytes.
  let fill (e : Val) : Val := if fc.isRaw e then .undef ((fc.valTyId? e).getD tid) else e
  let filled := match v with
    | .optSome t e => .optSome t (fill e)
    | .errUnionOk t e => .errUnionOk t (fill e)
    | .unionVal t k e => .unionVal t k (fill e)
    | .agg t elems => .agg t (elems.map fill)
    | v => v
  let enc := s!"(Zig.Enc.encode ({fc.resolveVal env filled (undefFill := true)} : {fc.emitTyOf tid}))"
  match fc.undefPartBytes? tid v ((fc.nanConstBytes? v enc).getD enc) with
  | none => placeholder "a value with an undefined part of an unknown place"
  | some bytes => fc.storageExpr tid <| raw.foldl (init := bytes) fun acc (x, t, off) =>
    s!"(Zig.Bytes.copy (β := {fc.emitTyOf t}) {acc} {off} {fc.resolveVal env (.inst x)})"

/-- The value of `inst` that `term`, a `Zig.Result` of its bytes, gives: the bytes, or the value
decoded from them. -/
def FCtx.rawPart (fc : FCtx) (inst : Inst) (term : String) : Rhs :=
  if fc.raw.insts.contains inst.id then .act (fc.liftR term)
  else .act (fc.liftR (fc.storageExpr inst.ty
    s!"{term} >>= fun bs => Zig.Bytes.get ({fc.emitTyOf inst.ty}) bs 0"))

/-- The declared error set of the error set type `tid`, an `Option Zig.ErrorDomain` term. -/
def FCtx.errorDomain (fc : FCtx) (tid : TyId) : String :=
  match fc.tyOfId tid with
  | .errorSet (some names) => s!"(some {emitErrorDomain names})"
  | _ => "none"

/-- The optional `a`, carried as its bytes, as a `Zig.Result` of an `Option` of its payload's
bytes. -/
def FCtx.rawOption (fc : FCtx) (env : Array (InstId × String)) (a : Val) : String :=
  match (fc.valTyId? a).bind (flaggedOptional? fc.types fc.layouts) with
  | some c => s!"Zig.Bytes.option (α := {fc.emitTyOf c}) {fc.sizeOf c} {fc.resolveVal env a}"
  | none => placeholder "an optional without a flag carried as bytes"

/-- The error union `a`, carried as its bytes, as a `Zig.Result` of an `Except` of its payload's
bytes. -/
def FCtx.rawErrUnion (fc : FCtx) (env : Array (InstId × String)) (a : Val) : String :=
  match fc.valTy a, (fc.valTyId? a).bind (errUnionPart? fc.types fc.layouts fc.errBits) with
  | .errorUnion set _, some (c, size, align, _, _) =>
    s!"Zig.Bytes.errUnion (α := {fc.emitTyOf c}) {fc.errBits} {fc.errorDomain set} {size} {align} \
      {fc.resolveVal env a}"
  | _, _ => placeholder "an error-union op on another type carried as bytes"

/-- The tag of the variant `k` of the tagged union `tid` as a term, with the tag's type and the byte
offsets of the tag and the payload. -/
def FCtx.unionVariant? (fc : FCtx) (tid : TyId) (k : Nat) : Option (String × TyId × Nat × Nat) := do
  let .union _ _ (some tag) fields := fc.tyOfId tid | none
  let .enum _ _ _ members := fc.tyOfId tag | none
  let (name, _) ← fields[k]?
  let (_, value) ← members.find? (·.1 == name)
  let (to, po) ← unionOffsets fc.types fc.layouts tag (fields.map (·.2)) fc.errBits
  some (fc.resolveVal #[] (.enumTag tag value), tag, to, po)

/-- Field `k` of the struct, tuple or union `s`, carried as its bytes, as a `Zig.Result` of the
field's bytes. A tagged union's variant must be the active one. -/
def FCtx.rawField (fc : FCtx) (env : Array (InstId × String)) (s : Val) (k : Nat) : String :=
  let sty := (fc.valTyId? s).getD fc.types.size
  match fieldPart? fc.types fc.layouts fc.errBits sty k with
  | none => placeholder "a field without a known place"
  | some (t, off) =>
    let bs := fc.resolveVal env s
    match fc.unionVariant? sty k with
    | some (tag, tagTy, to, _) => fc.storageExpr tagTy
      s!"Zig.Bytes.variant ({fc.emitTyOf t}) {bs} {tag} {to} {off} {fc.sizeOf t}"
    | none => s!"pure (Zig.Bytes.part ({fc.emitTyOf t}) {bs} {off} {fc.sizeOf t})"

/-- How a copy of a value of type `tid` copies its bytes from memory (`Zig.Bytes.Copy`): part by
part, so that an undefined part stays undefined and every other one is the value read. -/
partial def FCtx.copyTerm (fc : FCtx) (tid : TyId) : String :=
  let leaf := s!"({fc.storageExpr tid s!"Zig.Bytes.Copy.leaf ({fc.emitTyOf tid})"})"
  let part := fc.copyTerm
  let fields (parts : Array (TyId × Nat)) : String :=
    let parts := parts.map fun (t, off) => s!"({off}, {fc.sizeOf t}, {part t})"
    s!"(Zig.Bytes.Copy.fields {fc.sizeOf tid} [{", ".intercalate parts.toList}])"
  match fc.tyOfId tid with
  | .array .. => match itemPart? fc.types fc.layouts tid with
    | some (c, n, size) => s!"(Zig.Bytes.Copy.items {n} {size} {part c})"
    | none => leaf
  | .struct _ _ fs => ((aggParts? fc.types fc.layouts tid fs.size).map fields).getD leaf
  | .tuple fs => ((aggParts? fc.types fc.layouts tid fs.size).map fields).getD leaf
  | .optional _ => match flaggedOptional? fc.types fc.layouts tid with
    | some c => s!"(Zig.Bytes.Copy.option {fc.sizeOf tid} {fc.sizeOf c} {part c})"
    | none => leaf
  | .errorUnion set _ => match errUnionPart? fc.types fc.layouts fc.errBits tid with
    | some (c, size, align, _, _) => s!"(Zig.Bytes.Copy.errUnion {fc.errBits} {fc.errorDomain set} \
        {fc.sizeOf tid} {size} {align} {part c})"
    | none => leaf
  | .union _ _ (some tag) fs =>
    let variants := fs.zipIdx.filterMap fun ((_, t), k) => (fc.unionVariant? tid k).map (t, ·)
    match variants[0]? with
    | some (_, _, _, to, po) =>
      -- A tag without a variant has no payload; a `noreturn` payload has no value.
      let arms := variants.foldr (init := "(0, Zig.Bytes.Copy.fields 0 [])") fun (t, name, _) rest =>
        s!"if t = {name} then ({if uninhabitedTy fc.types t then 0 else fc.sizeOf t}, \
          {if uninhabitedTy fc.types t then "fun _ _ => throw .illegal" else part t}) else {rest}"
      s!"({fc.storageExpr tag s!"Zig.Bytes.Copy.tagged ({fc.emitTyOf tag}) {fc.sizeOf tid} {to} {po} \
        fun t => {arms}"})"
    | none => leaf
  | _ => leaf

/-- The value of type `tid` at the pointer `ptr`, not decoded: the bytes of a byte local, or a copy
of the bytes in memory (`Zig.loadCopy`), an action (`true`). Each has one bind. -/
def FCtx.loadRaw (fc : FCtx) (env : Array (InstId × String)) (ptr : Val) (tid : TyId) :
    String × Bool :=
  match fc.bytePlace? ptr with
  | some (field, off) =>
    if fc.bytePlaces.any fun (p, root, _) => p == root && ptr.isInst p then
      (s!"(← get).{field}", false)
    else (s!"(Zig.Bytes.part ({fc.emitTyOf tid}) (← get).{field} {off} {fc.sizeOf tid})", false)
  | none => (s!"{fc.callMName} (Zig.loadCopy ({fc.emitTyOf tid}) {fc.sizeOf tid} {fc.ptrAlign ptr} \
      {fc.resolveVal env ptr} {fc.copyTerm tid})", true)

/-- A call argument. A pure callee gets the items of a `[]const T` argument (`Zig.readSlice`).
Parameter `param` (`(callee, index)`) of type `Zig.Bytes T` gets the bytes (`rawBytes`). Another
argument with undefined parts, which no callee reads (`Check.lean`'s `undefArgIssues`), is
`Zig.undefArg`, of whatever type the callee's parameter has. -/
def FCtx.callArg (fc : FCtx) (env : Array (InstId × String)) (memCallee : Bool) (a : Val)
    (param : Option (String × Nat) := none) : String × Nat :=
  if param.any fc.raw.args.contains then (fc.rawBytes env ((fc.valTyId? a).getD 0) a, 0)
  else if fc.isRaw a || a.hasUndefExcept (admitsUndefPtr fc.types) then
    ("Zig.undefArg", 0)
  else if fc.mem && !memCallee && fc.isSlice a then
    let item := emitTy (ptrBits := fc.ptrBits) fc.structNames fc.types (fc.tyOfId (fc.itemTyId a))
    (s!"(← {fc.callMName} ({fc.storageExpr (fc.itemTyId a) s!"{fc.widthFn "Zig.readSlice" "Zig.readSliceOf"} ({item}) {fc.itemAlign a} {fc.resolveVal env a}"}))",
      1 + fc.undefPtrBinds a)
  else (fc.resolveVal env a, fc.undefPtrBinds a)

/-- The call arguments `args` (`callArg`) and the binds nested in them. -/
def FCtx.callArgs (fc : FCtx) (env : Array (InstId × String)) (memCallee : Bool) (args : Array Val) :
    String × Nat :=
  let xs := args.map (fc.callArg env memCallee)
  (String.intercalate " " (xs.map (·.1)).toList, xs.foldl (· + ·.2) 0)

/-- A call of a trusted OS model (`checkOsCall`), lifted into the function's monad: a `MemM`
model (`Zig.Os.<fn> <target> args…`, a packed `prot`/`flags` argument as its bits) through
`sharedMName` for the page mappings and `callMName` for the rest, a scheduler op (`OsFn.sync`, a
`ConcM` model) through `Zig.callC`. -/
def FCtx.osCall (fc : FCtx) (env : Array (InstId × String)) (fn : OsFn) (args : Array Val) : String :=
  let rv := fc.resolveVal env
  let arg (i : Nat) : String := rv (args[i]?.getD .void)
  let bits (i : Nat) : String := s!"(Zig.Packed.toBits {arg i})"
  let target := match fc.targetOs with
    | "macos" => "Zig.Os.Target.macos"
    | "linux" => "Zig.Os.Target.linux"
    | os => placeholder s!"an OS model for target OS '{os}'"
  let mem (term : String) := s!"{if fn.shared then fc.sharedMName else fc.callMName} ({term})"
  -- An `enum(u32)` argument (`clockid_t`) as its bits.
  let enumBits (i : Nat) : String :=
    let a := args[i]?.getD .void
    s!"({fc.emitValTy a}.{fc.helperName (fc.valTy a) "toBits"} {arg i})"
  -- The OS environment of an `OsFn.env` model: the definition's `[Zig.Os.HasEnv]` instance.
  let osEnv := "Zig.Os.HasEnv.env"
  -- The target's futex ABI (byte order, errno numbering), written unless it is the default.
  let abi := (fc.dialect.linuxAbiArg?.map (" " ++ ·)).getD ""
  match fn with
  | .mmap =>
    let prot := if fc.dialect.version.mmapProtIsU32 then arg 2 else bits 2
    mem s!"Zig.Os.mmap {target} {arg 0} {arg 1} {prot} {bits 3} {arg 4} {arg 5}"
  | .munmap => mem s!"Zig.Os.munmap {target} {arg 0}"
  | .mremap => mem s!"Zig.Os.mremap {target} {arg 0} {arg 1} {arg 2} {bits 3} {arg 4}"
  | .schedYield => "Zig.callC Zig.Os.Linux.sched_yield"
  | .cSchedYield => "Zig.callC Zig.Os.Darwin.sched_yield"
  | .cErrno => mem "Zig.Os.Darwin.__error"
  | .cErrnoLinux => mem "Zig.Os.Linux.__errno_location"
  | .cGetaffinity => mem s!"(BitVec.setWidth 32) <$> Zig.Os.Linux.sched_getaffinity {osEnv} {arg 0} {arg 1} {arg 2}"
  | .clockGettime => s!"Zig.callC (Zig.Os.Linux.clock_gettime {osEnv} {enumBits 0} {arg 1})"
  | .cClockGettime => s!"Zig.callC (Zig.Os.Darwin.clock_gettime {osEnv} {enumBits 0} {arg 1})"
  | .futex4 => s!"Zig.callC (Zig.Os.Linux.futex_4arg {arg 0} {bits 1} {arg 2} {arg 3}{abi})"
  | .futexWaitRaw => s!"Zig.callC (Zig.Os.Linux.futex_4arg {arg 0} {arg 1} {arg 2} {arg 3}{abi})"
  | .ulockWait2 =>
    s!"Zig.callC (Zig.Os.Darwin.__ulock_wait2 {bits 0} {arg 1} {arg 2} {arg 3} {arg 4})"
  | .ulockWait => s!"Zig.callC (Zig.Os.Darwin.__ulock_wait {bits 0} {arg 1} {arg 2} {arg 3})"
  | .futex3 => s!"Zig.callC (Zig.Os.Linux.futex_3arg {arg 0} {bits 1} {arg 2}{abi})"
  | .futexWakeRaw => s!"Zig.callC (Zig.Os.Linux.futex_3arg {arg 0} {arg 1} {arg 2}{abi})"
  | .ulockWake => s!"Zig.callC (Zig.Os.Darwin.__ulock_wake {bits 0} {arg 1} {arg 2})"
  | .unfairLock => s!"Zig.callC (Zig.Os.Darwin.os_unfair_lock_lock {arg 0})"
  | .unfairUnlock => s!"Zig.callC (Zig.Os.Darwin.os_unfair_lock_unlock {arg 0})"
  | .unfairTryLock => s!"Zig.callC (Zig.Os.Darwin.os_unfair_lock_trylock {arg 0})"

/-- The `Tgt` constructor of the `Io.async` task of the worker with generated name `worker`. -/
def futureCtorName (worker : String) : String := mangleField s!"{plainName worker}_future"

/-- The `Tgt` constructor of an `Io.Group` task of the worker with generated name `worker`. -/
def groupCtorName (worker : String) : String := mangleField s!"{plainName worker}_task"

/-- The `spawnFallbacks` key of the caller's eager execution of an `Io.async` task. -/
def futureEagerKey (worker : String) : String := s!"future:{worker}"

/-- A sync op of the thread model (`ZigLean/Conc/Call.lean`), a `Zig.CM Tgt` term. `.spawn`:
`callee`'s `spawnFn` (its `comptime_fn`) names the spawned function, a constructor of the
program's `Tgt` (`emitTgt`); `args[1]` is the complete by-value captured tuple. Zero
fields use `Unit`, one field keeps the historical scalar representation, and multiple
fields form a right-associated product. Dispatch applies each field in source order. `.join`, `.detach`: `args[0]` is the `Thread` handle. -/
def FCtx.lowerThreadCall (fc : FCtx) (env : Array (InstId × String)) (fn : ThreadFn) (callee : Val)
    (args : Array Val) (ret : TyId := 0) : EmittedCode :=
  let rv := fc.resolveVal env
  match fn with
  | .spawn =>
    let spawnFn := match callee with | .func _ _ sf => sf.getD "" | _ => ""
    let target := (fc.funcNames.find? (·.1 == spawnFn)).map (·.2) |>.getD spawnFn
    let op := if fc.spawnSemantics == .fallible then "spawnWithPolicyC .fallible" else "spawnC"
    EmittedCode.literal s!"Zig.{op} (Tgt.{target} {rv (args[1]?.getD .void)})"
  | .join => EmittedCode.literal s!"Zig.joinC {rv (args[0]?.getD .void)}"
  | .detach => EmittedCode.literal s!"Zig.detachC {rv (args[0]?.getD .void)}"
  -- `Io.futex*(io, ptr, value)` (the `comptime T` argument is not a runtime argument).
  | .futexWait => EmittedCode.literal s!"{fc.atomicFn "futexWaitCancelableC"} {String.intercalate " " (args.toList.map rv)}"
  | .futexWaitU => EmittedCode.literal s!"{fc.atomicFn "futexWaitC"} {String.intercalate " " (args.toList.map rv)}"
  | .futexWake => EmittedCode.literal s!"Zig.futexWakeC {String.intercalate " " (args.toList.map rv)}"
  -- `Io.Group.async(g, io, args)`: the task is `callee`'s `spawnFn`, its target `Tgt.<worker>_task`
  -- (`emitTgtWithStorage`). `async` is an oracle choice under every policy (a thread, the caller,
  -- deferred), so it always gets the task's caller execution; `concurrent` gets a thread unless the
  -- policy is fallible.
  | .groupAsync | .groupConcurrent =>
    let spawnFn := match callee with | .func _ _ sf => sf.getD "" | _ => ""
    let target := (fc.funcNames.find? (·.1 == spawnFn)).map (·.2) |>.getD spawnFn
    let group := rv (args[0]?.getD .void)
    let capture := rv (args[2]?.getD .void)
    let policy := if fc.spawnSemantics == .fallible then ".fallible" else ".available"
    let op := if fn == .groupAsync then s!"groupAsyncWithPolicyC {policy}"
      else if fc.spawnSemantics == .fallible then "groupConcurrentWithPolicyC .fallible"
      else "groupConcurrentC"
    let fallback := if fn == .groupAsync then
      (fc.lowerSpawnFallback spawnFn).mapCode fun body => s!" (({body}) {capture})"
      else EmittedCode.literal ""
    fallback.mapCode fun body =>
      s!"Zig.{op} {group} {rv (args[1]?.getD .void)} \
        (Tgt.{groupCtorName target} {group} {capture}){body}"
  | .groupAwait => EmittedCode.literal s!"Zig.groupAwaitC {rv (args[0]?.getD .void)} {rv (args[1]?.getD .void)}"
  | .groupCancel => EmittedCode.literal s!"Zig.groupCancelC {rv (args[0]?.getD .void)} {rv (args[1]?.getD .void)}"
  -- `Io.async(io, args)`: the task is `callee`'s `spawnFn`, its target `Tgt.<worker>_future`
  -- (`emitTgtWithStorage`); `ret` is the `Io.Future(T)` type (`docs/futures.md`).
  | .futureAsync =>
    let spawnFn := match callee with | .func _ _ sf => sf.getD "" | _ => ""
    let target := (fc.funcNames.find? (·.1 == spawnFn)).map (·.2) |>.getD spawnFn
    let capture := rv (args[1]?.getD .void)
    let result := match fc.tyOfId ret with | .future r => r | _ => ret
    let resultTy := fc.emitTyOf result
    let mk := s!"(fun futureSlot => Tgt.{futureCtorName target} futureSlot {capture})"
    let policy := if fc.spawnSemantics == .fallible then ".fallible" else ".available"
    (fc.lowerSpawnFallback (futureEagerKey spawnFn)).mapCode fun body =>
      let call := s!"Zig.asyncWithPolicyC (α := {resultTy}) {policy} {mk} (({body}) {capture})"
      fc.storageExpr result call
  -- `Future(T).await(&f, io)`, `.cancel(&f, io)`: `ret` is `T`.
  | .futureAwait | .futureCancel =>
    let op := if fn == .futureAwait then "awaitC" else "cancelC"
    EmittedCode.literal <| fc.storageExpr ret s!"Zig.{op} (α := {fc.emitTyOf ret}) {rv (args[1]?.getD .void)} \
      {rv (args[0]?.getD .void)}"
  | .checkCancel => EmittedCode.literal s!"Zig.checkCancelC {rv (args[0]?.getD .void)}"

def FCtx.threadCall (fc : FCtx) (env : Array (InstId × String)) (fn : ThreadFn) (callee : Val)
    (args : Array Val) (ret : TyId := 0) : String :=
  (fc.lowerThreadCall env fn callee args ret).code

/-- A load of item `i` (whose term is `idx`) of the slice, many-pointer, C pointer or array
pointer `v`, whose item pointer is `p`. -/
def FCtx.loadItem (fc : FCtx) (v i : Val) (p idx : String) : String :=
  let item := fc.itemTyId v
  let itemPtr := s!"({p}.{fc.itemPtrFn v i} {fc.sizeOf item} {idx})"
  -- L13 device mode: a volatile item read is one device event.
  if fc.isVolatileVal v then
    s!"Zig.vload {deviceDefName} {fc.tyBits item} {fc.itemAlign v} {itemPtr}"
  else
  fc.storageExpr item s!"Zig.load ({emitTy (ptrBits := fc.ptrBits) fc.structNames fc.types (fc.tyOfId item)}) {fc.itemAlign v} \
    {itemPtr}"

/-- The lift of `loadItem` of `v`: an item of a volatile pointer is a device event (`sharedMName`). -/
def FCtx.itemMName (fc : FCtx) (v : Val) : String :=
  if fc.isVolatileVal v then fc.sharedMName else fc.callMName

/-! ## `alloc` → `<Fn>Locals` field prepass -/

/-- Typed per-loop selector state; unlike the original operand it changes on dispatch. -/
def dispatchFieldName (id : InstId) : String := s!"dispatchValue{id}"

def dispatchFieldNames (allInsts : Array Inst) : Array String :=
  allInsts.filterMap fun i => match i.op with
    | .loopSwitchBr .. => some (dispatchFieldName i.id) | _ => none

def FCtx.dispatchTys (fc : FCtx) : Array (InstId × Ty) :=
  fc.allInsts.filterMap fun i => match i.op with
    | .loopSwitchBr initial .. => some (i.id, fc.valTy initial) | _ => none

/-- `(allocId, fieldName, childTy)` for every `alloc` in the function: the field name is the
`dbg_var_ptr`-given name when one names that alloc, else `local<id>`. -/
def collectAllocs (types : Array Ty) (allInsts : Array Inst) (reserved : Array String := #[]) : Array (InstId × String × TyId) := Id.run do
  let allocIds := allInsts.filterMap fun i => match i.op with | .alloc => some i.id | _ => none
  let names := allInsts.filterMap fun i => match i.op with
    | .dbg (some nm) (some (.inst aid)) => if allocIds.contains aid then some (aid, nm) else none
    | _ => none
  let mut used := typeCoreNames.push "mk" ++ runtimeNames ++ reserved ++ dispatchFieldNames allInsts
  let mut out := #[]
  for aid in allocIds do
    let raw := (names.find? (·.1 == aid)).map (·.2) |>.getD s!"local{aid}"
    let nm := freshName raw used
    used := used.push nm
    let childTy := match allInsts.find? (·.id == aid) with
      | some i => match types[i.ty]! with
        | .ptr _ _ child => child
        | _ => i.ty
      | none => 0
    out := out.push (aid, nm, childTy)
  return out

/-- An escaping `alloc`'s field holds the pointer to its stack block. `mem`: the function uses
memory. -/
def emitLocalsStruct (structNames : Array (String × String)) (types : Array Ty)
    (localsName : String) (allocs : Array (InstId × String × TyId)) (escaping : Array InstId)
    (mem : Bool) (dispatches : Array (InstId × Ty) := #[]) (byteLocals : Array InstId := #[])
    (ptrBits : Nat := 64) : String :=
  let emitTy (structNames : Array (String × String)) (types : Array Ty) (ty : Ty) (pureSlice : Bool) :=
    emitTy structNames types ty pureSlice ptrBits
  let lines := (allocs.map fun (aid, nm, cty) =>
    if escaping.contains aid then s!"  {nm} : Zig.Ptr"
    else if byteLocals.contains aid then
      s!"  {nm} : Zig.Bytes ({emitTy structNames types types[cty]! (pureSlice := !mem)})"
    else s!"  {nm} : {emitTy structNames types types[cty]! (pureSlice := !mem)}").toList
  String.intercalate "\n" ([s!"structure {localsName} where"] ++ lines ++
    (dispatches.map fun (id, ty) => s!"  {dispatchFieldName id} : {emitTy structNames types ty (pureSlice := !mem)}").toList ++
    ["  deriving Inhabited"])

/-! ## `Exit` prepass and emission -/

def dedupIds (a : Array InstId) : Array InstId :=
  a.foldl (fun acc x => if acc.contains x then acc else acc.push x) #[]

def blockLoopTys (allInsts : Array Inst) : Array (InstId × TyId) :=
  allInsts.filterMap fun i => match i.op with | .block _ | .loop _ => some (i.id, i.ty) | _ => none

def brTargets (allInsts : Array Inst) : Array InstId :=
  dedupIds (allInsts.filterMap fun i => match i.op with | .br t _ => some t | _ => none)

/-- Prepare target membership once; recursive block emission reuses this context. -/
def FCtx.prepareBranchTargets (fc : FCtx) : FCtx :=
  match fc.branchTargetSet with
  | some _ => fc
  | none =>
    let empty : Std.HashSet InstId := {}
    let targets := fc.allInsts.foldl (init := empty) fun targets i =>
      match i.op with | .br target _ => targets.insert target | _ => targets
    { fc with branchTargetSet := some targets }

def repTargets (allInsts : Array Inst) : Array InstId :=
  dedupIds (allInsts.filterMap fun i => match i.op with | .«repeat» t => some t | _ => none)

def emitExitInductive (structNames : Array (String × String)) (types : Array Ty)
    (exitName : String) (retTy : TyId) (blTys : Array (InstId × TyId)) (brT repT : Array InstId)
    (mem : Bool) (dispatches : Array (InstId × Ty) := #[]) (raw : RawValues := {})
    (ptrBits : Nat := 64) : String :=
  let emitTy (structNames : Array (String × String)) (types : Array Ty) (ty : Ty) (pureSlice : Bool) :=
    emitTy structNames types ty pureSlice ptrBits
  let valueTy (ty : Ty) (raw : Bool) : String :=
    let t := emitTy structNames types ty (pureSlice := !mem)
    if raw then s!"Zig.Bytes ({t})" else t
  let retLine := match types[retTy]! with
    | .void => "  | ret"
    | rt =>
      s!"  | ret (v : {valueTy rt raw.ret})"
  let brLines := (brT.map fun k =>
    let kty := (blTys.find? (·.1 == k)).map (fun (_, t) => types[t]!) |>.getD .void
    match kty with
    | .void => s!"  | br{k}"
    | t => s!"  | br{k} (v : {valueTy t (raw.insts.contains k)})").toList
  let repLines := (repT.map fun k => s!"  | rep{k}").toList
  String.intercalate "\n" ([s!"inductive {exitName} where", retLine] ++ brLines ++ repLines ++
    (dispatches.map fun (id, ty) => s!"  | dispatch{id} (v : {emitTy structNames types ty (pureSlice := !mem)})").toList)

/-- The vector `ty` of the array `a` (emitted as `ra`), lane `i` = item `i`: Zig 0.17.1's
`array_to_vector` and the ≤0.16 lane-wise `@bitCast` (`vectorLaneCast?`). A sentinel, the
array's last item (`Ty.array`), is not a lane. -/
def FCtx.vecOfArray (fc : FCtx) (a : Val) (ra : String) (ty : TyId) : Rhs :=
  let items := match fc.valTy a with
    | .array _ _ true => s!"({ra} : {fc.emitValTy a}).pop"
    | _ => ra
  .val s!"(⟨{items}⟩ : {fc.emitTyOf ty})"

/-! ## Loop-body capture analysis

Every `loop` body becomes its own top-level def (`docs/generated-code.md` §Loops), so it needs
an explicit parameter for every SSA value it reads that is bound outside it. -/

/-- Every `Val` `op` resolves through `rv` at emission time (`emitSimple` / `lowerTerminator` /
`lowerSwitchChain` below) — i.e. every value referenced by name in the generated text. Does not
look inside a nested `block`/`loop`/`condBr`/`switchBr`'s own body: those instructions are
visited separately (`Func.allInsts` already flattens them in, see `FCtx.freeVarIds`). A
`load`/`store`'s pointer is excluded: it resolves to a `Locals` field name via `allocFields`,
never a captured identifier. A noreturn call's args are excluded: `emitSimple` drops the whole
call. -/
def FCtx.directVals (fc : FCtx) (op : Op) : Array Val :=
  match op with
  | .arg _ => #[]
  | .arith _ _ a b => #[a, b]
  | .div _ a b => #[a, b]
  | .divFloat a b => #[a, b]
  | .minMax _ a b => #[a, b]
  | .withOverflow _ a b | .shlWithOverflow a b => #[a, b]
  | .countBits _ a | .permuteBits _ a => #[a]
  | .bit _ a b => #[a, b]
  | .not a => #[a]
  | .neg a => #[a]
  | .abs a => #[a]
  | .shift _ a b => #[a, b]
  | .cmp _ a b => #[a, b]
  | .boolAnd a b => #[a, b]
  | .boolOr a b => #[a, b]
  | .intCast _ a => #[a]
  | .trunc a => #[a]
  | .bitcast _ a => if fc.isPlace a then #[] else #[a]
  | .floatRound _ a => #[a]
  | .sqrt a => #[a]
  | .libm _ a => #[a]
  | .mulAdd a b c => #[a, b, c]
  | .splat a | .reduce _ a | .arrayToVector a => #[a]
  | .select pred a b => #[pred, a, b]
  | .shuffle a b mask =>
    #[a] ++ (match b with | some v => #[v] | none => #[]) ++
      mask.filterMap fun l => match l with | .value v => some v | _ => none
  | .floatConv a => #[a]
  | .floatFromInt a => #[a]
  | .intFromFloat _ a => #[a]
  | .fastBin _ a b => #[a, b]
  | .fastUn _ a => #[a]
  | .isNull a => #[a]
  | .isNonNull a => #[a]
  | .optPayload a => #[a]
  | .wrapOptional a => #[a]
  | .isErr a => #[a]
  | .isNonErr a => #[a]
  | .errPayload a => #[a]
  | .errCode a => #[a]
  | .wrapErrPayload a => #[a]
  | .wrapErr a => #[a]
  | .isNamedEnum a => #[a]
  | .unionTag a => #[a]
  | .unionInit _ a => #[a]
  | .alloc | .runtimeNavPtr _ => #[]
  | .fieldPtr base _ => if fc.isMemPtr base then #[base] else #[]
  | .fieldParentPtr fieldPtr _ => if fc.isMemPtr fieldPtr then #[fieldPtr] else #[]
  | .setUnionTag p tag => if fc.isMemPtr p then #[p, tag] else #[]
  | .retLoad p | .load p => if fc.isMemPtr p then #[p] else #[]
  | .isNullPtr _ p | .optPayloadPtr _ p | .isErrPtr _ p | .errPayloadPtr _ p | .errCodePtr p => #[p]
  | .store p v => (if fc.isMemPtr p then #[p] else #[]) ++ #[v]
  | .atomicLoad p _ => if fc.isMemPtr p then #[p] else #[]
  | .atomicStore p v _ => (if fc.isMemPtr p then #[p] else #[]) ++ #[v]
  | .atomicRmw _ _ p v => (if fc.isMemPtr p then #[p] else #[]) ++ #[v]
  | .cmpxchg _ p expected new _ _ => (if fc.isMemPtr p then #[p] else #[]) ++ #[expected, new]
  | .sliceFieldPtr _ p => if fc.isMemPtr p then #[p] else #[]
  | .ptrAdd _ a b | .elemPtr a b | .ptrElemVal a b | .arrayElemVal a b | .slice a b
  | .memset a b | .memcpy _ a b => #[a, b]
  | .slicePtr a | .arrayToSlice a | .tagName a | .errorName a | .errorsLenLe a => #[a]
  | .vectorStoreElem p i v => #[p, i, v]
  | .sliceLen s => #[s]
  | .sliceElemVal s i => #[s, i]
  | .structFieldVal s _ => #[s]
  | .aggregateInit elems => elems
  | .call callee args => match callee with
    | .func _ true .. => #[]
    | .inst _ => #[callee] ++ args
    | _ => args
  | .block _ => #[]
  | .loop _ => #[]
  | .br target v => match fc.targetTy target with | .void => #[] | _ => #[v]
  | .switchDispatch _ v => #[v]
  | .«repeat» _ => #[]
  | .condBr c _ _ => #[c]
  | .switchBr v cases _ | .loopSwitchBr v cases _ =>
    #[v] ++ cases.foldl (fun acc c =>
      let acc := c.items.foldl Array.push acc
      c.ranges.foldl (fun acc (lo, hi) => (acc.push lo).push hi) acc) #[]
  | .«try» v _ | .tryPtr v _ => #[v]
  | .ret v => match fc.tyOfId fc.retTy with | .void => #[] | _ => #[v]
  | .unreach => #[]
  | .trap => #[]
  | .line _ | .retAddr => #[]
  | .dbg _ _ => #[]
  -- An lvalue output's `ref` is a pointer, used as `store`'s pointer.
  | .asm _ _ _ outputs inputs =>
    outputs.filterMap (fun o => o.ref.filter fc.isMemPtr) ++ inputs.filterMap (·.ref)

/-- Ids referenced inside `body` (recursively) that are defined outside it: the free variables
of a loop body, i.e. what its extracted top-level def must take as parameters. -/
def FCtx.freeVarIds (fc : FCtx) (body : Array Inst) : Array InstId :=
  let bodyInsts := body.foldl flattenInst #[]
  let defined := bodyInsts.map (·.id)
  let used := dedupIds (bodyInsts.foldl (fun acc i =>
    (fc.directVals i.op).foldl
      (fun acc v => match v with | .inst id => acc.push id | _ => acc) acc)
    #[])
  used.filter (fun id => !defined.contains id)

/-- Cache direct value uses from every instruction in the flattened function. Constant
aggregate SSA refs are rejected by Canon; debug-only refs do not read runtime values. -/
def FCtx.computeInstUses (fc : FCtx) : Std.HashSet InstId :=
  let empty : Std.HashSet InstId := {}
  fc.allInsts.foldl (init := empty) fun used i =>
    (fc.directVals i.op).foldl (init := used) fun used v =>
      match v with | .inst id => used.insert id | _ => used

/-- Prepare runtime-use membership once at the public statement-emission boundary. -/
def FCtx.prepareInstUses (fc : FCtx) : FCtx :=
  match fc.instUses with
  | some _ => fc
  | none => { fc with instUses := some fc.computeInstUses }

/-- Some instruction of the function reads `id`. Direct public scalar emission on a
bare context retains the original scan; statement emission prepares a shared cache. -/
def FCtx.isReferenced (fc : FCtx) (id : InstId) : Bool :=
  match fc.instUses with
  | some uses => uses.contains id
  | none => fc.allInsts.any fun i => (fc.directVals i.op).contains (.inst id)

/-- `id`'s parameter index if the instruction defining it is an `arg`, else `none`. -/
def FCtx.argIndexOf (fc : FCtx) (id : InstId) : Option Nat :=
  match fc.allInsts.find? (·.id == id) with
  | some i => match i.op with | .arg idx => some idx | _ => none
  | none => none

/-- The captured values a loop body needs from outside itself, as `(id, name, leanType)`,
ordered params first (by parameter index) then by id (`docs/generated-code.md` §Loops). The
name matches exactly what the body text already uses (`p<i>`/`i<id>`), so the extracted def's
parameter list needs no renaming of the body. -/
def FCtx.loopCaptures (fc : FCtx) (body : Array Inst) : Array (InstId × String × String) :=
  let free := fc.freeVarIds body
  let params := (free.filterMap fun id => (fc.argIndexOf id).map fun idx => (idx, id))
    |>.qsort (fun a b => decide (a.1 < b.1)) |>.map (·.2)
  let rest := (free.filter fun id => (fc.argIndexOf id).isNone)
    |>.qsort (fun a b => decide (a < b))
  (params ++ rest).map fun id =>
    let name := match fc.argIndexOf id with | some idx => s!"p{idx}" | none => s!"i{id}"
    (id, name, fc.instLeanTy id)

/-- Case values and bodies determine captures; initialization reads the initial operand
at the caller. References to that original operand inside bodies remain ordinary captures. -/
def dispatchCaptureBody (i : Inst) : Array Inst :=
  match i.op with
  | .loopSwitchBr _ cases elseBody => #[{ i with op := .switchBr .void cases elseBody }]
  | _ => #[]

/-! ## Expression / statement emission -/

def indent (n : Nat) (s : String) : String :=
  let pad := String.ofList (List.replicate n ' ')
  String.intercalate "\n" ((s.splitOn "\n").map fun l => if l.isEmpty then l else pad ++ l)

/-- `indent`, but the first line is left untouched (for splicing right after `... ← `). -/
def indentTail (n : Nat) (s : String) : String :=
  match s.splitOn "\n" with
  | [] => s
  | first :: rest =>
    let pad := String.ofList (List.replicate n ' ')
    String.intercalate "\n" (first :: rest.map fun l => if l.isEmpty then l else pad ++ l)

def doBlock (body : String) : String := s!"(do\n{indent 2 body})"

/-- `doBlock`, ascribed with this function's `Zig.M <Locals> <Exit>` type. Needed at every
point a nested do-block is used as the *operand* of `match ←`/`Zig.loop` (a `.block`/`.loop`'s
own body): unlike a plain nested `if`/`match` living inside an already-typed do-block, that
operand position does not inherit the expected type from an outer ascription (confirmed by
elaboration failures when only the outermost per-function do-block was ascribed), so it needs
its own. -/
def FCtx.ascribedDo (fc : FCtx) (body : String) : String :=
  s!"({doBlock body} : {fc.monad} {fc.localsName} {fc.exitName})"

/-! ## Inline asm (M21) -/

/-- One distinct asm op across the whole program (`docs/generated-code.md` §asm): the generated
`opaque` def's name and `BitVec` widths. Two occurrences share a def when their source, ordered
constraint list (outputs then inputs) and operand widths all match — width is not part of the
brief's stated key (a hash of template and constraints), but two different-width asm exprs
sharing a name would give one of them the wrong `BitVec` width, so width is folded into the
identity here too. -/
structure AsmDef where
  name : String
  inputWidths : Array Nat
  /-- The width of each output, in output order. -/
  outputWidths : Array Nat
  /-- The width of each read-write (`+r`, `+m`) output, in output order: the opaque's trailing
  parameters, the old values (A01). Empty for a register-only op. -/
  rwWidths : Array Nat := #[]
  /-- The regions that the opaque reads (one `Array Zig.Byte` parameter each, after the old
  values) and writes (one `Array Zig.Byte` result each, after the outputs): A01, ASM-06. -/
  readRegions : Nat := 0
  writeRegions : Nat := 0
  /-- The decoded block of an `isa` allowlist entry (A02): the op is a defined function over the
  target's instruction model (`airIsa_<hash>`), not an `opaque`. -/
  isa : Option IsaBlock := none

/-- The identity of an asm op: the source template, the ordered constraint list and the operand
widths. One output or none keeps the text of an `Option` width, so the names of those ops do not
change. -/
def asmKey (source : String) (constraints : Array String) (inputWidths : Array Nat)
    (outputWidths : Array Nat) : String :=
  let outs := match outputWidths.toList with
    | [] => "none"
    | [w] => s!"(some {w})"
    | ws => s!"{ws}"
  s!"{source}\u0001{"\u0001".intercalate constraints.toList}\u0001\
    {inputWidths.toList}\u0001{outs}"

/-- The generated Lean name of the `opaque` def for an asm op: `airAsm_<hash>`, `<hash>` a small
FNV-1a hash of the source template, the ordered constraint list and the operand widths. Not
Lean's own `hash`: this only needs to be stable within one generation run (the toolchain is
pinned), and a hand-rolled hash keeps that independent of a core implementation detail.
`collectAsmOps` removes duplicates by the full `asmKey`, not by this name: two different asm ops
with the same hash give two `opaque` defs of one name, a Lean build error, never one shared def. -/
def asmHash (key : String) : UInt32 :=
  key.foldl (init := (0x811c9dc5 : UInt32)) fun h c => (h ^^^ c.val) * 0x01000193

def asmDefName (key : String) : String := s!"airAsm_{asmHash key}"

/-- The opaque's name for an op with these clobbers and outputs: `airAsmFx_<hash>` for an op under
the effect contract (`asmIsEffect`: a read-write or memory output, or a registry-approved
`"memory"` clobber; premise ASM-03), else `airAsm_<hash>` (register-only, ASM-01). Same hash. -/
def asmOpName (clobbers : Array String) (outputs : Array AsmOperand) (key : String)
    (isa : Bool := false) : String :=
  -- A defined block (A02, premise ASM-07) has its own names, `airIsa_<hash>` and
  -- `airIsaFx_<hash>`: the premise rules and the opaque policy go by name.
  let stem := if isa then "airIsa" else "airAsm"
  if asmIsEffect clobbers outputs then s!"{stem}Fx_{asmHash key}" else s!"{stem}_{asmHash key}"

/-- The decoded block of an asm op under an `isa` allowlist entry (`Air2Lean/AsmIsaBlock.lean`);
`none` for any other op, and for an `isa` op that does not decode or fails the footprint check
(the checker rejects that program, `checkOp`). -/
def asmIsaOf (arch : String) (entry? : Option AsmAllowEntry) (source : String)
    (clobbers : Array String) (outputs inputs : Array AsmOperand) (outputWidths inputWidths : Array Nat) :
    Option IsaBlock :=
  entry?.bind fun e =>
    if e.semantics == .isa then
      (asmIsaBlock arch source outputs inputs outputWidths inputWidths clobbers e.regions).toOption
    else none

/-- The name that an `isa` op without a block gets: no declaration has it, so a generated
module with one does not build (the checker rejects the program before). -/
def asmIsaUndecoded : String := "air2lean_asm_isa_undecoded"

/-- The widths of the read-write integer outputs, in output order (`AsmDef.rwWidths`); a
pointer output (`isPtr`) passes no old value to the opaque. -/
def asmRwWidths (outputs : Array AsmOperand) (outputWidths : Array Nat) (isPtr : Array Bool) :
    Array Nat :=
  (outputs.zip outputWidths).zipIdx.filterMap fun ((o, w), k) =>
    if o.isReadWrite && !isPtr[k]?.getD false then some w else none

/-- Which operands of an asm op (AIR order: outputs, then inputs) are pointers, each the base of
an allowlisted memory region (A01, ASM-06; the checker admits no other pointer operand). They
are not opaque arguments: the wrapper accesses their regions, and a pointer output is its old
value moved by an opaque offset (`Zig.Asm.movePtr`). -/
def asmPtrOperands (types : Array Ty) (tyOf : Val → Option TyId)
    (outputs inputs : Array AsmOperand) : Array Bool :=
  let isPtr (t : Option TyId) : Bool := match t.bind (types[·]?) with
    | some (.ptr ..) => true
    | _ => false
  outputs.map (fun o => isPtr ((o.ref.bind tyOf).bind (ptrChild types))) ++
    inputs.map (fun i => isPtr (i.ref.bind tyOf))

/-- The bit width of `v`'s type within `f` (`asmTyBits`): `Op.asm`'s operands. -/
def asmValBits (f : Func) (v : Val) : Nat :=
  match v with
  | .inst id => ((f.allInsts.find? (·.id == id)).map fun i => asmTyBits f.types i.ty).getD 0
  | v => (v.constTy?.map (asmTyBits f.types)).getD 0

/-- The bit width of each output of an asm op: the result (no `ref`) has the instruction's type
`resTy`; an lvalue output has its pointer's child type. -/
def asmOutputWidths (types : Array Ty) (tyOf : Val → Option TyId) (resTy : TyId)
    (outputs : Array AsmOperand) : Array Nat :=
  -- A pointer output (a region base, A01) gets the opaque's 64-bit offset.
  let tyBits (tid : TyId) : Nat := match types[tid]? with
    | some (.ptr ..) => 64
    | _ => asmTyBits types tid
  outputs.map fun o => match o.ref with
    | none => tyBits resTy
    | some r => ((tyOf r).bind fun p => match types[p]? with
        | some (.ptr _ _ c) => some (tyBits c)
        | _ => none).getD 0

/-- Every distinct asm op in `funcs`, in first-seen order (`asmKey` gives the identity). -/
def collectAsmOps (funcs : Array Func) : Array AsmDef := Id.run do
  let mut seen : Array String := #[]
  let mut defs : Array AsmDef := #[]
  for f in funcs do
    for i in f.allInsts do
      if i.op.isSpinHint || i.op.isDeviceAsm f.dialect.arch then continue
      if i.op.isEnvReadAsm f.dialect.arch then continue
      if let .asm source _ clobbers outputs inputs := i.op then
        let inputWidths := inputs.map fun o => asmValBits f o.ref.get!
        let tyOf (v : Val) : Option TyId := match v with
          | .inst id => (f.allInsts.find? (·.id == id)).map (·.ty)
          | v => v.constTy?
        let outputWidths := asmOutputWidths f.types tyOf i.ty outputs
        let constraints := outputs.map (·.constraint) ++ inputs.map (·.constraint)
        let key := asmKey source constraints inputWidths outputWidths
        -- The key omits clobbers, so one key can name both forms (`asm volatile ("")` and the
        -- registry's `"memory"` barrier): deduplicate by name and key.
        let entry? := i.op.asmAllowEntry? f.dialect.arch
        let isa := asmIsaOf f.dialect.arch entry? source clobbers outputs inputs outputWidths
          inputWidths
        -- An `isa` op that does not decode has no declaration (`asmIsaUndecoded`).
        if entry?.any (·.semantics == .isa) && isa.isNone then continue
        let name := asmOpName clobbers outputs key isa.isSome
        let isPtr := asmPtrOperands f.types tyOf outputs inputs
        let regions := (entry?.map (·.regions)).getD []
        if !seen.contains (name ++ "\u0002" ++ key) then
          seen := seen.push (name ++ "\u0002" ++ key)
          defs := defs.push { name, outputWidths, isa,
                              inputWidths := (inputWidths.zipIdx.filter fun (_, j) =>
                                !isPtr[outputs.size + j]?.getD false).map (·.1),
                              rwWidths := asmRwWidths outputs outputWidths isPtr,
                              readRegions := (regions.filter (·.access == .read)).length,
                              writeRegions := (regions.filter (·.access == .write)).length }
  return defs

/-- The `opaque` def for one distinct asm op: an uninterpreted function from its inputs' `BitVec`s
to its output's `BitVec` (`Unit` for no output; a tuple in output order for more than one). A proof can use only what the caller states
about it — no built-in axiom describes what any asm op computes (`Air2Lean/Air/Op.lean`'s `.asm`
doc comment). -/
def emitAsmDef (d : AsmDef) : String :=
  let params := ((d.inputWidths ++ d.rwWidths).toList.zipIdx.map fun (w, k) => s!"(i{k} : BitVec {w})") ++
    (List.range d.readRegions).map fun k => s!"(r{k} : Array Zig.Byte)"
  let results := d.outputWidths.toList.map (s!"BitVec {·}") ++
    List.replicate d.writeRegions "Array Zig.Byte"
  let ret := if results.isEmpty then "Unit" else " × ".intercalate results
  let binders := params.foldl (init := "") fun acc p => s!"{acc} {p}"
  -- A location of the machine state has 128 bits, an operand of a string block 64.
  let cell := if d.isa matches some (.str _) then 64 else 128
  let vals := "[" ++ ", ".intercalate ((List.range (d.inputWidths.size + d.rwWidths.size)).map
    (s!"i{·}.setWidth {cell}")) ++ "]"
  let tuple (cs : List String) : String := match cs with
    | [] => "()"
    | [c] => c
    | cs => "(" ++ ", ".intercalate cs ++ ")"
  match d.isa with
  | none => s!"opaque {d.name}{binders} : {ret}"
  | some (.str block) =>
    -- A02 phase 5 (premise ASM-07): a `rep` string block over the entry's regions
    -- (`ZigLean/Isa/X86String.lean`): its register outputs, then the written region's bytes,
    -- from the read region's bytes (`movs`) or none (`stos`).
    let src := if d.readRegions == 0 then "#[]" else "r0"
    let outs := d.outputWidths.toList.zipIdx.map fun (w, k) =>
      s!"({d.name}_block.out {vals} {k}).setWidth {w}"
    let written := (List.range d.writeRegions).map fun _ => s!"{d.name}_block.written {vals} {src}"
    "\n\n".intercalate [
      s!"def {d.name}_block : Zig.Isa.X86.StrBlock where\n{"\n".intercalate (asmIsaRenderStrBlock block)}",
      s!"theorem {d.name}_wf : {d.name}_block.check = true := by decide",
      s!"def {d.name}{binders} : {ret} :=\n  {tuple (outs ++ written)}",
      s!"attribute [zig_unfold] {d.name}_block {d.name}"]
  | some (.regs arch block) =>
    -- A02 (premise ASM-07): the decoded block, the footprint check as a kernel-checked fact,
    -- the block's outputs as a function of the inputs and, if an instruction can fault, the
    -- block's fault. All are in `zig_unfold`: `simp [zig_unfold]` runs the block.
    let outs := d.outputWidths.toList.zipIdx.map fun (w, k) =>
      s!"({d.name}_block.out {vals} {k}).setWidth {w}"
    let body := tuple outs
    let model := arch.model
    let faults := (IsaBlock.regs arch block).mayFault
    let faultDef := if faults then
        [s!"def {d.name}_fault{binders} : Option {model.leanNamespace}.Fault :=\n  {d.name}_block.fault {vals}"]
      else []
    "\n\n".intercalate ([
      s!"def {d.name}_block : {model.leanNamespace}.Block where\n{"\n".intercalate (asmIsaRenderBlock model block)}",
      s!"theorem {d.name}_wf : {d.name}_block.check = none := by decide",
      s!"def {d.name}{binders} : {ret} :=\n  {body}"] ++ faultDef ++
      [s!"attribute [zig_unfold] {d.name}_block {d.name}{if faults then s!" {d.name}_fault" else ""}"])

/-- The declarations that `emitAsmDef` makes for `d`. -/
def AsmDef.declNames (d : AsmDef) : Array String :=
  match d.isa with
  | none => #[d.name]
  | some (.str _) => #[d.name, s!"{d.name}_block", s!"{d.name}_wf"]
  | some block => #[d.name, s!"{d.name}_block", s!"{d.name}_wf"] ++
      (if block.mayFault then #[s!"{d.name}_fault"] else #[])

/-- One line of straight-line code and its effects (`SplitBound`): `let <name> ← <rhs>` (`bind?`,
so a guard can wrap the right side), or statements of `weight` effects. -/
structure Line where
  code : String
  weight : Nat
  bind? : Option (String × Rhs) := none
  deriving Inhabited

/-- `let <name> ← <rhs>`. -/
def Line.letOf (name : String) (rhs : Rhs) : Line :=
  { code := s!"let {name} ← {rhs.code}", weight := rhs.weight, bind? := some (name, rhs) }

/-- The name of a result of instruction `id` that nothing reads: the `_` prefix stops Lean's
unused-variable warning. -/
def unreadName (id : InstId) : String := s!"_i{id}"

/-- The unit command `code` of instruction `id` (a store, a local's update), an action with
`nested` binds in it. Its result is bound too, so the binder of every command names its
instruction and a residual goal maps back to it (`AirSite`, `ZigLean/Sep/Fsym/AutoReport.lean`). -/
def Line.unit (id : InstId) (code : String) (nested : Nat := 0) : Line :=
  { code := s!"let {unreadName id} ← {code}", weight := (Rhs.act code nested).weight }

/-- AIR can compute a value that nothing reads (`catch 0` still unwraps the error code). The
effect stays; the `_` prefix stops Lean's unused-variable warning. -/
def bindLet (fc : FCtx) (env : Array (InstId × String)) (id : InstId) (rhs : Rhs) :
    Array (InstId × String) × Line :=
  let name := if fc.isReferenced id then s!"i{id}" else unreadName id
  (env.push (id, name), .letOf name rhs)

/-- `bindLet` of the value `e`. -/
def bindVal (fc : FCtx) (env : Array (InstId × String)) (id : InstId) (e : String) (nested : Nat := 0) :
    Array (InstId × String) × Line :=
  bindLet fc env id (.val e nested)

/-- `bindLet` of the action `e`. -/
def bindAct (fc : FCtx) (env : Array (InstId × String)) (id : InstId) (e : String) (nested : Nat := 0) :
    Array (InstId × String) × Line :=
  bindLet fc env id (.act e nested)

/-- The `Zig.MemM` term of the C-ABI conversion `c` of the value `v` (`ZigLean/Mem/Abi.lean`): the
source's form as a `Zig.Ptr` (`Zig.ptrOfOptional` of an optional), the check of the target's
assertions, and the target's form (`Zig.abiPtrOpt` to an optional). The same form without
assertions is the value itself. -/
def abiConvExpr (c : AbiPtrConv) (v : String) : String :=
  if c.src == c.dst && c.align == 1 && c.sentinel.isNone then s!"pure {v}" else
  let p := if c.src == .optional then s!"(Zig.ptrOfOptional {v})" else v
  let sentinel := match c.sentinel with
    | some b => s!"some ({b} : BitVec 8)"
    | none => "none"
  let req := s!"(\{ nonNull := {c.nonNull}, align := {c.align}, sentinel := {sentinel} } : Zig.AbiPtrReq)"
  s!"{if c.dst == .optional then "Zig.abiPtrOpt" else "Zig.abiPtr"} {req} {p}"

/-- The `throw` that ends a branch at instruction `id` (a panic call, `unreach`, `trap`): the
error carries its instruction and the function's locals structure (`Zig.Error.site`), since the
last command of a block has no binder that could name it. -/
def FCtx.throwAt (fc : FCtx) (id : InstId) (ctor : String) : String :=
  s!"throw (.site {fc.localsName} {id} {ctor})"

/-- The call of the translated function `callee`, whose Lean name is `lean`, with the C-ABI
conversions `abi` (`Func.abiCalls`): each converted argument before the call (`abiConvExpr`), and
`finish` with the result's conversion after it. The number of binds nested in the arguments. -/
def FCtx.convertedCall (fc : FCtx) (env : Array (InstId × String)) (callee lean : String)
    (args : Array Val) (abi : Option AbiCall) : String × (String → String) × Nat :=
  let memCallee := fc.memFuncs.contains callee
  let xs := args.zipIdx.map fun (a, k) =>
    let (x, nested) := fc.callArg env memCallee a (some (callee, k))
    match abi.bind (·.param? k) with
    | some c => (s!"(← {fc.callMName} ({abiConvExpr c x}))", nested + 1)
    | none => (x, nested)
  let finish (expr : String) := match abi.bind (·.ret) with
    | some c =>
      if fc.raw.callees.contains callee then placeholder "a C-ABI conversion of a raw result"
      else s!"({expr} >>= fun r => {fc.callMName} ({abiConvExpr c "r"}))"
    | none => expr
  (s!"{lean} {String.intercalate " " (xs.map (·.1)).toList}", finish, xs.foldl (· + ·.2) 0)

/-- The result of `call`, which the function `callee` (`none`: other code) returns, as the value of
`inst`: its bytes (`Func.raw`), or the value decoded from them. With the binds nested in it. -/
def FCtx.callResult (fc : FCtx) (inst : Inst) (callee : Option String) (call : String) : String × Nat :=
  let ty := fc.emitTyOf inst.ty
  match callee.any fc.raw.callees.contains, fc.raw.insts.contains inst.id with
  | true, false => (fc.storageExpr inst.ty s!"Zig.Bytes.get ({ty}) (← {call}) 0", 1)
  | false, true => (fc.storageExpr inst.ty s!"(Functor.map (β := Zig.Bytes ({ty})) Zig.Enc.encode ({call}))", 0)
  | _, _ => (call, 0)

/-- Select a call's actual lowering once, using the original canonical identity for model and
panic classification. Only arms that name executable declarations contribute graph edges. Its
weight is the call's (`Rhs.act`): one, and one per bind nested in its arguments and result. -/
def FCtx.lowerCall (fc : FCtx) (env : Array (InstId × String)) (inst : Inst)
    (callee : Val) (args : Array Val) : EmittedCode :=
  let rv := fc.resolveVal env
  let (isNoreturn, cexpr) := fc.resolveCallee callee
  let source := match callee with | .func name .. => name | _ => ""
  let call (code : EmittedCode) (nested : Nat := 0) : EmittedCode := { code with weight := 1 + nested }
  if isNoreturn then
    call <| EmittedCode.literal <| match panicErrorFor? source with
      | some ctor => fc.throwAt inst.id ctor
      | none => placeholder s!"unchecked noreturn callee {source}"
  else if let some fn := osFn? source then
    call (EmittedCode.literal (fc.osCall env fn args)) (fc.operandBinds args)
  else if let some fn := threadFn? source fc.ioModel then
    call (fc.lowerThreadCall env fn callee args inst.ty) (fc.operandBinds args)
  else if callee.isIndirectCallee then
    let tn := match fc.tyOfId ((fc.valTyId? callee).getD 0) with
      | .ptr _ _ c => match fc.tyOfId c with | .other n => n | _ => ""
      | _ => ""
    -- A `←` in an argument (`Zig.undefPtr`, `Zig.readSlice`) needs a `do` inside the branch.
    let branch (call : String) (nested : Nat) := if nested == 0 then call else s!"(do {call})"
    let arms : Array EmittedCode := (fc.fnBlocks.filter (·.1 == tn)).map fun (_, name, block) =>
      -- A function cut at the `std.Io` interface boundary (`ioCutFunctions`; the program check
      -- rejects any other target without AIR): its address is the program's, so the call throws
      -- `.illegal`, and the environment never runs for it.
      if fc.ioModel == .translated && !(fc.funcNames.any (·.1 == name)) then
        EmittedCode.literal s!"if {rv callee} == (⟨some {block}, 0⟩ : Zig.Ptr) then throw .illegal else "
      else
      let lean := (fc.funcNames.find? (·.1 == name)).map (·.2) |>.getD name
      let (term, finish, nested) :=
        fc.convertedCall env name lean args (AbiCall.of? fc.abiCalls name (some tn))
      let (call, decode) := fc.callResult inst name (finish (fc.callOf name term (fc.memFuncs.contains name)))
      { EmittedCode.withRefs
          s!"if {rv callee} == (⟨some {block}, 0⟩ : Zig.Ptr) then {branch call (nested + decode)} else "
          #[.function name] with
        weight := nested + decode }
    let (last, nested) := match fc.openFnTys.idxOf? tn with
      | some i =>
        let (argsStr, nested) := fc.callArgs env true args
        let (call, _) := fc.callResult inst none s!"Zig.callC (Zig.extCall (Ext.call{i} {rv callee} {argsStr}))"
        (branch call nested, nested)
      -- No arm calls a function: only the annotation says which type the result has.
      | none => (if arms.any (·.refs != some []) then "throw .illegal" else
          let ty := fc.emitTyOf inst.ty
          s!"throw (α := {if fc.raw.insts.contains inst.id then s!"Zig.Bytes ({ty})" else ty}) .illegal", 0)
    call (EmittedCode.combine s!"({String.join (arms.toList.map (·.code))}{last})" arms)
      (arms.foldl (· + ·.weight) nested)
  else
    let memCallee := fc.memFuncs.contains source
    let (term, finish, nested) := fc.convertedCall env source cexpr args
      (if source.isEmpty then none else AbiCall.of? fc.abiCalls source)
    let expr := match callee with
      | .func name .. => fc.callOf name term memCallee
      | _ => fc.liftR term
    let (expr, decode) := fc.callResult inst source expr
    let nested := nested + decode
    let expr := finish expr
    match callee with
    | .func name .. => call (EmittedCode.withRefs expr #[.function name]) nested
    | _ => call (EmittedCode.literal expr) nested

/-- A call (`FCtx.lowerCall`) as the right side of a bind: its binds past the call's own. -/
def EmittedCode.callRhs (call : EmittedCode) : Rhs := .act call.code (call.weight - 1)

/-- A flagged float operation, on scalars or lane by lane (`ZigLean/Float/FastOps.lean`). -/
def FCtx.fastBinExpr (fc : FCtx) (op : FastBin) (a b : Val) (ra rb : String) : Rhs :=
  let vec := fc.valTy a matches .vector ..
  let result (f : String) : Rhs := .act (if vec then s!"Zig.Vec.map2M {f} {ra} {rb}" else s!"{f} {ra} {rb}")
  let mem (f : String) : Rhs := .act <|
    if vec then s!"{fc.callMName} (Zig.Vec.mapM (fun x => {f} x.1 x.2) (Zig.Vec.map2 Prod.mk {ra} {rb}))"
    else s!"{fc.callMName} ({f} {ra} {rb})"
  match op with
  | .arith .add => result "Zig.Float.fastAdd"
  | .arith .sub => result "Zig.Float.fastSub"
  | .arith .mul => result "Zig.Float.fastMul"
  | .quot => result "Zig.Float.fastDiv"
  | .div .divTrunc => mem "Zig.Float.fastDivTrunc"
  | .div .divFloor => mem "Zig.Float.fastDivFloor"
  | .div .divCeil => mem "Zig.Float.fastDivCeil"
  | .div .divExact => mem "Zig.Float.fastDivExact"
  | .div .rem => mem "Zig.Float.fastRem"
  | .div .mod => mem "Zig.Float.fastMod"
  | .cmp op =>
    let f := match op with
      | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge" | .eq => "eq" | .ne => "ne"
    mem s!"Zig.Float.fastCmp Zig.Float.{f}"

/-- `FCtx.fastBinExpr` for one operand; `ty` is the type of the result. -/
def FCtx.fastUnExpr (fc : FCtx) (op : FastUn) (a : Val) (ty : TyId) (ra : String) : Rhs :=
  let vec := fc.valTy a matches .vector ..
  let apply (f : String) : String := if vec then s!"Zig.Vec.mapM ({f}) {ra}" else s!"{f} {ra}"
  let mem (f : String) : Rhs := .act s!"{fc.callMName} ({apply f})"
  let lanes := s!"{ra}.lanes[0]! {ra}.lanes.toList.tail"
  match op with
  | .neg => .act (apply "Zig.Float.fastNeg")
  | .reduce .add => .act s!"Zig.Float.fastReduceAdd {lanes}"
  | .reduce .mul => .act s!"Zig.Float.fastReduceMul {lanes}"
  | .reduce .min => .act s!"{fc.callMName} (Zig.Float.fastReduceMin {lanes})"
  | .reduce .max => .act s!"{fc.callMName} (Zig.Float.fastReduceMax {lanes})"
  | .reduce .and | .reduce .or | .reduce .xor => .act (placeholder "bitwise @reduce of a float vector")
  | .toInt safe =>
    let int := match fc.tyOfId ty with | .vector _ c => c | _ => ty
    mem s!"Zig.Float.fastToInt{if safe then "Safe" else ""} {fc.tySigned int} {fc.tyBits int}"
  | .leaf => .val (if vec then s!"(Zig.Vec.map Zig.FExpr.leaf {ra})" else s!"(Zig.FExpr.leaf {ra})")
  | .observe => mem "Zig.Float.fastObserve"

/-- A straight-line (non-terminator, non-`block`/`loop`) instruction on scalars: at most one
output line. `emitSimple` lifts it to vectors; `emitScalarGuarded` adds the aarch64 `f80`
guard. -/
def emitScalar (fc : FCtx) (env : Array (InstId × String)) (inst : Inst) :
    Array (InstId × String) × Option Line :=
  let rv := fc.resolveVal env
  let made? := if fc.raw.insts.contains inst.id then inst.op.madeValue? inst.ty else none
  if let some made := made? then
    -- An optional, error union, union or aggregate with undefined parts: its bytes. A sentinel
    -- follows an array's items.
    let made := match made with
      | .agg t elems => .agg t (elems ++ fc.sentinelItem t)
      | v => v
    let (env, l) := bindVal fc env inst.id (fc.rawBytes env inst.ty made); (env, some l)
  else
  match inst.op with
  | .arg index => (env.push (inst.id, s!"p{index}"), none)
  | .arith op mode a b =>
    -- A float operand always has `mode = .checked` or `.unchecked`: `Check.lean` rejects the
    -- other modes. An integer `.unchecked` op (plain `add`) passes `(safe := false)`: its
    -- overflow is `.illegal`, not the `integerOverflow` panic (`Zig.Error.ifSafe`).
    let fn := match op with | .add => "Zig.add" | .sub => "Zig.sub" | .mul => "Zig.mul"
    let checkedFn (sgn : String) : String :=
      if mode == .unchecked then s!"(fun x y => {fn} {sgn} x y (safe := false))" else s!"({fn} {sgn})"
    let expr :=
      match fc.tyOfId inst.ty with
      | .vector _ child =>
        -- Lane-wise: the same scalar function the non-vector case below calls, lifted by
        -- `Zig.Vec.map2`/`map2M` (`ZigLean/Vec.lean`).
        if fc.isFloatTy child then
          let f := match op with
            | .add => "Zig.Float.add" | .sub => "Zig.Float.sub" | .mul => s!"Zig.Float.mul{fc.rtSuffix}"
          if op == .mul && fc.severalRoutes .mul a then
            Rhs.act s!"Zig.Vec.map2M Zig.Float.mulRoutes {rv a} {rv b}"
          else .val s!"(Zig.Vec.map2 {f} {rv a} {rv b})"
        else
          let sgn := if fc.tySigned child then "true" else "false"
          match op, mode with
          | _, .checked | _, .unchecked => .act s!"Zig.Vec.map2M {checkedFn sgn} {rv a} {rv b}"
          | .add, .wrap => .val s!"(Zig.Vec.map2 Zig.addWrap {rv a} {rv b})"
          | .add, .sat => .val s!"(Zig.Vec.map2 (Zig.addSat {sgn}) {rv a} {rv b})"
          | .sub, .wrap => .val s!"(Zig.Vec.map2 Zig.subWrap {rv a} {rv b})"
          | .sub, .sat => .val s!"(Zig.Vec.map2 (Zig.subSat {sgn}) {rv a} {rv b})"
          | .mul, .wrap => .val s!"(Zig.Vec.map2 Zig.mulWrap {rv a} {rv b})"
          | .mul, .sat => .val s!"(Zig.Vec.map2 (Zig.mulSat {sgn}) {rv a} {rv b})"
      | _ =>
        if fc.isFloat a then
          let f := match op with | .add => "Zig.Float.add" | .sub => "Zig.Float.sub" | .mul => s!"Zig.Float.mul{fc.rtSuffix}"
          if op == .mul && fc.severalRoutes .mul a then .act s!"Zig.Float.mulRoutes {rv a} {rv b}"
          else .val s!"({f} {rv a} {rv b})"
        else
          let sgn := if fc.valSigned a then "true" else "false"
          match op, mode with
          | _, .checked => .act s!"{fn} {sgn} {rv a} {rv b}"
          | _, .unchecked => .act s!"{fn} {sgn} {rv a} {rv b} (safe := false)"
          | .add, .wrap => .val s!"(Zig.addWrap {rv a} {rv b})"
          | .add, .sat => .val s!"(Zig.addSat {sgn} {rv a} {rv b})"
          | .sub, .wrap => .val s!"(Zig.subWrap {rv a} {rv b})"
          | .sub, .sat => .val s!"(Zig.subSat {sgn} {rv a} {rv b})"
          | .mul, .wrap => .val s!"(Zig.mulWrap {rv a} {rv b})"
          | .mul, .sat => .val s!"(Zig.mulSat {sgn} {rv a} {rv b})"
    let (env, l) := bindLet fc env inst.id expr; (env, some l)
  | .div op a b =>
    let expr :=
      if fc.isFloat a then
        -- The quotient (`q`) or its `round`ing `f`, on every route if the division has several.
        let several := fc.severalRoutes .div a
        let suffix := fc.floatDivSuffix a
        let rounded (f round : String) : Rhs :=
          if several then .act s!"Zig.Float.divRoutes Zig.Float.div{suffix} {round} {rv a} {rv b}"
          else .val s!"(Zig.Float.{f}{suffix} {rv a} {rv b})"
        let exact (f : String) : Rhs :=
          if several then .act s!"Zig.Float.divExactRoutes Zig.Float.{f} Zig.Float.div{suffix} {rv a} {rv b}"
          else .act s!"Zig.Float.{f} {rv a} {rv b} (Zig.Float.div{suffix} {rv a} {rv b})"
        match op with
        | .divTrunc =>
          -- `@divExact` with safety: an inexact non-NaN quotient is `.illegal`.
          if fc.exactFloatDivs.contains inst.id then exact "divExactTrunc"
          else rounded "divTrunc" "Zig.Float.trunc"
        | .divFloor => rounded "divFloor" "Zig.Float.floor"
        | .divCeil => rounded "divCeil" "Zig.Float.ceil"
        -- `div_exact` (no safety): every inexact quotient, NaN included, is `.illegal`.
        | .divExact => exact "divExactChk"
        | .rem =>
          .act (if fc.severalRoutes .rem a then s!"Zig.Float.remRoutes {rv a} {rv b}"
            else s!"Zig.Float.rem{fc.rtSuffix}Chk {rv a} {rv b}")
        | .mod =>
          -- `Check` rejects a backend without a modelled lowering (`Dialect.floatModLowering?`).
          let lowering := (fc.dialect.floatModLowering?.getD .select).fnName
          let suffix := if fc.severalRoutes .rem a then "Routes" else s!"{fc.rtSuffix}Chk"
          .act s!"Zig.Float.{lowering}{suffix} {rv a} {rv b}"
      else
        let sgn := if fc.valSigned a then "true" else "false"
        let f := match op with
          | .divTrunc => "Zig.divTrunc" | .divFloor => "Zig.divFloor" | .divExact => "Zig.divExact"
          | .divCeil => "Zig.divCeil"
          | .rem => "Zig.rem" | .mod => "Zig.mod"
        .act s!"{f} {sgn} {rv a} {rv b}"
    let (env, l) := bindLet fc env inst.id expr; (env, some l)
  | .divFloat a b =>
    -- `div_float` (plain `/` on floats): group A's guard, the same divide as `.divExact`.
    let f := s!"Zig.Float.div{fc.floatDivSuffix a}"
    let expr := if fc.severalRoutes .div a then Rhs.act s!"Zig.Float.divRoutes {f} id {rv a} {rv b}"
      else .val s!"({f} {rv a} {rv b})"
    let (env, l) := bindLet fc env inst.id expr; (env, some l)
  | .minMax isMax a b =>
    let expr :=
      if fc.isFloat a then
        -- Group D's guard applies in both modes, so `min`/`max` never switch on `floatSemantics`.
        let f := if isMax then "Zig.Float.maxChk" else "Zig.Float.minChk"
        Rhs.act s!"{f} {rv a} {rv b}"
      else
        let sgn := if fc.valSigned a then "true" else "false"
        let f := if isMax then "Zig.max" else "Zig.min"
        .val s!"({f} {sgn} {rv a} {rv b})"
    let (env, l) := bindLet fc env inst.id expr; (env, some l)
  | .withOverflow op a b =>
    let sgn := if fc.valSigned a then "true" else "false"
    let f := match op with
      | .add => "Zig.addWithOverflow" | .sub => "Zig.subWithOverflow" | .mul => "Zig.mulWithOverflow"
    let (env, l) := bindVal fc env inst.id s!"({f} {sgn} {rv a} {rv b})"; (env, some l)
  | .shlWithOverflow a b =>
    let sgn := if fc.valSigned a then "true" else "false"
    let (env, l) := bindAct fc env inst.id s!"Zig.shlWithOverflow {sgn} {rv a} {rv b}"
    (env, some l)
  | .permuteBits op a =>
    let f := match op with
      | .byteSwap => "Zig.byteSwap" | .bitReverse => "Zig.bitReverse"
    let (env, l) := bindVal fc env inst.id s!"({f} {rv a})"
    (env, some l)
  | .countBits op a =>
    let f := match op with
      | .clz => "Zig.clz" | .ctz => "Zig.ctz" | .popcount => "Zig.popcount"
    let (env, l) := bindVal fc env inst.id s!"({f} {fc.tyBits inst.ty} {rv a})"
    (env, some l)
  | .splat a =>
    -- Zig 0.17: `@splat` to an array is the array of `len` copies of the operand, then its
    -- sentinel if it has one; to a vector, the lane-wise splat. Every result carries its type: when
    -- no later use fixes the lane count (`@reduce(.Or, @splat(x) != @splat(y))`), Lean cannot infer it.
    let term := match fc.tyOfId inst.ty, fc.sentinelItem inst.ty with
      | .array len _ _, #[s] => s!"((Vector.replicate {len} {rv a}).push {rv s} : {fc.emitTyOf inst.ty})"
      | .array len _ _, _ => s!"(Vector.replicate {len} {rv a} : {fc.emitTyOf inst.ty})"
      | _, _ => s!"(Zig.Vec.splat {rv a} : {fc.emitTyOf inst.ty})"
    let (env, l) := bindVal fc env inst.id s!"({term})"; (env, some l)
  | .arrayToVector a =>
    let (env, l) := bindLet fc env inst.id (fc.vecOfArray a (rv a) inst.ty); (env, some l)
  | .select pred a b =>
    let (env, l) := bindVal fc env inst.id s!"(Zig.Vec.select {rv pred} {rv a} {rv b})"
    (env, some l)
  | .reduce op a =>
    -- The vector's element type dispatches to the same scalar function `.arith`'s int/float
    -- branches call. Zig's integer `.Add`/`.Mul` reduce wraps (`docs/floats.md` has no analogous
    -- note for ints: wrapping is safe because integer `+`/`*` stay associative under wraparound).
    let child := match fc.valTy a with | .vector _ c => c | _ => 0
    let expr :=
      if fc.isFloatTy child then
        match op with
        | .add => Rhs.val s!"(Zig.Vec.reduce Zig.Float.add {rv a})"
        | .mul =>
          if fc.severalRoutes .mul a then .act s!"Zig.Vec.reduceM Zig.Float.mulRoutes {rv a}"
          else .val s!"(Zig.Vec.reduce Zig.Float.mul{fc.rtSuffix} {rv a})"
        | .min => .act s!"Zig.Vec.reduceM Zig.Float.minChk {rv a}"
        | .max => .act s!"Zig.Vec.reduceM Zig.Float.maxChk {rv a}"
        | .and | .or | .xor =>
          .act (placeholder "bitwise @reduce of a float vector")
      else if fc.tyOfId child == .bool then
        -- A `bool` vector: the safety checks of a vector op (`cmp_vector`, then `reduce .Or`).
        match op with
        | .and => .val s!"(Zig.Vec.reduce (· && ·) {rv a})"
        | .or => .val s!"(Zig.Vec.reduce (· || ·) {rv a})"
        | .xor => .val s!"(Zig.Vec.reduce (· ^^ ·) {rv a})"
        | _ => .act (placeholder "arithmetic @reduce of a bool vector")
      else
        let sgn := if fc.tySigned child then "true" else "false"
        match op with
        | .and => .val s!"(Zig.Vec.reduce (· &&& ·) {rv a})"
        | .or => .val s!"(Zig.Vec.reduce (· ||| ·) {rv a})"
        | .xor => .val s!"(Zig.Vec.reduce (· ^^^ ·) {rv a})"
        | .min => .val s!"(Zig.Vec.reduce (Zig.min {sgn}) {rv a})"
        | .max => .val s!"(Zig.Vec.reduce (Zig.max {sgn}) {rv a})"
        | .add => .val s!"(Zig.Vec.reduce Zig.addWrap {rv a})"
        | .mul => .val s!"(Zig.Vec.reduce Zig.mulWrap {rv a})"
    let (env, l) := bindLet fc env inst.id expr; (env, some l)
  | .shuffle a b mask =>
    -- The mask is comptime-known: pick each lane directly into a `Zig.Vec` literal instead of a
    -- runtime shuffle function (`ZigLean/Vec.lean`).
    let laneText (lane : ShuffleLane) : String :=
      match lane with
      | .a idx => s!"{rv a}.lanes[{idx}]!"
      | .b idx =>
        match b with
        | some bv => s!"{rv bv}.lanes[{idx}]!"
        | none => placeholder "shuffle mask reads 'b' with no second source"
      | .undef => placeholder "an `undefined` shuffle lane"
      | .value v => rv v
    let (env, l) := bindVal fc env inst.id
      s!"((⟨{vectorLit (mask.map laneText)}⟩ : {fc.emitTyOf inst.ty}))"
    (env, some l)
  | .bit op a b =>
    let f := match op with | .and => "&&&" | .or => "|||" | .xor => "^^^"
    let (env, l) := bindVal fc env inst.id s!"({rv a} {f} {rv b})"; (env, some l)
  | .not a =>
    let expr := match fc.valTy a with
      | .bool => s!"!{rv a}"
      | _ => s!"~~~{rv a}"
    let (env, l) := bindVal fc env inst.id s!"({expr})"; (env, some l)
  | .neg a =>
    if fc.isFloat a then
      let (env, l) := bindVal fc env inst.id s!"(Zig.Float.neg {rv a})"; (env, some l)
    else
      let (env, l) := bindAct fc env inst.id s!"Zig.neg {if fc.valSigned a then "true" else "false"} {rv a}"
      (env, some l)
  | .abs a =>
    let expr := if fc.isFloat a then Rhs.val s!"(Zig.Float.abs {rv a})"
      else .val s!"(Zig.absInt {if fc.valSigned a then "true" else "false"} {rv a})"
    let (env, l) := bindLet fc env inst.id expr; (env, some l)
  | .shift op a b =>
    let sgn := if fc.valSigned a then "true" else "false"
    -- The count of a width that is not a power of two can reach the width: illegal behaviour
    -- that only a safety check (`shiftRhsTooBig`) catches (`Zig.shiftCountOk`). A shift
    -- that runs only after that check of its own count has passed (`fc.shiftCountGuarded`) is
    -- total; every other one checks its count itself (`Zig.shlChk`, `Zig.shrChk`).
    let countChecked := match fc.valTy a, b with
      | .int _ w, .int _ k => k < w || k == 0
      | .int _ w, _ => w &&& (w - 1) == 0 || fc.shiftCountGuarded inst.id b w  -- a power of two (or `u0`)
      | _, _ => true
    let expr : Rhs := match op with
      | .shl => if countChecked then .val s!"(Zig.shl {rv a} {rv b})" else .act s!"Zig.shlChk {rv a} {rv b}"
      | .shr =>
        if countChecked then .val s!"(Zig.shr {sgn} {rv a} {rv b})" else .act s!"Zig.shrChk {sgn} {rv a} {rv b}"
      | .shlSat => .val s!"(Zig.shlSat {sgn} {rv a} {rv b})"
      | .shlExact => .act s!"Zig.shlExact {sgn} {rv a} {rv b}"
      | .shrExact => .act s!"Zig.shrExact {sgn} {rv a} {rv b}"
    let (env, l) := bindLet fc env inst.id expr; (env, some l)
  | .cmp op a b =>
    let expr :=
      if fc.isFloat a then
        match op with
        | .lt => s!"Zig.Float.lt {rv a} {rv b}" | .le => s!"Zig.Float.le {rv a} {rv b}"
        | .gt => s!"Zig.Float.gt {rv a} {rv b}" | .ge => s!"Zig.Float.ge {rv a} {rv b}"
        | .eq => s!"Zig.Float.eq {rv a} {rv b}" | .ne => s!"Zig.Float.ne {rv a} {rv b}"
      else
        let sgn := if fc.valSigned a then "true" else "false"
        match op with
        | .lt => s!"Zig.lt {sgn} {rv a} {rv b}" | .le => s!"Zig.le {sgn} {rv a} {rv b}"
        | .gt => s!"Zig.gt {sgn} {rv a} {rv b}" | .ge => s!"Zig.ge {sgn} {rv a} {rv b}"
        | .eq => s!"{rv a} == {rv b}" | .ne => s!"{rv a} != {rv b}"
    -- The order of two pointers is the order of their addresses (`Zig.ptrAddr`).
    let ptrOrder := match fc.valTy a, op with
      | .ptr .., .lt => some s!"Zig.ptrLt {rv a} {rv b}"
      | .ptr .., .le => some s!"Zig.ptrLe {rv a} {rv b}"
      | .ptr .., .gt => some s!"Zig.ptrLt {rv b} {rv a}"
      | .ptr .., .ge => some s!"Zig.ptrLe {rv b} {rv a}"
      | _, _ => none
    -- `==` on pointers compares the addresses (`addrPtr`), also for optional pointers
    -- (`Zig.optPtrEqAddr`).
    let optAddrPtr (t : Ty) := match t with | .optional c => addrPtr (fc.tyOfId c) | _ => false
    let eqFn := if addrPtr (fc.valTy a) || addrPtr (fc.valTy b) then some "Zig.ptrEqAddr"
      else if optAddrPtr (fc.valTy a) || optAddrPtr (fc.valTy b) then some "Zig.optPtrEqAddr"
      else none
    let expr : Rhs := match ptrOrder, op, eqFn with
      | some e, _, _ => .act s!"{fc.callMName} ({e})"
      | none, .eq, some f => .act s!"{fc.callMName} ({f} {rv a} {rv b})"
      | none, .ne, some f => .act s!"{fc.callMName} (do pure (!(← {f} {rv a} {rv b})))" (nested := 1)
      | none, .eq, none => ((fc.packedEq? a (rv a) (rv b)).map Rhs.act).getD (.val s!"({expr})")
      | none, .ne, none => ((fc.packedEq? a (rv a) (rv b)).map
          (fun e => Rhs.act s!"(do pure (!(← {e})))" (nested := 1))).getD (.val s!"({expr})")
      | none, _, _ => .val s!"({expr})"
    let (env, l) := bindLet fc env inst.id expr; (env, some l)
  | .boolAnd a b => let (env, l) := bindVal fc env inst.id s!"({rv a} && {rv b})"; (env, some l)
  | .boolOr a b => let (env, l) := bindVal fc env inst.id s!"({rv a} || {rv b})"; (env, some l)
  | .intCast safe a =>
    let (env, l) := bindLet fc env inst.id (fc.enumIntCast safe a inst.ty (rv a)); (env, some l)
  | .trunc a =>
    let (env, l) := bindVal fc env inst.id s!"(Zig.trunc {fc.tyBits inst.ty} {rv a})"
    (env, some l)
  | .bitcast safe a =>
    if fc.isPlace a then (env, none) else
    if (fc.valTyId? a).any (inMemoryCoercion? fc.types fc.layouts · inst.ty) then
      let (env, l) := bindLet fc env inst.id (.val s!"({rv a})"); (env, some l)
    else
    let isErr (t : Ty) : Bool := match t with | .errorSet _ => true | _ => false
    if isErr (fc.valTy a) != isErr (fc.tyOfId inst.ty) then
      -- `@intFromError`/`@errorFromInt` over the compilation's numbering (`errorTable`, L10).
      let expr := if isErr (fc.valTy a) then
          s!"Zig.intFromErrorIn {fc.dialect.errorSetBits} errorTable {rv a}"
        else s!"Zig.errorFromIntIn errorTable {rv a}"
      let (env, l) := bindAct fc env inst.id (fc.liftR expr); (env, some l)
    else
    if let some expr := fc.logicalBitCastExpr? safe a inst.ty (rv a) then
      let (env, l) := bindAct fc env inst.id expr; (env, some l)
    else
    if let some fromArray := (fc.valTyId? a).bind (vectorLaneCast? fc.types · inst.ty) then
      -- Zig ≤0.16 `[n]T` ↔ `@Vector(n, T)`: lane `i` is item `i` (`Check.lean`, L09).
      let expr := if fromArray then fc.vecOfArray a (rv a) inst.ty
        else .val s!"({rv a} : {fc.emitValTy a}).lanes"
      let (env, l) := bindLet fc env inst.id expr; (env, some l)
    else
    if let some s := (fc.valTyId? a).filter (reprCastApplies fc.dialect.bitCast fc.types · inst.ty) then
      -- Zig ≤0.16 `@bitCast` of an array, `extern` struct or `extern` union: the memory bytes
      -- reinterpreted (`Zig.reprCast`, padding bytes undefined; `docs/aggregate-casts.md`),
      -- with the profile's storage encodings of both sides (`FCtx.storageExpr`); an optional
      -- item's flag byte other than 0 or 1 is `.unspecified` (`Zig.Enc.optionRepr`).
      let cast := s!"Zig.reprCast ({fc.emitTyOf inst.ty}) ({rv a} : {fc.emitValTy a})"
      let (env, l) := bindLet fc env inst.id <|
        fc.storageRhs s (reprOpt := true) <| fc.storageRhs inst.ty (.act cast) (reprOpt := true)
      (env, some l)
    else
    if isEnumTy (fc.valTy a) || isEnumTy (fc.tyOfId inst.ty) then
      let (env, l) := bindLet fc env inst.id (fc.enumIntCast safe a inst.ty (rv a)); (env, some l)
    else
    let isPacked (t : Ty) : Bool := match t with | .struct _ "packed" _ => true | _ => false
    let isPackedU (t : Ty) : Bool := match t with | .union _ "packed" none _ => true | _ => false
    if (fc.valTyId? a).any (packedScalarCast fc.types · inst.ty) then
      -- A packed struct or union and another packable scalar of the same bit size: its bits
      -- (`Zig.Packed`; an undetermined bit, a NaN's, is `.unspecified`).
      let (env, l) := bindAct fc env inst.id
        s!"Zig.Packed.bitCast ({fc.emitTyOf inst.ty}) ({rv a} : {fc.emitValTy a})"
      (env, some l)
    else if isPackedU (fc.valTy a) then
      -- A packed union to its backing integer: the bits of its bytes.
      let get := match (fc.valTyId? a).bind fc.packedUBigBits with
        | some w => packedUOp true w "get"
        | none => "Zig.PackedU.get"
      let expr := s!"{get} ({fc.emitTyOf inst.ty}) {rv a}.bytes"
      let (env, l) := bindAct fc env inst.id expr; (env, some l)
    else if isPackedU (fc.tyOfId inst.ty) then
      -- A backing integer to a packed union (0.16.0 `union_init`: every field has its width).
      let size := (fc.layouts[inst.ty]?.bind (·.size)).getD 0
      let u := fc.emitTyOf inst.ty
      let (env, l) := bindVal fc env inst.id
        (rawUnionInit u "packed" size (rv a) (fc.emitValTy a) (fc.packedUBigBits inst.ty))
      (env, some l)
    else if isPacked (fc.valTy a) then
      -- A packed struct to its backing integer (`.unspecified` for a NaN field's bits).
      let toBits := if (fc.valTyId? a).any (packedHasMask fc.types) then
        Rhs.act s!"Zig.Packed.toBits? {rv a}" else .val s!"(Zig.Packed.toBits {rv a})"
      let (env, l) := bindLet fc env inst.id toBits; (env, some l)
    else if isPacked (fc.tyOfId inst.ty) then
      let expr := s!"Zig.Packed.ofBits? (α := {fc.emitTyOf inst.ty}) {rv a}"
      let (env, l) := bindAct fc env inst.id expr; (env, some l)
    else if fc.valTy a == .bool && fc.tyOfId inst.ty != .bool then
      -- `@intFromBool` (a `bitcast` `bool` → `u1`; `std.atomic.Value.bitSet`).
      let (env, l) := bindVal fc env inst.id s!"(if {rv a} then 1 else 0 : {fc.emitTyOf inst.ty})"
      (env, some l)
    else if fc.valTy a != .bool && fc.tyOfId inst.ty == .bool then
      let (env, l) := bindVal fc env inst.id s!"({rv a} == 1)"
      (env, some l)
    else
    let srcPtr := fc.isPtr a
    let dstPtr := fc.isPtrTy inst.ty
    let isInt (t : Ty) : Bool := match t with | .int .. => true | _ => false
    -- `@alignCast`: a cast between pointer types (optional or not, slices too) to a stricter
    -- alignment checks the operand's address itself (`Zig.checkAlign`), whatever else the cast
    -- does (unwrap, wrap, null conversion); null passes, as in Zig. In a safe build the AIR
    -- tests the address before the cast, so this check then never fails. A place has no
    -- address in the model.
    let alignCheck? : Option String :=
      -- A pointer type or an optional pointer type: (optional, slice).
      let ptrLike (t : Ty) : Option (Bool × Bool) := match t with
        | .ptr size .. => some (false, size == "slice")
        | .optional c => match fc.tyOfId c with
          | .ptr size .. => some (true, size == "slice")
          | _ => none
        | _ => none
      let align := fc.ptrAlignOf inst.ty
      match ptrLike (fc.valTy a), ptrLike (fc.tyOfId inst.ty) with
      | some (optional, slice), some _ =>
        if fc.isPlace a || fc.isBytePlace a ||
            align ≤ ((fc.valTyId? a).map fc.ptrAlignOf).getD 1 then none
        else
          let item := if slice then ".ptr" else ""
          some (if optional then s!"({rv a}).forM (fun p => Zig.checkAlign {align} p{item})"
            else s!"Zig.checkAlign {align} {rv a}{item}")
      | _, _ => none
    -- `conv` after the alignment check, if the cast has one.
    let aligned (conv : Rhs) : Rhs := match alignCheck? with
      | some check => conv.wrap (s!"(do {fc.callMName} ({check}); {·})")
      | none => conv
    if srcPtr && isInt (fc.tyOfId inst.ty) then
      -- `@intFromPtr`.
      let expr := if fc.ptrBits == 64 || fc.tyBits inst.ty != fc.ptrBits then
          Rhs.act s!"{fc.callMName} (do pure (BitVec.ofInt {fc.tyBits inst.ty} (← Zig.ptrAddr {rv a})))" (nested := 1)
        -- The address must fit the target's address space (`Zig.ptrAddrOf`).
        else .act s!"{fc.callMName} (Zig.ptrAddrOf {fc.ptrWidthTerm} {rv a})"
      let (env, l) := bindLet fc env inst.id expr; (env, some l)
    else if isInt (fc.valTy a) && dstPtr then
      -- `@ptrFromInt`, after its own address check (`Zig.checkAddr`).
      let nullable := nullablePtrTy fc.types fc.layouts inst.ty
      let fromAddr := if nullable then "Zig.ptrFromAddrNullable" else "Zig.ptrFromAddr"
      let expr := s!"{fc.callMName} ({fc.checkAddr inst.ty (!nullable) (rv a)}{fromAddr} ({rv a}).toNat)"
      let (env, l) := bindAct fc env inst.id expr; (env, some l)
    else if srcPtr && fc.nullableVal a && fc.isOptScalarPtr (fc.tyOfId inst.ty) then
      -- A C/allowzero pointer to `?*T`: address zero is the explicit `none`.
      let (env, l) := bindLet fc env inst.id (aligned (.act s!"{fc.callMName} (Zig.ptrToOptional {rv a})"))
      (env, some l)
    else if dstPtr && nullablePtrTy fc.types fc.layouts inst.ty && fc.isOptScalarPtr (fc.valTy a) then
      -- `?*T` to a C/allowzero pointer: `none` is address zero.
      let (env, l) := bindLet fc env inst.id (aligned (.val s!"(Zig.ptrOfOptional {rv a})"))
      (env, some l)
    else
    let srcOptPtr := (fc.valTyId? a).any (optSinglePtrTy fc.types fc.layouts)
    if srcOptPtr && dstPtr then
      -- `?*T` → `*U`: unwrap, null throws (`ZigLean/Mem/Repr.lean`).
      let (env, l) := bindLet fc env inst.id (aligned (.act s!"Zig.optPtrUnwrap {rv a}"))
      (env, some l)
    else if srcOptPtr && isInt (fc.tyOfId inst.ty) then
      -- `@intFromPtr` of `?*T`: null is 0; at 32 bits a pointer's address must fit
      -- (`Zig.optPtrAddrOf`, as `Zig.ptrAddrOf` for `*T`).
      let expr := if fc.ptrBits == 64 || fc.tyBits inst.ty != fc.ptrBits then
          Rhs.act s!"{fc.callMName} (do pure (BitVec.ofInt {fc.tyBits inst.ty} (← Zig.optPtrAddr {rv a})))" (nested := 1)
        else .act s!"{fc.callMName} (Zig.optPtrAddrOf {fc.ptrWidthTerm} {rv a})"
      let (env, l) := bindLet fc env inst.id expr; (env, some l)
    else if isInt (fc.valTy a) && optSinglePtrTy fc.types fc.layouts inst.ty then
      -- `@ptrFromInt` to `?*T`: 0 is null.
      let expr := s!"{fc.callMName} ({fc.checkAddr inst.ty false (rv a)}Zig.optPtrFromAddr ({rv a}).toNat)"
      let (env, l) := bindAct fc env inst.id expr; (env, some l)
    else if srcPtr && dstPtr && fc.nullableVal a &&
        !(nullablePtrTy fc.types fc.layouts inst.ty) then
      let (env, l) := bindLet fc env inst.id (aligned (.act s!"{fc.callMName} (Zig.ptrRequireNonNull {rv a})"))
      (env, some l)
    else
    -- `@errorCast` to a set that lacks some source error checks its error itself.
    let narrowedTo : Option (Array String) := match fc.valTy a, fc.tyOfId inst.ty with
      | .errorSet src, .errorSet (some dst) => if src.any (·.all dst.contains) then none else some dst
      | _, _ => none
    if let some dst := narrowedTo then
      let names := ", ".intercalate (dst.toList.map fun n => (repr n).pretty)
      let (env, l) := bindAct fc env inst.id s!"Zig.errorIn [{names}] {rv a}"; (env, some l)
    else
    let srcFloat := fc.isFloat a
    let dstFloat := fc.isFloatTy inst.ty
    let expr :=
      if srcFloat && !dstFloat then Rhs.act s!"Zig.Float.toBits? {rv a}"
      else if !srcFloat && dstFloat then .val s!"((Zig.Float.ofBits {rv a}) : {fc.emitTyOf inst.ty})"
      else
        -- The cast is the operand itself (`*T` → `*U`, `?*T` → `?*U`, slices), wrapped if it
        -- makes an optional pointer of a pointer (`*T` → `?*U`).
        let toOptional := match fc.valTy a, fc.tyOfId inst.ty with
          | .ptr .., .optional _ => true
          | _, _ => false
        let value := rv a
        let value := if toOptional then s!"(some {value})" else value
        match alignCheck? with
        | some check => .act s!"{fc.callMName} ({check} >>= fun _ => pure {value})"
        | none => .val (if toOptional then value else s!"({value})")
    let (env, l) := bindLet fc env inst.id expr; (env, some l)
  | .floatRound op a =>
    -- Only f80's legacy extension changes rounding; vector lanes carry their scalar type here.
    let legacyRt := fc.zigBefore016 && fc.dialect.floatSemantics == .compilerRt &&
      fc.tyOfId inst.ty == .float 80
    -- Zig 0.17.1's f80 `@trunc` keeps a pseudo-denormal whose f128 extension is zero.
    let trunc017 := fc.dialect.version.compilerRt == .v017 && fc.dialect.floatSemantics == .compilerRt &&
      fc.tyOfId inst.ty == .float 80
    -- The legacy routine, beside the IEEE function where the build may compute that one.
    let legacy (op : HelperOp) (f : String) : String :=
      if fc.severalRoutes op a then
        s!"Zig.Float.agree (Zig.Float.{f}RtLegacyChk {rv a}) [Zig.Float.{f}Chk {rv a}]"
      else if legacyRt then s!"Zig.Float.{f}RtLegacyChk {rv a}" else s!"Zig.Float.{f}Chk {rv a}"
    let expr := match op with
      | .floor => legacy .floor "floor"
      | .ceil => legacy .ceil "ceil"
      | .trunc => s!"Zig.Float.{if trunc017 then "truncRt017Chk" else "truncChk"} {rv a}"
      | .round => s!"Zig.Float.roundChk {rv a}"
    let (env, l) := bindAct fc env inst.id expr; (env, some l)
  | .sqrt a =>
    let f := if fc.zigBefore016 && fc.valTy a == .float 128 then "Zig.Float.sqrtF128ViaF64"
      else if fc.zigBefore016 && fc.aarch64Floats && fc.valTy a == .float 80 then
        "Zig.Float.sqrtF80ViaF64"
      else "Zig.Float.sqrt"
    let expr := if fc.severalRoutes .sqrt a then
        Rhs.act s!"Zig.Float.agree (pure ({f} {rv a})) [pure (Zig.Float.sqrt {rv a})]"
      else .val s!"({f} {rv a})"
    let (env, l) := bindLet fc env inst.id expr; (env, some l)
  | .libm op a =>
    let opName := match op with
      | .sin => ".sin" | .cos => ".cos" | .tan => ".tan" | .exp => ".exp"
      | .exp2 => ".exp2" | .log => ".log" | .log2 => ".log2" | .log10 => ".log10"
    -- The profile's own family (`Zig.LibmImpl`, MTH-02): two targets' `@sin` are unrelated, and so
    -- are two calls.
    let (env, l) := bindAct fc env inst.id s!"{fc.callMName} (Zig.Float.libmCall libmImpl {opName} {rv a})"
    (env, some l)
  | .mulAdd a b c =>
    let fmt := match fc.valTy a with | .float n => n | _ => 0
    let (env, l) := bindLet fc env inst.id (fc.mulAddExpr fmt (rv a) (rv b) (rv c)); (env, some l)
  | .floatConv a =>
    let fmt := fc.floatFmtTerm inst.ty
    let f := if fc.tyOfId inst.ty == .float 16 && fc.severalRoutes .conv16 a then "convRoutes"
      else s!"conv{fc.rtSuffix}Chk"
    let (env, l) := bindAct fc env inst.id s!"Zig.Float.{f} {fmt} {rv a}"
    (env, some l)
  | .floatFromInt a =>
    let fmt := fc.floatFmtTerm inst.ty
    let sgn := if fc.valSigned a then "true" else "false"
    let (env, l) := bindVal fc env inst.id s!"(Zig.Float.ofInt {fmt} {sgn} {rv a})"; (env, some l)
  | .intFromFloat safe a =>
    let sgn := if fc.tySigned inst.ty then "true" else "false"
    let n := fc.tyBits inst.ty
    let safeStr := if safe then "true" else "false"
    let (env, l) := bindAct fc env inst.id s!"Zig.Float.toInt {sgn} {n} {safeStr} {rv a}"
    (env, some l)
  | .fastBin op a b =>
    let (env, l) := bindLet fc env inst.id (fc.fastBinExpr op a b (rv a) (rv b)); (env, some l)
  | .fastUn op a =>
    let (env, l) := bindLet fc env inst.id (fc.fastUnExpr op a inst.ty (rv a)); (env, some l)
  | .isNull a =>
    let expr := if fc.isRaw a then Rhs.act (fc.liftR s!"(·.isNone) <$> {fc.rawOption env a}")
      else if fc.isPtr a then .act s!"{fc.callMName} (Zig.ptrIsNull {rv a})" else
      match fc.addrOptOf? a with
      | some t => .act (fc.liftR s!"Zig.optPtrIsNull {optAddrTerm t (rv a)}")
      | none => .val s!"(({rv a}).isNone)"
    let (env, l) := bindLet fc env inst.id expr; (env, some l)
  | .isNonNull a =>
    let expr := if fc.isRaw a then Rhs.act (fc.liftR s!"(·.isSome) <$> {fc.rawOption env a}")
      else if fc.isPtr a then .act s!"{fc.callMName} (do pure (!(← Zig.ptrIsNull {rv a})))" (nested := 1)
      else match fc.addrOptOf? a with
      | some t => .act (fc.liftR s!"Zig.optPtrIsSome {optAddrTerm t (rv a)}")
      | none => .val s!"(({rv a}).isSome)"
    let (env, l) := bindLet fc env inst.id expr; (env, some l)
  | .optPayload a =>
    let expr := if fc.isRaw a then fc.rawPart inst s!"{fc.rawOption env a} >>= Zig.optPayload"
      else if fc.isPtr a then .act s!"{fc.callMName} (Zig.ptrRequireNonNull {rv a})"
      else .act s!"Zig.optPayload {rv a}"
    let (env, l) := bindLet fc env inst.id expr; (env, some l)
  | .wrapOptional a => let (env, l) := bindVal fc env inst.id s!"(some {rv a})"; (env, some l)
  | .isNullPtr isNull p =>
    -- `?*T`: the payload is the flag (null = address 0). `?noreturn`: no bytes, always null.
    -- Every other `?T` (also `?*allowzero T`) but an error set: a flag byte after the payload.
    let flagged (c : TyId) := fc.storageExpr c
      s!"Zig.optIsSome ({emitTy (ptrBits := fc.ptrBits) fc.structNames fc.types (fc.tyOfId c)}) {rv p}"
    let some' := match fc.pointeeOf p with
      | .optional c => match fc.tyOfId c with
        | .ptr .. => match fc.addrOpt? c with
          | some t => s!"(do {fc.liftR s!"Zig.optPtrIsSome {optAddrTerm t s!"(← {fc.loadMem p (rv p)})"}"})"
          | none => flagged c
        | .noreturn => s!"(·.isSome) <$> {fc.loadMem p (rv p)}"
        | .errorSet (some names) => s!"{errOp fc.errBits "optionalErrorIsSome"} {emitErrorDomain names} {fc.ptrAlign p} {rv p}"
        | _ => flagged c
      | _ => placeholder "is_null_ptr of a non-optional"
    let expr := if isNull then s!"(!·) <$> {some'}" else some'
    let nested := match fc.pointeeOf p with
      | .optional c => if (fc.addrOpt? c).isSome then 1 else 0
      | _ => 0
    let (env, l) := bindAct fc env inst.id expr nested; (env, some l)
  | .optPayloadPtr set p =>
    let expr := match set, fc.pointeeOf p with
      | true, .optional c =>
        -- An ordinary optional pointer or error set has no flag: the payload write sets it.
        -- `?noreturn` has none either, and no payload can be written (native code: a no-op).
        let noFlag := match fc.tyOfId c with
          | .ptr .. => !nullablePtrTy fc.types fc.layouts c
          | .errorSet _ | .noreturn => true
          | _ => false
        if noFlag then fc.sameAddrExpr p inst.ty (rv p) else .act <| fc.storageExpr c
          s!"Zig.optSetSome ({emitTy (ptrBits := fc.ptrBits) fc.structNames fc.types (fc.tyOfId c)}) {rv p}"
      | _, _ => fc.sameAddrExpr p inst.ty (rv p)
    let (env, l) := bindLet fc env inst.id expr; (env, some l)
  | .isErrPtr _ p | .errPayloadPtr _ p | .errCodePtr p =>
    -- `Zig.errIsErrAt` & co. (`ZigLean/Mem/Enc.lean`) take the payload type.
    let payload := match fc.pointeeOf p with
      | .errorUnion _ c => emitTy (ptrBits := fc.ptrBits) fc.structNames fc.types (fc.tyOfId c)
      | _ => placeholder "an error-union pointer op on another type"
    let a := fc.ptrAlign p
    let domain := match fc.pointeeOf p with
      | .errorUnion set _ => match fc.tyOfId set with
        | .errorSet (some names) => some (emitErrorDomain names)
        | _ => none
      | _ => none
    let isErr := match domain with
      | some d => s!"{errOp fc.errBits "finiteErrIsErrAt"} {d}"
      | none => errOp fc.errBits "errIsErrAt"
    let code := match domain with
      | some d => s!"{errOp fc.errBits "finiteErrCodeAt"} {d}"
      | none => errOp fc.errBits "errCodeAt"
    let expr := match inst.op with
      | .isErrPtr true _ => Rhs.act s!"{isErr} ({payload}) {a} {rv p}"
      | .isErrPtr false _ => .act s!"(!·) <$> {isErr} ({payload}) {a} {rv p}"
      | .errPayloadPtr true _ => .act s!"{errOp fc.errBits "errSetOk"} ({payload}) {a} {rv p}"
      | .errPayloadPtr false _ =>
        fc.projectExpr p inst.ty (rv p) s!"{errOp fc.errBits "errPayloadPtr"} ({payload})"
      | _ => .act s!"{code} ({payload}) {a} {rv p}"
    let expr := match fc.pointeeOf p with
      | .errorUnion _ child => fc.storageRhs child expr
      | _ => expr
    let (env, l) := bindLet fc env inst.id expr; (env, some l)
  | .isErr a =>
    let expr := if fc.isRaw a then Rhs.act (fc.liftR s!"Zig.isErr <$> {fc.rawErrUnion env a}")
      else .val s!"(Zig.isErr {rv a})"
    let (env, l) := bindLet fc env inst.id expr; (env, some l)
  | .isNonErr a =>
    let expr := if fc.isRaw a then Rhs.act (fc.liftR s!"Zig.isNonErr <$> {fc.rawErrUnion env a}")
      else .val s!"(Zig.isNonErr {rv a})"
    let (env, l) := bindLet fc env inst.id expr; (env, some l)
  | .errPayload a =>
    let expr := if fc.isRaw a then fc.rawPart inst s!"{fc.rawErrUnion env a} >>= Zig.unwrapPayload"
      else .act (fc.liftR s!"Zig.unwrapPayload {rv a}")
    let (env, l) := bindLet fc env inst.id expr; (env, some l)
  | .errCode a =>
    let eu := if fc.isRaw a then s!"{fc.rawErrUnion env a} >>= Zig.unwrapErr" else s!"Zig.unwrapErr {rv a}"
    let (env, l) := bindAct fc env inst.id (fc.liftR eu); (env, some l)
  | .wrapErrPayload a =>
    let ety := fc.emitTyOf inst.ty
    let (env, l) := bindVal fc env inst.id s!"((.ok {rv a}) : {ety})"; (env, some l)
  | .wrapErr a =>
    let ety := fc.emitTyOf inst.ty
    let (env, l) := bindVal fc env inst.id s!"((.error {rv a}) : {ety})"; (env, some l)
  | .isNamedEnum a =>
    let (env, l) := bindVal fc env inst.id s!"({fc.emitValTy a}.{fc.helperName (fc.valTy a) "isNamed"} {rv a})"
    (env, some l)
  | .unionTag a =>
    let expr := if !fc.isRaw a then Rhs.val s!"({fc.emitValTy a}.{fc.helperName (fc.valTy a) "tag"} {rv a})"
      else match (fc.valTyId? a).bind (fc.unionVariant? · 0) with
        | some (_, _, to, _) =>
          .act (fc.liftR (fc.storageExpr inst.ty s!"Zig.Bytes.get ({fc.emitTyOf inst.ty}) {rv a} {to}"))
        | none => .act (placeholder "union_tag of an untagged union")
    let (env, l) := bindLet fc env inst.id expr
    (env, some l)
  | .unionInit idx a =>
    let expr := match fc.tyOfId inst.ty, fc.unionField? (fc.tyOfId inst.ty) idx with
      | .union _ layout none fields, some (u, _, _) =>
        let t := ((fields[idx]?).map fun (_, fty) => fc.emitTyOf fty).getD "Unit"
        let expr := Rhs.val (rawUnionInit u layout ((fc.layouts[inst.ty]?.bind (·.size)).getD 0) (rv a) t
          (fc.packedUBigBits inst.ty))
        match fields[idx]? with
        | some (_, fty) => fc.storageRhs fty expr
        | none => expr
      | _, some (u, f, true) => .val s!"{u}.{fc.memberName (fc.tyOfId inst.ty) f}"
      | _, some (u, f, false) => .val s!"({u}.{fc.memberName (fc.tyOfId inst.ty) f} {rv a})"
      | _, none => .act (placeholder "union_init of a non-union type")
    let (env, l) := bindLet fc env inst.id expr; (env, some l)
  | .runtimeNavPtr g =>
    -- The current thread's instance of the `threadlocal` global whose key (the block of the
    -- main thread's instance) is `globalIds[g]` (§Thread-local storage).
    let (env, l) := bindAct fc env inst.id s!"Zig.tlsPtr {fc.globalIds[g]!}"; (env, some l)
  | .alloc =>
    if fc.escaping.contains inst.id then
      -- The pointer to the local's stack block (made at function entry: `emitFunctionDef`).
      let field := (fc.allocFields.find? (·.1 == inst.id)).map (·.2) |>.getD s!"local{inst.id}"
      let (env, l) := bindVal fc env inst.id s!"(← get).{field}" (nested := 1); (env, some l)
    else (env, none)
  | .fieldPtr base idx =>
    if fc.isMemPtr base then
      -- A bit-pointer points to the host integer: the base's own address.
      let off := if fc.hostSize inst.ty != 0 then 0 else fc.fieldOffset base idx
      let (env, l) := bindLet fc env inst.id
        (fc.projectExpr base inst.ty (rv base) s!"·.add {off}" (zero := off == 0))
      (env, some l)
    else (env, none)
  | .fieldParentPtr fieldPtr idx =>
    if fc.isMemPtr fieldPtr then
      -- The parent is not a packed struct (`CheckCtx.checkPackedLayout`).
      let off := fc.fieldOffsetOfPtrTy inst.ty idx
      let q := fc.projectExpr fieldPtr inst.ty (rv fieldPtr) s!"·.add (-({off} : Int))" (zero := off == 0)
      -- A parent with no defined layout (`parentUnchecked`: an `auto` struct or union, a tuple)
      -- must be a live, aligned object at `q` (`Zig.checkParent`; `docs/illegal-behavior.md`
      -- row 40).
      let expr := if parentUnchecked (fc.pointeeOf (.inst inst.id)) then
          let parent := (ptrChild fc.types inst.ty).getD 0
          let align := (fc.layouts[parent]?.bind (·.align)).getD 1
          q.wrap (s!"(do let q ← {·}; {fc.callMName} (Zig.checkParent {fc.sizeOf parent} {align} q >>= fun _ => pure q))")
            |> fun r => { r with nested := r.nested + 1 }
        else q
      let (env, l) := bindLet fc env inst.id expr
      (env, some l)
    else (env, none)
  | .setUnionTag ptr tag =>
    -- Old AIR retains a vestigial tag write for an extern or packed union with no tag.
    if let .union _ _ none _ := fc.pointeeOf ptr then (env, none) else
    if fc.isMemPtr ptr then
      -- Write the tag; the payload bytes stay (Zig).
      match fc.pointeeOf ptr with
      | .union _ _ (some tagTy) fields =>
        let to := ((unionOffsets fc.types fc.layouts tagTy (fields.map (·.2)) fc.errBits).map (·.1)).getD 0
        let ty := emitTy (ptrBits := fc.ptrBits) fc.structNames fc.types (fc.tyOfId tagTy)
        let align := Nat.min (fc.ptrAlign ptr) ((fc.layouts[tagTy]?.bind (·.align)).getD 1)
        (env, some <| .unit inst.id s!"Zig.store (α := {ty}) {align} ({rv ptr}.add {to}) {rv tag}")
      | _ => (env, some <| .unit inst.id (placeholder "set_union_tag of a non-union"))
    else
    match fc.unionFieldOfTag? (fc.pointeeOf ptr) tag with
    | some (u, f, _) => (env, some <| .unit inst.id (fc.modifyPlace ptr fun old => s!"({u}.{fc.helperName (fc.pointeeOf ptr) s!"setTag_{f}"} {old})"))
    | none => (env, some <| .unit inst.id (placeholder "set_union_tag with an unknown tag"))
  | .load ptr =>
    -- An unused load decodes nothing, so it needs no copy of the undefined parts either.
    if fc.raw.insts.contains inst.id && fc.isReferenced inst.id then
      let (term, act) := fc.loadRaw env ptr inst.ty
      let (env, l) := if act then bindAct fc env inst.id term else bindVal fc env inst.id term (nested := 1)
      (env, some l)
    else if let some (field, off) := fc.bytePlace? ptr then
      -- A byte local: a typed read decodes only the bytes read.
      if !fc.isReferenced inst.id then (env, none)
      else
        let child := ((fc.valTyId? ptr).bind (ptrChild fc.types)).getD 0
        let (env, l) := bindAct fc env inst.id
          (fc.storageExpr child s!"Zig.Bytes.get ({fc.pointeeTy ptr}) (← get).{field} {off}") (nested := 1)
        (env, some l)
    else if fc.isMemPtr ptr && fc.isVolatileVal ptr then
      -- L13 device mode (the checker admits it only with `--device-contract`): an event.
      let expr := fc.deviceStep s!"Zig.vload {deviceDefName} {fc.pointeeBits ptr} {fc.ptrAlign ptr} {rv ptr}"
      -- An unused read is still one event (`bindLet` names it `_iN`).
      let (env, l) := bindAct fc env inst.id expr; (env, some l)
    else if fc.isMemPtr ptr then
      if !fc.isReferenced inst.id then
        -- Keep the full access/read record, but do not decode a value with no runtime use.
        -- A bit-pointer reads its complete host, rather than only the field's byte width.
        let host := ((fc.valTyId? ptr).map fun t => (fc.hostAccess t "loadBits").2).getD 0
        let child := ((fc.valTyId? ptr).bind (ptrChild fc.types)).getD 0
        let size := if host != 0 then host else fc.sizeOf child
        let (p, align) := fc.accessAt ptr (rv ptr)
        (env, some <| .unit inst.id s!"Zig.loadDiscardBytes {size} {align} {p}")
      else
        let (env, l) := bindAct fc env inst.id (fc.loadMem ptr (rv ptr)); (env, some l)
    else
      let (place, binds) := fc.loadPlace ptr
      let (env, l) := bindVal fc env inst.id s!"({place})" binds; (env, some l)
  | .store ptr v =>
    let isRaw := fc.isRaw v
    if let some (field, off) := fc.bytePlace? ptr then
      let ty := fc.pointeeTy ptr
      let new := match v with
        | .undef _ => s!"Zig.Bytes.setUndef ({ty}) s.{field} {off}"
        | v => if isRaw then s!"Zig.Bytes.copy s.{field} {off} {rv v}"
          else match fc.nanConstBytes? v s!"Zig.Enc.encode ({rv v} : {ty})" with
            | some bytes => s!"Zig.Bytes.copy s.{field} {off} {bytes}"
            | none => s!"Zig.Bytes.set s.{field} {off} ({rv v} : {ty})"
      (env, some <| .unit inst.id (fc.pointeeStorageExpr ptr s!"modify (fun s => \{ s with {field} := {new} })"))
    else if fc.isMemPtr ptr && fc.isVolatileVal ptr then
      (env, some <| .unit inst.id <| fc.deviceStep
        s!"Zig.vstore {deviceDefName} {fc.pointeeBits ptr} {fc.ptrAlign ptr} {rv ptr} {rv v}")
    else if fc.isMemPtr ptr then
      -- A lane pointer into an element-stride vector stores at its lane's cell (`accessAt`).
      let (ty, (p, align)) := (fc.pointeeTy ptr, fc.accessAt ptr (rv ptr))
      -- A copy of a value with undefined parts: its bytes.
      if isRaw then (env, some <| .unit inst.id s!"Zig.storeBytes {p} {align} {rv v}") else
      let ptrTy? := fc.valTyId? ptr
      let hostAccess (name : String) : String × Nat :=
        (ptrTy?.map (fc.hostAccess · name)).getD (fc.bitsFn name, 0)
      let host := (hostAccess "storeBits").2
      let bitOff := (ptrTy?.map fc.bitOffset).getD 0
      match v with
      -- `undefined` through a bit-pointer: only the field's bits become undefined.
      | .undef _ =>
        if host != 0 then
          let bits := ((ptrTy?.bind (ptrChild fc.types)).bind (packedBits fc.types)).getD 0
          (env, some <| .unit inst.id s!"{(hostAccess "storeUndefBits").1} {bits} {host} {align} {bitOff} {p}")
        else
        -- `undefined`: every byte of the value becomes undefined.
        (env, some <| .unit inst.id (fc.pointeeStorageExpr ptr s!"Zig.storeUndef ({ty}) {align} {p}"))
      -- Partly `undefined`: one store of the value's bytes, with each `undefined` part undefined
      -- (`undefPartBytes?`; `Check.lean` rejects a part without a known place).
      | v =>
        if v.hasNestedUndef then
          let enc := s!"Zig.Enc.encode ({fc.resolveVal env v (undefFill := true)} : {ty})"
          match (ptrTy?.bind (ptrChild fc.types)).bind
              (fc.undefPartBytes? · v ((fc.nanConstBytes? v enc).getD enc)) with
          | some bytes =>
            (env, some <| .unit inst.id (fc.pointeeStorageExpr ptr s!"Zig.storeBytes {p} {align} {bytes}"))
          | none => (env, some <| .unit inst.id (placeholder "a store of a partly undefined value"))
        else
        if host != 0 then
          let f := hostAccess (if ptrTy?.any fc.laneBitPtr then "storeLane" else "storeBits")
          (env, some <| .unit inst.id s!"{f.1} (α := {ty}) {host} {align} {bitOff} {p} {rv v}")
        else
          -- A constant with a NaN: its bytes, with the NaN constants' exact bits.
          let store := match fc.nanConstBytes? v s!"Zig.Enc.encode ({rv v} : {ty})" with
            | some bytes => s!"Zig.storeBytes {p} {align} {bytes}"
            | none => s!"Zig.store (α := {ty}) {align} {p} {rv v}"
          (env, some <| .unit inst.id (fc.pointeeStorageExpr ptr store))
    -- A wholly `undefined` value reaches a place only as a store no read observes
    -- (`deadUndefStores`; any other is a stack block or a byte local): filler.
    else (env, some <| .unit inst.id (fc.storePlace ptr (fc.resolveVal env v (undefFill := v matches .undef _))))
  -- An atomic op is a sync op: the oracle picks the message or the place, and another thread can
  -- run first (`ZigLean/Conc/Call.lean`).
  | .atomicLoad ptr order =>
    -- A padded integer at big endian: the low bits of its ABI integer.
    let (bits, low) := match fc.atomicCell? ptr with
      | some (_, cell) => (cell, s!"Zig.trunc {fc.tyBits inst.ty} <$> ")
      | none => (fc.tyBits inst.ty, "")
    let o := orderTerm order
    -- `unordered` has its own ops, without the order (`ZigLean/Conc/AtomicWord.lean`).
    let expr := if order == .unordered then
        if fc.atomicPtr ptr then s!"Zig.atomicLoadUnorderedEncC ({fc.pointeeTy ptr}) {fc.ptrAlign ptr} {rv ptr}"
        else if fc.atomicTyped ptr then s!"{fc.atomicFn "atomicLoadUnorderedAsC"} ({fc.pointeeTy ptr}) {fc.ptrAlign ptr} {rv ptr}"
        else s!"{low}{fc.atomicFn "atomicLoadUnorderedC"} (n := {bits}) {fc.ptrAlign ptr} {rv ptr}"
      else if fc.atomicPtr ptr then s!"Zig.atomicLoadPtrC ({fc.pointeeTy ptr}) {o} {fc.ptrAlign ptr} {rv ptr}"
      else if fc.atomicTyped ptr then s!"{fc.atomicFn "atomicLoadAsC"} ({fc.pointeeTy ptr}) {o} {fc.ptrAlign ptr} {rv ptr}"
      else s!"{low}{fc.atomicFn "atomicLoadC"} (n := {bits}) {o} {fc.ptrAlign ptr} {rv ptr}"
    let (env, l) := bindAct fc env inst.id expr; (env, some l)
  | .atomicStore ptr v order =>
    -- A padded integer at big endian: extended to its ABI integer.
    let value := match fc.atomicCell? ptr with
      | some (signed, cell) => s!"(BitVec.{if signed then "signExtend" else "setWidth"} {cell} {rv v})"
      | none => rv v
    let args := s!"{fc.ptrAlign ptr} {rv ptr} {value}"
    let expr := if order == .unordered then
        if fc.atomicPtr ptr then s!"Zig.atomicStoreUnorderedEncC (α := {fc.pointeeTy ptr}) {args}"
        else if fc.atomicTyped ptr then s!"{fc.atomicFn "atomicStoreUnorderedAsC"} {args}"
        else s!"{fc.atomicFn "atomicStoreUnorderedC"} {args}"
      else
        let f := if fc.atomicPtr ptr then s!"Zig.atomicStorePtrC (α := {fc.pointeeTy ptr})"
          else if fc.atomicTyped ptr then fc.atomicFn "atomicStoreAsC" else fc.atomicFn "atomicStoreC"
        s!"{f} {orderTerm order} {args}"
    (env, some <| .unit inst.id expr)
  | .atomicRmw op order ptr v =>
    -- `RmwOp`'s constructors have the same names in `Air2Lean.RmwOp` (parsed AIR) and
    -- `Zig.RmwOp` (the model, `ZigLean/Mem/Thread.lean`).
    let opName := match op with
      | .xchg => "xchg" | .add => "add" | .sub => "sub" | .and => "and" | .nand => "nand"
      | .or => "or" | .xor => "xor" | .max => "max" | .min => "min"
    let opTerm := s!"Zig.RmwOp.{opName}"
    let signed := if fc.tySigned inst.ty then "true" else "false"
    let o := orderTerm order
    -- `Check.lean` admits only `.Xchg` on a pointer.
    let expr := if fc.atomicPtr ptr then s!"Zig.atomicXchgPtrC (α := {fc.pointeeTy ptr}) {o} {fc.ptrAlign ptr} {rv ptr} {rv v}"
      else if fc.atomicTyped ptr then s!"{fc.atomicFn "atomicRmwAsC"} {opTerm} {o} {fc.ptrAlign ptr} {rv ptr} {rv v}"
      else s!"{fc.atomicFn "atomicRmwC"} {opTerm} {signed} {o} {fc.ptrAlign ptr} {rv ptr} {rv v}"
    let (env, l) := bindAct fc env inst.id expr; (env, some l)
  | .cmpxchg weak ptr expected new succ fail =>
    let f := if fc.atomicPtr ptr then
        if weak then s!"Zig.cmpxchgWeakPtrC (α := {fc.pointeeTy ptr})" else s!"Zig.cmpxchgPtrC (α := {fc.pointeeTy ptr})"
      else if fc.atomicTyped ptr then
        fc.atomicFn (if weak then "cmpxchgWeakAsC" else "cmpxchgAsC")
      else fc.atomicFn (if weak then "cmpxchgWeakC" else "cmpxchgC")
    let expr := s!"{f} {orderTerm succ} {orderTerm fail} {fc.ptrAlign ptr} {rv ptr} {rv expected} {rv new}"
    let (env, l) := bindAct fc env inst.id expr; (env, some l)
  | .sliceLen s =>
    let expr := if fc.mem then s!"{rv s}.len"
      else s!"({fc.widthFn "Zig.len" s!"Zig.lenOf {fc.ptrBits}"} {rv s})"
    let (env, l) := bindVal fc env inst.id expr; (env, some l)
  | .sliceElemVal s i =>
    -- A pure function has the items (`Array`); a function that uses memory reads them, after
    -- its own bounds check (`FCtx.indexCheck?`: `.illegal` where no Sema check precedes it).
    let expr := if fc.mem then
        (fc.guardIndex s i rv (.act (fc.loadItem s i s!"{rv s}.ptr" (rv i)))).wrap (s!"{fc.itemMName s} ({·})")
      else .act (fc.liftR s!"{fc.widthFn "Zig.index" "Zig.indexOf"} {rv s} {rv i}")
    let (env, l) := bindLet fc env inst.id expr; (env, some l)
  | .ptrAdd sub p n =>
    let size := fc.sizeOf ((ptrChild fc.types inst.ty).getD 0)
    let (env, l) := bindLet fc env inst.id
      (fc.projectExpr p inst.ty (rv p) s!"·.{fc.itemPtrFn p n sub} {size} {rv n}" (zero := size == 0 || n matches .int _ 0))
    (env, some l)
  -- `&v[i]` of a lane pointer type (bit-packed or element-stride vector): the vector's address;
  -- the lane is in the type.
  | .elemPtr p i =>
    if lanePtrTy fc.layouts inst.ty then
      let (env, l) := bindVal fc env inst.id (rv p); (env, some l)
    else
    let size := fc.sizeOf ((ptrChild fc.types inst.ty).getD 0)
    let base := if fc.isSlice p then s!"{rv p}.ptr" else rv p
    let expr := fc.projectExpr p inst.ty base s!"·.{fc.itemPtrFn p i} {size} {rv i}"
      (zero := size == 0 || i matches .int _ 0)
    -- Forming `&s[i]` past the length is illegal also when no access follows.
    let (env, l) := bindLet fc env inst.id (fc.guardIndex p i rv expr (lift := true)); (env, some l)
  | .ptrElemVal p i =>
    let (env, l) := bindLet fc env inst.id
      ((fc.guardIndex p i rv (.act (fc.loadItem p i (rv p) (rv i)))).wrap (s!"{fc.itemMName p} ({·})"))
    (env, some l)
  | .arrayElemVal a i =>
    -- A vector's lanes are a `Vector` (`Zig.Vec.lanes`).
    if fc.isRaw a then
      let expr := match (fc.valTyId? a).bind (itemPart? fc.types fc.layouts) with
        | some (_, n, size) => fc.rawPart inst
          s!"Zig.Bytes.item ({fc.emitTyOf inst.ty}) {rv a} {n} {size} {rv i}"
        | none => .act (placeholder "an item without a known place")
      let (env, l) := bindLet fc env inst.id expr; (env, some l)
    else
    let items := match fc.valTy a with | .vector .. => s!"{rv a}.lanes" | _ => rv a
    let (env, l) := bindAct fc env inst.id (fc.liftR s!"{fc.widthFn "Zig.vindex" "Zig.vindexOf"} {items} {rv i}"); (env, some l)
  | .slice p len =>
    -- Each slicing checks its own bounds and sentinel (`docs/illegal-behavior.md` rows 5, 24).
    let (start, source) := fc.sliceSource p
    let start := (start.map rv).getD s!"(0 : BitVec {fc.ptrBits})"
    let checks := (source.map fun (n, srcSentinel) =>
        s!"Zig.checkSliceEnd {fc.countTerm rv n} {start} {rv len} {fc.sliceExtra inst.ty srcSentinel}").toList ++
      ((fc.sentinelCheck? inst.id inst.ty).map fun byte =>
        s!"Zig.checkSentinelByte {rv p} {rv len} ({byte} : BitVec 8)").toList
    -- A C/allowzero pointer sliced into a nonnullable slice must not be address zero (Sema's
    -- null check precedes; `Zig.ptrNonnull`).
    let checks := checks ++
      (if fc.nullableVal p && !nullablePtrTy fc.types fc.layouts inst.ty then
        [s!"Zig.ptrNonnull {rv p}"] else [])
    -- `@ptrCast` to `?[]T` slices a `?[*]T`: null stays null.
    let slice (ptr : String) := s!"(⟨{ptr}, {rv len}⟩ : {sliceTyName fc.ptrBits})"
    let value := match fc.valTy p with
      | .optional _ => s!"({rv p}.map fun q => {slice "q"})"
      | _ => slice (rv p)
    let expr := if checks.isEmpty then Rhs.val value
      else .act s!"{fc.callMName} ({" >>= fun _ => ".intercalate checks} >>= fun _ => pure {value})"
    let (env, l) := bindLet fc env inst.id expr; (env, some l)
  | .slicePtr sl => let (env, l) := bindVal fc env inst.id s!"{rv sl}.ptr"; (env, some l)
  | .arrayToSlice p =>
    let (ptr, len) := fc.itemsOf p (rv p)
    let slice (ptr : String) := s!"(⟨{ptr}, {len}⟩ : {sliceTyName fc.ptrBits})"
    let base := fc.sameAddrExpr p inst.ty ptr
    let expr := if base.isPure then Rhs.val (slice ptr)
      else base.wrap (s!"({·} >>= fun q => pure {slice "q"})")
    let (env, l) := bindLet fc env inst.id expr; (env, some l)
  | .sliceFieldPtr len p =>
    if fc.isMemPtr p then
      -- The length follows the pointer: `Zig.PtrWidth.bytes` (`ZigLean/Mem/Width.lean`).
      let (env, l) := bindLet fc env inst.id
        (fc.projectExpr p inst.ty (rv p) s!"·.add {fc.ptrBits / 8}" (zero := !len))
      (env, some l)
    else (env, none)
  | .memset dst v =>
    let (ptr, n) := fc.itemsOf dst (rv dst)
    -- A NaN constant item: its exact bits, as the integer of its width (same size and alignment).
    let itemTy := emitTy (ptrBits := fc.ptrBits) fc.structNames fc.types (fc.tyOfId (fc.itemTyId dst))
    let (item, v', bitsEnc) := match v, nanConstParts fc.types fc.layouts v with
      | .float .., #[(_, ty, w, bits)] => (s!"BitVec {w}", s!"(some ({bits} : BitVec {w}))",
          ((fc.floatBitsEnc? ty w).map fun enc => s!"letI : Zig.Enc (BitVec {w}) := {enc}; ").getD "")
      | .undef _, _ => (itemTy, "none", "")
      | _, _ => (itemTy, s!"(some {rv v})", "")
    (env, some <| .unit inst.id s!"{fc.callMName} ({fc.storageExpr (fc.itemTyId dst) s!"{bitsEnc}{fc.widthFn "Zig.memset" "Zig.memsetOf"} (α := {item}) {fc.ptrAlign dst} {ptr} {n} {v'}"})")
  | .memcpy move dst src =>
    -- The item count of the operand that has one. The source's count must agree: `Zig.memcpy`
    -- checks it (and the overlap) itself, `memmove` checks it first (`Zig.checkCopyLen`); with
    -- safety Sema checks it before either (`copyLenMismatch`).
    let hasLen (v : Val) : Bool :=
      fc.isSlice v || match fc.valTy v, fc.pointeeOf v with | .ptr "one" .., .array .. => true | _, _ => false
    let (dptr, dn) := fc.itemsOf dst (rv dst)
    let (sptr, sn) := fc.itemsOf src (rv src)
    let n := if hasLen dst then dn else sn
    let m := if hasLen src then sn else ((fc.copyCount? src).map (fc.countTerm rv)).getD n
    let size := fc.sizeOf (fc.itemTyId dst)
    let args := s!"{size} {fc.ptrAlign dst} {fc.ptrAlign src} {dptr} {sptr} {n}"
    let call := if !move then s!"{fc.widthFn "Zig.memcpy" "Zig.memcpyOf"} {args} {m}"
      else
        let mv := s!"{fc.widthFn "Zig.memmove" "Zig.memmoveOf"} {args}"
        if m == n then mv else s!"Zig.checkCopyLen {n} {m} >>= fun _ => {mv}"
    (env, some <| .unit inst.id s!"{fc.callMName} ({call})")
  | .tagName a =>
    let (env, l) := bindAct fc env inst.id (fc.liftR s!"{fc.emitValTy a}.{fc.helperName (fc.valTy a) "tagName"} {rv a}")
    (env, some l)
  | .errorName a =>
    let (env, l) := bindAct fc env inst.id (fc.liftR s!"errorNameOf {rv a}"); (env, some l)
  | .vectorStoreElem vptr idx v =>
    -- `v[i] = x` with a runtime index (0.14.1/0.15.2, L09): the lane store at bit `i * w`
    -- (`(n - 1 - i) * w` at big endian, `Zig.storeLaneAtOf`), or in lane `i`'s cell of an
    -- element-stride vector (`Layout.stridedLanes`; a `bool` vector is bit-packed there too).
    let vec? := (fc.valTyId? vptr).bind (ptrChild fc.types)
    match vec?.bind (fc.types[·]?) with
    | some (.vector n e) =>
      match (fc.types[e]?).bind laneBits? with
      | some w =>
        let strided := vec?.any fun vec => fc.layouts[vec]?.any (·.stridedLanes)
        if strided && fc.types[e]? != some .bool then
          let size := fc.sizeOf e
          let store := s!"Zig.storeCellAt (α := {fc.emitTyOf e}) {n} {size} \
            {Nat.gcd (fc.ptrAlign vptr) size} {rv vptr} {rv idx} {rv v}"
          (env, some <| .unit inst.id (fc.storageExpr e store))
        else
          (env, some <| .unit inst.id s!"{fc.bitsFn "storeLaneAt"} (α := {fc.emitTyOf e}) {n} {(n * w + 7) / 8} \
            {fc.ptrAlign vptr} {rv vptr} {rv idx} {rv v}")
      | none => (env, some <| .unit inst.id (placeholder "a vector_store_elem lane without a bit width"))
    | _ => (env, some <| .unit inst.id (placeholder "a vector_store_elem through a non-vector pointer"))
  | .errorsLenLe a =>
    -- `cmp_lt(e)_errors_len`: the code is at most the compilation's error count (L10).
    let (env, l) := bindVal fc env inst.id s!"(decide (({rv a}).toNat ≤ errorTable.size))"
    (env, some l)
  | .structFieldVal s index =>
    if fc.isRaw s then
      let expr := match structFieldOffset? fc.types fc.layouts ((fc.valTyId? s).getD 0) index with
        -- A field of a struct with undefined parts: decode only the field's bytes.
        | some off => if fc.raw.insts.contains inst.id then Rhs.val
              s!"(Zig.Bytes.part ({fc.emitTyOf inst.ty}) {rv s} {off} {fc.sizeOf inst.ty})"
            else .act (fc.storageExpr inst.ty s!"Zig.Bytes.get ({fc.emitTyOf inst.ty}) {rv s} {off}")
        | none => fc.rawPart inst (fc.rawField env s index)
      let (env, l) := bindLet fc env inst.id expr; (env, some l)
    else
    match fc.unionField? (fc.valTy s) index with
    | some (u, f, _) =>
      let (env, l) := bindAct fc env inst.id (fc.liftR s!"{u}.{fc.helperName (fc.valTy s) s!"get_{f}"} {rv s}"); (env, some l)
    | none =>
      let fname := fc.structFieldName s index
      let (env, l) := bindVal fc env inst.id s!"(({rv s}){fname})"; (env, some l)
  | .aggregateInit elems =>
    match fc.tyOfId inst.ty with
    | .array .. =>
      -- A sentinel follows the items (`arraySentinel?`; the checker requires its value).
      let items := (elems ++ fc.sentinelItem inst.ty).map rv
      let (env, l) := bindVal fc env inst.id s!"({vectorLit items} : {fc.emitTyOf inst.ty})"
      (env, some l)
    | .tuple _ =>
      -- Positional, no field names: the right-nested tuple of the items (`emitTy`), as a
      -- `Thread.spawn` `args` tuple (`docs/std-models.md` §Thread model) or a tuple in memory.
      let (env, l) := bindVal fc env inst.id (tupleLit (elems.map rv))
      (env, some l)
    | .vector .. =>
      let (env, l) := bindVal fc env inst.id s!"((⟨{vectorLit (elems.map rv)}⟩ : {fc.emitTyOf inst.ty}))"
      (env, some l)
    | _ =>
    let sname := fc.emitTyOf inst.ty
    let fnames := fc.structFieldNamesFor (fc.tyOfId inst.ty)
    let assigns := ((fnames.zip elems).map fun (fn, e) => s!"{fn} := {rv e}").toList
    let (env, l) :=
      bindVal fc env inst.id s!"\{ {String.intercalate ", " assigns} : {sname} }"
    (env, some l)
  | .call callee args =>
    if isTerminating inst.op then (env, none) else
      let (env, l) := bindLet fc env inst.id (fc.lowerCall env inst callee args).callRhs
      (env, some l)
  | .line _ => (env, none)
  | .dbg _ _ => (env, none)
  | .retAddr =>
    -- A 32-bit `usize`: the low half of the oracle's word (`Zig.returnAddressOf`, still any value).
    let word := if fc.ptrBits == 64 then "Zig.returnAddress"
      else s!"(Zig.returnAddressOf {fc.ptrWidthTerm})"
    let (env, l) := bindAct fc env inst.id s!"{fc.callMName} {word}"
    (env, some l)
  | .asm source _ clobbers outputs inputs =>
    let entry? := inst.op.asmAllowEntry? fc.targetArch
    let envRead := entry?.any (·.semantics == .envRead)
    if inst.op.isSpinHint then
      let (env, l) := bindAct fc env inst.id "Zig.spinLoopHintC"
      (env, some l)
    else if inst.op.isDeviceAsm fc.targetArch || (envRead && inst.op.isDeclaredAsm fc.deviceAsms) then
      -- L13: a declared device asm (the checker admits no other): one `asm` trace event.
      let ins := "[" ++ ", ".intercalate (inputs.toList.map fun i => s!"({rv i.ref.get!}).toNat") ++ "]"
      let expr := if outputs.isEmpty then s!"Zig.vasmEffect {deviceDefName} {source.quote} {ins}"
        else s!"Zig.vasm {deviceDefName} {source.quote} {ins} {fc.tyBits inst.ty}"
      let (env, l) := bindAct fc env inst.id (fc.deviceStep expr)
      (env, some l)
    else
    -- Same identity as `collectAsmOps` (`asmKey`, `asmOpName`): this must name the very `opaque`
    -- def that pass emitted, or the call below resolves to nothing.
    let inputWidths := inputs.map fun i =>
      ((fc.valTyId? i.ref.get!).map (asmTyBits fc.types)).getD 0
    let outputWidths := asmOutputWidths fc.types fc.valTyId? inst.ty outputs
    let constraints := outputs.map (·.constraint) ++ inputs.map (·.constraint)
    -- A02: an `isa` entry's op is the defined block function (`airIsa_<hash>`).
    let isa? := asmIsaOf fc.targetArch entry? source clobbers outputs inputs outputWidths inputWidths
    let name := if entry?.any (·.semantics == .isa) && isa?.isNone then asmIsaUndecoded else
      asmOpName clobbers outputs (asmKey source constraints inputWidths outputWidths) isa?.isSome
    let isaFaults := isa?.any (·.mayFault)
    let isPtr := asmPtrOperands fc.types fc.valTyId? outputs inputs
    let ptrAt (k : Nat) : Bool := isPtr[k]?.getD false
    let regions := (entry?.map (·.regions)).getD []
    -- The effect contract (A01, `ZigLean/Asm.lean`): the old value of each read-write output is
    -- read before the call, in output order; an integer one is passed after the inputs.
    let rwOuts := outputs.toList.zipIdx.filter (·.1.isReadWrite)
    let rwName (k : Nat) : String := s!"a{inst.id}o{k}"
    let rwReads : List Line := rwOuts.filterMap fun (o, k) => o.ref.map fun ptr =>
      let rhs := if fc.isMemPtr ptr then Rhs.act (fc.loadMem ptr (rv ptr))
        else let (place, binds) := fc.loadPlace ptr; .val s!"({place})" binds
      Line.letOf (rwName k) rhs
    -- Operand `k` (AIR order) as a term: an output's old value, or an input.
    let operand (k : Nat) : String :=
      if k < outputs.size then rwName k else rv (inputs[k - outputs.size]!.ref.get!)
    let regionLen (rg : AsmRegion) : String :=
      let n := s!"({operand rg.len.operand}).toNat"
      if rg.len.scale == 1 then n else s!"{n} * {rg.len.scale}"
    -- ASM-06: each read region is read before the call, in entry order.
    let reads := regions.filter (·.access == .read)
    let writes := regions.filter (·.access == .write)
    let readName (k : Nat) : String := s!"a{inst.id}r{k}"
    let regionReads : List Line := reads.zipIdx.map fun (rg, k) =>
      { code := s!"let {readName k} ← {fc.callMName} (Zig.Asm.readRegion {operand rg.base} ({regionLen rg}))"
        weight := 1 }
    -- Two or more locations written through memory pointers or regions: the aliasing guard.
    let memWrites := outputs.toList.filterMap fun o => o.ref.filter fc.isMemPtr
    -- A read region in the guard too: a forward copy over overlapping regions depends on the
    -- distance between them, which the opaque does not see (ASM-06).
    let locs := memWrites.map (fun ptr =>
        s!"({rv ptr}, {fc.sizeOf (((fc.valTyId? ptr).bind (ptrChild fc.types)).getD 0)})") ++
      (writes ++ reads).map fun rg => s!"({operand rg.base}, {regionLen rg})"
    let guard := if locs.length < 2 then [] else [Line.unit inst.id s!"Zig.Asm.guard [{", ".intercalate locs}]"]
    -- A region guard names the old values, so it follows their reads; the earlier forms keep
    -- the guard first.
    let pre := if regions.isEmpty then guard ++ rwReads else rwReads ++ guard
    -- A vector operand is the 128 bits of its register, lane 0 lowest (A02).
    let outTy? (o : AsmOperand) : Option TyId := match o.ref with
      | none => some inst.ty
      | some ptr => (fc.valTyId? ptr).bind (ptrChild fc.types)
    let toReg (ty? : Option TyId) (v : String) : String :=
      if (ty?.bind (asmVecLanes? fc.types)).isSome then s!"(Zig.BitCast.ofLanes ({v}).lanes)" else v
    let ofReg (ty? : Option TyId) (v : String) : String := match ty?.bind (asmVecLanes? fc.types) with
      | some (n, w) => s!"⟨Zig.BitCast.toLanes (n := {n}) (w := {w}) ({v})⟩"
      | none => v
    let args := (inputs.toList.zipIdx.filter fun (_, j) => !ptrAt (outputs.size + j)).map
        (fun (i, _) => toReg (fc.valTyId? i.ref.get!) (rv i.ref.get!)) ++
      (rwOuts.filter fun (_, k) => !ptrAt k).map (fun (o, k) => toReg (outTy? o) (rwName k)) ++
      (List.range reads.length).map readName
    let call := if args.isEmpty then name else s!"{name} {String.intercalate " " args}"
    -- S7: an opaque is total, so the allowlist entry's fault condition guards it
    -- (`Zig.asmTrap`, `Zig.Error.trap`); an entry that never faults keeps `pure`. The checker
    -- admits no other asm here (`Op.isDeviceAsm`), so a missing entry or input index is an
    -- unknown identifier: the generated module does not build.
    -- A defined block (A02) faults on its instructions' own condition: `airIsa_<hash>_fault`
    -- on the same arguments (`Zig.Asm.isaFault`), not on the entry's `AsmFault`.
    let cond? : Option (Option String) := if isa?.isSome then some none else entry?.bind fun e =>
      match e.fault with
      | .never => some none
      | f => (f.condition? args).map some
    let isaGuarded :=
      s!"Zig.Asm.isaFault ({name}_fault{args.foldl (init := "") fun acc a => s!"{acc} {a}"}) ({call})"
    -- ASM-05: an environment read draws each output from the oracle, in output order.
    let envDraws := outputWidths.toList.zipIdx.foldr (init := s!"pure ({", ".intercalate
        ((List.range outputs.size).map (s!"e{·}"))})")
      fun (w, k) acc => s!"Zig.Asm.envWord {w} >>= fun e{k} => {acc}"
    let guarded := if envRead then Rhs.act s!"{fc.callMName} ({envDraws})" else if isaFaults then .act isaGuarded
      else match cond? with
      | some none => .val s!"({call})"
      | some (some c) => .act s!"Zig.asmTrap ({c}) ({call})"
      | none => .act "air2lean_asm_fault_unknown"
    if outputs.size ≤ 1 && outputs.all (·.ref.isNone) && regions.isEmpty &&
        (asmVecLanes? fc.types inst.ty).isNone then
      let (env, l) := bindLet fc env inst.id guarded
      (env, some l)
    else
      -- The tuple of the outputs, then of the written regions' bytes; component `k` of `n` is
      -- `.2.….2.1` (`k` times `.2`), the last one without the `.1`. The written regions are
      -- stored first, at their old base pointers; then the result output binds the instruction,
      -- and each lvalue output is a store through its pointer, as `store` (a pointer output: its
      -- old value moved by the opaque's offset).
      let t := s!"a{inst.id}"
      let n := outputs.size + writes.length
      let proj (k : Nat) : String :=
        t ++ tupleProjection n k
      let bindT := Line.letOf t guarded
      let first := match cond? with
        | some none =>
          if envRead || isaFaults then bindT else { code := s!"let {t} := {call}", weight := 0 }
        | _ => bindT
      let regionWrites := writes.zipIdx.map fun (rg, k) =>
        Line.unit inst.id s!"{fc.callMName} (Zig.Asm.writeRegion {operand rg.base} ({regionLen rg}) {proj (outputs.size + k)})"
      let env := if outputs.any (·.ref.isNone) then env else env.push (inst.id, voidValue)
      let (env, lines) := outputs.toList.zipIdx.foldl
        (init := (env, pre ++ regionReads ++ [first] ++ regionWrites))
        fun (env, ls) (o, k) =>
          let value := if ptrAt k then s!"(Zig.Asm.movePtr {rwName k} {proj k})"
            else ofReg (outTy? o) (proj k)
          match o.ref with
          | none =>
            let (env, l) := bindVal fc env inst.id value
            (env, ls ++ [l])
          | some ptr =>
            if fc.isMemPtr ptr then
              (env, ls ++ [.unit inst.id <| fc.pointeeStorageExpr ptr
                s!"Zig.store (α := {fc.pointeeTy ptr}) {fc.ptrAlign ptr} {rv ptr} {value}"])
            else (env, ls ++ [.unit inst.id (fc.storePlace ptr value)])
      (env, some { code := "\n".intercalate (lines.map (·.code)), weight := lines.foldl (· + ·.weight) 0 })
  -- `lowerStmts` and `lowerTerminator` emit these (`Op.emitRoute`).
  | .block .. | .loop .. | .br .. | .«repeat» .. | .condBr .. | .switchBr .. | .loopSwitchBr ..
  | .switchDispatch .. | .«try» .. | .tryPtr .. | .ret .. | .retLoad .. | .unreach | .trap =>
    (env, some <| .unit inst.id (placeholder s!"unexpected op in straight-line position (inst {inst.id})"))


/-- `emitScalar`; on aarch64 an op that reads `f80` operands (`FCtx.softF80Reads`) is wrapped
in `Zig.Float.softF80Chk`, over every lane of a vector (a transcendental call follows the check). -/
def emitScalarGuarded (fc : FCtx) (env : Array (InstId × String)) (inst : Inst) :
    Array (InstId × String) × Option Line :=
  let (env', line?) := emitScalar fc env inst
  let reads := fc.softF80Reads inst.op
  match line?.bind (·.bind?) with
  | some (name, rhs) =>
    if reads.isEmpty then (env', line?) else
    let rv := fc.resolveVal env
    let lanes := reads.toList.map fun v =>
      match fc.valTy v with | .vector .. => s!"({rv v}).lanes.toList" | _ => s!"[{rv v}]"
    let xs := if reads.all (fun v => match fc.valTy v with | .vector .. => false | _ => true)
      then s!"[{", ".intercalate (reads.toList.map rv)}]" else " ++ ".intercalate lanes
    -- A transcendental call is no `Zig.Result` that the check could wrap (`Zig.Float.libmCall`).
    let guarded := if inst.op matches .libm .. then
        rhs.wrap (s!"(do Zig.Float.softF80Chk {xs} (pure ()); {·})")
      else rhs.wrap (s!"Zig.Float.softF80Chk {xs} ({·})")
    (env', some (.letOf name guarded))
  | none => (env', line?)

/-- A lane-wise op on vectors: its operands, and the same op with other operands. `arith`,
`splat`, `select`, `reduce` and `shuffle` have their own vector cases in `emitScalar`. -/
def laneOp? : Op → Option (Array Val × (Array Val → Op))
  | .div o a b => some (#[a, b], fun v => .div o v[0]! v[1]!)
  | .divFloat a b => some (#[a, b], fun v => .divFloat v[0]! v[1]!)
  | .minMax m a b => some (#[a, b], fun v => .minMax m v[0]! v[1]!)
  | .withOverflow o a b => some (#[a, b], fun v => .withOverflow o v[0]! v[1]!)
  | .shlWithOverflow a b => some (#[a, b], fun v => .shlWithOverflow v[0]! v[1]!)
  | .countBits o a => some (#[a], fun v => .countBits o v[0]!)
  | .permuteBits o a => some (#[a], fun v => .permuteBits o v[0]!)
  | .bit o a b => some (#[a, b], fun v => .bit o v[0]! v[1]!)
  | .not a => some (#[a], fun v => .not v[0]!)
  | .neg a => some (#[a], fun v => .neg v[0]!)
  | .abs a => some (#[a], fun v => .abs v[0]!)
  | .shift o a b => some (#[a, b], fun v => .shift o v[0]! v[1]!)
  | .cmp o a b => some (#[a, b], fun v => .cmp o v[0]! v[1]!)
  | .boolAnd a b => some (#[a, b], fun v => .boolAnd v[0]! v[1]!)
  | .boolOr a b => some (#[a, b], fun v => .boolOr v[0]! v[1]!)
  | .intCast s a => some (#[a], fun v => .intCast s v[0]!)
  | .trunc a => some (#[a], fun v => .trunc v[0]!)
  | .floatRound o a => some (#[a], fun v => .floatRound o v[0]!)
  | .sqrt a => some (#[a], fun v => .sqrt v[0]!)
  | .libm o a => some (#[a], fun v => .libm o v[0]!)
  | .mulAdd a b c => some (#[a, b, c], fun v => .mulAdd v[0]! v[1]! v[2]!)
  | .floatConv a => some (#[a], fun v => .floatConv v[0]!)
  | .floatFromInt a => some (#[a], fun v => .floatFromInt v[0]!)
  | .intFromFloat safe a => some (#[a], fun v => .intFromFloat safe v[0]!)
  | _ => none

/-- A lane-wise op on vectors (`laneOp?`): the scalar op's expression (`emitScalar`) on lane
variables `x0`, `x1`, `x2`, in `Zig.Vec.mapM`/`map2M`/`map3M`. So each lane has the scalar
semantics, and the first lane that throws gives the error. `@addWithOverflow` gives a vector of
pairs: `Zig.Vec.unzip` makes the tuple of two vectors. `none` if `inst` is not such an op. -/
def emitLaneWise (fc : FCtx) (env : Array (InstId × String)) (inst : Inst) :
    Option (Array (InstId × String) × Option Line) := do
  let (vals, rebuild) ← laneOp? inst.op
  let laneTy (t : TyId) : Option TyId := match fc.tyOfId t with | .vector _ c => some c | _ => none
  -- The result's lane type: a vector's child, or the tuple of the lane types (`withOverflow`).
  let (resTy, tupleTys) ← match fc.tyOfId inst.ty with
    | .vector _ c => some (c, none)
    | .tuple fs => do
      let cs ← fs.mapM laneTy
      some (0, some cs)
    | _ => none
  -- One fake instruction per operand: its lane type, bound to `x<k>`.
  let base := (fc.allInsts.foldl (fun m i => max m i.id) 0) + 1
  let mut fakes : Array Inst := #[]
  for k in [0:vals.size] do
    let t ← (fc.valTyId? vals[k]!).bind laneTy
    fakes := fakes.push { id := base + k, ty := t, op := .arg 0 }
  let fc' := { fc with allInsts := fc.allInsts ++ fakes }
  let env' := env ++ fakes.mapIdx fun k f => (f.id, s!"x{k}")
  -- `withOverflow`'s scalar result is the pair tuple; its type is only for the scalar emitter's
  -- signedness and width lookups, which read the operands.
  let scalarTy := match tupleTys with | some cs => cs[0]! | none => resTy
  let scalar : Inst := { id := inst.id, ty := scalarTy, op := rebuild (fakes.map (.inst ·.id)) }
  let (_, line?) := emitScalarGuarded fc' env' scalar
  let (_, expr) ← line?.bind (·.bind?)
  let params := String.intercalate " " ((List.range vals.size).map (s!"x{·}"))
  let args := String.intercalate " " (vals.toList.map (fc.resolveVal env))
  let fn := match vals.size with | 1 => "Zig.Vec.mapM" | 2 => "Zig.Vec.map2M" | _ => "Zig.Vec.map3M"
  let lifted := expr.wrap (s!"{fn} (fun {params} => {·}) {args}")
  let lifted := if tupleTys.isSome then lifted.wrap (s!"(Zig.Vec.unzip <$> {·})") else lifted
  some (bindLet fc env inst.id lifted |> fun (e, l) => (e, some l))

/-- A straight-line (non-terminator, non-`block`/`loop`) instruction: at most one output line. -/
def emitSimple (fc : FCtx) (env : Array (InstId × String)) (inst : Inst) :
    Array (InstId × String) × Option Line :=
  (emitLaneWise fc env inst).getD (emitScalarGuarded fc env inst)

/-- `emitSimple`, as code of the line's weight and the binds of its operands
(`undefPtrBinds`); a call keeps its reference graph. -/
def lowerSimple (fc : FCtx) (env : Array (InstId × String)) (inst : Inst) :
    Array (InstId × String) × Option EmittedCode :=
  match inst.op with
  | .call callee args =>
    let body := fc.lowerCall env inst callee args
    let (env', line) := bindLet fc env inst.id body.callRhs
    (env', some (body.mapCode fun _ => line.code))
  | op =>
    let (env', line) := emitSimple fc env inst
    let binds := fc.operandBinds (valueOperands op ++ ptrOperands op)
    (env', line.map fun l => { EmittedCode.literal l.code with weight := l.weight + binds })

/-- The `Zig.naMark` that follows instruction `id` (`FCtx.noalias`), or `""`. -/
def FCtx.naMarkOf (fc : FCtx) (id : InstId) : String :=
  match fc.noalias with
  | none => ""
  | some (.error e) => placeholder e
  | some (.ok marks) => match marks[id]? with
    | none => ""
    | some (r, w) =>
      let root (x : Option Nat) := match x with | some p => s!"(some {p})" | none => "none"
      s!"let {unreadName id} ← Zig.naMark {root r} {root w}"

/-! ## Split bodies

A statement list whose definition would exceed `FCtx.split` is split off into its own definition
`<fn>.part<id>` (`docs/generated-code.md` §Split bodies). Lowering is bottom up: each statement
knows the weight and depth of its nested lists, and when the statement would exceed the bound
the heaviest (or deepest) of them is split off (`FCtx.fitChildren`). So every definition stays
within the bound, and the total size is linear in the function's. A leaf statement's weight is
stated where its code is written (`Rhs`, `Line`, `FCtx.lowerCall`). -/

/-- A statement of `own` effects over the code `children`: its continuation, or lists nested
in their own `do` block when the flag is set. Its depth is one more than its deepest child's. -/
def EmittedCode.node (code : String) (own : Nat) (children : Array (EmittedCode × Bool)) :
    EmittedCode :=
  { EmittedCode.combine code (children.map (·.1)) with
    weight := children.foldl (fun w (c, _) => w + c.weight) own
    depth := 1 + children.foldl (fun d (c, nested) => max d (c.depth + if nested then 1 else 0)) 0 }

/-- The parameters `(name, type)` of the definition split off from `insts`: the values it reads
from before it (`freeVarIds`), under the names the caller's code `env` gives them, ordered as
loop captures (`loopCaptures`: parameters by index, then by id). A function parameter bound
inside it (`arg`) is the function's own parameter, and a `void` value (`voidValue`) needs none. -/
def FCtx.partCaptures (fc : FCtx) (env : Array (InstId × String)) (insts : Array Inst) :
    Array (String × String) :=
  let args := (insts.foldl flattenInst #[]).filterMap fun i => match i.op with
    | .arg idx => some ((0, idx), s!"p{idx}", fc.instLeanTy i.id)
    | _ => none
  let free := (fc.freeVarIds insts).filterMap fun id =>
    (env.find? fun (i, name) => i == id && name != voidValue).map fun (_, name) =>
      ((match fc.argIndexOf id with | some idx => (0, idx) | none => (1, id)), name, fc.instLeanTy id)
  let caps := (args ++ free).qsort fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 < b.1.2)
  (caps.foldl (fun acc (_, name, ty) =>
    if acc.any (·.1 == name) then acc else acc.push (name, ty)) #[])

/-- What a split-off definition is cut from: the statement list from instruction `id` on
(`tail = none`), or the cases from `k` on of switch `id` (`tail = some k`); `insts` hold its
free values, `extra` names further parameters (a switch's selector). -/
structure Cut where
  id : InstId
  tail : Option Nat := none
  /-- Computed only when the cut is made: every statement has a cut. -/
  insts : Thunk (List Inst)
  extra : Array (String × String) := #[]
  deriving Inhabited

/-- The cut of a statement list, `none` for an empty one. -/
def Cut.ofList (insts : List Inst) : Option Cut :=
  insts.head?.map fun first => { id := first.id, insts := .pure insts }

/-- Split `code`, lowered under `env`, off into its own definition `<fn>.part<id>` (a switch
tail: `<fn>.part<id>_<k>`). The caller runs it by name on its captured values (`partCaptures`,
the names `code` already uses). It has a loop body's monad, `Locals` and `Exit`
(`loopSignature`), so the state and every exit pass through unchanged. Opaque code (no
reference graph) stays inline. With `resume` (the `Exit` constructor it ends in), `code` is a
statement list's head, split off as `<fn>.prefix<id>` (`lowerPrefix`). -/
def FCtx.cutPart (fc : FCtx) (env : Array (InstId × String)) (cut : Cut) (code : EmittedCode)
    (resume : Option String := none) : EmittedCode :=
  match code.refs with
  | none => code
  | some _ =>
    let caps := cut.extra.foldl (init := fc.partCaptures env cut.insts.get.toArray) fun acc (n, ty) =>
      if acc.any (·.1 == n) then acc else acc.push (n, ty)
    let (id, name) := match resume with
      | some _ => (DeclId.prefix fc.sourceName cut.id, s!"{fc.fnName}.prefix{cut.id}")
      | none => (DeclId.part fc.sourceName cut.id cut.tail,
        s!"{fc.fnName}.part{cut.id}" ++ (cut.tail.map (s!"_{·}")).getD "")
    let binders := String.join (caps.toList.map fun (n, ty) => s!"({n} : {ty}) ")
    let header := s!"def {name} {fc.extBinder}{binders}: {fc.monad} {fc.localsName} {fc.exitName} := "
    match (code.mapCode fun c => "do\n" ++ indent 2 c).declaration id name caps header with
    | .ok decl =>
      { EmittedCode.withRefs (String.intercalate " " (name :: caps.toList.map (·.1))) #[id] with
        weight := 1, parts := code.parts.push { decl with resume } }
    | .error _ => code

/-- One nested list of a statement: its cut (`none`: it cannot be split off), the environment
it is lowered under, its code, and whether it sits in its own `do` block. -/
structure Child where
  cut : Option Cut
  env : Array (InstId × String)
  code : EmittedCode
  nested : Bool := true
  deriving Inhabited

def Child.depth (c : Child) : Nat := c.code.depth + if c.nested then 1 else 0

/-- The weight bound of this function's monad (`SplitBound`). -/
def FCtx.weightBound (fc : FCtx) : Nat :=
  if fc.conc then fc.split.concWeight else fc.split.weight

/-- The code of one statement's nested lists after splitting off the heaviest of them (the
deepest, if only the depth is exceeded) until the statement, of `own` effects, fits
`fc.split`. A list that cannot be cut, is opaque, or is already one call stays. -/
partial def FCtx.fitChildren (fc : FCtx) (own : Nat) (children : Array Child) :
    Array EmittedCode :=
  let overWeight := children.foldl (· + ·.code.weight) own > fc.weightBound
  let overDepth := children.any (·.depth ≥ fc.split.depth)
  if !overWeight && !overDepth then children.map (·.code) else
  let key (c : Child) := if overWeight then c.code.weight else c.depth
  let cuttable (c : Child) := c.cut.isSome && c.code.refs.isSome &&
    (c.code.weight > 1 || c.code.depth > 0) && (overWeight || c.depth ≥ fc.split.depth)
  let best := (List.range children.size).foldl (init := none) fun best k =>
    if !cuttable children[k]! then best
    else match best with
      | some b => if key children[k]! > key children[b]! then some k else best
      | none => some k
  match best.bind fun k => (children[k]!.cut.map (k, ·)) with
  | some (k, cut) =>
    let c := children[k]!
    fc.fitChildren own (children.set! k { c with code := fc.cutPart c.env cut c.code })
  | none => children.map (·.code)

/-- A statement of `own` effects whose nested lists `children` are fitted (`fitChildren`) and
rendered into its code by `render`. -/
def FCtx.fitNode (fc : FCtx) (own : Nat) (children : Array Child)
    (render : Array String → String) : EmittedCode :=
  let fitted := fc.fitChildren own children
  .node (render (fitted.map (·.code))) own (fitted.zip (children.map (·.nested)))

/-- A statement that a `prefix` part can hold (`lowerPrefix`): it falls through to the next
statement (a straight-line line, a block that a branch continues after, a `try`; not a
terminator or a loop, which never do), and nothing in it calls a function of the recursive
group (`FCtx.returning`) or calls through a pointer, which might. -/
def FCtx.prefixable (fc : FCtx) (i : Inst) : Bool :=
  let fallsThrough := !isTerminating i.op && match i.op with
    | .loop _ | .loopSwitchBr .. => false
    | .block _ => (fc.branchTargetSet.getD {}).contains i.id
    | _ => true
  fallsThrough && (flattenInst #[] i).all fun j => match j.op with
    | .call (.func name _ spawnFn) _ => !fc.returning.contains name && !spawnFn.any fc.returning.contains
    | .call .. => false
    | _ => true

mutual

/-- Translate an instruction sequence into a `Zig.M _ Exit` do-block body (as source text,
without the surrounding `do`). The last effective instruction (per `isTerminating`) becomes the
tail expression; anything the exporter placed after it (a defensive `unreach`) is dead and
dropped. -/
partial def lowerStmts (fc : FCtx) (env : Array (InstId × String)) (insts : List Inst) :
    EmittedCode :=
  let fc := fc.prepareInstUses.prepareBranchTargets
  match insts with
  | [] => EmittedCode.literal (placeholder "a body without a terminator")
  | inst :: rest =>
    if let some code := lowerPrefix fc env insts then code else
    -- With `noalias` parameters (or a caller that has them), each instruction that can touch
    -- memory is followed by the mark of its roots (`Zig.naMark`), which checks its accesses.
    let mark := fc.naMarkOf inst.id
    if isTerminating inst.op then
      lowerTerminator fc env inst
    else
      match inst.op with
      | .block body =>
        let innerRaw := lowerStmts fc env body.toList
        -- Only discard a block's continuation when no branch targets it and either
        -- AIR declares it noreturn or every reachable body path exits outward.
        -- A nested loop can exit outward without a summary certificate. With no
        -- own-target branch there is no `br<id>` constructor or continuation to consume.
        if !(fc.branchTargetSet.getD {}).contains inst.id then
          fc.fitNode 0 #[⟨Cut.ofList body.toList, env, innerRaw, true⟩] fun xs => fc.ascribedDo xs[0]!
        else
          -- `_v<id>` if nothing reads the block's result (Lean's unused-variable linter).
          let (restEnv, pat) := match fc.targetTy inst.id with
            | .void => (env.push (inst.id, voidValue), s!".br{inst.id}")
            | _ =>
              let vname := if fc.isReferenced inst.id then s!"v{inst.id}" else s!"_v{inst.id}"
              (env.push (inst.id, vname), s!".br{inst.id} {vname}")
          let restStr := lowerRest fc restEnv inst rest
          fc.fitNode 1
            #[⟨Cut.ofList body.toList, env, innerRaw, true⟩, ⟨Cut.ofList rest, restEnv, restStr, true⟩]
            fun xs => s!"match ← {fc.ascribedDo xs[0]!} with\n| {pat} => {doBlock xs[1]!}\n| e => pure e"
      | .loop body =>
        -- A `loop` never falls through: the only way past it is a `br` to an *enclosing*
        -- block, so `rest` (anything after it in this same instruction array) is unreachable
        -- and dropped. The loop's own result (whatever exit its body converged to once
        -- `again` says stop) propagates as-is to whatever wraps this loop.
        --
        -- The body itself is not inlined: it was already emitted as its own top-level def
        -- (`emitLoopDef`, called from `emitOneFunction` before this function's own def), so a
        -- proof can name it. Call it with its captures instead.
        let caps := fc.loopCaptures body
        -- The caller's name of each value: a `try` or `block` result is `v<id>` here.
        let args := String.intercalate " " ((caps.map fun (id, _, _) => fc.resolveVal env (.inst id)).toList)
        { EmittedCode.withRefs
            s!"Zig.loop ({fc.fnName}.loop{inst.id} {args}) {fc.fnName}.again{inst.id}"
            #[.loop fc.sourceName inst.id] with weight := 1 }
      | .loopSwitchBr initial _ _ =>
        let caps := fc.loopCaptures (dispatchCaptureBody inst)
        let args := String.intercalate " " ((caps.map fun (id, _, _) => fc.resolveVal env (.inst id)).toList)
        { EmittedCode.withRefs
            s!"let {unreadName inst.id} ← modify fun s => \{ s with {dispatchFieldName inst.id} := {fc.resolveVal env initial} }\nZig.loop ({fc.fnName}.loop{inst.id} {args}) {fc.fnName}.again{inst.id}"
            #[.loop fc.sourceName inst.id] with weight := 2 }
      | .«try» v errBody =>
        let errStr := lowerStmts fc env errBody.toList
        -- `try` on `!void`: nothing reads the payload.
        let vname := if fc.isReferenced inst.id then s!"v{inst.id}" else s!"_v{inst.id}"
        let restEnv := env.push (inst.id, vname)
        let restStr := lowerRest fc restEnv inst rest
        -- An error union carried as its bytes: its code decides, and the payload is decoded only
        -- where it is not carried as bytes too.
        let raw := fc.isRaw v
        let scrutinee := if !raw then fc.resolveVal env v else
          let eu := fc.rawErrUnion env v
          let eu := if fc.raw.insts.contains inst.id then eu else
            fc.storageExpr inst.ty s!"{eu} >>= Zig.Bytes.okValue ({fc.emitTyOf inst.ty})"
          s!"← {fc.liftR eu}"
        fc.fitNode (if raw then 2 else 1)
          #[⟨Cut.ofList errBody.toList, env, errStr, true⟩, ⟨Cut.ofList rest, restEnv, restStr, true⟩]
          fun xs => s!"match {scrutinee} with\n\
            | .error _ => {doBlock xs[0]!}\n\
            | .ok {vname} => {doBlock xs[1]!}"
      | .tryPtr p errBody =>
        let payload := match fc.pointeeOf p with
          | .errorUnion _ c => emitTy (ptrBits := fc.ptrBits) fc.structNames fc.types (fc.tyOfId c)
          | _ => placeholder "try_ptr of a non-error-union pointer"
        let errStr := lowerStmts fc env errBody.toList
        let vname := if fc.isReferenced inst.id then s!"v{inst.id}" else s!"_v{inst.id}"
        let restEnv := env.push (inst.id, vname)
        let restStr := lowerRest fc restEnv inst rest
        let tryFn := match fc.pointeeOf p with
          | .errorUnion set _ => match fc.tyOfId set with
            | .errorSet (some names) => s!"{errOp fc.errBits "finiteTryPayloadPtr"} {emitErrorDomain names}"
            | _ => errOp fc.errBits "tryPayloadPtr"
          | _ => errOp fc.errBits "tryPayloadPtr"
        let expr := s!"{tryFn} ({payload}) {fc.ptrAlign p} {fc.resolveVal env p}"
        let expr := match fc.pointeeOf p with
          | .errorUnion _ child => fc.storageExpr child expr
          | _ => expr
        let expr := if mark.isEmpty then expr
          else s!"(do let r ← {expr}; {mark}; pure r)"
        fc.fitNode 2
          #[⟨Cut.ofList errBody.toList, env, errStr, true⟩, ⟨Cut.ofList rest, restEnv, restStr, true⟩]
          fun xs => s!"match ← {expr} with\n\
            | .error _ => {doBlock xs[0]!}\n\
            | .ok {vname} => {doBlock xs[1]!}"
      | _ =>
        let (env', lineOpt) := lowerSimple fc env inst
        -- The mark is one effect; the line carries its own weight.
        let markWeight := if mark.isEmpty then 0 else 1
        let own := (lineOpt.map (·.weight)).getD 0 + markWeight
        let restStr := (fc.fitChildren own #[⟨Cut.ofList rest, env', lowerRest fc env' inst rest, false⟩])[0]!
        let restStr := if mark.isEmpty then restStr else restStr.mapCode fun s => s!"{mark}\n{s}"
        match lineOpt with
        | some line => .node s!"{line.code}\n{restStr.code}" markWeight #[(line, false), (restStr, false)]
        | none => { restStr with weight := own + restStr.weight }

/-- The rest of a statement list after `inst`: the code that returns from a `prefix` part, if
`inst` ends one (`FCtx.resumeAfter`), else its statements. -/
partial def lowerRest (fc : FCtx) (env : Array (InstId × String)) (inst : Inst)
    (rest : List Inst) : EmittedCode :=
  match rest, fc.resumeAfter with
  | [], some (last, ctor, live) =>
    if last != inst.id then lowerStmts fc env rest
    else if live.isEmpty then .literal s!"pure .{ctor}"
    else .literal s!"pure (.{ctor}{String.join (live.map fun id => " " ++ fc.resolveVal env (.inst id))})"
  | _, _ => lowerStmts fc env rest

/-- In a recursive group above the group bounds (`FCtx.returning`): the list `insts` with its
head split off into a `prefix` part, which calls no function of the group and so lies outside
the group's `mutual` block. The head is the longest run of statements that fall through to the
next (`FCtx.prefixable`). The part ends in a constructor of `Exit` of its own, `res<id>`, which
carries the head's values that the rest reads, and the rest runs in that constructor's arm: the
shape of a block, `match ← <fn>.prefix<id> … with | .res<id> … => rest | e => pure e`, where
every other exit of the head passes on unchanged. `none`: no head, or one too light to pay for
its call (weight at most 2, the residue's match and call). -/
partial def lowerPrefix (fc : FCtx) (env : Array (InstId × String)) (insts : List Inst) :
    Option EmittedCode := do
  guard !fc.returning.isEmpty
  let head := insts.takeWhile fc.prefixable
  let first ← head.head?
  let last ← head.getLast?
  let rest := insts.drop head.length
  -- The head's own values that the rest reads; the rest reads them under these names.
  let used := fc.freeVarIds rest.toArray
  let live := (head.filter fun i => used.contains i.id && !(i.op matches .arg _)).map fun i =>
    (i.id, match i.op with | .block _ | .«try» .. | .tryPtr .. => s!"v{i.id}" | _ => s!"i{i.id}")
  let ctor := s!"res{first.id}"
  let code := lowerStmts { fc with returning := #[], resumeAfter := some (last.id, ctor, live.map (·.1)) }
    env head
  guard (code.refs.isSome && code.weight > 2)
  let fields := live.zipIdx.map fun ((id, _), k) => s!" (x{k} : {fc.instLeanTy id})"
  let call := fc.cutPart env { id := first.id, insts := .pure head } code
    (resume := some s!"  | {ctor}{String.join fields}")
  -- A parameter (`arg`) is in scope in the rest under its own name.
  let params := head.filterMap fun i => match i.op with
    | .arg idx => some (i.id, s!"p{idx}")
    | _ => none
  let restEnv := env ++ params.toArray ++ live.toArray
  let pat := String.join (s!".{ctor}" :: live.map (" " ++ ·.2))
  pure <| fc.fitNode 1
    #[⟨none, env, call, false⟩, ⟨Cut.ofList rest, restEnv, lowerStmts fc restEnv rest, true⟩]
    fun xs => s!"match ← {xs[0]!} with\n| {pat} => {doBlock xs[1]!}\n| e => pure e"

/-- The one instruction ending a body: `br`/`repeat`/`ret`/`unreach`/`trap`/`cond_br`/
`switch_br`/a noreturn call. -/
partial def lowerTerminator (fc : FCtx) (env : Array (InstId × String)) (inst : Inst) :
    EmittedCode :=
  let rv := fc.resolveVal env
  match inst.op with
  | .br target v =>
    match fc.targetTy target with
    | .void => EmittedCode.literal s!"pure .br{target}"
    | _ =>
      let value := if fc.raw.insts.contains target then fc.rawBytes env (fc.instTyId target) v else rv v
      EmittedCode.literal s!"pure (.br{target} {value})"
  | .«repeat» target => EmittedCode.literal s!"pure .rep{target}"
  | .switchDispatch target v => EmittedCode.literal s!"pure (.dispatch{target} {rv v})"
  | .ret v =>
    match fc.tyOfId fc.retTy with
    | .void => EmittedCode.literal "pure .ret"
    | _ =>
      EmittedCode.literal s!"pure (.ret {if fc.raw.ret then fc.rawBytes env fc.retTy v else rv v})"
  | .retLoad ptr =>
    match fc.tyOfId fc.retTy with
    | .void => EmittedCode.literal "pure .ret"
    | _ =>
      let raw := fc.raw.insts.contains inst.id
      let (v, binds) := if raw then
          let (term, act) := fc.loadRaw env ptr fc.retTy
          (if act then s!"(← {term})" else term, 1)
        else if fc.isMemPtr ptr then (s!"(← {fc.loadMem ptr (rv ptr)})", 1) else fc.loadPlace ptr
      let mark := fc.naMarkOf inst.id
      let (pre, v) := if mark.isEmpty then ("", v) else (s!"let r ← pure {v}\n{mark}\n", "r")
      let code := if fc.raw.ret && !raw then
        s!"{pre}pure (.ret {fc.storageExpr fc.retTy s!"(Zig.Enc.encode ({v} : {fc.emitTyOf fc.retTy}))"})"
      else s!"{pre}pure (.ret {v})"
      -- The value's binds, and the mark's.
      { EmittedCode.literal code with weight := binds + if mark.isEmpty then 0 else 1 }
  -- A bare `unreach` (no panic call before it, which would end the body first) is
  -- `unreachable` without a safety check: unchecked illegal behaviour.
  | .unreach => { EmittedCode.literal (fc.throwAt inst.id ".illegal") with weight := 1 }
  | .trap => { EmittedCode.literal (fc.throwAt inst.id ".panic") with weight := 1 }
  | .condBr c thenBody elseBody =>
    fc.fitNode 1
      #[⟨Cut.ofList thenBody.toList, env, lowerStmts fc env thenBody.toList, true⟩,
        ⟨Cut.ofList elseBody.toList, env, lowerStmts fc env elseBody.toList, true⟩]
      fun xs => s!"if {rv c} then {doBlock xs[0]!}\nelse {doBlock xs[1]!}"
  | .switchBr v cases elseBody => lowerSwitch fc env inst.id v (rv v) cases elseBody
  | .call callee args =>
    fc.lowerCall env inst callee args
  | _ => EmittedCode.literal (placeholder "a terminator of another kind")

/-- Shared case selection, with loop-switch state supplied independently of SSA captures. -/
partial def lowerSwitch (fc : FCtx) (env : Array (InstId × String)) (sw : InstId) (v : Val)
    (selector : String) (cases : Array SwitchCase) (elseBody : Array Inst) : EmittedCode :=
  match fc.valTy v with
  | .enum _ _ true fields =>
    -- Every name has a case: a `match` with one arm per case, no `else` arm (it is the
    -- `corruptSwitch` panic, which a valid enum value never reaches).
    let fm := fc.memberLookup (fc.valTy v)
    let caseNames := cases.map fun c => c.items.filterMap fun it => match it with
      | .enumTag _ tv => (fields.find? (·.2 == tv)).map (fm ·.1)
      | _ => none
    let covered := caseNames.flatten
    if cases.all (·.ranges.isEmpty) && fields.all (fun (f, _) => covered.contains (fm f)) &&
        (cases.zip caseNames).all (fun (c, ns) => c.items.size == ns.size) then
      fc.fitNode 1 (cases.map fun c =>
          ⟨Cut.ofList c.body.toList, env, lowerStmts fc env c.body.toList, true⟩) fun bodies =>
        let arms := (bodies.zip caseNames).map fun (body, ns) =>
          let pats := String.intercalate " | " (ns.toList.map (s!".{·}"))
          s!"| {pats} => {doBlock body}"
        s!"match {selector} with\n{String.intercalate "\n" arms.toList}"
    else lowerSwitchChain fc env sw v selector 0 cases.toList elseBody
  | _ => lowerSwitchChain fc env sw v selector 0 cases.toList elseBody

/-- `switch_br` as a chain of `if`/`else if` (a `BitVec` value has no numeral match pattern),
from case `k` on. The cases after `k` can be split off as `<fn>.part<sw>_<k+1>`, which takes the
selector as a parameter. -/
partial def lowerSwitchChain (fc : FCtx) (env : Array (InstId × String)) (sw : InstId) (v : Val)
    (selector : String) (k : Nat) (cases : List SwitchCase) (elseBody : Array Inst) : EmittedCode :=
  match cases with
  | [] => lowerStmts fc env elseBody.toList
  | c :: rest =>
    let sgn := if fc.valSigned v then "true" else "false"
    let rv := fc.resolveVal env
    -- A packed selector with undetermined bits is compared by bits (`FCtx.packedEqByBits`), a pointer
    -- by its address (`addrPtr`). Every item of the case is compared (the `←` are hoisted out of
    -- `||`): an `.unspecified` item makes the case `.unspecified` even after a matching one, an
    -- over-approximation.
    let itemConds := (c.items.map fun it =>
      if addrPtr (fc.valTy v) then s!"(← {fc.callMName} (Zig.ptrEqAddr {selector} {rv it}))" else
      ((fc.packedEq? v selector (rv it)).map (s!"(← {·})")).getD s!"{selector} == {rv it}").toList
    let rangeConds := (c.ranges.map fun (lo, hi) =>
      s!"(Zig.le {sgn} {rv lo} {selector} && Zig.le {sgn} {selector} {rv hi})").toList
    let cond := String.intercalate " || " (itemConds ++ rangeConds)
    let tailCut : Option Cut := if rest.isEmpty then Cut.ofList elseBody.toList else
      -- The selector becomes the part's parameter, so it must be a name.
      let named := selector.all fun ch => ch.isAlphanum || ch == '_'
      let tail : Thunk (List Inst) := .mk fun _ =>
        [{ id := sw, ty := 0, op := .switchBr v rest.toArray elseBody }]
      ((fc.valTyId? v).filter fun _ => named).map fun ty =>
        { id := sw, tail := some (k + 1), extra := #[(selector, fc.emitTyOf ty)], insts := tail }
    fc.fitNode 1
      #[⟨Cut.ofList c.body.toList, env, lowerStmts fc env c.body.toList, true⟩,
        ⟨tailCut, env, lowerSwitchChain fc env sw v selector (k + 1) rest elseBody, true⟩]
      fun xs => s!"if {cond} then {doBlock xs[0]!}\nelse {doBlock xs[1]!}"

end

/-- Code-only rendering of a statement list: the same lowering full-program emission uses. -/
def emitStmts (fc : FCtx) (env : Array (InstId × String)) (insts : List Inst) : String :=
  (lowerStmts fc env insts).codeOnly

/-- The captured parameters `(id, name, type)` of a loop's extracted body def. -/
def FCtx.loopParams (fc : FCtx) (loopInst : Inst) : Array (InstId × String × String) :=
  match loopInst.op with
  | .loop body => fc.loopCaptures body
  | .loopSwitchBr .. => fc.loopCaptures (dispatchCaptureBody loopInst)
  | _ => #[]

/-- The text after `:= ` of a loop's extracted body def, starting with `do`. -/
def lowerLoopBody (fc : FCtx) (loopInst : Inst) : EmittedCode :=
  let initEnv := (fc.loopParams loopInst).map fun (id, name, _) => (id, name)
  -- One tick per body run, including its final exit. Both ordinary and dispatch loops use
  -- this same prefix; pure M bodies have no memory counter (D5).
  let step := if fc.ticks.loop then [s!"  {fc.callMName} Zig.tick"] else []
  match loopInst.op with
  | .loop body =>
    (lowerStmts fc initEnv body.toList).mapCode fun code =>
      String.intercalate "\n" (["do"] ++ step ++ [indent 2 code])
  | .loopSwitchBr initial cases elseBody =>
    (lowerSwitch fc initEnv loopInst.id initial "dispatchValue" cases elseBody).mapCode fun code =>
      let branch := fc.ascribedDo code
      String.intercalate "\n"
        (["do"] ++ step ++ [
         s!"  let dispatchValue := (← get).{dispatchFieldName loopInst.id}",
         s!"  let dispatchExit ← {indentTail 2 branch}",
         "  match dispatchExit with",
         s!"  | .dispatch{loopInst.id} dispatchValue => do",
         s!"    let {unreadName loopInst.id} ← modify fun s => \{ s with {dispatchFieldName loopInst.id} := dispatchValue }",
         "    pure dispatchExit",
         "  | _ => pure dispatchExit"])
  | _ => EmittedCode.literal "" -- unreachable: only loop forms have extracted bodies

def emitLoopBody (fc : FCtx) (loopInst : Inst) : String :=
  (lowerLoopBody fc loopInst).codeOnly

def FCtx.loopSignature (fc : FCtx) (loopInst : Inst) :
    String × Array (String × String) × String :=
  let name := s!"{fc.fnName}.loop{loopInst.id}"
  let params := (fc.loopParams loopInst).map fun (_, name, ty) => (name, ty)
  let binders := String.intercalate " " (params.toList.map fun (n, ty) => s!"({n} : {ty})")
  (name, params,
    s!"def {name} {fc.extBinder}{binders} : {fc.monad} {fc.localsName} {fc.exitName} := ")

/-- One `loop` instruction's body as its own top-level def, named `<fnName>.loop<id>` (so a
proof can refer to it — the point of extracting it at all), taking its captured values
(`FCtx.loopCaptures`) as explicit parameters with the same names the body text already uses. -/
def emitLoopDef (fc : FCtx) (loopInst : Inst) : String :=
  match loopInst.op with
  | .loop _ | .loopSwitchBr .. =>
    let (_, _, header) := fc.loopSignature loopInst
    header ++ emitLoopBody fc loopInst
  | _ => "" -- unreachable: only loops and loop-switches have extracted bodies

-- `again` is named too: an inline `fun e => match …` gets a fresh matcher per elaboration,
-- so a proof could not restate it and `rw` with a `Zig.loop_spec` result would not match.
def emitAgainDef (fc : FCtx) (loopInst : Inst) : String :=
  let ownExit := match loopInst.op with
    | .loopSwitchBr .. => [s!"  | .dispatch{loopInst.id} _ => true"]
    | _ => if fc.repT.contains loopInst.id then
        [s!"  | .rep{loopInst.id} => true"] else []
  -- An ordinary loop can exit through an outer dispatch without ever repeating itself.
  -- Its own repeat constructor then does not exist, and every actual exit stops it.
  String.intercalate "\n"
    ([s!"def {fc.fnName}.again{loopInst.id} : {fc.exitName} → Bool"] ++ ownExit ++
     ["  | _ => false"])

/-! ## Per-function emission -/

/-- An escaping `alloc`'s stack block: `(allocId, field, size, align)`. -/
def FCtx.stackBlocks (fc : FCtx) : Array (InstId × String × Nat × Nat) :=
  fc.escaping.map fun aid =>
    let field := (fc.allocFields.find? (·.1 == aid)).map (·.2) |>.getD s!"local{aid}"
    let child := match fc.tyOfId (fc.instTyId aid) with | .ptr _ _ c => c | _ => 0
    let l := fc.layouts[child]?.getD {}
    -- Zig guarantees the alignment of the `alloc`'s pointer type (`align(N)` or the child's ABI
    -- alignment), the only alignment the placement gives the block (MM-1).
    let align := (fc.layouts[fc.instTyId aid]?.bind (·.ptrAlign)).getD (l.align.getD 1)
    (aid, field, l.size.getD 0, align)

/-- Shared body text for a definition and its opt-in unfolding theorem. -/
def lowerFunctionBody (fc : FCtx) (localsName exitName : String)
    (retTy : TyId) (body : Array Inst) (hasNonRetExit : Bool) (ownerCheck : Bool := false) :
    EmittedCode :=
  let bodyStr := lowerStmts fc #[] body.toList
  -- The `M`-do-block's `σ`/`ε` never appear as a literal type anywhere inside it (`(← get)`,
  -- `.br<k>`, …), so without this ascription nothing pins them down for the elaborator.
  let ascribedBody := s!"({doBlock bodyStr.code} : {fc.monad} {localsName} {exitName})"
  -- Each escaping local's stack block lives from function entry to the return.
  let stack := fc.stackBlocks
  let allocLines := (stack.map fun (aid, _, size, align) =>
    s!"  let s{aid} ← Zig.allocStack {size} {align}").toList
  -- A byte local starts with every byte undefined. Its size comes from the same storage
  -- dictionary as its `Bytes.get`/`set` (error width, nullable pointers).
  let byteSets := fc.byteLocals.map fun aid =>
    let field := (fc.allocFields.find? (·.1 == aid)).map (·.2) |>.getD s!"local{aid}"
    let child := (ptrChild fc.types (fc.instTyId aid)).getD 0
    s!"{field} := {fc.storageExpr child s!"Zig.Bytes.undef ({fc.emitTyOf child})"}"
  let sets := stack.map (fun (aid, field, _, _) => s!"{field} := s{aid}") ++ byteSets
  let init := if sets.isEmpty then s!"(default : {localsName})"
    else s!"\{ (default : {localsName}) with {String.intercalate ", " sets.toList} }"
  -- The stack blocks die in reverse order of their allocation, so every free is of the top of
  -- the thread's stack (MM-18: the LIFO accounting gives the charge back at once).
  let freeLines := (stack.reverse.map fun (aid, _, _, _) => s!"  Zig.free s{aid}").toList
  -- A recursive function that uses memory charges its frame against the stack budget
  -- (`Zig.enterFrame`, MM-5): the fixed per-call part (`Zig.frameBase`); its escaping locals are
  -- charged by their own stack blocks (MM-18).
  let (enterLines, leaveLines) := if fc.ticks.frame then
      (["  Zig.enterFrame"], ["  Zig.leaveFrame"])
    else ([], [])
  -- Original call-group members pay once per entry, independently of their extracted loop
  -- definitions (which already pay per body run). A lifted CM tick is not a scheduler stop.
  let tickLines := if !fc.ticks.entry then []
    else if fc.conc then ["  Zig.ConcM.liftMem Zig.tick"]
    else ["  Zig.tick"]
  -- A function with `noalias` parameters checks the accesses of each call in a scope
  -- (`ZigLean/Mem/Noalias.lean`).
  let (enterLines, leaveLines) := if fc.naScope then
      (enterLines ++ ["  Zig.naEnter"], ["  Zig.naExit"] ++ leaveLines)
    else (enterLines, leaveLines)
  let retArm := match fc.tyOfId retTy with
    | .void => "| .ret => pure ()"
    | _ => "| .ret v => pure v"
  -- `ret` is the only constructor when the function has no block/loop control flow at all
  -- (empty `brTargets`/`repTargets`): a wildcard arm after it is then unreachable, which Lean
  -- rejects as a "Redundant alternative" error rather than a warning, so it must be omitted.
  -- A `prefix` part's own constructor (`lowerPrefix`) never reaches the end either.
  let hasNonRetExit := hasNonRetExit || bodyStr.parts.any (·.resume.isSome)
  let matchLines :=
    [s!"  {retArm}"] ++ (if hasNonRetExit then ["  | _ => throw .panic"] else [])
  -- The owner check of a mutex unlock (`ownerCheckedUnlocks`): before any other step.
  let checkLines := if ownerCheck then ["  Zig.mutexOwnerCheck p0"] else []
  bodyStr.mapCode fun _ => String.intercalate "\n"
    (["do"] ++ checkLines ++ tickLines ++ enterLines ++ allocLines ++
     [s!"  let e ← {indentTail 2 ascribedBody}.run' {init}"] ++ freeLines ++ leaveLines ++
     ["  match e with"] ++ matchLines)

def emitFunctionBody (fc : FCtx) (localsName exitName : String)
    (retTy : TyId) (body : Array Inst) (hasNonRetExit : Bool) (ownerCheck : Bool := false) : String :=
  (lowerFunctionBody fc localsName exitName retTy body hasNonRetExit ownerCheck).codeOnly

/-- Whether a value of type `root` contains a `target` (`Ty.io`): the type itself,
or one reached through a pointer, array, vector, optional, error-union payload, struct, union or
tuple field. -/
def tyReaches (types : Array Ty) (target : Ty) (root : TyId) : Bool := Id.run do
  let mut seen : Std.HashSet TyId := {}
  let mut todo := #[root]
  while !todo.isEmpty do
    let id := todo.back!
    todo := todo.pop
    if seen.contains id then continue
    seen := seen.insert id
    match types[id]? with
    | some t =>
      if t == target then return true
      todo := todo ++ match t with
        | .ptr _ _ c | .array _ c _ | .vector _ c | .optional c | .errorUnion _ c => #[c]
        | .struct _ _ fs | .union _ _ _ fs => fs.map (·.2)
        | .tuple fs => fs
        | _ => #[]
    | none => pure ()
  return false

/-- The caller obligations of `f`'s signature (W1; `docs/premises.md` IOM-01): the indices of the
parameters that contain a `std.Io`. The translation replaces whatever Io a caller passes by the
single std model, so a theorem about `f` holds only for callers that pass one that behaves as that
model. -/
def interfacePremises (f : Func) : Array (String × Array Nat) :=
  #[("IOM-01", Ty.io)].filterMap fun (premise, target) =>
    let params := (Array.range f.params.size).filter fun i => tyReaches f.types target f.params[i]!
    if params.isEmpty then none else some (premise, params)

/-- The `-- air2lean-premises:` marker line before a function's `def` (`scripts/premises.py`
derives the premise for every theorem that reaches the definition), or `""`. -/
def interfacePremiseMarker (f : Func) : String :=
  let premises := interfacePremises f
  if premises.isEmpty then "" else
    "-- air2lean-premises: " ++ (Lean.Json.mkObj (premises.toList.map fun (premise, params) =>
      (premise, Lean.toJson params))).compress ++ "\n"

def emitFunctionHeader (fc : FCtx) (leanName : String) (paramTys : Array TyId)
    (retTy : TyId) : String :=
  let paramsStr := String.intercalate " "
    ((paramTys.mapIdx fun i pt => s!"(p{i} : {fc.paramLeanTy i pt})").toList)
  let retStr := fc.valueLeanTy retTy fc.raw.ret
  let resultTy := if fc.conc then "Zig.ConcM Tgt" else if fc.mem then "Zig.MemM" else "Zig.Result"
  s!"def {leanName} {fc.extBinder}{paramsStr} : {resultTy} ({retStr}) := "

def emitFunctionDef (fc : FCtx) (leanName localsName exitName : String) (paramTys : Array TyId)
    (retTy : TyId) (body : Array Inst) (hasNonRetExit : Bool) : String :=
  emitFunctionHeader fc leanName paramTys retTy ++
    emitFunctionBody fc localsName exitName retTy body hasNonRetExit

/-- One function's output in four parts: the `Locals`/`Exit` types, the `again<k>` defs, the
`loop<k>` defs (inner loop first, each after its split-off `part<id>` defs, then the function
body's), and the function def. `emit` joins them, and puts a recursive group's loop, part and
function defs into one `mutual` block. -/
structure FuncParts where
  types : List String
  agains : List String
  loops : List String
  defn : String
  body : String
  /-- Materialization fails for opaque custom code; code-only callers can still render it. -/
  decls : Except String (Array EmittedDecl)
  /-- The prepared context, for `--proof-api` lemmas over the same text. -/
  ctx : FCtx

/-- The static context without block-emission membership, for global encoding. -/
private def mkFCtxUnprepared (f : Func) (structNames : Array (String × String)) (funcNames : Array (String × String))
    (memFuncs : Array String) (globalIds : Array Nat)
    (concFuncs : Array String := #[]) : FCtx :=
  let allInsts := f.allInsts
  let leanName := (funcNames.find? (·.1 == f.name)).map (·.2) |>.getD f.name
  -- `«at»` (a keyword) gives `atLocals`.
  let plain := plainName leanName
  let allocs := collectAllocs f.types allInsts (structNames.map (·.2))
  let fc : FCtx :=
    { types := f.types, structNames, funcNames,
      allocFields := allocs.map fun (i, n, _) => (i, n), blockTys := blockLoopTys allInsts,
      allInsts, brT := brTargets allInsts, repT := repTargets allInsts,
       retTy := f.ret, sourceName := f.name, fnName := leanName,
       localsName := localsStructName leanName,
      exitName := mangleField s!"{plain}Exit", dialect := f.dialect,
      ioModel := f.ioModel, targetOs := f.targetOs, places := #[],
      mem := memFuncs.contains f.name, memFuncs, layouts := f.layouts,
      conc := concFuncs.contains f.name, concFuncs, openFnTys := f.openFnTys,
      abiCalls := f.abiCalls, escaping := escapingAllocs f, globalIds, byteLocals := byteLocals f, raw := f.raw,
      exactFloatDivs := exactFloatDivs allInsts, sentinelChecked := sentinelCheckedSlices allInsts,
      bodies := bodyLists f.body }
  { fc with places := fc.computePlaces, bytePlaces := fc.computeBytePlaces }

/-- The static context of `f`, prepared for block emission. `globalIds`: the block of
 each global of `f.globals`. Bare contexts are also prepared by `emitStmts`. -/
def mkFCtx (f : Func) (structNames : Array (String × String)) (funcNames : Array (String × String))
    (memFuncs : Array String) (globalIds : Array Nat)
    (concFuncs : Array String := #[]) : FCtx :=
  let fc := mkFCtxUnprepared f structNames funcNames memFuncs globalIds concFuncs
  { fc with outwardBlocks := (controlFlowSummaries f.body).outwardBlocks
  }.prepareInstUses.prepareBranchTargets

private def emitOneFunctionWithFallbackMap (f : Func)
    (spawnFallbackMap : Std.HashMap String EmittedCode) (structNames : Array (String × String))
    (funcNames : Array (String × String))
    (memFuncs : Array String) (globalIds : Array Nat) (fnBlocks : Array (String × String × Nat))
    (concFuncs : Array String := #[]) (spawnSemantics : SpawnSemantics := .available)
    (spawnFallbacks : Array (String × EmittedCode) := #[])
    (recursive : Bool) (ticks : TickPolicy) (device : Option DeviceContract := none)
    (naCallee : Bool := false) (envFuncs : Array String := #[]) (split : SplitBound := {})
    (returning : Array String := #[]) (models : Array String := #[]) : FuncParts :=
  let fc := mkFCtxUnprepared f structNames funcNames memFuncs globalIds concFuncs
  let fc := { fc with osEnv := envFuncs.contains f.name, models }
  let fc := { fc with fnBlocks := fnBlocks, spawnSemantics := spawnSemantics, spawnFallbacks := spawnFallbacks, spawnFallbackMap := some spawnFallbackMap, recursive, ticks,
                      deviceContract := device.isSome, deviceAsms := device, split,
                      returning }.prepareInstUses
  -- Only a function that uses memory can access memory during the call: a pure one has none,
  -- and its slice parameters are read by the caller. A function that one with `noalias`
  -- parameters may call (`naCallee`) marks its accesses for the caller's scope.
  let fc := if !fc.mem then fc
    else if !f.noalias.isEmpty then
      if fc.conc then { fc with noalias := some (.error (Noalias.concurrentMsg f.name)) }
      else { fc with noalias := some (Noalias.analyze f), naScope := true }
    else if naCallee && !fc.conc then { fc with noalias := some (.ok (Noalias.calleeMarks f)) }
    else fc
  let allInsts := fc.allInsts
  let leanName := fc.fnName
  let allocs := collectAllocs f.types allInsts (structNames.map (·.2))
  let blTys := fc.blockTys
  let brT := fc.brT
  -- Reuse the ordered constructor inventory for block-emission membership.
  let empty : Std.HashSet InstId := {}
  let fc := { fc with branchTargetSet := some (brT.foldl (fun targets id => targets.insert id) empty) }
  let repT := fc.repT
  let localsName := fc.localsName
  let exitName := fc.exitName
  let escaping := fc.escaping
  let localsStr := emitLocalsStruct structNames f.types localsName allocs escaping fc.mem
    fc.dispatchTys fc.byteLocals fc.ptrBits
  -- Every `loop` in the function, innermost first: `flattenInst`/`Func.allInsts` visits a node
  -- before its children (pre-order), so a parent loop always precedes a nested one; reversing
  -- flips that to child-before-parent, which is what "the inner loop's def is emitted before
  -- the outer one" needs (`docs/generated-code.md` §Loops).
  let loops := (allInsts.filter fun i => match i.op with | .loop _ | .loopSwitchBr .. => true | _ => false).reverse
  let loopParts := loops.map fun inst =>
    let (name, params, header) := fc.loopSignature inst
    let body := lowerLoopBody fc inst
    -- `declaration`'s code is `header ++ body.code` whether or not it has a reference graph.
    (header ++ body.code, body, body.declaration (.loop f.name inst.id) name params header)
  -- The `Exit` constructor of each `prefix` part (`lowerPrefix`), in the loops and the body.
  let loopResumes := (loopParts.flatMap (·.2.1.parts)).filterMap (·.resume)
  let hasNonRetExit := !brT.isEmpty || !repT.isEmpty || !fc.dispatchTys.isEmpty ||
    !loopResumes.isEmpty
  let functionBody := lowerFunctionBody fc localsName exitName f.ret f.body hasNonRetExit
    (fc.conc && ownerCheckedUnlocks.contains f.name)
  let resumes := loopResumes ++ functionBody.parts.filterMap (·.resume)
  let exitStr := emitExitInductive structNames f.types exitName f.ret blTys brT repT fc.mem
    fc.dispatchTys fc.raw fc.ptrBits ++ String.join (resumes.toList.map ("\n" ++ ·))
  let functionHeader := interfacePremiseMarker f ++ emitFunctionHeader fc leanName f.params f.ret
  let params := f.params.mapIdx fun i ty => (s!"p{i}", fc.paramLeanTy i ty)
  let entry := functionBody.declaration (.function f.name) leanName params functionHeader
  let functionCode := functionHeader ++ functionBody.code
  -- Each body's split-off parts come right before it (`FCtx.cutPart`).
  let decls := do
    let loopDecls ← loopParts.mapM fun (_, body, decl) => return body.parts.push (← decl)
    let entry ← entry
    pure (loopDecls.flatten ++ functionBody.parts.push entry)
  { types := [localsStr, exitStr]
    agains := (loops.map (emitAgainDef fc)).toList
    loops := (loopParts.flatMap (fun (code, body, _) => (body.parts.map (·.code)).push code) ++
      functionBody.parts.map (·.code)).toList
    defn := functionCode
    body := functionBody.code
    decls
    ctx := fc }

/-- The loop specification rule at one loop (`docs/generated-code.md`): the library rule of the
function's monad (`Zig.loop_spec`, `Zig.loop_spec_mm`, `Zig.Conc.Proto.WP.loop`) with the
loop's body and repeat test fixed. The client supplies the invariant, the measure and the
post-condition, and proves one iteration; the statement is the library's, not a new rule. -/
def loopSpecLemma (fc : FCtx) (spec : String) (binders : Array (String × String) → String)
    (caps : Array (String × String)) (call again : String) : String :=
  let locals := fc.localsName
  let exit := fc.exitName
  let loop := s!"(Zig.loop ({call}) {again} : {fc.monad} {locals} {exit})"
  if fc.conc then
    s!"theorem {spec}{binders caps} \{γ : Type} \{P : Zig.Conc.Proto Tgt γ} \{t : Zig.ThreadId}\n" ++
    s!"    (inv : {locals} → (Zig.ThreadId → γ) → Zig.Mem → Nat → Prop) (meas : {locals} → Nat)\n" ++
    s!"    (post : {exit} × {locals} → (Zig.ThreadId → γ) → Zig.Mem → Nat → Prop)\n" ++
    s!"    (step : ∀ s G m n, inv s G m n → P.WP t (({call}).run s) (fun r G' m' d =>\n" ++
    s!"      if {again} r.1 then inv r.2 G' m' d ∧ (d < n ∨ d = n ∧ meas r.2 < meas s)\n" ++
    s!"      else post r G' m' d) G m n) :\n" ++
    s!"    ∀ s G m n, inv s G m n → P.WP t ({loop}.run s) post G m n :=\n" ++
    s!"  Zig.Conc.Proto.WP.loop _ _ inv meas post step"
  else if fc.mem then
    s!"theorem {spec}{binders caps}\n" ++
    s!"    (inv : {locals} → Zig.Mem → Prop) (meas : {locals} → Zig.Mem → Nat)\n" ++
    s!"    (post : {exit} → {locals} → Zig.Mem → Prop)\n" ++
    s!"    (step : ∀ s m, inv s m → ∃ e s' m', (({call}).run s).run m = pure ((e, s'), m') ∧\n" ++
    s!"      (if {again} e then inv s' m' ∧ meas s' m' < meas s m else post e s' m')) :\n" ++
    s!"    ∀ s m, inv s m → ∃ e s' m', ({loop}.run s).run m = pure ((e, s'), m') ∧ post e s' m' :=\n" ++
    s!"  Zig.loop_spec_mm _ _ inv meas post step"
  else
    s!"theorem {spec}{binders caps}\n" ++
    s!"    (inv : {locals} → Prop) (meas : {locals} → Nat) (post : {exit} × {locals} → Prop)\n" ++
    s!"    (step : ∀ s, inv s → ∃ e s', ({call}).run s = pure (e, s') ∧\n" ++
    s!"      (if {again} e then inv s' ∧ meas s' < meas s else post (e, s'))) :\n" ++
    s!"    ∀ s, inv s → ∃ r, {loop}.run s = pure r ∧ post r :=\n" ++
    s!"  Zig.loop_spec _ _ inv meas post step"

/-- `--proof-api` lemmas of one emitted function (`docs/generated-code.md`): a model
abbreviation and its unfolding lemma, and per loop (pre-order index `k`) body/again
abbreviations, the body's unfolding lemma and the `Zig.loop` step lemma. Every equality
exposes the actual emitted text and is kernel checked: by `rfl`, or by the definition's
equation lemma for a `partial_fixpoint` (recursive) group. No axiom is introduced. Names come
from the source identity and the loop index (`proofLemmaIndex`), never from AIR IDs. -/
private def emitProofApiKnown (f : Func) (p : FuncParts) (recursive : DeclId → Bool)
    (decls : Array EmittedDecl) : String :=
  let fc := p.ctx
  let base := proofApiName f.name
  -- The definition's environment binders (`FCtx.extBinder`) come first.
  let envBinders := if fc.extBinder.isEmpty then "" else " " ++ fc.extBinder.trimRight
  let binders (xs : Array (String × String)) :=
    envBinders ++ String.join (xs.toList.map fun (name, ty) => s!" ({name} : {ty})")
  let applied (head : String) (xs : Array (String × String)) :=
    head ++ String.join (xs.toList.map fun (name, _) => s!" {name}")
  let proof (id : DeclId) (defn : String) (xs : Array (String × String)) :=
    if recursive id then applied s!"{defn}.eq_def" xs else "rfl"
  let params := f.params.mapIdx fun i ty => (s!"p{i}", fc.paramLeanTy i ty)
  let record := Lean.Json.mkObj ([("format", .str "air2lean-proof-lemmas-v1"),
    ("source", .str f.name), ("definition", .str fc.fnName)] ++ proofLemmaFields f)
  let scalar := match proofApiFacts f with
    | none => []
    | some facts =>
      let v1 := Lean.Json.mkObj [("format", .str "air2lean-proof-api-v1"),
        ("source", .str f.name), ("definition", .str fc.fnName),
        ("model", .str (base ++ "_model")), ("unfold", .str (base ++ "_unfold")),
        ("facts", facts), ("source_map", proofApiSourceMap f)]
      ["-- air2lean-proof-api: " ++ v1.compress]
  let function := String.intercalate "\n" (scalar ++
    ["-- air2lean-proof-lemmas: " ++ record.compress, s!"abbrev {base}_model{envBinders} := {fc.fnName}", "",
     s!"theorem {base}_unfold{binders params} : {applied (base ++ "_model") params} = ({p.body}) :=",
      s!"  {proof (.function f.name) fc.fnName params}"])
  let monad := s!"{fc.monad} {fc.localsName} {fc.exitName}"
  let loops := (proofLoops f).toList.zipIdx.map fun (inst, k) =>
    match decls.find? (·.id == .loop f.name inst.id) with
    | none => placeholder s!"missing lowered declaration for loop {inst.id} of '{f.name}'"
    | some decl =>
      let (body, again, bodyUnfold, step, spec) := proofLoopNames base k
      let defn := decl.name
      let caps := decl.params
      let call := applied body caps
      String.intercalate "\n\n" [
        s!"abbrev {body}{envBinders} := {defn}",
        s!"abbrev {again} := {fc.fnName}.again{inst.id}",
        s!"theorem {bodyUnfold}{binders caps} : {call} = ({decl.body}) :=\n  {proof (.loop f.name inst.id) defn caps}",
        s!"theorem {step}{binders caps} :\n    (Zig.loop ({call}) {again} : {monad}) =\n" ++
          s!"      ({call} >>= fun e => if {again} e then Zig.loop ({call}) {again} else pure e : {monad}) :=\n" ++
          "  Zig.loop.eq_1 _ _",
        loopSpecLemma fc spec binders caps call again]
  String.intercalate "\n\n" (function :: loops)

def emitProofApi (f : Func) (p : FuncParts) (recursive : DeclId → Bool) : String :=
  match p.decls with
  | .ok decls => emitProofApiKnown f p recursive decls
  | .error reason => placeholder reason

/-- Standalone function emission prepares its own first-match fallback lookup. Program
emission shares one prepared map across all functions. Alone, `f` is recursive when it calls
itself, and its ticks follow `TickPolicy.of` on the given classification. -/
def emitOneFunction (f : Func) (structNames : Array (String × String))
    (funcNames : Array (String × String))
    (memFuncs : Array String) (globalIds : Array Nat) (fnBlocks : Array (String × String × Nat))
    (concFuncs : Array String := #[]) (spawnSemantics : SpawnSemantics := .available)
    (spawnFallbacks : Array (String × EmittedCode) := #[]) : FuncParts :=
  let recursive := (callGroups #[f]).any (·.2)
  emitOneFunctionWithFallbackMap f (prepareSpawnFallbackMap spawnFallbacks) structNames funcNames
    memFuncs globalIds fnBlocks concFuncs spawnSemantics spawnFallbacks
    recursive (TickPolicy.of recursive (memFuncs.contains f.name) (concFuncs.contains f.name))

/-! ## Globals (`docs/generated-code.md` §Globals) -/

/-- One block of the memory at program start (`mem0`). -/
structure ProgGlobal where
  /-- What the block holds: a global's Zig name, `a constant`, or a tag name. -/
  label : String
  /-- The initial bytes, a term of type `Array Zig.Byte`. -/
  bytes : String
  align : Nat
  /-- A `var`: a writable block. Anything else is read-only (`Zig.BlockKind.constGlobal`). -/
  isVar : Bool := false
  /-- An `extern` global: its `ExternInit` field and Lean type; `bytes` encode that field. -/
  externField : Option (String × String) := none
  /-- An `extern` global whose type holds a data pointer: `ExternInit` then also has the
  external blocks it can point into (`emitMem0`). -/
  externPtr : Bool := false
  /-- A `threadlocal` global: the block is the main thread's instance, and its index is the
  global's TLS key (§Thread-local storage). -/
  tls : Bool := false

/-- The structure of the explicit external initial state that `mem0` takes (§Globals). -/
def externInitName : String := "ExternInit"

/-- The list of the globals at program start that `mem0` places (`emitMem0`). -/
def startGlobalsName : String := "globals0"

/-- The name reserved for the initial bytes of the `threadlocal` globals, only if there is one. -/
def tlsReservedNames (funcs : Array Func) : Array String :=
  if funcs.any (·.globals.any (·.threadlocal)) then #["tlsInit"] else #[]

/-- Program names reserved for explicit external initial state, only if a global is `extern`. -/
def externReservedNames (funcs : Array Func) : Array String :=
  if funcs.any (·.globals.any (·.isExtern)) then #[externInitName] else #[]

/-- The names `emitMem0` defines (`mem0`, `globals0`, and `ExternInit`/`tlsInit` when there is
an `extern`/`threadlocal` global), reserved wherever it is emitted. -/
def mem0ReservedNames (funcs : Array Func) : Array String :=
  #["mem0", startGlobalsName] ++ externReservedNames funcs ++ tlsReservedNames funcs

/-- The bytes of `term : ty`. -/
def encodeTerm (term ty : String) : String := s!"Zig.Enc.encode ({term} : {ty})"

/-- The initial bytes of global `g` of `fc`'s function. An `undefined` value, or part of one
(`undefPartBytes?`), is undefined bytes. An
`extern` global (`externField = some field`) is the encoding of `ext.field`, never a default. -/
def FCtx.globalBytes (fc : FCtx) (g : Global) (externField : Option String := none) : String :=
  let ty := emitTy (ptrBits := fc.ptrBits) fc.structNames fc.types (fc.tyOfId g.ty)
  if let some field := externField then fc.storageExpr g.ty (encodeTerm s!"ext.{field}" ty) else
  match g.init with
  -- A function: one byte, so that its pointer has a block (an indirect call, M20).
  | some (.func ..) => "#[.undef]"
  | some (.undef _) | none => fc.storageExpr g.ty s!"Array.replicate (Zig.Enc.size ({ty})) .undef"
  | some init =>
    let enc := encodeTerm (fc.resolveVal #[] init (undefFill := true)) ty
    fc.storageExpr g.ty <| (fc.undefPartBytes? g.ty init ((fc.nanConstBytes? init enc).getD enc)).getD
      (placeholder "an `undefined` part without a place")

/-- The globals of the program, and the block of each global of each function (by function
name): the program's block table (`assignGlobalBlocks`), with the bytes of each block. An
unnamed constant with the same initial bytes term as another one shares its block. An `extern`
global gets an `ExternInit` field named after it (`prefix_` stripped), in block order. -/
def collectGlobals (funcs : Array Func) (mkFc : Func → Array Nat → FCtx) (prefix_ : String := "") :
    Array ProgGlobal × Array (String × Array Nat) := Id.run do
  let gb := assignGlobalBlocks funcs fun f ids g => (mkFc f ids).globalBytes g
  let mut out : Array ProgGlobal := #[]
  let mut fields : Array String := typeCoreNames.push "mk"
  for ((k, j), id) in gb.defs.zipIdx do
    let some f := funcs[k]? | continue
    let some g := f.globals[j]? | continue
    let align := gb.aligns[id]!
    match g.name with
    | some n =>
      let fc := mkFc f gb.ids[k]!.2
      let externField := if g.isExtern then
        some (freshName (plainName (mangleName prefix_ n)) fields) else none
      if let some field := externField then fields := fields.push field
      out := out.push { label := n, bytes := fc.globalBytes g externField, align, isVar := !g.isConst,
                        externField := externField.map (·, emitTy (ptrBits := fc.ptrBits) fc.structNames fc.types (fc.tyOfId g.ty)),
                        externPtr := g.isExtern && tyHoldsPtr f.types g.ty,
                        tls := g.threadlocal }
    | none => out := out.push { label := "a constant", bytes := gb.keys[id - gb.named]!, align }
  return (out, gb.ids)

/-- `errorTable`: code `i + 1` is `errorTable[i]` (`Zig.intFromErrorIn`, `Zig.errorFromIntIn`). -/
def emitErrorTable (names : Array String) : String :=
  s!"/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` \
    is `errorTable[i]`. -/\ndef errorTable : Array Zig.ErrName := #[{", ".intercalate (names.toList.map String.quote)}]"

/-- `errorNameOf`: the name of each error of the program (`@errorName`), in the blocks from
`first` on. An error that no error set of the program names throws `.unspecified`. With the
compilation's numbering (`numbered`), the blocks are in code order and the name is found by the
error's position in `errorTable`, as the compiler's name table is indexed by the code. The name
is a slice of the profile's pointer width (`ptrBits`, `sliceTyName`): its length is a `usize`. -/
def emitErrorNameOf (names : Array String) (first : Nat) (numbered : Bool) (ptrBits : Nat) :
    String :=
  let head := s!"def errorNameOf (e : Zig.ErrName) : Zig.Result {sliceTyName ptrBits} :="
  if numbered then
    String.intercalate "\n" [head,
      "  match errorTable.idxOf? e with",
      s!"  | some k => pure ⟨⟨some ({first} + k), 0⟩, BitVec.ofNat {ptrBits} e.utf8ByteSize⟩",
      "  | none => throw .unspecified"]
  else
  let arms := names.toList.zipIdx.map fun (n, k) =>
    s!"  if e = {n.quote} then pure ⟨⟨some {first + k}, 0⟩, {n.toUTF8.size}⟩ else"
  String.intercalate "\n" ([head] ++ arms ++ ["  throw .unspecified"])

/-- The bytes of the name `s` with a 0 sentinel. -/
def nameBytes (s : String) : String :=
  let bs := s.toUTF8.toList.map (s!"{·}")
  encodeTerm (vectorLit (bs ++ ["0"]).toArray) s!"Vector (BitVec 8) {bs.length + 1}"

/-- A function of the program reads the oracle of arbitrary words (`Mem.arbitrary`), so its `mem0`
takes them as a parameter (`emitMem0`): `@returnAddress()` (`Zig.returnAddress`), an environment
read of inline assembly (`Zig.Asm.envWord`, ASM-05) that is not a device event, or an `undefined`
pointer operand (`Zig.undefPtr`). A store of a value that is wholly `undefined` reads no word: it
writes undefined bytes (`Zig.storeUndef`), or a filler that no read observes. -/
def readsOracle (funcs : Array Func) (device : Option DeviceContract := none) : Bool :=
  funcs.any fun f => f.allInsts.any fun i =>
    (match i.op with
      | .store ptr (.undef _) => ptr.hasUndefExcept (!f.admitsUndefPtr ·)
      | op => f.readsUndefPtr op) ||
    match i.op with
    | .retAddr | .libm .. => true
    | .asm .. => i.op.isEnvReadAsm f.dialect.arch &&
        !i.op.isDeclaredAsm device
    | _ => false  -- keep: the emission of no other op calls `Zig.arbitraryWord`

/-- `mem0 σ`: the memory at program start, one block per global, at the addresses that the
placement `σ` gives them (`Zig.Placement`, MM-1). A theorem from `mem0 σ` holds for every `σ`,
so it cannot depend on where a block is. With an `extern` global, `mem0` also takes the explicit
external initial state `ext : ExternInit`, one field per `extern` global in block order: a proof
from `mem0 σ ext` states its assumptions about external storage on `ext`. If an `extern` global
holds a pointer, `ExternInit` also lists the external blocks (`Zig.ExternBlock`) that `mem0`
adds after the program's globals, which such a pointer can point into (L12). The globals it
places are the reducible `globals0` (`globals0 ext`), so a start proof names the globals it uses
and frames the rest by that name, whatever their number (it differs between Zig versions).
A program that reads the oracle of arbitrary words (`oracle`, `readsOracle`) has them as the last
parameter, `mem0 σ arbitrary`. -/
def emitMem0 (gs : Array ProgGlobal) (oracle : Bool) : String :=
  let kind (g : ProgGlobal) := if g.isVar then ".global" else ".constGlobal"
  let lines := gs.toList.zipIdx.map fun (g, k) =>
    let source := match g.externField with
      | some (field, _) => s!" (extern: initial value `ext.{field}`)"
      | none => if g.tls then " (threadlocal: the main thread's instance)" else ""
    s!"  -- {k}: {g.label}{source}\n  ({g.bytes}, {g.align}, {kind g})"
  let body := if lines.isEmpty then "[]" else s!"[\n{",\n".intercalate lines}]"
  let externNames := gs.filterMap (·.externField.map (·.1))
  let storage := if gs.any (·.externPtr) then some (freshName "storage" externNames) else none
  let body := match storage with
    | some field => s!"({body} ++ ext.{field}.map Zig.ExternBlock.global)"
    | none => body
  -- The fields of `ExternInit`: one per `extern` global, and the external storage.
  let externs := gs.toList.zipIdx.filterMap fun (g, k) => g.externField.map fun (field, ty) =>
    let access := if g.isVar then "`var`, writable" else "`const`, read-only"
    s!"  /-- Block {k}: `{g.label}` ({access}). -/\n  {field} : {ty}"
  let externs := match storage with
    | some field => externs ++ [s!"  /-- External storage: block {gs.size} + `i` is `{field}[i]`, after the \
        program's globals. A pointer field may point into it, into a program global or nowhere; \
        any assumption about where is a hypothesis on this value. -/\n  {field} : List Zig.ExternBlock"]
    | none => externs
  -- The start globals by name, so that a proof from `mem0` states the globals it uses and frames
  -- the rest without spelling them out (their number and order differ between Zig versions);
  -- `simp` unfolds it, so `simp [mem0, …]` sees the list as before. They take `ext` exactly when
  -- `mem0` does.
  let hasExt := !externs.isEmpty
  let globalsDef := s!"/-- The program's globals at start, in block order (block `k` is global `k`): \
    initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/\n\
    @[simp] abbrev {startGlobalsName}{if hasExt then s!" (ext : {externInitName})" else ""} : \
    List (Array Zig.Byte × Nat × Zig.BlockKind) := {body}\n\n"
  let body := if hasExt then s!"({startGlobalsName} ext)" else startGlobalsName
  let keys := gs.toList.zipIdx.filterMap fun (g, k) => if g.tls then some s!"{k}" else none
  let body := if keys.isEmpty then s!"Zig.Mem.ofGlobals σ {body}" else
    s!"(Zig.Mem.ofGlobals σ {body}).mainTls #[{", ".intercalate keys}]"
  -- No default: a statement about the memory at program start names the oracle, so it cannot
  -- cover only the runs in which every query answers 0.
  let (oracleParam, body, oracleDoc) := if oracle then
      (" (arbitrary : Array (BitVec 64))", s!"\{ {body} with arbitrary }",
        " The program reads arbitrary words: query `k` of a run answers `arbitrary[k]` (`Mem.arbitrary`).")
    else ("", body, "")
  let tlsDoc := if keys.isEmpty then "" else
    " The main thread's instance of a `threadlocal` global is its block (its TLS key)."
  let tlsInit := if keys.isEmpty then "" else
    let items := gs.toList.zipIdx.filterMap fun (g, k) =>
      if g.tls then some s!"  -- {g.label}\n  ({k}, {g.bytes}, {g.align})" else none
    s!"\n\n/-- The `threadlocal` globals: key, initial bytes and alignment. A spawned thread \
      makes its own instance of each from these (`Zig.ConcM.tlsThread`). -/\n\
      def tlsInit : List (Zig.BlockId × Array Zig.Byte × Nat) := [\n{",\n".intercalate items}]"
  if externs.isEmpty then
    s!"{globalsDef}/-- The memory at program start under the placement `σ`: block `k` is global `k`.{tlsDoc}{oracleDoc} -/\n\
      def mem0 (σ : Zig.Placement){oracleParam} : Zig.Mem := {body}{tlsInit}"
  else
    s!"/-- External initial state: the initial value of each `extern` global, which this program \
      does not define. Fields follow block (initialization) order. Contract: the external \
      definition holds a valid encoding of the field's type before the program starts; any \
      other assumption about external storage is a hypothesis on this value. -/\n\
      structure {externInitName} where\n{"\n".intercalate externs}\n\n\
      {globalsDef}/-- The memory at program start under the placement `σ`: block `k` is global `k`. Blocks \
      are added in order; an `extern` block holds its `ext` field, never a default.{tlsDoc}{oracleDoc} -/\n\
      def mem0 (σ : Zig.Placement) (ext : {externInitName}){oracleParam} : Zig.Mem := {body}{tlsInit}"

/-- `<E>.tagName`: the name of each tag of `E` (`@tagName`), in the blocks from `first` on, as a
slice of the profile's pointer width (`ptrBits`). -/
def emitTagName (lean : String) (fields : Array (String × Int)) (exhaustive : Bool) (bits : Nat)
    (first : Nat) (reserved : Array String) (ptrBits : Nat) : String :=
  let ty := Ty.enum "" 0 exhaustive fields
  let fm := memberLookup ty reserved
  let hn := helperLookup ty reserved
  -- `Option.some`/`Option.none` here and below: in the namespace of the enum, a field named
  -- `some` or `none` would be the enum's (big_enum.py's non-exhaustive enums).
  let slice (k : Nat) (f : String) := s!"⟨⟨Option.some {first + k}, 0⟩, {f.toUTF8.size}⟩"
  let head := s!"def {lean}.{hn "tagName"} (e : {lean}) : Zig.Result {sliceTyName ptrBits} :="
  if exhaustive then
    let arms := fields.toList.zipIdx.map fun ((f, _), k) => s!"  | .{fm f} => pure {slice k f}"
    String.intercalate "\n" ([head, "  match e with"] ++ arms)
  else
    -- A value without a name has no tag name: illegal behaviour, which with safety the AIR
    -- checks before (`is_named_enum_value`). The names keyed by the tag's bits read unsigned, in
    -- their own balanced search tree (`Zig.TagTree`).
    let names := tagTreeText (fields.zipIdx.map fun ((f, v), k) => (v % 2 ^ bits, slice k f))
    String.intercalate "\n" [head,
      s!"  match Zig.TagTree.find? (α := {sliceTyName ptrBits}) {names} (Zig.val false e.{hn "toBits"}) with",
      "  | Option.some s => pure s", "  | Option.none => throw .illegal"]

/-! ## Top level -/

/-- Render one execution from a complete capture. Both dispatch and synchronous
fallback use this call, so their slice reads and memory/provenance treatment agree. -/
def emitCapturedCallWithStorage (name : String) (args : Array (String × Option (String × Nat × Option String)))
    (kind : Nat) : String :=
  let arg (i : Nat) := if args.size == 1 then "a" else s!"capture{i}"
  let itemName (i : Nat) := if args.size == 1 then "items" else s!"items{i}"
  let values := args.mapIdx fun i (_, adapter) =>
    match adapter with | none => arg i | some _ => itemName i
  let term := name ++ (if values.isEmpty then "" else " " ++ String.intercalate " " values.toList)
  let reads := args.toList.zipIdx |>.filterMap fun ((_, adapter), i) =>
    adapter.map fun (item, align, enc) =>
      let read := s!"Zig.readSlice ({item}) {align} {arg i}"
      let read := match enc with
        | none => read
        | some dictionary => s!"(letI : Zig.Enc ({item}) := {dictionary}; {read})"
      s!"          let {itemName i} ← {read}"
  match kind with
  | 2 => term
  | 1 => s!"Zig.ConcM.liftMem ({term})"
  | _ => if reads.isEmpty then s!"Zig.ConcM.liftMem (StateT.lift ({term}))" else
      "Zig.ConcM.liftMem (do\n" ++ String.intercalate "\n" reads ++ s!"\n          StateT.lift ({term}))"

/-- The full-program capture-call builder retains the original identity with the actual
generated call. The code-only API above deliberately exposes no declaration graph. -/
private def lowerCapturedCallWithStorage (source name : String)
    (args : Array (String × Option (String × Nat × Option String))) (kind : Nat) : EmittedCode :=
  EmittedCode.withRefs (emitCapturedCallWithStorage name args kind) #[.function source]

/-- Bind a multi-field capture `a` to the `capture<i>` names of `emitCapturedCallWithStorage`. -/
def emitCaptureUnpack (size : Nat) : String :=
  let binders := (List.range size).map fun i => s!"capture{i}"
  if size > 1 then s!"let ({String.intercalate ", " binders}) := a; " else ""

private def capturedFallbackBody (size : Nat) (call : String) : String :=
  s!"fun a => (do {emitCaptureUnpack size}discard ({call}) : Zig.ConcM Tgt Unit)"

private def futureEagerBody (size : Nat) (call : String) : String :=
  s!"fun a => (do {emitCaptureUnpack size}{call})"

def emitCapturedFallbackWithStorage (name : String) (args : Array (String × Option (String × Nat × Option String)))
    (kind : Nat) : String :=
  capturedFallbackBody args.size (emitCapturedCallWithStorage name args kind)

/-- The caller's eager execution of an `Io.async` task (fallible policy): the complete
capture, the worker's result. -/
private def lowerFutureEager (source name : String)
    (args : Array (String × Option (String × Nat × Option String))) (kind : Nat) : EmittedCode :=
  (lowerCapturedCallWithStorage source name args kind).mapCode (futureEagerBody args.size)

/-- Only async sites execute a caller fallback. Scan all sites before filtering the
ordered first-use descriptions: an earlier `concurrent` site can share the worker. -/
private def lowerSpawnFallbacksWithStorage (funcs : Array Func)
    (descriptions : Array (String × String × Array (String × Option (String × Nat × Option String)) × Nat)) :
    Array (String × EmittedCode) :=
  let empty : Std.HashSet String := {}
  let workers := funcs.foldl (fun workers f => f.allInsts.foldl (fun workers i =>
    match i.op with
    | .call (.func name _ (some worker)) _ =>
      if threadFn? name f.ioModel == some .groupAsync then workers.insert worker else workers
    | _ => workers) workers) empty
  descriptions.filterMap fun (worker, name, args, kind) =>
    if workers.contains worker then
      let body := (lowerCapturedCallWithStorage worker name args kind).mapCode
        (capturedFallbackBody args.size)
      some (worker, body)
    else none

def emitSpawnFallbacksWithStorage (funcs : Array Func)
    (descriptions : Array (String × String × Array (String × Option (String × Nat × Option String)) × Nat)) :
    Array (String × String) :=
  (lowerSpawnFallbacksWithStorage funcs descriptions).map fun (worker, body) => (worker, body.code)

/-- Ordinary capture adapters select their existing global dictionaries. -/
def captureStorageArgs (args : Array (String × Option (String × Nat))) :
    Array (String × Option (String × Nat × Option String)) :=
  args.map fun (ty, adapter) => (ty, adapter.map fun (item, align) => (item, align, none))

def emitCapturedCall (name : String) (args : Array (String × Option (String × Nat)))
    (kind : Nat) : String :=
  emitCapturedCallWithStorage name (captureStorageArgs args) kind

def emitCapturedFallback (name : String) (args : Array (String × Option (String × Nat)))
    (kind : Nat) : String :=
  emitCapturedFallbackWithStorage name (captureStorageArgs args) kind

def emitSpawnFallbacks (funcs : Array Func)
    (descriptions : Array (String × String × Array (String × Option (String × Nat)) × Nat)) :
    Array (String × String) :=
  emitSpawnFallbacksWithStorage funcs (descriptions.map fun (worker, name, args, kind) =>
    (worker, name, captureStorageArgs args, kind))

/-- Whether a value of type `id` holds no pointer identity. Opaque runtime handles
(allocators, `Io`, threads) and unknown types count as holding one. -/
def pointerFree (types : Array Ty) (id : TyId) (fuel : Nat := types.size + 1) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    match types[id]? with
    | some (.int ..) | some (.float _) | some .bool | some .void | some .noreturn
    | some (.errorSet _) | some (.enum ..) => true
    | some (.array _ c _) | some (.vector _ c) | some (.optional c) => pointerFree types c fuel
    | some (.errorUnion s p) => pointerFree types s fuel && pointerFree types p fuel
    | some (.struct _ _ fs) | some (.union _ _ _ fs) => fs.all fun (_, c) => pointerFree types c fuel
    | some (.tuple fs) => fs.all fun c => pointerFree types c fuel
    | _ => false

/-- The `Zig.Conc.Capture` constructor of a captured field (`ZigLean/Conc/Capture.lean`). -/
inductive CaptureClass where
  | value | ptr | slice | other
  deriving BEq, Inhabited

def captureClass (types : Array Ty) (id : TyId) : CaptureClass :=
  match types[id]? with
  | some (.ptr "slice" ..) => .slice
  | some (.ptr ..) => .ptr
  | _ => if pointerFree types id then .value else .other

/-- `Tgt.captures`: every captured field in source order, as a `Zig.Conc.Capture`. The
ownership obligation over it is `Zig.FCapture.grant` (`ZigLean/Sep/Thread/ThreadSpawn.lean`). -/
def emitTgtCaptures (targets : Array (String × Array CaptureClass))
    (futures groups : Array (String × Array CaptureClass) := #[]) : String :=
  let arm (lead : String) (n : String) (classes : Array CaptureClass) :=
    let binder (i : Nat) := if classes.size == 1 then "a" else s!"capture{i}"
    let parts := classes.toList.zipIdx.map fun (c, i) =>
      if c == .ptr || c == .slice then binder i else "_"
    let pattern := match parts with
      | [] => "_"
      | [p] => p
      | _ => s!"({String.intercalate ", " parts})"
    let items := classes.toList.zipIdx.map fun (c, i) => match c with
      | .value => ".value"
      | .ptr => s!".ptr {binder i}"
      | .slice => s!".slice {binder i}"
      | .other => ".other"
    s!"  | .{n}{lead} {pattern} => [{String.intercalate ", " items}]"
  -- A task's group is not a capture, nor is a future target's runtime record: the task owns its
  -- result cells.
  let arms := targets.toList.map (fun (n, classes) => arm "" n classes) ++
    groups.toList.map (fun (n, classes) => arm " _" (groupCtorName n) classes) ++
    futures.toList.map fun (n, classes) => arm " _" (futureCtorName n) classes
  let body := if arms.isEmpty then ["  fun t => nomatch t"] else arms
  String.intercalate "\n" (["/-- Each captured field in source order. A value is copied and carries no ownership;",
    "a pointer or slice copies only its identity, so a spawn proof must hand over or share its",
    "region (`Zig.FCapture.grant`). An `other` field's obligation cannot be discharged. -/",
    s!"def Tgt.captures : Tgt → List Zig.Conc.Capture{if arms.isEmpty then " :=" else ""}"] ++ body)

/-- A target retains the complete source tuple. Each dispatcher applies the fields in
source order, adapting every slice argument for a pure worker in the child thread.
`captureClasses` (by target index) classifies the fields for `Tgt.captures`; a missing entry
classifies every field as `other`. `binders`: the environment binders of `dispatch`
(`FCtx.extBinder`), each with a trailing space. -/
def emitTgtWithStorage (_structNames : Array (String × String)) (extendedCapture : Bool)
    (targets : Array (String × Array (String × Option (String × Nat × Option String)) × Nat))
    (captureClasses : Array (Array CaptureClass) := #[]) (tls : Bool := false)
    (futures : Array (String × Array (String × Option (String × Nat × Option String)) × Nat ×
      String × Array CaptureClass) := #[]) (binders : String := "")
    (groups : Array (String × Array (String × Option (String × Nat × Option String)) × Nat ×
      Array CaptureClass) := #[]) :
    List String × List String :=
  let tupleTy (args : Array (String × Option (String × Nat × Option String))) :=
    if args.isEmpty then "Unit" else if args.size == 1 then args[0]!.1 else
      String.intercalate " × " (args.toList.map fun (ty, _) => s!"({ty})")
  let ctors := targets.toList.map (fun (n, args, _) => s!"  | {n} (a : {tupleTy args})") ++
    groups.toList.map (fun (n, args, _) =>
      s!"  | {groupCtorName n} (taskGroup : Zig.Ptr) (a : {tupleTy args})") ++
    futures.toList.map fun (n, args, _) =>
      s!"  | {futureCtorName n} (futureSlot : Zig.Ptr) (a : {tupleTy args})"
  let captureDoc := if extendedCapture then
    "/-- The spawn targets of the program; fields are captured by value. -/"
    else "/-- The spawn targets of the program. -/"
  let tgt := String.intercalate "\n" ([captureDoc,
    "inductive Tgt where"] ++ ctors)
  let obligation := "/-- The child protocol obligation for the complete captured tuple. Pointer\nidentities are copied; a proof must explicitly justify ownership transfer or sharing. -/\n" ++
    "abbrev Tgt.spawnInit {γ : Type} (P : Zig.Conc.Proto Tgt γ) (target : Tgt) (ghost : γ) : Prop :=\n  P.init target ghost"
  -- One arm: `ctor` is the constructor with its own binders, `run` the thread. With `threadlocal`
  -- globals the thread makes and frees its own instances around it.
  let arm (ctor : String) (args : Array (String × Option (String × Nat × Option String)))
      (run : String) :=
    let run := if tls then s!"Zig.ConcM.tlsThread tlsInit {run}" else run
    if args.size ≤ 1 then s!"  | .{ctor} a => {run}" else
      let binders := (List.range args.size).map fun i => s!"capture{i}"
      s!"  | .{ctor} a =>\n    let ({String.intercalate ", " binders}) := a\n    {run}"
  let spawnArms := targets.toList.map fun (n, args, k) =>
    let run := s!"discard ({emitCapturedCallWithStorage n args k})"
    arm n args (if tls then s!"({run})" else run)
  -- A task of a group runs the worker and leaves its group.
  let groupArms := groups.toList.map fun (n, args, k, _) =>
    let run := s!"Zig.ConcM.groupTask taskGroup (discard ({emitCapturedCallWithStorage n args k}))"
    arm s!"{groupCtorName n} taskGroup" args (if tls then s!"({run})" else run)
  -- An `Io.async` task runs the worker and writes its result into its runtime record.
  let futureArms := futures.toList.map fun (n, args, k, complete, _) =>
    arm s!"{futureCtorName n} futureSlot" args
      s!"do\n      let futureResult ← {emitCapturedCallWithStorage n args k}\n      Zig.ConcM.liftMem ({complete})"
  let arms := spawnArms ++ groupArms ++ futureArms
  let body := if arms.isEmpty then ["  fun t => nomatch t"] else arms
  let dispatch := String.intercalate "\n" (["/-- Runs a spawn target (`Zig.Sched.run`). -/",
    s!"def dispatch {binders}: Tgt → Zig.ConcM Tgt Unit{if arms.isEmpty then " :=" else ""}"] ++ body)
  let captures := emitTgtCaptures (targets.mapIdx fun i (n, args, _) =>
    (n, captureClasses[i]?.getD (args.map fun _ => .other)))
    (futures.map fun (n, _, _, _, classes) => (n, classes))
    (groups.map fun (n, _, _, classes) => (n, classes))
  ([tgt] ++ (if extendedCapture then [obligation, captures] else []), [dispatch])

/-- The environment of a program with open interfaces (`docs/interfaces.md`): `class Ext`, one
field `call<i>` per open function type (`Func.openFnTys`), typed by the first call through a
pointer of that type, and `Ext.closed`, the closed program's environment. Empty without open
types. -/
def emitExt (structNames : Array (String × String)) (funcs : Array Func) (openTys : Array String) :
    List String := Id.run do
  if openTys.isEmpty then return []
  let mut fields : Array String := #[]
  let mut closed : Array String := #[]
  for (tn, i) in openTys.zipIdx do
    let site := funcs.findSome? fun f => f.allInsts.findSome? fun inst => match inst.op with
      | .call v args => if f.calleeValFnTy? v == some tn then some (f, args, inst.ty) else none
      | _ => none
    let some (f, args, ret) := site | return [placeholder s!"an open function type without a call: {tn}"]
    let some ids := (ModelRegistry.argumentTypeIds (ModelRegistry.valueTypeIndex f.types f.allInsts)
      args).toOption | return [placeholder s!"untyped arguments of an open call: {tn}"]
    let ty (id : TyId) := emitTy structNames f.types f.types[id]! (ptrBits := 8 * ptrBytesOf f.layouts)
    let tys := ids.map fun id => s!"({ty id}) → "
    fields := fields.push s!"  /-- `{tn}` -/\n  call{i} : Zig.Ptr → {String.join tys.toList}Zig.ConcM Tgt ({ty ret})"
    closed := closed.push s!"  call{i} {String.join (List.replicate (ids.size + 1) "_ ")}:= throw .illegal"
  return [String.intercalate "\n" (["/-- The environment's implementations of the open interfaces (`docs/interfaces.md`,",
      "premise EXT-05): `call<i> f args` runs the environment's function at `f`, a pointer that is no",
      "function of the program. -/", "class Ext where"] ++ fields.toList),
    String.intercalate "\n" (["/-- The closed program's environment: no function besides the program's. -/",
      "@[reducible] def Ext.closed : Ext where"] ++ closed.toList)]

/-- Preserve the public helper for callers whose captures need ordinary dictionaries. -/
def emitTgt (structNames : Array (String × String)) (extendedCapture : Bool)
    (targets : Array (String × Array (String × Option (String × Nat)) × Nat)) :
    List String × List String :=
  emitTgtWithStorage structNames extendedCapture (targets.map fun (name, args, kind) =>
    (name, captureStorageArgs args, kind))


/-- Binders introduced by generated helpers and function bodies. Types and calls are rendered
unqualified, so their declarations must avoid these names even when the binder belongs to a
different declaration's body. Source field binders already avoid the allocated type names through
`memberNames` and `collectAllocs`. The indexed names follow this program's parameters and AIR
instruction IDs, including the unused-result spellings and extracted loop captures. -/
def generatedBinderNames (funcs : Array Func)
    (targets : Array (String × Func × Array TyId)) (extendedCapture : Bool) :
    Std.HashSet String := Id.run do
  let mut names : Std.HashSet String := {}
  for name in #["v", "e", "g", "_g", "u", "b", "bs", "t", "x", "y", "s", "a", "items", "x0", "x1", "x2",
      "taskGroup", "futureSlot", "futureResult"] do
    names := names.insert name
  for (_, _, fields) in targets do
    if fields.size > 1 then
      for k in [:fields.size] do names := names.insert s!"capture{k}"
  for f in funcs do
    for k in [:f.params.size] do
      names := names.insert s!"p{k}"
      if extendedCapture then names := names.insert s!"items{k}"
    for i in f.allInsts do
      for name in #[s!"i{i.id}", s!"_i{i.id}", s!"v{i.id}", s!"_v{i.id}", s!"a{i.id}", s!"s{i.id}"] do
        names := names.insert name
      if let .loopSwitchBr .. := i.op then
        names := names.insert (dispatchFieldName i.id)
  return names

/-- Allocate source declarations together with their generated names. The unambiguous
historical spelling stays unchanged; a collision gets a stable suffix. `taskCtors` gives the
`Tgt` constructor of a function that a group or an `Io.async` runs (`groupCtorName`, `futureCtorName`):
no other function gets that name, as it may be a `Thread.spawn` target. -/
def allocateDeclNames (structs : Array NamedType) (funcs : Array Func) (prefix_ : String)
    (fixed : Array String) (targets : Array (String × Func × Array TyId))
    (extendedCapture : Bool) (taskCtors : Array (String × (String → String)) := #[]) :
    Array NamedType × Array (String × String) := Id.run do
  let preferred := structs.map (·.leanName) ++ funcs.map (mangleName prefix_ ·.name)
  let mut used := fixed
  let binders := generatedBinderNames funcs targets extendedCapture
  let mut named := #[]
  for s in structs do
    let base := plainName s.leanName
    -- Lean's anonymous instances capitalize the final type-name component.
    let occupied (name : String) : Array String :=
      #[name] ++ #["Repr", "Inhabited", "DecidableEq", "Enc", "Packed"].map
        (fun cls => mangleField s!"inst{cls}{(plainName name).capitalize}")
    let mut k := 0
    let mut name := mangleField base
    while binders.contains name || (occupied name).any used.contains ||
        (k != 0 && (occupied name).any preferred.contains) do
      k := k + 1
      name := mangleField (suffixed base k)
    used := used ++ occupied name
    named := named.push { s with leanName := name }
  let targetNames := targets.map (·.1)
  let mut names := #[]
  for f in funcs do
    let base := plainName (mangleName prefix_ f.name)
    let occupied (name : String) : Array String :=
      let locals := s!"{plainName name}Locals"
      #[name, mangleField locals, mangleField s!"{plainName name}Exit",
        mangleField s!"instInhabited{locals.capitalize}"] ++
        taskCtors.filterMap fun (task, ctor) => if task == f.name then some (ctor name) else none
    let mut k := 0
    let mut name := mangleField base
    while binders.contains name || (occupied name).any used.contains ||
        (targetNames.contains f.name && typeCoreNames.contains name) ||
        (k != 0 && (occupied name).any preferred.contains) do
      k := k + 1
      name := mangleField (suffixed base k)
    used := used ++ occupied name
    names := names.push (f.name, name)
  return (named, names)

/-- Emission needs only the first validated call site of each registered symbol: a direct call
or, for an address-taken binding (E02), a call through a pointer of its type
(`ModelRegistry.modelCallIndex`). The checker validates every site. -/
def firstModelCalls (models : Array ModelBinding) (funcs : Array Func) :
    Std.HashMap String ModelRegistry.CallSite := Id.run do
  if models.isEmpty then return {}
  let index := ModelRegistry.modelCallIndex funcs
  let mut sites : Std.HashMap String ModelRegistry.CallSite := {}
  for m in models do
    if let some site := (index.getD m.symbol #[])[0]? then sites := sites.insert m.symbol site
  return sites

/-- The `zig_run` simp set (`ZigLean/SimpAttr.lean`, docs/proof-automation.md) gets every
executable declaration: each function, each extracted loop body, each model wrapper and
`dispatch`. A kernel-run witness unfolds the run's path with this one set, so it names no
generated declaration. -/
def runAttribute (names : Array String) : List String :=
  if names.isEmpty then [] else [s!"attribute [zig_run] {" ".intercalate names.toList}"]

/-- Emit a typed implementation adapter plus a complete contract obligation. Imported
identifiers are rooted so generated names cannot shadow the user's definitions. -/
def emitModel (m : ModelBinding) (index : Nat) (site : ModelRegistry.CallSite)
    (structNames : Array (String × String)) (concurrent : Bool := false) : String := Id.run do
  let f := site.function
  let ret := site.ret
  -- Checked call sites use the same first-occurrence type resolver as registry validation.
  let ids : Array TyId ← match ModelRegistry.argumentTypeIds site.values site.args with
    | .ok ids => pure ids
    | .error error => return placeholder s!"unchecked model arguments: {error}"
  let ptrBits := 8 * ptrBytesOf f.layouts
  let tyOf (id : TyId) : String := emitTy structNames f.types f.types[id]! (ptrBits := ptrBits)
  let tys : Array String := ids.map tyOf
  let result := tyOf ret
  -- A width family (`ModelBinding.widthFamily`) is taken at the profile's `Zig.PtrWidth`.
  let decl (name : String) : String :=
    if m.widthFamily then s!"(_root_.{name} Zig.PtrWidth.w{ptrBits})" else s!"_root_.{name}"
  let argsTy := if tys.isEmpty then "Unit" else
    " × ".intercalate (tys.map fun ty => s!"({ty})").toList
  let names := (Array.range tys.size).map fun i => s!"p{i}"
  let binders := (tys.zip names).map fun (ty, name) => s!"({name} : {ty})"
  let tuple := if names.isEmpty then "()" else if names.size == 1 then names[0]!
    else s!"({", ".intercalate names.toList})"
  let base := s!"air2lean_model_{index}"
  let errors := "[" ++ ", ".intercalate (m.errors.map ("Zig.Error." ++ ·)).toList ++ "]"
  let termination := if m.termination == "partial" then "«partial»" else "total"
  let holds := s!"{base}_contract.Holds .{termination} {errors} .{m.effects} {decl m.implementation}"
  -- Right-associated argument tuple: parameter `i` of `n` is `.2` (i times) then `.1` unless last.
  let project (i : Nat) : String :=
    "args" ++ String.join (List.replicate i ".2") ++ (if i + 1 < tys.size then ".1" else "")
  let regions (indices : Array Nat) : String :=
    (if indices.isEmpty then "fun _ => [" else "fun args => [") ++
      ", ".intercalate (indices.map fun i => s!"Zig.External.Region.block {project i}").toList ++ "]"
  let (footprintDef, obligation) := match m.footprint with
    | some (.params reads writes) =>
      ([s!"def {base}_footprint : Zig.External.Footprint ({argsTy}) where\n" ++
          s!"  reads := {regions reads}\n  writes := {regions writes}"],
        s!"{holds} ∧ {base}_contract.Respects {base}_footprint")
    | some .recorded => ([], s!"{holds} ∧ Zig.External.Contract.Recorded {decl m.implementation}")
    | none => ([], holds)
  -- E02, EXT-04: in a concurrent program each declared footprint block is claimed first. The
  -- entries of a `recorded` model are its claims.
  let run := s!"{decl m.implementation} {tuple}"
  let call := if !concurrent then run else match m.footprint with
    | some (.params reads writes) =>
      String.join ((reads.map (s!"Zig.External.claim p{·} .read *> ") ++
        writes.map (s!"Zig.External.claim p{·} .write *> ")).toList) ++ run
    | some .recorded => s!"Zig.External.recorded ({run})"
    | none => run
  let evidence := match m.proof with
    | some proof => s!"theorem {base}_evidence : {obligation} := {decl proof}"
    | none => s!"-- Explicit imported-model assumption; reported in air2lean-models.\naxiom {base}_evidence : {obligation}"
  return String.intercalate "\n\n" ([
    s!"def {base}_contract : Zig.External.Contract ({argsTy}) ({result}) := {decl m.contract}",
    s!"def {base} {" ".intercalate binders.toList} : Zig.MemM ({result}) := {call}"] ++
    runAttribute #[base] ++ footprintDef ++ [evidence])

/-- The program's pointer width in bits (`FCtx.ptrBits`): every function of one export has the
same profile (`Air2Lean/Air/Profile.lean`). -/
def programPtrBits (funcs : Array Func) : Nat :=
  8 * ((funcs[0]?.map (ptrBytesOf ·.layouts)).getD 8)

/-- The profile's transcendental functions (`Zig.LibmImpl`, premise MTH-02), declared (and
`libmImpl` reserved) once per program that calls one (`Op.libm`): every `@sin` … `@log10` of the
module is `Zig.Float.libmCall libmImpl`. The key is the profile's (`BuildProfile.libmKey`; every
function of one export has the same profile), so two targets' transcendental functions are
unrelated (docs/architecture-audit/2026-12-17-libm-one-function-all-targets.md), and so is whether
the compiler may compute a call (`Dialect.libmFolds`). -/
def libmDecl (funcs : Array Func) : Option String := do
  let f ← funcs[0]?
  let key ← f.libmKey
  guard (funcs.any (·.allInsts.any (·.op matches .libm ..)))
  return s!"/-- What computes this profile's transcendental calls (premise MTH-02). -/\n\
    def libmImpl : Zig.LibmImpl := \{ key := {key.quote}, folds := {f.dialect.libmFolds} }"

/-- `--name-bool-enc` (`docs/generated-code.md` §The `bool` encoding): the dictionary of the
translation's `bool` loads, stores and struct fields (`boolStorageEnc`; every function of one
export has the same profile) under a name that a statement about `bool` memory refers to, so one
proof text holds over every version's translation. The other declarations stay as without it. -/
def emitBoolEnc (funcs : Array Func) : String :=
  let enc := (boolStorageEnc (funcs[0]?.bind (·.dialect.intExtOrder?))).getD "inferInstance"
  s!"/-- How this translation stores a `bool`. -/\nabbrev {boolEncName} : Zig.Enc Bool := {enc}"

/-- A 32-bit profile opens the 4-byte `Enc` instances of `Ptr` and `?*T`
(`ZigLean/Mem/Width.lean`); a 64-bit program keeps the global ones. -/
def wasm32Open (funcs : Array Func) : List String :=
  if programPtrBits funcs == 32 then ["open scoped Zig.Wasm32"] else []

/-- The profile's `Enc` instances: `wasm32Open`, and a big-endian profile's encodings (`ZigLean/Endian.lean`,
T03). A certificate opens them too: its `inferInstance` is then the generated code's. -/
def profileOpens (funcs : Array Func) : List String :=
  wasm32Open funcs ++ (if funcs.any (·.dialect.bigEndian) then ["open scoped Zig.BigEndian"] else [])

/-- Runtime names of the 64-bit model that a 32-bit translation must not contain: each has a
width-parameterized form (`ZigLean/Mem/Width.lean`). `Main` refuses such an output. -/
def width64Names : List String :=
  ["Zig.readSlice ", "Zig.memset ", "Zig.memmove ", "Zig.len ", "Zig.index ", "Zig.vindex ",
   "Zig.ptrAddr ", "Zig.optPtrAddr ", ".elem ", ".elemSub ",
   -- Checks of unchecked illegal behaviour not yet tested at 32 bits (`memcpy` and
   -- `checkSentinelByte` take 64-bit counts): a 32-bit program that needs one is refused, not
   -- translated without the check. (`checkAlign` and `checkSliceEnd` are tested at 32 bits by
   -- tests/roadmap/alloc-fba, wasm32; `checkAddr` takes the address as a `Nat` and is tested at
   -- 32 bits by tests/roadmap/pointer-width/cptrs.zig.)
   "Zig.memcpy ", "Zig.checkSentinelByte ", "Zig.checkParent ", "Zig.checkCopyLen ",
   -- The 64-bit C/allowzero storage dictionaries (`nullablePtrEncOf .w32` on a 32-bit profile),
   -- as `letI` values and as `optionWith` arguments.
   "Zig.nullablePtrEnc;", "Zig.nullablePtrEnc)", "Zig.nullableSliceEnc;", "Zig.nullableSliceEnc)"]

/-- `Zig.Slice` as a whole identifier (not `Zig.Slice32`/`Zig.SliceOf`), or a name of
`width64Names`, in a 32-bit translation's source. -/
def width64Leak (src : String) : Option String :=
  let parts := src.splitOn "Zig.Slice"
  let wholeSlice := parts.drop 1 |>.any fun rest =>
    match rest.toList.head? with
    | some c => !(c.isAlphanum || c == '_')
    | none => true
  if wholeSlice then some "Zig.Slice" else width64Names.find? fun n => (src.splitOn n).length > 1

/-- The shape of one emitted function that an AIR certificate (`Air2Lean/Certificate.lean`)
restates: its `Locals`/`Exit` types and constructors, and its loop defs. Data only; the
certificate's kernel check is what makes it trustworthy. -/
structure CertShape where
  localsName : String
  exitName : String
  /-- The `Locals` field of each `alloc` and of each labelled switch's selector. -/
  fields : Array (InstId × String)
  escaping : Array InstId
  byteLocals : Array InstId
  /-- The `br<k>` and `rep<k>` constructors, and each block's and loop's result type. -/
  brT : Array InstId
  repT : Array InstId
  blockTys : Array (InstId × TyId)
  /-- Each loop's captured parameters `(id, name)`, in order. -/
  loops : Array (InstId × Array (InstId × String))
  /-- The labelled switches: each has a `dispatch<k>` constructor. -/
  dispatches : Array InstId
  /-- Some body is split into `part` definitions (`FCtx.cutPart`). -/
  split : Bool := false
  /-- Each memory access is followed by its mark for a `noalias` scope (`FCtx.noalias`). -/
  marked : Bool := false
  /-- The memory loads that nothing reads: `Zig.loadDiscardBytes`, which decodes no value. -/
  discarded : Array InstId := #[]
  deriving Inhabited

/-- The certificate shape of a function's emission context. -/
def FCtx.certShape (fc : FCtx) : CertShape :=
  { localsName := fc.localsName, exitName := fc.exitName,
    fields := fc.allocFields ++ fc.dispatchTys.map fun (id, _) => (id, dispatchFieldName id),
    escaping := fc.escaping, byteLocals := fc.byteLocals, brT := fc.brT, repT := fc.repT,
    blockTys := fc.blockTys,
    loops := fc.allInsts.filterMap fun i => match i.op with
      | .loop _ | .loopSwitchBr .. => some (i.id, (fc.loopParams i).map fun (id, name, _) => (id, name))
      | _ => none,
    dispatches := fc.dispatchTys.map (·.1), marked := fc.noalias.isSome,
    discarded := fc.allInsts.filterMap fun i => match i.op with
      | .load p => if fc.isMemPtr p && !fc.isVolatileVal p && !fc.isReferenced i.id then some i.id else none
      | _ => none }

/-- The spawn targets of the program as the certificates read them (`Air2Lean/Certificate.lean`). -/
structure CertSpawn where
  policy : SpawnSemantics := .available
  /-- For each spawned function: its Zig name, its `Tgt` constructor, and the function of its first spawn
  with the types of the captured fields there. -/
  targets : Array (String × String × Func × Array TyId) := #[]
  /-- The same for each function that a task of an `Io.Group` runs. -/
  groups : Array (String × String × Func × Array TyId) := #[]
  /-- The `Tgt` constructors of the `Io.async` tasks. -/
  futures : Array String := #[]
  /-- Why the generated `dispatch` is no function of the target alone, if it is none. -/
  outside : Option String := none

/-- One emitted program in the pieces that `emitWithNames` concatenates. `groups` are the
call groups (`callGroups`) in emission order: each group's member source names, the source
names of the functions it references outside itself (`calleesOf`), and its declarations. -/
structure EmitParts where
  /-- `import` lines and the spawn-policy comment, before `namespace`. -/
  header : List String
  /-- Scoped instances every module opens right after its `namespace` (`wasm32Open`). -/
  opens : List String := []
  /-- Types, inline assembly, models, globals and `Tgt`: everything the functions share. -/
  preamble : List String
  groups : Array (Array String × Array String × String)
  /-- The exact lowered declaration SCCs used inside those source distribution groups. -/
  declGroups : Array DeclGroup
  /-- `dispatch`, which references the spawn targets. -/
  dispatch : List String
  /-- Source names of the functions `dispatch` references. -/
  dispatchTargets : Array String
  /-- Each function's declaration name. -/
  declNames : Array (String × String)
  /-- Each named type's Lean name, by its Zig name. -/
  structNames : Array (String × String) := #[]
  /-- The `Zig.Enc` instance of a struct or enum that the module declares without one (no function
  has it in memory), by its Zig name: the caller of a function that takes a slice of them has them in
  memory (`Zig.readSlice`), so a certificate declares it. -/
  dictionary : String → Option String := fun _ => none
  /-- The functions emitted in `Zig.MemM` (`memoryFunctions`) and in `Zig.ConcM`
  (`concFunctions`). -/
  memFuncs : Array String := #[]
  concFuncs : Array String := #[]
  /-- The block in `mem0` of each global of each function, by the function's name (`collectGlobals`). -/
  globalIds : Array (String × Array Nat) := #[]
  /-- Each function's certificate shape (`CertShape`). -/
  shapes : Array (String × CertShape) := #[]
  spawn : CertSpawn := {}
  /-- The recursive declaration groups above a bound (`DeclGroup.overLimit`). -/
  groupLimits : Array GroupLimit := #[]

/-- The modules the header imports. -/
def EmitParts.headerImports (parts : EmitParts) : List String :=
  parts.header.filterMap fun line => (line.dropPrefix? "import ").map (·.toString)

/-- Emit a complete original program, using its canonical effect and call-group analysis.
`prefix_` is stripped from every Zig name (function or struct) before mangling. Each
function's dialect carries its `--float-semantics` (`Dialect.floatSemantics`). -/
def emitProgramParts (program : Program) (prefix_ : String)
    (spawnSemantics : SpawnSemantics := .available) (proofApi : Bool := false)
    (device : Option DeviceContract := none) (split : SplitBound := {})
    (nameBoolEnc : Bool := false) : EmitParts :=
  let funcs := program.funcs
  let models := program.models
  let memFuncs := program.memFuncs
  let concFuncs := program.concFuncs
  let envFuncs := envFunctions funcs
  let openTys := (funcs[0]?.map (·.openFnTys)).getD #[]
  let asmDefs := collectAsmOps funcs
  let hasErrorName := funcs.any (·.allInsts.any (·.op.isErrorName))
  let errorTable := errorTableOf funcs
  let libm := libmDecl funcs
  let targets := spawnTargets funcs
  let groupTasks := groupTargets funcs
  let futures := futureTargets funcs
  let extendedCapture := (targets ++ groupTasks).any (fun (_, _, fields) => fields.size != 1) ||
    !futures.isEmpty
  let modelCalls := firstModelCalls models funcs
  let maxModelArgs := modelCalls.fold (fun count _ site => max count site.args.size) 0
  let modelBinders := (Array.range maxModelArgs).map fun i => s!"p{i}"
  let modelNames := models.zipIdx.flatMap fun (m, i) =>
    #[s!"air2lean_model_{i}", s!"air2lean_model_{i}_contract", s!"air2lean_model_{i}_evidence"] ++
      (if m.footprint matches some (.params ..) then #[s!"air2lean_model_{i}_footprint"] else #[])
  let apiNames := if proofApi then funcs.flatMap proofLemmaNames else #[]
  let fixed := runtimeNames ++ apiNames ++ modelNames ++ modelBinders ++
    (if memFuncs.isEmpty then #[] else
      mem0ReservedNames funcs) ++
    (if concFuncs.isEmpty then #[] else #["Tgt", "dispatch"]) ++
    (if openTys.isEmpty then #[] else #["Ext"]) ++
    (if extendedCapture then #["spawnInit", "captures"] else #[]) ++
    (if hasErrorName then #["errorNameOf"] else #[]) ++
    (if errorTable.isSome then #["errorTable"] else #[]) ++
    (if libm.isSome then #["libmImpl"] else #[]) ++ asmDefs.flatMap (·.declNames) ++
    (if device.isSome then #[deviceDefName] else #[]) ++
    (if nameBoolEnc then #[boolEncName] else #[])
  let (structs, ownFuncNames) := allocateDeclNames (collectNamed funcs prefix_) funcs prefix_ fixed
    (targets ++ groupTasks ++ futures.map fun (nm, f, fields, _) => (nm, f, fields)) extendedCapture
    (groupTasks.map (·.1, groupCtorName) ++ futures.map (·.1, futureCtorName))
  let funcNames := ownFuncNames ++ models.mapIdx (fun i m => (m.symbol, s!"air2lean_model_{i}"))
  let structNames := structs.map fun s => (s.zigName, s.leanName)
  let encNames := encTypeNames funcs memFuncs
  let structsStr := (structs.map (emitNamed structNames encNames)).toList
  let asmStr := asmDefs.toList.map emitAsmDef
  let modelStr := (models.mapIdx fun index model =>
    match modelCalls[model.symbol]? with
    | some site => emitModel model index site structNames (!concFuncs.isEmpty)
    | none => "").toList
  let mkFc (f : Func) (ids : Array Nat) := mkFCtxUnprepared f structNames funcNames memFuncs ids
  let (globals, ids) := collectGlobals funcs mkFc prefix_
  -- The tag names are blocks after the globals.
  let ptrBits := programPtrBits funcs
  let (globals, tagDefs) := (tagNameEnums funcs).foldl (init := (globals, #[]))
    fun (gs, defs) (name, fields, exhaustive, bits) =>
      let lean := (structNames.find? (·.1 == name)).map (·.2) |>.getD name
      let d := emitTagName lean fields exhaustive bits gs.size (structNames.map (·.2)) ptrBits
      let gs := fields.foldl (fun gs (f, _) =>
        gs.push { label := s!"the name of {lean}.{f}", bytes := nameBytes f, align := 1 }) gs
      (gs, defs.push d)
  let errNames := errorNames funcs
  let errDefs := if hasErrorName then
    [emitErrorNameOf errNames globals.size (numbered := errorTable.isSome) ptrBits] else []
  let globals := errNames.foldl (fun gs n =>
    gs.push { label := s!"the name of error.{n}", bytes := nameBytes n, align := 1 }) globals
  let globalsStr := if memFuncs.isEmpty then [] else
    [emitMem0 globals (readsOracle funcs device)] ++ tagDefs.toList ++ errDefs
  let idsOf (f : Func) := ((ids.find? (·.1 == f.name)).map (·.2)).getD #[]
  let fnBlocks := (fnRefs funcs).filterMap fun (tn, nm) =>
    (globals.findIdx? (·.label == nm)).map (tn, nm, ·)
  let leanOf (nm : String) := (funcNames.find? (·.1 == nm)).map (·.2) |>.getD nm
  let describe (nm : String) (f : Func) (fields : Array TyId) :=
      let kind := if concFuncs.contains nm then 2 else if memFuncs.contains nm then 1 else 0
      -- The physical capture comes from the first call; conversion requirements
      -- belong to the worker contract and must also accept later weaker captures.
      let worker := (funcs.find? (·.name == nm)).getD f
      let args := fields.mapIdx fun index a =>
        let parameter := worker.params[index]!
        let adapter := if kind != 0 then none else match worker.types[parameter]! with
          | .ptr "slice" true child =>
            some (emitTy structNames worker.types worker.types[child]!,
              Nat.min ((worker.layouts[parameter]?.bind (·.ptrAlign)).getD 1)
                ((worker.layouts[child]?.bind (·.align)).getD 1),
              emitStorageEnc structNames worker.types worker.errorSetBits child worker.layouts
                (ptrBits := 8 * ptrBytesOf worker.layouts)
                (intExt := worker.dialect.intExtOrder?) (order := worker.dialect.orderTerm))
          | _ => none
        (emitTy structNames f.types f.types[a]!, adapter)
      (nm, leanOf nm, args, kind)
  let targetDescriptions := targets.map fun (nm, f, fields) => describe nm f fields
  let groupDescriptions := groupTasks.map fun (nm, f, fields) => describe nm f fields
  -- `Io.async` tasks: the description, the result write and the capture classes.
  let futureDescriptions := futures.map fun (nm, f, fields, r) =>
    let (_, name, args, kind) := describe nm f fields
    let complete := withStorageEnc structNames f.types f.errorSetBits r
      "Zig.Future.complete futureSlot futureResult" f.layouts (intExt := f.dialect.intExtOrder?) (order := f.dialect.orderTerm)
    (nm, name, args, kind, complete, fields.map (captureClass f.types))
  -- Every `Io.Group.async` and `Io.async` call needs the task's caller execution (the eager
  -- outcome) under every spawn policy (`groupAsyncWithPolicyC`, `asyncWithPolicyC`).
  let spawnFallbacks := lowerSpawnFallbacksWithStorage funcs groupDescriptions ++
    futureDescriptions.map fun (nm, name, args, kind, _, _) =>
      (futureEagerKey nm, lowerFutureEager nm name args kind)
  let spawnFallbackMap := prepareSpawnFallbackMap spawnFallbacks
  let (tgtStr, dispatchStr) := if concFuncs.isEmpty then ([], []) else
    emitTgtWithStorage structNames extendedCapture (targetDescriptions.map fun (_, name, args, kind) => (name, args, kind))
      (targets.map fun (_, f, fields) => fields.map (captureClass f.types)) (globals.any (·.tls))
      (futureDescriptions.map fun (_, name, args, kind, complete, classes) =>
        (name, args, kind, complete, classes))
      -- `dispatch` takes the OS environment when a task it runs does (`envFunctions`).
      ((if openTys.isEmpty then "" else "[Ext] ") ++
        if ((targets ++ groupTasks).map (·.1) ++ futures.map (·.1)).any envFuncs.contains then
          "[Zig.Os.HasEnv] " else "")
      ((groupTasks.zip groupDescriptions).map fun ((_, f, fields), (_, name, args, kind)) =>
        (name, args, kind, fields.map (captureClass f.types)))
  let tgtStr := tgtStr ++ emitExt structNames funcs openTys
  let allNames := funcs.map (·.name)
  let refs := fnRefs funcs
  -- Every function that a function with `noalias` parameters may call (`FCtx.noalias`).
  let naCallees := dedupNames ((funcs.filter (!·.noalias.isEmpty)).flatMap fun f =>
    reachable funcs allNames refs f.name)
  -- The step ticks, from the same table as the certificate's (`Program.tickPolicies`). Every
  -- source function has an entry.
  let tickPolicies : Std.HashMap String TickPolicy := Std.HashMap.ofList program.tickPolicies.toList
  let emitGroup (members : Array Func) (recursive : Bool) (returning : Array String) :=
    (members, recursive, members.toList.map fun f =>
      emitOneFunctionWithFallbackMap f spawnFallbackMap structNames funcNames memFuncs
        (idsOf f) fnBlocks concFuncs spawnSemantics spawnFallbacks recursive
        (tickPolicies.getD f.name {}) device (naCallees.contains f.name) envFuncs split returning
        program.modelNames)
  let sourceOwners : Std.HashMap String Nat := program.groups.zipIdx.foldl
    (fun owners ((members, _), index) =>
      members.foldl (fun owners f => owners.insert f.name index) owners) {}
  let lowerGroups (groupParts : Array (Array Func × Bool × List FuncParts)) : Except String
      (Array DeclGroup × Array (Array DeclGroup) × Std.HashSet DeclId) := do
    let decls ← groupParts.foldlM (init := #[]) fun decls (_, _, parts) => do
      parts.foldlM (init := decls) fun decls part => do
        pure (decls ++ (← part.decls))
    let groups := (Graph.callGroupsBy decls (·.id) (·.refs)).map fun (members, recursive) =>
      ({ members, recursive } : DeclGroup)
    let mut byOwner : Array (Array DeclGroup) := Array.replicate groupParts.size #[]
    let mut recursiveIds : Std.HashSet DeclId := {}
    for group in groups do
      let some first := group.members[0]? | throw "an empty executable declaration SCC"
      let some owner := sourceOwners[first.id.sourceName]?
        | throw "an executable declaration has no original source distribution group"
      -- Lowering only removes original call edges or extracts helpers within their owner.
      unless group.members.all (fun decl => sourceOwners[decl.id.sourceName]? == some owner) do
        throw "an executable declaration SCC crosses original source distribution groups"
      -- Entry ticks and stack frames follow the source groups (`Program.entryTicked`): a function
      -- that the declarations call recursively must be recursive in its source group too. The
      -- source graph has every call edge (`calleesOf`), so this only fails on a graph mismatch.
      if group.recursive && group.members.any (·.id matches .function _) then
        let some (_, sourceRecursive, _) := groupParts[owner]?
          | throw "an executable declaration has no original source distribution group"
        unless sourceRecursive do
          throw "a recursive executable declaration SCC in a non-recursive original source group"
      byOwner := byOwner.modify owner (·.push group)
      if group.recursive then
        for decl in group.members do recursiveIds := recursiveIds.insert decl.id
    pure (groups, byOwner, recursiveIds)
  let firstParts := program.groups.map fun (members, recursive) => emitGroup members recursive #[]
  let first := lowerGroups firstParts
  -- A source group whose `mutual` block is above a group bound is lowered again with the heads of
  -- its statement lists split off into `prefix` parts outside the block (`lowerPrefix`). Every
  -- other group keeps its first lowering, so a program within the bounds is emitted unchanged.
  let overOwners := match first with
    | .ok (groups, _, _) => groups.filterMap fun (group : DeclGroup) =>
        if (group.overLimit split concFuncs.contains).isNone then none
        else group.members[0]?.bind (sourceOwners[·.id.sourceName]?)
    | .error _ => #[]
  let groupParts := if overOwners.isEmpty then firstParts else
    firstParts.zipIdx.map fun (parts@(members, recursive, _), index) =>
      if overOwners.contains index then emitGroup members recursive (members.map (·.name))
      else parts
  let lowered := if overOwners.isEmpty then first else lowerGroups groupParts
  let shapes := groupParts.flatMap fun (members, _, parts) =>
    (members.toList.zip parts).toArray.map fun (f, p) => (f.name,
      { p.ctx.certShape with split := p.decls.toOption.any (·.any (·.id.isSplit)) })
  let (declGroups, byOwner, recursiveIds, loweringErrors) := match lowered with
    | .ok (groups, byOwner, recursiveIds) => (groups, byOwner, recursiveIds, [])
    | .error reason => (#[], Array.replicate groupParts.size #[], {}, [placeholder reason])
  let groupLimits := declGroups.filterMap (·.overLimit split concFuncs.contains)
  let groups := groupParts.mapIdx fun index (members, _, parts) =>
    let names := members.map (·.name)
    let callees := dedupNames (members.flatMap (calleesOf allNames refs)) |>.filter (!names.contains ·)
    let executable := byOwner[index]!
    let declarations := executable.toList.map fun group =>
      let defs := group.members.toList.map (·.code)
      if group.recursive then
        String.intercalate "\n\n" (["mutual"] ++
          defs.map (fun code => s!"{code}\npartial_fixpoint") ++ ["end"])
      else String.intercalate "\n\n" defs
    let text := String.intercalate "\n\n"
      (parts.flatMap (·.types) ++ parts.flatMap (·.agains) ++ declarations ++
        -- A recursive member enters by its unsplit equation: its own equation lemmas split a
        -- `match` on a parameter into one lemma per case, which a computed argument never matches.
        runAttribute (executable.flatMap fun g =>
          g.members.map fun d => if g.recursive then d.name ++ ".eq_def" else d.name) ++
        (if proofApi then (members.toList.zip parts).map fun (f, p) =>
          emitProofApi f p recursiveIds.contains else []))
    (names, callees, text)
  -- The runtime root holds no proof-only module (assurance/runtime-root.json), so the module of
  -- the loop rule over memory (`loopSpecLemma`) is imported where a `--proof-api` lemma uses it.
  let memRule := proofApi && funcs.any fun f =>
    memFuncs.contains f.name && !concFuncs.contains f.name && !(proofLoops f).isEmpty
  { header := ["import ZigLean"] ++ (models.map (fun m => s!"import {m.importModule}")).toList ++
      (if memRule then ["import ZigLean.Mem.Lemmas"] else []) ++
      (if spawnSemantics == .fallible then ["/- Thread assignment policy: fallible; all declared spawn errors and Io.Group caller fallback are modeled. -/"] else [])
    opens := profileOpens funcs
    preamble := loweringErrors ++ (if nameBoolEnc then [emitBoolEnc funcs] else []) ++
      structsStr ++ asmStr ++ modelStr ++ (device.map DeviceContract.emitDef).toList ++
      (errorTable.map emitErrorTable).toList ++ globalsStr ++ tgtStr ++
      libm.toList
    groups
    declGroups
    dispatch := dispatchStr ++ runAttribute (if dispatchStr.isEmpty then #[] else #["dispatch"])
    -- The spawn targets and the tasks of `Io.Group` and `Io.async`: `dispatch` calls each by name.
    dispatchTargets := if dispatchStr.isEmpty then #[] else
      targets.map (·.1) ++ groupTasks.map (·.1) ++ futures.map (·.1)
    spawn := {
      policy := spawnSemantics
      targets := targets.map fun (nm, f, fields) => (nm, leanOf nm, f, fields)
      groups := groupTasks.map fun (nm, f, fields) => (nm, groupCtorName (leanOf nm), f, fields)
      futures := futures.map fun (nm, _) => futureCtorName (leanOf nm)
      outside :=
        if globals.any (·.tls) then some "a thread makes its own `threadlocal` globals"
        else if !openTys.isEmpty then some "the program has an open interface"
        else if (targets.map (·.1) ++ groupTasks.map (·.1) ++ futures.map (·.1)).any envFuncs.contains then
          some "a spawned function reads the OS environment"
        else none }
    declNames := ownFuncNames, structNames, memFuncs, concFuncs, shapes, groupLimits, globalIds := ids,
    dictionary := fun name => (structs.find? (·.zigName == name)).bind fun s =>
      if encNames.contains name || !(s.ty matches .struct .. | .enum ..) then none
      else some (emitEnc structNames s) }

/-- Convenience entry point for callers with checked source functions and model bindings. The
CLI shares the constructed `Program` with reference semantics and certificates directly. -/
def emitParts (funcs : Array Func) (prefix_ : String)
    (models : Array ModelBinding := #[])
    (spawnSemantics : SpawnSemantics := .available) (proofApi : Bool := false)
    (device : Option DeviceContract := none) (split : SplitBound := {}) : EmitParts :=
  emitProgramParts ⟨funcs, models⟩ prefix_ spawnSemantics proofApi device split

/-- The single-file output: every part in order under one `namespace`. -/
def EmitParts.render (p : EmitParts) (ns : String) : String :=
  String.intercalate "\n\n" (p.header ++ [s!"\nnamespace {ns}"] ++ p.opens ++ p.preamble ++
    (p.groups.map (·.2.2)).toList ++ p.dispatch ++ [s!"end {ns}"])

/-- `funcs → one Lean source file` (`emitParts`). Also returns each function's declaration name. -/
def emitWithNames (funcs : Array Func) (ns : String) (prefix_ : String)
    (models : Array ModelBinding := #[])
    (spawnSemantics : SpawnSemantics := .available) (proofApi : Bool := false)
    (device : Option DeviceContract := none) :
    String × Array (String × String) :=
  let p := emitParts funcs prefix_ models spawnSemantics proofApi device
  (p.render ns, p.declNames)

/-- The kinds of the placeholders in the generated source `src`, deduplicated, in order. -/
def placeholdersIn (src : String) : Array String :=
  ((src.splitOn s!"{placeholderMarker} \"").drop 1).foldl (init := #[]) fun acc part =>
    let what := (part.splitOn "\"").head!
    if acc.contains what then acc else acc.push what

/-- Fail closed on output that contains a `placeholder` (an arm the checker did not exclude): a
translation error, never a Lean term that succeeds (MM-6). -/
def checkPlaceholders (src : String) : Except String Unit := do
  let kinds := placeholdersIn src
  unless kinds.isEmpty do
    throw s!"EMITTER_PLACEHOLDER: the input reached emitter arms that the checker should \
      exclude ({"; ".intercalate (kinds.extract 0 8).toList}); nothing was written. This is a \
      translator bug: please report the AIR input."

/-- Fail closed on a recursive declaration group above a bound (`EmitParts.groupLimits`): Lean
might exceed its default `maxHeartbeats` compiling its `mutual` block. -/
def EmitParts.checkGroupLimits (p : EmitParts) : Except String Unit := do
  if p.groupLimits.isEmpty then return
  let blocks := p.groupLimits.toList.map fun g =>
    let more := if g.functions.size > 8 then s!" and {g.functions.size - 8} more" else ""
    s!"the recursive functions {", ".intercalate (g.functions.extract 0 8).toList}{more} lower \
      to one `mutual` block of {g.members} definitions of total weight {g.weight}, above the \
      bound for one Lean command ({g.memberBound} definitions, weight {g.weightBound})"
  throw s!"RECURSIVE_GROUP_LIMIT: {"; ".intercalate blocks} (docs/generated-code.md#split-bodies, \
    --split-group-weight, --split-group-members); Lean may exceed its default maxHeartbeats \
    compiling it. Nothing was written."

/-- `emitWithNames`, failing closed (`EmitParts.checkGroupLimits`, `checkPlaceholders`). -/
def emitWithNamesChecked (funcs : Array Func) (ns : String) (prefix_ : String)
    (models : Array ModelBinding := #[])
    (spawnSemantics : SpawnSemantics := .available) (proofApi : Bool := false) :
    Except String (String × Array (String × String)) := do
  let p := emitParts funcs prefix_ models spawnSemantics proofApi
  p.checkGroupLimits
  let src := p.render ns
  checkPlaceholders src
  pure (src, p.declNames)

/-- `emitWithNames`'s Lean source only. -/
def emit (funcs : Array Func) (ns : String) (prefix_ : String)
    (models : Array ModelBinding := #[])
    (spawnSemantics : SpawnSemantics := .available) (proofApi : Bool := false) : String :=
  (emitWithNames funcs ns prefix_ models spawnSemantics proofApi).1

end Air2Lean
