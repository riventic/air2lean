import Std.Data.HashSet
import Air2Lean.Air.Identity
import Air2Lean.Air.Dialect

/-!
# Internal IR

The version-independent form of one function. `Normalize.lean` builds it from the raw JSON
of one Zig version; `Check.lean` and `Emit.lean` read only this. Do not add Zig-version
details here.
-/

namespace Air2Lean

/-- A type ID, the same as the index into the file's `types` table. -/
abbrev TyId := Nat

/-- An instruction ID: the instruction's position in the function, debug instructions last
(`Air2Lean/Air/Canon.lean`'s `renumber`), so the same code has the same IDs in every Zig version. -/
abbrev InstId := Nat

/-- How `std.Io` is translated (`--io-model`, `docs/interfaces.md` §`std.Io`). `std` (the
default): `Io`, `Io.Group` and `Io.Future(T)` are the model's handles (`Ty.io`, `Ty.ioGroup`,
`Ty.future`) and calls of `Io.*` select the built-in `StdModels` rows (premises STD-05, STD-08,
STD-09). `translated`: the three are ordinary structs (`Io` is `{userdata, vtable}`), no `Io.*`
row is active, std's `Io` functions are translated from their AIR, and a call through a field of
`Io.VTable` is an ordinary indirect call that only a slot with a contract may make
(`ioSlotContracts`). It is transitional: once every `Io.*` row is deleted, `translated` is the
only mode (engine ledger row `io-open-interface`). -/
inductive IoModel where
  | std
  | translated
  deriving BEq, DecidableEq, Repr, Inhabited

inductive Ty where
  | int (signed : Bool) (bits : Nat)
  /-- An IEEE-754 float type. `bits` is one of `16 32 64 80 128` (`Check.lean`). -/
  | float (bits : Nat)
  | bool
  | void
  | noreturn
  /-- `size`: `one`, `many`, `slice` or `c`. -/
  | ptr (size : String) (isConst : Bool) (child : TyId)
  /-- `[len]child`, or `[len:s]child` (`sentinel`): the value then has `len + 1` items, the
  sentinel last, as in the AIR (`aggregate_init`, `docs/air-json.md`'s `elems`). -/
  | array (len : Nat) (child : TyId) (sentinel : Bool)
  /-- `@Vector(len, child)`. Distinct from `array`: its ABI layout rounds the size up to a power
  of 2 (`Check.lean`'s `modelLayout`, `ZigLean/Vec.lean`'s `Zig.Enc` instance). -/
  | vector (len : Nat) (child : TyId)
  | optional (child : TyId)
  /-- `E!T`: `set` is the error set type, `payload` is `T`. -/
  | errorUnion (set payload : TyId)
  /-- An error set. `none` = `anyerror` (every error name, `docs/air-json.md`). -/
  | errorSet (names : Option (Array String))
  | struct (name : String) (layout : String) (fields : Array (String × TyId))
  /-- `tag` is the integer tag type; `fields` are the names with their tag values. A
  non-exhaustive enum (`_`) also has every other value of `tag`. -/
  | enum (name : String) (tag : TyId) (exhaustive : Bool) (fields : Array (String × Int))
  /-- `tag` is the tag enum of a tagged union, `none` for a bare, `extern` or `packed` union.
  `fields` are in tag order. -/
  | union (name : String) (layout : String) (tag : Option TyId) (fields : Array (String × TyId))
  | tuple (fields : Array TyId)
  /-- `std.Thread`: the model's `Zig.ThreadId` (`ZigLean/Mem/Thread.lean`). Its field (a
  platform-specific handle, e.g. `pthread_t`) is not translated. -/
  | thread
  /-- `std.Io` (0.16.0): the model's `Zig.Io` (`ZigLean/Conc/Call.lean`). Its fields
  (`userdata`, the `vtable`) are not translated. -/
  | io
  /-- `std.Io.Group` (0.16.0 on): the model's `Zig.IoGroup` (`ZigLean/Conc/Call.lean`). Its
  fields (`token`, the implementation's record, and `state`) are not translated: the model keeps
  the group's tasks outside the group, so the group's bytes are a model handle
  (`docs/architecture-audit/2026-11-26-std-model-handles.md`). Its only constant is
  `Io.Group.init`, a `Val.agg` without elements. -/
  | ioGroup
  /-- `std.Io.Future(T)` (0.16.0, 0.17.1): the model's `Zig.Future` (`ZigLean/Conc/Future.lean`) of the
  result type `result`. Its `any_future` field (`?*Io.AnyFuture`) is the model's runtime record,
  held in memory as a model handle. -/
  | future (result : TyId)
  /-- An opaque type: the primitive `anyopaque` (`Ty.anyopaque`) or a declared `opaque {}`
  (`name` is its qualified name) of any module: the program's, std's (`Io.AnyFuture`) or a C
  handle's (`c.FILE`, the pointee of `c.pthread_t`). It has no size, alignment or values: only a
  single-item pointer to it is a value (`Check.lean`'s `checkTy`), and nothing is loaded or
  stored through one. A hand-written std model that keeps its own record behind such a pointer
  (`Zig.Future`'s `any_future`, `Zig.ThreadId` for `pthread_t`) holds it as model handle bytes
  (`Byte.handle`), which no pointer decoder reads. -/
  | opaque (name : String)
  /-- `Zig.FExpr` of the float format of `bits` bits: what a value of a flagged float region holds.
  No AIR type: only `FastMath.lower` makes it, after the checks, and it has no layout. -/
  | floatExpr (bits : Nat)
  | other (name : String)
  deriving Repr, Inhabited, BEq

/-- The name of the primitive opaque type. A declared `opaque {}` has a qualified name
(`mod.Name`), never this one (`Json.lean`'s `parseTy`). -/
def Ty.anyopaqueName : String := "anyopaque"

/-- The primitive `anyopaque`. -/
def Ty.anyopaque : Ty := .opaque Ty.anyopaqueName

/-- Type `id` is an opaque type: only its single-item pointers are values. An unknown id is not. -/
def opaqueTy (types : Array Ty) (id : TyId) : Bool :=
  match types[id]? with
  | some (.opaque _) => true
  | _ => false

/-- `@fieldParentPtr` to a parent of type `ty` is unchecked illegal behaviour unless the field
pointer is that field of a parent (langref `@fieldParentPtr`, 0.14.1 to 0.17.1): the parents
with no defined layout, an `auto` struct, an `auto` union (bare or tagged) and a tuple.
`docs/illegal-behavior.md` row 40; `Zig.checkParent`. -/
def parentUnchecked : Ty → Bool
  | .struct _ layout _ | .union _ layout _ _ => layout == "auto"
  | .tuple _ => true
  | _ => false

/-- Float widths supported by parsing and the checked model. -/
def supportedFloatWidth (bits : Nat) : Bool :=
  bits == 16 || bits == 32 || bits == 64 || bits == 80 || bits == 128

private def integerDomain (signed : Bool) (bits : Nat) : Int → Bool :=
  if bits == 0 then fun v => v == 0 else
  let bound : Int := 2 ^ (if signed then bits - 1 else bits)
  if signed then fun v => decide (-bound ≤ v ∧ v < bound)
  else fun v => decide (0 ≤ v ∧ v < bound)

/-- Constants must fit the declared Zig integer width; validation never inserts a wrap. -/
def integerFits (signed : Bool) (bits : Nat) (v : Int) : Bool :=
  integerDomain signed bits v

/-- The types that `ty` names directly. -/
def childTys (ty : Ty) : Array TyId :=
  match ty with
  | .ptr _ _ c | .array _ c _ | .vector _ c | .optional c | .future c => #[c]
  | .errorUnion s p => #[s, p]
  | .struct _ _ fs => fs.map (·.2)
  | .enum _ t _ _ => #[t]
  | .union _ _ t fs => t.toArray ++ fs.map (·.2)
  | .tuple fs => fs
  | _ => #[]

/-- `ty` with every child type id replaced by `0`: what two types must share beyond their
children to be the same type. -/
def Ty.head : Ty → Ty
  | .ptr s c _ => .ptr s c 0
  | .array n _ s => .array n 0 s
  | .vector n _ => .vector n 0
  | .optional _ => .optional 0
  | .future _ => .future 0
  | .errorUnion _ _ => .errorUnion 0 0
  | .struct n s fs => .struct n s (fs.map fun (n, _) => (n, 0))
  | .enum n _ e fs => .enum n 0 e fs
  | .union n s tag fs => .union n s (tag.map fun _ => 0) (fs.map fun (n, _) => (n, 0))
  | .tuple fs => .tuple (fs.map fun _ => 0)
  | t => t

/-- `a` and `b` are the same type although the exporter gave it two ids (Zig 0.17.1 interns
`*align(8) T` and `*T` apart even where the alignments agree): equal heads and layouts and,
pairwise, the same children. Each pair is compared once and assumed equal from then on; any
mismatch makes the answer `false`, so `true` is a bisimulation of the two regular trees (linear
in the pairs, not in the paths). Unknown ids and an exhausted budget compare unequal. -/
def sameTyUpToIds {L : Type} [BEq L] (types : Array Ty) (layouts : Array L) (a b : TyId)
    (budget : Nat := 4096) : Bool := Id.run do
  let mut seen : Array (TyId × TyId) := #[]
  let mut todo : List (TyId × TyId) := [(a, b)]
  for _ in [:budget] do
    let (x, y) :: rest := todo | return true
    todo := rest
    if (x == y && x < types.size) || seen.contains (x, y) then continue
    seen := seen.push (x, y)
    let (some tx, some ty) := (types[x]?, types[y]?) | return false
    unless tx.head == ty.head && layouts[x]? == layouts[y]? &&
        (childTys tx).size == (childTys ty).size do return false
    todo := ((childTys tx).zip (childTys ty)).toList ++ todo
  return todo.isEmpty

/-- Validate immutable declared error names in linear expected time, without repeatedly
running quadratic list deduplication for each instruction that references a domain. -/
def validErrorDomainNames (names : Array String) : Bool := Id.run do
  if names.size > 65535 then return false
  let mut seen : Std.HashSet String := {}
  for name in names do
    if name.isEmpty || seen.contains name then return false
    seen := seen.insert name
  return true

/-- `id` holds a pointer, at any depth; unknown types and exhausted fuel count as pointers
(fail closed). -/
partial def tyHoldsPtr (types : Array Ty) (id : TyId) (fuel : Nat := 256) : Bool :=
  if fuel == 0 then true else
  match types[id]? with
  | some (.ptr ..) => true
  | some ty => (childTys ty).any fun c => tyHoldsPtr types c (fuel - 1)
  | none => true

/-- A type without values (`noreturn`). A union field of this type can never be active: it
adds no payload bytes, has no constructor in the translation, and every instruction or constant
that activates or reads it is rejected (`Check.lean`'s `uninhabitedUnionField?`). -/
def uninhabitedTy (types : Array Ty) (id : TyId) : Bool := types[id]? == some .noreturn

/-- The fields of a union that can be active (`uninhabitedTy`). -/
def inhabitedFields (types : Array Ty) (fields : Array (String × TyId)) : Array (String × TyId) :=
  fields.filter fun (_, t) => !uninhabitedTy types t

/-- Children traversed through values; a pointer ends a value-type path. -/
def valueChildTys (ty : Ty) : Array TyId :=
  match ty with
  | .ptr .. => #[]
  | _ => childTys ty

private inductive TypeVisit where
  | unseen | active | done (height : Nat)
  deriving Inhabited

/-- Reject cycles through values before width/layout traversal. Pointer edges break a
value cycle, so ordinary linked structures remain valid. All child IDs are range checked. -/
partial def validateTypeGraph (fnName : String) (types : Array Ty) : Except String Unit := do
  for t in types do
    if let .int _ bits := t then
      if bits > 65535 then throw s!"{fnName}: integer width {bits} exceeds Zig's 65535-bit limit"
    if let .float bits := t then
      unless supportedFloatWidth bits do
        throw s!"{fnName}: float type of {bits} bits is outside the subset (only 16, 32, 64, 80, 128)"
    for c in childTys t do
      unless c < types.size do throw s!"{fnName}: unknown type id {c}"
    let fields : Array String := match t with
      | .struct _ _ fs | .union _ _ _ fs => fs.map (fun (field : String × TyId) => field.1)
      | .enum _ _ _ fs => fs.map (fun (field : String × Int) => field.1)
      | _ => #[]
    let mut names : Std.HashSet String := {}
    for name in fields do
      if names.contains name then throw s!"{fnName}: duplicate type field name '{name}'"
      names := names.insert name
    match t with
    | .errorUnion set _ =>
      unless (match types[set]? with | some (.errorSet _) => true | _ => false) do
        throw s!"{fnName}: error union set type {set} is not an error set"
    | .enum name tag _ fs =>
      let some (.int signed bits) := types[tag]?
        | throw s!"{fnName}: enum '{name}' tag type {tag} is not an integer"
      if bits > 65535 then throw s!"{fnName}: enum '{name}' tag width exceeds 65535 bits"
      let fits := integerDomain signed bits
      let mut values : Std.HashSet Int := {}
      for (_, v) in fs do
        unless fits v do throw s!"{fnName}: enum '{name}' tag {v} does not fit its integer type"
        if values.contains v then throw s!"{fnName}: enum '{name}' has duplicate tag {v}"
        values := values.insert v
    | _ => pure ()
  let rec visit (id : TyId) (states : Array TypeVisit) (depth : Nat := 0) : Except String (Array TypeVisit) := do
    if depth ≥ 256 then throw s!"{fnName}: value type traversal exceeds 256 levels"
    match states[id]? with
    | some (.done _) => return states
    | some .active => throw s!"{fnName}: cyclic value type at type {id}"
    | none => throw s!"{fnName}: unknown type id {id}"
    | some .unseen =>
      let some t := types[id]? | throw s!"{fnName}: unknown type id {id}"
      let mut states := states.set! id .active
      let children := valueChildTys t
      for c in children do states ← visit c states (depth + 1)
      let height : Nat := 1 + children.foldl (fun n c => match states[c]? with
          | some (.done h) => max n h | _ => n) (0 : Nat)
      if height > 256 then throw s!"{fnName}: value type traversal exceeds 256 levels"
      pure (states.set! id (.done height))
  let mut states : Array TypeVisit := Array.replicate types.size .unseen
  for id in Array.range types.size do states ← visit id states

/-- A pointer cast preserves a value/place only when its child type is unchanged. Changing
the pointee reinterprets bytes, even when the cast is only read through. -/
def samePointee (types : Array Ty) (a b : TyId) : Bool :=
  match types[a]?, types[b]? with
  | some (.ptr _ _ ca), some (.ptr _ _ cb) => ca == cb
  | _, _ => false

/-- The sentinel `s` of an array `[N:s]T` (`sentinel_value`, `docs/air-json.md`), in the forms
the exporter writes, without a type: its type is the array's item type (`SentinelItem.toVal`). So
the layout facts hold no file-local type id, and `compatibleType` can compare them across files. -/
inductive SentinelItem where
  | int (v : Int)
  /-- A float's bit pattern. -/
  | float (bits : Nat)
  | bool (b : Bool)
  | enumTag (v : Int)
  | err (name : String)
  /-- `null` of an optional item. -/
  | null
  deriving Repr, Inhabited, BEq

/-- The memory facts of one type (`docs/air-json.md` schema 6), in a table parallel to the
types. `none` where the exporter did not know the layout. -/
structure Layout where
  size : Option Nat := none
  align : Option Nat := none
  /-- The byte offset of each struct or tuple field, in field order. Empty if unknown, and for
  a packed struct. -/
  offsets : Array Nat := #[]
  /-- A pointer type's `align(N)` (explicit, or the child's ABI alignment). -/
  ptrAlign : Option Nat := none
  /-- An array `[N:s]T`, or a pointer `[*:s]T` or `[:s]T`, with a sentinel. -/
  sentinel : Bool := false
  /-- Exact comptime sentinel for a byte pointer, explicitly exported as decimal text.
  Missing in older exports; allocSentinel must not guess zero. -/
  sentinelByte : Option Nat := none
  /-- The sentinel of an array `[N:s]T`: the item after the `N` items (`Json.lean`'s
  `parseSentinelValue`). Missing in older exports and for a pointer sentinel; an
  `aggregate_init` or `splat` of the array then has no meaning (`arraySentinel?`). -/
  sentinelValue : Option SentinelItem := none
  /-- A tuple or struct with comptime fields, which `ComptimeFields.erase` dropped. -/
  comptimeFields : Bool := false
  isVolatile : Bool := false
  allowzero : Bool := false
  /-- A bit-pointer (`&packed_struct.field`): its host integer's size in bytes; else 0. -/
  hostSize : Nat := 0
  /-- A bit-pointer: the first bit of its field in the host integer. -/
  bitOffset : Nat := 0
  /-- A pointer to one lane of a vector (`&v[i]`): the lane. Its `hostSize` is then the vector
  length, not a byte count, until `normalize` rewrites it (`packedLanes`). -/
  vectorIndex : Option Nat := none
  /-- A lane pointer whose lane is runtime-known (`vector_index: "runtime"`, 0.14.1/0.15.2). -/
  runtimeLane : Bool := false
  /-- The type entry has a `vector_index` field (`null` for a packed field pointer). An older
  export has none, so its bit-pointers may be lane pointers. -/
  vectorIndexExported : Bool := false
  /-- A vector type of an AIR file whose schema-12 profile names the LLVM backend
  (`stage2_llvm`): its lanes are bit-packed in memory (`ZigLean/Vec.lean`'s `Vec.packedEnc`).
  A lane pointer of such a file (x86_64 or aarch64 only) whose `hostSize`/`bitOffset`
  `normalize` rewrote to the bit-pointer into the vector's integer (`lanePtrLayout`).
  Set by `normalize`, never by the exporter; other backends lay out lanes differently. -/
  packedLanes : Bool := false
  /-- A vector type of an AIR file whose profile names the self-hosted x86_64 backend or the C
  backend (`Dialect.stridedVectorLanes`): its integer and float lanes sit at their ABI stride and
  it is padded to its alignment (`ZigLean/VecStride.lean`'s `Vec.stridedEnc` at
  `Zig.VecStride.align`), a `bool` vector is bit-packed (`x86BoolVecSize`) on the x86_64 backend
  and a byte a lane on the C backend (`arrayLanes`). A lane pointer `*align(a:0:n:i) T` of an
  x86_64-backend file (`Dialect.laneStridePtrs`) with an integer or float lane `T`
  (`Layout.laneStridePtr`): the vector's address, the lane's
  cell at byte `i * @sizeOf(T)` (`normalize` clears its `hostSize`, the exporter's lane count).
  Set by `normalize`, never by the exporter. -/
  stridedLanes : Bool := false
  /-- With `stridedLanes`: the vector is the array `[n]T` of the C backend
  (`Dialect.arrayVectorLanes`, `Zig.VecStride.array`): aligned as its lane, no padding, a `bool`
  lane in a byte of its own. Without it the self-hosted x86_64 backend's rule
  (`Zig.VecStride.x86`). Set by `normalize`, never by the exporter. -/
  arrayLanes : Bool := false
  /-- A vector type of a C-backend profile without the native evidence of `arrayLanes`
  (`Dialect.vectorLayoutUnprobed`: another target, version or build mode): `modelLayout`
  rejects it in memory. Set by `normalize`, never by the exporter. -/
  unprobedLanes : Bool := false
  /-- With `stridedLanes`: the profile CPU's features that set the vector's alignment
  (`Zig.X86VecCpu`'s `avx`, `boolAvx`, `avx512f`; `Dialect.x86VecAvx`, `x86VecBoolAvx`,
  `x86VecAvx512f`). Set by `normalize`, never by the exporter. -/
  x86Avx : Bool := false
  x86BoolAvx : Bool := false
  x86Avx512f : Bool := false
  /-- The profile's pointer size in bytes (`Zig.PtrWidth.bytes`): the model's size of a pointer,
  slice, `usize` and allocator in `modelLayout`. Set by `normalize` from the profile, never by the
  exporter, as `packedLanes`. -/
  ptrBytes : Nat := 8
  /-- The profile's cap on this type's natural alignment (`Dialect.intAlignCap`, `floatAlignCap`,
  `vecAlignCap`): an integer's,
  a packed type's backing integer's, a float's or a vector's; `none` where the target has none
  below the reference model's (`Zig.capAlign`, `ZigLean/Endian.lean`). The model's layout
  (`modelLayout`) and storage encoding (`emitStorageEnc`) take it. Set by `normalize` from the
  profile, never by the exporter, as `ptrBytes`. -/
  alignCap : Option Nat := none
  /-- An `f80`'s integer words in memory at a big-endian profile (`Dialect.f80Words`,
  `Zig.floatEncOf`'s `ws`); `[]` (one integer) elsewhere, where the words give the same bytes.
  Set by `normalize` from the profile, never by the exporter, as `alignCap`. -/
  floatWords : List Nat := []
  /-- Semantic attributes of the type entry that the translator does not model, with a value
  other than the one it accepts (`Air2Lean/Air/Schema.lean` `unmodeledAttrs`): a non-generic
  pointer address space, a comptime field. `Check.checkTy` rejects a used type with any. -/
  unmodeled : Array String := #[]
  deriving Repr, Inhabited, BEq

/-- Is the representation of the values of type `id` decided? Every type that a value of it holds
(`valueChildTys`: a pointer's pointee is not part of the value) exists, has a known size and
alignment and, for an error set, valid names. `noreturn` has no values and no layout. Each type is
visited once; an exhausted budget answers `false`. -/
def decidedValueTy (types : Array Ty) (layouts : Array Layout) (id : TyId)
    (budget : Nat := 4096) : Bool := Id.run do
  let mut seen : Std.HashSet TyId := {}
  let mut todo : List TyId := [id]
  for _ in [:budget] do
    let x :: rest := todo | return true
    todo := rest
    if seen.contains x || uninhabitedTy types x then continue
    seen := seen.insert x
    let (some ty, some l) := (types[x]?, layouts[x]?) | return false
    unless l.size.isSome && l.align.isSome do return false
    if let .errorSet (some names) := ty then
      unless validErrorDomainNames names do return false
    todo := (valueChildTys ty).toList ++ todo
  return todo.isEmpty

/-- Is every value of type `a` also, unchanged, a value of type `b`, both decided
(`decidedValueTy`, which `inMemoryCoercion?` checks once for the whole types)? This is Sema's
in-memory coercion (`coerceInMemoryAllowed`, one rule from 0.14.1 to 0.17.1), restricted to the
pairs that the model represents by one Lean value: an error set into a set with at least its
errors, a pointer into one with fewer rights (`*T` into `*const T`, a weaker alignment) to the same
pointee, and error unions, optionals, arrays and tuples of such pairs. Anything else, such as a
pointee that itself widens, answers `false`. -/
private partial def coercesInMemory (types : Array Ty) (layouts : Array Layout) (a b : TyId)
    (fuel : Nat := 256) : Bool :=
  if fuel == 0 then false
  else if sameTyUpToIds types layouts a b then true
  else
    let rest (x y : TyId) : Bool := coercesInMemory types layouts x y (fuel - 1)
    match layouts[a]?, layouts[b]? with
    | some la, some lb =>
      { la with ptrAlign := lb.ptrAlign } == lb &&
      match types[a]?, types[b]? with
      | some (.errorSet (some _)), some (.errorSet none) => true
      | some (.errorSet (some xs)), some (.errorSet (some ys)) => xs.all ys.contains
      | some (.errorUnion ea pa), some (.errorUnion eb pb) => rest ea eb && rest pa pb
      | some (.optional x), some (.optional y) => rest x y
      | some (.array n x false), some (.array m y false) => n == m && rest x y
      | some (.tuple xs), some (.tuple ys) =>
        xs.size == ys.size && (xs.zip ys).all fun (x, y) => rest x y
      | some (.ptr k ca x), some (.ptr k' cb y) =>
        k == k' && (cb || !ca) && sameTyUpToIds types layouts x y &&
          match la.ptrAlign, lb.ptrAlign with
          | some n, some m => m ≤ n
          | _, _ => false
      | _, _ => false
    | _, _ => false

/-- A cast from type `a` to type `b` whose result is its operand by `coercesInMemory`: between two
error unions, optionals, arrays or tuples (Zig up to 0.16.0 writes it as `bitcast`, 0.17.1 as
`error_cast` or through memory). Casts of pointers, optional pointers and error sets have rules of
their own. A type whose representation is not decided (`decidedValueTy`) has no such cast, also not
to the same type under another id. -/
def inMemoryCoercion? (types : Array Ty) (layouts : Array Layout) (a b : TyId) : Bool :=
  let aggregate := match types[a]? with
    | some (.errorUnion ..) | some (.array ..) | some (.tuple _) => true
    | some (.optional c) => !(types[c]? matches some (.ptr ..))
    | _ => false
  a != b && aggregate && decidedValueTy types layouts a && decidedValueTy types layouts b &&
    coercesInMemory types layouts a b

/-- The profile's pointer size in bytes, as `normalize` set it in every layout (8 when there is
no type). -/
def ptrBytesOf (layouts : Array Layout) : Nat := (layouts[0]?.map (·.ptrBytes)).getD 8

/-- A lane pointer (`*align(a:0:n:i) T`, `&v[i]`). The checker rejects it unless it is a
`laneBitPtr` or a `laneStridePtr`. -/
def Layout.isLanePtr (l : Layout) : Bool :=
  l.vectorIndex.isSome || l.runtimeLane

/-- A lane pointer that `normalize` made a bit-pointer into the vector's integer
(`Zig.loadLane`/`Zig.storeLane`). -/
def Layout.laneBitPtr (l : Layout) : Bool :=
  l.vectorIndex.isSome && l.packedLanes

/-- The pointer type `ty` is a `Layout.laneBitPtr` (false without a layout). -/
def laneBitPtrTy (layouts : Array Layout) (ty : TyId) : Bool :=
  (layouts[ty]?.map (·.laneBitPtr)).getD false

/-- A lane pointer into an element-stride vector (`Layout.stridedLanes`): the vector's address;
an access reads or writes the lane `T` at byte `vectorIndex * @sizeOf(T)`. -/
def Layout.laneStridePtr (l : Layout) : Bool :=
  l.vectorIndex.isSome && l.stridedLanes

/-- A lane pointer type whose lane is the vector's address plus the lane's place (a
`laneBitPtr` or a `laneStridePtr`): `&v[i]` is the vector pointer itself. -/
def lanePtrTy (layouts : Array Layout) (ty : TyId) : Bool :=
  layouts[ty]?.any fun l => l.laneBitPtr || l.laneStridePtr

/-- The bit width of a lane that a lane pointer may address: an integer's or a float's bits (a
float lane is its bits, `Zig.Packed (Float fmt)`), 1 for `bool`. -/
def laneBits? : Ty → Option Nat
  | .int _ bits => some bits
  | .float bits => some bits
  | .bool => some 1
  | _ => none

/-- A bit-pointer whose export has no `vector_index`. It can be a packed field pointer or a lane
pointer. -/
def Layout.unverifiedBitPtr (l : Layout) : Bool :=
  l.hostSize != 0 && !l.vectorIndexExported

/-- Both legacy exports may omit the byte value, preserving the presence-only
comparison. Explicit values must agree; known and missing metadata cannot establish
the same sentinel contract. Callers separately compare presence and the child type. -/
def Layout.sameKnownSentinel (a b : Layout) : Bool :=
  a.sentinelByte == b.sentinelByte

/-- A bit-pointer's bit offset in its host integer; 0 for every other pointer. -/
def Layout.bitPtrOffset (l : Layout) : Nat := if l.hostSize != 0 then l.bitOffset else 0

/-- C and allowzero pointers can carry address zero as a value. -/
def nullablePtrTy (types : Array Ty) (layouts : Array Layout) (id : TyId) : Bool :=
  match types[id]? with
  | some (.ptr size _ _) => size == "c" || (layouts[id]?.map (·.allowzero)).getD false
  | _ => false

/-- A C pointer (`[*c]T`). Its item offsets are signed (`Zig.Ptr.elemSigned`). -/
def cPtrTy (types : Array Ty) (id : TyId) : Bool :=
  match types[id]? with
  | some (.ptr size _ _) => size == "c"
  | _ => false

/-- The item offset that the constant `usize` index `k` of a pointer of type `base` stands for:
its two's complement value for a C pointer, `k` for every other pointer. -/
def constItemOffset (types : Array Ty) (layouts : Array Layout) (base : TyId) (k : Int) : Int :=
  let bits := 8 * ptrBytesOf layouts
  if cPtrTy types base && 2 ^ (bits - 1) ≤ k then k - 2 ^ bits else k

/-- An optional of a C/allowzero pointer (`?*allowzero T`, `?[*c]T`): a flag after the payload,
since the payload's address zero is a value. -/
def optNullablePtrTy (types : Array Ty) (layouts : Array Layout) (id : TyId) : Bool :=
  match types[id]? with
  | some (.optional c) => nullablePtrTy types layouts c
  | _ => false

/-- An ordinary optional single/many pointer (`?*T`, `?[*]T`), `Option Zig.Ptr` in the model:
the type a C/allowzero pointer converts to and from with explicit null mapping. -/
def optScalarPtr (types : Array Ty) : Ty → Bool
  | .optional c => match types[c]? with | some (.ptr size ..) => size != "slice" | _ => false
  | _ => false

/-- The bits of `t`'s float, or of its float lanes. -/
def floatLaneBits (types : Array Ty) (t : TyId) : Option Nat :=
  match types[t]? with
  | some (.float b) => some b
  | some (.vector _ c) => match types[c]? with
    | some (.float b) => some b
    | _ => none
  | _ => none

/-- `t` is a float or a vector of float lanes. -/
def floatLanes (types : Array Ty) (t : TyId) : Bool := (floatLaneBits types t).isSome

/-- A pointer type whose exported `volatile` flag is set. -/
def volatilePtrTy (types : Array Ty) (layouts : Array Layout) (id : TyId) : Bool :=
  match types[id]? with
  | some (.ptr ..) => (layouts[id]?.map (·.isVolatile)).getD false
  | _ => false

/-- Some type reachable from `root` (fields, payloads, pointees) is a volatile pointer.
Cycles are visited once; unknown type ids are conservatively volatile. -/
def containsVolatilePtr (types : Array Ty) (layouts : Array Layout) (root : TyId) : Bool := Id.run do
  let mut pending := #[root]
  let mut seen : Std.HashSet TyId := {}
  while !pending.isEmpty do
    let id := pending.back!
    pending := pending.pop
    if seen.contains id then continue
    seen := seen.insert id
    let some ty := types[id]? | return true
    if volatilePtrTy types layouts id then return true
    pending := pending ++ childTys ty
  return false

inductive Val where
  | inst (id : InstId)
  /-- An integer constant. `ty` is an `int` type, or a packed struct (its backing integer). -/
  | int (ty : TyId) (v : Int)
  /-- A float constant: the raw bit pattern (`docs/air-json.md`'s `fbits`). `ty` is a `float`
  type. -/
  | float (ty : TyId) (bits : Nat)
  | bool (b : Bool)
  /-- `{}`, the only value of `void`. -/
  | void
  | undef (ty : TyId)
  /-- `spawnFn`: for a generic instantiation of `std.Thread.spawn`, the fqn of the function
  passed as its comptime `function` argument (the exporter's `comptime_fn`,
  `docs/std-models.md` §Thread model). `none` for any other function value. -/
  | func (name : String) (noreturn : Bool) (spawnFn : Option String := none)
  /-- A `null` constant of an optional type. `ty` is the `optional` type. -/
  | optNull (ty : TyId)
  /-- An optional constant holding a payload (`docs/air-json.md`'s `Ref` reuses the plain `val`
  string, disambiguated by `ty`: the exporter's `fmtValue` prints a non-null optional as just its
  payload's own text). `ty` is the `optional` type; `v` is the payload, recursively. -/
  | optSome (ty : TyId) (v : Val)
  /-- An error value: `error.Name`. `ty`'s `k` is `error_set` (`docs/air-json.md`). -/
  | err (ty : TyId) (name : String)
  /-- An error-union constant in the error state (schema 2). `ty`'s `k` is `error_union`. -/
  | errUnionErr (ty : TyId) (name : String)
  /-- An error-union constant in the payload state (schema 2). `ty`'s `k` is `error_union`. -/
  | errUnionOk (ty : TyId) (payload : Val)
  /-- An enum constant: its tag value. `ty`'s `k` is `enum`. -/
  | enumTag (ty : TyId) (v : Int)
  /-- A union constant: the active field's index and its payload. `ty`'s `k` is `union`. -/
  | unionVal (ty : TyId) (field : Nat) (payload : Val)
  /-- An array, struct or tuple constant: its items or fields. An array with a sentinel has the
  sentinel as the last item. For `Ty.ioGroup` it has no elements and is `Io.Group.init`, the
  type's only constant (`Json.lean`'s `parseVal` admits no other). -/
  | agg (ty : TyId) (elems : Array Val)
  /-- A pointer constant: byte `off` of the global with index `global` in `Func.globals`. -/
  | ptrConst (ty : TyId) (global : Nat) (off : Nat)
  /-- Address zero of a C/allowzero pointer. No global or allocation is attached. -/
  | ptrNull (ty : TyId)
  /-- A pointer constant without a global (`@ptrFromInt`, a comptime-only value): `kind` names
  its base. `Check.lean` rejects it. -/
  | ptrOther (ty : TyId) (kind : String)
  /-- A comptime integer pointer constant (`@ptrFromInt(addr)`, the exporter's `{"unsupported":
  "int", "off": addr}`): a pointer without a block at address `addr` (`⟨none, addr⟩`), so every
  access through it throws `.illegal`. The zero-length allocation sentinel of
  `mem.Allocator.allocBytesWithAlignment` is one. `Check.lean`'s `admitIntPtr` says which types
  and addresses are admitted; any other is rejected as a `ptrOther`. -/
  | ptrInt (ty : TyId) (addr : Nat)
  /-- A slice constant. -/
  | sliceConst (ty : TyId) (ptr : Val) (len : Val)
  deriving Repr, Inhabited, BEq

/-- The type of a constant; `none` for an instruction, `func` and the constants without a type
field. -/
def Val.constTy? (v : Val) : Option TyId :=
  match v with
  | .int t _ | .float t _ | .undef t | .optNull t | .optSome t _ | .err t _ | .errUnionErr t _
  | .errUnionOk t _ | .enumTag t _ | .unionVal t .. | .agg t _ | .ptrConst t .. | .ptrNull t | .ptrOther t _ | .ptrInt t _
  | .sliceConst t .. => some t
  | _ => none

/-- The constant of type `item` (the array's item type) that the sentinel stands for. -/
def SentinelItem.toVal (item : TyId) : SentinelItem → Val
  | .int v => .int item v
  | .float bits => .float item bits
  | .bool b => .bool b
  | .enumTag v => .enumTag item v
  | .err name => .err item name
  | .null => .optNull item

/-- A constant as a sentinel, if it has one of the sentinel forms. -/
def SentinelItem.ofVal? : Val → Option SentinelItem
  | .int _ v => some (.int v)
  | .float _ bits => some (.float bits)
  | .bool b => some (.bool b)
  | .enumTag _ v => some (.enumTag v)
  | .err _ name => some (.err name)
  | .optNull _ => some .null
  | _ => none

/-- An array type with a sentinel (`[N:s]T`): `some (some s)` with its exported value
(`Layout.sentinelValue`, as a constant of the item type), `some none` without one; `none` for
every other type. A value of the array has `N + 1` items, `s` last, while its `aggregate_init`
(or `splat`) passes only the `N` items (`Air.zig`). -/
def arraySentinel? (types : Array Ty) (layouts : Array Layout) (ty : TyId) : Option (Option Val) :=
  match types[ty]? with
  | some (.array _ item true) => some ((layouts[ty]?).bind (·.sentinelValue) |>.map (·.toVal item))
  | _ => none

/-- The generic members of `debug.FullPanic(defaultPanic)`: those with an `anytype` parameter in
`lib/std/debug.zig`, the same in every supported Zig version. -/
def genericPanics : List String :=
  ["debug.FullPanic((function 'defaultPanic')).inactiveUnionField",
   "debug.FullPanic((function 'defaultPanic')).sentinelMismatch"]

/-- The panic handler that the callee `name` is: the generic member of an instance
(`…sentinelMismatch__anon_<n>`), otherwise `name` itself. The translator (`panicMember?`) and the
interpreter (`Sem.panicOf?`) both read a callee through it. Its result is a literal, so that a proof can
evaluate a table of handlers at it. -/
def panicHandler (name : String) : String :=
  (genericPanics.find? (Identity.isInstanceOf · name)).getD name

/-- The member name of a default panic-handler callee, e.g. `exactDivisionRemainder` for
`debug.FullPanic((function 'defaultPanic')).exactDivisionRemainder`, without the instance suffix of a
generic member (`panicHandler`). `none` for any other callee. -/
def panicMember? (calleeName : String) : Option String :=
  let base := panicHandler calleeName
  let handler := "debug.FullPanic((function 'defaultPanic'))."
  if base.startsWith handler then some (base.drop handler.length).toString else none

/-- The `Zig.Error` constructor for a noreturn panic-handler callee, e.g.
`debug.FullPanic((function 'defaultPanic')).outOfBounds`, by its member name (`panicMember?`;
docs/generated-code.md §Panics). The same table as the differential's
`scripts/panic-policy.tsv` (`call` is the member that `@panic` calls; the harness reports it
as `panic`). `none`: a callee outside the table, which `Check.lean` rejects. -/
def panicErrorFor? (calleeName : String) : Option String :=
  if calleeName == "debug.defaultPanic" then some ".panic" else
  match panicMember? calleeName with
  | some "integerOverflow" | some "integerOutOfBounds" | some "integerPartOutOfBounds"
  | some "shlOverflow" | some "shrOverflow" | some "shiftRhsTooBig"
  -- Zig 0.14's `@intCast` checks (one `integerOutOfBounds` from 0.15).
  | some "castTruncatedData" | some "negativeToUnsigned" => some ".overflow"
  | some "outOfBounds" => some ".outOfBounds"
  | some "divideByZero" => some ".divByZero"
  | some "reachedUnreachable" => some ".unreachable"
  | some "exactDivisionRemainder" | some "unwrapNull" | some "unwrapError"
  | some "forLenMismatch" | some "invalidEnumValue" | some "inactiveUnionField"
  | some "corruptSwitch" | some "call" | some "sentinelMismatch" | some "copyLenMismatch"
  | some "memcpyLenMismatch"
  | some "memcpyAlias" | some "castToNull" | some "incorrectAlignment" | some "sliceCastLenRemainder"
  | some "unexpectedErrorCode" | some "loadUninstantiableType" | some "invalidErrorCode" => some ".panic"
  | some "startGreaterThanEnd" => some ".outOfBounds"
  | _ => none

/-- `std.builtin.ReduceOp`: `@reduce`'s operator. -/
inductive ReduceOp where
  | and | or | xor | min | max | add | mul
  deriving Repr, Inhabited, BEq

/-- One lane of a `@shuffle`'s mask: an index into the first (only, for a single-source shuffle)
source (`a`), an index into the second source (`b`; two-source shuffle only), an undefined lane,
or a comptime-known value (single-source shuffle only). Unifies 0.14.1's one `shuffle` tag (mask
always `a`/`b`/`undef`) with 0.15.2+'s `shuffle_one` (mask `a`/`value`) and `shuffle_two` (mask
`a`/`b`/`undef`) (`docs/air-json.md`). -/
inductive ShuffleLane where
  | a (idx : Nat)
  | b (idx : Nat)
  | undef
  | value (v : Val)
  deriving Repr, Inhabited, BEq

/-- One `outputs`/`inputs` entry of an `Op.asm` (`docs/air-json.md`). `ref` is `none` only for
an output that is the asm expression's own result (`=r` with no operand). -/
structure AsmOperand where
  constraint : String
  name : String
  ref : Option Val
  deriving Repr, Inhabited, BEq

/-- Integer overflow behaviour of `+`, `-`, `*`. -/
inductive Mode where
  /-- `add_safe`: the op carries Sema's overflow check (`integerOverflow`), overflow ⇒
  `throw .overflow`. -/
  | checked
  /-- `add`: no check in or before the op (runtime safety off, or Sema proved no overflow), so
  overflow is unchecked illegal behaviour, `throw .illegal` (`docs/illegal-behavior.md` row 7). -/
  | unchecked
  | wrap     -- `+%`
  | sat      -- `+|`
  deriving Repr, Inhabited, BEq

inductive ArithOp where
  | add | sub | mul
  deriving Repr, Inhabited, BEq

/-- `divCeil` is `@divCeil` (Zig 0.17.1's `div_ceil`). -/
inductive DivOp where
  | divTrunc | divFloor | divExact | rem | mod | divCeil
  deriving Repr, Inhabited, BEq

inductive BitOp where
  | and | or | xor
  deriving Repr, Inhabited, BEq

/-- Counts bits in the operand representation, including for signed integers. -/
inductive BitCountOp where
  | clz | ctz | popcount
  deriving Repr, Inhabited, BEq

/-- Permutes each integer representation; preserves signedness, width and vector lanes. -/
inductive BitPermuteOp where
  | byteSwap | bitReverse
  deriving Repr, Inhabited, BEq

inductive ShiftOp where
  | shl | shlExact | shlSat | shr | shrExact
  deriving Repr, Inhabited, BEq

inductive CmpOp where
  | lt | le | eq | ne | ge | gt
  deriving Repr, Inhabited, BEq

/-- `floor`, `ceil`, `trunc_float`, `round` (float-only; `trunc` is bit truncation, unrelated). -/
inductive FloatRoundOp where
  | floor | ceil | trunc | round
  deriving Repr, Inhabited, BEq

/-- The libm-backed transcendentals (`docs/floats.md`). -/
inductive LibmOp where
  | sin | cos | tan | exp | exp2 | log | log2 | log10
  deriving Repr, Inhabited, BEq

/-- A flagged float operation (`@setFloatMode(.optimized)`, an `*_optimized` tag) on two operands: the
operation of the strict twin (`FastBin.strict`). -/
inductive FastBin where
  | arith (op : ArithOp)
  /-- `div_float_optimized`. -/
  | quot
  | div (op : DivOp)
  | cmp (op : CmpOp)
  deriving Repr, Inhabited, BEq

/-- A flagged float operation on one operand, and the two conversions that `FastMath.lower` inserts
at the border of a region. -/
inductive FastUn where
  | neg
  | reduce (op : ReduceOp)
  /-- `int_from_float_optimized` / `int_from_float_optimized_safe`. -/
  | toInt (safe : Bool)
  /-- A float enters a region: the expression of the float alone. No AIR tag decodes to it. -/
  | leaf
  /-- A use of a region's value outside the region: some permitted float. No AIR tag decodes to it. -/
  | observe
  deriving Repr, Inhabited, BEq

/-- `std.builtin.AtomicOrder`. Within one thread every atomic op is sequentially consistent
(`docs/generated-code.md` §Atomics and threads): the translator reads the ordering and
otherwise ignores it. -/
inductive AtomicOrder where
  | unordered | monotonic | acquire | release | acqRel | seqCst
  deriving Repr, Inhabited, BEq

/-- `std.builtin.AtomicRmwOp`. -/
inductive RmwOp where
  | xchg | add | sub | and | nand | or | xor | max | min
  deriving Repr, Inhabited, BEq

mutual

inductive Op where
  | arg (index : Nat)
  | arith (op : ArithOp) (mode : Mode) (a b : Val)
  | div (op : DivOp) (a b : Val)
  /-- `div_float`: float-only division, always exact rounding (no overflow check). -/
  | divFloat (a b : Val)
  | minMax (isMax : Bool) (a b : Val)
  | withOverflow (op : ArithOp) (a b : Val)
  | shlWithOverflow (a b : Val)
  | countBits (op : BitCountOp) (a : Val)
  | permuteBits (op : BitPermuteOp) (a : Val)
  /-- `splat`: a vector with every lane equal to the scalar `a`. Zig 0.17.0 also splats to an
  array; `Check.lean` rejects that. -/
  | splat (a : Val)
  /-- `select`: a vector built lane-wise from `a` (where the bool-vector `pred`'s lane is true)
  or `b` (false). -/
  | select (pred a b : Val)
  /-- `@reduce`: fold the vector `a` with `op`. -/
  | reduce (op : ReduceOp) (a : Val)
  /-- `@shuffle`: a vector built lane-wise from `mask` reading `a` and, for a two-source shuffle,
  `b` (`none` for a single-source shuffle). -/
  | shuffle (a : Val) (b : Option Val) (mask : Array ShuffleLane)
  /-- `array_to_vector` (Zig 0.17.1's coercion `[n]T` → `@Vector(n, T)`, any lane type): lane `i`
  is item `i`; a sentinel of the array is not a lane. -/
  | arrayToVector (a : Val)
  | bit (op : BitOp) (a b : Val)
  /-- `not` on an integer (bitwise) or a `bool` (logical); `Emit` looks at the type. -/
  | not (a : Val)
  | neg (a : Val)
  /-- `@abs`: of a float, the float; of an integer, the unsigned integer of its width
  (`Check.lean` `checkOperandTypes`). -/
  | abs (a : Val)
  | shift (op : ShiftOp) (a b : Val)
  | cmp (op : CmpOp) (a b : Val)
  | boolAnd (a b : Val)
  | boolOr (a b : Val)
  /-- `@intCast`, `@enumFromInt`: `intcast` (`safe = false`, a value out of range is illegal
  behaviour, `.illegal`) / `intcast_safe` (`safe = true`, the op checks it: `integerOutOfBounds`,
  `invalidEnumValue`). The target type is the instruction's result type. -/
  | intCast (safe : Bool) (a : Val)
  /-- `@truncate`. -/
  | trunc (a : Val)
  /-- Same bits, other type with the same representation (for example `usize` → `u64`); also
  int ↔ float bit reinterpretation (`Emit` looks at the types on each side). `safe`: 0.17.1's
  `bit_cast_safe`, which checks an exhaustive-enum result's tag in the op (`invalidEnumValue`),
  and the cast of Zig 0.14.1's expanded checked `@enumFromInt` (`checkExpandedEnumCasts`);
  without it an unnamed tag is illegal behaviour (`.illegal`). -/
  | bitcast (safe : Bool) (a : Val)
  | floatRound (op : FloatRoundOp) (a : Val)
  | sqrt (a : Val)
  | libm (op : LibmOp) (a : Val)
  /-- `mul_add`: `a * b + c`. `raw.args` order is `[lhs, rhs, addend]`. -/
  | mulAdd (a b c : Val)
  /-- `fptrunc`/`fpext`: float ↔ float. The target format is the instruction's result type. -/
  | floatConv (a : Val)
  /-- `float_from_int`. The source int's signedness matters (`Emit`); the target format is the
  instruction's result type. -/
  | floatFromInt (a : Val)
  /-- `int_from_float` (`safe = false`) / `int_from_float_safe` (`safe = true`). The target int's
  signedness and width are the instruction's result type. -/
  | intFromFloat (safe : Bool) (a : Val)
  /-- A flagged float operation (`FastBin`, `FastUn`). `Normalize` decodes one on integers as its strict
  twin, and `FastMath.lower` gives the operands of the others the type `Ty.floatExpr`. -/
  | fastBin (op : FastBin) (a b : Val)
  | fastUn (op : FastUn) (a : Val)
  /-- `is_null`: true iff the optional `a` is `null`. -/
  | isNull (a : Val)
  /-- `is_non_null`: true iff the optional `a` holds a value. -/
  | isNonNull (a : Val)
  /-- Unwrap an optional's payload. Null is illegal behaviour: Sema's `is_non_null` check before
  it is ordinary AIR, and `Zig.optPayload` (`ZigLean/Basic.lean`) checks it itself (`.illegal`). -/
  | optPayload (a : Val)
  /-- Wrap a value into `some`. -/
  | wrapOptional (a : Val)
  /-- `is_null_ptr` (`isNull = true`) / `is_non_null_ptr`: is the optional at the pointer `p`
  `null` / not `null`? -/
  | isNullPtr (isNull : Bool) (p : Val)
  /-- `optional_payload_ptr` / `optional_payload_ptr_set` (`set = true`: the optional at `p`
  becomes non-null): the pointer to the payload of the optional at `p`. -/
  | optPayloadPtr (set : Bool) (p : Val)
  /-- `is_err_ptr` (`isErr = true`) / `is_non_err_ptr`: does the error union at `p` hold an
  error? -/
  | isErrPtr (isErr : Bool) (p : Val)
  /-- `unwrap_errunion_payload_ptr` / `errunion_payload_ptr_set` (`set = true`: the error union
  at `p` gets no error): the pointer to the payload of the error union at `p`. -/
  | errPayloadPtr (set : Bool) (p : Val)
  /-- `unwrap_errunion_err_ptr`: the error of the error union at `p`. -/
  | errCodePtr (p : Val)
  /-- `is_err`: does an error union hold an error? -/
  | isErr (a : Val)
  /-- `is_non_err`. -/
  | isNonErr (a : Val)
  /-- `unwrap_errunion_payload`. Sema always checks the union first (`is_err`/`is_non_err` or a
  `try`), so the error case is statically impossible here. -/
  | errPayload (a : Val)
  /-- `unwrap_errunion_err`. Sema always checks the union first, so the ok case is statically
  impossible here. -/
  | errCode (a : Val)
  /-- `wrap_errunion_payload`: build an error union in the ok state. -/
  | wrapErrPayload (a : Val)
  /-- `wrap_errunion_err`: build an error union in the error state. -/
  | wrapErr (a : Val)
  /-- `is_named_enum_value`: does the enum value `a` have a name? -/
  | isNamedEnum (a : Val)
  /-- `get_union_tag`: the tag of the tagged union `a`. -/
  | unionTag (a : Val)
  /-- `union_init`: a union with field `index` active, holding `a`. -/
  | unionInit (index : Nat) (a : Val)
  /-- A local: `alloc`, or `ret_ptr` (the place the result is built in). -/
  | alloc
  /-- `runtime_nav_ptr`: the address of global `global` (an index into `Func.globals`) at run
  time. `Check.lean` admits only a `threadlocal` global: the current thread's instance
  (`Zig.tlsPtr`, `docs/generated-code.md` §Thread-local storage). -/
  | runtimeNavPtr (global : Nat)
  /-- `struct_field_ptr*`: the pointer to field `index` of the struct or union at `base`. -/
  | fieldPtr (base : Val) (index : Nat)
  /-- `field_parent_ptr` (`@fieldParentPtr`): the pointer to the struct that has `fieldPtr` at
  field `index` (`fieldPtr` minus that field's byte offset). -/
  | fieldParentPtr (fieldPtr : Val) (index : Nat)
  /-- `set_union_tag`: make `tag`'s field active in the union at `ptr` (its payload undefined). -/
  | setUnionTag (ptr : Val) (tag : Val)
  /-- `ret_load`: return the value at `ptr` (the `ret_ptr` local). -/
  | retLoad (ptr : Val)
  | load (ptr : Val)
  | store (ptr : Val) (v : Val)
  | atomicLoad (ptr : Val) (order : AtomicOrder)
  | atomicStore (ptr v : Val) (order : AtomicOrder)
  | atomicRmw (op : RmwOp) (order : AtomicOrder) (ptr v : Val)
  /-- `cmpxchg_weak` (`weak = true`) permits spurious read-only failure;
  `cmpxchg_strong` succeeds whenever the selected value matches. -/
  | cmpxchg (weak : Bool) (ptr expected new : Val) (succ fail : AtomicOrder)
  | sliceLen (s : Val)
  | sliceElemVal (s : Val) (i : Val)
  /-- `ptr_add` (`sub = false`) / `ptr_sub`: the pointer `n` items after / before `p`. -/
  | ptrAdd (sub : Bool) (p n : Val)
  /-- `ptr_elem_ptr`, `slice_elem_ptr`: the pointer to item `i` of the many-pointer, array pointer
  or slice `p`. -/
  | elemPtr (p i : Val)
  /-- `ptr_elem_val`: item `i` of the many-pointer or array pointer `p`. -/
  | ptrElemVal (p i : Val)
  /-- `array_elem_val`: item `i` of the array value `a`. -/
  | arrayElemVal (a i : Val)
  /-- `slice`: the slice with item pointer `p` and length `len`. -/
  | slice (p len : Val)
  /-- `slice_ptr`: the item pointer of the slice `s`. -/
  | slicePtr (s : Val)
  /-- `array_to_slice`: the slice of all items of the array that `p` points to. -/
  | arrayToSlice (p : Val)
  /-- `ptr_slice_len_ptr` (`len = true`) / `ptr_slice_ptr_ptr`: the pointer to the length / item
  pointer of the slice at `p`. -/
  | sliceFieldPtr (len : Bool) (p : Val)
  /-- `memset`, `memset_safe`: each item of the slice or array pointer `dst` becomes `v`. -/
  | memset (dst v : Val)
  /-- `memcpy` (`move = false`), `memmove` (`move = true`): copy the items of `src` to the slice
  or array pointer `dst`. Only `memmove` allows the two ranges to overlap. -/
  | memcpy (move : Bool) (dst src : Val)
  /-- `tag_name`: the name of the enum value `a`, a `[:0]const u8`. -/
  | tagName (a : Val)
  /-- `error_name`: the name of the error `a`, a `[:0]const u8`. -/
  | errorName (a : Val)
  /-- `cmp_lt_errors_len` (`cmp_lte_errors_len` from 0.16.0), the check before `@errorFromInt`:
  the code `a` is at most the compilation's error count (both tags compare `<=`, L10). Needs
  the compilation's numbering (`Func.errorTable`). -/
  | errorsLenLe (a : Val)
  /-- `vector_store_elem` (Zig 0.14.1/0.15.2): `v[idx] = val` through the vector pointer `vptr`
  with a runtime lane index (L09; `Zig.storeLaneAt`). -/
  | vectorStoreElem (vptr idx val : Val)
  | structFieldVal (s : Val) (index : Nat)
  | aggregateInit (elems : Array Val)
  | call (callee : Val) (args : Array Val)
  | block (body : Array Inst)
  | loop (body : Array Inst)
  | br (target : InstId) (v : Val)
  | «repeat» (target : InstId)
  | condBr (c : Val) (thenBody elseBody : Array Inst)
  | switchBr (v : Val) (cases : Array SwitchCase) (elseBody : Array Inst)
  /-- A switch with a selector replaced by dispatches from its descendant bodies. -/
  | loopSwitchBr (initial : Val) (cases : Array SwitchCase) (elseBody : Array Inst)
  /-- Jump to an enclosing loop-switch, replacing its selector, preserving other state. -/
  | switchDispatch (target : InstId) (selector : Val)
  /-- `try`/`try_cold`: `v` is an error union; `errBody` runs when it holds an error (it ends in
  an exit, like a `cond_br` branch). Otherwise the `try` instruction's value is the payload. -/
  | «try» (v : Val) (errBody : Array Inst)
  /-- Pointer-form `try`: test the addressed error tag, run `errBody` on error, otherwise
  return the payload's address in the same allocation without reading or copying it. -/
  | tryPtr (p : Val) (errBody : Array Inst)
  | ret (v : Val)
  | unreach
  | trap
  /-- `dbg_stmt`: source line. No effect. -/
  | line (n : Nat)
  /-- `dbg_var_*`, `dbg_empty_stmt`: no effect. `name` is kept for readable output. -/
  | dbg (name : Option String) (v : Option Val)
  /-- `assembly`: inline asm (M21, A01). Translated as a call to an `opaque`
  Lean function keyed by a hash of `source` and the operand constraints
  (`docs/generated-code.md` §asm); a proof knows nothing about it beyond what the caller
  states. `Check.lean` accepts the constraints of `Air2Lean/AsmContract.lean` (register operands,
  and A01's read-write/memory lvalue outputs under the effect contract), a `"memory"` clobber only
  for a reviewed registry block, and at most one result output (an `=r`/`={reg}` output with no
  `ref`). -/
  | asm (source : String) (isVolatile : Bool) (clobbers : Array String)
      (outputs inputs : Array AsmOperand)
  /-- `ret_addr` (`@returnAddress()`): the next value of the explicit return-address oracle
  (`Zig.returnAddress`, `ZigLean/Mem/Basic.lean`), an arbitrary `usize` per query. -/
  | retAddr

structure SwitchCase where
  items : Array Val
  ranges : Array (Val × Val)
  body : Array Inst

structure Inst where
  id : InstId
  ty : TyId
  op : Op

end

/-- The strict operation with the operands of a flagged one. It has other results: only its typing
and the analyses that both share read it. -/
def FastBin.strict (op : FastBin) (a b : Val) : Op :=
  match op with
  | .arith op => .arith op .unchecked a b
  | .quot => .divFloat a b
  | .div op => .div op a b
  | .cmp op => .cmp op a b

/-- `FastBin.strict` for one operand; `none` for the conversions, which no AIR has. -/
def FastUn.strict? (op : FastUn) (a : Val) : Option Op :=
  match op with
  | .neg => some (.neg a)
  | .reduce op => some (.reduce op a)
  | .toInt safe => some (.intFromFloat safe a)
  | .leaf | .observe => none

/-- The strict twin of a flagged operation; any other operation is its own. -/
def Op.strictTwin (op : Op) : Op :=
  match op with
  | .fastBin o a b => o.strict a b
  | .fastUn o a => (o.strict? a).getD op
  | _ => op

/-- The flagged operation whose strict twin is `op`; `none` where Sema has none. -/
def Op.flagged? (op : Op) : Option Op :=
  match op with
  | .arith o .unchecked a b => some (.fastBin (.arith o) a b)
  | .divFloat a b => some (.fastBin .quot a b)
  | .div o a b => some (.fastBin (.div o) a b)
  | .cmp o a b => some (.fastBin (.cmp o) a b)
  | .neg a => some (.fastUn .neg a)
  | .reduce o a => some (.fastUn (.reduce o) a)
  | .intFromFloat safe a => some (.fastUn (.toInt safe) a)
  | _ => none

/-- `op` is a flagged float operation or one of their conversions. -/
def Op.isFast (op : Op) : Bool := op matches .fastBin .. | .fastUn ..

/-- `i` with `go` applied to each body it holds (every body-bearing `Op`). -/
def Inst.mapBodies (go : Array Inst → Array Inst) (i : Inst) : Inst :=
  let cases (cs : Array SwitchCase) := cs.map fun c => { c with body := go c.body }
  { i with op := match i.op with
    | .block b => .block (go b)
    | .loop b => .loop (go b)
    | .condBr c t e => .condBr c (go t) (go e)
    | .switchBr v cs e => .switchBr v (cases cs) (go e)
    | .loopSwitchBr v cs e => .loopSwitchBr v (cases cs) (go e)
    | .try v e => .try v (go e)
    | .tryPtr p e => .tryPtr p (go e)
    | op => op }

/-- `insts` without its debug instructions (`dbg_stmt`, `dbg_var_*`), which do nothing. -/
def withoutDebug (insts : Array Inst) : Array Inst :=
  insts.filter fun i => !(i.op matches .line _ | .dbg ..)

/-- A safety check as Sema emits it (`Sema.addSafetyCheck`): `ok` is the checked condition,
`member` the default panic handler that runs when it is false (`panicMember?`), `call` that
call's instruction. -/
structure SafetyCheck where
  ok : Val
  member : String
  call : InstId

/-- `i` is a Sema safety check: a block whose only instruction branches on a condition and
whose false branch does nothing but call a default panic handler, marked `noreturn`, and end in
`unreach`. Debug instructions do not count. Control reaches the instructions after the block
only through the true branch.

A rule that translates an operation differently because a check covers it
(`FCtx.shiftCountGuarded`, `exactDivisionChecks`, `sentinelCheckedSlices`) asks this
recognizer for the check and then only examines `ok`. It is the shape of the checks those
rules need (`shiftRhsTooBig`, `exactDivisionRemainder`, `sentinelMismatch`) and of most others;
some handlers are called from other shapes (`unwrapError` after more instructions,
`corruptSwitch` and `reachedUnreachable` from a `switch` or a plain branch), which this does
not find. `Raw.checkCond?` (`Air2Lean/Air/Canon.lean`) is the rewrite pass's own, on raw
instructions: it asks for the true branch and not for a handler. -/
def Inst.safetyCheck? (i : Inst) : Option SafetyCheck :=
  match i.op with
  | .block body => match withoutDebug body with
    | #[⟨_, _, .condBr ok _ els⟩] => match withoutDebug els with
      | #[⟨call, _, .call (.func name true ..) _⟩, ⟨_, _, .unreach⟩] =>
        (panicMember? name).map fun member => { ok, member, call }
      | _ => none
    | _ => none
  | _ => none

/-- The safety checks with the panic handler `member` among `insts` (a function's flat
instruction list finds every one). -/
def safetyChecks (member : String) (insts : Array Inst) : Array SafetyCheck :=
  insts.filterMap fun i => i.safetyCheck?.filter (·.member == member)

/-- The index of the first instruction of `body` at or after `k` that is not a debug
instruction (`withoutDebug`). -/
def nextNonDebug (body : Array Inst) (k : Nat) : Option Nat :=
  if h : k < body.size then
    if body[k].op matches .line _ | .dbg .. then nextNonDebug body (k + 1) else some k
  else none
termination_by body.size - k

/-- `body[k]` is the unchecked cast of Sema's expanded safety-checked `@enumFromInt`
(`Dialect.enumFromIntExpanded`): a `bitcast` to an exhaustive enum whose next instructions,
debug instructions aside, are `is_named_enum_value` of it and a safety check
(`Inst.safetyCheck?`) of that result with the `invalidEnumValue` handler. Nothing runs between
the cast and the check, so the cast fails exactly where the check panics. -/
def expandedEnumCast (types : Array Ty) (body : Array Inst) (k : Nat) : Bool := Option.isSome do
  let ⟨cast, ty, .bitcast false _⟩ ← body[k]? | none
  guard (types[ty]? matches some (.enum _ _ true _))
  let n ← nextNonDebug body (k + 1)
  let ⟨named, _, .isNamedEnum (.inst c)⟩ ← body[n]? | none
  guard (c == cast)
  let s ← (← body[← nextNonDebug body (n + 1)]?).safetyCheck?
  guard (s.member == "invalidEnumValue" && s.ok == .inst named)

/-- `body` (nested bodies included) with each unchecked cast of an expanded `@enumFromInt`
(`expandedEnumCast`) marked checked, the `bitcast_safe` of an exhaustive enum: an unnamed tag
is Sema's `invalidEnumValue` panic, which the check right after it raises, instead of illegal
behaviour. Applied where `Dialect.enumFromIntExpanded` says Sema emits that expansion; a cast
in any other shape stays unchecked (`.illegal`, an over-approximation of the native panic). -/
partial def checkExpandedEnumCasts (types : Array Ty) (body : Array Inst) : Array Inst :=
  let body := body.map (·.mapBodies (checkExpandedEnumCasts types))
  body.mapIdx fun k i => match i.op with
    | .bitcast false a => if expandedEnumCast types body k then { i with op := .bitcast true a } else i
    | _ => i

/-- `body` (nested bodies included) with each `optional_payload` and `unwrap_errunion_payload`
whose result is `noreturn` (`uninhabitedTy`) an `unreach`. Its operand, a `?noreturn` or an
`E!noreturn`, never holds a payload, so reaching it is illegal behaviour (`.illegal`), as the
unchecked projection of null or of an error is (`Zig.optPayload`, `Zig.unwrapPayload`). Sema puts it
where it is never reached: Zig 0.14.1 keeps the `|_|` branch of `if (r) |_| … else |e| …` on an
`E!noreturn` behind a `cond_br` on `false`, the projection its last instruction. -/
partial def unreachNoreturnPayloads (types : Array Ty) (body : Array Inst) : Array Inst :=
  body.map fun i =>
    let i := i.mapBodies (unreachNoreturnPayloads types)
    match i.op with
    | .optPayload _ | .errPayload _ => if uninhabitedTy types i.ty then { i with op := .unreach } else i
    | _ => i

/-- A global that a pointer constant points into: a container-level `var` or `const` (`name`),
or an unnamed constant such as a string literal. -/
structure Global where
  name : Option String
  ty : TyId
  isConst : Bool
  threadlocal : Bool
  isExtern : Bool
  /-- `none`: the exporter did not have the initial value (`docs/air-json.md`). -/
  init : Option Val
  /-- The global's block in the AIR interpreter's memory at program start (`Sem.withGlobals`, the
  one place that sets it, from the whole program); `none`: no block, and a pointer constant into
  the global has no value there (`Sem.operand`). The decoder never sets it. -/
  block : Option Nat := none
  /-- The block of a `threadlocal` global there: the main thread's instance, whose number is the key that
  `runtime_nav_ptr` looks up (`Zig.tlsPtr`). `block` is `none` then, because an address of such a global
  is one thread's. Set with `block`. -/
  tlsKey : Option Nat := none
  /-- The alignment of a `threadlocal` global's instances. Set with `tlsKey`. -/
  tlsAlign : Nat := 1
  deriving Repr, Inhabited, BEq

/-- An extern function that a body calls: one entry of the function file's `externs` table
(`docs/air-json.md` §Extern calls). `params`/`ret` are type IDs of the calling function. -/
structure ExternDecl where
  /-- The linker symbol. -/
  name : String
  library : Option String
  /-- The calling convention's tag (`std.builtin.CallingConvention`), e.g. `x86_64_sysv`. -/
  cc : String
  params : Array TyId
  ret : TyId
  varargs : Bool
  deriving Repr, Inhabited, BEq

/-- One projection of a constant pointer's base (`ConstProjection`): the field `field` of a `ty`
(a struct, a tuple, an `auto` union, or a slice's `ptr` 0 or `len` 1), or the payload of an
optional or error union `ty` (`none`), `off` bytes after the address the step starts from. -/
structure ProjectionStep where
  off : Nat
  ty : TyId
  field : Option Nat
  deriving Repr, Inhabited, BEq

/-- How a constant pointer `off` bytes into the global `global` got its offset (the file's
`projections` table, `docs/air-json.md` §Projections): the steps from the global's address, the
outermost first, then `tail` bytes. `Check.checkProjections` recomputes `off` from the model's
layouts. -/
structure ConstProjection where
  global : Nat
  off : Nat
  path : Array ProjectionStep
  tail : Nat
  deriving Repr, Inhabited, BEq

/-- A parameter of a function type (`FnSig`). -/
structure FnSigParam where
  /-- `none`: the call decides the type (`anytype`, or a type that names a comptime parameter). -/
  ty : Option TyId
  isNoalias : Bool
  isComptime : Bool
  deriving Repr, Inhabited, BEq

/-- The signature of the function type `ty` (the file's `fn_types` table, `docs/air-json.md`
§Function types). -/
structure FnSig where
  ty : TyId
  /-- The calling convention's tag (`std.builtin.CallingConvention`); `auto` is Zig's own. -/
  cc : String
  /-- The convention is the target's C convention (`callconv(.c)`), its options included. -/
  isC : Bool
  varargs : Bool
  /-- Empty for `auto`: the export has no parameters and result of such a type. -/
  params : Array FnSigParam
  /-- `none` as for a parameter, and for `auto`. -/
  ret : Option TyId
  deriving Repr, Inhabited, BEq

/-- The form of a pointer value at a C-ABI conversion (`AbiPtrConv`): a `Zig.Ptr` that is never
null (`plain`: `*T`, `[*]T`), a `Zig.Ptr` that may be address zero (`nullable`: `[*c]T`,
`*allowzero T`), or an `Option Zig.Ptr` (`optional`: `?*T`, `?[*]T`). -/
inductive AbiPtrForm where
  | plain
  | nullable
  | optional
  deriving Repr, Inhabited, BEq, DecidableEq

/-- The C-ABI conversion of one pointer value at a bound extern call (`ZigLean/Mem/Abi.lean`):
from the form `src` to the form `dst`, checking what the target type asserts and the source
type does not (`Zig.AbiPtrReq`). -/
structure AbiPtrConv where
  src : AbiPtrForm
  dst : AbiPtrForm
  /-- The target's alignment where it is stricter than the source's, else 1. -/
  align : Nat
  /-- The target's sentinel byte where the source does not assert the same one. -/
  sentinel : Option Nat
  deriving Repr, Inhabited, BEq

/-- The calls of `callee` through another, ABI-compatible signature
(`Check.resolveExternsCollect`): the conversion of each argument from the call's type to
`callee`'s and of the result from `callee`'s type to the call's, `none` where the two types are
the same. `via = none`: the direct calls that an extern declaration was bound to. `via = some tn`:
the calls through a pointer to the function type `tn`, to which a bound extern call converted a
pointer to `callee` (`qsort`'s comparator). -/
structure AbiCall where
  callee : String
  via : Option String := none
  params : Array (Option AbiPtrConv)
  ret : Option AbiPtrConv
  deriving Repr, Inhabited, BEq

/-- The conversion asserts non-null: the target is `plain` and the source is not. -/
def AbiPtrConv.nonNull (c : AbiPtrConv) : Bool := c.dst == .plain && c.src != .plain

/-- The conversion of argument `k`, if any. -/
def AbiCall.param? (c : AbiCall) (k : Nat) : Option AbiPtrConv := c.params[k]?.join

/-- The C-ABI conversions of the calls of `callee` among `calls`, if any: the direct ones, or
those through a pointer to the function type `via`. -/
def AbiCall.of? (calls : Array AbiCall) (callee : String) (via : Option String := none) :
    Option AbiCall :=
  calls.find? fun c => c.callee == callee && c.via == via

/-- The linker symbol an `export fn` defines, and its calling convention. -/
structure ExportDecl where
  name : String
  cc : String
  deriving Repr, Inhabited, BEq

/-- One definition of a linker symbol by the compilation (`docs/air-json.md` §Export table): a
record of the exporter's `export-table.air2lean`, or the `export` of a function's own file.
`function` is the defining function's name (its module-qualified key) and calling convention,
`none` for a symbol that is not a function of the compilation (an exported variable, an
`@export` of an extern declaration). A `weak` definition is the symbol's only while the image
links no other one (premise EXT-07). -/
structure ExportRecord where
  name : String
  weak : Bool
  function : Option (String × String)
  deriving Repr, Inhabited, BEq

/-- The callee name of a call to the extern function `symbol`. No function's fully qualified
name has this form (`Check.resolveExterns` rejects one that does), so an extern call can never
be taken for a call to a translated function or a project model of the same bare name. -/
def externCallee (symbol : String) : String := "extern:" ++ symbol

/-- The linker symbol of an extern callee name (`externCallee`). -/
def externSymbol? (callee : String) : Option String :=
  if callee.startsWith "extern:" then some (callee.drop 7).toString else none

/-- The values of a function that can have undefined parts, which the translation carries as their
bytes (`Zig.Bytes T`) instead of a value of the type (`Air2Lean/UndefFlow.lean`, which computes
them for the whole program; `docs/generated-code.md`, "Values with undefined parts"). -/
structure RawValues where
  /-- The instructions whose value is `Zig.Bytes T`, blocks (their result) and parameters (`arg`)
  included. A `ret_load` among them copies the bytes at its pointer. -/
  insts : Array InstId := #[]
  /-- The `alloc`s that receive such a value: byte locals or stack blocks (`undefAllocs`). -/
  locals : Array InstId := #[]
  /-- The parameters of type `Zig.Bytes T`. -/
  params : Array Nat := #[]
  /-- The function returns `Zig.Bytes T`. -/
  ret : Bool := false
  /-- The called functions that return `Zig.Bytes T`. -/
  callees : Array String := #[]
  /-- The parameters of called functions that are `Zig.Bytes T`. -/
  args : Array (String × Nat) := #[]
  deriving Repr, Inhabited, BEq, DecidableEq

/-- The memory blocks of the names that `@tagName` and `@errorName` give (`Sem.withGlobals` sets
them, after the blocks of the globals): each name is one read-only block, its bytes and a 0. -/
structure NameBlocks where
  /-- An enum's Zig name and the block of its first field's name; field `k`'s is `k` blocks on. -/
  tags : Array (String × Nat) := #[]
  /-- An error's name and its block. -/
  errors : Array (String × Nat) := #[]
  deriving Repr, Inhabited, BEq

structure Func where
  /-- The version and target facts of the program (`Dialect.ofProfile`): Zig version, target
  architecture, pointer width, byte order, error width, backend and build mode. -/
  dialect : Dialect
  name : String
  params : Array TyId
  ret : TyId
  body : Array Inst
  types : Array Ty
  /-- `layouts[i]` is the layout of `types[i]`. -/
  layouts : Array Layout
  globals : Array Global
  /-- The identities of the AIR file (`Identity.rewrite`), its own first; `checkProgram`
  checks them across the program. Hand-built functions have none. -/
  identities : Array Identity.Record := #[]
  /-- The extern functions the body calls (`externCallee` callees). -/
  externs : Array ExternDecl := #[]
  /-- `some`: an `export fn`, the definition of this linker symbol. -/
  exportDecl : Option ExportDecl := none
  /-- The indices of the `noalias` parameters (`Air2Lean/Noalias.lean`). -/
  noalias : Array Nat := #[]
  /-- The export's `unchecked_ib` (`docs/air-json.md`): the unchecked illegal behaviours the
  compiler lowers to `unreach` (`"for_len"`, `"copy_len"`, the slice facts;
  `Check.uncheckedIbFacts`). Hand-built functions have none. -/
  uncheckedIb : Array String := #[]
  /-- The export's `projections`: every constant pointer at a nonzero offset (`Raw.parseFuncWith`
  requires its entry). Hand-built functions have none. -/
  projections : Array ConstProjection := #[]
  /-- The export's `fn_types`: the signature of every function type in `types`. Older exports and
  hand-built functions have none, and a rule that needs one rejects them (`Func.fnTyNotC?`). -/
  fnTypes : Array FnSig := #[]
  /-- `--io-model` of the run that parsed this function (`IoModel`). -/
  ioModel : IoModel := .std
  /-- The OS component of the profile's target triple (`linux`, `macos`); empty for a legacy
  profile. Selects the trusted OS model's ABI (`Zig.Os.Target`). -/
  targetOs : String := ""
  /-- The profile's transcendental-function key (`BuildProfile.libmKey`, `Zig.LibmImpl`). -/
  libmKey : Option String := none
  /-- The compilation's error numbering, code `i + 1` = `errorTable[i]`, from the exporter's
  `error-table.air2lean` beside the AIR files (`docs/air-json.md` §Error table, L10); `none`
  without one. Integer/error casts translate only with it. -/
  errorTable : Option (Array String) := none
  /-- The function types of the program's open interfaces, in the order of the generated
  `Ext`'s fields (`docs/interfaces.md`, the model registry's `interfaces`): a call through a
  pointer of one of them that no function of the program serves calls the environment. -/
  openFnTys : Array String := #[]
  /-- The calls whose extern declaration was bound to a definition of an ABI-compatible but
  different signature, and those that call a function through a pointer which such a call
  converted, with their C-ABI conversions (`AbiCall`). -/
  abiCalls : Array AbiCall := #[]
  /-- The values carried as `Zig.Bytes T`. The decoder gives none; `UndefFlow.apply` computes them
  over the checked program. -/
  raw : RawValues := {}
  /-- The program's name blocks, in the AIR semantics' initial memory only (`Sem.withGlobals`);
  the decoder gives none. -/
  nameBlocks : NameBlocks := {}

/-- `ty` with the layout `l` is a single or many pointer type through which an access is an ordinary
memory access: not a slice, not `volatile` (a device access, L13), not `allowzero` (stored as
`Zig.nullablePtrEnc`/`Zig.nullablePtrEncOf`, and a field pointer of it is `Zig.ptrProjectNonnull`
before 0.16), not a bit-pointer into a packed field and not a pointer to a lane of a vector (whose
value is the vector's address: an access through it is not at that address). The AIR semantics (`Air2Lean.Sem`), its
certificate fragment and `Raw.forwardReadOnlyCopies` share this definition. -/
def plainPtrOf (ty : Option Ty) (l : Option Layout) : Bool :=
  match ty, l with
  | some (.ptr size _ _), some l =>
    (size == "one" || size == "many") && !l.isVolatile && !l.allowzero && l.hostSize == 0 && !l.isLanePtr
  | _, _ => false

/-- The type `t` of `f` is a plain pointer (`plainPtrOf`). -/
def Func.plainPtr (f : Func) (t : TyId) : Bool := plainPtrOf f.types[t]? f.layouts[t]?

/-- An item pointer with the layout `ptr`, formed from a pointer or slice with the layout `base`, has
the alignment that a read of one item through `base` loads with: `base`'s, at most the ABI alignment
of the item (`Sem.itemLayout`). At a larger one the `load` through the item pointer is illegal at an
address where the item read is not. The rewrites that make one item read of the pointer and its
`load` (`Raw.itemReads`, `Raw.forwardReadOnlyCopies`) and the binding of the fold (`Drop.foldOk`)
share this definition. -/
def itemPtrAligned (base ptr item : Option Layout) : Bool :=
  match base.bind (·.ptrAlign), item.bind (·.align) with
  | some a, some al => ptr.bind (·.ptrAlign) == some (Nat.min a al)
  | _, _ => false

/-- A plain slice type: not `volatile`, `allowzero` or bit-packed. Its value is an item pointer and
a length, with or without a sentinel after the items (`Func.sentinelTy`). Shared by `Air2Lean.Sem`
and its certificate fragment. -/
def Func.plainSlice (f : Func) (t : TyId) : Bool :=
  match f.types[t]?, f.layouts[t]? with
  | some (.ptr size _ _), some l =>
    size == "slice" && !l.isVolatile && !l.allowzero && l.hostSize == 0
  | _, _ => false

/-- A C pointer, or a single or many `allowzero` pointer (`nullablePtrTy`), not `volatile`, not a
bit-pointer and not a pointer to a lane of a vector: address zero is a value of it. An access through it is an ordinary memory access,
illegal at address zero; it is stored as `Zig.nullablePtrEnc`. -/
def Func.nullPtr (f : Func) (t : TyId) : Bool :=
  match f.types[t]?, f.layouts[t]? with
  | some (.ptr size _ _), some l =>
    (size == "c" || ((size == "one" || size == "many") && l.allowzero)) && !l.isVolatile && l.hostSize == 0 &&
      !l.isLanePtr
  | _, _ => false

/-- A slice of an `allowzero` pointer, stored as `Zig.nullableSliceEnc`. -/
def Func.nullSlice (f : Func) (t : TyId) : Bool :=
  match f.types[t]?, f.layouts[t]? with
  | some (.ptr size _ _), some l => size == "slice" && l.allowzero && !l.isVolatile && l.hostSize == 0
  | _, _ => false

/-- A pointer or slice type of which address zero is a value. -/
def Func.nullable (f : Func) (t : TyId) : Bool := f.nullPtr t || f.nullSlice t

/-- A single, many or C pointer type of the AIR semantics: plain or nullable. -/
def Func.ptrTy (f : Func) (t : TyId) : Bool := f.plainPtr t || f.nullPtr t

/-- The type `t` is a pointer to one lane of a vector (`&v[i]`, `Layout.isLanePtr`), a bit-pointer or
not. Its value is the vector's address, and the type names the lane. -/
def Func.laneTy (f : Func) (t : TyId) : Bool := (f.layouts[t]?).any (·.isLanePtr)

/-- The type `t` is a single pointer whose type names the bits or bytes behind it, counted from its address: a
bit-pointer into a packed struct (an export that does not tell it from a lane pointer has none), or a
pointer to a comptime-known lane of a vector (`lanePtrTy`). Not `volatile` or `allowzero`. Its value is the
address of the host or the vector. -/
def Func.placeTy (f : Func) (t : TyId) : Bool :=
  match f.types[t]?, f.layouts[t]? with
  | some (.ptr size _ _), some l =>
    size == "one" && !l.isVolatile && !l.allowzero &&
      if l.isLanePtr then l.laneBitPtr || l.laneStridePtr else l.hostSize != 0 && l.vectorIndexExported
  | _, _ => false

/-- A slice type of the AIR semantics: plain or of a nullable pointer. -/
def Func.sliceTy (f : Func) (t : TyId) : Bool := f.plainSlice t || f.nullSlice t

/-- Does the pointer or slice type `t` have a sentinel? Then the index of the sentinel, the length
of a slice, is an index of an item too. -/
def Func.sentinelTy (f : Func) (t : TyId) : Bool := (f.layouts[t]?).any (·.sentinel)

/-- The byte offset of field `idx` of the non-`packed` struct that a pointer of type `t` points
to (shared by `Air2Lean.Sem` and its certificate fragment). -/
def Func.fieldOffset? (f : Func) (t : TyId) (idx : Nat) : Option Nat :=
  match f.types[t]? with
  | some (.ptr _ _ s) =>
    match f.types[s]?, f.layouts[s]? with
    | some (.struct _ layout _), some l => if layout == "packed" then none else l.offsets[idx]?
    | _, _ => none
  | _ => none

/-- The width of every stored error code (`Dialect.errorSetBits`). -/
abbrev Func.errorSetBits (f : Func) : Nat := f.dialect.errorSetBits

end Air2Lean
