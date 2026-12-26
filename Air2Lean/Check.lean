import Std.Data.HashMap
import Std.Data.HashSet
import Air2Lean.Memory
import Air2Lean.Noalias
import Air2Lean.BitCast
import Air2Lean.Diagnostic
import Air2Lean.Air.Compat
import Air2Lean.ModelRegistry
import Air2Lean.AsmContract
import ZigLean.Mem.Enc
import ZigLean.Mem.ErrWidth
import ZigLean.Vec
import ZigLean.Endian
import Air2Lean.Device
import Air2Lean.AsmAllowlist
import Air2Lean.AsmIsaBlock
import Air2Lean.AsmBackends

/-!
# Subset checker

`check : Func → Except String Unit` rejects anything `Emit.lean` cannot translate: `other`
types, a union without a tag, a float type outside `16 32 64 80 128` bits, an integer `@abs`, a
an unsupported nullable-pointer representation, a memory access to a value that the memory model cannot
encode (`modelLayout`), a pointer constant without a global or into a `threadlocal` global, a
`threadlocal` global outside `checkThreadlocalGlobal`'s storage, a `runtime_nav_ptr` of a global
that is not `threadlocal`, a global that has no initial value or a partly `undefined` one, and an
`extern` global outside `checkExternGlobal`'s storage. `checkProgram` checks the slice items that a function that
uses memory reads (`Air2Lean/Memory.lean`). Errors name the function and the nearest `dbg_stmt`
line.

An `assembly` instruction (M21, A01) is accepted only when every operand is an integer with a
constraint of `Air2Lean/AsmContract.lean`'s grammar: a register output (`=r`, `={reg}`, early
clobber `=&`), a read-write (`+r`, `+{reg}`) or memory (`=m`, `+m`) lvalue output, a register
input (`r`, `{reg}`) or a matching input (`0`, `1`, …) tied to a write-only register output. At
most one output is the asm expression's own result (`ref = none`); every other output is an
lvalue output, a store through its pointer `ref`. No two outputs write the same local, no
clobber names a pinned operand register, and a `"memory"` clobber needs a reviewed
`asmPureRegistry` entry. Anything else (an `m` input, an immediate, `=&m`) is outside the
subset.
-/

namespace Air2Lean

/-- Is `c` a register constraint (`docs/generated-code.md` §asm)? Register class letter `r`, or a
named register in braces — either alone or with a leading `=` (write-only) marker. -/
def isRegisterConstraint (c : String) : Bool :=
  let body := if c.startsWith "=&" then c.drop 2 else if c.startsWith "=" then c.drop 1 else c
  (asmRegBody? body.toString).isSome

/-- Is `c` a matching constraint on an input, tying it to output operand `k < outputs` — the
register a register-modify-in-place instruction (`bswap`) both reads and writes? -/
def isMatchingConstraint (outputs : Nat) (c : String) : Bool :=
  match c.toNat? with
  | some k => k < outputs
  | none => false

/-- A value's storage can contain symbolic error fragments. Pointer pointees are checked
separately: the representation of the pointer itself does not encode its child's bytes. -/
partial def hasErrorStorage (types : Array Ty) (id : TyId) (seen : Array TyId := #[]) : Bool :=
  if seen.contains id then false
  else if seen.size ≥ 256 then true
  else match types[id]? with
    | some (.errorSet _) | some (.errorUnion ..) => true
    | some (.ptr ..) => false
    | some ty => (childTys ty).any fun child => hasErrorStorage types child (seen.push id)
    | none => false

/-- A pointer of type `ty` whose pointee is no typed data storage, so a capability walk does not
follow it. A function pointer stored as data is a code address (`Emit.lean`'s 1-byte function
block, L11). A pointer to an opaque type (`*anyopaque`, a declared `opaque {}`: `opaqueTy`)
cannot be loaded through: a typed view of its pointee exists only after a pointer cast recovers
one, and that cast is checked on its own (`CheckCtx.bitcast`). -/
private def untypedPointee (types : Array Ty) (ty : Ty) : Bool :=
  match ty with
  | .ptr _ _ c => (types[c]?.map isFnTy).getD false || opaqueTy types c
  | _ => false

/-- Does a type for which `hit` holds reach from type `id` through values and typed pointers
(`untypedPointee` edges are not followed)? Reachability: sharing and cycles add nothing. `none`:
a reachable id is unknown, a reachable type is one `stop` cannot decide, or the graph has more
than 1024 types. -/
private def castReach (types : Array Ty) (id : TyId) (stop hit : Ty → Bool) : Option Bool := Id.run do
  -- A type is queued at most once (`queued`), so the walk expands at most 1024 types.
  let mut pending : Array TyId := #[id]
  let mut queued : Std.HashSet TyId := ({} : Std.HashSet TyId).insert id
  let mut found := false
  for _ in [:1024] do
    let some t := pending.back? | return some found
    pending := pending.pop
    let some ty := types[t]? | return none
    if stop ty then return none
    found := found || hit ty
    unless untypedPointee types ty do
      for c in childTys ty do
        unless queued.contains c do
          queued := queued.insert c
          pending := pending.push c
  return if pending.isEmpty then some found else none

/-- The error capability of a pointee (a pointer cast's, a global alias's): can error storage be
reached from type `id` through values and typed pointers (`untypedPointee` edges are not
followed). It is reachability, so sharing and cycles (a list node's `?*Node`) add nothing
(`docs/architecture-audit/error-storage-cycles.md`). `none`: a reachable type is unknown,
unresolved (`.other`, an open `anyerror`, an opaque type by value), or the graph has more than
1024 types. -/
private def castErrorCapability (types : Array Ty) (id : TyId) : Option Bool :=
  castReach types id
    (fun | .opaque .. | .other _ | .errorSet none => true | _ => false)
    (fun | .errorSet _ | .errorUnion .. => true | _ => false)

/-- The fields of a non-packed struct or tuple occupy disjoint byte ranges inside the type.
Field storage the compiler does not lay out (a comptime field exported by an older exporter,
at the offset of another field) therefore fails closed. Zero-sized fields may share an
offset; fields of unknown size or offset are left to the layout comparison. -/
def checkFieldRanges (fnName : String) (types : Array Ty) (layouts : Array Layout) (line : Nat)
    (id : TyId) : Except String Unit := do
  let fields : Array TyId ← match types[id]? with
    | some (.struct _ layout fs) => pure (if layout == "packed" then #[] else fs.map (·.2))
    | some (.tuple fs) => pure fs
    | _ => pure #[]
  let l := layouts[id]?.getD {}
  if fields.isEmpty || l.offsets.size != fields.size then return
  let mut ranges : Array (Nat × Nat) := #[]
  for (fty, off) in fields.zip l.offsets do
    let some size := (layouts[fty]?.getD {}).size | continue
    if size == 0 then continue
    if let some total := l.size then
      if off + size > total then
        throw s!"{fnName}: near line {line}: type {id}: a field at offset {off} of {size} bytes \
          extends beyond the type's {total} bytes"
    ranges := ranges.push (off, off + size)
  let sorted := ranges.qsort (fun a b => a.1 < b.1)
  for (a, b) in sorted.zip (sorted.extract 1 sorted.size) do
    if b.1 < a.2 then
      throw s!"{fnName}: near line {line}: type {id}: fields at offsets {a.1} and {b.1} overlap"

/-- Reject unsupported types and pointer representations, recursively through fields and
tuple fields. `seen`: the types on the path to `id`; a type can point to itself (a list node). -/
partial def checkTy (fnName : String) (types : Array Ty) (layouts : Array Layout) (line : Nat)
    (id : TyId) (seen : Array TyId := #[]) : Except String Unit := do
  if seen.contains id then return
  if seen.size ≥ 256 then throw s!"{fnName}: near line {line}: type traversal exceeds 256 levels"
  let some ty := types[id]?
    | throw s!"{fnName}: near line {line}: unknown type id {id}"
  let recur (c : TyId) := checkTy fnName types layouts line c (seen.push id)
  if let some attr := (layouts[id]?.getD {}).unmodeled[0]? then
    throw s!"{fnName}: near line {line}: type {id}: {attr}; outside the subset"
  checkFieldRanges fnName types layouts line id
  match ty with
  | .other name =>
    throw s!"{fnName}: near line {line}: type '{name}' is outside the subset (otherwise \
      unsupported)"
  -- Reached only where the opaque type is used other than as the pointee of a single-item
  -- pointer (the `.ptr` arm does not recur into it): Zig gives it no size, alignment or values.
  -- The declaring module does not matter: the record that a hand-written std model keeps behind
  -- such a pointer (`Io.Future`'s `any_future: ?*Io.AnyFuture`, `Thread`'s `pthread_t`) is held as
  -- model handle bytes, which every pointer load reads as `.unspecified` (docs/std-models.md
  -- §Opaque std handles).
  | .opaque name =>
    throw s!"{fnName}: near line {line}: opaque type '{name}' has no size, alignment or values: \
      only a single-item pointer to it is a value (a by-value use, and a many-item, slice or C \
      pointer to it, are outside the subset)"
  | .float bits =>
    if supportedFloatWidth bits then pure ()
    else
      throw s!"{fnName}: near line {line}: float type of {bits} bits is outside the subset \
        (only 16, 32, 64, 80, 128)"
  | .ptr size isConst child =>
    let l := layouts[id]?.getD {}
    if l.isLanePtr && !l.laneBitPtr && !l.laneStridePtr then
      throw s!"{fnName}: near line {line}: a pointer to a vector lane (vector_index) is outside \
        the subset, except a comptime lane of an integer, float or `bool` vector with a schema-12 \
        profile of Zig {", ".intercalate (ZigVersion.lanePtrVersions.map toString)} for the LLVM backend \
        ({Target.llvmBackend}), or for the self-hosted x86_64 backend, on \
        {", ".intercalate Dialect.lanePtrTargets}"
    if nullablePtrTy types layouts id && l.isVolatile then
      throw s!"{fnName}: near line {line}: volatile nullable pointers are outside the qualified pointer fragment"
    if nullablePtrTy types layouts id && l.hostSize != 0 then
      throw s!"{fnName}: near line {line}: nullable bit-pointers are outside the qualified pointer fragment"
    -- A bit-pointer reads and writes its host's `hostSize` bytes, any count (`Zig.loadBits`):
    -- `(bits + 7) / 8` on LLVM (3 for a `packed struct(u24)`), the ABI size on x86_64. At big
    -- endian from Zig 0.17 the access is the host's ABI integer (`extHostSize?`).
    -- A lane pointer's host is the vector's integer bytes (`Zig.loadLane`), of any count.
    if l.hostSize != 0 then
      -- Its field's bit size is what `Zig.loadBits`/`Zig.storeUndefBits` read and write.
      -- A lane pointer's lane may also be a float (its bits, `Zig.Packed (Float fmt)`, L09).
      let some bits := packedBits types child <|>
          (if l.laneBitPtr then (types[child]?).bind laneBits? else none)
        | throw s!"{fnName}: near line {line}: a bit-pointer to a type other than an integer, a \
            `bool`, a float, an enum, a packed struct, a packed union or a vector of these is \
            outside the subset"
      if l.bitOffset + bits > 8 * l.hostSize then
        throw s!"{fnName}: near line {line}: a bit-pointer field extends beyond its host integer"
    let _ := isConst
    match size with
    -- A function pointer: an indirect call dispatches on it (`Emit.lean`, M20). A pointer to an
    -- opaque type (`*anyopaque`, `Io.Group`'s `token`; `*T` of a declared `opaque {}`) is a
    -- value only: Zig cannot load through it (it has no size).
    | "one" =>
      if (types[child]?.map isFnTy).getD false || opaqueTy types child then
        pure ()
      else recur child
    | "many" | "slice" | "c" => recur child
    | _ => throw s!"{fnName}: near line {line}: pointer size '{size}' is outside the subset"
  -- Aggregates of C/allowzero pointers (arrays, structs, tuples, unions, error-union payloads,
  -- optionals) store them with the null-byte dictionary of the profile's width
  -- (`Zig.nullablePtrEnc`, `Zig.nullablePtrEncOf .w32`).
  | .array _ child _ => recur child
  | .vector _ child =>
    unless (match types[child]? with
      | some (.int ..) | some (.float _) | some .bool => true | _ => false) do
      throw s!"{fnName}: near line {line}: a vector with lanes other than integers, floats or bool is outside the subset"
    recur child
  -- `?*allowzero T`/`?[*c]T`: a separate flag after the payload (`modelLayout`).
  | .optional child => recur child
  | .errorUnion set payload => do
    recur set
    recur payload
  | .errorSet none => pure ()
  | .errorSet (some names) =>
    if !validErrorDomainNames names then
      throw s!"{fnName}: near line {line}: an error encoding domain must have at most 65535 distinct nonempty names"
    pure ()
  | .struct name layout fields =>
    if fields.any (fun (_, c) => nullablePtrTy types layouts c) && layout == "packed" then
      throw s!"{fnName}: near line {line}: nullable pointers in packed aggregates are outside the qualified pointer fragment"
    if layout == "packed" && (packedBits types id).isNone then
      throw s!"{fnName}: near line {line}: packed struct '{name}' has a field other than an \
        integer, a `bool`, a float, an enum, a packed struct, a packed union or a vector of these \
        (a pointer field, Zig 0.14.1/0.15.2 only, has no bits in the model): outside the subset"
    fields.forM fun (_, fty) => recur fty
  | .enum _ tag _ _ => recur tag
  | .union name layout tag fields =>
    -- A `noreturn` field is a variant that is never active (`uninhabitedTy`); the union needs
    -- another field to have a value, and only a tagged union can have one.
    if fields.any (uninhabitedTy types ·.2) then
      if tag.isNone then
        throw s!"{fnName}: near line {line}: union '{name}' ({layout}, no tag) has a noreturn \
          field: outside the subset"
      if (inhabitedFields types fields).isEmpty then
        throw s!"{fnName}: near line {line}: union '{name}' has only noreturn fields: it has no \
          values, outside the subset"
    match tag with
    | none =>
      -- `extern`, `packed`: the bytes (`ZigLean/Union.lean`). In `ReleaseSafe` a bare union
      -- has a hidden tag (`safety_tag`), so it is never here.
      unless layout == "extern" || layout == "packed" do
        throw s!"{fnName}: near line {line}: union '{name}' ({layout}, no tag) is outside the \
          subset"
      if layout == "packed" && fields.any (fun (_, t) => (packedBits types t).isNone) then
        throw s!"{fnName}: near line {line}: packed union '{name}' has a field other than an \
          integer, a `bool`, a float, an enum, a packed struct, a packed union or a vector of \
          these: outside the subset"
    | some t =>
      unless (match types[t]? with | some (.enum ..) => true | _ => false) do
        throw s!"{fnName}: near line {line}: union '{name}': tag type {t} is not an enum"
      recur t
    fields.forM fun (_, fty) => recur fty
  | .tuple fields => fields.forM recur
  | .int .. | .bool | .void | .noreturn | .allocator | .thread | .io | .ioGroup => pure ()
  | .future result => recur result

/-- The layout of a tagged union from the tag's and the payload's size and alignment (the
largest field's), as `(tag offset, payload offset, size, alignment)`: the compiler's rule puts
the one with the larger alignment first, the tag if they are equal. -/
def unionLayout (ts ta ps pa : Nat) : Nat × Nat × Nat × Nat :=
  if ta ≥ pa then (0, Zig.alignUp ts pa, Zig.alignUp (Zig.alignUp ts pa + ps) ta, ta)
  else (Zig.alignUp ps ta, 0, Zig.alignUp (Zig.alignUp ps ta + ts) pa, pa)

/-- The exporter's layout of type `id` is the profile's `errBits`-bit error integer. -/
def errCodeLayout (layouts : Array Layout) (id : TyId) (errBits : Nat) : Bool :=
  (layouts[id]?.map fun l => l.size == some (Zig.errCodeSize errBits) &&
    l.align == some (Zig.errCodeAlign errBits)).getD false

/-- What keeps the exporter's layout of a tuple from being the tuple rule, if anything (L07,
`docs/aggregate-casts.md` §Tuples in memory). `offsets`: each field's exported offset;
`fields`: its type's size and alignment, in declaration order; `size`, `align`: the tuple's. Every Zig version from
0.14.1 to 0.17.1 lays a tuple out by one rule (`Type.structFieldOffset`): unlike an `auto` struct
its fields stay in declaration order, each at its predecessor's end rounded up to its type's ABI
alignment, the size is the last end rounded up to the tuple's alignment, and the alignment is the
largest field alignment. A zero-bit field takes no storage; its exported offset names no byte (0
from Zig 0.16), so it is not compared. (A comptime field, which a zero-bit tuple field is before
Zig 0.16, is no field here: `ComptimeFields.erase`.) A tuple whose size is not a multiple of its
alignment (a zero-bit field's alignment counts for the alignment but not for the size:
`struct { u8, [0]u64 }` has size 1 and alignment 8, `docs/upstream/tuple-size-alignment.md`) is
rejected: its array items would not be aligned. -/
def tupleLayoutError? (offsets : Array Nat) (fields : Array (Nat × Nat)) (size align : Nat) :
    Option String := Id.run do
  unless offsets.size == fields.size do
    return some s!"it has {offsets.size} field offsets for {fields.size} fields"
  let largest := fields.foldl (fun m (_, a) => Nat.max m a) 1
  unless align == largest do
    return some s!"its alignment {align} is not its largest field alignment {largest}"
  unless size % align == 0 do
    return some s!"its size {size} is not a multiple of its alignment {align}"
  let mut stop := 0
  for ((s, a), i) in fields.zipIdx do
    if s == 0 then continue
    let off := offsets[i]?.getD 0
    unless off == Zig.alignUp stop a do
      return some s!"field {i} is at offset {off}, not at the end {stop} of the fields before \
        it rounded up to its alignment {a}"
    stop := off + s
  unless size == Zig.alignUp stop align do
    return some s!"its size {size} is not the end {stop} of its last field rounded up to its \
      alignment {align}"
  return none

/-- What keeps the exporter's layout of an `extern` struct from being a C layout, if anything.
`fields`: the offset and the size of each field in declaration order; `size`, `align`: the
struct's. In a C layout the fields are in declaration order, each at its predecessor's end
rounded up to the field's alignment, and the size is the last end rounded up to the struct's
alignment, which is the largest field alignment. A field's alignment is its type's or an
explicit `align(N)`, which the AIR file does not state, so the offset must be the round-up to
*some* power of two not above the struct's alignment. -/
def externLayoutError? (fields : Array (Nat × Nat)) (size align : Nat) : Option String := Id.run do
  unless align != 0 && align &&& (align - 1) == 0 do
    return some s!"its alignment {align} is not a power of two"
  -- The powers of two up to `align`.
  let aligns := (List.range (align.log2 + 1)).map (2 ^ ·)
  let mut stop := 0
  for (off, fieldSize) in fields do
    unless aligns.any (Zig.alignUp stop · == off) do
      return some s!"a field at offset {off} follows the end {stop} of the field before it; in a \
        C layout it is at that end rounded up to a power-of-two field alignment of at most the \
        struct's {align}"
    stop := off + fieldSize
  unless size == Zig.alignUp stop align do
    return some s!"its size {size} is not the end {stop} of its last field rounded up to its \
      alignment {align}"
  return none

/-- The CPU features that set an element-stride vector's alignment (`Layout.x86Avx` …). -/
def Layout.x86VecCpu (l : Layout) : Zig.X86VecCpu :=
  { avx := l.x86Avx, boolAvx := l.x86BoolAvx, avx512f := l.x86Avx512f }

/-- The element-stride rule of a vector layout (`Layout.stridedLanes`): the C backend's array
(`arrayLanes`) or the self-hosted x86_64 backend's at the profile CPU; `none` for another layout. -/
def Layout.vecStride? (l : Layout) : Option Zig.VecStride :=
  if !l.stridedLanes then none
  else if l.arrayLanes then some .array
  else some (.x86 l.x86VecCpu)

/-- The size and alignment that the memory model (`ZigLean/Mem/Enc.lean`) gives the type `id`,
or an error naming what the model cannot encode yet. A struct and an enum take the exporter's
values: their encodings are generated from the exporter's offsets. A field of a struct or of an
untagged union must then have the layout the model gives its type, and an `extern` struct or
union the C layout (`externLayoutError?`).

A tuple has the exporter's offsets, which must be the tuple rule of every version
(`tupleLayoutError?`), and is stored by its fields' dictionaries (`Zig.Enc.tupleCons`).

`reprCast`: the operand of a Zig ≤0.16 representation `@bitCast` (`reprBitSize`), where an
`anyerror` is in memory too, as the error integer holding its code (`Zig.errorCodeEnc`). -/
partial def modelLayout (types : Array Ty) (layouts : Array Layout) (id : TyId)
    (errBits : Nat := 16) (reprCast : Bool := false) : Except String (Nat × Nat) := do
  let exported : Except String (Nat × Nat) :=
    match layouts[id]? with
    | some { size := some s, align := some a, .. } => pure (s, a)
    | _ => throw s!"type {id} has no layout in the AIR file"
  -- The pointer size of the profile (`Layout.ptrBytes`, `Zig.PtrWidth.bytes`).
  let pb := (layouts[id]?.map (·.ptrBytes)).getD 8
  -- The layout of a field of the container `owner`: the model's, which must be the exporter's
  -- layout of the field's type. The container's encoding is generated from the exporter's
  -- offsets and holds each field's *model* encoding there, and no access compares a field type
  -- that the program never loads on its own (`checkMemTy` compares the accessed type only).
  let field (owner : String) (t : TyId) : Except String (Nat × Nat) := do
    let (s, a) ← modelLayout types layouts t errBits reprCast
    match layouts[t]? with
    | some { size := some s', align := some a', .. } =>
      unless s == s' && a == a' do
        throw s!"the memory model gives type {t}, a field of {owner}, size {s} and alignment \
          {a}, the compiler {s'} and {a'}"
      pure (s, a)
    | _ => throw s!"type {t}, a field of {owner}, has no layout in the AIR file"
  -- The profile's alignment cap of the type (`Layout.alignCap`, `Zig.capAlign`).
  let cap := (layouts[id]?.bind (·.alignCap))
  match types[id]? with
  | some (.int _ bits) => pure (Zig.intSizeAt cap bits, Zig.intAlignAt cap bits)
  | some .bool => pure (1, 1)
  | some (.float bits) => pure (Zig.intSizeAt cap bits, Zig.intAlignAt cap bits)
  | some .void => pure (0, 1)
  -- No values, no bytes (`Zig.Enc Empty`): Zig has no `@sizeOf(noreturn)`, and no type in memory
  -- is `noreturn` itself (the exporter gives it no layout, which `checkMemTy` and a struct
  -- field require), but every container lays it out as zero bytes at alignment 1: `?noreturn`
  -- (below), `E!noreturn`, a union variant (`uninhabitedTy`). Observed natively on 0.14.1 to
  -- 0.17.1, x86_64-linux, aarch64-linux, aarch64-macos, wasm32-wasi (tests/roadmap/noreturn-memory).
  | some .noreturn => pure (0, 1)
  -- A C/allowzero pointer is stored with `Zig.nullablePtrEncOf` (null = `pb` zero bytes), the
  -- size and alignment of any other pointer.
  | some (.ptr size ..) => pure (if size == "slice" then 2 * pb else pb, pb)
  | some .allocator => pure (2 * pb, pb)
  -- One pointer or `pthread_t` (`Zig.threadEnc`); a target without threads
  -- (wasm32-freestanding) has an empty handle, which the layout comparison rejects.
  | some .thread => pure (pb, pb)
  | some .io =>
    if pb != 8 then throw "a std.Io value is outside the 32-bit pointer model"
    pure (16, 8)
  | some .ioGroup =>
    if pb != 8 then throw "a std.Io.Group is outside the 32-bit pointer model"
    pure (16, 8)
  | some (.future r) =>
    if pb != 8 then throw "an Io.Future is outside the 32-bit pointer model"
    -- `Zig.Future`: `any_future` at 0, the result at `Zig.Future.resultOff`.
    let (s, a) ← modelLayout types layouts r errBits reprCast
    let off := Zig.alignUp 8 a
    unless (layouts[id]?.map (·.offsets)).getD #[] == #[0, off] do
      throw s!"Io.Future field offsets differ from any_future at 0 and result at {off}"
    pure (Zig.alignUp (off + s) (Nat.max 8 a), Nat.max 8 a)
  | some (.optional c) =>
    -- The payload, then a flag byte. An ordinary pointer's address zero is the flag instead;
    -- a C/allowzero pointer's zero is a value, so its optional has the flag.
    let flagged : Except String (Nat × Nat) := do
      let (s, a) ← modelLayout types layouts c errBits reprCast
      pure (Zig.alignUp (s + 1) a, a)
    match types[c]? with
    | some (.ptr size ..) =>
      if nullablePtrTy types layouts c then flagged
      else pure (if size == "slice" then 2 * pb else pb, pb)
    | some (.errorSet _) => modelLayout types layouts c errBits reprCast
    -- `?noreturn` is always null: no flag, no bytes (`Zig.Enc (Option Empty)`).
    | some .noreturn => pure (0, 1)
    | _ => flagged
  | some (.array len c sentinel) =>
    let (s, a) ← modelLayout types layouts c errBits reprCast
    pure ((len + if sentinel then 1 else 0) * s, a)
  | some (.vector len c) =>
    -- The lane layout is the backend's, the same at both pointer widths: L09's probe prints the
    -- 64-bit model's images under Node's WASI too (`tests/roadmap/vector-layouts/README.md`; on
    -- 0.17.1 an `f80` vector's alignment 8, rejected by the alignment comparison on wasm32). The
    -- self-hosted wasm backend keeps lanes at their ABI stride and a `bool` lane in a byte: only
    -- LLVM's layout is observed on a 32-bit profile.
    if pb != 8 && !(layouts[id]?.any (·.packedLanes)) then
      throw "a vector in memory on a 32-bit profile needs the LLVM backend (stage2_llvm), whose \
        lane layout the model encodes"
    if layouts[id]?.any (·.unprobedLanes) then
      if (types[c]? matches some (.float 80)) && layouts[c]?.any (·.alignCap == some 8) then
        throw "a vector of capped f80 lanes needs a measured target, version and build mode (tests/roadmap/vector-layouts/f80)"
      throw "a vector in memory with the C backend (stage2_c) is outside the subset except on \
        x86_64-linux in a Debug or ReleaseSafe build (the target, version and modes of its \
        layout probe, tests/roadmap/vector-layouts/stage2-c-x86_64-linux.txt)"
    let stride? := layouts[id]?.bind (·.vecStride?)
    match types[c]? with
    | some (.int _ bits) | some (.float bits) =>
      let (s, a) ← modelLayout types layouts c errBits reprCast
      if bits == 0 then throw "a vector of zero-bit lanes in memory is outside the subset"
      -- The self-hosted x86_64 backend or array storage: every lane at its ABI stride
      -- (`Zig.Vec.stridedEnc` at `Zig.VecStride.align`).
      if let some r := stride? then return (r.size len s a, r.align len s a)
      -- Lanes that fill their capped ABI size `s` (`fillsAbiSize`, `byteStridedLane`) at a byte
      -- stride; the size check compares the rest with the exporter's.
      if bits == 8 * s then return (Zig.vecLayout len s, Zig.capAlign cap (Zig.vecLayout len s))
      -- Non-byte (`u9`) or ABI-padded (`u24`, `u40`, `f80`) lanes: bit-packed (`Zig.Vec.packedEnc`),
      -- as observed for the LLVM backend only.
      unless (layouts[id]?.map (·.packedLanes)).getD false do
        throw "a vector in memory with non-byte-width or ABI-padded lanes needs a schema-12 \
          profile with the LLVM backend (stage2_llvm), whose bit-packed lane layout the model \
          encodes"
      pure (Zig.packedVecLayout len bits, Zig.capAlign cap (Zig.packedVecLayout len bits))
    | some .bool =>
      match stride? with
      | some (.x86 cpu) => pure (Zig.x86BoolVecSize cpu len, Zig.x86BoolVecAlign cpu len)
      -- A byte a lane (`Enc Bool`).
      | some .array => pure (Zig.VecStride.array.size len 1 1, Zig.VecStride.array.align len 1 1)
      | none => pure (Zig.boolVecLayout len, Zig.capAlign cap (Zig.boolVecLayout len))
    | _ => throw "a vector of a type other than an integer, a float or `bool`"
  | some (.enum _ tag _ _) =>
    let _ ← modelLayout types layouts tag errBits reprCast
    exported
  | some (.struct name layout fields) =>
    if layout == "packed" then
      -- Its backing integer (`Zig.Packed`).
      let some bits := packedBits types id | throw s!"packed struct '{name}' with a field other \
        than an integer, a `bool`, a float, an enum, a packed struct, a packed union or a vector \
        of these"
      return (Zig.intSizeAt cap bits, Zig.intAlignAt cap bits)
    let fieldLayouts ← fields.mapM fun (_, fty) => field s!"struct '{name}'" fty
    let offsets := (layouts[id]?.map (·.offsets)).getD #[]
    if offsets.size != fields.size then
      throw s!"struct '{name}' has no field offsets in the AIR file"
    let (size, align) ← exported
    -- An `extern` struct has the C layout; an `auto` one is the compiler's choice.
    if layout == "extern" then
      if let some e := externLayoutError? (offsets.zip (fieldLayouts.map (·.1))) size align then
        throw s!"the compiler's layout of `extern` struct '{name}' is not a C layout: {e}"
    pure (size, align)
  | some (.tuple fields) =>
    -- The fields at the exporter's offsets, each with its type's model layout, which must be the
    -- declaration-order rule (`tupleLayoutError?`); `checkFieldRanges` keeps them disjoint.
    let l := layouts[id]?.getD {}
    if l.offsets.size != fields.size then
      throw s!"tuple type {id} has no field offsets in the AIR file"
    let fieldLayouts ← fields.mapM fun fty => field s!"tuple type {id}" fty
    let (size, align) ← exported
    if let some e := tupleLayoutError? l.offsets fieldLayouts size align then
      throw s!"the compiler's layout of tuple type {id} is not the tuple rule: {e}"
    pure (size, align)
  | some (.errorUnion set payload) =>
    -- `Zig.errUnionOffsetsW`: the error code is the profile's `error_set_bits` integer.
    unless errCodeLayout layouts set errBits do
      throw s!"an error set whose layout is not the profile's {errBits}-bit error integer \
        ({Zig.errCodeSize errBits} bytes aligned to {Zig.errCodeAlign errBits}; `--error-limit`)"
    if let some (.errorSet (some names)) := types[set]? then
      -- An empty discriminator has no standalone value, but its union's success arm does.
      unless names.isEmpty do
        let _ ← modelLayout types layouts set errBits reprCast
    let (s, a) ← modelLayout types layouts payload errBits reprCast
    pure (Zig.errUnionSizeW errBits s a, Nat.max a (Zig.errCodeAlign errBits))
  | some (.errorSet none) =>
    -- An operand of a representation cast stores the code (`Zig.errorCodeEnc`), whose domain
    -- is the compilation's numbering (`reprBitSize`).
    if reprCast && errCodeLayout layouts id errBits then
      pure (Zig.errCodeSize errBits, Zig.errCodeAlign errBits)
    else
      throw "standalone anyerror or unresolved error storage has no finite declared encoding domain"
  | some (.errorSet (some names)) =>
    if names.isEmpty then throw "an empty standalone error domain has no runtime value"
    if names.size > 65535 then throw "an error encoding domain exceeds the 16-bit nonzero code capacity"
    if names.size > Zig.errCapacity errBits then
      throw s!"an error encoding domain of {names.size} names exceeds the {Zig.errCapacity errBits} \
        nonzero codes of the profile's {errBits}-bit error integer (`--error-limit`)"
    if !validErrorDomainNames names then
      throw "an error encoding domain must have distinct nonempty names"
    unless errCodeLayout layouts id errBits do
      throw s!"an error set storage layout must be the profile's {errBits}-bit error integer \
        ({Zig.errCodeSize errBits} bytes aligned to {Zig.errCodeAlign errBits})"
    pure (Zig.errCodeSize errBits, Zig.errCodeAlign errBits)
  | some (.union name _ (some tag) fields) =>
    -- A `noreturn` field is never active: no payload bytes (`uninhabitedTy`).
    let (ts, ta) ← modelLayout types layouts tag errBits reprCast
    let fs ← (inhabitedFields types fields).mapM fun (_, t) => modelLayout types layouts t errBits reprCast
    let (_, _, s, a) := unionLayout ts ta (fs.foldl (Nat.max · ·.1) 0) (fs.foldl (Nat.max · ·.2) 1)
    -- Also inside a struct, whose check compares only its own size: the generated `Zig.Enc`
    -- has the exporter's size and the model's offsets. 0.16.0 stores no tag for a union with
    -- one possible active field.
    let (s', a') ← exported
    unless s == s' && a == a' do
      throw s!"the memory model gives union '{name}' size {s} and alignment {a}, the compiler \
        {s'} and {a'}"
    pure (s, a)
  | some (.union name layout none fields) =>
    unless layout == "extern" || layout == "packed" do
      throw s!"union '{name}' ({layout}) without a tag"
    let fieldLayouts ← fields.mapM fun (_, fty) => field s!"union '{name}'" fty
    let (size, align) ← exported
    -- An `extern` union is its largest field rounded up to its alignment (a struct of one
    -- field at offset 0, for each field).
    if layout == "extern" then
      let largest := fieldLayouts.foldl (Nat.max · ·.1) 0
      if let some e := externLayoutError? #[(0, largest)] size align then
        throw s!"the compiler's layout of `extern` union '{name}' is not a C layout: {e}"
    pure (size, align)
  | some t => throw s!"{repr t}"
  | none => throw s!"unknown type id {id}"

/-- The ABI size that the memory model gives the type `id` (`modelLayout`: an integer's, a
float's and a packed struct's is `Zig.intSizeAt` under the profile's alignment cap,
`Layout.alignCap`), `none` where the model has no layout for it. -/
def modelSize? (types : Array Ty) (layouts : Array Layout) (id : TyId) : Option Nat :=
  (modelLayout types layouts id).toOption.map (·.1)

/-- The integer representation of the type `id` (an integer, a float, an enum's tag, a packed
type's backing integer: `packedBits`) fills its ABI size (`modelSize?`), so it has no padding
bits: `u8`, `u32`, `f64`, and where the target aligns integers to 8 (s390x) `u192` too. `false`
where the model has no layout for the type (padded: fail closed). `modelLayout`'s vector rule is
the same test on the lane's size. -/
def fillsAbiSize (types : Array Ty) (layouts : Array Layout) (id : TyId) : Bool :=
  match packedBits types id, modelSize? types layouts id with
  | some bits, some size => bits == 8 * size
  | _, _ => false

/-- The ABI integer that an atomic load or store of the padded integer type `id` (`u12`, `u24`)
accesses: its bits, and whether a store sign-extends into it. A load takes the value from its low
bits, at every version. `none` for a type of at most one byte or without padding bits
(`fillsAbiSize`), whose op is on its own bits. At big endian the value comes last in that integer
(`FCtx.atomicCell?`, `Air2Lean/Emit.lean`); at little endian it comes first, and the ops on its own
bits leave the padding undefined. -/
def atomicCell? (types : Array Ty) (layouts : Array Layout) (id : TyId) : Option (Bool × Nat) :=
  match types[id]? with
  | some (.int signed bits) =>
    if bits ≤ 8 || fillsAbiSize types layouts id then none
    else (modelSize? types layouts id).map fun size => (signed, 8 * size)
  | _ => none

/-- An integer or float lane type whose bits fill its ABI size (`fillsAbiSize`): a vector of it is
its lanes at a byte stride on every backend. Other lanes (`u9`, `u24`, `f80`, `u192` where
integers align to 16) are bit-packed (`Zig.Vec.packedEnc`). -/
def byteStridedLane (types : Array Ty) (layouts : Array Layout) (lane : TyId) : Bool :=
  match types[lane]? with
  | some (.int _ bits) | some (.float bits) => bits != 0 && fillsAbiSize types layouts lane
  | _ => false

/-- The tag and payload offsets of a tagged union with the tag type `tag` and the field types
`fields` in memory (`unionLayout`); a `noreturn` field adds no payload bytes. `tuples`: also as a
representation cast's operand (`modelLayout`). -/
def unionOffsets (types : Array Ty) (layouts : Array Layout) (tag : TyId) (fields : Array TyId)
    (errBits : Nat := 16) (tuples : Bool := false) : Option (Nat × Nat) := do
  let (ts, ta) ← (modelLayout types layouts tag errBits tuples).toOption
  let fs ← (fields.filter (!uninhabitedTy types ·)).mapM fun t =>
    (modelLayout types layouts t errBits tuples).toOption
  let (to, po, _, _) := unionLayout ts ta (fs.foldl (Nat.max · ·.1) 0) (fs.foldl (Nat.max · ·.2) 1)
  pure (to, po)

/-- An `undefined` part of a constant in memory: `size` bytes at byte `off`, or, with
`bits := some (o, n)`, the `n` bits at bit `o` of the integer that these bytes hold at the
profile's byte order. -/
structure UndefPart where
  off : Nat
  size : Nat
  bits : Option (Nat × Nat) := none

/-- The `undefined` bits `(offset, count)`, from bit `base`, of the constant `v` of the packable
type `tid` in its logical bit representation (`packedBits`, `Zig.Packed`): a packed struct's fields
from the lowest bit up, a packed union's field at bit 0, a vector's lane 0 lowest. `none` for a
constant of another shape. -/
partial def packedUndefBits (types : Array Ty) (tid : TyId) (v : Val) (base : Nat := 0) :
    Option (Array (Nat × Nat)) := do
  if v matches .undef _ then return #[(base, ← packedBits types tid)]
  if !v.hasNestedUndef then return #[]
  let fields (parts : Array (TyId × Val)) : Option (Array (Nat × Nat)) := do
    let mut out := #[]
    let mut off := base
    for (t, e) in parts do
      out := out ++ (← packedUndefBits types t e off)
      off := off + (← packedBits types t)
    return out
  match v, types[tid]? with
  | .agg _ elems, some (.struct _ "packed" fs) =>
    if elems.size != fs.size then none
    fields ((fs.map (·.2)).zip elems)
  | .agg _ elems, some (.vector n c) =>
    if elems.size < n then none
    fields ((elems.extract 0 n).map (c, ·))
  | .unionVal _ k e, some (.union _ "packed" none fs) => packedUndefBits types (← fs[k]?).2 e base
  | _, _ => none

/-- The `undefined` parts of the constant `v` of type `tid` in memory, from byte `base`: what a
store of `v`, or a global with the initial value `v`, leaves undefined, wherever the model's
encoding (`modelLayout`) puts it. An item of an array and a field of a struct, tuple or `extern`
union are at the exporter's offsets; the payload of an optional is at 0 (its flag, if it has one,
is defined), of an error union at `Zig.errUnionOffsetsW` (its code is defined) and of a tagged
union at `unionOffsets` (its tag is defined); a slice is its pointer and its length. A packed
struct, a packed union and a vector with bit-packed lanes are integers, so their parts are bits of
the bytes that hold these integers, which come first (`Zig.Packed.encodeOf`,
`Zig.Vec.packedEncOf`). `none` for an unknown layout, for a constant of a hand-written std model's
type, and for a packed constant that the profile stores extended at big endian
(`Dialect.packedExt`, Zig 0.17), whose padding depends on the value: Zig 0.16 and later export a
packed constant as its backing integer, without an `undefined` part. -/
partial def undefParts (dialect : Dialect) (types : Array Ty) (layouts : Array Layout) (tid : TyId)
    (v : Val) (base : Nat := 0) : Option (Array UndefPart) := do
  let errBits := dialect.errorSetBits
  let layout (t : TyId) : Option (Nat × Nat) := (modelLayout types layouts t errBits).toOption
  let recur (t : TyId) (v : Val) (off : Nat) := undefParts dialect types layouts t v (base + off)
  -- The parts at the bits `ranges` of the `n`-bit integer that starts here.
  let inInteger (n : Nat) (ranges : Array (Nat × Nat)) : Array UndefPart :=
    (ranges.filter (·.2 != 0)).map fun r => { off := base, size := (n + 7) / 8, bits := some r }
  if v matches .undef _ then
    let (size, _) ← layout tid
    return if size == 0 then #[] else #[{ off := base, size }]
  if !v.hasNestedUndef then return #[]
  match v, types[tid]? with
  | .agg _ elems, some (.vector n c) =>
    if elems.size < n then none
    let lanes := (elems.extract 0 n).zipIdx.filter fun (e, _) => e.isUndef
    let (l, some ty) := (layouts[tid]?.getD {}, types[c]?) | none
    if l.stridedLanes && !(l.vecStride? matches some (.x86 _) && ty == .bool) then
      let (size, _) ← layout c
      return lanes.map fun (_, k) => { off := base + k * size, size }
    let w ← packedBits types c
    let order := if dialect.bigEndian then .big else .little
    return inInteger (n * w) (lanes.map fun (_, k) => (Zig.laneBitOf order n w k, w))
  | .agg .., some (.struct _ "packed" _) | .unionVal .., some (.union _ "packed" none _) =>
    if dialect.packedExt then none
    return inInteger (← packedBits types tid) (← packedUndefBits types tid v)
  | .agg _ elems, _ =>
    let parts ← aggParts? types layouts tid elems.size
    if parts.size != elems.size then none
    (elems.zip parts).foldlM (init := #[]) fun acc (e, t, o) => (acc ++ ·) <$> recur t e o
  | .optSome _ e, some (.optional c) => recur c e 0
  | .errUnionOk _ e, some (.errorUnion _ payload) =>
    let (size, align) ← layout payload
    recur payload e (Zig.errUnionOffsetsW errBits size align).2
  | .unionVal _ k e, some (.union _ kind tag? fields) =>
    let (_, t) ← fields[k]?
    match kind, tag? with
    | "extern", none => recur t e 0
    | _, some tag => recur t e (← unionOffsets types layouts tag (fields.map (·.2)) errBits).2
    | _, none => none
  | .sliceConst _ p n, some (.ptr "slice" ..) =>
    let word := (layouts[tid]?.getD {}).ptrBytes
    let item (v : Val) (off : Nat) : Option (Array UndefPart) :=
      if v.isUndef then some #[{ off := base + off, size := word }]
      else if v.hasNestedUndef then none else some #[]
    return (← item p 0) ++ (← item n word)
  | _, _ => none

/-- An optional with a flag byte after its payload (`Zig.Bytes.option`): its payload type. A null
that is a value of the payload's own bytes (a pointer, an error code) has none. -/
def flaggedOptional? (types : Array Ty) (layouts : Array Layout) (id : TyId) : Option TyId :=
  match types[id]? with
  | some (.optional c) => match types[c]? with
    | some (.ptr ..) => if nullablePtrTy types layouts c then some c else none
    | some (.errorSet _) | some .noreturn | none => none
    | some _ => if uninhabitedTy types c then none else some c
  | _ => none

/-- The payload type of the error union `id`, with its size, alignment and offset, and the offset
of the code. -/
def errUnionPart? (types : Array Ty) (layouts : Array Layout) (errBits : Nat) (id : TyId) :
    Option (TyId × Nat × Nat × Nat × Nat) := do
  let some (.errorUnion _ c) := types[id]? | none
  if uninhabitedTy types c then none
  let (size, align) ← (modelLayout types layouts c errBits).toOption
  let (eo, po) := Zig.errUnionOffsetsW errBits size align
  some (c, size, align, po, eo)

/-- Field `k` of the struct (not `packed`), tuple or union (not `packed`) `id`: its type and byte
offset. -/
def fieldPart? (types : Array Ty) (layouts : Array Layout) (errBits : Nat) (id : TyId) (k : Nat) :
    Option (TyId × Nat) :=
  match types[id]? with
  | some (.struct _ _ fields) => do (← aggParts? types layouts id fields.size)[k]?
  | some (.tuple fields) => do (← aggParts? types layouts id fields.size)[k]?
  | some (.union _ kind tag? fields) => do
    if kind == "packed" then none
    let (_, t) ← fields[k]?
    match tag? with
    | some tag => pure (t, (← unionOffsets types layouts tag (fields.map (·.2)) errBits).2)
    | none => pure (t, 0)
  | _ => none

/-- The item type, item count (a sentinel included) and item size of the array `id`. -/
def itemPart? (types : Array Ty) (layouts : Array Layout) (id : TyId) :
    Option (TyId × Nat × Nat) := do
  let some (.array n c sentinel) := types[id]? | none
  some (c, if sentinel then n + 1 else n, ← (layouts[c]?).bind (·.size))

/-- The value that the op makes of its operands, as a constant of type `ty` with the operands in
it: an optional, an error union, a union, a struct, tuple or array. -/
def Op.madeValue? (op : Op) (ty : TyId) : Option Val :=
  match op with
  | .wrapOptional a => some (.optSome ty a)
  | .wrapErrPayload a => some (.errUnionOk ty a)
  | .unionInit k a => some (.unionVal ty k a)
  | .aggregateInit elems => some (.agg ty elems)
  | _ => none

/-- The operands that are instructions in the value `v` that an op makes (`Op.madeValue?`), with
their types and byte offsets; `none` if one has no byte offset (a vector's lane). -/
def madeParts? (types : Array Ty) (layouts : Array Layout) (errBits : Nat) (v : Val) :
    Option (Array (InstId × TyId × Nat)) :=
  let part (e : Val) (at? : Option (TyId × Nat)) : Option (Array (InstId × TyId × Nat)) :=
    match e with
    | .inst x => at?.map fun (t, o) => #[(x, t, o)]
    | _ => some #[]
  match v with
  | .optSome ty e => part e ((flaggedOptional? types layouts ty).map (·, 0))
  | .errUnionOk ty e => part e ((errUnionPart? types layouts errBits ty).map fun (c, _, _, po, _) => (c, po))
  | .unionVal ty k e => part e (fieldPart? types layouts errBits ty k)
  | .agg ty elems =>
    let parts := (aggParts? types layouts ty elems.size).getD #[]
    elems.zipIdx.foldlM (init := #[]) fun acc (e, k) => (acc ++ ·) <$> part e parts[k]?
  | _ => none

/-- A `@bitCast` between a packed struct or union and another packed struct or union, a float or a
`bool` of the same bit size (every Zig version: both sides are their bits, `Zig.Packed`). An
integer side keeps its own rules (`Zig.Packed.ofBits?`/`toBits`, `Zig.PackedU`). -/
def packedScalarCast (types : Array Ty) (src dst : TyId) : Bool :=
  let packedAgg (t : TyId) : Bool := match types[t]? with
    | some (.struct _ "packed" _) | some (.union _ "packed" none _) => true
    | _ => false
  let scalar (t : TyId) : Bool := match types[t]? with
    | some (.float _) | some .bool => true
    | _ => packedAgg t
  src != dst && (packedAgg src || packedAgg dst) && scalar src && scalar dst &&
    (packedBits types src).isSome && packedBits types src == packedBits types dst

/-- The storage type `id` holds an integer with padding bits (`fillsAbiSize` fails) that its
`Zig.Enc` encoding stores as an integer: itself, an enum's tag, or such an item, payload or
field (not behind a pointer; packed types are bit-packed, not stored per item), or a vector
lane (an element-stride vector stores each lane as the integer).
`fuel` bounds the walk (`validateTypeGraph` rejects cycles that are not behind a pointer). -/
partial def storesPaddedInt (types : Array Ty) (layouts : Array Layout) (id : TyId)
    (fuel : Nat := types.size) : Bool :=
  if fuel == 0 then false else
  let go (c : TyId) := storesPaddedInt types layouts c (fuel - 1)
  match types[id]? with
  | some (.int ..) => !fillsAbiSize types layouts id
  | some (.enum _ tag _ _) => go tag
  | some (.array _ c _) | some (.optional c) | some (.future c) => go c
  -- A vector's lanes are stored as the integer is only at an element stride
  -- (`Layout.stridedLanes`: the C or the self-hosted x86_64 backend). Bit-packed (LLVM) lanes have
  -- no padding bits; any other vector layout is `modelLayout`'s to decide (it rejects non-byte and
  -- ABI-padded lanes without `packedLanes`).
  | some (.vector _ c) => (layouts[id]?.any (·.stridedLanes)) && go c
  | some (.errorUnion _ p) => go p
  | some (.struct _ layout fields) => layout != "packed" && fields.any (go ·.2)
  | some (.union _ layout _ fields) => layout != "packed" && fields.any (go ·.2)
  | some (.tuple fields) => fields.any go
  | _ => false

/-- The type `id` has no runtime bits (Zig lowers an error union with such a payload to the error
integer itself): the exporter's ABI size is 0 (the model's where the exporter has none), or it is
`noreturn`. -/
def zeroBitPayload (types : Array Ty) (layouts : Array Layout) (id : TyId) : Bool :=
  uninhabitedTy types id || ((layouts[id]?.bind (·.size)).orElse fun _ => modelSize? types layouts id) == some 0

/-- Zig represents the type `id` as the error integer without it being an error set: a `?E` (an
optional of an error set) or an `E!T` whose `T` has no runtime bits (`zeroBitPayload`). -/
def errIntRepr (types : Array Ty) (layouts : Array Layout) (id : TyId) : Bool :=
  match types[id]? with
  | some (.optional c) => (types[c]? matches some (.errorSet _))
  | some (.errorUnion _ p) => zeroBitPayload types layouts p
  | _ => false

/-- The type `id` holds in memory a value of an `errIntRepr` type, as itself or as an array item,
optional or error-union payload, struct, union or tuple field, vector lane or future result
(`Dialect.errIntReprUndefined`). `fuel` bounds the walk. -/
partial def storesErrIntRepr (types : Array Ty) (layouts : Array Layout) (id : TyId)
    (fuel : Nat := types.size) : Bool :=
  if fuel == 0 then false else
  errIntRepr types layouts id ||
  let go (c : TyId) := storesErrIntRepr types layouts c (fuel - 1)
  match types[id]? with
  | some (.optional c) | some (.errorUnion _ c) => go c
  | some (.array _ c _) | some (.vector _ c) | some (.future c) => go c
  | some (.struct _ _ fields) | some (.union _ _ _ fields) => fields.any (go ·.2)
  | some (.tuple fields) => fields.any go
  | _ => false

/-! ## Zig ≤0.16 representation casts (`docs/aggregate-casts.md`) -/

/-- An aggregate whose ≤0.16 `@bitCast` is a representation cast: an array (with its sentinel,
which is the last item of the value and of the memory image), an `extern` struct, an `extern`
union. -/
def reprAggregate (types : Array Ty) (id : TyId) : Bool :=
  match types[id]? with
  | some (.array ..) | some (.struct _ "extern" _) | some (.union _ "extern" none _) => true
  | _ => false

/-- A single (non-slice) pointer type that cannot hold address zero, and its optional. -/
def singlePtrTy (types : Array Ty) (layouts : Array Layout) (id : TyId) : Bool :=
  match types[id]? with
  | some (.ptr size _ _) => size != "slice" && !nullablePtrTy types layouts id
  | _ => false

def optSinglePtrTy (types : Array Ty) (layouts : Array Layout) (id : TyId) : Bool :=
  match types[id]? with
  | some (.optional c) => singlePtrTy types layouts c
  | _ => false

/-- Zig 0.16.0's `Type.bitSize` of a type with a guaranteed in-memory layout (`src/Type.zig`):
an `extern` struct or union is its ABI size in bits; an array has `(len-1)·8·@sizeOf(E) +
@bitSizeOf(E)` bits (its trailing padding is dropped, padding between items counts), `len`
counting a sentinel (`lenIncludingSentinel`: the sentinel is an item of the memory image, and
of the model's value). `void` has no bits. A vector of integer, float or `bool` lanes has
`len·@bitSizeOf(lane)` bits: the LLVM backend's memory image packs the lanes without padding
(`Zig.Vec.packedEnc`, L09). A packed struct or union is its backing integer.

Otherwise the error names the part that keeps the cast outside the subset: a type without a
guaranteed layout (`auto` struct, tagged union, slice, tuple), which `@bitCast` rejects; error
storage; an optional; a pointer or optional pointer at any depth (the model's pointer bytes
carry provenance and are not integer bits, so a pointer-bearing representation cast fails
closed).

`autoItems` (Zig 0.14.1 and 0.15.2, `ZigVersion.bitCastAutoItems`): Sema checks only the outer
types, so an *array item* may be an `auto` struct or a tagged union; its bits are its ABI size
(`Type.bitSize` of a non-packed container) and its memory image is the exporter's layout, the
tag included (`compile-errors/README.md` in `tests/roadmap/packed-casts`). So may a
non-pointer optional, whose bits are its ABI size: the payload (any item type above), a flag
byte, padding (`Zig.Enc.optionRepr`). So may a tuple: its bits are its ABI size, its memory image
the exporter's layout, the tuple rule (`Zig.Enc.tupleCons`, `tupleLayoutError?`).

The cast's own dictionaries (`emitStorageEnc`'s `reprOpt`) decode an item, an optional's or an
error union's payload, the fields of a tuple (`Zig.Enc.tupleCons`) and of an `auto` struct
(`Zig.Enc.record`, the struct's instance at the cast's field dictionaries) and the payloads of a
tagged union (`Zig.Enc.tagged`, the union's instance at the cast's payload dictionaries), at any
depth: such a payload or field may be whatever an item may be. An `extern` container's field is
decoded by the container's registered instance: `inField`, at any depth below it. An optional
there stays outside, since that encoding decodes it, not the cast's flag rule.

So may error storage (`autoItems`): an error set (`anyerror` too), an error union or an optional
of either, wherever the cast's dictionaries decode it. Its bytes are the error integer holding the
error's code in the compilation's numbering (`ZigLean/Mem/ErrRepr.lean`), so the cast needs that
numbering (`errTable`: the exporter's `error-table.air2lean`) and an error integer without padding
bits (`errBits` = 8 · its ABI size: 8, 16 or 32; which bits a load reads of a padded one, a `u10`
or a `u24`, is the backend's). Below an `extern` field (`inField`) it stays outside: the
container's own encoding stores errors symbolically. The exporter's error-table trigger
(`holdsErrors` in `zig-patch/air-json/json.zig`) follows the same edges. -/
partial def reprBitSize (types : Array Ty) (layouts : Array Layout) (id : TyId)
    (autoItems : Bool := false) (inField : Bool := false) (errBits : Nat := 16)
    (errTable : Bool := false) : Except String Nat := do
  let sizeOf (t : TyId) : Except String Nat :=
    match layouts[t]?.bind (·.size) with
    | some s => pure s
    | none => throw s!"a type without a layout in the AIR file (type {t})"
  let recur (t : TyId) := reprBitSize types layouts t autoItems inField errBits errTable
  let field (t : TyId) := reprBitSize types layouts t autoItems (inField := true) errBits errTable
  let some ty := types[id]? | throw s!"an unknown type (type {id})"
  match ty with
  | .struct _ "auto" fields | .union _ _ (some _) fields =>
    if !autoItems then
      throw s!"an `auto` struct or tagged union (type {id}; without a guaranteed in-memory \
        layout; Zig 0.14.1 and 0.15.2 accept an array of them, Sema rejects it from Zig 0.16.0)"
    else do
      -- Its bits are its ABI size, its memory image the exporter's layout. A struct's fields and a
      -- tagged union's payloads are decoded by the cast's dictionaries (`Zig.Enc.record`,
      -- `Zig.Enc.tagged`), so they take its own context.
      for (_, t) in fields do let _ ← recur t
      (8 * ·) <$> sizeOf id
  | .int _ bits | .float bits => pure bits
  | .bool => pure 1
  | .void => pure 0
  | .enum _ tag _ _ => recur tag
  | .struct _ "packed" _ | .union _ "packed" none _ =>
    match packedBits types id with
    | some bits => pure bits
    | none => throw s!"a packed struct or union without a modelled backing integer (type {id})"
  | .struct _ "extern" fields | .union _ "extern" none fields =>
    for (_, t) in fields do let _ ← field t
    (8 * ·) <$> sizeOf id
  | .array len child sentinel =>
    let eb ← recur child
    let es ← sizeOf child
    let count := len + if sentinel then 1 else 0
    pure (if count == 0 then 0 else (count - 1) * 8 * es + eb)
  | .vector len child =>
    match types[child]? with
    | some (.int _ bits) | some (.float bits) =>
      -- At an element stride (`Layout.stridedLanes`) the image is the lanes' bits only if each
      -- lane fills its ABI size; a `u9` or `f80` lane is followed by padding there.
      if (layouts[id]?.any (·.stridedLanes)) && !fillsAbiSize types layouts child then
        throw s!"a vector of lanes with padding at an element stride (the self-hosted x86_64 or \
          the C backend; type {id}; its image is not its lanes' bits)"
      pure (len * bits)
    -- The C backend's `bool` lane is a whole byte (`Zig.VecStride.array`); elsewhere a bit.
    | some .bool => pure (if layouts[id]?.any (·.arrayLanes) then 8 * len else len)
    | _ => throw s!"a vector of a lane type other than an integer, a float or `bool` (type {id})"
  | .tuple fields =>
    if !autoItems then
      throw s!"a tuple (type {id}; no guaranteed in-memory layout; Zig 0.14.1 and 0.15.2 \
        accept an array of tuples, Sema rejects it from Zig 0.16.0)"
    else do
      -- An item, an item's payload or a field of one (0.14.1/0.15.2): its bits are its ABI
      -- size, its memory image the exporter's layout (`Zig.Enc.tupleCons`), padding undefined.
      -- Its fields take its own context, as a struct's do (see above).
      for t in fields do let _ ← recur t
      let _ ← modelLayout types layouts id errBits (reprCast := true)
      (8 * ·) <$> sizeOf id
  | .errorSet _ | .errorUnion .. =>
    if !autoItems then
      throw s!"error storage (type {id}; Zig 0.14.1 and 0.15.2 accept an array of errors, Sema \
        rejects it from Zig 0.16.0)"
    else if inField then
      throw s!"error storage in an `extern` field (type {id}; the \
        container's own encoding stores errors symbolically, not as the compilation's error \
        codes)"
    else if !errTable then
      throw s!"error storage (type {id}) without the compilation's error numbering (its bytes \
        are the error codes; `error-table.air2lean`, written by the patched exporter for such a \
        cast, docs/air-json.md §Error table)"
    else if errBits != 8 * Zig.intSize errBits then
      throw s!"error storage (type {id}) with a {errBits}-bit error integer (`--error-limit`): \
        which of its padding bits a load reads is the backend's"
    else do
      -- An error union's payload is decoded by the cast's dictionary, as an optional's is.
      if let .errorUnion _ payload := ty then let _ ← recur payload
      (8 * ·) <$> sizeOf id
  | .ptr .. => throw s!"a pointer or slice (type {id}; the model's pointer bytes carry \
      provenance, not integer bits)"
  | .optional child =>
    if types[child]? matches some (.ptr ..) then
      throw s!"a pointer in an optional (type {id}; the model's pointer bytes carry \
        provenance, not integer bits)"
    else if !autoItems then
      throw s!"an optional (type {id}; no guaranteed in-memory layout; Zig 0.14.1 and 0.15.2 \
        accept an array of optionals, Sema rejects it from Zig 0.16.0)"
    else if inField then
      throw s!"an optional in an `extern` field (type {id}; the \
        cast's flag rule covers an optional that the cast's own dictionaries decode, not one \
        that the container's own encoding decodes)"
    else do
      -- An item on 0.14.1/0.15.2: the payload at offset 0, the flag byte at the payload's
      -- size, padding to its alignment (`Zig.Enc.optionRepr`); `Type.bitSize` is the ABI size.
      -- The flag's offset is pinned by the exporter's payload and optional layouts. An optional
      -- error set (`?E`) has no flag: null is code 0, and its layout is the error integer's.
      let _ ← recur child
      let agrees (t : TyId) : Except String Bool := do
        let (s, a) ← modelLayout types layouts t errBits (reprCast := true)
        pure (layouts[t]?.map (fun l => (l.size, l.align)) == some (some s, some a))
      unless (← agrees child) && (← agrees id) do
        throw s!"an optional (type {id}) whose layout in the AIR file is not its payload's, \
          a flag byte and padding"
      (8 * ·) <$> sizeOf id
  | _ => throw s!"a type without a guaranteed in-memory layout (type {id}: a type Sema rejects \
      in a `@bitCast`)"

def isVectorTy (types : Array Ty) (id : TyId) : Bool :=
  match types[id]? with | some (.vector ..) => true | _ => false

/-- `[n]T` ↔ `@Vector(n, T)` (same item type, no sentinel): `some true` from the array,
`some false` to it. Up to 0.16.0 this `@bitCast` is lane `i` = item `i` for every item type
(Zig 0.16.0's LLVM `bitCast`: a vector store/load for whole-byte items, otherwise one
`extractelement`/`insertelement` per item), so it is translated lane-wise, not through the
memory images (an item `u24` has a padding byte in the array, none in the vector). -/
def vectorLaneCast? (types : Array Ty) (src dst : TyId) : Option Bool :=
  match types[src]?, types[dst]? with
  | some (.array n a false), some (.vector m b) => if n == m && a == b then some true else none
  | some (.vector m b), some (.array n a false) => if n == m && a == b then some false else none
  | _, _ => none

/-- A ≤0.16 `@bitCast` (`ZigVersion.BitCast.memory`: up to 0.16.0 `@bitCast` reinterprets the
in-memory representation; 0.17.0 changed it to the logical bit order) from `src` to `dst` that the
representation cast (`Zig.reprCast`) translates: different types, an array, `extern` struct or
`extern` union on at least one side, or a vector on at least one side except the lane-wise
`[n]T` ↔ `@Vector(n, T)` (`vectorLaneCast?`). The checker then requires both sides to have a
`reprBitSize` and equal ones. -/
def reprCastApplies (bitCast : ZigVersion.BitCast) (types : Array Ty) (src dst : TyId) : Bool :=
  bitCast == .memory && src != dst &&
    (reprAggregate types src || reprAggregate types dst ||
      ((isVectorTy types src || isVectorTy types dst) && (vectorLaneCast? types src dst).isNone))

/-- The type `id` can be in memory: the model encodes it, with the exporter's size and alignment.
`reprCast`: the operand or result of a representation cast (`modelLayout`). -/
def checkMemTy (fnName : String) (types : Array Ty) (layouts : Array Layout) (line : Nat)
    (id : TyId) (errBits : Nat := 16) (reprCast : Bool := false) : Except String Unit := do
  -- Zig rejects `*noreturn`; an access of `noreturn` itself would read or write a value that
  -- does not exist (only `?noreturn`, `E!noreturn` and union variants hold it, as no bytes).
  if uninhabitedTy types id then
    throw s!"{fnName}: near line {line}: an access of a `noreturn` value in memory: the type has \
      no values"
  match modelLayout types layouts id errBits reprCast with
  | .error e =>
    throw s!"{fnName}: near line {line}: a value in memory is outside the subset: {e}"
  | .ok (s, a) =>
    match layouts[id]? with
    | some { size := some s', align := some a', .. } =>
      unless s == s' && a == a' do
        throw s!"{fnName}: near line {line}: the memory model gives type {id} size {s} and \
          alignment {a}, the compiler {s'} and {a'}"
    | _ => throw s!"{fnName}: near line {line}: type {id} has no layout in the AIR file"

/-- The child type of the pointer type `id`. -/
def ptrChild (types : Array Ty) (id : TyId) : Option TyId :=
  match types[id]? with
  | some (.ptr _ _ c) => some c
  | _ => none

/-- The pointee of a pointer or of an optional pointer. -/
def ptrOrOptChild (types : Array Ty) (id : TyId) : Option TyId :=
  match types[id]? with
  | some (.optional child) => ptrChild types child
  | _ => ptrChild types id

/-- The `slice` results whose sentinel a Sema check compares (`slice_elem_val` or
`ptr_elem_val` of the slice, in the `cmp_eq` of a `sentinelMismatch` safety check,
`Inst.safetyCheck?`). Only these sentinel slicings may lack an exported sentinel value: the
check panics before the model needs one. -/
def sentinelCheckedSlices (insts : Array Inst) : Array InstId :=
  let opOf (v : Val) : Option Op := match v with
    | .inst id => (insts.find? (·.id == id)).map (·.op)
    | _ => none
  let itemOf (v : Val) : Option InstId := match opOf v with
    | some (.sliceElemVal (.inst s) _) | some (.ptrElemVal (.inst s) _) => some s
    | _ => none
  (safetyChecks "sentinelMismatch" insts).flatMap fun check => match opOf check.ok with
    | some (.cmp .eq a b) => #[itemOf a, itemOf b].filterMap id
    | _ => #[]

/-- What the condition of an `exactDivisionRemainder` safety check compares
(`Sema.zirDivExact`). -/
inductive ExactDivisionCheck where
  /-- `r == floor(r)` of the `div_trunc` `r`: a float `@divExact`. Only a `floor` of a float
  reaches this shape, so `r` is a float division. -/
  | float (quotient : InstId)
  /-- Any other `cmp_eq`, of `a` with something. An integer `@divExact` compares its `rem` with
  zero, and its check is all there is to it. -/
  | compare (a : Val)
  /-- Not a comparison for equality. -/
  | unknown

/-- The `exactDivisionRemainder` safety checks of a function (`Inst.safetyCheck?`), each as
its handler call and what its condition compares: `ok = cmp_eq(…)`, for a vector the
`reduce(And)` of a `cmp_vector` `eq`. -/
def exactDivisionChecks (insts : Array Inst) : Array (InstId × ExactDivisionCheck) :=
  let byId : Std.HashMap InstId Inst := insts.foldl (fun m i => m.insert i.id i) {}
  let opOf (v : Val) : Option Op := match v with
    | .inst id => byId[id]?.map (·.op)
    | _ => none
  let isFloorOf (f : Val) (r : InstId) : Bool := match opOf f with
    | some (.floatRound .floor (.inst r')) => r' == r
    | _ => false
  let kind (cmp : Val) : ExactDivisionCheck := match opOf cmp with
    | some (.cmp .eq a f) => match a, opOf a with
      -- The truncated quotient compared with its own floor.
      | .inst r, some (.div .divTrunc ..) => if isFloorOf f r then .float r else .compare a
      | _, _ => .compare a
    | _ => .unknown
  (safetyChecks "exactDivisionRemainder" insts).map fun check =>
    (check.call, kind <| match opOf check.ok with
      | some (.reduce .and v) => v
      | _ => check.ok)

/-- The `div_trunc`s that lower a float `@divExact` with safety on (`exactDivisionChecks`).
Their check only catches a NaN quotient, so the emitter lowers each with
`Zig.Float.divExactTrunc`, which makes every other inexact quotient `.illegal`
(`docs/illegal-behavior.md`). The checker rejects a call of the handler that is not a check
of a known kind (`CheckCtx.checkExactDivisionCall`), so no float `@divExact` is translated
without it. -/
def exactFloatDivs (insts : Array Inst) : Array InstId :=
  (exactDivisionChecks insts).filterMap fun
    | (_, .float r) => some r
    | _ => none

structure CheckCtx where
  fnName : String
  types : Array Ty
  layouts : Array Layout
  /-- The function's version and target facts (`Func.dialect`): the error width, the
  `@bitCast` semantics and the asm allowlist's architecture read it. `none` in bare contexts,
  which have 16-bit errors, no architecture and reject representation casts. -/
  dialect : Option Dialect := none
  /-- The type of each instruction. -/
  instTys : Array (InstId × TyId)
  /-- The places of non-escaping `alloc`s (`Air2Lean/Memory.lean`). -/
  places : Array InstId
  /-- Provenance before escape lowering, for bounded local parent recovery. -/
  localRoots : Array (InstId × InstId) := #[]
  localPaths : Array (InstId × Array LocalPathStep) := #[]
  /-- Internal summaries populated by `check` only after all nested IDs are unique.
  Bare/public checker contexts default to the uncached path. -/
  tryErrorExits : Std.HashMap InstId Bool := {}
  /-- `--device-contract` (L13): integer volatile loads and stores, and the declared
  `asm volatile`, are device events. -/
  device : Option DeviceContract := none
  /-- The sentinel slices that a Sema `sentinelMismatch` check reads (`sentinelCheckedSlices`). -/
  sentinelChecked : Array InstId := #[]
  /-- The function's `exactDivisionRemainder` safety checks (`exactDivisionChecks`). -/
  exactDivisionChecks : Array (InstId × ExactDivisionCheck) := #[]
  /-- `Func.allocatorModel` (`--allocator-model`). -/
  allocatorModel : AllocatorModel := .std
  /-- `Func.ioModel` (`--io-model`). -/
  ioModel : IoModel := .std
  /-- `Func.errorTable`: the compilation's error numbering, if the exporter wrote one. -/
  errorTable : Option (Array String) := none

/-- The compilation's error numbering is present and fits the `bits`-bit error integer: every
integer/error cast and errors_len check needs it (L10, `docs/air-json.md` §Error table). -/
def checkErrorTable (fnName : String) (table : Option (Array String)) (bits : Nat) (what : String) :
    Except String Unit := do
  let some names := table
    | throw s!"{fnName}: {what} needs the compilation's error numbering, which the AIR export \
        lacks (`error-table.air2lean`, written by the patched compiler after analysis; \
        docs/air-json.md §Error table)"
  unless names.size ≤ Zig.errCapacity bits do
    throw s!"{fnName}: the error numbering has {names.size} errors, more than the \
      {Zig.errCapacity bits} codes of the {bits}-bit error integer"

/-- The profile's `error_set_bits` (`Dialect.errorSetBits`); 16 in a bare context. -/
def CheckCtx.errBits (cx : CheckCtx) : Nat := (cx.dialect.map (·.errorSetBits)).getD 16

/-- The function's `@bitCast` semantics (`Dialect.bitCast`). Up to 0.16.0 it reinterprets
memory (`reprCastApplies`); from 0.17.0 it uses the logical bit order
(`Air2Lean/BitCast.lean`). `none` in a bare context, which then rejects representation casts. -/
def CheckCtx.bitCast (cx : CheckCtx) : Option ZigVersion.BitCast := cx.dialect.map (·.bitCast)

/-- `Dialect.arch`, for the asm allowlist (`Air2Lean/AsmAllowlist.lean`); empty in a bare
context. -/
def CheckCtx.targetArch (cx : CheckCtx) : String := (cx.dialect.map (·.arch)).getD ""

/-- The type of the `void` constant, which carries no type id (`Val.constTy?`): the `void`
type of the table. -/
def voidConstTy? (types : Array Ty) (v : Val) : Option TyId :=
  if v matches .void then types.findIdx? (· == .void) else none

def CheckCtx.valTy? (cx : CheckCtx) (v : Val) : Option TyId :=
  match v with
  | .inst p => (cx.instTys.find? (·.1 == p)).map (·.2)
  | v => v.constTy?

/-- The type of `v`'s lanes: a vector's element type, else `v`'s own type. -/
def CheckCtx.laneTy? (cx : CheckCtx) (v : Val) : Option Ty :=
  (cx.valTy? v).bind fun t => match cx.types[t]? with
    | some (.vector _ c) => cx.types[c]?
    | other => other

def CheckCtx.fail {α : Type} (cx : CheckCtx) (line : Nat) (msg : String) : Except String α :=
  throw s!"{cx.fnName}: near line {line}: {msg}"

/-- `what` makes a value of type `ty` from its items alone (`aggregate_init`, an array `splat`):
an array with a sentinel then needs the sentinel's value (`arraySentinel?`), the value's last item
(`Emit.lean` appends it). An export without it, or a pointer sentinel, is rejected. -/
def CheckCtx.needSentinelValue (cx : CheckCtx) (line : Nat) (what : String) (ty : TyId) :
    Except String Unit := do
  if arraySentinel? cx.types cx.layouts ty matches some none then
    cx.fail line s!"{what} of a sentinel-terminated array needs the sentinel's value, which this \
      AIR export does not carry ('sentinel_value': only integer, float, bool, enum, error and null \
      sentinels, docs/air-json.md)"

/-- The pointee type of the pointer `ptr`. -/
def CheckCtx.pointee? (cx : CheckCtx) (ptr : Val) : Option Ty :=
  ((cx.valTy? ptr).bind (ptrChild cx.types)).bind (cx.types[·]?)

/-- `ptr` carries an item count: a slice, or a single pointer to an array (`withVector`: or a
vector). `Emit.lean`'s `FCtx.itemsOf` reads the count from it. A many-pointer to arrays
(`[*][4]u8`) has none: its items are the arrays. -/
def CheckCtx.hasLength (cx : CheckCtx) (ptr : Val) (withVector : Bool := true) : Bool :=
  match (cx.valTy? ptr).bind (cx.types[·]?), cx.pointee? ptr with
  | some (.ptr "slice" ..), _ | some (.ptr "one" ..), some (.array ..) => true
  | some (.ptr "one" ..), some (.vector ..) => withVector
  | _, _ => false

/-- Field `idx` of the type `c` has a known offset: `Emit.lean`'s `FCtx.fieldOffsetIn` reads it,
and an unknown one would be offset 0, a silent `pure p`. -/
def CheckCtx.fieldKnown (cx : CheckCtx) (c : TyId) (idx : Nat) : Bool :=
  let offset := (cx.layouts[c]?.bind (·.offsets[idx]?)).isSome
  match cx.types[c]? with
  | some (.struct _ "packed" fs) | some (.union _ _ _ fs) => idx < fs.size
  | some (.struct _ _ fs) => idx < fs.size && offset
  | some (.tuple fs) => idx < fs.size && offset
  | _ => offset

/-- The number of fields that the model's *value* of the type `c` has: a struct, a union and a
tuple are their fields (`Emit.lean`'s `structFieldName`, `unionField?` and record literals).
Every other type has none. In particular a handle of a hand-written std model (`Ty.allocator`,
`Ty.thread`, `Ty.io`, `Ty.ioGroup`, `Ty.future`) is one whole value there (`Zig.Allocator`, `Zig.Io`, …,
without the native fields), so `a.ptr`, `io.vtable`, `f.result` and a literal
`Allocator{ .ptr = …, .vtable = … }` have no translation: the projection or record that the
emitter would write does not type in Lean. A field *pointer* into memory is an address and is
not concerned (`fieldKnown`); what a load through it reads is the decoder's business
(`docs/architecture-audit/model-handle-bytes.md`). -/
def valueFields? (types : Array Ty) (c : TyId) : Option Nat :=
  match types[c]? with
  | some (.struct _ _ fs) | some (.union _ _ _ fs) => some fs.size
  | some (.tuple fs) => some fs.size
  | _ => none

/-- `op` (a `struct_field_val`, a `struct_field_ptr` into a local held as a Lean value, an
`aggregate_init`) uses field `idx` of a value of type `c?`: the value must have that field
(`valueFields?`). -/
def CheckCtx.valueField (cx : CheckCtx) (line : Nat) (op : String) (c? : Option TyId)
    (idx : Nat) : Except String Unit := do
  let some c := c? | cx.fail line s!"`{op}` of a value without a known type"
  match valueFields? cx.types c with
  | some n => unless idx < n do cx.fail line s!"`{op}` field index {idx} is out of range"
  | none =>
    let handle := match cx.types[c]? with
      | some .allocator => " (`std.mem.Allocator`)"
      | some .thread => " (`std.Thread`)"
      | some .io => " (`std.Io`)"
      | some .ioGroup => " (`std.Io.Group`)"
      | some (.future _) => " (`std.Io.Future`)"
      | _ => ""
    cx.fail line s!"`{op}` of a value of type {c}{handle}, which has no fields in the model: \
      only a struct, a union or a tuple has; a handle of a hand-written std model is one whole \
      value without the native fields (docs/std-models.md §Opaque std handles), so reading, \
      addressing or building it by field is outside the subset"

/-- The lane count and lane type of a vector-typed value. -/
def CheckCtx.vectorOf? (cx : CheckCtx) (v : Val) : Option (Nat × TyId) :=
  match (cx.valTy? v).bind (cx.types[·]?) with
  | some (.vector len lane) => some (len, lane)
  | _ => none

/-- The pointer type of `ptr`, a pointer that is not a place, with its `ptr_align`. -/
def CheckCtx.memPtrTy (cx : CheckCtx) (line : Nat) (ptr : Val) : Except String TyId := do
  let some pty := cx.valTy? ptr
    | cx.fail line "access through a value that is not a pointer"
  let some (.ptr ..) := cx.types[pty]?
    | cx.fail line "access through a value that is not a pointer"
  -- The access alignment is the pointer type's `align(N)`: no default.
  if (cx.layouts[pty]?.bind (·.ptrAlign)).isNone then
    cx.fail line s!"pointer type {pty} has no `ptr_align` in the AIR file"
  pure pty

/-- A memory access through `ptr` (not a place): the pointee must be a type the model encodes. -/
def CheckCtx.memAccess (cx : CheckCtx) (line : Nat) (ptr : Val) : Except String Unit := do
  if let .inst p := ptr then
    if cx.places.contains p then return
  let pty ← cx.memPtrTy line ptr
  checkMemTy cx.fnName cx.types cx.layouts line ((ptrChild cx.types pty).get!) cx.errBits

/-- Is `ty` a bit-pointer type whose AIR file has no `vector_index`? -/
def unverifiedBitPtrTy (layouts : Array Layout) (ty : TyId) : Bool :=
  (layouts[ty]?.getD {}).unverifiedBitPtr

/-- The rejection of an unverified bit-pointer that the function did not make. An export without
`vector_index` gives a lane pointer (`*align(2:0:4:2) u9`) the same type entry as a packed field
pointer, so only a `struct_field_ptr` of a packed struct or union is known to be a packed field
pointer: a parameter, a constant, or any other instruction result (a load, a call, a cast) is
rejected. -/
def unverifiedBitPtrError (fnName : String) (line : Nat) (what : String) : String :=
  s!"{fnName}: near line {line}: {what} is a bit-pointer without `vector_index` in the AIR file; \
    it may point to a vector lane (only a packed field pointer made by `struct_field_ptr` is \
    accepted; re-export with the current exporter)"

/-- The rule of `unverifiedBitPtrError` for the result of `op`, of type `ty`. -/
def CheckCtx.checkBitPtrSource (cx : CheckCtx) (line : Nat) (ty : TyId) (op : Op) :
    Except String Unit := do
  unless unverifiedBitPtrTy cx.layouts ty do return
  if let .fieldPtr base _ := op then
    if let some c := (cx.valTy? base).bind (ptrChild cx.types) then
      match cx.types[c]? with
      | some (.struct _ "packed" _) | some (.union _ "packed" _ _) => return
      | _ => pure ()
  throw (unverifiedBitPtrError cx.fnName line "a value not made by a packed `struct_field_ptr`")

/-- The item type of the slice, many-pointer or array pointer type `pty`. -/
def itemTy (types : Array Ty) (pty : TyId) : Option TyId :=
  match types[pty]? with
  | some (.ptr "one" _ c) => match types[c]? with
    | some (.array _ e _) => some e
    -- The lanes of a vector of integers or floats are bytes, as the items of an array. A lane
    -- of a `bool` vector is a bit (`CheckCtx.itemAccess`).
    | some (.vector _ e) => if types[e]? == some .bool then none else some e
    | _ => none
  | some (.ptr _ _ c) => some c
  | _ => none

/-- An atomic op's pointer pointee (C09): `*T`/`[*]T` or `?*T`/`?[*]T`, not a slice, C or
allowzero pointer. Its value is `Zig.Ptr` or `Option Zig.Ptr`, whose message keeps the pointer's
block (`ZigLean/Mem/AtomicPtr.lean`). -/
def atomicPtrPointee (types : Array Ty) (layouts : Array Layout) (c : TyId) : Bool :=
  let plain (id : TyId) := match types[id]? with
    | some (.ptr size _ _) => (size == "one" || size == "many") && !nullablePtrTy types layouts id
    | _ => false
  plain c || match types[c]? with
    | some (.optional c') => plain c'
    | _ => false

/-- An atomic op's pointee must be an integer, an enum, a `bool`, a packed struct, or a pointer
(`atomicPtrPointee`; `docs/std-models.md` §Thread model), at most `Target.atomicBits` wide. An
RMW on a pointer must be `.Xchg`. A float atomic is rejected with its own reason. -/
def CheckCtx.atomicChild (cx : CheckCtx) (line : Nat) (ptr : Val) (rmw : Option RmwOp := none) :
    Except String Unit := do
  let some pty := cx.valTy? ptr
    | cx.fail line "an atomic op through a value that is not a pointer"
  let some c := ptrChild cx.types pty
    | cx.fail line "an atomic op through a value that is not a pointer"
  if lanePtrTy cx.layouts pty then
    cx.fail line "an atomic op through a vector lane pointer is outside the subset"
  if atomicPtrPointee cx.types cx.layouts c then
    -- A pointer message is the 64-bit pointer's eight bytes (`ZigLean/Mem/AtomicPtr.lean`).
    let pb := ptrBytesOf cx.layouts
    if pb != 8 then
      cx.fail line s!"an atomic op on a pointer is outside the {8 * pb}-bit pointer model: \
        pointer atomic messages are eight bytes (`ZigLean/Mem/AtomicPtr.lean`)"
    match rmw with
    | some op => if op != .xchg then
        cx.fail line "an atomic RMW on a pointer other than `.Xchg` is outside the subset"
    | none => pure ()
    return
  -- Wider than the target's `max_atomic_bits` (`Target.atomicBits`): native code has no such op.
  if let (some t, some bits) := (cx.dialect.bind (·.target?), packedBits cx.types c) then
    if bits > t.atomicBits then
      cx.fail line s!"an atomic op on a {bits}-bit integer representation is outside the \
        {t.arch}-{t.os} model ({t.atomicBits}-bit atomics at the baseline CPU)"
  -- A packed struct with a float or packed-union field can hold undetermined bits
  -- (`Zig.Packed.mask`), which the atomic messages (integer bytes) cannot.
  if packedHasMask cx.types c && !(cx.types[c]? matches some (.float _)) then
    cx.fail line "an atomic op on a packed struct with a float or packed-union field is outside \
      the subset: its NaN or undefined bits have no atomic message bytes"
  match cx.types[c]? with
  | some (.int ..) | some (.enum ..) | some .bool | some (.struct _ "packed" _) => pure ()
  | some (.float _) => cx.fail line "a float atomic is outside the subset: the model has no float \
      atomic messages (float RMW arithmetic and the bitwise compare of `cmpxchg` are not qualified)"
  | some (.ptr "c" ..) | some (.ptr "one" ..) | some (.ptr "many" ..) =>
    -- `atomicPtrPointee` admits these only when not C/allowzero (L05 stores those with a
    -- null-byte encoding: eight zero bytes, not the model's pointer message).
    cx.fail line "an atomic op on a C or allowzero pointer is outside the subset: its null-byte \
      encoding (L05) has no pointer atomic messages"
  | _ => cx.fail line "an atomic op on a type other than an integer, an enum, a `bool`, a packed \
      struct or a single/many pointer (`*T`, `?*T`) is outside the subset"

/-- A `cmpxchg` (strong or weak), or an RMW `.Max`/`.Min`, on an integer representation with
padding bits (`u24`, `u31`, `i40`, `enum(u24)`, a packed struct backed by `u40`: bit width other
than `8 * @sizeOf`). Zig lowers these to an LLVM op on the whole ABI cell (`cmpxchg ptr, i64` for
`u40`), so the padding bits take part in the comparison: they can hold anything a plain `iN`
store left untouched, a carry of an RMW `.Add`, the sign extension of a signed operand. Native
code then fails a `cmpxchg` (or keeps the old value of a `.Max`) whose value bits match, where
the model (padding undefined, value bits compared) succeeds. LLVM masks the results of the other
atomic ops, and stores, `.Xchg` and the arithmetic/bitwise RMWs only write the padding, which the
model leaves undefined. On a backend that does not mask the results (`Dialect.masksPadding`), a
load and every RMW of such a cell are outside the subset too: the cell can hold dirty padding from
an RMW in another function or from other bytes, and the result carries it. A store stays: a plain
load after it has no value in the model. -/
def CheckCtx.checkPaddedAtomic (cx : CheckCtx) (line : Nat) (op : Op) : Except String Unit := do
  let unmasked? := cx.dialect.filter (!·.masksPadding)
  let (ptr, what, result) ← match op with
    | .cmpxchg weak p .. => pure (p, if weak then "@cmpxchgWeak" else "@cmpxchgStrong", false)
    | .atomicRmw .max _ p _ => pure (p, "@atomicRmw .Max", false)
    | .atomicRmw .min _ p _ => pure (p, "@atomicRmw .Min", false)
    | .atomicRmw _ _ p _ => pure (p, "@atomicRmw", true)
    | .atomicLoad p _ => pure (p, "@atomicLoad", true)
    | _ => return
  if result && unmasked?.isNone then return
  let some c := (cx.valTy? ptr).bind (ptrChild cx.types) | return
  -- The integer, an enum's tag or a packed struct's backing integer. A `bool` is one whole
  -- byte, 0 or 1, in both the model and the native code.
  if cx.types[c]? == some .bool then return
  let some bits := packedBits cx.types c | return
  unless fillsAbiSize cx.types cx.layouts c do
    -- A signed `.Max`/`.Min` is wrong even with zero padding (natively on 0.14.1-0.17.1,
    -- x86_64 and aarch64; `docs/upstream/padded-rmw-minmax.md`): LLVM gets the sign-extended
    -- operand but the cell's raw bytes, so a negative cell orders as a large unsigned value.
    let signedMinMax := match op, cx.types[c]? with
      | .atomicRmw .max .., some (.int true _) | .atomicRmw .min .., some (.int true _) => true
      | _, _ => false
    let why := if signedMinMax then
        "the native op orders a negative signed cell as a large unsigned value (its padding is not \
        sign-extended), where the model compares the signed value bits"
      else
        "the native op compares the whole ABI cell, padding included, which the model leaves \
        undefined"
    let size := match modelSize? cx.types cx.layouts c with
      | some s => s!"ABI size {s} bytes"
      | none => "no modelled ABI size"
    if let (true, some d) := (result, unmasked?) then
      cx.fail line s!"{what} on type {c}, a {bits}-bit integer representation with padding bits \
        ({size}), is outside the subset with backend {d.backend} at Zig {d.version}: the result can \
        carry the padding bits of the cell, which {d.unmaskedText}; the LLVM backend is not \
        affected: use it, or an integer whose width is a power-of-two number of bytes"
    cx.fail line s!"{what} on type {c}, a {bits}-bit integer representation with padding bits \
      ({size}), is outside the subset: {why}; use an integer whose \
      width is a power-of-two number of bytes (u8, u16, u32, u64, u128) or a type backed by one"

/-- The pointee of an atomic op's pointer when its integer representation is 16 bytes (`u128`,
`i128`, an `enum(u128)`, a packed struct backed by `u128`, a padded width up to 128 bits). -/
def CheckCtx.atomicCell16? (cx : CheckCtx) (ptr : Val) : Option TyId := do
  let c ← (cx.valTy? ptr).bind (ptrChild cx.types)
  let _ ← packedBits cx.types c
  -- The cell is the ABI size the model gives `c` (`modelSize?`); a 16-byte cell, or one without a
  -- modelled size (fail closed), counts.
  if (modelSize? cx.types cx.layouts c).all (· == 16) then some c else none

/-- A `cmpxchg` (strong or weak) on a 16-byte cell (`u128`, `i128`, an `enum(u128)`, a packed
struct backed by `u128`, a padded width up to 128 bits) on an aarch64 CPU with `outline_atomics`
and without `lse`, or without CPU features: `Dialect.cas16ViaHelper`). LLVM calls compiler_rt's
`__aarch64_cas16_*` there, whose fallback (always taken: `__aarch64_have_lse_atomics` is folded
to 0) returns the pair that `ldxp`/`ldaxp` read when the comparison fails, with no
store-exclusive after it; Arm makes that pair single-copy atomic only together with a successful
store-exclusive, so the result can be torn
(`docs/architecture-audit/2026-12-08-outline-cas16-torn-read.md`). `lse2` does not help: its
16-byte single-copy atomicity covers `ldp`/`stp`, not exclusive pairs. Every other atomic op is
unaffected (the `lower` rows of `tests/roadmap/aarch64-abi`): 16-byte loads, stores and RMWs are
inline exclusive pairs that store back (or `ldp`/`stp` with `lse2`), and the other helpers are at
most 8 bytes. The ordering of a 16-byte `seq_cst` load is `checkSeqCstLowering`'s. -/
def CheckCtx.checkOutlineAtomic (cx : CheckCtx) (line : Nat) (op : Op) : Except String Unit := do
  let .cmpxchg weak ptr .. := op | return
  let some d := cx.dialect | return
  unless d.cas16ViaHelper do return
  if let some c := cx.atomicCell16? ptr then
    let what := if weak then "@cmpxchgWeak" else "@cmpxchgStrong"
    cx.fail line s!"{what} on type {c}, a 16-byte atomic cell, on {d.aarch64CpuText} is outside \
      the subset: without `lse`, `outline_atomics` calls `__aarch64_cas16_*`, whose failure path \
      returns an exclusive pair read without a store-exclusive, which Arm does not make \
      single-copy atomic (docs/architecture-audit/2026-12-08-outline-cas16-torn-read.md); build \
      with `lse` or without `outline_atomics`"

/-- A `seq_cst` `@atomicLoad` of a 16-byte cell (as in `checkOutlineAtomic`) on an aarch64 CPU with
`lse2`, or without CPU features (`Dialect.scLoad16ViaLdp`). LLVM lowers it to `ldp` followed by
`dmb ish` at every recorded Zig version: not an RCsc Load-Acquire, so a `seq_cst` store before it
in the same thread (`stlr`) can be ordered after it, and store buffering between `seq_cst`
operations, which `seq_cst` excludes (RC11), is architecturally allowed
(`docs/architecture-audit/2026-12-14-sc-load-128-lse2.md`), while the model excludes it (ORD-07).
Conservative: the load is rejected without looking for such a store. `.acquire` and `.monotonic`
16-byte loads are accepted (`ldp; dmb ishld`, `ldp`), and so is every other `seq_cst` op of the
`lower` rows of `tests/roadmap/aarch64-abi`, which all pass the RCsc rule of `Lowering.lean`. -/
def CheckCtx.checkSeqCstLowering (cx : CheckCtx) (line : Nat) (op : Op) : Except String Unit := do
  let .atomicLoad ptr .seqCst := op | return
  let some d := cx.dialect | return
  unless d.scLoad16ViaLdp do return
  if let some c := cx.atomicCell16? ptr then
    cx.fail line s!"@atomicLoad(.seq_cst) on type {c}, a 16-byte atomic cell, on \
      {d.aarch64CpuText} is outside the subset: with `lse2` it is `ldp` then `dmb ish`, not an \
      RCsc load-acquire, so an earlier `seq_cst` store can be reordered after \
      it (store buffering, which `seq_cst` excludes; \
      docs/architecture-audit/2026-12-14-sc-load-128-lse2.md); use `.acquire` if that suffices, \
      or build for a CPU without `lse2`"

/-- A read of a signed integer field (or a signed enum tag) of a `packed union` whose width is not a
register width (8, 16, 32, 64 bits), by `struct_field_val` or through a field pointer, on a backend
that does not sign-extend it as the model does (`Dialect.signExtendsNarrowUnionFields`) is outside
the subset. The self-hosted x86_64 backend (`stage2_x86_64`) reads `i4` `-8` as `8`, also through
`@as(i64, ...)` and `< 0` (`docs/build-modes.md` §stage2_x86_64,
`tests/roadmap/build-modes/reproducers/stage2-x86_64-divergences.zig`); packed struct fields and
`@bitCast` are sign-extended correctly. A backend whose lowering is not recorded is rejected too.

A float `@mod` is modelled with the backend's own lowering instead (`Dialect.floatModLowering?`,
`CheckCtx.checkFloatMod`). -/
def CheckCtx.checkStage2Backend (cx : CheckCtx) (line : Nat) (op : Op) :
    Except String Unit := do
  let some d := cx.dialect | return
  if d.signExtendsNarrowUnionFields then return
  let (union?, idx) := match op with
    | .structFieldVal s idx => (cx.valTy? s, idx)
    | .fieldPtr b idx => ((cx.valTy? b).bind (ptrChild cx.types), idx)
    | _ => (none, 0)
  let some u := union? | return
  let some (.union name "packed" _ fields) := cx.types[u]? | return
  let some (field, fty) := fields[idx]? | return
  let signedBits? : Option Nat := match cx.types[fty]? with
    | some (.int true bits) => some bits
    | some (.enum _ tag _ _) => match cx.types[tag]? with
      | some (.int true bits) => some bits
      | _ => none
    | _ => none
  if let some bits := signedBits? then
    unless [8, 16, 32, 64].contains bits do
      let why := if d.backendKind == .x86_64 then
          "the self-hosted x86_64 backend does not sign-extend it (it reads a negative value as a \
          large positive one)"
        else "the model states the sign extension of the LLVM and the self-hosted x86_64 backends only"
      cx.fail line s!"a read of the signed {bits}-bit field '{field}' of packed union '{name}' is \
        outside the {d.backend} profile: {why}; use the LLVM backend or a field of 8, 16, 32 or \
        64 bits"

/-- An integer multiplication (`*`, `*%`, `*|`, `@mulWithOverflow`, `@reduce(.Mul, …)`; scalar or
vector lanes) whose width the backend does not multiply as the model does
(`Dialect.intMulLowered`) is outside the subset. -/
def CheckCtx.checkIntMul (cx : CheckCtx) (line : Nat) (op : Op) : Except String Unit := do
  let some d := cx.dialect | return
  let a ← match op with
    | .arith .mul _ a _ | .withOverflow .mul a _ | .reduce .mul a => pure a
    | _ => return
  let some (.int _ bits) := cx.laneTy? a | return
  unless d.intMulLowered bits do
    cx.fail line s!"a {bits}-bit integer multiplication is outside the subset with backend \
      {d.backend} at Zig {d.version}: the self-hosted x86_64 backend of Zig 0.14.1 gets the \
      overflow bit and the wrapped product of integers wider than 64 bits wrong \
      (docs/architecture-audit/2026-12-17-stage2-0141-u128-mul-overflow.md); use the LLVM \
      backend, Zig 0.15.2 or later, or at most 64 bits"

/-- A `<<|` (scalar or vector) on a backend that does not compute it as the model does
(`Dialect.shlSatLowered`) is outside the subset. -/
def CheckCtx.checkShlSat (cx : CheckCtx) (line : Nat) (op : Op) : Except String Unit := do
  let (some d, .shift .shlSat ..) := (cx.dialect, op) | return
  unless d.shlSatLowered do
    cx.fail line s!"a saturating shift `<<|` is outside the subset with backend {d.backend} at Zig \
      {d.version}: the self-hosted x86_64 backend saturates in-range results and misses overflows \
      (docs/architecture-audit/2026-12-21-stage2-padding-and-shl-sat.md); the LLVM backend is not \
      affected: use it"

/-- The type `id` is a packed union with padding bits (`fillsAbiSize`) of its own or of a field
(Zig 0.14.1 and 0.15.2 allow a field narrower than the union). -/
def CheckCtx.paddedPackedUnion (cx : CheckCtx) (id : TyId) : Bool :=
  let padded (t : TyId) := !fillsAbiSize cx.types cx.layouts t
  match cx.types[id]? with
  | some (.union _ "packed" _ fields) => padded id || fields.any (padded ·.2)
  | _ => false

/-- A value of a packed union with padding bits, or a pointer to a field of one, on a backend that
does not mask them (`Dialect.masksPadding`) is outside the subset: whether the padding is dirty
depends on the value's history (a copy of a union that started `undefined`, other bytes read as the
union), which one instruction does not show, and a field read, a `@bitCast` or a use as another
value's field then returns it. The rule covers every instruction that yields or takes such a value,
so every way to read one. -/
def CheckCtx.checkPaddedUnion (cx : CheckCtx) (line : Nat) (ty : TyId) (op : Op) :
    Except String Unit := do
  let some d := cx.dialect | return
  if d.masksPadding then return
  let base? := match op with
    | .fieldPtr b _ => (cx.valTy? b).bind (ptrChild cx.types)
    | _ => none
  let tys := #[ty] ++ (valueOperands op).filterMap cx.valTy? ++ base?.toArray
  if let some u := tys.find? cx.paddedPackedUnion then
    let bits := match packedBits cx.types u with
      | some n => s!"{n}-bit "
      | none => ""
    cx.fail line s!"a value or a field of type {u}, a {bits}packed union with padding bits (its \
      own or a field's), is outside the subset with backend {d.backend} at Zig {d.version}: a field \
      read or `@bitCast` returns the padding bits, which {d.unmaskedText}; the LLVM backend is not \
      affected: use it, or a packed union of 8, 16, 32 or 64 bits"

/-- A `*|` or a signed `@byteSwap`/`@bitReverse` (scalar or vector) of a width that the backend does
not compute as the model does (`Dialect.mulSatLowered`, `Dialect.permuteSignExtended`) is outside
the subset. -/
def CheckCtx.checkIntLowering (cx : CheckCtx) (line : Nat) (op : Op) : Except String Unit := do
  let some d := cx.dialect | return
  let doc := "docs/architecture-audit/2026-12-21-packed-struct-padding-0141-and-c.md"
  match op with
  | .arith .mul .sat a _ =>
    let some (.int _ bits) := cx.laneTy? a | return
    unless d.mulSatLowered bits do
      cx.fail line s!"a {bits}-bit `*|` is outside the subset with backend {d.backend} at Zig \
        {d.version}: the self-hosted x86_64 backend of Zig 0.14.1 saturates at the limits of the \
        register instead of the type's ({doc}); the LLVM backend is not affected: use it, Zig \
        0.15.2 or later, or 8, 16, 32 or 64 bits"
  | .permuteBits _ a =>
    let some (.int true bits) := cx.laneTy? a | return
    unless d.permuteSignExtended bits do
      cx.fail line s!"a `@byteSwap` or `@bitReverse` of a signed {bits}-bit integer is outside the \
        subset with backend {d.backend} at Zig {d.version}: the C backend up to Zig 0.16.0 does \
        not sign-extend the result above 64 bits ({doc}); the LLVM backend is not affected: use \
        it, Zig 0.17.1 or an unsigned integer"
  | _ => return

/-- A value of a packed struct whose backing integer has padding bits (`fillsAbiSize`) on a backend
that does not ignore them (`Dialect.masksPackedStruct`) is outside the subset: an `==` compares the
padding and a `@bitCast` can return it, and whether it is dirty depends on the value's history (a
struct that started `undefined`, other bytes read as the struct), which one instruction does not
show. The rule covers every instruction that yields or takes such a value. A pointer to a field
stays: it reads the field's bits out of the host integer. -/
def CheckCtx.checkPaddedPackedStruct (cx : CheckCtx) (line : Nat) (ty : TyId) (op : Op) :
    Except String Unit := do
  let some d := cx.dialect | return
  if d.masksPackedStruct then return
  let padded (t : TyId) : Bool := (cx.types[t]? matches some (.struct _ "packed" _)) &&
    !fillsAbiSize cx.types cx.layouts t
  if let some t := (#[ty] ++ (valueOperands op).filterMap cx.valTy?).find? padded then
    let why := match d.backendKind with
      | .x86_64 => "the self-hosted x86_64 backend of Zig 0.14.1 compares the padding bits"
      | .c => "the C backend compares the padding bits and can return them from a `@bitCast`"
      | _ => "the model states only for the LLVM and the self-hosted x86_64 backends that the \
          padding bits are ignored"
    cx.fail line s!"a value of type {t}, a packed struct with padding bits, is outside the subset \
      with backend {d.backend} at Zig {d.version}: {why} \
      (docs/architecture-audit/2026-12-21-packed-struct-padding-0141-and-c.md); the LLVM backend is not \
      affected: use it, or a packed struct of 8, 16, 32, 64 or 128 bits"

/-- A float `@mod` (scalar or vector) on a backend whose lowering the model does not state
(`Dialect.floatModLowering?`: only the LLVM and the self-hosted x86_64 backends) is outside the
subset. -/
def CheckCtx.checkFloatMod (cx : CheckCtx) (line : Nat) (op : Op) : Except String Unit := do
  let (some d, .div .mod a _) := (cx.dialect, op) | return
  if d.floatModLowering?.isSome then return
  if cx.laneTy? a matches some (.float _) then
    cx.fail line s!"a float `@mod` with backend {d.backend} is outside the subset: the model states \
      the lowering of the LLVM backend and of the self-hosted x86_64 backend only \
      (docs/build-modes.md §stage2_x86_64)"

/-- An `f128` op that LLVM lowers to a `long double` libm call where `c_longdouble` is `f128`
(`Target.longDoubleBits`: aarch64-linux, s390x, wasm32): `@sqrt` (`sqrtl`), `@mulAdd` (`fmal`),
`@floor`/`@ceil`/`@trunc`/`@round` (`floorl`, …), `@min`/`@max` (`fminl`/`fmaxl`) and the
division family other than `/` (`truncl`, `floorl`, `fmodl`, …). Linked with libc, these are
libc's routines, not the compiler_rt ones that the model ports (before 0.16.0 their `@sqrt`
differs). These operations still require the explicit `--assume-no-libc` admission. The
opaque transcendentals (`sinl`, …) state nothing about either routine and stay admitted. -/
def CheckCtx.checkLongDoubleCall (cx : CheckCtx) (line : Nat) (op : Op) : Except String Unit := do
  let some d := cx.dialect | return
  let some t := d.target? | return
  -- Without libc the op is compiler_rt's; that holds for LLVM's lowering only (`llvmLowered`).
  if t.longDoubleBits != 128 || (d.noLibc && d.llvmLowered) then return
  let (what, a) ← match op with
    | .sqrt a => pure ("@sqrt", a)
    | .mulAdd a _ _ => pure ("@mulAdd", a)
    | .floatRound _ a => pure ("@floor/@ceil/@trunc/@round", a)
    | .minMax _ a _ => pure ("@min/@max", a)
    | .div _ a _ => pure ("@divTrunc/@divFloor/@divExact/@rem/@mod", a)
    | _ => return
  if cx.laneTy? a == some (.float 128) then
    let why := if d.llvmLowered then
        "so the op calls a long double libm routine (sqrtl, fmal, floorl, …), which is \
        compiler_rt's only in a program without libc; pass --assume-no-libc for a program \
        linked without libc"
      else s!"and only LLVM's lowering of the op is recorded, not backend '{d.backend}''s"
    cx.fail line s!"{what} on f128 is outside the {t.arch}-{t.os} model: f128 is this target's \
      c_longdouble, {why} (docs/floats.md §Targets)"

/-- How a `@mulAdd` on `f16`, `f32` or `f64` is computed (`docs/floats.md` §Targets). -/
inductive MulAddLowering where
  /-- The CPU's multiply-add instruction on `bits`-bit floats: one rounding. -/
  | instruction (bits : Nat)
  /-- compiler_rt's routine on `bits`-bit floats (`fmaf`, `fma`). -/
  | routine (bits : Nat)
  /-- `f16` only: an `f32` multiply-add of the extended operands, rounded to `f16`
  (`F16MulAdd.viaF32`: LLVM's widening up to Zig 0.16.0, and `__fmah`). -/
  | f16ThroughF32
  /-- `f16` only: an `f64` multiplication and an `f64` addition (`F16MulAdd.viaF64MulAdd`). -/
  | f16MulThenAdd
  /-- `f16` only: `f16ThroughF32` or an `f64` instruction, by function (`F16MulAdd.viaF32OrF64`). -/
  | f16PerFunction
  deriving BEq

def MulAddLowering.describe : MulAddLowering → String
  | .instruction bits => s!"the CPU's f{bits} multiply-add instruction"
  | .routine bits => s!"compiler_rt's f{bits} routine"
  | .f16ThroughF32 => "an f32 multiply-add rounded to f16"
  | .f16MulThenAdd => "an f64 multiplication and addition rounded to f16"
  | .f16PerFunction => "an f32 or an f64 multiply-add, by function, rounded to f16"

/-- An `F16MulAdd` as a lowering; `instruction64`: its `f64` multiply-add is an instruction. -/
def MulAddLowering.ofF16 (instruction64 : Bool) : F16MulAdd → MulAddLowering
  | .fused => .instruction 16
  | .viaF32 => .f16ThroughF32
  | .viaF64 _ => if instruction64 then .instruction 64 else .routine 64
  | .viaF64MulAdd => .f16MulThenAdd
  | .viaF32OrF64 => .f16PerFunction

/-- The profile's CPU has a multiply-add instruction on `bits`-bit floats, and its backend
computes a `@mulAdd` with it: aarch64 `fmadd` (`f16`: with `fullfp16`), x86_64 `vfmadd…` with
`fma` or `fma4` (`f16`: `avx512fp16`), s390x `maebr`/`madbr`. -/
def Dialect.mulAddInstruction (d : Dialect) (bits : Nat) : Bool :=
  let has := d.features.contains
  match d.arch, bits with
  | "aarch64", 16 => has "fullfp16"
  | "x86_64", 16 => has "avx512fp16"
  | "aarch64", 32 | "aarch64", 64 | "s390x", 32 | "s390x", 64 => true
  | "x86_64", 32 | "x86_64", 64 => has "fma" || has "fma4"
  | _, _ => false

/-- The lowering that the translation of a `bits`-bit `@mulAdd` states (`FCtx.mulAddExpr`):
the instruction on aarch64 and the routine elsewhere; an `f16` as `Dialect.f16MulAdd` says. -/
def Dialect.mulAddModel (d : Dialect) (bits : Nat) : MulAddLowering :=
  let aarch64 := d.floatRules == .aarch64
  if bits != 16 then (if aarch64 then .instruction bits else .routine bits)
  else .ofF16 (aarch64 || d.f16MulAdd == .viaF64 (libcall := false)) d.f16MulAdd

/-- The lowering of a `bits`-bit `@mulAdd` by the profile's backend for its CPU, read from the
profile's features, backend and target; `none` when it is not known. An `f16` without an `f16`
instruction: `__fmah` on the self-hosted x86_64 backend; through `f32` up to Zig 0.16.0; from
0.17.1 the LLVM backend's lowering for the target (`Target.f16MulAdd017`), whose `f64`
multiply-add is the CPU's instruction if it has one, or by function
(`Dialect.f16MulAddPerFunction`). No other backend's lowering is recorded, at any width: `none`. A
legacy profile names no backend and no target: it is the reference target with the LLVM backend
(`docs/profiles.md`), as `Dialect.f16MulAdd` reads it. -/
def Dialect.mulAddLowering? (d : Dialect) (bits : Nat) : Option MulAddLowering :=
  let recorded (f16 : Option MulAddLowering) : Option MulAddLowering :=
    if d.mulAddInstruction bits then some (.instruction bits)
    else if bits != 16 then some (.routine bits)
    else f16
  match d.backendKind with
  | .x86_64 => recorded (some .f16ThroughF32)
  | .llvm => recorded <|
    if !d.version.f16MulAddThroughF64 then some .f16ThroughF32
    else if d.f16MulAddPerFunction then some .f16PerFunction
    else d.target?.map fun t => .ofF16 (d.mulAddInstruction 64) t.f16MulAdd017
  | .legacy => recorded (some (if d.version.f16MulAddThroughF64 then .routine 64 else .f16ThroughF32))
  | .c | .wasm | .unrecorded => none

/-- A `@mulAdd` on `f16`, `f32` or `f64` (or a vector of them) is translated as one lowering
(`Dialect.mulAddModel`), which must be the one of the profile's backend and CPU
(`Dialect.mulAddLowering?`). Otherwise it is outside the subset: an x86_64 CPU with `fma`
(or `avx512fp16` for `f16`) and s390x compute it with an instruction where the model states
compiler_rt's routine, and a backend whose `f16` lowering is not recorded may differ from the
LLVM one. The check does not depend on `--float-semantics`: in `ieee` mode an instruction and
the routine of the same width are the same function in the model, so rejecting them there is a
conservative over-approximation. `f80` and `f128` are compiler_rt's routines on every target. -/
def CheckCtx.checkMulAdd (cx : CheckCtx) (line : Nat) (op : Op) : Except String Unit := do
  let .mulAdd a _ _ := op | return
  let some d := cx.dialect | return
  let some (.float bits) := cx.laneTy? a | return
  unless [16, 32, 64].contains bits do
    -- f80/f128: compiler_rt's routine wherever the lowering is recorded (`mulAddLowering?`).
    if (d.mulAddLowering? bits).isSome then return
    cx.fail line s!"`@mulAdd` on f{bits} is outside the subset for this profile: the lowering of \
      backend '{d.backend}' is not recorded (docs/floats.md §Targets)"
  let model := d.mulAddModel bits
  let lowering := d.mulAddLowering? bits
  unless lowering == some model do
    let native := match lowering with
      | some l => s!"this profile (backend '{d.backend}', CPU features of {d.arch}) computes it \
        with {l.describe}"
      | none => s!"the lowering of backend '{d.backend}' is not recorded"
    cx.fail line s!"`@mulAdd` on f{bits} is outside the subset for this profile: the model \
      states {model.describe}, and {native} (docs/floats.md §Targets)"

/-- An access to the items of `ptr` (a slice, many-pointer or array pointer): the item type must be
one the model encodes. -/
def CheckCtx.itemAccess (cx : CheckCtx) (line : Nat) (ptr : Val) : Except String Unit := do
  let pty ← cx.memPtrTy line ptr
  if let some (.ptr "one" _ c) := cx.types[pty]? then
    if let some (.vector _ e) := cx.types[c]? then
      if cx.types[e]? == some .bool then
        cx.fail line "a pointer to a lane of a `bool` vector is outside the subset (the lane is a \
          bit, and the AIR file has no lane index)"
      -- A bit-packed lane (`u9`, `u24`, `f80`) is not an item at a byte stride.
      unless byteStridedLane cx.types cx.layouts e do
        cx.fail line "a pointer to a lane of a vector whose lanes are not byte-strided (non-byte \
          width or ABI padding) is outside the subset (the lane is a bit field, and the AIR file \
          has no lane index)"
      checkMemTy cx.fnName cx.types cx.layouts line c cx.errBits
  let some e := itemTy cx.types pty
    | cx.fail line s!"item access through pointer type {pty}, which has no items"
  checkMemTy cx.fnName cx.types cx.layouts line e cx.errBits

/-- `&v[idx]` of type `ty`, a lane pointer (`lanePtrTy`) into the vector that `ptr` points to:
the lane type, lane count and comptime lane of `ty` must be the vector's and `idx` (a
`Layout.laneStridePtr` has no lane count: `normalize` cleared it, and its access does not read
it). The result is `ptr` itself (`Emit.lean`); the type carries the lane's bits or its cell. -/
def CheckCtx.lanePtr (cx : CheckCtx) (line : Nat) (ty : TyId) (ptr idx : Val) :
    Except String Unit := do
  let pty ← cx.memPtrTy line ptr
  let some vec := ptrChild cx.types pty
    | cx.fail line "a lane pointer that does not point into a vector"
  -- A bit-pointer to a vector is a vector field of a packed struct (Zig 0.14.1/0.15.2), whose
  -- lane pointers those compilers miscompile (`docs/upstream/packed-vector-lane-ptr.md`).
  if (cx.layouts[pty]?.map (·.hostSize)).getD 0 != 0 then
    cx.fail line "a vector lane pointer into a vector field of a packed struct is outside the \
      subset (Zig 0.14.1/0.15.2 drop the field's bit offset, docs/upstream/packed-vector-lane-ptr.md)"
  let some (.vector n e) := cx.types[vec]?
    | cx.fail line "a lane pointer that does not point into a vector"
  let l := cx.layouts[ty]?.getD {}
  let lane := match idx with | .int _ k => if k ≥ 0 then some k.toNat else none | _ => none
  let w := ((cx.types[e]?).bind laneBits?).getD 0
  unless ptrChild cx.types ty == some e && l.vectorIndex == lane && lane.any (· < n) &&
      (if l.laneStridePtr then (cx.layouts[vec]?.any (·.stridedLanes))
       else l.hostSize == (n * w + 7) / 8) do
    cx.fail line "a lane pointer whose type does not match its vector and comptime lane"
  checkMemTy cx.fnName cx.types cx.layouts line vec cx.errBits

/-- The size of the type `id` is in the AIR file (pointer arithmetic, `@memcpy`). -/
def CheckCtx.knownSize (cx : CheckCtx) (line : Nat) (id : TyId) : Except String Unit :=
  if (cx.layouts[id]?.bind (·.size)).isSome then pure ()
  else cx.fail line s!"type {id} has no size in the AIR file"

/-- Reachable error-body outcomes. `valid` excludes falling off a sequence and
unsupported loop control; `branches` tracks block exits until an enclosing block consumes them. -/
private structure TryErrorFlow where
  valid : Bool
  branches : Std.HashSet InstId := {}
  deriving Inhabited

private def TryErrorFlow.merge (a b : TryErrorFlow) : TryErrorFlow :=
  ⟨a.valid && b.valid, a.branches.union b.branches⟩

/-- Separate contracts for pointer-try error bodies and outward-terminal block bodies.
Both maps are empty if any nested instruction ID is duplicated. -/
structure ControlFlowSummaries where
  tryErrorExits : Std.HashMap InstId Bool := {}
  outwardBlocks : Std.HashMap InstId Bool := {}
  deriving Inhabited

private structure ControlFlowCache where
  summaries : ControlFlowSummaries := {}
  ids : Std.HashSet InstId := {}
  unique : Bool := true
  deriving Inhabited

/-- Compute each child flow once, bottom-up, including unreachable child bodies for
later checking. Only reachable outcomes contribute to the parent flow: the first
terminator ends its sequence and a block consumes only its own branch. No diagnostics
are emitted here. The same traversal records every ID, including unreachable children;
the public helper discards both maps on any duplicate. -/
private partial def summarizeTryErrors (insts : Array Inst) (cache : ControlFlowCache) :
    TryErrorFlow × ControlFlowCache :=
  -- Array.foldr traverses flat siblings right-to-left without recursive pending
  -- frames for `rest`; this function recurses only into nested instruction arrays.
  insts.foldr (init := ((⟨false, {}⟩ : TryErrorFlow), cache)) fun inst (later, cache) =>
    let cache := { cache with
      unique := cache.unique && !cache.ids.contains inst.id
      ids := cache.ids.insert inst.id }
    match inst.op.effects.control with
    | .next => (later, cache)
    | .exit => (⟨true, {}⟩, cache)
    | .br target => (⟨true, ({} : Std.HashSet InstId).insert target⟩, cache)
    | .«repeat» _ | .dispatch _ => (⟨false, {}⟩, cache)
    | .loop bodies =>
      let cache := bodies.foldl (init := cache) fun cache b => (summarizeTryErrors b cache).2
      (⟨false, {}⟩, cache)
    | .branch bodies =>
      -- Every branch has a body (a switch has its `else`), and `⟨true, {}⟩` is `merge`'s unit.
      bodies.foldl (init := ((⟨true, {}⟩ : TryErrorFlow), cache)) fun (flow, cache) b =>
        let (bodyFlow, cache) := summarizeTryErrors b cache
        (flow.merge bodyFlow, cache)
    | .block body =>
      let (inner, cache) := summarizeTryErrors body cache
      let summaries := { cache.summaries with
        outwardBlocks := cache.summaries.outwardBlocks.insert inst.id
          (inner.valid && !inner.branches.contains inst.id) }
      let cache := { cache with summaries }
      let flow := if inner.branches.contains inst.id then
          (⟨inner.valid, inner.branches.erase inst.id⟩ : TryErrorFlow).merge later
        else inner
      (flow, cache)
    | .«try» errBody =>
      let (errorFlow, cache) := summarizeTryErrors errBody cache
      let summaries := { cache.summaries with
        tryErrorExits := cache.summaries.tryErrorExits.insert inst.id
          (errorFlow.valid && errorFlow.branches.isEmpty) }
      let cache := { cache with summaries }
      (errorFlow.merge later, cache)

/-- One bottom-up traversal for both control contracts and ID uniqueness. A block may
exit to an enclosing block; a pointer-try error body must exit the function instead. -/
def controlFlowSummaries (body : Array Inst) : ControlFlowSummaries :=
  let cache := (summarizeTryErrors body {}).2
  if cache.unique then cache.summaries else {}

/-- Every reachable path must exit the function, with no unconsumed block branch.
Loops, fallthrough and switches without an explicit else are conservative failures. -/
def tryErrorBodyExits (body : Array Inst) : Bool :=
  let flow := (summarizeTryErrors body {}).1
  flow.valid && flow.branches.isEmpty

/-- A device event under `--device-contract` (L13): a load (also of an item of a volatile
slice or many-pointer) or a store through the volatile pointer `p` (type `pty`) of an
8/16/32/64-bit integer, with a byte-aligned (non-bit) pointer
into memory, not a local place; a stored value must not be `undefined`. -/
def CheckCtx.checkDeviceAccess (cx : CheckCtx) (line : Nat) (p : Val) (pty : TyId)
    (value : Option Val) : Except String Unit := do
  let reject (why : String) : Except String Unit :=
    cx.fail line s!"volatile access through pointer type {pty} is outside the device contract: \
      {why} (docs/volatile-effects.md)"
  if let .inst i := p then
    if cx.places.contains i || cx.localRoots.any (·.1 == i) then
      reject "it points into a local, not a device register"
  -- A lane pointer is the vector's address, not the lane's (an element-stride lane pointer has
  -- no host: `Layout.laneStridePtr`).
  if (cx.layouts[pty]?.any fun l => l.hostSize != 0 || l.isLanePtr) then
    reject "a bit-pointer or a vector lane pointer"
  match (ptrChild cx.types pty).bind (cx.types[·]?) with
  | some (.int _ bits) =>
    unless [8, 16, 32, 64].contains bits do reject s!"a {bits}-bit integer register"
  | _ => reject "the pointee is not an integer"
  if let some (.undef _) := value then reject "a store of `undefined`"

/-- With a device contract, an integer load or store through a volatile pointer to memory is a
device event (`Zig.vload`/`Zig.vstore`): the pointer and the stored value. Every other volatile
access stays rejected (`CheckCtx.checkVolatile`). -/
def Op.deviceAccess? : Op → Option (Val × Option Val)
  | .load p | .ptrElemVal p _ | .sliceElemVal p _ => some (p, none)
  | .store p v => some (p, some v)
  | _ => none  -- keep: fail closed, any other access is not a device event

/-- Volatile and device effects (L13). A volatile access is an observable effect that may
read or change device state, so it is never an ordinary repeatable memory operation. The
memory model has no such effect: every volatile load, store, atomic, item access, `@memcpy`,
`@memset`, pointer-state test/set and asm lvalue output is rejected. So is dropping `volatile`
in a pointer cast and passing a volatile pointer to a built-in std model. Forming, casting to,
comparing, passing and returning a volatile pointer value remains supported: it is address
metadata only. A declared contract is a project model registry binding whose volatile pointer
parameter is in its `footprint.writes` (`ModelRegistry.check`), or, with `--device-contract`
(`cx.device`), an integer load or store that `checkDeviceAccess` admits as a device event. -/
def CheckCtx.checkVolatile (cx : CheckCtx) (line : Nat) (ty : TyId) (op : Op) :
    Except String Unit := do
  let guidance := "volatile accesses are device-facing effects outside the memory model, \
    not repeatable memory operations; move the access into a function bound by a project model \
    registry entry that lists the volatile pointer parameter in `footprint.writes`, or declare \
    the device with `--device-contract` (docs/volatile-effects.md)"
  let effects := op.effects
  let deviceAccess? := if cx.device.isNone then none else op.deviceAccess?
  for (p, kind) in effects.access do
    if let some pty := cx.valTy? p then
      if volatilePtrTy cx.types cx.layouts pty then
        if let some (dp, value) := deviceAccess? then
          if dp == p then
            cx.checkDeviceAccess line p pty value
            continue
        let guidance := if cx.device.isSome then
          "the device contract covers only an 8/16/32/64-bit integer load or store through a \
            volatile pointer to memory (docs/volatile-effects.md)" else guidance
        cx.fail line s!"volatile {kind.describe} through pointer type {pty}: {guidance}"
  -- Derivations must keep the qualifier: a result without a volatile pointer (a `@volatileCast`
  -- away, `@intFromPtr`) would let a later device access look like an ordinary one.
  if let some p := effects.derives then
    if let some pty := cx.valTy? p then
      let keeps := volatilePtrTy cx.types cx.layouts ty || match cx.types[ty]? with
        | some (.optional c) => volatilePtrTy cx.types cx.layouts c
        | _ => false
      if volatilePtrTy cx.types cx.layouts pty && !keeps then
        cx.fail line s!"volatile pointer type {pty} becomes type {ty} without `volatile`, which \
          would make device accesses ordinary memory accesses: {guidance}"
  if let .call (.func name ..) args := op then
    if (stdModel? name cx.allocatorModel cx.ioModel).isSome then
      for a in args do
        if let some aty := cx.valTy? a then
          if containsVolatilePtr cx.types cx.layouts aty then
            cx.fail line s!"built-in std model '{name}' has no volatile contract (argument \
              type {aty}): {guidance}"

/-- The device contract declares the asm op: a device event (`Zig.vasm`, L13), also where the
allowlist has the op as an environment read. -/
def Op.isDeclaredAsm (device : Option DeviceContract) (op : Op) : Bool :=
  match op with
  | .asm source _ clobbers outputs inputs =>
    (device.bind (·.asm? source (asmConstraints outputs inputs) clobbers.toList)).isSome
  | _ => false  -- keep: only `asm` can be declared

/-- Inline asm effects (L13, A01). An M21 `opaque` asm op is a repeatable function of its
inputs, which is sound only for input-determined instructions. So every asm must match the
reviewed allowlist (`Air2Lean/AsmAllowlist.lean`: template, ordered constraints, clobbers,
target), or, with `--device-contract`, a declared device asm: a `volatile` asm with at most one
output, which must be the expression's result, and no `memory` clobber (DEV-01), emitted as one
`Zig.vasm` event. Everything else, also non-volatile asm, is `ASM_VOLATILE_EFFECT`: `rdtsc`,
`rdrand`, port I/O, barriers, output-less asm and `memory` clobbers. The operand shapes are
checked by `checkOp` (M21). -/
def CheckCtx.checkAsmEffect (cx : CheckCtx) (line : Nat) (op : Op) : Except String Unit := do
  let .asm source isVolatile clobbers outputs inputs := op | return
  let constraints := asmConstraints outputs inputs
  if let some entry := op.asmAllowEntry? cx.targetArch then
    if entry.semantics == .spinHint && !op.isSpinHint then
      cx.fail line s!"asm {source.quote} is allowlisted as a spin hint, which has no operands"
    unless entry.semantics == .envRead && op.isDeclaredAsm cx.device do return
  -- A spin hint off its target's list stays rejected: the emitter would make it a hint, not an event.
  if op.isSpinHint then
    cx.fail line s!"spin hint {source.quote} is not allowlisted for target \
      '{if cx.targetArch.isEmpty then "x86_64" else cx.targetArch}' (Air2Lean/AsmAllowlist.lean)"
  let guidance := "an opaque asm is a repeatable function of its inputs, which is unsound for \
    effects and nondeterministic outputs (rdtsc, rdrand, port I/O, barriers, output-less asm, \
    memory clobbers); declare it as a device event with an `asm` entry of `--device-contract`, \
    or add a reviewed entry to Air2Lean/AsmAllowlist.lean if its outputs depend only on its \
    inputs (docs/volatile-effects.md)" ++ asmIsaNoEntryNote cx.targetArch source outputs inputs
  let some contract := cx.device
    | cx.fail line s!"asm {source.quote} (constraints {constraints}, clobbers {clobbers.toList}) is \
        not on the reviewed asm allowlist: {guidance}"
  let some _ := contract.asm? source constraints clobbers.toList
    | cx.fail line s!"asm {source.quote} (constraints {constraints}, clobbers {clobbers.toList}) is \
        neither on the reviewed asm allowlist nor declared by the device contract: {guidance}"
  if clobbers.contains "memory" then
    cx.fail line s!"asm {source.quote}: a 'memory' clobber is outside the device contract (DEV-01)"
  unless isVolatile do
    cx.fail line s!"asm {source.quote} is not `volatile`: the compiler may merge or delete it, so it \
      cannot be one device event"
  if outputs.size > 1 || outputs.any (·.ref.isSome) then
    cx.fail line s!"device asm {source.quote}: only one output, the expression's result, is supported"

/-- The pointer to field `idx` of a packed struct (L08), from the pointer type `base` to it:
`(host size, bit offset)` of a bit-pointer, or `(0, byte offset)` of a byte pointer. The
compiler's rule (`Type.packedStructFieldPtrInfo`): the field's bit offset is the sum of the
earlier fields' bit sizes, plus the base's bit offset if the base is a bit-pointer, whose host it
keeps. Otherwise the host is the struct: `(bits + 7) / 8` bytes (LLVM) or its ABI size (the
self-hosted x86_64 backend), both accepted (`hosts`). A field at a byte boundary whose bit size
fills its ABI size can be a byte pointer instead. `none`: not a packed struct field, or a
size the exporter does not give. -/
def packedFieldPtr? (types : Array Ty) (layouts : Array Layout) (base : TyId) (idx : Nat) :
    Option (Array Nat × Nat × Option Nat) := do
  let some (.ptr _ _ s) := types[base]? | none
  let some (.struct _ "packed" fields) := types[s]? | none
  let (_, fty) ← fields[idx]?
  let bits ← packedBits types s
  let fieldBits ← packedBits types fty
  let bl := layouts[base]?.getD {}
  let bit := bl.bitPtrOffset + packedFieldBit types fields idx
  let hosts ← if bl.hostSize != 0 then pure #[bl.hostSize] else do
    let abi ← (layouts[s]?).bind (·.size)
    pure (if abi == (bits + 7) / 8 then #[abi] else #[(bits + 7) / 8, abi])
  let fieldAbi ← (layouts[fty]?).bind (·.size)
  let bytePtr := if bit % 8 == 0 && 8 * fieldAbi == fieldBits then some (bit / 8) else none
  pure (hosts, bit, bytePtr)

/-- Cross-boundary packed layout (L08): the exporter's pointer to a packed struct field (its
`host_size` and `bit_offset`, or a byte pointer) is the one the model computes from the struct's
field bit sizes (`packedFieldPtr?`); a mismatch is rejected, with `PACKED_LAYOUT`.

`@fieldParentPtr` to a packed struct is rejected, from a bit-pointer and from a byte pointer
alike: the LLVM backend computes another address than the struct's on every supported Zig
version (ReleaseSafe; `docs/upstream/field-parent-ptr-packed.md`). -/
def CheckCtx.checkPackedLayout (cx : CheckCtx) (line : Nat) (ty : TyId) (op : Op) :
    Except String Unit := do
  let (base, field, idx) ← match op with
    | .fieldPtr b idx => match cx.valTy? b with
      | some bt => pure (bt, ty, idx)
      | none => return
    | .fieldParentPtr .. =>
      if let some (.struct name "packed" _) := (ptrChild cx.types ty).bind (cx.types[·]?) then
        cx.fail line s!"`@fieldParentPtr` to the packed struct '{name}': the LLVM backend computes \
          another parent address (`docs/upstream/field-parent-ptr-packed.md`)"
      return
    | _ => return
  let some (.ptr _ _ s) := cx.types[base]? | return
  let some (.struct name "packed" fields) := cx.types[s]? | return
  -- A field outside the packed subset is `checkTy`'s type error, not a layout mismatch.
  unless (packedBits cx.types s).isSome && idx < fields.size do return
  let some (hosts, bit, bytePtr) := packedFieldPtr? cx.types cx.layouts base idx
    | cx.fail line s!"packed layout of '{name}' field {idx}: the struct, field or pointer \
        sizes are not in the AIR file (a bit-pointer needs them)"
  let fl := cx.layouts[field]?.getD {}
  let hostText := String.intercalate " or " (hosts.toList.map toString)
  let expected := s!"host_size {hostText}, bit_offset {bit}" ++
    (match bytePtr with | some o => s!", or a byte pointer at byte {o}" | none => "")
  let fail {α : Type} (got : String) : Except String α :=
    cx.fail line s!"packed layout mismatch: field {idx} of '{name}' through pointer type {base} \
      is {got} in the AIR file, the model computes {expected} (the field bit offsets are the sums \
      of the earlier fields' bit sizes)"
  if fl.hostSize == 0 then
    if bytePtr.isNone then fail s!"a byte pointer (type {field})"
  else if !hosts.contains fl.hostSize || fl.bitOffset != bit then
    fail s!"host_size {fl.hostSize}, bit_offset {fl.bitOffset} (type {field})"

/-- Scalar or vector integer shape: lane count, signedness and element width. -/
def CheckCtx.intShape? (cx : CheckCtx) (t : TyId) : Option (Option Nat × Bool × Nat) :=
  match cx.types[t]? with
  | some (.int s n) => some (none, s, n)
  | some (.vector len c) => match cx.types[c]? with
    | some (.int s n) => some (some len, s, n)
    | _ => none
  | _ => none

/-- Sentinel slicing (a `slice` of a type with a sentinel) needs the sentinel value for its own
check (`Zig.checkSentinelByte`), which the export records only for an 8-bit integer item on
Zig 0.16.0 and later. Without it, only a Sema `sentinelMismatch` check can stand in
(`sentinelCheckedSlices`); otherwise the sentinel is never checked, so the function is rejected
(`docs/illegal-behavior.md` row 24). -/
def CheckCtx.checkSentinelSlice (cx : CheckCtx) (line : Nat) (inst : Inst) : Except String Unit := do
  if let .slice .. := inst.op then
    if let some l := cx.layouts[inst.ty]? then
      if l.sentinel && l.sentinelByte.isNone && !cx.sentinelChecked.contains inst.id then
        throw s!"{cx.fnName}: near line {line}: sentinel slicing without a safety check needs the \
          exported sentinel value (only 8-bit integer sentinels on Zig 0.16.0 and later have \
          one); slice without the sentinel or keep runtime safety on"

/-- A NaN sentinel is rejected (fail closed, `docs/illegal-behavior.md` row 24): the sentinel of
an array type `[N:s]T` (`Layout.sentinelValue`), or the sentinel that a Sema `sentinelMismatch`
check compares (`ptr[0..n :s]`, as in `Allocator.allocSentinel`), when it is a float NaN of any
width and payload. A NaN never equals itself, so natively that check always panics
("sentinel mismatch": `allocSentinel(f32, n, std.math.nan(f32))` on 0.14.1-0.17.1, ReleaseSafe),
and a search for the sentinel (`std.mem.len`, `indexOfSentinel`) never finds it; no buffer with
such a sentinel has a provable contract. A pointer type's sentinel has no exported value; it only
matters through such a check or a sentinel slicing without one, which `checkSentinelSlice`
rejects. -/
def checkNanSentinel (f : Func) (insts : Array Inst) : Except String Unit := do
  for (t, id) in f.types.zipIdx do
    if let .array _ item true := t then
      if let (some (.float bits), some (.float w)) :=
          ((f.layouts[id]?).bind (·.sentinelValue), f.types[item]?) then
        if floatBitsNaN w bits then
          throw s!"{f.name}: the array type {id} has a NaN sentinel (`[N:nan]f{w}`), which is \
            outside the subset: a NaN never equals itself, so the sentinel can never be found or \
            checked; use a sentinel that is not a NaN"
  let nanConst (v : Val) : Bool := match v with
    | .float ty bits => match f.types[ty]? with
      | some (.float w) => floatBitsNaN w bits
      | _ => false
    | _ => false
  for check in safetyChecks "sentinelMismatch" insts do
    if let .inst id := check.ok then
      if let some { op := .cmp .eq a b, .. } := insts.find? (·.id == id) then
        if nanConst a || nanConst b then
          throw s!"{f.name}: a sentinel slicing with a NaN sentinel (`ptr[0..n :nan]`, as in \
            `allocSentinel(f, n, nan)`) is outside the subset: a NaN never equals itself, so its \
            `sentinelMismatch` safety check always panics natively; use a sentinel that is not a \
            NaN"

/-- A call of the `exactDivisionRemainder` panic handler must be the false branch of a safety
check (`Inst.safetyCheck?`) of a known kind (`exactDivisionChecks`): the float one, or a
comparison of integers. The emitter finds a float `@divExact` by its check and makes its
inexact quotients `.illegal` (`exactFloatDivs`); with the call in any other shape, or under
another comparison of floats, it would translate the division as an ordinary `div_trunc`, so
the function is rejected. -/
def CheckCtx.checkExactDivisionCall (cx : CheckCtx) (line : Nat) (inst : Inst) :
    Except String Unit := do
  let .call (.func name ..) _ := inst.op | pure ()
  unless panicMember? name == some "exactDivisionRemainder" do return
  let kind : Option ExactDivisionCheck :=
    (cx.exactDivisionChecks.find? (·.1 == inst.id)).map (·.2)
  match kind with
  | some (.float _) => pure ()
  | some (.compare a) =>
    unless ((cx.valTy? a).bind cx.intShape?).isSome do
      cx.fail line "the `exactDivisionRemainder` safety check compares neither a float quotient \
        with its floor nor integers, which is outside the subset"
  | some .unknown =>
    cx.fail line "the `exactDivisionRemainder` safety check does not compare for equality, \
      which is outside the subset"
  | none =>
    cx.fail line "a call of the `exactDivisionRemainder` panic handler outside a safety check \
      (a block that only branches on the checked condition) is outside the subset"

/-- Zig's bit counts return the smallest unsigned type able to represent the source width. -/
def bitCountWidth (n : Nat) : Nat := if n == 0 then 0 else Nat.log2 n + 1

/-- The operands of a shift (`what` names it in the message): `a` is an integer or a vector of
integers, and the count `b` is an integer with `a`'s vector length whose bits, read as a
natural number (`BitVec.toNat`, as the emitter reads them), are the count.

* Every shift but `<<|`: the count is unsigned and of exactly the `Log2Int` width of `a`'s
  lanes, as Sema types it. The emitter relies on the `Log2Int` count of a power-of-two width
  being in range (`Zig.shiftCountOk`), so a signed or wider count would be a value in the model
  where the native shift is poison.
* `<<|` (`saturating`), which is defined for every count: an unsigned count of any width (Zig
  0.15 and later pass a wider one on), or a constant that is not negative (Zig 0.14.1 gives a
  comptime-known count the operand's type, signed or not). Zig 0.14.1 also compiles a signed
  count that is not a constant; a negative one is not the natural number the model would read,
  so it is rejected (later versions reject the source).

Gives `a`'s type and its vector length. -/
def CheckCtx.checkShiftCount (cx : CheckCtx) (line : Nat) (what : String) (a b : Val)
    (saturating : Bool := false) : Except String (TyId × Option Nat) := do
  let some aty := cx.valTy? a | cx.fail line s!"{what} operand has no known type"
  let some bty := cx.valTy? b | cx.fail line s!"{what} count has no known type"
  let some (alen, _, abits) := cx.intShape? aty
    | cx.fail line s!"{what} requires an integer or integer vector operand"
  let some (blen, bsign, bbits) := cx.intShape? bty
    | cx.fail line s!"{what} count must be an unsigned integer or integer vector"
  if saturating then
    let constant := match b with | .int _ k => decide (k ≥ 0) | _ => false
    unless !bsign || constant do
      cx.fail line s!"{what}: a signed `<<|` count that is not a constant (Zig 0.14.1) is \
        outside the subset; use an unsigned count"
    unless alen == blen do cx.fail line s!"{what} count must preserve vector length"
  else
    if bsign then cx.fail line s!"{what} count must be an unsigned integer or integer vector"
    unless alen == blen && bbits == bitCountWidth (abits - 1) do
      cx.fail line s!"{what} count must have the unsigned Log2Int width and preserve vector length"
  pure (aty, alen)

/-! ### Operand agreement

Sema gives the operands of a value op one type (`Air.zig`: "Both operands are guaranteed to be
the same type"; a comparison coerces them first, `cmpNumeric` or peer types), and the emitter
reads the signedness, float format and vector length of that one type from one operand or from
the result (`fc.valSigned a`, `fc.isFloat a`). Lean's elaboration catches operands of two widths
or kinds, but not of two signednesses: hand-made AIR with `cmp_lt(u8, i8)` would be translated
as an unsigned comparison of a signed operand. So operands of two types are rejected; the only
ones Sema emits are the comparisons of two error sets and of two pointers (`checkOperandTypes`,
which also relates `trunc`'s result to its operand). The items of an `aggregate_init` of an array
or vector agree with the item type (`checkOp`); the shifts have their own rule
(`checkShiftCount`). -/

/-- The type of an operand, also of a `bool` or `void` literal (which carries no type id). -/
def CheckCtx.operandTy? (cx : CheckCtx) (v : Val) : Option TyId :=
  match v with
  | .bool _ => cx.types.findIdx? (· == .bool)
  | .void => voidConstTy? cx.types v
  | v => cx.valTy? v

/-- `x` and `y` are one type, possibly under two ids (`sameTyUpToIds`). -/
def CheckCtx.sameTy (cx : CheckCtx) (x y : TyId) : Bool :=
  x == y || sameTyUpToIds cx.types cx.layouts x y

/-- The type of the operand `v` of the op `what`, or a diagnostic. -/
def CheckCtx.knownOperandTy (cx : CheckCtx) (line : Nat) (what : String) (v : Val) :
    Except String TyId :=
  match cx.operandTy? v with
  | some t => pure t
  | none => cx.fail line s!"{what} operand has no known type"

/-- The operand types `tys` (not empty) of the op `what` are one type, which it gives. -/
def CheckCtx.checkTysAgree (cx : CheckCtx) (line : Nat) (what : String) (tys : Array TyId) :
    Except String TyId := do
  let some t := tys[0]? | cx.fail line s!"{what} has no operands"
  unless tys.all (cx.sameTy t) do
    cx.fail line s!"{what} operands of two types are outside the subset: Sema gives them one \
      type, whose signedness and format the translation reads"
  pure t

/-- The operands `vs` of the op `what` have one type, which it gives. -/
def CheckCtx.checkOperandsAgree (cx : CheckCtx) (line : Nat) (what : String) (vs : Array Val) :
    Except String TyId := do
  cx.checkTysAgree line what (← vs.mapM (cx.knownOperandTy line what))

/-- The lane count of a vector type, `none` for any other type. -/
def vectorLen? (types : Array Ty) (t : TyId) : Option Nat :=
  match types[t]? with
  | some (.vector n _) => some n
  | _ => none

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

/-- `t` is `bool` for no lane count, a vector of `len` `bool`s otherwise. -/
def boolLanes (types : Array Ty) (t : TyId) (len : Option Nat) : Bool :=
  match types[t]?, len with
  | some .bool, none => true
  | some (.vector n c), some m => n == m && types[c]? == some .bool
  | _, _ => false

/-- The result of an overflow op on operands of type `aty`: the pair of `aty` and its overflow
bit, a `u1` lane by lane. -/
def CheckCtx.checkOverflowPair (cx : CheckCtx) (line : Nat) (what : String) (ty aty : TyId) :
    Except String Unit := do
  let some (alen, _, _) := cx.intShape? aty
    | cx.fail line s!"{what} requires an integer or integer vector operand"
  let some (.tuple fields) := cx.types[ty]?
    | cx.fail line s!"{what} result must be a pair tuple"
  unless fields.size == 2 && fields[0]? == some aty do
    cx.fail line s!"{what} result must pair the operand type with its overflow bit"
  let some flagTy := fields[1]? | cx.fail line s!"{what} result is missing its overflow bit"
  unless cx.intShape? flagTy == some (alen, false, 1) do
    cx.fail line s!"{what} flag must be u1 with the operand vector length"

/-- Zig compares values of type `t` (`Type.isSelfComparable`): numbers and vectors of them in
every comparison; with `==`/`!=` (`equality`) also `bool`, `void`, error sets, enums, packed
structs and unions and optionals of such a type. A pointer that is not a slice is compared by
its address in every comparison (Sema's own checks order single and many pointers). Exhausted
fuel answers `false`. -/
def selfComparable (types : Array Ty) (t : TyId) (equality : Bool) : (fuel : Nat := 64) → Bool
  | 0 => false
  | fuel + 1 => match types[t]? with
    | some (.int ..) | some (.float _) => true
    | some (.vector _ c) => selfComparable types c equality fuel
    | some .bool | some .void | some (.errorSet _) | some (.enum ..) => equality
    | some (.struct _ "packed" _) | some (.union _ "packed" _ _) => equality
    | some (.ptr size ..) => size != "slice"
    | some (.optional c) => equality && selfComparable types c equality fuel
    | _ => false

/-- The value ops whose operands and result Sema gives one type (`Air.zig`: "the result type is
the same as both operands"): a name for the diagnostic and the operands. -/
def Op.uniformOperands? : Op → Option (String × Array Val)
  | .arith _ _ a b => some ("arithmetic", #[a, b])
  | .div _ a b | .divFloat a b => some ("division", #[a, b])
  | .minMax _ a b => some ("@min/@max", #[a, b])
  | .bit _ a b | .boolAnd a b | .boolOr a b => some ("bitwise op", #[a, b])
  | .mulAdd a b c => some ("@mulAdd", #[a, b, c])
  | .not a => some ("not", #[a])
  | .neg a => some ("negation", #[a])
  | .select _ a b => some ("@select", #[a, b])
  | _ => none

/-- Operand agreement (see above) for every value op without a rule of its own: the operands
have one type, and the result is that type (`Op.uniformOperands?`), its overflow pair
(`@addWithOverflow`, …), its unsigned counterpart (`@abs` of an integer) or `bool` lane by lane
(a comparison). Also the shapes the emitter assumes: `neg` of a float (Sema negates an integer
as `0 - x`), a `bool` vector predicate of `@select`, and a comparison of a type Zig compares. -/
def CheckCtx.checkOperandTypes (cx : CheckCtx) (line : Nat) (ty : TyId) (op : Op) :
    Except String Unit := do
  if let some (what, vs) := op.uniformOperands? then
    let t ← cx.checkOperandsAgree line what vs
    unless cx.sameTy t ty do cx.fail line s!"{what} result must have its operands' type"
  match op with
  | .neg _ =>
    unless floatLanes cx.types ty do
      cx.fail line "negation of an integer is outside the subset (Sema negates an integer as `0 - x`)"
  | .select pred _ _ =>
    let pty ← cx.knownOperandTy line "@select predicate" pred
    let len := vectorLen? cx.types ty
    unless len.isSome && boolLanes cx.types pty len do
      cx.fail line "@select predicate must be a bool vector of the operands' length"
  | .withOverflow _ a b =>
    let t ← cx.checkOperandsAgree line "overflow op" #[a, b]
    cx.checkOverflowPair line "overflow op" ty t
  | .abs a =>
    let t ← cx.knownOperandTy line "@abs" a
    match cx.intShape? t with
    | some (len, _, bits) =>
      unless cx.intShape? ty == some (len, false, bits) do
        cx.fail line "@abs of an integer must give the unsigned integer of its width"
    | none => unless cx.sameTy t ty do cx.fail line "@abs result must have its operand's type"
  | .trunc a =>
    -- `Air.zig` `trunc`: the same signedness and at most the operand's width. `Zig.trunc` of a
    -- wider result would zero-extend, a meaning `@truncate` does not have.
    let t ← cx.knownOperandTy line "@truncate" a
    let ok := match cx.intShape? t, cx.intShape? ty with
      | some (alen, asign, abits), some (rlen, rsign, rbits) =>
        alen == rlen && asign == rsign && rbits ≤ abits
      | _, _ => false
    unless ok do
      cx.fail line "@truncate must give an integer of the operand's signedness and vector length \
        and at most its width"
  | .cmp cop a b =>
    let aty ← cx.knownOperandTy line "comparison" a
    let bty ← cx.knownOperandTy line "comparison" b
    -- Sema compares two error sets (`zirCmpEq`) and, in its own checks, two pointers of other
    -- types without coercing them: by error name and by address.
    let both (p : Ty → Bool) : Bool := (cx.types[aty]?.any p) && (cx.types[bty]?.any p)
    unless both (· matches .errorSet _) || both (· matches .ptr "one" .. | .ptr "many" .. | .ptr "c" ..) do
      discard <| cx.checkTysAgree line "comparison" #[aty, bty]
    unless selfComparable cx.types aty (cop == .eq || cop == .ne) do
      cx.fail line "a comparison of a type that Zig does not compare with this operator is \
        outside the subset"
    unless boolLanes cx.types ty (vectorLen? cx.types aty) do
      cx.fail line "comparison result must be `bool`, lane by lane for vector operands"
  | _ => pure ()

/-- The union and field names of field `idx` of the union `uty` if that field is `noreturn`
(`uninhabitedTy`): a variant that is never active. -/
def uninhabitedUnionField? (types : Array Ty) (uty : TyId) (idx : Nat) : Option (String × String) :=
  match types[uty]? with
  | some (.union name _ _ fields) => match fields[idx]? with
    | some (f, t) => if uninhabitedTy types t then some (name, f) else none
    | none => none
  | _ => none

/-- An instruction that activates, reads or points to a `noreturn` variant of a union. Zig code
that reaches one is unreachable, so the variant has no value in the translation; fail closed
instead of emitting one. -/
def CheckCtx.checkNoreturnVariant (cx : CheckCtx) (line : Nat) (ty : TyId) (op : Op) :
    Except String Unit := do
  let pointee (v : Val) : Option TyId := (cx.valTy? v).bind (ptrChild cx.types)
  let (what, hit) := match op with
    | .unionInit idx _ => ("union_init of", uninhabitedUnionField? cx.types ty idx)
    | .structFieldVal s idx =>
      ("a read of", (cx.valTy? s).bind (uninhabitedUnionField? cx.types · idx))
    | .fieldPtr b idx => ("a pointer to", (pointee b).bind (uninhabitedUnionField? cx.types · idx))
    | .setUnionTag p (.enumTag _ v) =>
      ("set_union_tag to", (pointee p).bind fun uty => do
        let some (.union _ _ (some tagTy) fields) := cx.types[uty]? | none
        let some (.enum _ _ _ tags) := cx.types[tagTy]? | none
        let (name, _) ← tags.find? (fun (t : String × Int) => t.2 == v)
        uninhabitedUnionField? cx.types uty
          (← fields.findIdx? (fun (field : String × TyId) => field.1 == name)))
    | _ => ("", none)
  if let some (u, f) := hit then
    cx.fail line s!"{what} the noreturn variant '{f}' of union '{u}': the variant has no \
      values, so this code is unreachable in Zig and outside the subset"

mutual

partial def checkInst (cx : CheckCtx) (line : Nat) (inst : Inst) : Except String Nat := do
  checkTy cx.fnName cx.types cx.layouts line inst.ty
  cx.checkBitPtrSource line inst.ty inst.op
  cx.checkSentinelSlice line inst
  cx.checkExactDivisionCall line inst
  let line ← checkOp cx line inst.ty inst.op cx.tryErrorExits[inst.id]?
  -- Inline asm: A01's operand/effect-contract checks (in `checkOp`, with specific messages) come
  -- first, then the L13 allowlist.
  cx.checkAsmEffect line inst.op
  pure line

partial def checkOp (cx : CheckCtx) (line : Nat) (ty : TyId) (op : Op)
    (cachedTryExit : Option Bool := none) : Except String Nat := do
  let fnName := cx.fnName
  cx.checkVolatile line ty op
  cx.checkPackedLayout line ty op
  cx.checkPaddedAtomic line op
  cx.checkOutlineAtomic line op
  cx.checkSeqCstLowering line op
  cx.checkStage2Backend line op
  cx.checkFloatMod line op
  cx.checkIntMul line op
  cx.checkShlSat line op
  cx.checkPaddedUnion line ty op
  cx.checkIntLowering line op
  cx.checkPaddedPackedStruct line ty op
  cx.checkLongDoubleCall line op
  cx.checkMulAdd line op
  cx.checkNoreturnVariant line ty op
  cx.checkOperandTypes line ty op
  match op with
  | .arith _ mode _ _ =>
    -- Emit maps a float `add`/`sub`/`mul` to the IEEE op and ignores `mode`: reject a float
    -- operand (scalar or a vector of floats) with a wrapping or saturating mode (Zig has none
    -- today) instead of guessing.
    if mode != .checked && mode != .unchecked then
      let elemTy := match cx.types[ty]? with
        | some (.vector _ c) => cx.types[c]?
        | t => t
      if let some (.float _) := elemTy then
        throw s!"{fnName}: near line {line}: wrapping/saturating float arithmetic is outside the subset"
    pure line
  | .splat a =>
    -- From Zig 0.17.0 a runtime `@splat` to an array is also `splat`: every item is the operand,
    -- whose type is the array's item type, and a sentinel follows them (the type's exported
    -- sentinel, as for `aggregate_init`).
    match cx.types[ty]? with
    | some (.vector ..) => pure ()
    | some (.array _ child _) =>
      cx.needSentinelValue line "splat" ty
      unless cx.valTy? a == some child do
        cx.fail line "an array splat whose operand is not of the array's item type is outside the subset"
    | _ => cx.fail line "splat to a type other than a vector or an array is outside the subset"
    pure line
  | .permuteBits op a =>
    let some aty := cx.valTy? a | cx.fail line "bit permutation operand has no known type"
    let some (_, _, bits) := cx.intShape? aty
      | cx.fail line "bit permutation requires an integer or integer vector operand"
    unless aty == ty do
      cx.fail line "bit permutation result must preserve the operand type"
    if op == .byteSwap && bits % 8 != 0 then
      cx.fail line "byte swap requires an integer width evenly divisible by 8"
    pure line
  | .countBits _ a =>
    let some aty := cx.valTy? a | cx.fail line "bit count operand has no known type"
    let some (alen, _, bits) := cx.intShape? aty
      | cx.fail line "bit count requires an integer or integer vector operand"
    let some (rlen, signed, width) := cx.intShape? ty
      | cx.fail line "bit count result must be an unsigned integer or integer vector"
    unless alen == rlen && !signed && width == bitCountWidth bits do
      cx.fail line "bit count result must preserve vector length and have the unsigned count width"
    pure line
  | .shlWithOverflow a b =>
    let (aty, _) ← cx.checkShiftCount line "shift-overflow" a b
    cx.checkOverflowPair line "shift-overflow" ty aty
    pure line
  | .shift op a b =>
    let (aty, _) ← cx.checkShiftCount line "shift" a b (saturating := op == .shlSat)
    unless aty == ty do
      cx.fail line "shift result must preserve the operand type"
    pure line
  | .intCast _ a =>
    if ((cx.valTy? a).map (fun id => hasErrorStorage cx.types id)).getD false || hasErrorStorage cx.types ty then
      cx.fail line "integer/error casts require compiler-wide finalized error ordinals and are outside the finite symbolic error-storage fragment"
    pure line
  | .bitcast _ a =>
    -- Only Sema's placeholder for a comptime-resolved local makes address 0 a non-allowzero
    -- pointer; `Canon.lean`'s `dropDeadAllocPlaceholders` drops it unless something reads it.
    if (a matches .int _ 0) && singlePtrTy cx.types cx.layouts ty then
      cx.fail line "a read of the address-0 placeholder that the compiler leaves for a comptime-resolved local is outside the subset"
    let sourceTy := cx.valTy? a <|> voidConstTy? cx.types a
    let isError (t : Option Ty) := match t with | some (.errorSet _) => true | _ => false
    if isError (sourceTy.bind (cx.types[·]?)) != isError (cx.types[ty]?) then
      -- `@intFromError`/`@errorFromInt` (L10): the code of the error integer `u<bits>` in the
      -- compilation's numbering, which the exporter writes after analysis.
      let intSide := if isError (cx.types[ty]?) then sourceTy.bind (cx.types[·]?) else cx.types[ty]?
      unless intSide == some (.int false cx.errBits) do
        cx.fail line s!"an integer/error cast to or from a type other than the error integer \
          u{cx.errBits} is outside the subset"
      checkErrorTable cx.fnName cx.errorTable cx.errBits "an integer/error cast"
      return line
    if let some aty := sourceTy then
      -- A slice is a pointer and a length (`Zig.Slice`), every other value is not: a cast with a
      -- slice (or an optional slice) on one side only would be emitted as the operand itself at
      -- another Lean type. Zig has no such cast (`@ptrCast` of a slice casts its `.ptr`:
      -- `slice_ptr`, then the cast), so only hand-made AIR has it.
      let sliceLike (t : TyId) : Bool :=
        let isSlice (t : TyId) : Bool := cx.types[t]? matches some (.ptr "slice" ..)
        isSlice t || match cx.types[t]? with
          | some (.optional c) => isSlice c
          | _ => false
      if sliceLike aty != sliceLike ty then
        cx.fail line "a cast between a slice (a pointer and a length) and a type that is not a \
          slice is outside the subset: Zig has no such cast (`@ptrCast` of a slice casts its \
          `.ptr`), and the two sides are different values in the model"
      -- Sema's in-memory coercion of an aggregate, optional or error union (`return f();` into a
      -- larger error set): the value itself.
      if inMemoryCoercion? cx.types cx.layouts aty ty then return line
      let bothErrors := isError (cx.types[aty]?) && isError (cx.types[ty]?)
      -- A Zig ≤0.16 representation cast decides its error storage itself (`reprBitSize`: the
      -- compilation's codes in the items on 0.14.1/0.15.2, rejected otherwise).
      if aty != ty && !bothErrors &&
          (hasErrorStorage cx.types aty || hasErrorStorage cx.types ty) &&
          !cx.bitCast.any (reprCastApplies · cx.types aty ty) then
        cx.fail line "an opaque bitcast involving optional, aggregate or error-union error storage is outside the finite symbolic error-storage fragment"
      -- Changing only const qualification preserves the decoder and pointer
      -- representation even when the unchanged pointee graph is recursive.
      let qualifierPointer (id : TyId) : Option (Bool × TyId × String × Bool × TyId) := do
        let (optional, pid) ← match cx.types[id]? with
          | some (.optional pid) => some (true, pid)
          | some (.ptr ..) => some (false, id)
          | _ => none
        let .ptr kind isConst child ← cx.types[pid]? | none
        return (optional, pid, kind, isConst, child)
      let qualifierOnly := ((do
        let (aopt, apid, akind, aconst, achild) ← qualifierPointer aty
        let (bopt, bpid, bkind, bconst, bchild) ← qualifierPointer ty
        let a ← cx.layouts[aty]?
        let b ← cx.layouts[ty]?
        let ap ← cx.layouts[apid]?
        let bp ← cx.layouts[bpid]?
        return aopt == bopt && akind == bkind && aconst != bconst && achild == bchild &&
          a.size.isSome && a.align.isSome && ap.size.isSome && ap.align.isSome &&
          ap.ptrAlign.isSome && a == b && ap == bp : Option Bool)).getD false
      -- Wrapping an exact non-null single pointer in its own optional type
      -- emits only the existing Ptr-to-Option coercion. No pointee/decoder changes.
      let optionalWrapOnly := ((do
        let .ptr "one" _ _ ← cx.types[aty]? | none
        let .optional pid ← cx.types[ty]? | none
        let a ← cx.layouts[aty]?
        let b ← cx.layouts[ty]?
        return pid == aty && a.size.isSome && a.align.isSome &&
          a.ptrAlign.isSome && b.ptrAlign.isNone &&
          a == { b with ptrAlign := a.ptrAlign } : Option Bool)).getD false
      -- A code address carries no data storage: a function pointer may be reinterpreted,
      -- and a call through it dispatches over the table of its type (`.illegal` for any
      -- other block, L11).
      let castCapability (t : TyId) : Option Bool :=
        if (cx.types[t]?.map isFnTy).getD false then some false else castErrorCapability cx.types t
      -- The opaque round trip, for every pointee type and in every allocator model: erasing
      -- `*T` to a pointer to an opaque type (an allocator's `ctx`, `Io.userdata`, a futex
      -- address, a handle `*H` of a declared `opaque {}`) and recovering `*T` from one
      -- (`@ptrCast(@alignCast(ud))`). The pointer keeps its block and offset (`Zig.Ptr`); the
      -- cast changes no byte, and the opaque pointer itself cannot be loaded through. Every
      -- access through the recovered pointer is checked as any typed access (`memAccess`) and
      -- decodes the bytes there: exactly what a store of `T` wrote, and `.unspecified` for bytes
      -- another type wrote, never a value (`ZigLean/Mem/ForeignBytes.lean`: an error fragment
      -- read as integer bits or a pointer, a nonzero integer code or a mixed code read as an
      -- error, handle bytes read by any other decoder; the zero code reads as "no error", as
      -- natively). `.unspecified` is no native stop (`Error.nativeStops`), so no proof drops it:
      -- a recovery as another type is a conservative over-approximation where native code reads
      -- the error's number (`docs/architecture-audit/2026-12-17-error-storage-cast-rules.md`).
      -- Between two opaque pointees nothing is erased or recovered.
      let opaquePointee (t : TyId) : Bool :=
        ((ptrOrOptChild cx.types t).map (opaqueTy cx.types)).getD false
      let fromOpaque := opaquePointee aty && !opaquePointee ty
      let toOpaque := opaquePointee ty
      match ptrOrOptChild cx.types aty, ptrOrOptChild cx.types ty with
      | some source, some target =>
        unless qualifierOnly || optionalWrapOnly || fromOpaque || toOpaque do
          let some sourceCap := castCapability source
            | cx.fail line "a pointer cast has unresolved or cyclic symbolic storage provenance"
          let some targetCap := castCapability target
            | cx.fail line "a pointer cast has unresolved or cyclic symbolic storage provenance"
          if sourceCap != targetCap ||
              hasErrorStorage cx.types source != hasErrorStorage cx.types target ||
              ((sourceCap || targetCap) && !sameTyUpToIds cx.types cx.layouts source target) then
            -- The bytes behind the pointer are the compilation's error codes. With the numbering
            -- final (`error-table.air2lean`) the cast is a cast of storage like any other
            -- (`Allocator.create`/`destroy` of an `E!T`, L04): it changes no byte, and an access
            -- through it decodes foreign bytes as after a round trip through an opaque pointer
            -- (above): `.unspecified`, never a value (`ZigLean/Mem/ForeignBytes.lean`).
            if cx.errorTable.isNone then
              cx.fail line "a pointer cast exposing symbolic error storage as numeric or opaque bytes requires finalized error ordinals, which the AIR export lacks (`error-table.air2lean`, written by the patched compiler after analysis; docs/air-json.md §Error table)"
            checkErrorTable cx.fnName cx.errorTable cx.errBits
              "a pointer cast exposing symbolic error storage"
      | none, some target =>
        unless castCapability target == some false do
          cx.fail line "recovering a symbolic error pointer from an integer value needs unsupported storage provenance"
      | _, _ => pure ()
    -- Zig 0.17: an array, vector or enum on either side is a logical-bit-order cast
    -- (`Air2Lean/BitCast.lean`); a shape the model lacks is rejected, never translated with the
    -- ≤0.16 memory rules below.
    if let some aty := sourceTy then
      if cx.bitCast.any (logicalBitCastApplies · cx.types aty ty) then
        match logicalBitCastShapes cx.types aty ty with
        | .ok _ => return line
        | .error e => cx.fail line e
    let isVector (t : Option TyId) : Bool := match t.bind (cx.types[·]?) with
      | some (.vector ..) => true | _ => false
    -- Up to 0.16.0 a vector `@bitCast` is the lane-wise `[n]T` ↔ `@Vector(n, T)`
    -- (`vectorLaneCast?`) or a representation cast of the vector's memory image below (L09).
    if (isVector (some ty) || isVector sourceTy) && sourceTy != some ty then
      unless cx.bitCast == some .memory do
        cx.fail line "a bitcast to, from, or between different vector types is outside the subset"
      if let some aty := sourceTy then
        if (vectorLaneCast? cx.types aty ty).isSome then return line
    -- A vector has no defined byte layout, so a `@ptrCast` between it and another pointee is
    -- illegal behaviour that no safety check catches (langref §Vectors); the model would read
    -- its bytes as an array (`docs/illegal-behavior.md`).
    let pointee (t : Option TyId) : Option TyId := t.bind (ptrOrOptChild cx.types)
    if (isVector (pointee (some ty)) || isVector (pointee sourceTy)) &&
        pointee sourceTy != pointee (some ty) then
      cx.fail line "a pointer cast between a vector and another pointee type is illegal behaviour \
        (a vector has no defined byte layout); copy the lanes with `@bitCast` or an array instead"
    -- `@intFromPtr`/`@ptrFromInt`/`@ptrCast`/`@alignCast`/`@constCast`/`@volatileCast` all
    -- normalize to a plain `bitcast`; `Emit.lean` picks the ptr<->int direction from the operand
    -- and result types and uses `Zig.ptrAddr`/`Zig.ptrFromAddr` (M20). An optional pointer
    -- (`?*T`) is `Option Zig.Ptr` in the model, null = `none` = address 0: a bitcast to another
    -- optional pointer (a `@constCast`) is a no-op, and one from a pointer is Lean's coercion
    -- `Zig.Ptr → Option Zig.Ptr` (wrapping). Three more casts have explicit rules
    -- (`ZigLean/Mem/Repr.lean`) in every Zig version: `?*T` → `*U` (`@ptrCast`) unwraps and
    -- requires non-null (`Zig.optPtrUnwrap`), `?*T` → `usize` (`@intFromPtr`) gives 0 for null
    -- (`Zig.optPtrAddr`), and `usize` → `?*T` (`@ptrFromInt`) gives null for 0
    -- (`Zig.optPtrFromAddr`). They are pointer casts, not `@bitCast`s: Sema rejects a `@bitCast`
    -- to or from an optional pointer in 0.16.0 and 0.17.1 alike, so 0.17.0's redefinition of
    -- `@bitCast` (`BitCast.logical`) does not reach them, and 0.17.1 writes the same three casts
    -- as `ptr_cast`, `int_from_ptr` and `ptr_from_int` where 0.16.0 writes `bitcast`
    -- (`Canon.lean` `versionTags`). A context without a version rejects them. Any other bitcast
    -- to or from an optional pointer is rejected.
    let isOptPtr (t : TyId) : Bool := match cx.types[t]? with
      | some (.optional c) => match cx.types[c]? with | some (.ptr ..) => true | _ => false
      | _ => false
    -- A C/allowzero pointer and an ordinary optional single/many pointer convert with explicit
    -- null mapping (`Zig.ptrToOptional`/`Zig.ptrOfOptional`); address zero is `none`.
    let isOptScalarPtr (t : TyId) : Bool := (cx.types[t]?.map (optScalarPtr cx.types)).getD false
    match sourceTy with
    | some aty =>
      let isPtr (t : TyId) : Bool := match cx.types[t]? with | some (.ptr ..) => true | _ => false
      let isUsize (t : TyId) : Bool := cx.types[t]? == some (.int false (8 * ptrBytesOf cx.layouts))
      let versioned := cx.bitCast.isSome
      let nullable (t : TyId) := nullablePtrTy cx.types cx.layouts t
      -- `?*allowzero T`/`?[*c]T` (payload and flag) is a value only: Zig 0.16.0 and 0.17.1
      -- miscompile its `@ptrCast` and `@ptrFromInt` (`docs/upstream/optional-nullable-casts.md`),
      -- so no cast to, from or between such optionals is translated.
      let optNullable := optNullablePtrTy cx.types cx.layouts
      if (optNullable aty || optNullable ty) && aty != ty then
        cx.fail line "a cast to or from an optional C/allowzero pointer (`?*allowzero T`, \
          `?[*c]T`) is outside the subset: Zig miscompiles it; unwrap and cast the payload"
      -- A nullable slice (`[]allowzero T`) keeps its nullability: no cast to or from another
      -- slice nullability or another type.
      let nullableSlice (t : TyId) : Bool := nullable t && match cx.types[t]? with
        | some (.ptr "slice" ..) => true
        | _ => false
      if (nullableSlice aty || nullableSlice ty) && !(nullableSlice aty && nullableSlice ty) then
        cx.fail line "a cast between a nullable slice (`[]allowzero T`) and another type is \
          outside the subset"
      -- A nullable pointer is never optional, so at most one side is the optional pointer (an
      -- optional of a nullable pointer was rejected above).
      if (isOptPtr ty && nullable aty) || (isOptPtr aty && nullable ty) then
        unless isOptScalarPtr (if isOptPtr ty then ty else aty) do
          cx.fail line "converting between a C/allowzero pointer and an optional slice is outside the qualified pointer fragment"
        return line
      let unwrapRule := versioned && optSinglePtrTy cx.types cx.layouts aty &&
        (singlePtrTy cx.types cx.layouts ty || isUsize ty)
      let fromAddrRule := versioned && isUsize aty && optSinglePtrTy cx.types cx.layouts ty
      if (isOptPtr aty && !isOptPtr ty && !unwrapRule) ||
          (isOptPtr ty && !isOptPtr aty && !isPtr aty && !fromAddrRule) then
        throw s!"{fnName}: near line {line}: a bitcast between an optional pointer (`?*T`) and \
          another type is outside the subset"
      -- A packed struct or union is a bitcast of its backing integer only (`Zig.Packed`,
      -- `Zig.PackedU`; 0.16.0 builds a packed union from its field this way). Up to 0.16.0 an
      -- array, `extern` struct or `extern` union is a representation cast (`Zig.reprCast`):
      -- encode, then decode the other type from the same bytes, padding bytes undefined.
      if cx.bitCast.any (reprCastApplies · cx.types aty ty) then
        let side (t : TyId) : Bool := match cx.types[t]? with
          | some (.int ..) | some (.float _) | some .bool | some (.struct _ "packed" _)
          | some (.union _ "packed" none _) | some (.vector ..) => true
          | _ => reprAggregate cx.types t
        unless side aty && side ty do
          cx.fail line "a Zig ≤0.16 representation `@bitCast` between an array, `extern` struct, \
            `extern` union or vector and a type other than an integer, float, `bool`, packed \
            struct, packed union, array, `extern` struct, `extern` union or vector is outside \
            the subset (an `auto` struct, tuple or tagged union has no guaranteed layout: Sema \
            rejects its `@bitCast`)"
        -- An array and a vector of other items: 0.16.0's LLVM `bitCast` reinterprets memory
        -- only when the source's items fill whole bytes; otherwise it copies item by item into
        -- lanes of another type, which is no representation cast.
        let sourceItem : Option TyId := match cx.types[aty]?, cx.types[ty]? with
          | some (.array _ c _), some (.vector ..) | some (.vector _ c), some (.array ..) => some c
          | _, _ => none
        if let some c := sourceItem then
          unless byteStridedLane cx.types cx.layouts c do
            cx.fail line "a Zig ≤0.16 `@bitCast` between an array and a vector of another item \
              type whose source items do not fill whole bytes is outside the subset"
        -- A sentinel array and a vector: up to 0.15.2 the LLVM `bitCast` copies `arrayLen`
        -- items (without the sentinel), which is neither the lane-wise nor the memory cast.
        let sentinelArray (t : TyId) : Bool := cx.types[t]? matches some (.array _ _ true)
        if (sentinelArray aty && isVectorTy cx.types ty) ||
            (sentinelArray ty && isVectorTy cx.types aty) then
          cx.fail line "a Zig ≤0.16 `@bitCast` between a sentinel-terminated array and a vector \
            is outside the subset (the compilers disagree on whether the sentinel is an item); \
            cast through an array without a sentinel"
        -- The bytes are decoded with the profile's storage encodings (`Dialect.intPadding`;
        -- the self-hosted x86_64 backend reads a `u24`'s padding byte as part of its value).
        if cx.dialect.any (·.intPadding == .unknown) &&
            (storesPaddedInt cx.types cx.layouts aty || storesPaddedInt cx.types cx.layouts ty) then
          cx.fail line s!"a Zig ≤0.16 representation `@bitCast` of an integer with padding bits \
            (a `uN`/`iN` whose width is not 8 * its ABI size, or a type holding one) is outside \
            the subset for backend '{(cx.dialect.map (·.backend)).getD ""}': how a load reads \
            the padding bits depends on the backend; export with a schema-12 profile of the \
            LLVM or self-hosted x86_64 backend"
        let autoItems := cx.dialect.any (·.version.bitCastAutoItems)
        -- Error storage in the items is the error integer over the compilation's numbering.
        if autoItems && cx.errorTable.isSome &&
            (hasErrorStorage cx.types aty || hasErrorStorage cx.types ty) then
          checkErrorTable cx.fnName cx.errorTable cx.errBits "a representation cast of error storage"
        let bitSize (t : TyId) : Except String Nat :=
          (reprBitSize cx.types cx.layouts t autoItems (errBits := cx.errBits)
            (errTable := cx.errorTable.isSome)).mapError fun part =>
            s!"{fnName}: near line {line}: a Zig ≤0.16 representation `@bitCast` involving \
              {part} is outside the subset"
        let abits ← bitSize aty
        let bbits ← bitSize ty
        unless abits == bbits do
          cx.fail line s!"a Zig ≤0.16 representation `@bitCast` between types of {abits} and \
            {bbits} bits (`@bitSizeOf`) is outside the subset"
        checkMemTy fnName cx.types cx.layouts line aty cx.errBits (reprCast := true)
        checkMemTy fnName cx.types cx.layouts line ty cx.errBits (reprCast := true)
        return line
      let kind (t : TyId) : String := match cx.types[t]? with
        | some (.struct _ "packed" _) | some (.union _ "packed" none _) => "packed"
        | some (.struct ..) | some (.array ..) | some (.union ..) | some (.tuple _) => "agg"
        | some (.int ..) => "int"
        | _ => "other"
      if aty == ty then return line
      -- Integers and floats (`Zig.Float.toBits?`/`ofBits`, or the operand itself between
      -- integers) keep their bits: Sema requires equal `@bitSizeOf`, and the emitted cast has
      -- no other width to give.
      let scalarBits (t : TyId) : Option Nat := match cx.types[t]? with
        | some (.int _ b) | some (.float b) => some b
        | _ => none
      if let (some abits, some bbits) := (scalarBits aty, scalarBits ty) then
        unless abits == bbits do
          cx.fail line s!"a `@bitCast` between an integer or float of {abits} bits and one of \
            {bbits} bits is outside the subset (Sema requires equal `@bitSizeOf`)"
      -- `void` has a bit representation from Zig 0.17 only (the logical path above).
      if cx.types[aty]? == some .void || cx.types[ty]? == some .void then
        cx.fail line "a `@bitCast` to or from `void` is outside the subset (Sema rejects it \
          before Zig 0.17, where `void` has no bit representation)"
      -- A packed struct or union and another packable scalar of the same bit size (a packed
      -- struct or union, a float, `bool`): the bits, through `Zig.Packed` (`packedScalarCast`).
      if packedScalarCast cx.types aty ty then return line
      match kind aty, kind ty with
      | "packed", "int" | "int", "packed" => pure line
      | "packed", _ | _, "packed" | "agg", _ | _, "agg" =>
        throw s!"{fnName}: near line {line}: a `@bitCast` of an aggregate other than a packed \
          struct or union to or from an integer is outside the subset"
      | _, _ => pure line
    | none => pure line
  | .setUnionTag ptr tag =>
    cx.memAccess line ptr
    let some (.union _ _ tagTy fields) := cx.pointee? ptr
      | cx.fail line "`set_union_tag` operand is not a pointer to a union"
    -- A union local held as a Lean value retags by the tag's field name: a constant.
    if let (some tagTy, .inst p) := (tagTy, ptr) then
      if cx.places.contains p then
        let named : Bool := match cx.types[tagTy]?, tag with
          | some (.enum _ _ _ tags), .enumTag _ v =>
            (tags.find? (·.2 == v)).any fun (name, _) => fields.any (·.1 == name)
          | _, _ => false
        unless named do
          cx.fail line "`set_union_tag` of a union local needs a constant tag that names a field"
    pure line
  | .isNullPtr _ ptr =>
    cx.memAccess line ptr
    let some (.optional _) := cx.pointee? ptr
      | cx.fail line "`is_null_ptr` operand is not a pointer to an optional"
    pure line
  | .isErrPtr _ ptr | .errPayloadPtr _ ptr | .errCodePtr ptr =>
    cx.memAccess line ptr
    let some (.errorUnion ..) := cx.pointee? ptr
      | cx.fail line "an error-union pointer op on a pointer to another type"
    pure line
  | .optPayloadPtr _ ptr =>
    cx.memAccess line ptr
    -- The payload of `?T` is at offset 0; of a C pointer (`*[*c]T`) it is the pointer itself.
    -- Any other pointee would make the emitted `pure p` a silent no-op.
    match cx.pointee? ptr with
    | some (.optional _) | some (.ptr "c" ..) => pure line
    | _ => cx.fail line "`optional_payload_ptr` operand is not a pointer to an optional"
  | .retLoad ptr => cx.memAccess line ptr; pure line
  | .load ptr => cx.memAccess line ptr; pure line
  | .store ptr v =>
    cx.memAccess line ptr
    -- `undefined` to a packed struct field: `Zig.storeUndefBits` makes only the field's bits
    -- undefined (a local with such a store is a stack block: `escapingAllocs`). A vector lane
    -- (`Zig.storeLane`) has no undefined-bits store.
    if v matches .undef _ && (cx.valTy? ptr).any (laneBitPtrTy cx.layouts) then
      cx.fail line "a store of `undefined` to a vector lane is outside the subset"
    pure line
  -- Orders that Sema rejects: a load that releases, a `cmpxchg` whose failure (a load) releases,
  -- and an RMW or `cmpxchg` that is `unordered` (the model has no such op:
  -- `ZigLean/Conc/AtomicWord.lean`). The export has no tag for a store that acquires.
  | .atomicLoad _ .release | .atomicLoad _ .acqRel =>
    cx.fail line "an atomic load with order `release` or `acq_rel` does not exist (Sema rejects it)"
  | .atomicLoad ptr _ => cx.memAccess line ptr; cx.atomicChild line ptr; pure line
  | .atomicStore ptr _ _ => cx.memAccess line ptr; cx.atomicChild line ptr; pure line
  | .cmpxchg _ _ _ _ _ .release | .cmpxchg _ _ _ _ _ .acqRel =>
    cx.fail line "a `cmpxchg` with failure order `release` or `acq_rel` does not exist \
      (Sema rejects it)"
  | .atomicRmw _ .unordered _ _ | .cmpxchg _ _ _ _ .unordered _ | .cmpxchg _ _ _ _ _ .unordered =>
    cx.fail line "an `unordered` RMW or `cmpxchg` does not exist (Sema rejects it)"
  | .atomicRmw op _ ptr _ => cx.memAccess line ptr; cx.atomicChild line ptr op; pure line
  | .cmpxchg _ ptr _ _ _ _ => cx.memAccess line ptr; cx.atomicChild line ptr; pure line
  | .fieldPtr base idx =>
    if let .inst b := base then
      if cx.places.contains b then
        -- A local held as a Lean value: the field is a projection of that value.
        cx.valueField line "struct_field_ptr" ((cx.valTy? base).bind (ptrChild cx.types)) idx
        return line
    -- A field pointer into memory needs the field offsets.
    let pty ← cx.memPtrTy line base
    let c := (ptrChild cx.types pty).get!
    checkMemTy fnName cx.types cx.layouts line c cx.errBits
    unless cx.fieldKnown c idx do
      cx.fail line "`struct_field_ptr` field index has no known offset"
    pure line
  | .fieldParentPtr fieldPtr idx =>
    if let .inst b := fieldPtr then
      if cx.localRoots.any (·.1 == b) || cx.places.contains b then
        let some (_, path) := cx.localPaths.find? (·.1 == b)
          | cx.fail line "local `@fieldParentPtr` needs a proven terminal struct field"
        let some source := cx.valTy? fieldPtr
          | cx.fail line "local `@fieldParentPtr` operand has no known type"
        unless (localParentPath? cx.types cx.layouts source ty idx path).isSome do
          cx.fail line "local `@fieldParentPtr` requires the matching terminal ordinary struct field and pointer types (packed, union and bit-pointer recovery are outside the subset)"
        -- An escaped local still uses the existing memory offset lowering below.
        if cx.places.contains b then return line
    let _ ← cx.memPtrTy line fieldPtr
    let some (.ptr _ _ parent) := cx.types[ty]?
      | cx.fail line "`@fieldParentPtr`'s result is not a pointer"
    checkMemTy fnName cx.types cx.layouts line parent cx.errBits
    unless cx.fieldKnown parent idx do
      cx.fail line "`@fieldParentPtr` field index has no known offset"
    pure line
  | .ptrElemVal p _ => cx.itemAccess line p; pure line
  -- A pure function indexes the items (`Array`); `checkProgram` checks the item type of a
  -- slice read in a function that uses memory.
  | .sliceElemVal .. => pure line
  -- An address only: the access through the field pointer is checked at its `load`/`store`.
  | .sliceFieldPtr len p =>
    unless cx.pointee? p matches some (.ptr "slice" ..) do
      cx.fail line "`ptr_slice_len_ptr`/`ptr_slice_ptr_ptr` operand is not a pointer to a slice"
    let field := (ptrChild cx.types ty).bind (cx.types[·]?)
    unless (if len then field == some (.int false (8 * ptrBytesOf cx.layouts))
        else field matches some (.ptr "many" ..)) do
      cx.fail line "`ptr_slice_len_ptr`/`ptr_slice_ptr_ptr` result is not a pointer to the slice's field"
    pure line
  | .memset p _ =>
    cx.itemAccess line p
    unless cx.hasLength p do
      cx.fail line "`memset` destination is not a slice or a pointer to an array"
    pure line
  | .ptrAdd _ p _ | .elemPtr p _ =>
    if let .elemPtr _ idx := op then
      if lanePtrTy cx.layouts ty then
        cx.lanePtr line ty p idx
        return line
    -- The result is a pointer to an item: its child is the item type.
    if let some pty := cx.valTy? p then
      if let some (.ptr "one" _ c) := cx.types[pty]? then
        if let some (.vector ..) := cx.types[c]? then
          cx.itemAccess line p
    let some child := ptrChild cx.types ty
      | cx.fail line "pointer arithmetic result is not a pointer"
    cx.knownSize line child
    pure line
  | .memcpy _ dst src =>
    -- Both operands have items of an encodable type (a single-item pointer to a scalar or to
    -- an opaque type has none).
    cx.itemAccess line src
    cx.itemAccess line dst
    let dty ← cx.memPtrTy line dst
    let some item := itemTy cx.types dty
      | cx.fail line s!"item access through pointer type {dty}, which has no items"
    cx.knownSize line item
    -- The count comes from the destination if it is a slice or array pointer, else the source.
    unless cx.hasLength dst (withVector := false) || cx.hasLength src do
      cx.fail line "`memcpy` has no operand with an item count (a slice or a pointer to an array)"
    pure line
  | .wrapOptional p =>
    -- `?*allowzero T` of a `*allowzero T` is `some p`, also at address zero; an ordinary `?*T`
    -- of a nullable pointer is a `bitcast` that maps zero to `none` (`Zig.ptrToOptional`).
    if (cx.valTy? p |>.map (nullablePtrTy cx.types cx.layouts) |>.getD false) &&
        !optNullablePtrTy cx.types cx.layouts ty then
      cx.fail line "wrapping a C/allowzero pointer as an ordinary optional pointer needs explicit null mapping"
    pure line
  | .slice .. => pure line
  | .arrayToSlice p =>
    let _ ← cx.memPtrTy line p
    -- The emitted slice takes its length from the pointee (`FCtx.itemsOf`).
    match cx.pointee? p with
    | some (.array ..) | some (.vector ..) => pure line
    | _ => cx.fail line "`array_to_slice` operand is not a pointer to an array"
  | .call callee _ =>
    match callee with
    | .func name true .. =>
      if let some symbol := externSymbol? name then
        throw s!"{fnName}: near line {line}: a call to the noreturn extern function '{symbol}' \
          is outside the subset (docs/air-json.md §Extern calls)"
      if (panicErrorFor? name).isNone then
        throw s!"{fnName}: near line {line}: noreturn callee '{name}' is not a known \
          panic-handler function (docs/generated-code.md §Panics)"
      pure line
    | .func .. => pure line
    -- A pointer to a function (`checkTy`), from an instruction or a constant address:
    -- `Emit.lean` dispatches on the address-taken functions of its type (`fnRefs`), and
    -- `checkIndirectCallTarget` rejects a provably unknown or incompatible fixed address (L11).
    | .inst _ | .ptrConst .. => pure line
    | _ => throw s!"{fnName}: near line {line}: an indirect call through a constant that is \
        not a function address is outside the subset"
  | .block body | .loop body => checkInsts cx line body
  | .condBr _ thenBody elseBody => do
    let _ ← checkInsts cx line thenBody
    let _ ← checkInsts cx line elseBody
    pure line
  | .switchBr _ cases elseBody | .loopSwitchBr _ cases elseBody => do
    for c in cases do
      let _ ← checkInsts cx line c.body
    let _ ← checkInsts cx line elseBody
    pure line
  | .tryPtr p errBody => do
    let pty ← cx.memPtrTy line p
    let some (.ptr "one" isConst unionTy) := cx.types[pty]?
      | cx.fail line "try_ptr requires a single pointer to an error union"
    let some (.errorUnion _ payload) := cx.types[unionTy]?
      | cx.fail line "try_ptr requires a pointer to an error union"
    unless cx.types[ty]? == some (.ptr "one" isConst payload) do
      cx.fail line "try_ptr result must be a pointer to the same payload with matching constness"
    for ptrTy in #[pty, ty] do
      let layout := cx.layouts[ptrTy]?.getD {}
      if layout.isVolatile then
        cx.fail line "try_ptr through a volatile pointer is outside the subset"
      if layout.hostSize != 0 then
        cx.fail line "try_ptr through a bit-pointer is outside the subset"
      if layout.ptrAlign.isNone then
        cx.fail line "try_ptr pointer type has no ptr_align in the AIR file"
    checkMemTy fnName cx.types cx.layouts line unionTy cx.errBits
    let exits := match cachedTryExit with
      | some exits => exits
      | none => tryErrorBodyExits errBody
    unless exits do
      cx.fail line "try_ptr error body must exit without fallthrough"
    let nested := errBody.foldl flattenInst #[]
    let emptyTargets : Std.HashSet InstId := {}
    let localTargets := nested.foldl (init := emptyTargets) fun targets i =>
      match i.op.effects.control with
      | .block _ | .loop _ => targets.insert i.id
      | _ => targets
    for i in nested do
      if let some target := i.op.effects.control.jumpTarget? then
        unless localTargets.contains target do
          cx.fail line "try_ptr error body must exit the function, not branch outside its body"
    let _ ← checkInsts cx line errBody
    pure line
  | .«try» _ errBody => do
    let _ ← checkInsts cx line errBody
    pure line
  | .line n => pure n
  | .retAddr =>
    -- Only `Raw.admitRetAddr` (translated mode) produces it; std mode keeps the marker.
    unless cx.allocatorModel == .translated do
      cx.fail line "@returnAddress is admitted only under --allocator-model translated"
    unless cx.types[ty]? == some (.int false (8 * ptrBytesOf cx.layouts)) do
      cx.fail line "@returnAddress must have type usize"
    pure line
  | .asm source isVolatile clobbers outputs inputs =>
    if op.isSpinHint && cx.types[ty]? != some .void then
      throw s!"{fnName}: near line {line}: a spin hint must return void"
    -- Every `%[name]` names one operand, as the compiler resolves it (`checkAsmOperandNames`),
    -- whether the block is allowlisted or a device event.
    if let .error e := checkAsmOperandNames source ((outputs ++ inputs).map (·.name)) then
      throw s!"{fnName}: near line {line}: asm {source.quote}: {e} (M21, A01)"
    -- A02 (premise ASM-07): every asm block starts with the direction flag clear, so none may
    -- leave it set. Whatever accepts the block (allowlist, device contract), a set DF at its
    -- end would reverse every later string instruction and break the ABI's DF = 0 at calls.
    if asmLeavesDirectionFlagSet cx.targetArch source then
      throw s!"{fnName}: near line {line}: asm {source.quote} leaves the direction flag set \
        (an 'std' that no later 'cld' clears): later string instructions and called functions \
        assume DF = 0 (System V / Windows x64 ABI; A02, premise ASM-07)"
    -- Register operands (M21) and the explicit effect contract (A01, `Air2Lean/AsmContract.lean`):
    -- every operand value is an integer, so `Emit.lean` can map it to a `BitVec`.
    let isIntTy (tid : TyId) : Bool := match cx.types[tid]? with | some (.int ..) => true | _ => false
    -- A01 memory-region contract (ASM-06): the allowlist entry declares every region that the
    -- block accesses through a pointer operand. Only a region's base may be a pointer operand.
    let regions := ((op.asmAllowEntry? cx.targetArch).map (·.regions)).getD []
    let regionBase (k : Nat) : Bool := regions.any (·.base == k)
    -- A single (not slice) non-volatile, non-allowzero pointer: its value is a model `Ptr`.
    let regionPtrTy (tid : TyId) : Bool := match cx.types[tid]? with
      | some (.ptr size _ _) =>
        size != "slice" && !((cx.layouts[tid]?.map fun l => l.isVolatile || l.allowzero).getD true)
      | _ => false
    if clobbers.contains "memory" && regions.isEmpty &&
        (asmPureEntry? source isVolatile clobbers outputs inputs).isNone then
      throw s!"{fnName}: near line {line}: an asm 'memory' clobber is outside the subset (M21): \
        it may write any memory, and neither a reviewed registry entry declares this block pure \
        (`Air2Lean/AsmContract.lean`'s `asmPureRegistry`) nor an allowlist entry declares its \
        memory regions (`Air2Lean/AsmAllowlist.lean`, A01)"
    -- One output can be the expression's own result (`-> T`, no `ref`); every other output
    -- is a store through its pointer `ref` (an lvalue output).
    let mut parsed : Array AsmOutput := #[]
    for (o, k) in outputs.zipIdx do
      let some po := parseAsmOutput o.constraint
        | throw s!"{fnName}: near line {line}: asm output constraint '{o.constraint}' is not a \
          register, read-write or memory output constraint (M21, A01)"
      parsed := parsed.push po
      let outTy ← match o.ref with
        | none =>
          if po.isEffect then
            throw s!"{fnName}: near line {line}: asm output '{o.name}' with constraint \
              '{o.constraint}' needs an lvalue operand: a read-write or memory output has a \
              location (A01)"
          pure ty
        | some r =>
          let some pty := cx.valTy? r
            | cx.fail line s!"asm output '{o.name}': operand has no known type"
          let some c := ptrChild cx.types pty
            | cx.fail line s!"asm output '{o.name}' is not a pointer"
          if (cx.layouts[pty]?.map (·.hostSize)).getD 0 != 0 then
            cx.fail line s!"asm output '{o.name}' is a bit-pointer"
          if let some (.ptr _ true _) := cx.types[pty]? then
            cx.fail line s!"asm output '{o.name}' writes through a const pointer"
          cx.memAccess line r
          pure c
      -- A region's base pointer (ASM-06) is a read-write register output: the instructions
      -- move it, they cannot make a pointer from nothing.
      let ptrOut := regionBase k && regionPtrTy outTy && po.readWrite && !po.memory
      if !isIntTy outTy && !ptrOut then
        throw s!"{fnName}: near line {line}: asm output is not an integer register value (M21), \
          nor a read-write pointer that an allowlisted memory region uses (A01)"
      if po.memory then
        match cx.types[outTy]? with
        | some (.int _ b) =>
          unless [8, 16, 32, 64].contains b do
            throw s!"{fnName}: near line {line}: asm memory output '{o.name}' is a {b}-bit \
              integer, not a whole 1, 2, 4 or 8 byte memory operand (A01)"
        | _ => pure ()
    if (outputs.filter (·.ref.isNone)).size > 1 then
      cx.fail line "an asm expression with two result outputs (malformed input in the AIR file)"
    -- Aliases (A01): two outputs that write the same local (or the same pointer value) leave the
    -- final value to the instructions' store order, which the contract does not fix.
    let written := outputs.filterMap (·.ref)
    let root? (v : Val) : Option InstId := match v with
      | .inst id => (cx.localRoots.find? (·.1 == id)).map (·.2)
      | _ => none
    for h : a in [0:written.size] do
      for h' : b in [a + 1:written.size] do
        let same := written[a] == written[b] ||
          match root? written[a], root? written[b] with
          | some x, some y => x == y
          | _, _ => false
        if same then
          throw s!"{fnName}: near line {line}: two asm outputs write the same location: their \
            final value depends on the store order, which the asm contract does not fix (A01)"
    -- Pinned registers and clobbers (A01): a clobbered register cannot also carry an operand,
    -- two outputs (or two inputs) cannot share one pinned register, and an input cannot share an
    -- early-clobber output's register.
    let family? (pin : Option String) : Option Nat := pin.bind x86RegFamily
    let clobbered := clobbers.filterMap x86RegFamily
    let outPins := parsed.filterMap fun po => family? po.pin
    let inputPin? (c : String) : Option Nat := (asmRegBody? c).bind family?
    let inPins := inputs.filterMap fun i => inputPin? i.constraint
    let dup (xs : Array Nat) : Bool := xs.zipIdx.any fun (x, k) => (xs.extract 0 k).contains x
    if (outPins ++ inPins).any clobbered.contains then
      throw s!"{fnName}: near line {line}: an asm clobber names a register that also carries an \
        operand (A01)"
    if dup outPins || dup inPins then
      throw s!"{fnName}: near line {line}: two asm outputs or two inputs pin the same register \
        (A01)"
    -- An early-clobber output is written before the inputs are read; a read-write output's
    -- register already holds its old value. Neither can also hold an input.
    let busyPins := parsed.filterMap fun po =>
      if po.earlyClobber || po.readWrite then family? po.pin else none
    if inPins.any busyPins.contains then
      throw s!"{fnName}: near line {line}: an asm input pins the register of an early-clobber \
        or read-write output (A01)"
    for (i, j) in inputs.zipIdx do
      let tied := match i.constraint.toNat? with
        | some k => (parsed[k]?).map fun po => !po.readWrite && !po.memory && !po.earlyClobber
        | none => none
      if tied == some false then
        throw s!"{fnName}: near line {line}: asm input constraint '{i.constraint}' ties to a \
          read-write, memory or early-clobber output (A01)"
      -- An `m` input of an integer is its value: the compiler spills it to a private stack
      -- slot (`codegen/llvm/FuncGen.zig` `airAssembly`), so the instructions read a copy (A01).
      let memInput := i.constraint == "m"
      if !((!i.constraint.startsWith "=" && isRegisterConstraint i.constraint) ||
          isMatchingConstraint outputs.size i.constraint || memInput) then
        throw s!"{fnName}: near line {line}: asm input constraint '{i.constraint}' is not a \
          register, matching or memory-value constraint (M21, A01)"
      let some r := i.ref
        | cx.fail line s!"asm input '{i.name}' has no operand (malformed input in the AIR file)"
      let some rty := cx.valTy? r
        | cx.fail line s!"asm input '{i.name}': operand has no known type"
      let ptrIn := regionBase (outputs.size + j) && regionPtrTy rty && !memInput
      if !isIntTy rty && !ptrIn then
        throw s!"{fnName}: near line {line}: asm input '{i.name}' is not an integer register \
          value (M21), nor a pointer that an allowlisted memory region uses (A01)"
    -- Each region's length is an integer operand (the entry is reviewed; the operand types are
    -- the program's).
    let operandTy (k : Nat) : Option TyId :=
      if k < outputs.size then (outputs[k]!.ref.bind cx.valTy?).bind (ptrChild cx.types)
      else (inputs[k - outputs.size]?.bind (·.ref)).bind cx.valTy?
    -- The count register is read whole: a narrower operand leaves its upper bits undefined.
    let isWordTy (tid : TyId) : Bool := match cx.types[tid]? with | some (.int _ 64) => true | _ => false
    let constPtr (tid : TyId) : Bool := match cx.types[tid]? with | some (.ptr _ c _) => c | _ => true
    for rg in regions do
      unless (operandTy rg.len.operand).any isWordTy && (operandTy rg.base).any regionPtrTy do
        throw s!"{fnName}: near line {line}: an asm memory region's base is not a pointer \
          operand or its length is not a 64-bit integer operand (A01)"
      if rg.access == .write && (operandTy rg.base).any constPtr then
        throw s!"{fnName}: near line {line}: an asm memory region writes through a const \
          pointer (A01)"
    -- A02 (premise ASM-07): the block of an `isa` allowlist entry is a defined function over the
    -- instruction model. At this op's operand widths the template must decode, and what the
    -- instructions read and write must match the declared operands and clobbers
    -- (`Air2Lean/AsmIsaBlock.lean`); the entry's reviewed fault must agree with the instructions.
    if let some entry := op.asmAllowEntry? cx.targetArch then
      if entry.semantics == .isa then
        let bitsOf (t : Option TyId) : Nat := match t.bind (cx.types[·]?) with
          | some (.int _ b) => b
          | _ => 0
        let outBits := outputs.map fun o => bitsOf <| match o.ref with
          | none => some ty
          | some r => (cx.valTy? r).bind (ptrChild cx.types)
        let inBits := inputs.map fun i => bitsOf (i.ref.bind cx.valTy?)
        match asmIsaBlock cx.targetArch source outputs inputs outBits inBits clobbers
            entry.regions with
        | .error e =>
          throw s!"{fnName}: near line {line}: asm {source.quote} (operand widths \
            {(outBits ++ inBits).toList}) is rejected: {e.message} (A02, premise ASM-07)"
        | .ok block =>
          if block.mayFault != (entry.fault != .never) then
            throw s!"{fnName}: near line {line}: asm {source.quote}: the allowlist entry's fault \
              condition disagrees with the instruction model on whether the block can fault \
              (Air2Lean/AsmAllowlist.lean, A02)"
          -- The program's backend assembled the block: each instruction must be one that this
          -- backend is shown to encode as the decoded instruction (`Air2Lean/AsmBackends.lean`).
          if let .error e :=
              checkAsmIsaBackend cx.dialect source outputs inputs block then
            throw s!"{fnName}: near line {line}: asm {source.quote} is rejected: {e} (A02)"
    pure line
  -- The operator must exist for the lane type (Sema: bitwise ops on `bool` and integer lanes,
  -- arithmetic on integer and float lanes); the result is one lane.
  | .reduce rop a =>
    let some (_, lane) := cx.vectorOf? a | cx.fail line "`@reduce` operand is not a vector"
    let ok := match cx.types[lane]?, rop with
      | some (.int ..), _ => true
      | some .bool, .and | some .bool, .or | some .bool, .xor => true
      | some (.float _), .add | some (.float _), .mul | some (.float _), .min
      | some (.float _), .max => true
      | _, _ => false
    unless ok do cx.fail line "`@reduce` operator is not defined for the vector's lane type"
    unless ty == lane do cx.fail line "`@reduce` result is not the vector's lane type"
    pure line
  -- Every mask lane names an existing lane of an existing source; the result has one lane per
  -- mask entry.
  | .shuffle a b mask =>
    let some (alen, _) := cx.vectorOf? a | cx.fail line "`@shuffle` operand is not a vector"
    let blen := (b.bind cx.vectorOf?).map (·.1)
    if b.isSome && blen.isNone then cx.fail line "`@shuffle` second operand is not a vector"
    let some (.vector rlen _) := cx.types[ty]? | cx.fail line "`@shuffle` result is not a vector"
    unless rlen == mask.size do cx.fail line "`@shuffle` mask length is not the result's length"
    for lane in mask do
      match lane with
      | .a idx => unless idx < alen do cx.fail line "`@shuffle` mask lane is out of range"
      | .b idx =>
        unless blen.any (fun n => idx < n) do
          cx.fail line "`@shuffle` mask lane reads a missing second operand or is out of range"
      | _ => pure ()
    pure line
  -- Zig 0.17.1's coercion `[n]T` → `@Vector(n, T)` (`Air.zig` `array_to_vector`; Sema emits it
  -- only for the same item type and length): lane `i` is item `i` and a sentinel of the array is
  -- not a lane. The lane type is any the vector model has (the type check above).
  | .arrayToVector a =>
    let some (.vector n lane) := cx.types[ty]?
      | cx.fail line "`array_to_vector` result is not a vector"
    let some (.array len item _) := (cx.valTy? a).bind (cx.types[·]?)
      | cx.fail line "`array_to_vector` operand is not an array"
    unless len == n && item == lane do
      cx.fail line "`array_to_vector` between an array and a vector of another length or item type"
    pure line
  | .vectorStoreElem vptr idx v =>
    -- Zig 0.14.1/0.15.2 `v[i] = x` with a runtime index (L09): the lane store at bit `i * w` of
    -- the bit-packed vector (`Zig.storeLaneAt`), or of lane `i`'s cell of an element-stride
    -- vector (`Zig.storeCellAt`; a `bool` lane at its bit), with the comptime lane pointers'
    -- evidence (`ZigVersion.stridedStoreElem`: only a version whose backend compiles it).
    unless cx.dialect.any fun d =>
        d.lanePtrBitPtrs || (d.laneStridePtrs && d.version.stridedStoreElem) do
      cx.fail line s!"a runtime-index vector lane store is outside the subset, except into the \
        vector of a schema-12 profile of Zig \
        {", ".intercalate (ZigVersion.lanePtrVersions.map toString)} for the LLVM backend \
        ({Target.llvmBackend}), or of Zig \
        {", ".intercalate ((ZigVersion.all.filter (·.stridedStoreElem)).map toString)} for the \
        self-hosted x86_64 backend, on {", ".intercalate Dialect.lanePtrTargets}"
    cx.memAccess line vptr
    let pty ← cx.memPtrTy line vptr
    let some (.vector _ e) := (ptrChild cx.types pty).bind (cx.types[·]?)
      | cx.fail line "`vector_store_elem` through a pointer that does not point to a vector"
    unless (ptrChild cx.types pty).any fun vec =>
        (cx.layouts[vec]?.map fun l => l.packedLanes || l.stridedLanes).getD false do
      cx.fail line "`vector_store_elem` into a vector without the bit-packed or the element-stride \
        layout"
    if ((cx.types[e]?).bind laneBits?).isNone then
      cx.fail line "`vector_store_elem` into a vector of lanes other than integers, floats or `bool`"
    unless (cx.valTy? idx).bind (cx.types[·]?) == some (.int false (8 * ptrBytesOf cx.layouts)) do
      cx.fail line "`vector_store_elem` with an index other than `usize`"
    if v matches .undef _ then
      cx.fail line "a store of `undefined` to a vector lane is outside the subset"
    pure line
  | .errorsLenLe a =>
    unless (cx.valTy? a).bind (cx.types[·]?) == some (.int false cx.errBits) do
      cx.fail line s!"the errors_len check of an operand other than the error integer u{cx.errBits}"
    checkErrorTable fnName cx.errorTable cx.errBits "the `@errorFromInt` errors_len check"
    pure line
  | .unionInit idx _ =>
    let some (.union _ _ _ fields) := cx.types[ty]? | cx.fail line "`union_init` result is not a union"
    unless idx < fields.size do cx.fail line "`union_init` field index is out of range"
    pure line
  | .structFieldVal s idx => cx.valueField line "struct_field_val" (cx.valTy? s) idx; pure line
  | .aggregateInit elems =>
    -- An array or vector is its items, one operand of the item type each (operand agreement);
    -- every other result is a record of its fields.
    let items : Option (Nat × TyId) := match cx.types[ty]? with
      | some (.array n c _) | some (.vector n c) => some (n, c)
      | _ => none
    if let some (n, item) := items then
      -- Sema passes the items of a sentinel-terminated array without the sentinel (`Air.zig`
      -- `aggregate_init`): the value's last item is the type's exported sentinel.
      cx.needSentinelValue line "`aggregate_init`" ty
      unless elems.size == n do
        cx.fail line s!"`aggregate_init` has {elems.size} operands for the {n} items of its type"
      unless elems.all fun e => (cx.operandTy? e).any (cx.sameTy item) do
        cx.fail line "`aggregate_init` operands must have the item type"
    else
      match valueFields? cx.types ty with
      | some n =>
        unless n == elems.size do
          cx.fail line s!"`aggregate_init` has {elems.size} operands for the {n} fields of its type"
      | none => cx.valueField line "aggregate_init" (some ty) 0
    pure line
  -- Pure values, locals, jumps, returns and debug info: `checkTy` of the result and the
  -- whole-function operand checks (`check`) are their rules. Fail closed on any other op: one
  -- that accesses memory, uses a place or has a body needs its own arm above.
  | _ =>
    let e := op.effects
    unless e.access.isEmpty && e.places.isEmpty && e.control.bodies.isEmpty do
      cx.fail line s!"no checker rule for this {e.cls.name} op ({op.ctorName}); it accesses \
        memory, uses a place or has a body (Air2Lean/Air/Effects.lean)"
    pure line

partial def checkInsts (cx : CheckCtx) (line : Nat) (insts : Array Inst) : Except String Nat :=
  insts.foldlM (checkInst cx) line

end

/-- Zero constants are permitted only for a nonoptional C/allowzero pointer. -/
partial def checkNullConstants (fnName : String) (types : Array Ty) (layouts : Array Layout)
    (v : Val) : Except String Unit := do
  match v with
  | .ptrNull ty =>
    unless nullablePtrTy types layouts ty do
      throw s!"{fnName}: address-zero constant requires a C/allowzero pointer type"
  | .agg _ elems => elems.forM (checkNullConstants fnName types layouts)
  | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => checkNullConstants fnName types layouts v
  | .sliceConst _ p l =>
    checkNullConstants fnName types layouts p
    checkNullConstants fnName types layouts l
  | _ => pure ()

/-- A pointer constant without a global in `v` (`Val.ptrOther`, or a `Val.ptrInt` that
`admitInt` does not admit). -/
partial def Val.ptrOther? (v : Val) (admitInt : TyId → Nat → Bool := fun _ _ => false) :
    Option String :=
  match v with
  | .ptrOther _ k => some k
  | .ptrInt ty addr => if admitInt ty addr then none else some "int"
  | .agg _ elems => elems.findSome? (Val.ptrOther? · admitInt)
  | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => v.ptrOther? admitInt
  | .sliceConst _ p l => p.ptrOther? admitInt <|> l.ptrOther? admitInt
  | _ => none


/-- `--allocator-model translated` admits a comptime integer pointer constant as a pointer
without a block (`⟨none, addr⟩`, every access `.illegal`): the zero-length allocation
sentinel of `mem.Allocator.allocBytesWithAlignment`. Only a single/many-item pointer with a
nonzero `usize` address that its `align` divides; anything else stays rejected. -/
def admitIntPtr (f : Func) (ty : TyId) (addr : Nat) : Bool :=
  f.allocatorModel == .translated && addr != 0 && addr < 2 ^ 64 &&
  (match f.types[ty]? with | some (.ptr "one" ..) | some (.ptr "many" ..) => true | _ => false) &&
  (match f.layouts[ty]? with
    | some l => l.hostSize == 0 && !l.isVolatile && !l.sentinel &&
        (match l.ptrAlign with | some a => a != 0 && addr % a == 0 | none => false)
    | none => false)

/-- The rejection of `what`, an `undefined` operand of instruction `id` of `f`. -/
def undefMessage (f : Func) (id : InstId) (what : String) : String :=
  s!"{f.name}: inst {id}: {what} is outside the subset (`undefined` is never read as \
    a default; only a store or `memset` writes it, as undefined bytes)"

/-- `undefined` in an instruction operand is never replaced by a default (`0`, `false`) that a
later read could observe. A store writes undefined bytes: a wholly `undefined` value
(`Zig.storeUndef`) and a partly `undefined` one, whose undefined parts at any depth
(`undefParts`) are undefined bytes or bits of the one store. Its place becomes a stack block
(`escapingAllocs`). `memset` of a wholly `undefined` item writes undefined bytes. A call argument
is admitted where no callee reads the parameter or the parameter is carried as bytes, and a return
or block result or a part of a value that an instruction makes (`Op.madeValue?`) where that value is
carried as bytes; the program check decides both (`undefArgIssues`, `undefValueIssues`). Every other
`undefined` operand (an arithmetic, `select` or atomic operand, a partly `undefined` `memset` item,
an `undefined` `shuffle` lane) has no explicit form in a value and is outside the subset. `tyOf` is
the operand's type. -/
def checkUndefOperands (f : Func) (tyOf : Val → Option TyId) (i : Inst) : Except String Unit := do
  let fail {α : Type} (what : String) : Except String α := throw (undefMessage f i.id what)
  -- `--allocator-model translated`: an `undefined` single/many-item pointer operand is a pointer
  -- without an address (`Zig.undefPtr`), e.g. `page_allocator.ptr`. An atomic access takes none
  -- as a direct operand; one that arrives in a value fails there when it is compared (`ptrValEq`).
  let atomic := i.op.effects.access.any (·.2 matches .atomic)
  let hasUndef (v : Val) : Bool := v.hasUndefExcept fun t => !atomic && f.admitsUndefPtr t
  let (written, rest) : Option Val × Array Val := match i.op with
    | .store p v => (some v, #[p])
    | .memset p v => (some v, #[p])
    -- The arguments are `undefArgIssues`'. `Thread.spawn`'s `SpawnConfig` is not a value of the
    -- model (`FCtx.threadCall`); the fallible policy reads its fields and rejects an `undefined` one.
    | .call callee _ => (none, #[callee])
    -- These values are `undefValueIssues`'.
    | .ret _ | .br .. => (none, #[])
    | op => (none, if (op.madeValue? 0).isSome then #[] else valueOperands op ++ ptrOperands op)
  if rest.any hasUndef then fail "an `undefined` operand"
  if let .shuffle _ _ mask := i.op then
    if mask.any (· matches .undef) then fail "an `undefined` `shuffle` lane"
  let some v := written | return
  unless v.hasNestedUndef do return
  if let .memset .. := i.op then fail "a `memset` of a partly `undefined` item"
  let some pty := (rest[0]?).bind tyOf | fail "a store of a partly `undefined` value"
  if (f.layouts[pty]?.map (·.hostSize)).getD 0 != 0 then
    fail "a store of a partly `undefined` value to a packed struct field"
  let some child := ptrChild f.types pty | fail "a store of a partly `undefined` value"
  if (undefParts f.dialect f.types f.layouts child v).isNone then
    fail "a store of a value with an `undefined` part whose place in memory the model does not give"

/-- The bytes of `extern` storage of type `root` are the encoding of one `ExternInit` value
(`checkExternGlobal`): no function pointer (its value must be an address-taken function, M20), and
no unknown, cyclic or otherwise unresolved type, within a budget of `fuel` types. A pointer to data
is a leaf, its bytes a `Zig.Ptr`. -/
private partial def externInitializerType (f : Func) (root fuel : Nat) : Option Nat := do
  if fuel == 0 then none
  let ty ← f.types[root]?
  if let .ptr _ _ child := ty then
    return ← if !(f.types[child]?.map isFnTy).getD true then some (fuel - 1) else none
  let count ← match ty with
    | .int .. | .float .. | .bool | .void | .errorSet (some _) => some 0
    | .array .. | .vector .. | .optional .. | .enum .. => some 1
    | .errorUnion .. => some 2
    | .struct _ _ fields => some fields.size
    | .tuple children => some children.size
    -- Every member, active or not, and the tag.
    | .union .. => some (childTys ty).size
    | _ => none
  let mut remaining := fuel - 1
  if count > remaining then none
  let children := childTys ty
  for child in children do
    remaining ← externInitializerType f child remaining
  return remaining

/-- Every member of the union `ty` that can be active, with its byte offset: a tagged (or bare,
safety-tagged) union's at its payload offset (`unionOffsets`), an `extern` union's at 0. `none`
for a `packed` union, another type or an unknown layout. -/
private def unionMemberBases (f : Func) (ty : Ty) : Option (Array (TyId × Nat)) :=
  match ty with
  | .union _ "extern" none fields => some (fields.map fun (_, child) => (child, 0))
  | .union _ _ (some tag) fields => do
    let (_, po) ← unionOffsets f.types f.layouts tag (fields.map (·.2)) f.errorSetBits
    pure ((inhabitedFields f.types fields).map fun (_, child) => (child, po))
  | _ => none

/-- The fields of the struct or tuple `id` with their exported byte offsets; `none` for another
type or when the exporter gave no offset per field. -/
private def fieldBases (f : Func) (id : TyId) : Option (Array (TyId × Nat)) := do
  let children ← match f.types[id]? with
    | some (.struct _ _ fields) => some (fields.map (·.2))
    | some (.tuple fields) => some fields
    | _ => none
  let offsets := (f.layouts[id]?.getD {}).offsets
  if offsets.size != children.size then none
  else some (children.zipIdx.map fun (child, k) => (child, offsets[k]!))

/-- A symbolic alias must name a complete, structurally matching subobject. This
keeps typed E/aggregate roots and numeric error-union payloads distinct from raw codes. -/
private partial def matchingGlobalSubobject (f : Func) (root off target fuel : Nat) :
    Option (Nat × Bool) := do
  if fuel == 0 then none
  let mut remaining := fuel - 1
  if off == 0 && compatibleType f f root target then return (remaining, true)
  -- A field of `members` (type, offset) that holds byte `off` matches `target`.
  let within (members : Array (TyId × Nat)) : Option (Nat × Bool) := do
    let mut remaining := remaining
    if members.size > remaining then none
    for (child, base) in members do
      let (childSize, _) ← (modelLayout f.types f.layouts child f.errorSetBits).toOption
      if base ≤ off && off < base + childSize then
        let (next, matched) ← matchingGlobalSubobject f child (off - base) target remaining
        remaining := next
        if matched then return (remaining, true)
    return (remaining, false)
  match ← f.types[root]? with
  | .optional child => matchingGlobalSubobject f child off target remaining
  | .errorUnion set payload =>
    let (size, align) ← (modelLayout f.types f.layouts payload f.errorSetBits).toOption
    let (code, base) := Zig.errUnionOffsetsW f.errorSetBits size align
    if off == code && compatibleType f f set target then return (remaining, true)
    if off < base then return (remaining, false)
    matchingGlobalSubobject f payload (off - base) target remaining
  | .array len child sentinel =>
    let (stride, _) ← (modelLayout f.types f.layouts child f.errorSetBits).toOption
    if stride == 0 || off / stride ≥ len + (if sentinel then 1 else 0) then return (remaining, false)
    matchingGlobalSubobject f child (off % stride) target remaining
  | .struct .. | .tuple _ => within (← fieldBases f root)
  | ty@(.union ..) => within (← unionMemberBases f ty)
  | _ => return (remaining, false)

private def globalAliasPointer? (f : Func) (id : TyId) : Option (String × TyId) :=
  match f.types[id]? with
  | some (.ptr kind _ child) => some (kind, child)
  | some (.optional p) => match f.types[p]? with
    | some (.ptr kind _ child) => some (kind, child)
    | _ => none
  | _ => none

private def globalAliasPointerLayout (f : Func) (id : TyId) : Layout :=
  match f.types[id]? with
  | some (.optional p) => f.layouts[p]?.getD {}
  | _ => f.layouts[id]?.getD {}

/-- Whether a value of type `id` holds, by value, an error union whose payload has nonzero size
and alignment below the error code's (2 for the default 16-bit error integer, `Zig.errCodeAlign`
of the profile's `error_set_bits` in general). Zig 0.14.1–0.17.1's LLVM backend
(`codegen/llvm.zig` `lowerPtr`) measures an `eu_payload` constant base with the error union type
instead of its payload, so it addresses such a payload at the error code
(`Zig.ConstPtr.llvmPayloadOffset_ne_iff`, `tests/roadmap/const-bases`). A shared budget bounds the
scan; `none` means unknown. -/
private partial def llvmPayloadTypeScan (f : Func) (id fuel : Nat) : Option (Nat × Bool) := do
  if fuel == 0 then none
  let mut remaining := fuel - 1
  match ← f.types[id]? with
  | .errorUnion _ payload =>
    let (size, align) ← (modelLayout f.types f.layouts payload f.errorSetBits).toOption
    if size != 0 && align < Zig.errCodeAlign f.errorSetBits then return (remaining, true)
    llvmPayloadTypeScan f payload remaining
  | ty =>
    for child in valueChildTys ty do
      let (next, hit) ← llvmPayloadTypeScan f child remaining
      remaining := next
      if hit then return (remaining, true)
    return (remaining, false)

/-- Whether byte `off` of a value of type `id` (a one-past-the-end address included) can lie in
an affected payload (`llvmPayloadTypeScan`). Every struct/tuple field or array item whose range
contains `off` is visited, so a folded offset is never attributed to only one candidate. Every
member of a union can be the active one (`unionMemberBases`); a `packed` union counts by its
type scan. -/
private partial def llvmPayloadOffsetScan (f : Func) (id off fuel : Nat) : Option (Nat × Bool) := do
  if fuel == 0 then none
  let mut remaining := fuel - 1
  let (size, _) ← (modelLayout f.types f.layouts id f.errorSetBits).toOption
  if off > size then return (remaining, false)
  let within (members : Array (TyId × Nat)) : Option (Nat × Bool) := do
    let mut remaining := remaining
    for (child, base) in members do
      let (childSize, _) ← (modelLayout f.types f.layouts child f.errorSetBits).toOption
      if base ≤ off && off ≤ base + childSize then
        let (next, hit) ← llvmPayloadOffsetScan f child (off - base) remaining
        remaining := next
        if hit then return (remaining, true)
    return (remaining, false)
  match ← f.types[id]? with
  | .errorUnion _ payload =>
    let (payloadSize, payloadAlign) ← (modelLayout f.types f.layouts payload f.errorSetBits).toOption
    let (_, po) := Zig.errUnionOffsetsW f.errorSetBits payloadSize payloadAlign
    if po ≤ off && off ≤ po + payloadSize && payloadSize != 0 &&
        payloadAlign < Zig.errCodeAlign f.errorSetBits then
      return (remaining, true)
    within #[(payload, po)]
  | .optional child =>
    match f.types[child]? with
    | some (.ptr ..) | some (.errorSet _) => return (remaining, false)
    | _ => within #[(child, 0)]
  | .array len child sentinel =>
    let (stride, _) ← (modelLayout f.types f.layouts child f.errorSetBits).toOption
    if stride == 0 then return (remaining, false)
    let count := len + (if sentinel then 1 else 0)
    let k := off / stride
    -- `off` can start item `k` and end item `k - 1`.
    let items := (if k < count then #[(child, k * stride)] else #[]) ++
      (if off % stride == 0 && 0 < k && k ≤ count then #[(child, (k - 1) * stride)] else #[])
    within items
  | .struct _ "packed" _ => return (remaining, false)
  | .struct .. | .tuple _ => within (← fieldBases f id)
  -- A `packed` union has no member bases; its type scan (no error union) decides.
  | .union _ "packed" none _ => llvmPayloadTypeScan f id remaining
  | ty@(.union ..) => within (← unionMemberBases f ty)
  | _ => return (remaining, false)

/-- Fail closed for the misplaced `eu_payload` constants of the LLVM and wasm backends
(`Dialect.misplacesEuPayload`): a pointer constant on such a profile cannot address (or end) an
affected payload of its global. A legacy profile with no backend, and a backend whose lowering is
not recorded, are treated alike. The self-hosted x86_64 and C backends lower these constants with
the payload offset that the model uses. -/
private def checkLlvmPayloadConstant (f : Func) (g off : Nat) (global : Global) :
    Except String Unit := do
  unless f.dialect.misplacesEuPayload do return
  let affected : Bool := match llvmPayloadTypeScan f global.ty 1024 with
    | some (_, false) => false
    | _ => ((llvmPayloadOffsetScan f global.ty off 1024).map (·.2)).getD true
  if affected then
    let legacyNote := if f.dialect.backend == BuildProfile.unverified then
      " (a legacy profile names no backend, so the LLVM backend cannot be excluded)" else ""
    throw s!"{f.name}: a pointer constant at offset {off} of global {g} may address an \
      alignment-1 error-union payload, which this backend lowers at the error code \
      (codegen/llvm.zig and codegen/wasm/CodeGen.zig lowerPtr eu_payload); such constants are \
      outside the {f.dialect.backend} profile{legacyNote}"

/-- A constant pointer stays within its global or one past its end. -/
private def checkGlobalOffset (f : Func) (g off : Nat) (global : Global) : Except String Unit := do
  if let some (.func ..) := global.init then return
  if let .ok (size, _) := modelLayout f.types f.layouts global.ty f.errorSetBits then
    if off > size then
      throw s!"{f.name}: a pointer constant at offset {off} is outside global {g} ({size} \
        bytes); constant provenance ends one past its object"

private def checkGlobalAliasAt (f : Func) (pty g off : Nat) : Except String Unit := do
  let some global := f.globals[g]? | throw s!"{f.name}: pointer has unknown global id {g}"
  checkGlobalOffset f g off global
  let some (kind, child) := globalAliasPointer? f pty
    | throw s!"{f.name}: global alias has no pointer type"
  -- A named function block stores code identity (one undefined byte in Emit),
  -- not encoded pointee storage. Admit only its exact immutable zero-offset address.
  if let some (.func name ..) := global.init then
    let pointerLayout := f.layouts[pty]?.getD {}
    if off == 0 && kind == "one" && global.ty == child &&
        f.types[pty]? == some (.ptr "one" true child) &&
        (f.types[child]?.map isFnTy).getD false && global.name == some name &&
        global.isConst && !global.threadlocal && !global.isExtern &&
        pointerLayout.size.isSome && pointerLayout.align.isSome &&
        !pointerLayout.sentinel && pointerLayout.sentinelByte.isNone &&
        !pointerLayout.isVolatile && !pointerLayout.allowzero &&
        pointerLayout.hostSize == 0 && pointerLayout.bitOffset == 0 then return
    -- Any other address in a code block (an offset, another pointee type) has no storage: a
    -- function type counts as error-free (`castCapability`), so it must not reach the scan.
    throw s!"{f.name}: global alias has unresolved or cyclic symbolic storage provenance"
  -- An opaque pointer views no bytes; a recovered pointer is checked at its cast.
  if opaqueTy f.types child then return
  -- The pointee's capability, as for a pointer cast (`castErrorCapability`: sharing, cycles
  -- and opaque or function pointer fields add nothing).
  let some capability := castErrorCapability f.types child
    | throw s!"{f.name}: global alias has unresolved or cyclic symbolic storage provenance"
  -- A pointee without errors may view any bytes, also those of an error (the code of an error
  -- union): it reads an error's name as `.unspecified`, never as a number, and a success code as
  -- the 0 that native code stores (`intOfBytes_symbolic`, `ZigLean/Mem/ForeignBytes.lean`).
  if !capability then return
  checkMemTy f.name f.types f.layouts 0 global.ty f.errorSetBits
  checkMemTy f.name f.types f.layouts 0 child f.errorSetBits
  let (size, _) ← (modelLayout f.types f.layouts child f.errorSetBits).mapError fun e => s!"{f.name}: {e}"
  let pointerLayout := globalAliasPointerLayout f pty
  let (globalSize, _) ← (modelLayout f.types f.layouts global.ty f.errorSetBits).mapError fun e => s!"{f.name}: {e}"
  -- A many-item, C or slice pointer one past the end of the global has no item.
  if kind != "one" && off == globalSize then return
  if off > globalSize || size > globalSize - off then
    throw s!"{f.name}: global alias subobject exceeds its backing storage"
  if pointerLayout.hostSize != 0 then
    throw s!"{f.name}: a bit-pointer view of symbolic error storage is outside the finite error-storage fragment"
  unless (matchingGlobalSubobject f global.ty off child 1024).map (·.2) == some true do
    throw s!"{f.name}: a global pointer alias with error storage has no matching or an unresolved subobject/layout; finalized error ordinals are outside the finite error-storage fragment"

private partial def checkGlobalAliasConstants (f : Func) (v : Val) (fuel : Nat := 256) : Except String Unit := do
  if fuel == 0 then throw s!"{f.name}: global alias constant traversal exceeds 256 levels"
  match v with
  | .ptrConst pty g off => checkGlobalAliasAt f pty g off
  | .agg _ vs => vs.forM fun v => checkGlobalAliasConstants f v (fuel - 1)
  | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => checkGlobalAliasConstants f v (fuel - 1)
  | .sliceConst _ p n => checkGlobalAliasConstants f p (fuel - 1); checkGlobalAliasConstants f n (fuel - 1)
  | _ => pure ()

/-- `checkLlvmPayloadConstant` for every pointer constant in `v`, slices and aggregates
included. A profile limit, so it runs with the constant checks, not structural validation. -/
private partial def checkLlvmPayloadConstants (f : Func) (v : Val) (fuel : Nat := 256) :
    Except String Unit := do
  unless f.dialect.misplacesEuPayload do return
  if fuel == 0 then throw s!"{f.name}: pointer constant traversal exceeds 256 levels"
  match v with
  | .ptrConst _ g off =>
    if let some global := f.globals[g]? then checkLlvmPayloadConstant f g off global
  | .agg _ vs => vs.forM fun v => checkLlvmPayloadConstants f v (fuel - 1)
  | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => checkLlvmPayloadConstants f v (fuel - 1)
  | .sliceConst _ p n => checkLlvmPayloadConstants f p (fuel - 1); checkLlvmPayloadConstants f n (fuel - 1)
  | _ => pure ()

private def aliasValueTy? (insts : Array Inst) (v : Val) : Option TyId :=
  match v with
  | .inst id => (insts.find? (·.id == id)).map (·.ty)
  | _ => v.constTy?

/-- Track only transparent local pointer constructors with fixed byte offsets.
A block result is transparent only with exactly one branch targeting that block.
Unknown arithmetic, multi-branch joins, loaded pointers and calls have no origin. -/
private partial def fixedGlobalOrigin? (f : Func) (insts : Array Inst) (v : Val) (fuel : Nat := 256) : Option (Nat × Nat) := do
  if fuel == 0 then none
  match v with
  | .ptrConst _ g off => some (g, off)
  | .optSome _ p => fixedGlobalOrigin? f insts p (fuel - 1)
  | .sliceConst _ p _ => fixedGlobalOrigin? f insts p (fuel - 1)
  | .inst id =>
    -- Public check also accepts constructed Func values; do not borrow an origin
    -- from a different definition sharing this ID before canonicalization.
    let definitions := insts.filter (·.id == id)
    if definitions.size != 1 then none
    let i ← definitions[0]?
    let sourceTy (p : Val) : Option TyId := do
      let pty ← aliasValueTy? insts p
      (globalAliasPointer? f pty).map (·.2)
    -- The fixed offset of item `n` after (before, `sub`) the item pointer `p`.
    let itemOffset (p n : Val) (off : Nat) (sub : Bool) : Option Nat := do
      let .int _ k := n | none
      if k < 0 then none else
      let (_, child) ← globalAliasPointer? f i.ty
      let (size, _) ← (modelLayout f.types f.layouts child f.errorSetBits).toOption
      let delta := constItemOffset f.types f.layouts (← aliasValueTy? insts p) k * size
      let target : Int := if sub then off - delta else off + delta
      if target < 0 then none else some target.toNat
    match i.op with
    | .block _ =>
      let branches := insts.filterMap fun j => match j.op with
        | .br target value => if target == id then some value else none
        | _ => none
      if branches.size != 1 then none else
        let value ← branches[0]?
        fixedGlobalOrigin? f insts value (fuel - 1)
    | .bitcast _ p | .wrapOptional p | .optPayload p | .optPayloadPtr _ p | .slicePtr p | .arrayToSlice p | .slice p _ =>
      fixedGlobalOrigin? f insts p (fuel - 1)
    | .fieldPtr p field =>
      let (g, off) ← fixedGlobalOrigin? f insts p (fuel - 1)
      let child ← sourceTy p
      let base ← if (globalAliasPointerLayout f i.ty).hostSize != 0 then some 0
        else (f.layouts[child]?.getD {}).offsets[field]?
      some (g, off + base)
    | .fieldParentPtr p field =>
      let (g, off) ← fixedGlobalOrigin? f insts p (fuel - 1)
      let (_, parent) ← globalAliasPointer? f i.ty
      let pty ← aliasValueTy? insts p
      let base ← if (globalAliasPointerLayout f pty).hostSize != 0 then some 0
        else (f.layouts[parent]?.getD {}).offsets[field]?
      if off < base then none else some (g, off - base)
    | .errCodePtr p | .errPayloadPtr _ p | .tryPtr p _ =>
      let (g, off) ← fixedGlobalOrigin? f insts p (fuel - 1)
      let child ← sourceTy p
      let .errorUnion _ payload ← f.types[child]? | none
      let (size, align) ← (modelLayout f.types f.layouts payload f.errorSetBits).toOption
      let (code, base) := Zig.errUnionOffsetsW f.errorSetBits size align
      let delta := match i.op with | .errCodePtr _ => code | _ => base
      some (g, off + delta)
    | .ptrAdd sub p n =>
      let (g, off) ← fixedGlobalOrigin? f insts p (fuel - 1)
      return (g, ← itemOffset p n off sub)
    | .elemPtr p n =>
      let (g, off) ← fixedGlobalOrigin? f insts p (fuel - 1)
      -- A lane pointer is the vector's address (`CheckCtx.lanePtr`).
      if lanePtrTy f.layouts i.ty then return (g, off)
      return (g, ← itemOffset p n off false)
    | _ => none
  | _ => none

/-- The slot of `std.Io`'s `Io.VTable` that the indirect callee `callee` is read from: a load
through a field pointer of an `Io.VTable` (`io.vtable.<slot>` in std's wrappers), or a field of
an `Io.VTable` value. -/
def ioVTableSlot? (f : Func) (insts : Array Inst) (callee : Val) : Option String := do
  let instOf (v : Val) : Option Inst := match v with
    | .inst id => insts.find? (·.id == id)
    | _ => none
  let tyOf (v : Val) : Option TyId := (instOf v).map (·.ty) <|> v.constTy?
  let field (sty : TyId) (k : Nat) : Option String := do
    let .struct "Io.VTable" _ fs ← f.types[sty]? | none
    (fs[k]?).map (·.1)
  let i ← instOf callee
  match i.op with
  | .load p =>
    let .fieldPtr base k := (← instOf p).op | none
    let .ptr _ _ c ← f.types[← tyOf base]? | none
    field c k
  | .structFieldVal s k => field (← tyOf s) k
  | _ => none

/-- `--io-model translated`: a call through a slot of `Io.VTable` is proved against that slot's
contract (`ioSlotContracts`); a slot without one fails closed here, at the call site. -/
private def checkIoSlotCall (f : Func) (insts : Array Inst) (callee : Val) (i : Inst) :
    Except String Unit := do
  unless f.ioModel == .translated do return
  let some slot := ioVTableSlot? f insts callee | return
  unless ioSlotHasContract slot do
    throw s!"{f.name}: inst {i.id}: no contract for std.Io.{slot}: a call through this slot of \
      Io.VTable has no library contract to be proved against (the slots with one: \
      {", ".intercalate (ioSlotContracts.map (·.1)).toList}; docs/interfaces.md §std.Io)"

/-- L11: an indirect callee whose address is a fixed global (`fixedGlobalOrigin?`) must be
the exact zero-offset address of a named function block of the callee's function type.
Any other fixed address is provably an unknown executable address or a target of an
incompatible signature, rejected here. A callee without a fixed origin dispatches at
runtime over the address-taken functions of its type (`Emit.lean`); any other address
throws `.illegal` there. Under `--io-model translated` a call through a slot of `Io.VTable`
also needs the slot's contract (`checkIoSlotCall`). -/
private def checkIndirectCallTarget (f : Func) (insts : Array Inst) (i : Inst) :
    Except String Unit := do
  let .call callee _ := i.op | return
  unless callee.isIndirectCallee do return
  checkIoSlotCall f insts callee i
  let calleeTy? : Option TyId := match callee with
    | .inst id => (insts.find? (·.id == id)).map (·.ty)
    | v => v.constTy?
  -- A non-function instruction callee is reported by the program check.
  let some tn := calleeTy?.bind (fnPtrTyName? f.types)
    | if callee matches .inst _ then return
      else throw s!"{f.name}: inst {i.id}: a constant indirect callee is not a function pointer"
  let some (g, off) := fixedGlobalOrigin? f insts callee | return
  let unknown : Except String Unit :=
    throw s!"{f.name}: inst {i.id}: indirect callee is the fixed address {off} of global {g}, \
      not a function block (an unknown executable address)"
  let some global := f.globals[g]? | unknown
  let some (.func name ..) := global.init | unknown
  unless off == 0 do unknown
  unless f.types[global.ty]? == some (.other tn) do
    throw s!"{f.name}: inst {i.id}: indirect callee '{name}' has an incompatible signature \
      (called through '{tn}')"

/-- L11: a function-pointer value is the address of a function block (`&f`, a `ptrConst`),
which resolves through the callable-address table. A bare function constant outside a callee
or call argument (whose check is `checkCallSignature`) has no address in the model. -/
private def checkFunctionValues (f : Func) (i : Inst) : Except String Unit := do
  if let .call .. := i.op then return
  let rec bare (fuel : Nat) (v : Val) : Bool :=
    match fuel, v with
    | 0, _ => true
    | _, .func .. => true
    | fuel + 1, .agg _ vs => vs.any (bare fuel)
    | fuel + 1, .optSome _ v | fuel + 1, .errUnionOk _ v | fuel + 1, .unionVal _ _ v => bare fuel v
    | fuel + 1, .sliceConst _ p n => bare fuel p || bare fuel n
    | _, _ => false
  if (valueOperands i.op ++ ptrOperands i.op).any (bare 256) then
    throw s!"{f.name}: inst {i.id}: a function used as a value is outside the subset (its \
      address `&f` resolves through the callable-address table)"

/-- `@fieldParentPtr` from a numeric field pointer carries no evidence that the parent's symbolic
storage is there: the source must have the type of the field that it names. -/
private def checkParentRecovery (f : Func) (insts : Array Inst) (i : Inst) : Except String Unit := do
  if let .fieldParentPtr p idx := i.op then
    if let some (_, parent) := globalAliasPointer? f i.ty then
      let some parentCap := castErrorCapability f.types parent
        | throw s!"{f.name}: inst {i.id}: parent recovery has unresolved symbolic storage provenance"
      let unknown := s!"{f.name}: inst {i.id}: parent recovery needs a matching symbolic field type"
      let some (_, source) := (aliasValueTy? insts p).bind (globalAliasPointer? f)
        | throw unknown
      let some sourceCap := castErrorCapability f.types source | throw unknown
      if parentCap && !sourceCap then
        throw s!"{f.name}: inst {i.id}: recovering an error-bearing parent from a numeric pointer needs unsupported interprocedural provenance"
      -- A symbolic pointer to a different field or error domain is not evidence
      -- for this field. Check the decoder in both directions.
      if sourceCap then
        let field := match f.types[parent]? with
          | some (.struct _ _ fs) | some (.union _ _ _ fs) => fs[idx]?.map (·.2)
          | some (.tuple fs) => fs[idx]?
          | _ => none
        let some t := field | throw unknown
        unless sameTyUpToIds f.types f.layouts source t do throw unknown

private def checkPointerPresence (f : Func) (v : Val) (message : String → String) :
    Except String Unit := do
  if let some k := v.ptrOther? (admitIntPtr f) then throw (message k)

/-- One pointer/global alignment policy, with caller-specific display context. -/
private def checkPointerConstant (f : Func) (v : Val) (missing : String → String)
    (alignment : Nat → Nat → String) : Except String Unit := do
  checkPointerPresence f v missing
  checkGlobalAliasConstants f v
  checkLlvmPayloadConstants f v
  if let .ptrConst pty g _ := v then
    let pa := (f.layouts[pty]?.bind (·.ptrAlign)).getD 1
    let ga := (f.globals[g]?.bind (f.layouts[·.ty]?)).bind (·.align) |>.getD 1
    if pa > ga then throw (alignment pa ga)

/-- The initial value of `g` has an `undefined` part whose place in memory is not known
(`undefParts`). -/
private def undefInitUnplaced (f : Func) (g : Global) : Bool :=
  g.init.any fun v => v.hasNestedUndef && (undefParts f.dialect f.types f.layouts g.ty v).isNone

/-- An `extern` global has no initial value in the program: `mem0` takes it as an explicit
field of `ExternInit` (`docs/generated-code.md` §Globals). A named, error-free, union-free
type whose bytes the model encodes qualifies. It may hold data pointers (L12): their initial
values are `Zig.Ptr`s of `ext`, which can point into the external blocks `ext.storage` that
`mem0` adds after the program's globals, into a program global, or nowhere. A function pointer
is rejected (an indirect call dispatches on the address-taken functions of the program, M20). -/
private def checkExternGlobal (f : Func) (g : Global) (what : String) : Except String Unit := do
  let fail (why : String) : Except String Unit :=
    throw s!"{f.name}: `extern` global {what}: {why}; external initial state is an explicit \
      `ExternInit` parameter of `mem0` only for named, error-free, union-free storage"
  if g.name.isNone then fail "it has no name"
  if g.init.isSome then fail "the AIR file gives it an initial value"
  if (f.types[g.ty]?.map isFnTy).getD true then fail "it is a function or has an unknown type"
  if (externInitializerType f g.ty 1024).isNone then
    fail "its type can hold a function pointer, a union or an unresolved type"
  if hasErrorStorage f.types g.ty then fail "its type holds error storage"
  checkTy f.name f.types f.layouts 0 g.ty
  checkMemTy f.name f.types f.layouts 0 g.ty f.errorSetBits

/-- A `threadlocal var` (`docs/generated-code.md` §Thread-local storage): one instance per
thread, initialized from the global's initial value. A named, non-`extern` `var` with a
resolved initial value of a type that the model encodes qualifies; the `undefined` parts of the
value are undefined in every instance (`undefParts`). Its type may hold pointers
(`Io.Threaded`'s `Thread.current: ?*Thread`, L12): every thread's instance starts with the same initial bytes, so a pointer in the initial
value must name storage that is the same in every thread, an ordinary global or a function, as
for any global initializer (`checkGlobal`); a pointer into a `threadlocal` global is rejected
by `checkNoThreadlocalConstant`. -/
private def checkThreadlocalGlobal (f : Func) (g : Global) (what : String) : Except String Unit := do
  let fail (why : String) : Except String Unit :=
    throw s!"{f.name}: `threadlocal` global {what}: {why}; a thread-local instance is modelled \
      only for a named, non-`extern` `var` with an initial value"
  if g.name.isNone then fail "it has no name"
  if g.isExtern then fail "it is `extern` (its instances are defined outside the program)"
  if g.isConst then fail "it is `const`"
  let some init := g.init | fail "the AIR file has no initial value"
  if undefInitUnplaced f g then fail "an `undefined` part of its initial value has no known place in memory"
  if (f.types[g.ty]?.map isFnTy).getD true then fail "it is a function or has an unknown type"
  checkNullConstants f.name f.types f.layouts init
  checkGlobalAliasConstants f init
  checkLlvmPayloadConstants f init
  checkPointerPresence f init fun k =>
    s!"{f.name}: `threadlocal` global {what}: a pointer constant without a global ({k}) is \
      outside the subset"
  checkTy f.name f.types f.layouts 0 g.ty
  checkMemTy f.name f.types f.layouts 0 g.ty f.errorSetBits

/-- A constant pointer has one address in every thread, so it cannot point into a `threadlocal`
global (0.14.1 writes the address of a thread-local as a constant). -/
private def checkNoThreadlocalConstant (f : Func) (v : Val) : Except String Unit := do
  for g in v.ptrGlobals do
    if let some global := f.globals[g]? then
      if global.threadlocal then
        throw s!"{f.name}: a constant pointer to the `threadlocal` global \
          {global.name.getD "an unnamed global"} is outside the subset (each thread has its own \
          instance; only `runtime_nav_ptr` addresses it)"

/-- `runtime_nav_ptr` (`Op.runtimeNavPtr`): the current thread's instance of a `threadlocal`
global, as a single-item pointer to the global's type with at most its alignment. A run-time
address of anything else (an `extern` the compiler reaches at run time, a DLL import, a
PC-relative `@extern`) is outside the subset. -/
private def checkRuntimeNavPtr (f : Func) (i : Inst) (g : Nat) : Except String Unit := do
  let some global := f.globals[g]?
    | throw s!"{f.name}: inst {i.id}: `runtime_nav_ptr` names no global (malformed input in the \
        AIR file)"
  unless global.threadlocal do
    throw s!"{f.name}: inst {i.id}: `runtime_nav_ptr` of {global.name.getD "an unnamed global"}, \
      which is not `threadlocal` (a run-time address of an `extern`, a DLL import or a \
      PC-relative `@extern`), is outside the subset"
  let some (.ptr "one" _ child) := f.types[i.ty]?
    | throw s!"{f.name}: inst {i.id}: `runtime_nav_ptr` must have a single-item pointer type"
  unless child == global.ty do
    throw s!"{f.name}: inst {i.id}: `runtime_nav_ptr` must point to its global's type"
  let some l := f.layouts[i.ty]?
    | throw s!"{f.name}: inst {i.id}: `runtime_nav_ptr` has no pointer layout"
  if l.isVolatile || l.allowzero || l.sentinel || l.hostSize != 0 then
    throw s!"{f.name}: inst {i.id}: a volatile, allowzero, sentinel or bit-pointer to a \
      `threadlocal` global is outside the subset"
  let pa := l.ptrAlign.getD 1
  let ga := (f.layouts[global.ty]?.bind (·.align)).getD 1
  if pa > ga then
    throw s!"{f.name}: inst {i.id}: a pointer with `align({pa})` to a `threadlocal` global of \
      alignment {ga} is outside the subset"

/-- A global that a pointer constant points into: a `var` or `const` with its initial value, in a
type that the model encodes, or an `extern` global (`checkExternGlobal`). An array with a
sentinel is encoded with the sentinel. An `undefined` part of the initial value, at any depth, is
undefined bytes or bits (`undefParts`), never a default. The value may point into any global, also
one that holds errors: every typed view of the bytes reads the errors in them as errors or as
`.unspecified` (`ZigLean/Mem/ForeignBytes.lean`). -/
def checkGlobal (f : Func) (g : Global) : Except String Unit := do
  let what := g.name.getD "an unnamed constant"
  if g.threadlocal then return ← checkThreadlocalGlobal f g what
  if g.isExtern then return ← checkExternGlobal f g what
  let some init := g.init
    | throw s!"{f.name}: global {what}: the AIR file has no initial value"
  if undefInitUnplaced f g then
    throw s!"{f.name}: global {what}: an `undefined` part of its initial value has no known place \
      in memory (docs/generated-code.md §Globals)"
  checkNullConstants f.name f.types f.layouts init
  checkGlobalAliasConstants f init
  checkLlvmPayloadConstants f init
  checkPointerPresence f init fun k =>
    s!"{f.name}: global {what}: a pointer constant without a global ({k}) is outside the subset"
  -- A function: a function pointer points to it (a 1-byte block, `Emit.lean`).
  if let .func .. := init then return
  checkTy f.name f.types f.layouts 0 g.ty
  checkMemTy f.name f.types f.layouts 0 g.ty f.errorSetBits

/-- Check loop-switch selector contracts and lexical targets even for direct Core callers. -/
partial def checkDispatchScopes (cx : CheckCtx) (body : Array Inst)
    (targets : Array (InstId × Ty) := #[]) : Except String Unit := do
  let valTy (v : Val) : Option Ty := match v with
    | .bool _ => some .bool
    | _ => (cx.valTy? v).bind (cx.types[·]?)
  for i in body do
    let recur (b : Array Inst) := checkDispatchScopes cx b targets
    match i.op with
    | .loopSwitchBr initial cases elseBody =>
      unless cx.types[i.ty]? == some .noreturn do
        cx.fail 0 s!"inst {i.id}: loop_switch_br must have noreturn type"
      let some selectorTy := valTy initial
        | cx.fail 0 s!"inst {i.id}: loop-switch selector has no known type"
      unless (match selectorTy with
        | .int .. | .bool | .enum .. | .errorSet _ => true | _ => false) do
        cx.fail 0 s!"inst {i.id}: loop-switch selector type is outside the scalar subset"
      for c in cases do
        for v in c.items ++ c.ranges.flatMap (fun (lo, hi) => #[lo, hi]) do
          unless valTy v == some selectorTy do
            cx.fail 0 s!"inst {i.id}: loop-switch case type differs from selector"
        unless c.ranges.isEmpty || (match selectorTy with | .int .. => true | _ => false) do
          cx.fail 0 s!"inst {i.id}: loop-switch ranges require an integer selector"
        unless !c.items.isEmpty || !c.ranges.isEmpty do
          cx.fail 0 s!"inst {i.id}: empty loop-switch case"
        checkDispatchScopes cx c.body (targets.push (i.id, selectorTy))
      checkDispatchScopes cx elseBody (targets.push (i.id, selectorTy))
    | .switchDispatch target v =>
      unless cx.types[i.ty]? == some .noreturn do
        cx.fail 0 s!"inst {i.id}: switch_dispatch must have noreturn type"
      let some (_, selectorTy) := targets.find? (·.1 == target)
        | cx.fail 0 s!"inst {i.id}: dispatch target {target} is not an enclosing loop-switch"
      unless valTy v == some selectorTy do
        cx.fail 0 s!"inst {i.id}: dispatch operand type differs from target selector"
    | op => for b in op.effects.control.bodies do recur b

/-- An unverified bit-pointer parameter (`unverifiedBitPtrError`). -/
private def checkBitPtrParam (f : Func) (p : TyId) : Except String Unit :=
  if unverifiedBitPtrTy f.layouts p then throw (unverifiedBitPtrError f.name 0 "a parameter")
  else pure ()

/-- An unverified bit-pointer constant operand (`unverifiedBitPtrError`). -/
private def checkBitPtrConstant (f : Func) (v : Val) : Except String Unit :=
  match v.constTy? with
  | some vty =>
    if unverifiedBitPtrTy f.layouts vty then throw (unverifiedBitPtrError f.name 0 "a constant")
    else pure ()
  | none => pure ()

/-- A lane pointer constant (`&g.v[i]` folded to `{global, off}`) must point into a global vector:
Zig 0.14.1/0.15.2 also fold `&s.v[i]` for a vector *field* `v` of a packed struct `s`, without the
field's bit offset, and miscompile stores through it (`docs/upstream/packed-vector-lane-ptr.md`).
`CheckCtx.lanePtr` rejects the instruction form. -/
private def checkLaneConstant (f : Func) (v : Val) : Except String Unit :=
  -- Only a program with a vector field in a packed struct can form such a pointer.
  let vectorField := f.types.any fun t => match t with
    | .struct _ "packed" fs => fs.any fun (_, c) => match f.types[c]? with
      | some (.vector ..) => true
      | _ => false
    | _ => false
  match v with
  | .ptrConst pty g _ =>
    if vectorField && lanePtrTy f.layouts pty then
      match (f.globals[g]?).bind (f.types[·.ty]?) with
      | some (.vector ..) => pure ()
      | _ => throw s!"{f.name}: a vector lane pointer into a global that is not a vector (a \
          vector field of a packed struct: Zig 0.14.1/0.15.2 drop the field's bit offset, \
          docs/upstream/packed-vector-lane-ptr.md) is outside the subset"
    else pure ()
  | _ => pure ()

/-- A big-endian profile (T03, `ZigLean/Endian.lean`) parameterizes the byte order of
integers, floats (an `f80` in memory as a `u80` up to Zig 0.16, as two words from 0.17:
`Dialect.f80Words`; its soft-float arithmetic is rejected by `checkF80Arith`), slices, enums, packed structs and unions (their backing integer and bit-pointer
hosts, with a float's undetermined bits), vectors (bit-packed lanes, lane pointers), every
aggregate built from them, atomic ops and futex words (`ZigLean/Conc/Endian.lean`). The std
allocator and thread models read no integer from memory, so they are the same at both orders. Of
the OS models only the Linux futex rows are admitted, at the target's byte order and errno
numbering (`checkOsCall`, `Zig.Os.Linux.Abi`). The rest is unqualified on a big-endian target
and fails closed (`docs/profiles.md` §Byte order). -/
def checkBigEndian (f : Func) (insts : Array Inst) : Except String Unit := do
  let fail {α : Type} (what : String) : Except String α :=
    throw s!"{f.name}: {what} is outside the qualified big-endian model (`docs/profiles.md` §Byte order)"
  unless f.errorSetBits == 16 do fail s!"error_set_bits {f.errorSetBits}"
  -- A vector field of a packed struct or union (Zig 0.14.1/0.15.2; 0.16 forbids one): its
  -- `Zig.Packed` bits put lane 0 lowest, natively it is the field's highest lane on s390x and
  -- mips64, and 0.15.2 loses the lanes (docs/architecture-audit/big-endian-packed-vector-field.md).
  let vectorField (fs : Array (String × TyId)) : Except String Unit :=
    if fs.any (fun (_, t) => f.types[t]? matches some (.vector ..)) then
      fail "a vector field of a packed struct or union"
    else pure ()
  for t in f.types do
    match t with
    -- A packed union is its backing integer at the profile's order (`Zig.PackedU.getOf`, …,
    -- `ZigLean/PackedRepr.lean`; with its padding first from Zig 0.17, `Dialect.packedExt`),
    -- every field at its low bits. Zig 0.16 on gives every field the
    -- union's width; a narrower field (up to 0.15.2) has no big-endian evidence.
    | .union _ "packed" none fs =>
      vectorField fs
      let widths := fs.map fun (_, t) => packedBits f.types t
      unless widths.all Option.isSome do fail "a `packed union` with a field of no bit width"
      unless widths.all (· == widths[0]?.join) do
        fail "a `packed union` with a field narrower than the union"
    -- A vector in memory is its lanes' integer at the profile's order, lane 0 the most
    -- significant (`Zig.Vec.packedEncOf`, `ZigLean/Endian.lean`), at every lane width and for
    -- `bool` lanes; a lane pointer is a bit-pointer at bit `(n - 1 - i) * w` (`lanePtrLayout`).
    -- Pointer lanes have no memory image at either order (`modelLayout`).
    | .vector _ c => if f.types[c]? == some (.float 80) then fail "a vector of `f80` lanes"
    | .struct _ "packed" fs => vectorField fs
    | _ => pure ()
  let tyOf (v : Val) : Option TyId := match v with
    | .inst id => (insts.find? (·.id == id)).map (·.ty)
    | v => v.constTy?
  let packedPtr (t : TyId) : Bool := match f.types[t]? with
    | some (.ptr _ _ s) => match f.types[s]? with
      | some (.struct _ "packed" _) => true
      | _ => false
    | _ => false
  let hostOf (t : TyId) : Nat := (f.layouts[t]?.map (·.hostSize)).getD 0
  -- An atomic op is the little-endian op under a byte swap (`ZigLean/Conc/Endian.lean`): its
  -- integer representation is at most one byte or fills its ABI size. A padded one is accessed as
  -- its whole ABI integer (a `u24` cell is a `u32`), whose value bytes come last: a load or store
  -- of a padded integer is emitted at that width (`atomicCell?`); an RMW, whose result could
  -- carry into the padding, and an op on a padded enum or packed struct are not modelled. A
  -- pointer's bytes are symbolic, the same at both orders.
  let atomicPtr (v : Val) : Option TyId := (tyOf v).bind (ptrChild f.types)
  let atomicWidth (v : Val) (loadStore : Bool) : Except String Unit := do
    let some c := atomicPtr v | return
    if loadStore && (atomicCell? f.types f.layouts c).isSome then return
    if let some bits := packedBits f.types c then
      unless bits ≤ 8 || fillsAbiSize f.types f.layouts c do
        fail s!"an atomic op on a {bits}-bit integer representation (more than one byte, with \
          padding bits in its ABI integer) other than an integer load or store"
  for i in insts do
    match i.op with
    | .atomicLoad p _ | .atomicStore p _ _ => atomicWidth p true
    | .atomicRmw _ _ p _ | .cmpxchg _ p .. => atomicWidth p false
    | .asm .. => fail "inline assembly"
    -- The little-endian byte offset of a byte-aligned packed field (`FCtx.fieldOffsetIn`).
    | .fieldPtr b _ =>
      if (tyOf b).any packedPtr && hostOf i.ty == 0 then fail "a byte pointer to a packed struct field"
    -- `@fieldParentPtr` to a packed struct is rejected at every byte order (`checkPackedLayout`).
    | _ => pure ()

/-- `f80` arithmetic where the target's lowering of it is not modelled (`Dialect.f80Arith`: every
target but x86_64 with the x87 and aarch64). An `f80` value is admitted there in memory (its layout:
`Dialect.floatAlignCap`, `Dialect.f80Words`, `Zig.floatEncOf`), as an argument, a result and a
field, through `@bitCast`, `-x` and `@abs` (sign-bit ops), and as the exact widening of a
narrower float (`@floatCast` from `f16`/`f32`/`f64`). Every other `f80` op is a
compiler_rt soft-float routine there (`__addxf3`, `__ltxf2`, `__divxf3`, `__extendxftf2`, …),
which reads a noncanonical encoding as a number where the reference rules model the x87, and
divides without correct rounding (`docs/floats.md` §Targets;
docs/architecture-audit/2026-12-17-f80-arithmetic-unmodelled-targets.md). -/
def checkF80Arith (f : Func) (insts : Array Inst) : Except String Unit := do
  -- No `f80` type, no `f80` operation.
  unless f.types.any (· matches .float 80) do return
  let index := ModelRegistry.valueTypeIndex f.types insts
  let tyOf (v : Val) : Option TyId := match v with
    | .inst id => index.instructions[id]?
    | v => v.constTy?
  let floatBits := floatLaneBits f.types
  let isF80 (t? : Option TyId) : Bool := (t?.bind floatBits) == some 80
  -- A float (or vector of floats) narrower than `f80`: its widening to `f80` is exact on every
  -- lowering (`__extenddfxf2`, …; the x87 load). Its finite and infinite results are the model's
  -- canonical encoding; a NaN's bits are unspecified in the model (`Float.toBits?`).
  let narrower (t? : Option TyId) : Bool := (t?.bind floatBits).any (· < 80)
  for i in insts do
    let floatOperands : Array Val := match i.op with
      | .arith _ _ a b | .div _ a b | .divFloat a b | .minMax _ a b | .cmp _ a b => #[a, b]
      | .floatRound _ a | .sqrt a | .libm _ a | .floatConv a | .floatFromInt a
      | .intFromFloat _ a | .reduce _ a => #[a]
      | .mulAdd a b c => #[a, b, c]
      | _ => #[]
    -- Fail closed on the result side: an instruction whose value is an `f80` only moves one or
    -- flips its sign bit (an op not named here, a future one too, is rejected).
    let movesValue : Bool := match i.op with
      | .arg _ | .bitcast .. | .neg _ | .abs _ | .load _ | .retLoad _ | .ptrElemVal .. | .arrayElemVal ..
      | .sliceElemVal .. | .structFieldVal .. | .optPayload _ | .errPayload _ | .call .. | .block _
      | .select .. | .«try» .. => true
      | .floatConv a => narrower (tyOf a)
      | _ => false
    if (!floatOperands.isEmpty && floatOperands.any (isF80 ∘ tyOf)) ||
        (isF80 (some i.ty) && !movesValue) then
      throw s!"{f.name}: an `f80` operation other than `@bitCast`, `-x` and `@abs` (or a widening \
        `@floatCast`) is outside the \
        model on {f.dialect.arch}-{f.dialect.os} (compiler_rt soft float, which no float rule \
        states there: `F80Lowering`, the x87 needs the CPU feature `x87` without `soft_float`; \
        `docs/floats.md` §Targets)"

/-- Is `op` a terminator: the one instruction that ends its containing body (`docs/air-json.md`
/ `PLAN.md`)? A noreturn call counts (the `unreach` Sema emits right after it is dead code). -/
def isTerminating (op : Op) : Bool :=
  op.emitRoute == .terminator

/-- `insts` ends in a control transfer as `Emit.lean`'s `emitStmts` reads it: a terminator, a
loop (it never falls through), or a block that no `br` in `targets` continues after (its body
ends the sequence). Instructions after it are dead. A body that runs out of instructions has no
Lean term (MM-6). -/
def bodyEnds (targets : Std.HashSet InstId) : List Inst → Bool
  | [] => false
  | i :: rest =>
    isTerminating i.op || match i.op with
      | .loop _ | .loopSwitchBr .. => true
      | .block _ => !targets.contains i.id || bodyEnds targets rest
      | _ => bodyEnds targets rest

/-- Every body of `f` ends in a control transfer (`bodyEnds`). -/
def checkBodiesEnd (f : Func) : Except String Unit := do
  let targets := f.allInsts.foldl (init := ({} : Std.HashSet InstId)) fun targets i =>
    match i.op with | .br t _ => targets.insert t | _ => targets
  for body in bodyLists f.body do
    unless bodyEnds targets body.toList do
      throw s!"{f.name}: a body ends without a terminator (`br`, `ret`, `unreach`, a noreturn \
        call, …)"

/-- The unchecked illegal behaviours the patched compiler makes visible (`docs/air-json.md`
`unchecked_ib`): with runtime safety off Sema does not check them, and the AIR need not hold what
the model would need to. The patched Sema emits the safe build's comparison as
`if (!ok) unreachable` (a bare `unreach`, `.illegal`) and lists the fact. Each entry: the fact,
the instructions it guards, and why an export without it is rejected.
- `for_len` (`docs/illegal-behavior.md` row 27): the operands of a multi-operand `for` must have
  equal lengths; the AIR need not hold any length but the loop's own bound (a range `0..n` operand
  has no instruction), so any loop may hide the mismatch.
- `copy_len` (row 25): the two lengths of a `@memcpy`/`@memmove` must agree; when exactly one is
  comptime-known Sema casts the other operand, a slice, to `*[N]T` (`upgradeToArrayPtr`) and the
  AIR holds no other length, so any copy may hide the mismatch (the cast is also the AIR of the
  legal `s[0..N]`: the operand alone cannot tell).
- `slice_end`, `slice_sentinel`, `slice_nonnull` (rows 5, 24 and 15): a slicing whose length is
  comptime-known (`s[a..][0..N]`, `p[0..N :0]`) is a pointer cast to `*[N]T` with no `slice`
  instruction (`Sema.analyzeSlice`), so the AIR holds neither the end bound, nor the sentinel
  comparison, nor a C pointer's null check; any cast to an array pointer may hide them. -/
def uncheckedIbFacts : List (String × (Func → Inst → Bool) × String × String) :=
  let toArrayPtr (f : Func) (i : Inst) : Bool := i.op matches .bitcast .. &&
    match f.types[i.ty]? with
    | some (.ptr "one" _ c) => (f.types[c]? matches some (.array ..))
    | _ => false
  let arrayCast := "a pointer cast to an array pointer"
  [("for_len", fun _ i => i.op matches .loop _, "a loop", "an unequal `for` operand length"),
   ("copy_len", fun _ i => i.op matches .memcpy .., "a `@memcpy`/`@memmove`",
     "a copy length unequal to the comptime-known one (`upgradeToArrayPtr`) or to the other slice's"),
   ("slice_end", toArrayPtr, arrayCast, "a slicing `s[a..][0..N]` past the operand's length"),
   ("slice_sentinel", toArrayPtr, arrayCast, "a slicing `p[0..N :s]` whose item `N` is not `s`"),
   ("slice_nonnull", toArrayPtr, arrayCast, "a slicing of a null C pointer")]

/-- A function with an instruction that an unchecked-IB fact guards (`uncheckedIbFacts`) is
rejected in an export without that fact. -/
def checkUncheckedIbFacts (f : Func) (insts : Array Inst) : Except String Unit := do
  for (fact, guards, what, hides) in uncheckedIbFacts do
    unless f.uncheckedIb.contains fact do
      if let some i := insts.find? (guards f) then
        throw s!"{f.name}: inst {i.id}: {what} in an export without the `{fact}` fact \
          (`unchecked_ib` lacks \"{fact}\"): with runtime safety off it may hide {hides}; \
          re-export with a compiler built from zig-patch"

/-- The bytes that a projection of a constant pointer's base adds (`ProjectionStep`), by the
layout that the model gives the type: a slice is a pointer and a length one pointer later, a
tagged union and an error union are `unionLayout` and `Zig.errUnionOffsetsW`, an optional starts
with its payload, and every other container has the field offsets that its encoding uses. `none`
where the model has no such field. -/
def projectionDelta? (types : Array Ty) (layouts : Array Layout) (errBits : Nat)
    (s : ProjectionStep) : Option Nat :=
  match types[s.ty]?, s.field with
  | some (.ptr "slice" ..), some 0 => some 0
  | some (.ptr "slice" ..), some 1 => some (ptrBytesOf layouts)
  | some (.union _ _ (some tag) fields), some k =>
    if k < fields.size then (unionOffsets types layouts tag (fields.map (·.2)) errBits).map (·.2)
    else none
  | some (.optional _), none => some 0
  | some (.errorUnion _ payload), none =>
    (modelLayout types layouts payload errBits).toOption.map fun (size, align) =>
      (Zig.errUnionOffsetsW errBits size align).2
  | some _, some k => (layouts[s.ty]?).bind (·.offsets[k]?)
  | _, _ => none

/-- Every constant pointer's offset is the sum of its projections by the model's layouts
(`projectionDelta?`), and not only the exporter's word: a wrong one would move each access
through the constant to other bytes. (Until 2026-12-25 the exporter put a slice's `len` at 8 on
wasm32 too, `docs/architecture-audit/2026-12-25-constant-slice-offsets.md`.) -/
def checkProjections (f : Func) : Except String Unit := do
  for p in f.projections do
    let mut off := p.tail
    for s in p.path do
      let some delta := projectionDelta? f.types f.layouts f.errorSetBits s
        | throw s!"{f.name}: the pointer constant at offset {p.off} of global {p.global} projects \
            {match s.field with | some k => s!"field {k}" | none => "the payload"} of type {s.ty}, \
            which has no offset in the memory model"
      off := off + s.off + delta
    unless off == p.off do
      throw s!"{f.name}: the exporter puts the pointer constant at offset {p.off} of global \
        {p.global}, but its projections give offset {off} in the memory model"

/-- An integer with padding bits in memory needs the backend's encoding of it
(`Dialect.intPadding`): on an `unknown` backend (a legacy profile, a backend other than LLVM and
the self-hosted x86_64 one) every pointer to such a storage type is rejected, since the model
cannot know which bytes a store writes or which a load needs (fail closed). A bit-pointer
(`host_size` ≠ 0) is not one: it accesses the field's bits of its whole host integer
(`ZigLean/Packed.lean`), never the field type's own memory image. -/
def checkPaddedStorage (f : Func) : Except String Unit := do
  unless f.dialect.intPadding == .unknown do return
  for (t, id) in f.types.zipIdx do
    if let .ptr _ _ c := t then
      if (f.layouts[id]?.getD {}).hostSize == 0 && storesPaddedInt f.types f.layouts c then
        throw s!"{f.name}: an integer with padding bits in memory (type {c}: a `uN`/`iN` whose \
          width is not 8 * its ABI size, or an enum, array, vector, optional, error union, struct \
          or union holding one) is outside the subset for backend '{f.dialect.backend}': how a store \
          writes and a load reads its padding bits depends on the backend (LLVM, the self-hosted \
          x86_64 backend), and this profile does not name one of those; export with a schema-12 \
          profile of the LLVM or self-hosted x86_64 backend, or use a power-of-two-byte integer"

/-- A `?E`, or an `E!T` whose `T` has no runtime bits, in memory at an error width with padding
bits where the backend's loads and stores of it are undefined (`Dialect.errIntReprUndefined`: Zig
0.17's LLVM backend): every type of the function that holds one in memory (`storesErrIntRepr`) is
rejected: a pointer to one, and an aggregate with one inside, which the backend loads and stores
in memory (fail closed). Such a value outside memory stays, and so does every error width that
fills its integer (8, 16 and 32 bits). Counterexample: an `E` read through the payload pointer
of a stored `?E` is poison in native code where the model read the stored error
(`tests/roadmap/enc-exactness/opt_error.zig`). -/
def checkErrIntStorage (f : Func) : Except String Unit := do
  unless f.dialect.errIntReprUndefined && f.errorSetBits != 8 * Zig.intSize f.errorSetBits do return
  for (t, id) in f.types.zipIdx do
    -- A pointer to one; any other type with one inside (the value itself is not in memory).
    let held := match t with
      | .ptr _ _ c => storesErrIntRepr f.types f.layouts c
      | _ => storesErrIntRepr f.types f.layouts id && !errIntRepr f.types f.layouts id
    if held then
      throw s!"{f.name}: a `?E` or an `E!T` with a zero-bit `T` in memory (type {id}) at a \
        {f.errorSetBits}-bit error width (`--error-limit`) is outside the subset for Zig \
        {f.dialect.version} with the LLVM backend: it stores and loads these as the error integer \
        with the extension of an undefined signedness (`Type.intInfo` is `unreachable` for them; \
        observed: sign extension where an `E` is zero-extended), so an `E` read from such storage \
        can be poison; use an error width of 8, 16 or 32 bits, or keep the value out of memory"

/-- An error type at an error width (`--error-limit`) that the backend does not lower as the model does
(`Dialect.errorWidthLowered`) is outside the subset, in every position (fail closed: the constants
that the backend writes wrongly can also be in a global). The type table has the error set of every
error union. -/
def checkErrorWidth (f : Func) : Except String Unit := do
  if f.dialect.errorWidthLowered (Zig.errCodeSize f.errorSetBits) then return
  for (t, id) in f.types.zipIdx do
    if t matches .errorSet _ then
      throw s!"{f.name}: an error type (type {id}) at a {f.errorSetBits}-bit error width \
        (`--error-limit`) is outside the subset with backend {f.dialect.backend} at Zig \
        {f.dialect.version}: the self-hosted backends write the code of every constant error as 2 \
        bytes, and no other backend than LLVM is qualified for codes of another size \
        (docs/architecture-audit/2026-12-24-stage2-error-width.md); use the LLVM backend, or an \
        `--error-limit` from 256 to 65535"

/-- Reject anything `Emit.lean` cannot translate: see the module doc. `device`: the
`--device-contract` (`CheckCtx.device`). -/
def check (f : Func) (device : Option DeviceContract := none) : Except String Unit := do
  validateTypeGraph f.name f.types
  if f.dialect.bigEndian then checkBigEndian f f.allInsts
  unless f.dialect.f80Arith do checkF80Arith f f.allInsts
  for p in f.params do
    checkTy f.name f.types f.layouts 0 p
    checkBitPtrParam f p
  checkTy f.name f.types f.layouts 0 f.ret
  -- An `extern` or `packed` union is its bytes, also as a value: the model must encode it.
  for (t, id) in f.types.zipIdx do
    if let .union _ _ none _ := t then
      checkMemTy f.name f.types f.layouts 0 id f.errorSetBits
  let insts := f.allInsts
  if f.libmKey.isNone && insts.any (·.op matches .libm ..) then
    throw s!"{f.name}: transcendental functions require a target profile with profile.link_libc \
      and profile.link_mode = static; dynamic linkage lacks runtime library identity"
  checkNanSentinel f insts
  checkUncheckedIbFacts f insts
  -- The 32-bit pointer model (`ZigLean/Mem/Width.lean`) parameterizes pointers, slices,
  -- `usize`, allocation and the `@tagName`/`@errorName` slices. An integer atomic op is the same
  -- op at every pointer width (`ZigLean/Conc/Call.lean`); a pointer atomic is rejected in
  -- `CheckCtx.atomicChild`. Inline assembly remains 64-bit only.
  let ptrBytes := ptrBytesOf f.layouts
  if ptrBytes != 8 && insts.any (·.op matches .asm ..) then
    throw s!"{f.name}: inline assembly is outside the {8 * ptrBytes}-bit pointer model"
  -- Zig 0.14.1's `@errorName` indexes the name table with the sign-extended error code, so a
  -- code with the error integer's top bit set reads out of bounds ("", garbage or a crash;
  -- `tests/roadmap/error-width`, docs/upstream/zig-0.14.1-error-name-sign-extension.md). The
  -- export bounds the codes only with the compilation's error numbering
  -- (`error-table.air2lean`, L10): every code is below that bit when the error count is.
  let codesBelowSignBit := f.errorTable.any (·.size < 2 ^ (f.errorSetBits - 1))
  if f.dialect.version.errorNameSignExtends && insts.any (·.op.isErrorName) && !codesBelowSignBit then
    throw s!"{f.name}: `@errorName` is rejected for Zig 0.14.1: it reads out of bounds for an \
      error whose code is at least 2^{f.errorSetBits - 1}, and the AIR export does not bound the \
      compilation's error codes below it (no error-table.air2lean, or too many errors); use Zig \
      0.15.2 or later"
  let escaping := escapingAllocs f
  let localRoots := placeRoots insts
  let places := localRoots.filterMap fun (p, r) => if escaping.contains r then none else some p
  -- An escaping local is a stack block, a byte local is the bytes of its value: its type must
  -- be one the model encodes.
  let bytesLocals := byteLocals f
  for i in insts do
    if let .alloc := i.op then
      if escaping.contains i.id || bytesLocals.contains i.id then
        if let some c := ptrChild f.types i.ty then
          checkMemTy f.name f.types f.layouts 0 c f.errorSetBits
  for g in f.globals do
    checkGlobal f g
    if let some init := g.init then checkNoThreadlocalConstant f init
  -- `noalias` parameters: every access has one root, and no tainted value escapes.
  unless f.noalias.isEmpty do discard <| Noalias.analyze f
  let mut checkedConstTypes : Std.HashSet TyId := {}
  for i in insts do
    if let .runtimeNavPtr g := i.op then checkRuntimeNavPtr f i g
    checkParentRecovery f insts i
    checkIndirectCallTarget f insts i
    checkFunctionValues f i
    checkUndefOperands f (fun v => match v with
      | .inst id => (insts.find? (·.id == id)).map (·.ty)
      | v => v.constTy?) i
    for v in valueOperands i.op ++ ptrOperands i.op do
      if let some vty := v.constTy? then
        unless checkedConstTypes.contains vty do
          checkTy f.name f.types f.layouts 0 vty
          checkedConstTypes := checkedConstTypes.insert vty
      checkBitPtrConstant f v
      checkLaneConstant f v
      checkNullConstants f.name f.types f.layouts v
      checkNoThreadlocalConstant f v
      checkPointerConstant f v
        (fun k => s!"{f.name}: a pointer constant without a global ({k}) is outside the subset")
        (fun pa ga => s!"{f.name}: a pointer with `align({pa})` to a global of alignment {ga} is \
          outside the subset")
  -- Public `check` accepts unnormalized input: duplicate IDs disable the cache,
  -- without introducing a prepass diagnostic or changing subsequent check order.
  let tryErrorExits := if insts.any (fun i => match i.op with | .tryPtr .. => true | _ => false) then
      (controlFlowSummaries f.body).tryErrorExits
    else ({} : Std.HashMap InstId Bool)
  let cx : CheckCtx := { fnName := f.name, types := f.types, layouts := f.layouts,
                         dialect := some f.dialect,
                         instTys := insts.map fun i => (i.id, i.ty), places, tryErrorExits,
                         localRoots, localPaths := localPlacePaths f.types f.layouts insts,
                         device, sentinelChecked := sentinelCheckedSlices insts,
                         exactDivisionChecks := exactDivisionChecks insts,
                         allocatorModel := f.allocatorModel, ioModel := f.ioModel,
                         errorTable := f.errorTable }
  checkDispatchScopes cx f.body
  let _ ← checkInsts cx 0 f.body
  checkBodiesEnd f
  -- Last: a function outside the subset for a more specific reason reports that one.
  checkProjections f
  checkPaddedStorage f
  checkErrIntStorage f
  checkErrorWidth f

/-- First-occurrence instruction types and literal IDs for one function. Building this
index does not hide duplicate-ID errors: structural validation still scans in source order. -/
structure OperandTypes where
  insts : Array Inst
  instructions : Std.HashMap InstId TyId
  boolId : Option TyId
  voidId : Option TyId
  deriving Inhabited

def Func.operandTypes (f : Func) : OperandTypes := Id.run do
  let insts := f.allInsts
  let index := ModelRegistry.valueTypeIndex f.types insts
  return {
    insts
    instructions := index.instructions
    boolId := index.boolType
    voidId := index.voidType
  }

/-- A normalized operand's type, using a function's precomputed index. -/
def OperandTypes.valTy? (index : OperandTypes) (v : Val) : Option TyId :=
  match v with
  | .inst id => index.instructions[id]?
  | .bool _ => index.boolId
  | .void => index.voidId
  | v => v.constTy?

/-- A normalized operand's type. Bool/void literals carry no file-local ID. -/
def Func.valTy? (f : Func) (v : Val) : Option TyId := f.operandTypes.valTy? v

private def OperandTypes.calleeFnTy? (index : OperandTypes) (f : Func) (callee : Val) :
    Option String := do
  unless callee.isIndirectCallee do none
  fnPtrTyName? f.types (← index.valTy? callee)

/-- Exact argument type agreement between independent local type tables. -/
def valueCompatible (f target : Func) (v : Val) (expected : TyId)
    (index : OperandTypes := f.operandTypes) : Bool :=
  match v with
  | .bool _ => target.types[expected]? == some .bool
  | .void => target.types[expected]? == some .void
  | v => ((index.valTy? v).map fun t => compatibleType f target t expected).getD false

/-- The same known local ID needs no structural comparison. Only callers which already
validated the local table use this helper; constant form/range/payload checks remain separate. -/
private def localTypeCompatible (f : Func) (x y : TyId) : Bool :=
  if x == y then f.types[x]?.isSome else compatibleType f f x y

private def localValueCompatible (f : Func) (index : OperandTypes) (v : Val) (expected : TyId) : Bool :=
  match v with
  | .bool _ => f.types[expected]? == some .bool
  | .void => f.types[expected]? == some .void
  | v => ((index.valTy? v).map fun t => localTypeCompatible f t expected).getD false

/-! ### The C-ABI conversion at a bound extern call (X01)

An extern declaration binds to the program's definition of its symbol (`resolveExternsCollect`).
Where the two type a value differently but the C ABI passes it alike, the value is converted at
the call, by the conversions of the cast rules (`ZigLean/Mem/Abi.lean`): both types are data
pointers (single, many or C pointer, or an optional single or many pointer), the target type's
assertions that the source type lacks are checked (non-null, alignment, sentinel byte), and a
null or misaligned value or one without the sentinel is `.illegal`. Every other pair of types is
not converted, and the declaration does not bind (fail closed): a non-pointer (an integer of
another width or signedness), a slice, an optional C/allowzero pointer, a `volatile` or
bit-pointer, a sentinel without an exported value (`sentinel_byte`), a data pointer for a function
pointer, and pointees that differ where one may hold error storage or has no known storage (a
reinterpretation of symbolic error bytes, as for `@ptrCast`).

**A function pointer** converts like any pointer, and its value stays the address of the same
function block: only null can break the target type's assertions. Where the two function types
differ (`qsort`'s comparator), the conversion of the values they pass is due at each call through
the converted pointer (`convertCallbacks`). Both types must have the C calling convention and a
fixed parameter list (`Func.fnTyNotC?`, from the exported signatures). -/

/-- The alignment that every function's address has on `arch` (the compiler's
`minFunctionAlignment`): what a function pointer type without `align` asserts. -/
private def minFnAlign (arch : String) : Nat :=
  match arch with
  | "aarch64" | "mips64" => 4
  | "s390x" => 2
  | _ => 1

/-- One side of a C-ABI pointer conversion. -/
private structure AbiPtrSide where
  form : AbiPtrForm
  pointee : TyId
  align : Nat
  sentinel : Option Nat
  /-- The function type of a function pointer. -/
  fnTy : Option String

/-- The pointee `t` of `f` holds no symbolic error storage: an opaque type, or what a pointer
cast's test admits (`castErrorCapability`). -/
private def abiErrorFree (f : Func) (t : TyId) : Bool :=
  opaqueTy f.types t ||
    castErrorCapability f.types t == some false

/-- The type `t` of `f` as one side of a C-ABI pointer conversion, or why it is none. -/
private def abiPtrSide (f : Func) (t : TyId) : Except String AbiPtrSide := do
  let (optional, pid) := match f.types[t]? with
    | some (.optional c) => (true, c)
    | _ => (false, t)
  let some (.ptr kind _ child) := f.types[pid]? | throw "is not a pointer"
  let some l := f.layouts[pid]? | throw "has no layout"
  unless kind == "one" || kind == "many" || kind == "c" do throw "is a slice"
  if l.isVolatile then throw "is a `volatile` pointer"
  if l.hostSize != 0 || l.isLanePtr then throw "is a bit-pointer"
  unless l.unmodeled.isEmpty do throw s!"has the unmodelled attributes {l.unmodeled}"
  let some c := f.types[child]? | throw "has an unknown pointee"
  let fnTy := fnPtrTyName? f.types pid
  if isVectorTy f.types child then throw "points to a vector (no defined byte layout)"
  let align ← match fnTy, l.ptrAlign with
    | some _, a => pure (Nat.max (a.getD 1) (minFnAlign f.dialect.arch))
    | none, some a => pure a
    | none, none => throw "has no exported alignment"
  let nullable := nullablePtrTy f.types f.layouts pid
  if optional && nullable then throw "is an optional C/allowzero pointer"
  let sentinel ← if !l.sentinel then pure none else
    match l.sentinelByte, c with
    | some byte, .int _ 8 => pure (some byte)
    | _, _ => throw "has a sentinel without an exported byte value (`sentinel_byte`)"
  let form : AbiPtrForm := if optional then .optional else if nullable then .nullable else .plain
  pure { form, pointee := child, align, sentinel, fnTy }

/-- The C-ABI conversion of a value of type `x` of `f` into the type `y` of `g`, or why the
rule does not cover the pair. -/
def abiPtrConv (f g : Func) (x y : TyId) : Except String AbiPtrConv := do
  let a ← (abiPtrSide f x).mapError (s!"the source type {·}")
  let b ← (abiPtrSide g y).mapError (s!"the target type {·}")
  match a.fnTy, b.fnTy with
  | none, none =>
    unless compatibleType f g a.pointee b.pointee ||
        (abiErrorFree f a.pointee && abiErrorFree g b.pointee) do
      throw "the pointees differ and one may hold symbolic error storage or has no known storage"
  | some s, some t =>
    unless s == t do
      if let some why := f.fnTyNotC? a.pointee then throw s!"the source function type '{s}' {why}"
      if let some why := g.fnTyNotC? b.pointee then throw s!"the target function type '{t}' {why}"
    if b.align > a.align then
      throw s!"the target type asserts the function alignment {b.align} and the source type only \
        {a.align} (the model does not fix the address of a function)"
  | _, _ => throw "one is a function pointer and the other a data pointer"
  pure { src := a.form, dst := b.form,
         align := if b.align > a.align then b.align else 1,
         sentinel := if b.sentinel != a.sentinel then b.sentinel else none }

/-- The conversion of a value of type `x` of `f` into the type `y` of `g` at a bound extern call:
`none` for the same type, else `abiPtrConv` (the error names `position`). -/
private def abiValueConv (position : String) (f g : Func) (x y : TyId) :
    Except String (Option AbiPtrConv) :=
  if compatibleType f g x y then pure none
  else (abiPtrConv f g x y).map some |>.mapError
    (s!"{position}, which the C-ABI conversion does not cover: {·}")

/-- The C-ABI conversions of a call through the extern declaration `e` of `f` to `definition`:
each argument from its declared type to the definition's, the result from the definition's type
to the declared one (`AbiCall`). The error names the first position the rule does not cover. -/
def externAbiCall (f : Func) (e : ExternDecl) (definition : Func) : Except String AbiCall := do
  unless e.params.size == definition.params.size do
    throw "parameter count, which the C-ABI conversion does not change"
  let ret ← abiValueConv "result type" definition f definition.ret e.ret
  let params ← (e.params.zip definition.params).zipIdx.mapM fun ((x, y), k) =>
    abiValueConv s!"parameter {k} type" f definition x y
  pure { callee := definition.name, params, ret }

/-- The function types that a value of type `x` of `f` has before and after its conversion into
the type `y` of `g`, if it is a function pointer and they differ. -/
private def abiFnTys? (f g : Func) (x y : TyId) : Option (String × String) := do
  let name (f : Func) (t : TyId) := fnPtrTyName? f.types <| match f.types[t]? with
    | some (.optional c) => c
    | _ => t
  let s ← name f x
  let t ← name g y
  if s == t then none else some (s, t)

private def checkCallSignatureWith (f target : Func) (i : Inst) (args : Array Val)
    (index : OperandTypes) (sameType : TyId → TyId → Bool) (abi : Option AbiCall := none) :
    Except String Unit := do
  unless args.size == target.params.size do
    throw s!"{f.name}: inst {i.id}: callee '{target.name}' has {args.size} arguments, expected {target.params.size}"
  -- The types agree, or a position with a C-ABI conversion (`Func.abiCalls`) gets it from the rule.
  let agreesBy (conv : Option AbiPtrConv) (f g : Func) (x y : TyId) (same : Bool) : Bool :=
    match conv with
    | some c => (abiPtrConv f g x y).toOption == some c
    | none => same
  unless agreesBy (abi.bind (·.ret)) target f target.ret i.ty (sameType i.ty target.ret) do
    throw s!"{f.name}: inst {i.id}: callee '{target.name}' has an incompatible result type ({i.ty} versus {target.ret})"
  for (arg, k) in args.zipIdx do
    if let .func .. := arg then
      throw s!"{f.name}: inst {i.id}: callee '{target.name}' argument {k}: function values lack a structured signature in this AIR schema"
    let conv := abi.bind (·.param? k)
    let agrees : Bool := match arg with
      | .bool _ => conv.isNone && target.types[target.params[k]!]? == some .bool
      | .void => conv.isNone && target.types[target.params[k]!]? == some .void
      | v => ((index.valTy? v).map fun t =>
          agreesBy conv f target t target.params[k]! (sameType t target.params[k]!)).getD false
    unless agrees do
      throw s!"{f.name}: inst {i.id}: callee '{target.name}' has an incompatible argument {k} type (expected local type {target.params[k]!})"

/-- Validate a direct call, or one possible target of a call through a pointer to the function type
`via`, against the target's exported signature, up to the call's C-ABI conversions
(`Func.abiCalls`). -/
def checkCallSignature (f target : Func) (i : Inst) (args : Array Val)
    (index : OperandTypes := f.operandTypes) (via : Option String := none) : Except String Unit :=
  checkCallSignatureWith f target i args index (compatibleType f target)
    (AbiCall.of? f.abiCalls target.name via)

private abbrev SignaturePairs := Std.HashSet ((Nat × Nat) × (TyId × TyId))

/-- Cache structural equality only for an exact ordered function-table/type-ID pair.
Every call still checks its arity, operand types/forms and diagnostic context; only an
entirely successful signature check publishes new pairs. Untyped bool/void literals do
not establish a local type/layout pair and therefore never add one. -/
private def checkCallSignatureCached (f target : Func) (sourceIndex targetIndex : Nat)
    (i : Inst) (args : Array Val) (index : OperandTypes) (completed : SignaturePairs)
    (via : Option String := none) : Except String SignaturePairs := do
  let key (x y : TyId) := ((sourceIndex, targetIndex), (x, y))
  let sameType (x y : TyId) := completed.contains (key x y) || compatibleType f target x y
  let abi := AbiCall.of? f.abiCalls target.name via
  checkCallSignatureWith f target i args index sameType abi
  -- A converted position's types are not equal: it publishes no pair.
  let mut completed := if (abi.bind (·.ret)).isSome then completed
    else completed.insert (key i.ty target.ret)
  for (arg, k) in args.zipIdx do
    match arg with
    | .bool _ | .void => pure ()
    | _ =>
      if let some ty := index.valTy? arg then
        if (abi.bind (·.param? k)).isNone then
          completed := completed.insert (key ty target.params[k]!)
  return completed

/-- Constant forms and nested payloads remain typed for direct normalized API clients too. -/
private partial def checkConstant (f : Func) (index : OperandTypes) (expected : TyId) (v : Val)
    (depth : Nat := 0) : Except String Unit := do
  if depth ≥ 256 then throw s!"{f.name}: constant traversal exceeds 256 levels"
  let fail : Except String Unit := throw s!"{f.name}: constant has an incompatible type or value form (type {expected})"
  unless localValueCompatible f index v expected do fail
  let some t := f.types[expected]? | fail
  let recur (ty : TyId) (v : Val) := checkConstant f index ty v (depth + 1)
  match v, t with
  | .undef _, _ => pure ()
  | .int _ n, .int signed bits =>
    unless integerFits signed bits n do throw s!"{f.name}: integer constant does not fit type {expected}"
  | .int _ n, .struct _ "packed" _ | .int _ n, .union _ "packed" none _ =>
    let some bits := packedBits f.types expected | fail
    if bits > 65535 then throw s!"{f.name}: packed integer width exceeds 65535 bits"
    unless integerFits false bits n do throw s!"{f.name}: packed integer constant does not fit type {expected}"
  | .float _ n, .float bits =>
    unless supportedFloatWidth bits do fail
    unless n < 2 ^ bits do throw s!"{f.name}: float bit pattern does not fit type {expected}"
  | .err _ name, .errorSet names =>
    if let some names := names then
      unless names.contains name do throw s!"{f.name}: error '{name}' is not in its error set"
  | .errUnionErr _ name, .errorUnion set _ =>
    let some (.errorSet names) := f.types[set]? | fail
    if let some names := names then
      unless names.contains name do throw s!"{f.name}: error '{name}' is not in its error set"
  | .enumTag _ n, .enum name tag exhaustive fields =>
    let some (.int signed bits) := f.types[tag]? | fail
    unless integerFits signed bits n do throw s!"{f.name}: enum constant '{name}' does not fit its tag type"
    if exhaustive && !fields.any (·.2 == n) then
      throw s!"{f.name}: enum constant '{name}' has no field with tag {n}"
  | .ptrNull _, .ptr .. =>
    unless nullablePtrTy f.types f.layouts expected do fail
  | .bool _, .bool | .void, .void | .optNull _, .optional _ => pure ()
  | .ptrConst .., .ptr "one" .. | .ptrConst .., .ptr "many" ..
  | .ptrConst .., .ptr "c" .. => checkGlobalAliasConstants f v
  | .ptrOther .., .ptr .. | .ptrInt .., .ptr .. => pure ()
  | .optSome _ payload, .optional child => recur child payload
  | .errUnionOk _ payload, .errorUnion _ child => recur child payload
  | .unionVal _ field payload, .union name _ _ fields =>
    let some (fname, ty) := fields[field]? | fail
    if uninhabitedTy f.types ty then
      throw s!"{f.name}: a constant of union '{name}' with the noreturn variant '{fname}' active \
        is outside the subset (the variant has no values)"
    recur ty payload
  | .agg _ elems, .array n child sentinel =>
    unless elems.size == n + (if sentinel then 1 else 0) do fail
    elems.forM (recur child)
  | .agg _ elems, .vector n child =>
    unless elems.size == n do fail
    elems.forM (recur child)
  | .agg _ elems, .struct _ _ fields =>
    unless elems.size == fields.size do fail
    for (v, k) in elems.zipIdx do recur fields[k]!.2 v
  | .agg _ elems, .tuple fields =>
    unless elems.size == fields.size do fail
    if f.dialect.misplacesComptimeTuple && (f.layouts[expected]?.any (·.comptimeFields)) then
      throw s!"{f.name}: a constant tuple with a comptime field (type {expected}) is outside the \
        {f.dialect.backend} profile: Zig {f.dialect.version} writes its runtime fields at wrong \
        offsets (codegen.zig generateSymbol, docs/upstream/stage2-comptime-tuple-constant.md)"
    for (v, k) in elems.zipIdx do recur fields[k]! v
  -- `Io.Group.init`, the only constant of the handle type (`Json.lean`'s `parseVal`).
  | .agg _ elems, .ioGroup => unless elems.isEmpty do fail
  | .sliceConst _ p n, .ptr "slice" _ child =>
    let some pty := p.constTy? | fail
    let some (.ptr "many" _ item) := f.types[pty]? | fail
    unless localTypeCompatible f child item do fail
    let some nty := n.constTy? | fail
    unless f.types[nty]? == some (.int false (8 * ptrBytesOf f.layouts)) do fail
    recur pty p
    recur nty n
  | _, _ => fail

/-- Check normalized signature/instruction/global references also for direct API clients.
Raw canonicalization additionally checks lexical SSA scope and enclosing branch targets. -/
private def checkFunctionStructure (f : Func) (index : OperandTypes) : Except String Unit := do
  validateTypeGraph f.name f.types
  unless f.layouts.size == f.types.size do
    throw s!"{f.name}: layout table has {f.layouts.size} entries, expected {f.types.size}"
  for t in f.params ++ #[f.ret] do
    unless t < f.types.size do throw s!"{f.name}: signature has unknown type id {t}"
  let insts := index.insts
  let mut ids : Std.HashSet InstId := {}
  -- An instruction without a result (`Op.hasResult`) has no name in the generated code.
  let mut noResultIds : Std.HashSet InstId := {}
  for i in insts do
    if ids.contains i.id then throw s!"{f.name}: duplicate instruction id {i.id}"
    ids := ids.insert i.id
    unless i.op.hasResult do noResultIds := noResultIds.insert i.id
    unless i.ty < f.types.size do throw s!"{f.name}: inst {i.id}: unknown type id {i.ty}"
  let value (root : Val) (checkForm : Bool := true) : Except String Unit := do
    if let some t := root.constTy? then
      unless t < f.types.size do throw s!"{f.name}: constant has unknown type id {t}"
      if checkForm then checkConstant f index t root
    let mut todo : List (Val × Nat) := [(root, 0)]
    while !todo.isEmpty do
      let (v, depth) := todo.head!
      todo := todo.tail!
      if depth ≥ 256 then throw s!"{f.name}: constant traversal exceeds 256 levels"
      if let some t := v.constTy? then
        unless t < f.types.size do throw s!"{f.name}: constant has unknown type id {t}"
      match v with
      | .inst id =>
        unless ids.contains id do throw s!"{f.name}: unknown instruction ref {id}"
        if noResultIds.contains id then
          throw s!"{f.name}: instruction ref {id} names an instruction that has no result"
      | .ptrConst _ g _ =>
        unless g < f.globals.size do throw s!"{f.name}: pointer has unknown global id {g}"
      | .agg _ vs => todo := (vs.toList.map fun v => (v, depth + 1)) ++ todo
      | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => todo := (v, depth + 1) :: todo
      | .sliceConst _ p n => todo := (p, depth + 1) :: (n, depth + 1) :: todo
      | _ => pure ()
  for g in f.globals do
    unless g.ty < f.types.size do throw s!"{f.name}: global has unknown type id {g.ty}"
    unless g.name.isSome || g.isConst do
      throw s!"{f.name}: unnamed mutable global is ambiguous (only unnamed constants are shared)"
    match g.init with
    | none =>
      -- Only `extern` storage is absent by definition (`checkExternGlobal`).
      unless g.isExtern do throw s!"{f.name}: global has no initial value"
    | some v =>
      value v false
      if let .func name .. := v then
        unless g.name == some name && g.isConst && (f.types[g.ty]?.map isFnTy).getD false do
          throw s!"{f.name}: global function initializer must be its named constant function block"
      else checkConstant f index g.ty v
  -- The block table places an unnamed constant after the ones it points into (`constOrder`).
  if let some (j, _) := (f.constOrder (Array.range f.globals.size)).find? (·.2) then
    throw s!"{f.name}: unnamed constant {j} is on a cycle of pointers between unnamed constants \
      (their blocks cannot be ordered)"
  for i in insts do
    let e := i.op.effects
    for v in e.values ++ e.places ++ e.debug do value v
    match i.op with
    | .arg k =>
      let some p := f.params[k]? | throw s!"{f.name}: inst {i.id}: unknown parameter {k}"
      unless localTypeCompatible f i.ty p do
        throw s!"{f.name}: inst {i.id}: argument instruction has an incompatible parameter {k} type"
    | .ret v =>
      unless localValueCompatible f index v f.ret do
        throw s!"{f.name}: inst {i.id}: return value has an incompatible result type"
    | .retLoad ptr =>
      let some pty := index.valTy? ptr
        | throw s!"{f.name}: inst {i.id}: loaded return has no pointer type"
      let some (.ptr size _ child) := f.types[pty]?
        | throw s!"{f.name}: inst {i.id}: loaded return operand is not a pointer"
      unless size == "one" || size == "many" || size == "c" do
        throw s!"{f.name}: inst {i.id}: loaded return operand is not a loadable pointer"
      unless localTypeCompatible f child f.ret do
        throw s!"{f.name}: inst {i.id}: loaded return has an incompatible result type"
    -- The sentinel that the emitter appends to the items is checked as an operand constant.
    | .aggregateInit _ | .splat _ =>
      if let some (some s) := arraySentinel? f.types f.layouts i.ty then value s
    | _ => pure ()

/-- The type graph reachable from emitted signatures, instructions, constants and globals.
Recognized model types have no implementation children in the normalized IR. -/
private def typeClosure (types : Array Ty) (roots : List TyId) (seen : Std.HashSet TyId) :
    Std.HashSet TyId := Id.run do
  let mut seen := seen
  let mut todo := roots
  while !todo.isEmpty do
    let id := todo.head!
    todo := todo.tail!
    if seen.contains id then continue
    seen := seen.insert id
    todo := ((types[id]?.map childTys).getD #[]).toList ++ todo
  return seen

/-- Collect reachable IDs without validating them; unknown IDs remain in the result. Roots
stream through one shared closure algorithm. SSA references add no roots because every
instruction type is already covered. This pure collector is exposed for equivalence tests. -/
def programUsedTypes (f : Func) (index : OperandTypes := f.operandTypes) : Std.HashSet TyId := Id.run do
  let mut seen := typeClosure f.types (f.params ++ #[f.ret]).toList {}
  let scan (root : Val) (seen : Std.HashSet TyId) : Std.HashSet TyId := Id.run do
    let mut seen := seen
    let mut values : List Val := [root]
    while !values.isEmpty do
      let v := values.head!
      values := values.tail!
      if let some ty := v.constTy? then seen := typeClosure f.types [ty] seen
      match v with
      | .agg _ vs => values := vs.toList ++ values
      | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => values := v :: values
      | .sliceConst _ p n => values := p :: n :: values
      | _ => pure ()
    return seen
  for i in index.insts do
    seen := typeClosure f.types [i.ty] seen
    for v in valueOperands i.op ++ ptrOperands i.op do
      if let .inst _ := v then continue
      seen := scan v seen
  for g in f.globals do
    seen := typeClosure f.types [g.ty] seen
    if let some v := g.init then seen := scan v seen
  return seen

/-- Which boundary reports a whole-program finding. The diagnostic collector separately
collects call signatures, model signatures, spawn tuples, missing callees and indirect
callee types per call; the other kinds exist only in the whole-program validator. -/
inductive ProgramIssueKind where
  | model | structure | sharedDefinition | stdConflict | indirectCallee | indirectTarget
  | callSignature | progressHint | modelSignature | spawnTarget | spawnWorker | threadSpawn
  | callee | memory | fallibleSpawn | futureCancel | ioTaskThreadlocal | undefArgument
  deriving BEq, Repr

def ProgramIssueKind.collectedPerCall : ProgramIssueKind → Bool
  | .indirectCallee | .callSignature | .modelSignature | .spawnWorker | .threadSpawn | .callee => true
  | _ => false

/-- One independent whole-program finding: each comes from a first-error validator of one
definition, call site or memory item. -/
structure ProgramIssue where
  kind : ProgramIssueKind
  function : Option String := none
  instruction : Option Nat := none
  message : String

/-- The model knows the place of every `undefined` part of the constant `v` of type `ty`, by default
its own type. -/
def Func.hasUndefParts (f : Func) (v : Val) (ty : TyId := (v.constTy?).getD f.types.size) : Bool :=
  (undefParts f.dialect f.types f.layouts ty v).isSome

/-- The `undefined` parts of results and of made values (`Op.madeValue?`) that have no explicit form:
those of a value that is not carried as its bytes (`Func.raw`, `Air2Lean/UndefFlow.lean`), because
some use of it needs a whole value of its type, or a part whose place the model does not give. -/
def undefValueIssues (funcs : Array Func) : Array ProgramIssue :=
  funcs.flatMap fun f => Id.run do
    let insts := f.allInsts
    insts.filterMap fun i => do
      let (v, ty, raw, what) ← match i.op with
        | .ret v => some (v, f.ret, f.raw.ret, "the function's result")
        | .br t v => some (v, ((insts.find? (·.id == t)).map (·.ty)).getD f.types.size,
            f.raw.insts.contains t, "a block's result")
        | op => (op.madeValue? i.ty).map fun v =>
            (v, i.ty, f.raw.insts.contains i.id, "a part of a value")
      if !v.hasUndefExcept f.admitsUndefPtr then none
      let why ← if !raw then some "that some use needs as a whole value"
        else if !f.hasUndefParts v ty then some "whose place in memory the model does not give"
        else none
      some { kind := .undefArgument, function := f.name, instruction := i.id,
             message := undefMessage f i.id s!"an `undefined` operand, {what} {why}," }

/-- The `undefined` arguments (`Func.undefArgs`) that a function may read (`readParams`). Zig
gives `undefined` no value: each read may see another one, and a branch on it is illegal
behaviour, so neither a default nor one arbitrary value stands for it. An argument that no
function of the call reads needs none, and one that a function takes as bytes (`Func.raw`) has its
undefined parts in them. `modelled`: the symbols with a registry model. -/
def undefArgIssues (funcs : Array Func) (modelled : String → Bool) : Array ProgramIssue := Id.run do
  let calls := funcs.flatMap fun f => f.allInsts.flatMap fun i =>
    (f.undefArgs i.op).map fun (k, _) => (f, i, k)
  if calls.isEmpty then return #[]
  let refs := fnRefs funcs
  let translated := funcs.foldl (init := ({} : Std.HashSet String)) fun acc f =>
    if modelled f.name || modelledStdFn f.name f.allocatorModel f.ioModel ||
        ownerCheckedUnlocks.contains f.name then acc
    else acc.insert f.name
  let read := readParams funcs refs translated.contains
  calls.filterMap fun (f, i, k) => do
    let .call callee args := i.op | none
    -- A callee can take the argument's bytes (`Func.raw`).
    let bytes := f.hasUndefParts (args[k]?.getD .void)
    let converted := (f.abiCallsAt callee).any (·.param? k |>.isSome)
    let why : String ← match f.callTargets? refs translated.contains callee with
      | none => some "of a call that can run code that is not translated"
      | some targets =>
        if converted then some "with a C-ABI conversion" else
        (targets.find? fun t => read.contains (t, k) && !(bytes && f.raw.args.contains (t, k))).map
          fun t => s!"that '{t}' may read"
    some { kind := .undefArgument, function := f.name, instruction := i.id,
           message := undefMessage f i.id s!"an `undefined` operand, argument {k} {why}," }

/-- Definitions which emission shares by name must agree across every file. -/
private def sharedDefinitionIssues (funcs : Array Func) : Array OperandTypes × Array ProgramIssue := Id.run do
  let mut issues : Array ProgramIssue := #[]
  let mut functions : Std.HashSet String := {}
  let mut indexes : Array OperandTypes := #[]
  for f in funcs do
    if functions.contains f.name then
      issues := issues.push { kind := .sharedDefinition, function := f.name, message := s!"duplicate function name '{f.name}'" }
    functions := functions.insert f.name
    let index := f.operandTypes
    if let .error message := checkFunctionStructure f index then
      issues := issues.push { kind := .structure, function := f.name, message }
    indexes := indexes.push index
  -- Later checks index structurally valid functions only.
  if issues.any (·.kind == .structure) then return (indexes, issues)
  let mut globals : Std.HashMap String (Nat × Nat) := {}
  let mut globalComparisons : Std.HashMap (Nat × Nat) (Std.HashSet (Nat × Nat)) := {}
  let mut namedTypes : Std.HashMap String (Func × TyId) := {}
  for (f, fileIndex) in funcs.zipIdx do
    let shared (message : String) : ProgramIssue := { kind := .sharedDefinition, function := f.name, message }
    for (g, k) in f.globals.zipIdx do
      if let some n := g.name then
        if functions.contains n then
          unless (match g.init with | some (.func nm ..) => nm == n | _ => false) do
            issues := issues.push (shared s!"{f.name}: global '{n}' collides with a function name")
        if let some (previousIndex, id) := globals[n]? then
          match funcs[previousIndex]? with
          | none =>
            issues := issues.push (shared s!"{f.name}: shared global '{n}' refers to unknown function table {previousIndex}")
          | some previous =>
            let key := (fileIndex, previousIndex)
            let completed : Std.HashSet (Nat × Nat) := globalComparisons[key]?.getD {}
            globalComparisons := globalComparisons.erase key
            match compatibleGlobalCached f previous k id completed with
            | some completed => globalComparisons := globalComparisons.insert key completed
            | none =>
              issues := issues.push (shared s!"{f.name}: inconsistent shared global '{n}' (previous definition in '{previous.name}')")
        else globals := globals.insert n (fileIndex, k)
    let used := programUsedTypes f indexes[fileIndex]!
    for (t, k) in f.types.zipIdx do
      unless used.contains k do continue
      let name := match t with
        | .struct n .. | .enum n .. | .union n .. => some n
        | _ => none
      if let some n := name then
        if let some (previous, id) := namedTypes[n]? then
          unless compatibleType f previous k id do
            issues := issues.push (shared s!"{f.name}: inconsistent shared type '{n}' (previous definition in '{previous.name}')")
        else namedTypes := namedTypes.insert n (f, k)
  return (indexes, issues)

/-- A call to the allocator model (`ZigLean/Mem/Alloc.lean`): the pointers and slices in its
arguments and result have a known item size and `ptr_align`, and a slice that it remaps or
reallocates has no sentinel. -/
def checkAllocCall (f : Func) (fn : AllocFn) (args : Array Val) (ret : TyId)
    (index : OperandTypes := f.operandTypes) : Except String Unit := do
  let tyOf := index.valTy?
  -- `args[1]` is a pointer or slice, except the item count of `alloc`.
  let argPtr := if fn == .alloc || fn == .alignedAlloc || fn == .allocSentinel then #[] else (args.extract 1 2).filterMap tyOf
  let ptrs := (match f.types[ret]? with
    | some (.errorUnion _ p) | some (.optional p) => #[p]
    | _ => #[]) ++ argPtr
  for p in ptrs do
    let known := (ptrChild f.types p).bind (f.layouts[·]?.bind (·.size)) |>.isSome
    let l := f.layouts[p]?.getD {}
    unless known && l.ptrAlign.isSome do
      throw s!"{f.name}: a call to the allocator ({repr fn}) with pointer type {p}, which has \
        no item size or `ptr_align` in the AIR file"
    if l.sentinel && fn == .remap then
      throw s!"{f.name}: a remap of a slice with a sentinel is outside the subset"
    if l.sentinel && fn == .realloc then
      throw s!"{f.name}: a realloc of a slice with a sentinel is outside the subset; reallocate \
        the absorbed len + 1 byte buffer and store the sentinel"

/-- Compare argument types across per-function type tables. Pointer values keep their
identity; the source alignment must satisfy the target and mutable pointers may become
const. Other implicit `@call` coercions require an explicit source cast before capture. -/
private abbrev SpawnTyCache := Std.HashMap (TyId × TyId × Bool) Bool

/-- Completed pairs are shared across sibling fields. Cycle assumptions remain
local to the current recursion path and are never inserted as completed checks. -/
private partial def sameSpawnTyCached (source target : Func) (a b : TyId)
    (seen : Array (TyId × TyId × Bool)) (allowPtrCoercion : Bool) :
    StateM SpawnTyCache Bool := do
  let key := (a, b, allowPtrCoercion)
  if seen.contains key then return true
  if let some result := (← get)[key]? then return result
  let recur := fun x y => sameSpawnTyCached source target x y (seen.push key) false
  let fields := fun (xs ys : Array (String × TyId)) => do
    if xs.size != ys.size then return false
    for (x, y) in xs.zip ys do
      if x.1 != y.1 then return false
      unless ← recur x.2 y.2 do return false
    return true
  let result ← match source.types[a]?, target.types[b]? with
    | some (.ptr sz c x), some (.ptr tz d y) => do
      let sl := source.layouts[a]?.getD {}
      let tl := target.layouts[b]?.getD {}
      if !(sz == tz && (if allowPtrCoercion then !c || d else c == d) &&
          (if allowPtrCoercion then decide (sl.ptrAlign.getD 1 ≥ tl.ptrAlign.getD 1)
           else sl.ptrAlign == tl.ptrAlign) &&
          sl.sentinel == tl.sentinel && sl.sameKnownSentinel tl &&
          sl.isVolatile == tl.isVolatile &&
          sl.hostSize == tl.hostSize && sl.bitOffset == tl.bitOffset) then return false
      recur x y
    | some (.array n x s), some (.array m y t) =>
      if n == m && s == t then recur x y else pure false
    | some (.vector n x), some (.vector m y) => if n == m then recur x y else pure false
    | some (.optional x), some (.optional y) => recur x y
    | some (.future x), some (.future y) => recur x y
    | some (.errorUnion sx x), some (.errorUnion sy y) => do
      unless ← recur sx sy do return false
      recur x y
    | some (.struct n l xs), some (.struct m k ys) =>
      if n == m && l == k then fields xs ys else pure false
    | some (.enum n x e fs), some (.enum m y d gs) => do
      if !(n == m && e == d) then return false
      unless ← recur x y do return false
      pure (fs == gs)
    | some (.union n l tx xs), some (.union m k ty ys) => do
      if !(n == m && l == k) then return false
      unless ← fields xs ys do return false
      match tx, ty with
      | none, none => pure true
      | some x, some y => recur x y
      | _, _ => pure false
    | some (.tuple xs), some (.tuple ys) => do
      if xs.size != ys.size then return false
      for (x, y) in xs.zip ys do
        unless ← recur x y do return false
      return true
    | some x, some y => pure (x == y)
    | _, _ => pure false
  modify (·.insert key result)
  return result

partial def sameSpawnTy (source target : Func) (a b : TyId)
    (seen : Array (TyId × TyId × Bool) := #[]) (allowPtrCoercion : Bool := true) : Bool :=
  (sameSpawnTyCached source target a b seen allowPtrCoercion).run' {}

/-- Capture exactly the worker's runtime parameters. Zero fields are valid; every field
is copied as a value, including pointer identity. Ownership remains an explicit proof
obligation on the captured target, not an automatic exclusive transfer. -/
def checkThreadSpawn (f : Func) (worker : Func) (callee : String) (k : Nat) (args : Array Val)
    (operandIndex : OperandTypes := f.operandTypes) (futureResult : Option TyId := none) :
    Except String Unit := do
  unless args.size == k + 1 do
    throw s!"{f.name}: {callee} has {args.size} runtime arguments, expected {k + 1}"
  let tyOf := operandIndex.valTy?
  let some argsTy := args[k]?.bind tyOf
    | throw s!"{f.name}: a call to {callee} has no args-tuple type"
  let some (.tuple fields) := f.types[argsTy]?
    | throw s!"{f.name}: {callee}'s args argument is not a tuple"
  unless fields.size == worker.params.size do
    throw s!"{f.name}: {callee}'s args tuple has {fields.size} fields, but worker '{worker.name}' has {worker.params.size} runtime parameters"
  let mut completed : SpawnTyCache := {}
  for index in [:fields.size] do
    let (compatible, cache) := (sameSpawnTyCached f worker fields[index]! worker.params[index]! #[] true).run completed
    completed := cache
    unless compatible do
      throw s!"{f.name}: {callee} argument {index} does not match worker '{worker.name}' parameter {index}; capture the exact runtime parameter type with an explicit cast"
  if let some r := futureResult then
    -- `Io.async`: the task's result is the future's `result` (`docs/futures.md`).
    unless compatibleType f worker r worker.ret do
      throw s!"{f.name}: {callee} worker '{worker.name}' does not return the Io.Future result type"
    return
  let validRet := match worker.types[worker.ret]? with
    | some .void | some .noreturn => true
    | some (.int false 8) => callee == "Thread.spawn"
    | _ => false
  unless validRet do
    throw s!"{f.name}: {callee} worker '{worker.name}' has an unsupported result; supported workers return void or noreturn, and Thread.spawn also accepts u8; error-return handling is outside the model"

/-- The page size of the trusted OS model's target (`Zig.Os.Target.pageSize`): the
`page_size_min` alignment of `posix.mmap`'s pointers. `none`: no OS model for the target. -/
def osPageSize? (targetOs : String) : Option Nat :=
  match targetOs with
  | "linux" => some 4096
  | "macos" => some 16384
  | _ => none

/-- `posix.mmap`/`munmap`/`mremap` (`--allocator-model translated`, OSM-01): the per-version
signatures the emitter passes to `Zig.Os.*`. Pointers are page-aligned `u8` pointers,
`prot`/`flags` are 32-bit packed structs (except `prot : u32` before 0.16.0), the result is an
error union over a mutable page-aligned byte slice whose error set admits `OutOfMemory` (the
only error the model returns). `mremap` exists only on Linux. -/
def checkOsCall (f : Func) (callee : String) (fn : OsFn) (args : Array Val) (ret : TyId)
    (index : OperandTypes) : Except String Unit := do
  let fail (what : String) : Except String Unit :=
    throw s!"{f.name}: model callee '{callee}' has an incompatible {what} signature"
  let require (ok : Bool) (what : String) := if ok then pure () else fail what
  let some page := osPageSize? f.targetOs
    | throw s!"{f.name}: '{callee}' has no OS model for target OS '{f.targetOs}' (linux, macos)"
  -- The Linux futex rows take the target's byte order and errno numbering (`Zig.Os.Linux.Abi`,
  -- `Dialect.linuxAbiArg?`; WAKE reads no memory). The other OS models are of little-endian
  -- targets: a clock writes its `timespec` as little-endian stores.
  if f.dialect.bigEndian && !fn.byteOrdered then
    throw s!"{f.name}: '{callee}' has no OS model for a big-endian target (docs/os-threads.md)"
  let argId (k : Nat) := args[k]?.bind index.valTy?
  let argTy (k : Nat) := (argId k).bind (f.types[·]?)
  let pageBytes (id : Option TyId) (size : String) (isConst : Bool) : Bool := match id with
    | some t => match f.types[t]?, f.layouts[t]? with
      | some (.ptr s c child), some l =>
        s == size && c == isConst && f.types[child]? == some (.int false 8) &&
          l.ptrAlign == some page && !l.sentinel && !l.isVolatile && !l.allowzero && l.hostSize == 0
      | _, _ => false
    | none => false
  let optPage (k : Nat) : Bool := match argTy k with
    | some (.optional p) => pageBytes (some p) "many" false
    | _ => false
  let isSize (k : Nat) := argTy k == some (.int false 64)
  -- The flag structs must be std's own OS types: of module `std` by the type's module identity
  -- (`Air2Lean/Air/Identity.lean`, B1), so a user `os.zig` in the root module, whose type
  -- `os.linux.MAP` keeps its bare name as key, does not pass. A legacy export without module
  -- identity has only the name.
  let stdFlags : List String := if f.targetOs == "linux" then ["os.linux."] else ["macho.", "c."]
  let stdModule (name : String) : Bool :=
    match (f.identities.find? (·.key == name)).map (·.module) with
    | some (some m) => m == "std"
    | _ => f.identities.all (·.module.isNone)
  let stdNamed (name : String) : Bool := stdFlags.any (name.startsWith ·) && stdModule name
  let packed32 (k : Nat) : Bool := match argId k, argTy k with
    | some t, some (.struct name "packed" _) => packedBits f.types t == some 32 && stdNamed name
    | _, _ => false
  let mapping : Bool := match f.types[ret]? with
    | some (.errorUnion set p) =>
      pageBytes (some p) "slice" false && match f.types[set]? with
        | some (.errorSet (some names)) => names.contains "OutOfMemory"
        | some (.errorSet none) => true
        | _ => false
    | _ => false
  let int32 (signed : Bool) (k : Nat) : Bool := argTy k == some (.int signed 32)
  let usizeRet : Bool := f.types[ret]? == some (.int false 64)
  let cIntRet : Bool := f.types[ret]? == some (.int true 32)
  -- `clockid_t`: a std `enum(u32)`, passed as its bits.
  let enum32 (k : Nat) : Bool := match argTy k with
    | some (.enum name tag _ _) => f.types[tag]? == some (.int false 32) && stdNamed name
    | _ => false
  -- A std `timespec`: `{ sec, nsec }`, two `isize` (`Zig.Os.writeTimespec`, `readTimespec`).
  let timespec (t : TyId) : Bool := match f.types[t]? with
    | some (.struct name "extern" fs) =>
      stdNamed name && fs.size == 2 && fs.all (f.types[·.2]? == some (.int true 64))
    | _ => false
  let anyopaque (t : TyId) : Bool := f.types[t]? == some Ty.anyopaque
  -- A plain single-item pointer (no volatile, `allowzero` or packed-field metadata) to `child`.
  let plainPtr (id : Option TyId) (isConst : Bool) (child : TyId → Bool) : Bool := match id with
    | some t => match f.types[t]?, f.layouts[t]? with
      | some (.ptr "one" c ch), some l =>
        c == isConst && child ch && !l.isVolatile && !l.allowzero && l.hostSize == 0
      | _, _ => false
    | none => false
  -- The Linux futex rows' address/op/value: 0.15.2 on `*const anyopaque`, `FUTEX_OP`, `u32`;
  -- 0.14.1 `*const i32`, `u32`, `i32`.
  let futexArgs (packedOp : Bool) : Bool :=
    if packedOp then plainPtr (argId 0) true anyopaque && packed32 1 && int32 false 2
    else plainPtr (argId 0) true (fun t => f.types[t]? == some (.int true 32)) && int32 false 1 &&
      int32 true 2
  -- libc's ulock rows' `UL`, `?*const anyopaque`, `u64`.
  let ulockArgs : Bool := packed32 0 && (match argTy 1 with
    | some (.optional p) => plainPtr (some p) true anyopaque
    | _ => false) && argTy 2 == some (.int false 64)
  match fn with
  | .mmap =>
    require (args.size == 6) "argument count"
    let prot := if f.dialect.version.mmapProtIsU32 then argTy 2 == some (.int false 32) else packed32 2
    require (optPage 0 && isSize 1 && prot && packed32 3) "hint/length/prot/flags"
    require (argTy 4 == some (.int true 32)) "fd"
    require (match argTy 5 with | some (.int _ 64) => true | _ => false) "offset"
    require mapping "error-union page slice result"
  | .munmap =>
    require (args.size == 1) "argument count"
    require (pageBytes (argId 0) "slice" true) "page slice argument"
    require (f.types[ret]? == some .void) "void result"
  | .mremap =>
    require (f.targetOs == "linux") "Linux-only mremap"
    require (args.size == 5) "argument count"
    require (optPage 0 && isSize 1 && isSize 2 && packed32 3 && optPage 4) "address/lengths/flags/new address"
    require mapping "error-union page slice result"
  -- OSY-01: the raw Linux wrapper (`usize`, `-errno` on failure) and libc's `c_int`.
  | .schedYield =>
    require (f.targetOs == "linux") "Linux-only os.linux"
    require (args.isEmpty && f.types[ret]? == some (.int false 64)) "() usize"
  | .cSchedYield =>
    require (f.targetOs == "macos") "macOS libc"
    require (args.isEmpty && f.types[ret]? == some (.int true 32)) "() c_int"
  | .cErrno =>
    require (f.targetOs == "macos") "macOS libc"
    require (args.isEmpty && match f.types[ret]? with
      | some (.ptr "one" false child) => f.types[child]? == some (.int true 32)
      | _ => false) "() *c_int"
  -- OSK-01: `clock_gettime(clockid_t, *timespec)`, the raw Linux wrapper and libc's.
  | .clockGettime | .cClockGettime =>
    require (f.targetOs == if fn == .clockGettime then "linux" else "macos") "target OS"
    require (args.size == 2 && enum32 0 && plainPtr (argId 1) false timespec) "clockid_t/*timespec"
    require (if fn == .clockGettime then usizeRet else cIntRet) "result"
  -- OSF-01: the timed or untimed futex wait.
  | .futex4 | .futexWaitRaw =>
    require (f.targetOs == "linux") "Linux-only os.linux"
    require (args.size == 4) "argument count"
    require (futexArgs (fn == .futex4)) "address/op/value"
    require (match argTy 3 with
      | some (.optional p) => plainPtr (some p) true timespec
      | _ => false) "?*const timespec timeout"
    require usizeRet "usize result"
  | .ulockWait2 | .ulockWait =>
    require (f.targetOs == "macos") "macOS libc"
    require (args.size == (if fn == .ulockWait2 then 5 else 4)) "argument count"
    require ulockArgs "UL/?*const anyopaque/u64"
    require (if fn == .ulockWait2 then argTy 3 == some (.int false 64) && argTy 4 == some (.int false 64)
      else int32 false 3) "timeout"
    require cIntRet "c_int result"
  -- OSF-02: the futex wake.
  | .futex3 | .futexWakeRaw =>
    require (f.targetOs == "linux") "Linux-only os.linux"
    require (args.size == 3) "argument count"
    require (futexArgs (fn == .futex3)) "address/op/value"
    require usizeRet "usize result"
  | .ulockWake =>
    require (f.targetOs == "macos") "macOS libc"
    require (args.size == 3) "argument count"
    require ulockArgs "UL/?*const anyopaque/u64"
    require cIntRet "c_int result"

/-- Recognized model names still require the runtime signature the emitter applies.
Comptime-only arguments are absent from AIR; worker arguments are checked separately. -/
def checkModelSignature (f : Func) (callee : String) (args : Array Val) (ret : TyId)
    (index : OperandTypes := f.operandTypes) : Except String Unit := do
  let argTy (k : Nat) := args[k]?.bind index.valTy? |>.bind (f.types[·]?)
  let result := f.types[ret]?
  let fail (what : String) : Except String Unit :=
    throw s!"{f.name}: model callee '{callee}' has an incompatible {what} signature"
  let count (n : Nat) := if args.size == n then pure () else fail s!"argument count ({args.size}, expected {n})"
  let require (ok : Bool) (what : String) := if ok then pure () else fail what
  let isPtr (size : String) (t : Option Ty) := match t with
    | some (.ptr s ..) => s == size | _ => false
  let usizeBits := 8 * ptrBytesOf f.layouts
  let isSize (t : Option Ty) := t == some (.int false usizeBits)
  let isCode (t : Option Ty) := t == some (.int false 32)
  let errorPayload := match result with
    | some (.errorUnion s p) =>
      if (match f.types[s]? with | some (.errorSet _) => true | _ => false) then f.types[p]? else none
    | _ => none
  let optionalPayload := match result with | some (.optional p) => f.types[p]? | _ => none
  let pointer (k : Nat) := isPtr "one" (argTy k)
  let receiver (k : Nat) (name : String) := match argTy k with
    | some (.ptr "one" false c) => match f.types[c]? with
      | some (.struct n ..) => n == name
      | some .ioGroup => name == "Io.Group"
      | _ => false
    | _ => false
  let unit := result == some .void
  let errorUnit := errorPayload == some .void
  let checkFutex (ptrIndex valueIndex : Nat) (sameValue : Bool := true) : Except String Unit := do
    require (pointer ptrIndex) "pointer argument"
    let some v := args[valueIndex]?.bind index.valTy? | fail "value argument"
    require (packedBits f.types v == some 32) "32-bit futex value"
    let some p := args[ptrIndex]?.bind index.valTy? | fail "pointer argument"
    let some c := ptrChild f.types p | fail "pointer argument"
    let child := match f.types[c]? with
      | some (.struct _ _ fields) => if fields.size == 1 then fields[0]!.2 else c
      | _ => c
    require (packedBits f.types child == some 32) "32-bit futex pointee"
    if sameValue then require (compatibleType f f child v) "futex pointee/value"
  if let some model := stdModel? callee f.allocatorModel f.ioModel then
    -- A rejected row reports its own reason (`checkProgram`); a modelled one needs a review.
    if modelledStdFn callee f.allocatorModel f.ioModel && !model.qualifies f.dialect.version then
      throw s!"{f.name}: model callee '{callee}' is not qualified for this Zig version: \
        {model.symbol} qualified Zig {", ".intercalate (model.zigVersions.toList.map toString)}; \
        no reviewed std source for Zig {f.dialect.version}"
    if let some why := model.targetGap? f.dialect then
      throw s!"{f.name}: model callee '{callee}' is not qualified for this target with Zig \
        {f.dialect.version}: {why}"
    -- An OS primitive's row rejects the target by its OS (`checkOsCall`).
    if usizeBits != 64 && (osFn? callee f.allocatorModel).isNone then
      if let some why := model.widthGap? then
        throw s!"{f.name}: model callee '{callee}' is outside the {usizeBits}-bit pointer model ({why})"
  if let some fn := osFn? callee f.allocatorModel then
    checkOsCall f callee fn args ret index
  else if let some fn := allocFn? callee f.allocatorModel then
    count (if fn == .create then 1 else if fn == .remap || fn == .realloc then 3 else 2)
    require (argTy 0 == some .allocator) "allocator argument"
    if fn == .create || fn == .alloc || fn == .alignedAlloc || fn == .allocSentinel || fn == .dupe ||
        fn == .realloc then
      let hasOutOfMemory := match result with
        | some (.errorUnion set _) => match f.types[set]? with
          | some (.errorSet none) => true
          | some (.errorSet (some names)) => names.contains "OutOfMemory"
          | _ => false
        | _ => false
      require hasOutOfMemory "error set admitting OutOfMemory"
    match fn with
    | .create => require (isPtr "one" errorPayload) "error-union pointer result"
    | .alloc | .alignedAlloc | .allocSentinel =>
      require (isSize (argTy 1)) "item-count argument"
      require (isPtr "slice" errorPayload) "error-union slice result"
    | .dupe =>
      require (isPtr "slice" (argTy 1)) "source slice argument"
      require (isPtr "slice" errorPayload) "error-union slice result"
    | .destroy => require (pointer 1 && unit) "pointer/void"
    | .free => require (isPtr "slice" (argTy 1) && unit) "slice/void"
    | .remap =>
      require (isPtr "slice" (argTy 1) && isSize (argTy 2)) "slice/item-count arguments"
      require (isPtr "slice" optionalPayload) "optional slice result"
    | .realloc =>
      require (isPtr "slice" (argTy 1) && isSize (argTy 2)) "slice/item-count arguments"
      require (isPtr "slice" errorPayload) "error-union slice result"
    if fn == .dupe || fn == .remap || fn == .realloc then
      let some source := args[1]?.bind index.valTy? | fail "source slice argument"
      let some srcChild := ptrChild f.types source | fail "source slice argument"
      let payload := match result with | some (.errorUnion _ p) | some (.optional p) => some p | _ => none
      let some dstChild := payload.bind (ptrChild f.types) | fail "slice result"
      require (compatibleType f f srcChild dstChild) "slice item type"
    if fn == .allocSentinel then
      let some (.errorUnion _ p) := result | fail "error-union slice result"
      let some (.ptr "slice" false child) := f.types[p]?
        | fail "mutable byte sentinel slice result"
      require (f.types[child]? == some (.int false 8)) "allocSentinel supports only u8"
      let l := f.layouts[p]?.getD {}
      require (l.sentinel && l.ptrAlign == some 1) "byte sentinel slice with alignment 1"
      require (l.hostSize == 0 && l.bitOffset == 0) "ordinary byte sentinel pointer without packed metadata"
      let some sentinel := l.sentinelByte | fail "explicit exported sentinel_byte"
      require (decide (sentinel < 256)) "sentinel_byte in 0..255"
    if fn == .realloc then
      -- The model (`Zig.Allocator.realloc`) is byte-only: alignment-1 `u8` slices.
      let some (.errorUnion _ p) := result | fail "error-union slice result"
      for t in (args[1]?.bind index.valTy?).toArray.push p do
        let some (.ptr "slice" _ child) := f.types[t]? | fail "byte slice"
        require (f.types[child]? == some (.int false 8)) "realloc supports only u8"
        let l := f.layouts[t]?.getD {}
        require (l.ptrAlign == some 1) "byte slice with alignment 1"
        require (l.hostSize == 0 && l.bitOffset == 0) "ordinary byte slice without packed metadata"
    checkAllocCall f fn args ret index
  else if let some fn := threadFn? callee f.ioModel then
    match fn with
    | .spawn =>
      count 2
      require (errorPayload == some .thread) "error-union Thread result"
      require (match argTy 0 with | some (.struct "Thread.SpawnConfig" ..) => true | _ => false) "spawn configuration"
    | .join | .detach => count 1; require (argTy 0 == some .thread && unit) "Thread/void"
    | .groupAsync | .groupConcurrent =>
      count 3
      require (receiver 0 "Io.Group" && argTy 1 == some .io) "Group/Io arguments"
      require (if fn == .groupAsync then unit else errorUnit) "result"
    | .groupAwait | .groupCancel =>
      count 2
      require (receiver 0 "Io.Group" && argTy 1 == some .io) "Group/Io arguments"
      require (if fn == .groupAwait then errorUnit else unit) "result"
    | .futexWait | .futexWaitU | .futexWake =>
      count 3
      require (argTy 0 == some .io) "Io argument"
      checkFutex 1 2 (fn != .futexWake)
      if fn == .futexWake then require (isCode (argTy 2)) "wake-count argument"
      require (if fn == .futexWait then errorUnit else unit) "result"
    | .osLock | .osUnlock | .osTryLock =>
      count 1
      require (receiver 0 "Thread.Mutex.DarwinImpl") "lock pointer argument"
      require (if fn == .osTryLock then result == some .bool else unit) "result"
    | .futureAsync =>
      -- `Io.async(io, function, args)`: `function` is comptime (`comptime_fn`).
      count 2
      require (argTy 0 == some .io) "Io argument"
      require (match result with | some (.future _) => true | _ => false) "Io.Future result"
    | .futureAwait | .futureCancel =>
      count 2
      let futureResult := match argTy 0 with
        | some (.ptr "one" false c) => match f.types[c]? with
          | some (.future r) => some r
          | _ => none
        | _ => none
      require (futureResult.isSome && argTy 1 == some .io) "Future pointer/Io arguments"
      require (futureResult.any (compatibleType f f · ret)) "Future result"
    | .checkCancel =>
      count 1
      require (argTy 0 == some .io) "Io argument"
      let canceled := match result with
        | some (.errorUnion set _) => match f.types[set]? with
          | some (.errorSet (some names)) => names == #["Canceled"]
          | _ => false
        | _ => false
      require (errorUnit && canceled) "error{Canceled}!void result"

/-- The read of an atomic op with this order stays unordered with later accesses (no acquire). -/
private def readUnordered : AtomicOrder → Bool
  | .acquire | .acqRel | .seqCst => false
  | _ => true

/-- The write of an atomic op with this order stays unordered with earlier accesses (no
release). -/
private def writeUnordered : AtomicOrder → Bool
  | .release | .acqRel | .seqCst => false
  | _ => true

/-- The address of a pointer operand, as a key: a field or element pointer (`fieldPtr`,
`elemPtr`) of an address is that address and the field or index, so two computations of the
same field (`self.n` in two inlined `atomic.Value` calls) have the same key. -/
partial def ptrKey (defs : Std.HashMap InstId Op) (v : Val) (fuel : Nat := 64) : String :=
  match fuel, v with
  | n + 1, .inst id =>
    match defs.get? id with
    | some (.fieldPtr b i) => s!"{ptrKey defs b n}.{i}"
    | some (.elemPtr b i) => s!"{ptrKey defs b n}[{ptrKey defs i n}]"
    | _ => reprStr v
  | _, _ => reprStr v

/-- An RMW order that orders every earlier read before every later write in program order (C11:
an acquire-release or sequentially consistent RMW, both an acquire and a release). A load (only an
acquire, even `seq_cst`) or a store (only a release) does not. -/
private def fullOrder : AtomicOrder → Bool
  | .acqRel | .seqCst => true
  | _ => false

/-- The load-buffering shape (audit #4, premise ORD-02) on a straight-line path: a relaxed atomic
read (a load, an RMW, a `cmpxchg` without acquire), then an atomic store, RMW or `cmpxchg`
without release to another address (`ptrKey`), with no acquire-release or sequentially consistent
RMW (`fullOrder`), call or branch between.
A `block` that its own `br` leaves at its end (an inlined call) is straight-line code. C11
(unlike RC11) and Arm allow the read to see a write that comes after the write in another thread; the model has no
promises, so it never produces that outcome. `loads` are the addresses of the relaxed reads since
the last reset; the result is the write instruction of a shape, or the reads at the end of
`insts` (`target`: the enclosing block). -/
partial def loadBufferingScan (key : Val → String) (insts : Array Inst) (loads : Array String)
    (target : Option InstId) : Except InstId (Array String) := do
  let mut loads := loads
  for i in insts do
    match i.op with
    | .block b => loads ← loadBufferingScan key b loads (some i.id)
    | .atomicLoad p o => if readUnordered o then loads := loads.push (key p)
    | .atomicStore p _ o => if writeUnordered o && loads.any (· != key p) then throw i.id
    | .atomicRmw _ o p _ =>
      if writeUnordered o && loads.any (· != key p) then throw i.id
      if fullOrder o then loads := #[]
      else if readUnordered o then loads := loads.push (key p)
    | .cmpxchg _ p _ _ s f =>
      if writeUnordered s && loads.any (· != key p) then throw i.id
      -- the failure path is a read with order `f` alone: it orders no earlier read
      if readUnordered s || readUnordered f then loads := loads.push (key p)
    | .br t _ => if some t != target then loads := #[]
    | .loop b =>
      let _ ← loadBufferingScan key b #[] none; loads := #[]
    | .condBr _ t e =>
      let _ ← loadBufferingScan key t #[] none; let _ ← loadBufferingScan key e #[] none
      loads := #[]
    | .switchBr _ cs e | .loopSwitchBr _ cs e =>
      for c in cs do let _ ← loadBufferingScan key c.body #[] none
      let _ ← loadBufferingScan key e #[] none; loads := #[]
    | .«try» _ e | .tryPtr _ e => let _ ← loadBufferingScan key e #[] none; loads := #[]
    | .call .. | .«repeat» _ | .switchDispatch .. => loads := #[]
    | _ => pure ()
  return loads

/-- The write instruction of a load-buffering shape in `f` (`loadBufferingScan`). -/
def loadBufferingShape? (f : Func) : Option InstId :=
  let defs : Std.HashMap InstId Op := f.allInsts.foldl (fun d i => d.insert i.id i.op) {}
  match loadBufferingScan (ptrKey defs) f.body #[] none with
  | .error id => some id
  | .ok _ => none

/-- Reject the load-buffering shape (`loadBufferingShape?`) unless the user assumes that the
compiled code shows no load buffering (`--assume-no-lb`, premise ORD-02). The check is narrow
(straight-line code in one function); ORD-02 stays a premise of every theorem with atomics. -/
def checkLoadBuffering (funcs : Array Func) : Except String Unit := do
  for f in funcs do
    if let some id := loadBufferingShape? f then
      throw s!"{f.name}: inst {id}: a relaxed atomic read followed by a relaxed atomic write to \
        another location (load buffering) is outside the model, which has no promises; pass \
        --assume-no-lb to assume the compiled code shows no load buffering (premise ORD-02)"

/-- Reject an asm block with an instruction whose CPU feature (`Air2Lean/AsmFeatures.lean`) the
profile does not list: the encoding then runs as another instruction (`lzcnt` as `bsr`) or
faults (#UD), so no model of the instruction holds on a CPU that matches the profile. Every asm
op is checked, whether the allowlist or a device contract accepts it: a contract states what an
instruction does, not that the CPU has it. An instruction that is not in the table is rejected
(fail closed). `admitted` are the features of `--assume-asm-cpu-features` (premise ASM-09): the
running CPU has them although the profile does not list them. -/
def checkAsmCpuFeatures (funcs : Array Func) (profile : BuildProfile)
    (admitted : List String := []) : Except String Unit := do
  for f in funcs do
    for i in f.allInsts do
      let .asm source .. := i.op | continue
      let arch := asmTargetArch f.dialect.arch
      let instrs ← (asmTemplateInstrs arch source).mapError fun e =>
        s!"{f.name}: inst {i.id}: asm {source.quote}: {e}, so the CPU features it needs are \
          unknown; only instructions of that table are translated (premise ASM-09)"
      for (mnemonic, features) in instrs do
        let missing := features.filter fun feature =>
          !profile.features.contains feature && !admitted.contains feature
        unless missing.isEmpty do
          let names := ",".intercalate missing
          throw s!"{f.name}: inst {i.id}: asm {source.quote}: instruction '{mnemonic}' needs \
            the CPU feature(s) [{names}] (Air2Lean/AsmFeatures.lean), which the profile's CPU \
            '{profile.cpu}' on target '{arch}' does not list (features \
            {profile.features.toList}): on a CPU without them the encoding runs as another \
            instruction or faults (#UD). Export for a CPU with the feature (-mcpu), or pass \
            --assume-asm-cpu-features {names} to assume that the running CPU has it (premise \
            ASM-09)"

/-- The value of `--assume-asm-cpu-features`: a comma-separated, non-empty list of feature names
of the table (`asmKnownFeatures`), sorted and without duplicates as the header records it. A
name outside the table is rejected: it would admit nothing, and a misspelt one would hide that. -/
def parseAsmCpuFeatures (value : String) : Except String (List String) := do
  let names := value.splitOn ","
  if value.isEmpty || value.startsWith "-" || names.any (·.isEmpty) then
    throw s!"--assume-asm-cpu-features needs a comma-separated list of CPU features (one of \
      {asmKnownFeatures}), got '{value}'"
  for name in names do
    unless asmKnownFeatures.contains name do
      throw s!"--assume-asm-cpu-features: '{name}' is not a CPU feature of the asm feature \
        table (Air2Lean/AsmFeatures.lean: {asmKnownFeatures})"
  let sorted := names.toArray.qsort fun a b => decide (a < b)
  pure sorted.toList.eraseDups

/-- Explicit environment policy for translated thread assignment. The default retains
existing proofs under an availability assumption; fallible includes API failure. -/
inductive SpawnSemantics where
  | available
  | fallible
  deriving DecidableEq, Repr, Inhabited

/-- The fallible boundary accepts only the audited std versions and a constant
SpawnConfig requesting 1 MiB or the default 16 MiB and a null custom allocator. Other sizes, runtime configs
and allocator-specific semantics remain outside this model. -/
private def checkFallibleSpawnCall (f : Func) (kind : ThreadFn) (args : Array Val) : Except String Unit := do
  unless f.dialect.version.spawnConfigAudited do
    throw s!"{f.name}: fallible spawn requires an audited Zig version"
  if kind == .spawn then
    let some (Val.agg ty fields) := (args[0]? : Option Val)
      | throw s!"{f.name}: fallible Thread.spawn requires a constant SpawnConfig"
    let some (.struct "Thread.SpawnConfig" _ names) := f.types[ty]?
      | throw s!"{f.name}: fallible Thread.spawn requires Thread.SpawnConfig"
    unless names.size == 2 && names[0]!.1 == "stack_size" && names[1]!.1 == "allocator" do
      throw s!"{f.name}: fallible Thread.spawn has an unaudited SpawnConfig layout"
    unless fields.size == 2 do
      throw s!"{f.name}: fallible Thread.spawn has an incomplete SpawnConfig"
    let .int _ stack := fields[0]!
      | throw s!"{f.name}: fallible Thread.spawn requires a constant stack_size"
    unless stack == 1048576 || stack == 16777216 do
      throw s!"{f.name}: fallible Thread.spawn supports only audited 1 MiB or default 16 MiB stack_size requests"
    let .optNull _ := fields[1]!
      | throw s!"{f.name}: fallible Thread.spawn custom allocators are outside the model"
  else
    unless f.dialect.version.ioGroup do
      throw s!"{f.name}: fallible Io.Group requires Zig \
        {" or ".intercalate ((ZigVersion.all.filter (·.ioGroup)).reverse.map toString)}"

/-- The first unsupported configuration of every spawn call under the fallible policy. -/
def fallibleSpawnIssues (funcs : Array Func) : Array ProgramIssue := Id.run do
  let mut issues := #[]
  for f in funcs do
    for i in f.allInsts do
      if let .call (.func name _ _) args := i.op then
        if let some kind := threadFn? name f.ioModel then
          if kind.spawnArgs?.isSome then
            if let .error message := checkFallibleSpawnCall f kind args then
              issues := issues.push { kind := .fallibleSpawn, function := f.name, instruction := i.id, message }
  return issues

def checkFallibleSpawnCalls (funcs : Array Func) : Except String Unit :=
  match (fallibleSpawnIssues funcs)[0]? with
  | some issue => throw issue.message
  | none => pure ()

/-- The names of the functions that a direct call in `f` names (translated functions and std
models alike). -/
private def Func.callNames (f : Func) : Array String := f.allInsts.filterMap fun i => match i.op with
  | .call (.func name ..) _ => some name
  | _ => none

/-- The task functions (`comptime_fn` targets) of the calls in `funcs` to a std model in
`kinds`. -/
private def taskTargetsOf (funcs : Array Func) (kinds : List ThreadFn) : List String :=
  funcs.toList.flatMap fun f => (f.allInsts.filterMap fun i => match i.op with
    | .call (.func name _ (some sf)) _ =>
      if (threadFn? name f.ioModel).any kinds.contains then some sf else none
    | _ => none).toList

/-- The functions of `funcs` that the functions `roots` reach (the roots included): through
calls (`Func.callees`), and with `viaAsync` also through the tasks of their `Io.async` calls,
which the `fallible` policy may run on the caller's thread (`Zig.asyncEagerC`). -/
private def reachableFuncs (funcs : Array Func) (roots : List String) (viaAsync : Bool := false) :
    Array Func := Id.run do
  let refs := fnRefs funcs
  let byName := funcs.foldl (fun m f => m.insert f.name f) ({} : Std.HashMap String Func)
  let mut todo := roots
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if seen.contains name then continue
    seen := seen.insert name
    let some f := byName[name]? | continue
    out := out.push f
    let tasks := if viaAsync then taskTargetsOf #[f] [.futureAsync] else []
    todo := (f.callees refs).toList ++ tasks ++ todo
  return out

/-- `docs/futures.md` §Cancelation. The qualified future subset observes a `Future.cancel`
request only at `Io.checkCancel`: `Future.cancel` does not interrupt a task blocked at another
cancelation point (unlike `Io.Group.cancel`, `docs/std-models.md` §Cancelation), and a nested
`Future.await` is no cancelation point of the model. A program that cancels a future therefore
must not reach another cancelation point from an `Io.async` task: a cancelable futex wait (also
inside `Io.Mutex.lock`, `Io.Condition.wait`, ...), `Io.Group.await` or a nested `Future.await`.
Programs without `Future.cancel` never request a future cancelation.

`Io.Group.cancel` requests share `Mem.cancels` with `Future.cancel`, but std's `Future.await`
by a task with a request hands that request to the awaited future (`await` in
`Io/Threaded.zig`: its cancelable wait fails, the future is canceled, and the request returns
to the awaiter only if the future did not acknowledge it). The model's `Zig.awaitC` is a plain
join, so in a program with `Io.Group.cancel` no `Io.Group` task (nor a task it may run inline)
may await a future. -/
def checkFutureCancelation (funcs : Array Func) : Except String Unit := do
  let has (fn : ThreadFn) := funcs.any fun f => f.callNames.any (threadFn? · f.ioModel == some fn)
  if has .futureCancel then
    for f in reachableFuncs funcs ((futureTargets funcs).toList.map (·.1)) do
      for callee in f.callNames do
        if let some fn := threadFn? callee f.ioModel then
          if fn == .futexWait || fn == .groupAwait || fn == .futureAwait then
            throw s!"{f.name}: '{callee}' is a cancelation point that the model does not deliver \
              a Future.cancel request to; in a program with Future.cancel, Io.async tasks may only \
              observe cancelation through Io.checkCancel (docs/futures.md)"
  if has .groupCancel then
    let groupTasks := taskTargetsOf funcs [.groupAsync, .groupConcurrent]
    for f in reachableFuncs funcs groupTasks (viaAsync := true) do
      for callee in f.callNames do
        if threadFn? callee f.ioModel == some .futureAwait then
          throw s!"{f.name}: '{callee}' in an Io.Group task of a program with Io.Group.cancel: \
            std's await hands the task's cancelation request to the awaited future, which the \
            model does not (docs/futures.md)"

/-- `docs/generated-code.md` §Thread-local storage. `std.Io.Threaded` runs `Io.Group` and
`Io.async` tasks on a pool of worker threads, each of which runs task after task (`worker` in
`Io/Threaded.zig`), and a fallback runs a task on its caller's thread. A task's `threadlocal`
instances are those of whichever thread runs it, holding what earlier tasks left there; the
model gives each task fresh instances (`Zig.ConcM.tlsThread`). So no function that an `Io` task
reaches may use `threadlocal` storage (`runtime_nav_ptr`). `Thread.spawn` threads are new OS
threads and keep their per-thread instances. -/
def checkIoTaskThreadlocals (funcs : Array Func) : Except String Unit := do
  let tasks := taskTargetsOf funcs [.groupAsync, .groupConcurrent, .futureAsync]
  for f in reachableFuncs funcs tasks do
    if f.allInsts.any (fun i => match i.op with | .runtimeNavPtr _ => true | _ => false) then
      throw s!"{f.name}: an Io.Group or Io.async task uses `threadlocal` storage; std.Io runs \
        tasks on pooled worker threads whose instances outlive each task, which the model's \
        per-task instances do not cover (docs/generated-code.md)"

/-- Preserve reference traversal order within each exact function-type bucket. -/
private def referenceTargets (refs : Array (String × String)) : Std.HashMap String (Array String) := Id.run do
  let mut targetLists : Std.HashMap String (List String) := {}
  for (typ, callee) in refs do
    targetLists := targetLists.insert typ (callee :: targetLists.getD typ [])
  return targetLists.fold (fun buckets typ names => buckets.insert typ names.reverse.toArray)
    ({} : Std.HashMap String (Array String))

/-- Shared CLI/project policy spelling. The policy selects a supported model, not
an assertion that the host can create a thread. -/
def parseSpawnPolicy (value : String) : Except String SpawnSemantics :=
  match value with
  | "available" => .ok .available
  | "fallible" => .ok .fallible
  | _ => .error "invalid --spawn-policy (expected available or fallible)"

/-- `i` with every direct callee renamed by `rename` (nested bodies included). -/
private partial def renameCallees (rename : String → String) (i : Inst) : Inst :=
  let body := Array.map (renameCallees rename)
  let cases := Array.map fun (c : SwitchCase) => { c with body := body c.body }
  { i with op := match i.op with
    | .call (.func name noreturn spawnFn) args => .call (.func (rename name) noreturn spawnFn) args
    | .block b => .block (body b)
    | .loop b => .loop (body b)
    | .condBr c t e => .condBr c (body t) (body e)
    | .switchBr v cs e => .switchBr v (cases cs) (body e)
    | .loopSwitchBr v cs e => .loopSwitchBr v (cases cs) (body e)
    | .«try» v e => .«try» v (body e)
    | .tryPtr p e => .tryPtr p (body e)
    | op => op }

/-- The rejection of an extern call that `resolveExterns` cannot bind. -/
def externUnbound (caller : String) (e : ExternDecl) (why : String) : String :=
  s!"{caller}: CALLEE_EXTERN_UNBOUND: extern function '{e.name}'\
    {(e.library.map (s!" (library '{·}')")).getD ""} {why} (docs/air-json.md §Extern calls)"

/-- The first position at which the extern declaration `e` of `f` and the signature of its
definition differ (`compatibleType`: exact modeled type and layout, no casts), if any. -/
def externSignatureMismatch (f : Func) (e : ExternDecl) (definition : Func) : Option String :=
  if e.params.size != definition.params.size then some "parameter count"
  else if !compatibleType f definition e.ret definition.ret then some "result type"
  else (e.params.zip definition.params).zipIdx.findSome? fun ((x, y), k) =>
    if compatibleType f definition x y then none else some s!"parameter {k} type"

/-- A bound extern call (`ext`, in `caller`) converts a function pointer from the function type
`src` to `dst`, both C function types (`abiPtrConv`), at `position`. -/
private structure FnConversion where
  src : String
  dst : String
  caller : String
  ext : ExternDecl
  position : String

/-- The function-pointer conversions of the call of `ext` in `f` bound to `definition`, whose
values `externAbiCall` converts. -/
private def externFnConversions (f : Func) (ext : ExternDecl) (definition : Func) :
    Array FnConversion :=
  let conversion (position : String) : Option (String × String) → Option FnConversion :=
    Option.map fun (src, dst) => { src, dst, caller := f.name, ext, position }
  (conversion "its result" (abiFnTys? definition f definition.ret ext.ret)).toArray ++
    (ext.params.zip definition.params).zipIdx.filterMap fun ((x, y), k) =>
      conversion s!"its parameter {k}" (abiFnTys? f definition x y)

/-- The function types to which the conversions in `convs` take a pointer of the function type
`src`, each with the first conversion of a shortest path. -/
private def convertedFnTys (convs : Array FnConversion) (src : String) :
    Array (String × FnConversion) := Id.run do
  let mut out : Array (String × FnConversion) := #[]
  -- Each round but the last one adds the target type of a conversion.
  for _ in [:convs.size] do
    let next := convs.filterMap fun c =>
      if c.dst == src || out.any (·.1 == c.dst) then none
      else if c.src == src then some (c.dst, c)
      else (out.find? (·.1 == c.src)).map fun (_, first) => (c.dst, first)
    if next.isEmpty then return out
    for (t, c) in next do
      unless out.any (·.1 == t) do out := out.push (t, c)
  return out

/-- The C-ABI conversions of the call `i` of `f` with `args`, through a pointer to the function
type `via`, where the pointer is `target`'s address: each argument from the call's type to
`target`'s, the result from `target`'s type to the call's, by the rules of a bound extern call
(`abiValueConv`). Also the function pointers among them: their function types before and after,
and the position. -/
private def callbackAbiCall (f target : Func) (via : String) (i : Inst) (args : Array Val)
    (index : OperandTypes) : Except String (AbiCall × Array (String × String × String)) := do
  unless args.size == target.params.size do
    throw "parameter count, which the C-ABI conversion does not change"
  let ret ← abiValueConv "result type" target f target.ret i.ty
  let typed ← (args.zip target.params).zipIdx.mapM fun ((a, y), k) =>
    match index.valTy? a with
    | some x => pure (x, y, k)
    | none => throw s!"parameter {k} type: the argument has no type in the export"
  let params ← typed.mapM fun (x, y, k) => abiValueConv s!"parameter {k} type" f target x y
  let nested := (abiFnTys? target f target.ret i.ty).toArray.map ("result", ·) ++
    typed.filterMap fun (x, y, k) => (abiFnTys? f target x y).map (s!"parameter {k}", ·)
  pure ({ callee := target.name, via := some via, params, ret }, nested.map fun (p, s, t) => (s, t, p))

/-- **Calls through a converted function pointer.** The bound extern calls convert pointers between
the function types of `convs`. Such a value stays the address of the program's function, whose own
type is another one than the call's, so each indirect call of a type that a pointer to `g` is
converted to gets an arm for `g` (`fnRefs`) with the C-ABI conversions of that call
(`callbackAbiCall`, recorded in `Func.abiCalls` with `via`): the arguments from the call's type to
`g`'s, the result back. They go directly between the call's type and `g`'s, whatever types the
pointer had in between: natively it is one call of `g`. A conversion of a function pointer among
those values is one more element of `convs`, up to a fixpoint.

A call whose values the rules do not cover, or of a function without AIR, rejects the extern call
that converted the pointer first. A pointer that got the type in another way (`@ptrCast`, or a load
through a pointer to a struct or a function pointer whose pointee type a bound call converted)
selects one of these arms or stays `.illegal`, as before. -/
private def convertCallbacks (funcs : Array Func) (convs : Array FnConversion) :
    Array Func × Array (String × String) := Id.run do
  if convs.isEmpty then return (funcs, #[])
  let byName := funcs.foldl (fun m f => m.insert f.name f) ({} : Std.HashMap String Func)
  let taken := fnRefs funcs
  -- Every indirect call, by its function type.
  let mut sites : Std.HashMap String (Array (Nat × Func × OperandTypes × Inst × Array Val)) := {}
  for (f, n) in funcs.zipIdx do
    let index := f.operandTypes
    for i in index.insts do
      let .call callee args := i.op | continue
      let some tn := index.calleeFnTy? f callee | continue
      sites := sites.insert tn ((sites.getD tn #[]).push (n, f, index, i, args))
  let mut convs := convs
  -- The converted calls, by the position of their function.
  let mut calls : Std.HashMap Nat (Array AbiCall) := {}
  let mut unbound : Array (String × String) := #[]
  let mut done : Std.HashSet (String × String) := {}
  -- Each round but the last one adds a pair of an indirect call's type and an address-taken function.
  for _ in [:sites.size * taken.size + 1] do
    let pairs := taken.flatMap fun (tn, g) => (convertedFnTys convs tn).filterMap fun (via, first) =>
      if sites.contains via && !done.contains (via, g) then some (tn, via, g, first) else none
    if pairs.isEmpty then break
    for (tn, via, g, first) in pairs do
      if done.contains (via, g) then continue
      done := done.insert (via, g)
      for (n, f, index, i, args) in sites.getD via #[] do
        let converted : Except String (AbiCall × Array (String × String × String)) := do
          let some target := byName[g]? | throw s!"'{g}' has no AIR in the set"
          if modelledStdFn g target.allocatorModel target.ioModel then
            throw s!"'{g}' is a modelled std function, whose model takes no converted value"
          let (call, nested) ← (callbackAbiCall f target via i args index).mapError
            (s!"it differs from '{g}' in its {·}")
          if let some other := AbiCall.of? (calls.getD n #[]) g (some via) then
            unless other == call do throw "two calls of that type pass differently typed values"
          pure (call, nested)
        match converted with
        | .ok (call, nested) =>
          let known := calls.getD n #[]
          if (AbiCall.of? known g (some via)).isNone then calls := calls.insert n (known.push call)
          convs := convs ++ nested.map fun (src, dst, position) =>
            { first with src, dst, position := s!"the {position} of '{g}' (called as '{via}')" }
        | .error why =>
          unbound := unbound.push (first.caller, externUnbound first.caller first.ext
            s!"converts the function pointer of {first.position} from '{tn}' to '{via}', and \
              the call of that type in '{f.name}' (inst {i.id}) can reach '{g}': {why} \
              (docs/c-frontend.md §libc boundary)")
  let out := funcs.zipIdx.map fun (f, n) => match calls[n]? with
    | some more => { f with abiCalls := f.abiCalls ++ more }
    | none => f
  return (out, unbound)

/-- Bind each extern call (`externCallee`, `docs/air-json.md` §Extern calls) at its linker
symbol, never at a Zig declaration name:
(a) to a registry model whose `symbol` is the extern callee and whose `extern.library` is the
    declared library, if the program does not define the symbol; the call stays an extern
    callee, which the model implements;
(b) else to the one function of the program that defines the symbol, with the declared
    calling convention; the call becomes a direct call of that function, which `checkProgram`
    then checks like any direct call. A signature that differs from the declared one
    (`externSignatureMismatch`) binds only through the C-ABI conversion of each differing
    value (`externAbiCall`, recorded in `Func.abiCalls`), and only for a direct call: a
    function pointer to the symbol would pass the values unconverted, and so would a direct
    call of the definition by its own name or through another declaration in the same function.
    A function pointer among the converted values also converts the calls through it
    (`convertCallbacks`).
The definitions of a symbol are the `export` of each function's own file (an `export fn`) and
the records of the compilation's export table (`table`, `docs/air-json.md` §Export table: the
`@export` symbols too, and those of functions without AIR in the set). (b) needs exactly one,
a function with AIR in the set; a weak one binds only with `assumeWeak`
(`--assume-weak-exports`, premise EXT-07: the image links no other definition of the symbol).
A variadic extern is outside the subset. The result is the rewritten functions and one
rejection per (caller, symbol) that neither binds; callers that need all-or-nothing use
`resolveExterns`. -/
def resolveExternsCollect (funcs : Array Func) (models : Array ModelBinding := #[])
    (table : Array ExportRecord := #[]) (assumeWeak : Bool := false) :
    Except String (Array Func × Array (String × String)) := do
  -- Every definition of each symbol; more than one is ambiguous only for a call that needs it.
  -- A table record that repeats a function's own `export` is that definition, not a second one.
  let mut exports : Std.HashMap String (Array ExportRecord) := {}
  let mut defined : Std.HashMap String Func := {}
  for f in funcs do
    if (externSymbol? f.name).isSome then
      throw s!"{f.name}: a function name cannot have the extern callee form 'extern:<symbol>'"
    defined := defined.insert f.name f
    if let some e := f.exportDecl then
      exports := exports.insert e.name ((exports.getD e.name #[]).push
        { name := e.name, weak := false, function := some (f.name, e.cc) })
  for r in table do
    let known := exports.getD r.name #[]
    unless r.function.isSome && known.contains r do exports := exports.insert r.name (known.push r)
  let definedBy (r : ExportRecord) : String := match r.function with
    | some (name, _) => s!"'{name}'"
    | none => "a symbol that is not a function of the compilation"
  let mut unbound : Array (String × String) := #[]
  let mut out : Array Func := #[]
  let mut fnConversions : Array FnConversion := #[]
  for f in funcs do
    -- E02: the address of an `extern fn` (`externCodeGlobal`) binds like a call, by symbol. The
    -- AIR global records no library, so a declared `externs` entry, if any, gives it.
    let codeRefs := f.globals.filterMap fun g => match g.init with
      | some (.func callee ..) => (externSymbol? callee).map (callee, ·)
      | _ => none
    -- Without an `externs` table or an extern address a function has no extern callee
    -- (`checkProgram` rejects one).
    if f.externs.isEmpty && codeRefs.isEmpty then
      out := out.push f
      continue
    -- Each extern callee once: its direct calls (each checked against the declaration), then
    -- the addresses taken (`codeRefs`), which have a declaration only if a call has one.
    let mut callees : Array (String × String × Option String) := #[]
    -- Every direct callee name (`.func`), for the C-ABI conversion's check below.
    let mut directNames : Std.HashSet String := {}
    for i in f.allInsts do
      let .call (.func callee ..) args := i.op | continue
      directNames := directNames.insert callee
      let some symbol := externSymbol? callee | continue
      let some e := f.externs.find? (·.name == symbol)
        | throw s!"{f.name}: inst {i.id}: extern callee '{symbol}' has no 'externs' entry"
      -- The declaration must describe each call (a variadic one is rejected below).
      unless e.varargs || (args.size == e.params.size && i.ty == e.ret) do
        throw s!"{f.name}: inst {i.id}: the call of extern '{symbol}' does not match its 'externs' entry"
      unless callees.any (·.1 == callee) do callees := callees.push (callee, symbol, none)
    for (callee, symbol) in codeRefs do
      unless callees.any (·.1 == callee) do
        callees := callees.push (callee, symbol, some "(its address is taken) ")
    let mut renames : Std.HashMap String String := {}
    -- The bindings through a C-ABI conversion: (extern callee, declaration, conversions).
    let mut converted : Array (String × ExternDecl × AbiCall) := #[]
    for (callee, symbol, note) in callees do
      -- The AIR global of an address records no library or convention: only a declared
      -- `externs` entry fixes them.
      let declared := f.externs.find? (·.name == symbol)
      let e : ExternDecl := declared.getD
        { name := symbol, library := none, cc := "", params := #[], ret := 0, varargs := false }
      let reject (why : String) := unbound.push (f.name, externUnbound f.name e (note.getD "" ++ why))
      let definitions := exports.getD symbol #[]
      let names := ", ".intercalate (definitions.map definedBy).toList
      if e.varargs then
        unbound := reject "is variadic, which is outside the subset"
      else if definitions.size > 1 then
        unbound := reject s!"has several definitions ({names}) (CALLEE_AMBIGUOUS)"
      else if (anyStdModel? callee).any (match ·.kind with | .os _ => true | _ => false) then
        -- (c) a libc OS primitive with a built-in model (`OsFn`, e.g. `extern:sched_yield`):
        -- the call stays an extern callee, which the model implements. It must be libc's
        -- symbol, called directly, and not defined by the program.
        if let some target := definitions[0]? then
          unbound := reject s!"is both defined by {definedBy target} and a built-in OS primitive (CALLEE_AMBIGUOUS)"
        else if note.isSome then
          unbound := reject "is a built-in OS primitive, whose address is outside the model"
        else unless e.library == some "c" do
          unbound := reject "is a built-in OS primitive of libc but is declared without library 'c'"
      else if let some m := models.find? (·.symbol == callee) then
        let some binding := m.externBinding
          | throw s!"{f.name}: model '{m.symbol}' has no extern binding"
        -- The linker would resolve the symbol to the program's own definition, not the model's.
        if let some target := definitions[0]? then
          unbound := reject s!"is both defined by {definedBy target} and bound to registry model '{callee}' (CALLEE_AMBIGUOUS)"
        else unless declared.isNone || binding.library == e.library do
          unbound := reject s!"is declared with another library than its registry model's ({binding.library.getD "none"})"
      else if let some target := definitions[0]? then
        match target.function with
        | none =>
          unbound := reject "is defined by the compilation, but not as a function (an exported \
            variable, or an `@export` of an extern declaration)"
        | some (name, cc) =>
          let some definition := defined[name]?
            | unbound := reject s!"is defined by '{name}', which has no AIR in the set (export it \
                with the program)"
              continue
          if target.weak && !assumeWeak then
            unbound := reject s!"has only the weak definition '{name}' (`@export` with `.linkage = \
              .weak`), which another definition in the linked image would replace; \
              --assume-weak-exports states that the image links none (premise EXT-07)"
          else if declared.isSome && cc != e.cc then
            unbound := reject (s!"is declared with calling convention '{e.cc}', but its \
              definition '{name}' has '{cc}'")
          else if let some position := declared.bind (externSignatureMismatch f · definition) then
            -- A declaration that agrees with the definition only at the C ABI (translate-c's
            -- `[*c]const u8` for Zig libc's `[*:0]const c_char`) binds through the C-ABI
            -- conversion of each differing value, at a direct call only.
            if note.isSome || codeRefs.any (·.1 == callee) then
              unbound := reject s!"differs from its definition '{name}' in its {position}, and \
                its address is taken: a call through the pointer converts no value \
                (docs/c-frontend.md §libc boundary)"
            else if modelledStdFn name f.allocatorModel f.ioModel then
              -- A modelled callee is lowered to its model (`FCtx.lowerCall`), which takes the
              -- values as they are: the conversion would not be applied.
              unbound := reject s!"differs from its definition '{name}' in its {position}, \
                which is a modelled std function: its model takes no converted value"
            else match externAbiCall f e definition with
              | .error why =>
                unbound := reject s!"differs from its definition '{name}' in its {why} \
                  (docs/c-frontend.md §libc boundary)"
              | .ok call =>
                renames := renames.insert callee name
                converted := converted.push (callee, e, call)
          else renames := renames.insert callee name
      else
        unbound := reject s!"has no definition in the program (an `export fn {symbol}` in the AIR set, or an \
          `@export` record of the export table) and no registry model '{callee}' \
          (--model-registry, docs/external-models.md)"
    -- After renaming, a call of a converted definition must be one of the converted
    -- declaration's: not a direct call of the definition by its own name, and not a call
    -- through another declaration bound to it.
    let mut abiCalls : Array AbiCall := #[]
    for (callee, e, call) in converted do
      let shared := renames.fold (init := false) fun acc c n => acc || (c != callee && n == call.callee)
      if directNames.contains call.callee || shared then
        renames := renames.erase callee
        unbound := unbound.push (f.name, externUnbound f.name e s!"is bound through a C-ABI \
          conversion to '{call.callee}', which this function also calls without it \
          (CALLEE_AMBIGUOUS)")
      else
        abiCalls := abiCalls.push call
        if let some definition := defined[call.callee]? then
          fnConversions := fnConversions ++ externFnConversions f e definition
    let rename (n : String) := renames.getD n n
    out := out.push (if renames.isEmpty then f
      else { f with abiCalls := f.abiCalls ++ abiCalls, body := f.body.map (renameCallees rename),
                    globals := f.globals.map fun g => match g.init with
                      | some (.func callee noreturn spawnFn) =>
                        { g with name := g.name.map rename,
                                 init := some (.func (rename callee) noreturn spawnFn) }
                      | _ => g })
  let (converted, callbacks) := convertCallbacks out fnConversions
  return (converted, unbound ++ callbacks)

/-- `resolveExternsCollect`, rejecting the program at the first unbound extern call. -/
def resolveExterns (funcs : Array Func) (models : Array ModelBinding := #[])
    (table : Array ExportRecord := #[]) (assumeWeak : Bool := false) :
    Except String (Array Func) := do
  let (resolved, unbound) ← resolveExternsCollect funcs models table assumeWeak
  if let some (_, message) := unbound[0]? then throw message
  return resolved

/-- Shared CLI spelling of `--allocator-model` (`AllocatorModel`, `docs/allocator-model.md`). -/
def parseAllocatorModel (value : String) : Except String AllocatorModel :=
  match value with
  | "std" => .ok .std
  | "translated" => .ok .translated
  | _ => .error "invalid --allocator-model (expected std or translated)"

/-- The mode without `--allocator-model`. -/
def AllocatorModel.default : AllocatorModel := .translated

/-- The spelling that `parseAllocatorModel` reads. -/
def AllocatorModel.name : AllocatorModel → String
  | .std => "std"
  | .translated => "translated"

/-- `--allocator-model=V` is the same flag as `--allocator-model V`, and `--io-model=V` the
same as `--io-model V`. -/
def splitModelFlags (args : List String) : List String :=
  args.flatMap fun a =>
    if a.startsWith "--allocator-model=" then
      ["--allocator-model", (a.drop "--allocator-model=".length).toString]
    else if a.startsWith "--io-model=" then
      ["--io-model", (a.drop "--io-model=".length).toString]
    else [a]

/-- Shared CLI spelling of `--io-model` (`IoModel`, `docs/interfaces.md` §`std.Io`). -/
def parseIoModel (value : String) : Except String IoModel :=
  match value with
  | "std" => .ok .std
  | "translated" => .ok .translated
  | _ => .error "invalid --io-model (expected std or translated)"

/-- The number of globals of the program and the sum of their sizes and alignments, from the
exported layouts (a named global once; every unnamed constant, an upper bound on the blocks that
emission shares). -/
def globalsExtent (funcs : Array Func) : Nat × Nat := Id.run do
  let mut named : Std.HashSet String := {}
  let mut count := 0
  let mut total := 0
  for f in funcs do
    for g in f.globals do
      if let some n := g.name then
        if named.contains n then continue
        named := named.insert n
      let l := f.layouts[g.ty]?
      count := count + 1
      total := total + (l.bind (·.size)).getD 0 + (l.bind (·.align)).getD 1
  return (count, total)

/-- The bound on the globals (O-H): at most `2 ^ 20` globals of at most `2 ^ 40` bytes with their
alignments, so the program's globals fit in the address space (`Zig.Mem.GlobalsFit`, with room
for the tag and error name blocks that emission adds) and every global ends below `2 ^ 63` under
every placement (`Zig.Mem.ofGlobals_liveBounded`). -/
def globalsLimit : Nat × Nat := (2 ^ 20, 2 ^ 40)

/-- The checks that need every function. A function that uses memory reads a slice item from
memory, and a call to a pure function copies each `[]const T` argument from memory
(`Zig.readSlice`): `T` must be a type that the model encodes. Each callee is a translated
function or has a built-in std model (`stdModel?`, `Air2Lean/StdModels.lean`); a translated
function cannot reuse the qualified name of a built-in std model.

Every independent whole-program finding is returned, in the order the fail-fast
`checkProgram` meets them. Model-binding and structural failures stop collection: later
checks need them. -/
def programIssues (funcs : Array Func) (models : Array ModelBinding := #[])
    (profile : Option BuildProfile := none)
    (selectedCallees : Array String := #[]) : Array ProgramIssue := Id.run do
  let mut issues : Array ProgramIssue := #[]
  -- Every later lookup uses module-qualified keys: an ambiguous key stops collection.
  if let .error message := Identity.checkProgram (funcs.map (·.identities)) then
    return #[{ kind := .structure, message }]
  unless models.isEmpty do
    let some profile := profile
      | return #[{ kind := .model, message := "external model bindings require a checked program profile" }]
    if profile.isBigEndian then
      return #[{ kind := .model, message :=
        "external model bindings are outside the qualified big-endian model (`docs/profiles.md` §Byte order)" }]
    if let .error message := ModelRegistry.check models profile funcs then
      return #[{ kind := .model, message }]
  let (count, total) := globalsExtent funcs
  if count > globalsLimit.1 || total > globalsLimit.2 then
    return #[{ kind := .memory, message :=
      s!"GLOBALS_TOO_LARGE: {count} globals of {total} bytes with their alignments exceed the \
        address-space bound ({globalsLimit.1} globals, {globalsLimit.2} bytes; docs/address-placement.md)" }]
  let modelSymbols := models.foldl (fun symbols m => symbols.insert m.symbol) ({} : Std.HashSet String)
  let ioCut := ioCutFunctions funcs
  let ioUntraced := ioUncontractedSlotTys funcs
  let (indexes, shared) := sharedDefinitionIssues funcs
  issues := issues ++ shared
  if shared.any (·.kind == .structure) then return issues
  let targets := referenceTargets (fnRefs funcs)
  let mem := memoryFunctions funcs (models.map (·.symbol) ++ selectedCallees)
  let mut functionNames : Std.HashMap String Nat := {}
  for (f, fileIndex) in funcs.zipIdx do
    if let some model := stdModel? f.name f.allocatorModel f.ioModel then
      issues := issues.push { kind := .stdConflict, function := f.name, message :=
        s!"{f.name}: translated function conflicts with built-in std model '{model.symbol}' (narrow the example's `filter`, docs/std-models.md)" }
    functionNames := functionNames.insert f.name fileIndex
  let lookupFunction (name : String) : Option (Nat × Func) := do
    let index ← functionNames[name]?
    let target ← funcs[index]?
    pure (index, target)
  let mut signatures : SignaturePairs := {}
  for ((f, index), fileIndex) in (funcs.zip indexes).zipIdx do
    for i in index.insts do
      let issue (kind : ProgramIssueKind) (message : String) : ProgramIssue :=
        { kind, function := f.name, instruction := i.id, message }
      if let .call p args := i.op then if p.isIndirectCallee then
        match index.calleeFnTy? f p with
        | none => issues := issues.push (issue .indirectCallee s!"{f.name}: inst {i.id}: indirect callee is not a function pointer")
        | some tn =>
          if f.ioModel == .translated && (ioVTableSlot? f index.insts p).isNone then
            if let some (slot, _) := ioUntraced.find? (·.2 == tn) then
              issues := issues.push (issue .indirectCallee s!"{f.name}: inst {i.id}: no contract \
                for std.Io.{slot}: the indirect callee has the function type of this slot of \
                Io.VTable and is not read from a slot that has a contract (docs/interfaces.md §std.Io)")
          for callee in targets.getD tn #[] do
            match lookupFunction callee with
            -- E02: a registry model at a code address; `ModelRegistry.check` validated this
            -- call site's signature against the binding. A function of an `Io.VTable` literal
            -- in a slot without a contract has no AIR file by design (`ioCutFunctions`): the
            -- call's arm at its address throws `.illegal`.
            | none => unless modelSymbols.contains callee || ioCut.contains callee do
                issues := issues.push (issue .indirectTarget s!"{f.name}: inst {i.id}: indirect target '{callee}' has no AIR file")
            | some (targetIndex, target) =>
              match checkCallSignatureCached f target fileIndex targetIndex i args index signatures
                  (via := some tn) with
              | .ok cache => signatures := cache
              | .error message => issues := issues.push (issue .callSignature message)
      if let .call (.func callee noreturn _) _ := i.op then
        if noreturn && (osFn? callee f.allocatorModel).any (·.sync) then
          issues := issues.push (issue .progressHint s!"{f.name}: OS primitive '{callee}' cannot be noreturn")
      if let .call (.func callee false spawnFn) args := i.op then
        if let .error message := checkModelSignature f callee args i.ty index then
          issues := issues.push (issue .modelSignature message)
        if !modelledStdFn callee f.allocatorModel f.ioModel then
          if let some (targetIndex, target) := lookupFunction callee then
            match checkCallSignatureCached f target fileIndex targetIndex i args index signatures with
            | .ok cache => signatures := cache
            | .error message => issues := issues.push (issue .callSignature message)
        if let some kind := threadFn? callee f.ioModel then
          if let some k := kind.spawnArgs? then
            match spawnFn with
            | none => issues := issues.push (issue .spawnTarget s!"{f.name}: a call to '{callee}' has no comptime_fn spawn target")
            | some worker =>
              match lookupFunction worker with
              | none => issues := issues.push (issue .spawnWorker
                  s!"{f.name}: the spawned callee '{worker}' has no AIR file (add its name to the filter, docs/std-models.md)")
              | some (_, target) =>
                if let .error message := checkThreadSpawn f target
                    (if kind == .spawn then "Thread.spawn" else "Io.Group.async") k args index then
                  issues := issues.push (issue .threadSpawn message)
          if kind == .futureAsync then
            match spawnFn with
            | none => issues := issues.push (issue .spawnTarget s!"{f.name}: a call to '{callee}' has no comptime_fn task")
            | some worker =>
              match lookupFunction worker with
              | none => issues := issues.push (issue .spawnWorker
                  s!"{f.name}: the Io.async task '{worker}' has no AIR file (add its name to the filter, docs/futures.md)")
              | some (_, target) =>
                match f.types[i.ty]? with
                | some (.future r) =>
                  if let .error message := checkThreadSpawn f target "Io.async" 1 args index (some r) then
                    issues := issues.push (issue .threadSpawn message)
                | _ => issues := issues.push (issue .threadSpawn s!"{f.name}: Io.async has no Io.Future result")
        unless functionNames.contains callee || modelSymbols.contains callee || selectedCallees.contains callee do
          if (externSymbol? callee).isSome && modelledStdFn callee f.allocatorModel f.ioModel then
            pure ()  -- a libc OS primitive with a built-in model (`resolveExternsCollect` (c))
          else if let some symbol := externSymbol? callee then
            issues := issues.push (issue .callee s!"{f.name}: CALLEE_EXTERN_UNBOUND: extern function \
              '{symbol}' is bound to neither a definition nor a registry model (docs/air-json.md \
              §Extern calls)")
          else if let some reason := rejectedThreadFn? callee f.ioModel then
            issues := issues.push (issue .callee s!"{f.name}: the callee '{callee}' is outside the subset: {reason}")
          else if !modelledStdFn callee f.allocatorModel f.ioModel then
            issues := issues.push (issue .callee
              s!"{f.name}: the callee '{callee}' has no AIR file and no model (add its name to the example's `filter` file, docs/std-models.md)")
  issues := issues ++ undefValueIssues funcs
  issues := issues ++ undefArgIssues funcs fun name =>
    modelSymbols.contains name || selectedCallees.contains name
  -- Needs the whole program (before the memory items, as `checkProgram` always reported them): every task an `Io.async` reaches (`checkFutureCancelation`).
  if let .error message := checkFutureCancelation funcs then
    issues := issues.push { kind := .futureCancel, message }
  if let .error message := checkIoTaskThreadlocals funcs then
    issues := issues.push { kind := .ioTaskThreadlocal, message }
  -- A01: the `noalias` analysis does not see the regions of a memory-region asm (ASM-06), so
  -- a program with `noalias` parameters admits none (fail closed).
  if funcs.any (!·.noalias.isEmpty) then
    for f in funcs do
      if f.allInsts.any fun i => (i.op.asmAllowEntry? f.dialect.arch).any (!·.regions.isEmpty) then
        issues := issues.push { kind := .memory, function := f.name, message :=
          s!"{f.name}: an asm memory region (A01) in a program with `noalias` parameters is \
            outside the subset: the noalias analysis does not see the region accesses" }
    -- A concurrent function gets no `noalias` scope (the emitter's `Noalias.analyze` arm).
    let conc := concFunctions funcs (models.map (·.symbol))
    for f in funcs do
      if !f.noalias.isEmpty && conc.contains f.name then
        issues := issues.push { kind := .memory, function := f.name, message :=
          (Noalias.concurrentMsg f.name) }
  for (f, index) in funcs.zip indexes do
    if mem.contains f.name then
      let insts := index.insts
      let tyOf := index.valTy?
      let sliceItem (v : Val) : Option TyId := match (tyOf v).bind (f.types[·]?) with
        | some (.ptr "slice" _ c) => some c
        | _ => none
      for i in insts do
        let items := match i.op with
          | .sliceElemVal s _ => (sliceItem s).toArray
          | .call (.func callee _ spawnFn) args =>
            if let some k := (threadFn? callee f.ioModel).bind (·.taskArgs?) then
              if (spawnFn.map mem.contains).getD true then #[] else
              let fields : Array TyId := (((args[k]? : Option Val).bind tyOf).bind fun t =>
                match f.types[t]? with
                | some (.tuple fields) => some fields
                | _ => none).getD #[]
              fields.filterMap fun (t : TyId) => match f.types[t]? with
                | some (.ptr "slice" _ c) => some c | _ => none
            else if mem.contains callee then #[] else args.filterMap sliceItem
          | _ => #[]
        for c in items do
          if let .error message := checkMemTy f.name f.types f.layouts 0 c f.errorSetBits then
            issues := issues.push { kind := .memory, function := f.name, instruction := i.id, message }
  return issues

def checkProgram (funcs : Array Func) (models : Array ModelBinding := #[])
    (profile : Option BuildProfile := none)
    (selectedCallees : Array String := #[]) : Except String Unit :=
  match (programIssues funcs models profile selectedCallees)[0]? with
  | some issue => throw issue.message
  | none => pure ()

/-! Collection reuses validators without constructing partial IR. Failed units retain
their first error, but cannot suppress independent siblings. -/

def diagnosticStructure (f : Func) : Except String Unit :=
  checkFunctionStructure f f.operandTypes

private def checkDiagnostic (file : String) (f : Func) (code : Diagnostics.Code)
    (anchor : Diagnostics.Anchor := {}) : Diagnostics.Diagnostic :=
  {
    code
    phase := .check
    category := .validationFailure
    message := ""
    file := some file
    function := some f.name
    anchor
    prerequisites := #["normalized_function_structure"] }

private partial def collectInstChecks (file : String) (f : Func) (cx : CheckCtx)
    (body : Array Inst) (line : Nat) (log : Diagnostics.Log) : Nat × Diagnostics.Log := Id.run do
  let mut log := log
  let mut line := line
  for i in body do
    let anchor : Diagnostics.Anchor := {
      idSpace := .canonical
      instruction := some i.id
      nearestDbgLine := if line == 0 then none else some line }
    let typeCheck := checkTy f.name f.types f.layouts line i.ty
    log := log.record (checkDiagnostic file f .typeFailure { anchor with typeId := some i.ty }) typeCheck
    if typeCheck.toOption.isNone then
      log := log.add { (Diagnostics.skipped file (some f.name) .check "instruction_result_type") with anchor }
    else
      log := log.record (checkDiagnostic file f .instructionFailure anchor) (cx.checkBitPtrSource line i.ty i.op)
    -- L13: a volatile access has its own stable code; it supersedes the generic check.
    let volatileCheck := cx.checkVolatile line i.ty i.op
    log := log.record { (checkDiagnostic file f .volatileAccess anchor) with
      category := .unsupportedSemantics } volatileCheck
    -- L08: an exporter packed field pointer that the model's layout does not match.
    let packedCheck := cx.checkPackedLayout line i.ty i.op
    log := log.record { (checkDiagnostic file f .packedLayout anchor) with
      category := .unsupportedSemantics } packedCheck
    -- A padded-width `cmpxchg` or RMW `.Max`/`.Min` also has its own stable code.
    let paddedCheck := cx.checkPaddedAtomic line i.op
    log := log.record { (checkDiagnostic file f .paddedAtomic anchor) with
      category := .unsupportedSemantics } paddedCheck
    -- So has a 16-byte `cmpxchg` through aarch64's outline-atomics helper.
    let outlineCheck := cx.checkOutlineAtomic line i.op
    log := log.record { (checkDiagnostic file f .outlineAtomic anchor) with
      category := .unsupportedSemantics } outlineCheck
    -- And a 16-byte `seq_cst` load whose aarch64 lowering is not RCsc.
    let scCheck := cx.checkSeqCstLowering line i.op
    log := log.record { (checkDiagnostic file f .seqCstLowering anchor) with
      category := .unsupportedSemantics } scCheck
    match i.op with
    | .block b | .loop b =>
      let result := collectInstChecks file f cx b line log
      line := result.1; log := result.2
    | .condBr _ t e =>
      log := (collectInstChecks file f cx t line log).2
      log := (collectInstChecks file f cx e line log).2
    | .switchBr _ cases e | .loopSwitchBr _ cases e =>
      for c in cases do log := (collectInstChecks file f cx c.body line log).2
      log := (collectInstChecks file f cx e line log).2
    | .«try» _ b | .tryPtr _ b => log := (collectInstChecks file f cx b line log).2
    | .line n => line := n
    | _ =>
      if typeCheck.toOption.isSome && volatileCheck.toOption.isSome &&
          packedCheck.toOption.isSome && paddedCheck.toOption.isSome &&
          outlineCheck.toOption.isSome && scCheck.toOption.isSome then
        let opCheck := do
          cx.checkSentinelSlice line i; cx.checkExactDivisionCall line i; checkOp cx line i.ty i.op
        log := log.record (checkDiagnostic file f .instructionFailure anchor) opCheck
        -- L13: inline asm that passes A01's operand checks but is off the reviewed allowlist and
        -- not a declared device event has its own stable code.
        if opCheck.toOption.isSome then
          log := log.record { (checkDiagnostic file f .asmVolatileEffect anchor) with
            category := .unsupportedSemantics } (cx.checkAsmEffect line i.op)
  return (line, log)

structure FunctionChecks where
  index : OperandTypes
  structureValid : Bool
  log : Diagnostics.Log

/-- Return the actual structural result and index alongside collected diagnostics. -/
def collectFunctionChecksDetailed (file : String) (f : Func) (initial : Diagnostics.Log)
    (device : Option DeviceContract := none) : FunctionChecks := Id.run do
  let index := f.operandTypes
  let mut log := initial
  match checkFunctionStructure f index with
  | .error message =>
    log := log.add { (checkDiagnostic file f .structureFailure) with
      category := .malformedInput
      message
      firstErrorInUnit := true }
    return {
      index
      structureValid := false
      log := log.add (Diagnostics.skipped file (some f.name) .check "normalized_function_structure") }
  | .ok _ => pure ()
  for p in f.params ++ #[f.ret] do
    log := log.record (checkDiagnostic file f .typeFailure { idSpace := .canonical, typeId := some p })
      (checkTy f.name f.types f.layouts 0 p)
  for p in f.params do
    log := log.record (checkDiagnostic file f .typeFailure { idSpace := .canonical, typeId := some p })
      (checkBitPtrParam f p)
  for (t, id) in f.types.zipIdx do
    if let .union _ _ none _ := t then
      log := log.record (checkDiagnostic file f .memoryFailure { idSpace := .canonical, typeId := some id })
        (checkMemTy f.name f.types f.layouts 0 id f.errorSetBits)
  let insts := index.insts
  log := log.record (checkDiagnostic file f .constantFailure) (checkProjections f)
  log := log.record { (checkDiagnostic file f .nanSentinel) with
    category := .unsupportedSemantics } (checkNanSentinel f insts)
  log := log.record { (checkDiagnostic file f .instructionFailure) with
    category := .unsupportedSemantics } (checkUncheckedIbFacts f insts)
  let escaping := escapingAllocs f
  let localRoots := placeRoots insts
  let places := localRoots.filterMap fun (p, r) => if escaping.contains r then none else some p
  let bytesLocals := byteLocals f
  for i in insts do
    if let .alloc := i.op then
      if escaping.contains i.id || bytesLocals.contains i.id then
        if let some c := ptrChild f.types i.ty then
          log := log.record (checkDiagnostic file f .memoryFailure
            { idSpace := .canonical, instruction := some i.id, typeId := some c })
            (checkMemTy f.name f.types f.layouts 0 c f.errorSetBits)
  for (g, id) in f.globals.zipIdx do
    log := log.record (checkDiagnostic file f .globalFailure { idSpace := .canonical, globalId := some id })
      (do checkGlobal f g; if let some init := g.init then checkNoThreadlocalConstant f init)
  unless f.noalias.isEmpty do
    log := log.record { (checkDiagnostic file f .memoryFailure { idSpace := .canonical }) with
      category := .unsupportedSemantics } (discard <| Noalias.analyze f)
  for i in insts do
    if let .runtimeNavPtr g := i.op then
      log := log.record (checkDiagnostic file f .globalFailure
        { idSpace := .canonical, instruction := some i.id, globalId := some g }) (checkRuntimeNavPtr f i g)
    log := log.record (checkDiagnostic file f .constantFailure
      { idSpace := .canonical, instruction := some i.id }) (checkParentRecovery f insts i)
    log := log.record (checkDiagnostic file f .signatureFailure
      { idSpace := .canonical, instruction := some i.id }) (checkIndirectCallTarget f insts i)
    log := log.record (checkDiagnostic file f .constantFailure
      { idSpace := .canonical, instruction := some i.id }) (checkFunctionValues f i)
    log := log.record { (checkDiagnostic file f .constantFailure
      { idSpace := .canonical, instruction := some i.id }) with category := .unsupportedSemantics }
      (checkUndefOperands f index.valTy? i)
    for v in valueOperands i.op ++ ptrOperands i.op do
      let result := do
        checkNullConstants f.name f.types f.layouts v
        checkBitPtrConstant f v
        checkLaneConstant f v
        checkNoThreadlocalConstant f v
        checkPointerConstant f v
          (fun k => s!"{f.name}: a pointer constant without a global ({k}) is outside the subset")
          (fun pa ga => s!"{f.name}: a pointer with align({pa}) to a global of alignment {ga} is outside the subset")
      log := log.record (checkDiagnostic file f .constantFailure
        { idSpace := .canonical, instruction := some i.id }) result
  let cx : CheckCtx := {
    fnName := f.name
    types := f.types
    layouts := f.layouts
    dialect := some f.dialect
    instTys := insts.map fun i => (i.id, i.ty)
    places
    localRoots
    localPaths := localPlacePaths f.types f.layouts insts
    device
    sentinelChecked := sentinelCheckedSlices insts
    exactDivisionChecks := exactDivisionChecks insts
    allocatorModel := f.allocatorModel
    ioModel := f.ioModel
    errorTable := f.errorTable }
  return { index, structureValid := true, log := (collectInstChecks file f cx f.body 0 log).2 }

/-- Compatibility wrapper for clients that need only diagnostics. -/
def collectFunctionChecks (file : String) (f : Func) (initial : Diagnostics.Log)
    (device : Option DeviceContract := none) : Diagnostics.Log :=
  (collectFunctionChecksDetailed file f initial device).log

structure CallChecksSnapshot where
  references : Array (String × String)
  targets : Std.HashMap String (Option Func)
  /-- Builder-populated index; bare compatibility snapshots derive it once per collection. -/
  referenceBuckets : Option (Std.HashMap String (Array String)) := none

/-- Preserve function-reference order and record ambiguity in the safe subset. -/
def CallChecksSnapshot.build (funcs : Array Func) : CallChecksSnapshot := Id.run do
  let mut targets : Std.HashMap String (Option Func) := {}
  for f in funcs do
    targets := targets.insert f.name (if targets.contains f.name then none else some f)
  let references := fnRefs funcs
  return { references, targets, referenceBuckets := some (referenceTargets references) }

def CallChecksSnapshot.unique (snapshot : CallChecksSnapshot) (name : String) : Option Func :=
  snapshot.targets[name]?.join

/-- Calls are independent units; the original whole-program check additionally covers
shared definitions, indirect targets and memory propagation. -/
def collectCallChecksIndexed (file : String) (f : Func) (index : OperandTypes) (snapshot : CallChecksSnapshot)
    (initial : Diagnostics.Log) : Diagnostics.Log := Id.run do
  let mut log := initial
  let referenceBuckets := match snapshot.referenceBuckets with
    | some buckets => buckets
    | none => referenceTargets snapshot.references
  for i in index.insts do
    let diagnostic := { (checkDiagnostic file f .signatureFailure
      { idSpace := .canonical, instruction := some i.id }) with
      phase := .program }
    match i.op with
    | .call (.func callee false worker) args =>
      log := log.record { diagnostic with code := .modelFailure }
        (checkModelSignature f callee args i.ty index)
      if !modelledStdFn callee f.allocatorModel f.ioModel then
        if let some target := snapshot.unique callee then
          log := log.record diagnostic (checkCallSignature f target i args index)
      if let some kind := threadFn? callee f.ioModel then
        if let some k := kind.spawnArgs? then
          if let some target := worker.bind snapshot.unique then
            log := log.record diagnostic (checkThreadSpawn f target
              (if kind == .spawn then "Thread.spawn" else "Io.Group.async") k args index)
        if kind == .futureAsync then
          if let (some target, some (.future r)) := (worker.bind snapshot.unique, f.types[i.ty]?) then
            log := log.record diagnostic (checkThreadSpawn f target "Io.async" 1 args index (some r))
    | .call p@(.inst _) args | .call p@(.ptrConst ..) args =>
      match index.calleeFnTy? f p with
      | none => log := log.add { diagnostic with message := "indirect callee is not a function pointer" }
      | some name =>
        for callee in referenceBuckets.getD name #[] do
          if let some target := snapshot.unique callee then
            log := log.record diagnostic
              (checkCallSignature f target i args index (via := some name))
    | _ => pure ()
  return log

/-- Compatibility wrapper; program collection builds and reuses one snapshot. -/
def collectCallChecks (file : String) (f : Func) (funcs : Array Func)
    (initial : Diagnostics.Log) : Diagnostics.Log :=
  collectCallChecksIndexed file f f.operandTypes (CallChecksSnapshot.build funcs) initial

end Air2Lean
