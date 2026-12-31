import Std.Data.HashMap
import Std.Data.HashSet
import Air2Lean.Air.Effects
import Air2Lean.AsmIsa
import ZigLean.Endian
import ZigLean.Float.Value

/-!
# Memory analysis

Shared by `Check.lean` and `Emit.lean` (`docs/generated-code.md` §Memory):

* A **place** is an `alloc` (a `var`, or `ret_ptr`), a field pointer of a place (a struct
  field, or the length or item pointer of a slice), a validated local `field_parent_ptr`,
  or a pointer `bitcast` with the same
  child type. A place whose `alloc` does not escape stays a `Locals` field.
* An `alloc` **escapes** if one of its places is used other than as the pointer operand of
  `load`, `store`, `struct_field_ptr`, `field_parent_ptr`, `ptr_slice_len_ptr`, `ptr_slice_ptr_ptr`, `bitcast`,
  `set_union_tag`, `ret_load`, or in `dbg`. An escaping `alloc` is a stack block in
  memory. A cast to a different pointee also escapes: its loads and stores reinterpret bytes.
  So does the place of an atomic access (`atomicPlaces`): the model's atomic ops act on memory.
  A place passed to `Thread.spawn` escapes (it is not in this list), so a variable shared
  with a spawned thread is a memory block subject to the race check (`ZigLean/Mem/Thread.lean`).
  A store of a partly `undefined` constant to a place also escapes: a `Locals` field has no
  undefined parts, memory has undefined bytes.
* A store of a wholly `undefined` value to a place that a read can observe (`deadUndefStores`)
  makes its `alloc` a **byte local** (`byteLocals`, a `Zig.Bytes T` field of `Locals`) if
  `byteLocalOk`, else it escapes. So does a store of a value with undefined parts
  (`RawValues.locals`).
* A function is **pure** if no parameter and not the return type contains a pointer (a top-level
  `[]const T` parameter with a pointer-free `T` is allowed), no `alloc` escapes, it has no
  pointer constant, no pointer value (`Func.ptrValueAt`: an instruction of pointer or optional
  pointer type that is not a place, e.g. `@ptrFromInt` or a pointer field read out of a union)
  and no memory op (`memoryOp`, which includes a page mapping),
  and it calls only pure functions. Every other function **uses memory**.
-/

namespace Air2Lean

mutual
def flattenInst (acc : Array Inst) (i : Inst) : Array Inst :=
  flattenOp (acc.push i) i.op
termination_by sizeOf i
decreasing_by cases i; simp; omega

def flattenOp (acc : Array Inst) (op : Op) : Array Inst :=
  op.effects.control.bodies.attach.foldl (fun acc body =>
    body.val.attach.foldl (fun acc inst => flattenInst acc inst.val) acc) acc
termination_by sizeOf op
decreasing_by
  exact Nat.lt_trans (Array.sizeOf_lt_of_mem inst.property)
    (Op.controlBody_size_lt op body.property)
end

def Func.allInsts (f : Func) : Array Inst := f.body.foldl flattenInst #[]

/-- Every place of `insts` with its `alloc`: `(place, alloc)`. -/
def placeRoots (insts : Array Inst) : Array (InstId × InstId) :=
  insts.foldl (init := #[]) fun acc i =>
    let root? (v : Val) : Option InstId := match v with
      | .inst b => (acc.find? (·.1 == b)).map (·.2)
      | _ => none
    match i.op with
    | .alloc => acc.push (i.id, i.id)
    | .fieldPtr b _ | .fieldParentPtr b _ | .bitcast _ b | .sliceFieldPtr _ b => match root? b with
      | some r => acc.push (i.id, r)
      | none => acc
    | _ => acc

/-- The pointee type of the pointer-typed instruction `id` of `insts`. -/
def instPtrChild? (types : Array Ty) (insts : Array Inst) (id : InstId) : Option TyId :=
  ((insts.find? (·.id == id)).map (·.ty)).bind fun (t : TyId) => match types[t]? with
    | some (.ptr _ _ c) => some c
    | _ => none

/-- The instruction `b` of `insts` is a pointer to an `extern` or `packed` union (a union
without a tag). -/
def ptrToRawUnion (types : Array Ty) (insts : Array Inst) (b : InstId) : Bool :=
  (instPtrChild? types insts b).any (types[·]? matches some (.union _ _ none _))

/-- The pointers of `insts` into a field of an `extern` or `packed` union: a field pointer of a
pointer to such a union, and every field pointer, `bitcast` and `field_parent_ptr` of one. A
`Locals` field holds such a union as its bytes (`ZigLean/Union.lean`), so only a whole field
is a place; a place inside a field makes its `alloc` escape (`usesEscapingAllocs`). -/
def rawFieldPtrs (types : Array Ty) (insts : Array Inst) : Array InstId :=
  insts.foldl (init := #[]) fun acc i =>
    match i.op with
    | .fieldPtr (.inst b) _ =>
      if acc.contains b || ptrToRawUnion types insts b then acc.push i.id else acc
    | .fieldParentPtr (.inst b) _ | .bitcast _ (.inst b) =>
      if acc.contains b then acc.push i.id else acc
    | _ => acc

/-- A field pointer of `f` of the pointer `b`, of the type `ty`, points to an integer, enum or `bool` field
with padding bits of an `extern` or `packed` union, on a dialect that stores integers extended
(`IntPadding.extended`). Native code writes the field's whole ABI integer, sign- or zero-extended
by the field's own type, and a read is poison (LLVM) or the whole integer (self-hosted) unless the
padding is that extension: `u.i = -1` (`i24`), then `u.x` (`u24`), has no value. A `Locals` union
field holds only the value bits, so such a local is memory, whose loads and stores use the field's
storage dictionary (`Zig.intEncExt`; docs/architecture-audit/enc-exactness.md, BUG-4). -/
def paddedRawField (f : Func) (insts : Array Inst) (b : InstId) (ty : TyId) : Bool :=
  let padded (c : TyId) (bits : Nat) : Bool :=
    -- Without an exported size the field counts as padded (memory is always a sound place).
    (f.layouts[c]?.bind (·.size)).all (bits != 8 * ·)
  f.dialect.intPadding == .extended && ptrToRawUnion f.types insts b &&
    match f.types[ty]? with
    | some (.ptr _ _ c) => match f.types[c]? with
      | some (.int _ bits) => padded c bits
      | some .bool => true
      | some (.enum _ tag _ _) => match f.types[tag]? with
        | some (.int _ bits) => padded c bits
        | _ => false
      | _ => false
    | _ => false

/-- The size in bytes of the ABI integer through which a big-endian load or store of the
bit-pointer type `ptrTy` accesses its host, if that integer is larger than the host
(`Dialect.packedExt`): a 3-byte host is a `u24`, loaded as its `u32` (`Zig.loadBitsExt`). `none` for
every other pointer. A lane pointer (`Layout.packedLanes`) accesses its vector, not a host. -/
def extHostSize? (dialect : Dialect) (layouts : Array Layout) (ptrTy : TyId) : Option Nat :=
  match layouts[ptrTy]? with
  | some l =>
    let size := Zig.intSizeAt dialect.intAlignCap (8 * l.hostSize)
    if dialect.packedExt && l.hostSize != 0 && !l.packedLanes && size != l.hostSize then some size
    else none
  | none => none

/-- Typed provenance for a local projection. Slice fields cannot be undone by
`field_parent_ptr`; a struct step remembers its actual container and pointer type. -/
inductive LocalPathStep where
  | field (parent : TyId) (index : Nat) (pointer : TyId)
  | slice
  deriving Inhabited

/-- Recover exactly the proven terminal ordinary-struct field. This is a place identity,
not address arithmetic: the root and all preceding steps remain unchanged. -/
def localParentPath? (types : Array Ty) (layouts : Array Layout) (source result : TyId)
    (index : Nat) (path : Array LocalPathStep) : Option (Array LocalPathStep) := do
  let some (.field parent actualIndex projected) := path.back? | none
  let some (.ptr "one" sourceConst child) := types[source]? | none
  let some (.ptr "one" resultConst container) := types[result]? | none
  let some (.ptr "one" _ projectedChild) := types[projected]? | none
  let some (.struct _ layout fields) := types[parent]? | none
  let (_, field) ← fields[index]?
  if (layout != "auto" && layout != "extern") || parent != container || index != actualIndex ||
      child != field || projectedChild != field || (sourceConst && !resultConst) then none
  else if nullablePtrTy types layouts source || nullablePtrTy types layouts result ||
      #[source, result, projected].any (fun t => (layouts[t]?.map (·.hostSize)).getD 0 != 0) then none
  else if (layouts[source]?.map (·.isVolatile)).getD false &&
      !(layouts[result]?.map (·.isVolatile)).getD false then none
  else some (path.pop)

/-- Local paths before escape lowering. Invalid parent recovery has no path, but its root
still propagates through `placeRoots` so it cannot evade the checker by escaping. -/
def localPlacePaths (types : Array Ty) (layouts : Array Layout) (insts : Array Inst) :
    Array (InstId × Array LocalPathStep) :=
  if !insts.any (fun i => match i.op with | .fieldParentPtr .. => true | _ => false) then #[] else
  -- Preserve `find?`'s first-occurrence semantics, including bare duplicate-ID callers.
  let instructionTypes := insts.foldl (init := ({} : Std.HashMap InstId TyId)) fun acc i =>
    if acc.contains i.id then acc else acc.insert i.id i.ty
  let type? (b : InstId) := instructionTypes[b]?
  insts.foldl (init := #[]) fun acc i =>
    let path? (b : InstId) := (acc.find? (·.1 == b)).map (·.2)
    match i.op with
    | .alloc => acc.push (i.id, #[])
    | .fieldPtr (.inst b) idx =>
      match path? b, (type? b).bind (fun t => match types[t]? with
          | some (.ptr _ _ c) => some c | _ => none) with
      | some path, some parent => acc.push (i.id, path.push (.field parent idx i.ty))
      | _, _ => acc
    | .sliceFieldPtr _ (.inst b) =>
      match path? b with
      | some path => acc.push (i.id, path.push .slice)
      | none => acc
    | .bitcast _ (.inst b) =>
      match path? b, type? b with
      | some path, some ty => if samePointee types ty i.ty then acc.push (i.id, path) else acc
      | _, _ => acc
    | .fieldParentPtr (.inst b) idx =>
      match path? b, type? b with
      | some path, some ty =>
        match localParentPath? types layouts ty i.ty idx path with
        | some parent => acc.push (i.id, parent)
        | none => acc
      | _, _ => acc
    | _ => acc

/-- The operands of `op` that are read as values: every operand except the place operands
(`Effects.places`) and `dbg`'s. -/
def valueOperands (op : Op) : Array Val := op.effects.values

/-- The pointer operands that `valueOperands` leaves out (`Effects.places`). -/
def ptrOperands (op : Op) : Array Val := op.effects.places

/-- The pointer operands of `op`'s atomic accesses (`Access.atomic`). The model's atomic ops
(`Zig.atomicRmwC`, …) act on memory only; a `Locals` field has no atomic form, so such a place
makes its `alloc` escape (`usesEscapingAllocs`). Read off the effects table, so every atomic op
the classifier knows is covered. -/
def atomicPlaces (op : Op) : Array Val :=
  op.effects.access.filterMap fun (p, a) => if a matches .atomic then some p else none

/-- `v` is or contains an `undefined` whose type `admit` does not admit. -/
def Val.hasUndefExcept (admit : TyId → Bool) (v : Val) : Bool :=
  match v with
  | .undef t => !admit t
  | .agg _ elems => elems.attach.any fun ⟨e, _⟩ => e.hasUndefExcept admit
  | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => v.hasUndefExcept admit
  | .sliceConst _ p l => p.hasUndefExcept admit || l.hasUndefExcept admit
  | _ => false
termination_by sizeOf v
decreasing_by all_goals simp_wf; decreasing_trivial

/-- An `undefined` strictly below the root of a constant: in memory its bytes or bits are
undefined (`Check.lean`'s `undefParts`), never a typed default (`0`, `false`). -/
def Val.hasNestedUndef (v : Val) : Bool :=
  match v with
  | .undef _ => false
  | _ => v.hasUndefExcept (fun _ => false)

/-- The type and byte offset of each of the `n` items or fields of a constant of type `tid`: an
array, a non-`packed` struct or a tuple, from the exporter's sizes and field offsets; `none` for
any other type or an unknown layout. -/
def aggParts? (types : Array Ty) (layouts : Array Layout) (tid : TyId) (n : Nat) :
    Option (Array (TyId × Nat)) :=
  match types[tid]? with
  | some (.array _ child _) => do
    let stride ← (layouts[child]?).bind (·.size)
    pure ((Array.range n).map fun k => (child, k * stride))
  | some (.struct _ layout fields) =>
    let offsets := ((layouts[tid]?).map (·.offsets)).getD #[]
    if layout == "packed" || offsets.size != fields.size then none
    else some ((fields.zip offsets).map fun ((_, t), o) => (t, o))
  | some (.tuple fields) =>
    let offsets := ((layouts[tid]?).map (·.offsets)).getD #[]
    if offsets.size != fields.size then none else some (fields.zip offsets)
  | _ => none

/-- The float format of `float(w)`. -/
def floatFmtOfWidth? : Nat → Option Zig.FloatFmt
  | 16 => some .f16
  | 32 => some .f32
  | 64 => some .f64
  | 80 => some .f80
  | 128 => some .f128
  | _ => none

/-- A float constant of width `w` with bits `bits` is a NaN (any payload, quiet or signaling). -/
def floatBitsNaN (w bits : Nat) : Bool :=
  match floatFmtOfWidth? w with
  | some fmt => (Zig.Float.ofBits (BitVec.ofNat fmt.width bits) : Zig.Float fmt).isNaN
  | none => false

private theorem isNaN_ieee {fmt : Zig.FloatFmt} (h : fmt ≠ .f80) (n : Nat) :
    (Zig.Float.ofBits (BitVec.ofNat fmt.width n) : Zig.Float fmt).isNaN =
      (n % 2 ^ fmt.width / 2 ^ fmt.fracBits % 2 ^ fmt.expBits == 2 ^ fmt.expBits - 1 &&
        n % 2 ^ fmt.width % 2 ^ fmt.fracBits != 0) := by
  have hp : 2 ^ fmt.expBits - 1 + 1 = 2 ^ fmt.expBits := Nat.sub_add_cancel Nat.one_le_two_pow
  cases fmt <;> first
    | exact absurd rfl h
    | (simp only [Zig.Float.isNaN, Zig.Float.classify, Zig.Float.ofBits, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow, hp]
       generalize _ % 2 ^ Zig.FloatFmt.expBits _ = e
       generalize _ % 2 ^ Zig.FloatFmt.fracBits _ = m
       generalize 2 ^ Zig.FloatFmt.expBits _ - 1 = M
       by_cases h₁ : e = M <;> by_cases h₂ : m = 0 <;> by_cases h₃ : e = 0 <;> simp_all)

/-! `floatBitsNaN` of each width by arithmetic on the bits, which `simp` evaluates at a literal. -/

theorem floatBitsNaN_f16 (n : Nat) :
    floatBitsNaN 16 n = (n % 2 ^ 16 / 2 ^ 10 % 2 ^ 5 == 31 && n % 2 ^ 16 % 2 ^ 10 != 0) :=
  isNaN_ieee (fmt := .f16) (by decide) n

theorem floatBitsNaN_f32 (n : Nat) :
    floatBitsNaN 32 n = (n % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 == 255 && n % 2 ^ 32 % 2 ^ 23 != 0) :=
  isNaN_ieee (fmt := .f32) (by decide) n

theorem floatBitsNaN_f64 (n : Nat) :
    floatBitsNaN 64 n = (n % 2 ^ 64 / 2 ^ 52 % 2 ^ 11 == 2047 && n % 2 ^ 64 % 2 ^ 52 != 0) :=
  isNaN_ieee (fmt := .f64) (by decide) n

theorem floatBitsNaN_f128 (n : Nat) :
    floatBitsNaN 128 n = (n % 2 ^ 128 / 2 ^ 112 % 2 ^ 15 == 32767 && n % 2 ^ 128 % 2 ^ 112 != 0) :=
  isNaN_ieee (fmt := .f128) (by decide) n

/-- With the explicit integer bit (bit 63): the highest exponent but for an infinity, or an unnormal. -/
theorem floatBitsNaN_f80 (n : Nat) :
    floatBitsNaN 80 n = (if n % 2 ^ 80 / 2 ^ 64 % 2 ^ 15 == 32767 then
        n % 2 ^ 80 / 2 ^ 63 % 2 == 0 || n % 2 ^ 80 % 2 ^ 63 != 0
      else n % 2 ^ 80 / 2 ^ 63 % 2 == 0 && n % 2 ^ 80 / 2 ^ 64 % 2 ^ 15 != 0) := by
  simp only [floatBitsNaN, floatFmtOfWidth?, Zig.Float.isNaN, Zig.Float.classify, Zig.Float.ofBits,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Zig.FloatFmt.width, Zig.FloatFmt.expBits,
    Zig.FloatFmt.fracBits, Nat.reducePow, Nat.reduceSub, Nat.reduceAdd]
  generalize _ % 32768 = e
  generalize _ % 9223372036854775808 = m
  generalize _ / 9223372036854775808 % 2 = i
  by_cases h₁ : e = 32767 <;> by_cases h₂ : m = 0 <;> by_cases h₃ : e = 0 <;> by_cases h₄ : i = 0 <;> simp_all

mutual

/-- The NaN float constants in the constant `v`: the byte offset (from `base`), type, bit width and
bits of each, each at the type the constant carries. A float's memory encoding leaves a NaN's
bits undefined (`Zig.Float.detMask`, `ZigLean/Mem/Enc.lean`), because the model's NaN results
stand for every NaN. A NaN *constant* has determined bits, and the compiler stores exactly them,
so a store or global initializer of `v` writes them over its encoding (`Emit.lean`'s
`FCtx.nanConstBytes?`). Found at any depth where the exporter gives the byte offset
(`aggParts?`): the value itself, an item of an array, a field of a non-`packed` struct or tuple.
A NaN constant elsewhere (in an optional, union, vector, packed struct) keeps undefined bits:
never a wrong value. -/
def nanConstParts (types : Array Ty) (layouts : Array Layout) (v : Val) (base : Nat := 0) :
    Array (Nat × TyId × Nat × Nat) :=
  match v with
  | .float ty bits =>
    match types[ty]? with
    | some (.float w) => if floatBitsNaN w bits then #[(base, ty, w, bits)] else #[]
    | _ => #[]
  | .agg ty ⟨elems⟩ =>
    match aggParts? types layouts ty elems.length with
    | some parts =>
      if parts.size != elems.length then #[] else
      nanConstPartsAt types layouts elems (parts.toList.map (base + ·.2))
    | none => #[]
  | _ => #[]
termination_by structural v

/-- `nanConstParts` of the parts `es`, each at its offset. -/
def nanConstPartsAt (types : Array Ty) (layouts : Array Layout) (es : List Val) (offs : List Nat) :
    Array (Nat × TyId × Nat × Nat) :=
  match es, offs with
  | e :: es, o :: offs => nanConstParts types layouts e o ++ nanConstPartsAt types layouts es offs
  | _, _ => #[]
termination_by structural es

end

/-- The `alloc`s of `f` that escape by their uses. A store of a partly `undefined` constant to a
place makes its `alloc` escape: memory holds the undefined parts as undefined bytes
(`Check.lean`'s `undefParts`). So does a store of `undefined` through a bit-pointer: memory holds the
field's undefined bits (`Zig.storeUndefBits`), a `Locals` field has none. So does the place of
an atomic access (`atomicPlaces`; Q01: `@atomicRmw(u32, &x, …)` on a local `x` reached the
emitter's `unbound inst` placeholder). So does a place inside a field of an `extern` or `packed`
union (`rawFieldPtrs`): a write there changes only the bytes (or bits) it covers, which memory
holds and a `Locals` union field, decoded and written whole, does not
(docs/architecture-audit/2026-12-17-union-field-write-default.md). So does a local such union
with a pointer to a field with padding bits, where the dialect stores them (`paddedRawField`), and a
local packed value with a bit-pointer whose host is loaded with padding (`extHostSize?`): the load
has a value only if the padding is zero, which memory holds and a `Locals` field does not. -/
def usesEscapingAllocs (f : Func) : Array InstId :=
  let insts := f.allInsts
  let roots := placeRoots insts
  let raw := rawFieldPtrs f.types insts
  let bitPtr (p : Val) : Bool := match p with
    | .inst id => ((insts.find? (·.id == id)).bind (f.layouts[·.ty]?) |>.map (·.hostSize)).getD 0 != 0
    | _ => false
  insts.foldl (init := #[]) fun acc i =>
    let operands := valueOperands i.op ++ atomicPlaces i.op ++ match i.op with
      | .store p v => if v.hasNestedUndef || (v matches .undef _) && bitPtr p then #[p] else #[]
      | .fieldPtr p@(.inst b) _ =>
        if raw.contains b || paddedRawField f insts b i.ty || (extHostSize? f.dialect f.layouts i.ty).isSome then #[p] else #[]
      | .bitcast _ v@(.inst id) =>
        match insts.find? (·.id == id) with
        | some source => if samePointee f.types source.ty i.ty then #[] else #[v]
        | none => #[]
      | _ => #[]
    operands.foldl (init := acc) fun acc v =>
      match v with
      | .inst id => match roots.find? (·.1 == id) with
        | some (_, r) => if acc.contains r then acc else acc.push r
        | none => acc
      | _ => acc

/-- The bit size of `id` as a field of a packed struct or union (`Zig.Packed`, its logical bit
representation): an integer, a `bool`, a float, an enum (its tag integer), another packed struct
(the sum of its fields), a packed union (its widest field: Zig 0.16+ requires equal widths,
0.14.1/0.15.2 pad the narrower ones) or a vector of these (0.14.1/0.15.2 allow vector fields;
`len` lanes, lane 0 lowest). `none` for every other type: pointers (0.14.1/0.15.2 only; the
model's pointers carry provenance, not bits), arrays and the rest are outside the subset. -/
partial def packedBits (types : Array Ty) (id : TyId) : Option Nat :=
  match types[id]? with
  | some (.int _ bits) | some (.float bits) => some bits
  | some .bool => some 1
  | some (.enum _ tag _ _) => packedBits types tag
  | some (.struct _ "packed" fields) =>
    fields.foldlM (init := 0) fun acc (_, t) => (acc + ·) <$> packedBits types t
  | some (.union _ "packed" none fields) =>
    if fields.isEmpty then none else
    fields.foldlM (init := 0) fun acc (_, t) => Nat.max acc <$> packedBits types t
  | some (.vector len c) => (len * ·) <$> packedBits types c
  | _ => none

/-- A packed struct field of type `id` has an enum, in any depth (its bits can be no value). -/
partial def packedHasEnum (types : Array Ty) (id : TyId) : Bool :=
  match types[id]? with
  | some (.enum ..) => true
  | some (.struct _ "packed" fields) => fields.any (packedHasEnum types ·.2)
  | some (.vector _ c) => packedHasEnum types c
  | _ => false

/-- A packable type `id` can hold bits that are not determined (`Zig.Packed.mask`): a float (a
NaN) or a packed union (undefined bits), in any depth. -/
partial def packedHasMask (types : Array Ty) (id : TyId) : Bool :=
  match types[id]? with
  | some (.float _) | some (.union _ "packed" none _) => true
  | some (.struct _ "packed" fields) => fields.any (packedHasMask types ·.2)
  | some (.vector _ c) | some (.array _ c _) => packedHasMask types c
  | _ => false

/-- The first bit of field `idx` of the packed struct `fields`: field 0 is at bit 0. -/
def packedFieldBit (types : Array Ty) (fields : Array (String × TyId)) (idx : Nat) : Nat :=
  (fields.extract 0 idx).foldl (fun acc (_, t) => acc + (packedBits types t).getD 0) 0

/-- The type `id` contains a pointer (a slice too), through struct, tuple, union and array
fields, optionals and error unions. -/
def hasPtr (types : Array Ty) (id : TyId) : Bool :=
  let rec visit : Nat → List TyId → TyId → Bool
    | 0, _, _ => false
    | depth + 1, seen, id =>
      if seen.contains id then false else
      let seen := id :: seen
      match types[id]? with
      | some (.ptr ..) | some .io | some .ioGroup | some (.future _) => true
      | some (.array _ c _) | some (.optional c) | some (.errorUnion _ c) => visit depth seen c
      | some (.struct _ _ fs) | some (.union _ _ _ fs) => fs.any (fun (_, c) => visit depth seen c)
      | some (.tuple fs) => fs.any (visit depth seen)
      | _ => false
  -- A path expands at most `types.size` distinct type IDs before a repeat or absent ID;
  -- the extra step processes that endpoint too. Keep the original short-circuit order,
  -- without scanning unrelated types or treating a cycle as an invented pointer fact.
  visit (types.size + 1) [] id

/-- A parameter that a pure function can have: pointer-free, or a top-level `[]const T` with a
pointer-free `T`. -/
def pureParam (types : Array Ty) (layouts : Array Layout) (id : TyId) : Bool :=
  match types[id]? with
  -- A `[]const volatile T` is device memory (L13): its items are events, never an `Array` value.
  -- A nullable slice (`[]allowzero const T`) can hold address zero with any length: never items.
  | some (.ptr "slice" true c) =>
    !hasPtr types c && !volatilePtrTy types layouts id && !nullablePtrTy types layouts id
  | _ => !hasPtr types id

/-- The instruction list of `body` and of each nested body. -/
def bodyLists (body : Array Inst) : Array (Array Inst) :=
  #[body] ++ body.attach.flatMap fun i =>
    i.val.op.effects.control.bodies.attach.flatMap fun nested => bodyLists nested.val
termination_by sizeOf body
decreasing_by
  have hi := Array.sizeOf_lt_of_mem i.property
  have hn := Op.controlBody_size_lt i.val.op nested.property
  have hop : sizeOf i.val.op < sizeOf i.val := by cases i.val; simp; omega
  omega

/-- Every operand of `op` that can be a place: the value operands, the pointer operands and the
places that an asm output writes. -/
def placeOperands (op : Op) : Array Val :=
  let e := op.effects
  e.values ++ e.places

/-- The globals that the pointer constants of `v` point into, at any depth. -/
partial def Val.ptrGlobals (v : Val) : Array Nat :=
  match v with
  | .ptrConst _ g _ => #[g]
  | .agg _ elems => elems.flatMap Val.ptrGlobals
  | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => v.ptrGlobals
  | .sliceConst _ p l => p.ptrGlobals ++ l.ptrGlobals
  | _ => #[]

/-- Visit the unnamed constant `j` of `f` (`isConst`): first the unnamed constants its initial
value points into, then `j` itself, with `true` if one of them was not placed before it (a
cycle). `st`: the constants visited, and the constants placed in order. -/
partial def Func.constVisit (f : Func) (isConst : Nat → Bool) (j : Nat)
    (st : Array Nat × Array (Nat × Bool)) : Array Nat × Array (Nat × Bool) :=
  if st.1.contains j then st else
    let targets := (((f.globals[j]?.bind (·.init)).map Val.ptrGlobals).getD #[]).filter isConst
    let (seen, out) := targets.foldl (fun st t => f.constVisit isConst t st) (st.1.push j, st.2)
    (seen, out.push (j, targets.any fun t => !out.any (·.1 == t)))

/-- The unnamed constants of `f` among `used`, in the order the program's block table places them
(`assignGlobalBlocks`): from the last to the first, each after the unnamed constants its initial
value points into (a post-order), so that its key sees their blocks. The exporter adds a constant
after the ones it points into, and then the order is the last to the first. `true`: the constant
is on a cycle of such pointers, so a constant it points into has no block yet (`Check` rejects
it). -/
def Func.constOrder (f : Func) (used : Array Nat) : Array (Nat × Bool) :=
  let isConst (j : Nat) : Bool := used.contains j && (f.globals[j]?.any (·.name.isNone))
  ((List.range f.globals.size).reverse.foldl
    (fun st j => if isConst j then f.constVisit isConst j st else st) (#[], #[])).2

/-- The places of the `alloc` `a`. -/
def placesOf (roots : Array (InstId × InstId)) (a : InstId) : Array InstId :=
  roots.filterMap fun (p, r) => if r == a then some p else none

/-- `v` refers to the instruction `a`. -/
def Val.isInst (a : InstId) : Val → Bool
  | .inst id => id == a
  | _ => false

/-- The instructions that `v` refers to, at any depth. -/
def Val.insts (v : Val) : Array InstId :=
  match v with
  | .inst id => #[id]
  | .agg _ elems => elems.attach.flatMap fun ⟨e, _⟩ => e.insts
  | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => v.insts
  | .sliceConst _ p l => p.insts ++ l.insts
  | _ => #[]
termination_by sizeOf v
decreasing_by all_goals simp_wf; decreasing_trivial

/-- `v` refers to one of the instructions `ids`. -/
def Val.instIn (ids : Array InstId) : Val → Bool
  | .inst id => ids.contains id
  | _ => false

/-- `v` is a wholly `undefined` value. -/
def Val.isUndef : Val → Bool
  | .undef _ => true
  | _ => false

def Op.isAlloc : Op → Bool
  | .alloc => true
  | _ => false

def Op.isArg : Op → Bool
  | .arg _ => true
  | _ => false

def Op.isDbg : Op → Bool
  | .dbg .. => true
  | _ => false

/-- `@errorName` (`error_name`). -/
def Op.isErrorName : Op → Bool
  | .errorName _ => true
  | _ => false

/-- A store of a wholly `undefined` value. -/
def Op.isUndefStore : Op → Bool
  | .store _ (.undef _) => true
  | _ => false

/-- `j` (or a body inside it) can jump to a block or loop that encloses `j`. -/
def Inst.leavesBody (j : Inst) : Bool :=
  let inner := flattenInst #[] j
  inner.any fun x => x.op.effects.control.jumpTarget?.any fun t => !inner.any (·.id == t)

/-- `j` (or a body inside it) has one of the places `ps` as an operand, `dbg` aside. -/
def Inst.usesPlaceOf (ps : Array InstId) (j : Inst) : Bool :=
  (flattenInst #[] j).any fun x => !x.op.isDbg && (placeOperands x.op).any (·.instIn ps)

/-- `j` writes the whole local `a` (with the places `ps`) with a defined value: a `store` of a
value with no `undefined` part, or an output-only `=` asm output whose inputs read no place of
`a`. -/
def Inst.overwritesLocal (ps : Array InstId) (a : InstId) (j : Inst) : Bool :=
  match j.op with
  | .store p v => p.isInst a && !v.isUndef && !v.hasNestedUndef
  | .asm _ _ _ outputs inputs =>
    outputs.any (fun o => o.ref.any (·.isInst a) && o.constraint.startsWith "=") &&
      !inputs.any (·.ref.any (·.instIn ps))
  | _ => false

/-- The stores of a wholly `undefined` value to an `alloc` itself that no read can observe: the
next instruction of the same body that uses a place of the `alloc` (`dbg` aside) writes the
whole local with a defined value (a `store`, or an output-only `=` asm output), and no
instruction before it can leave the body to an enclosing block or loop (`br`, `repeat`, a
dispatch), which could reach a read past the write. -/
def deadUndefStores (f : Func) : Array InstId :=
  let insts := f.allInsts
  let roots := placeRoots insts
  (bodyLists f.body).foldl (init := #[]) fun acc body =>
    body.zipIdx.foldl (init := acc) fun acc (i, k) => match i.op with
      | .store (.inst a) (.undef _) =>
        if !insts.any (fun j => j.id == a && j.op.isAlloc) then acc else
        let ps := placesOf roots a
        let next := (body.extract (k + 1) body.size).find? fun j => j.usesPlaceOf ps || j.leavesBody
        if next.any (·.overwritesLocal ps a) then acc.push i.id else acc
      | _ => acc

/-- The `alloc`s that receive a store of a wholly `undefined` value that a read can observe
(not `deadUndefStores`), or of a value with undefined parts (`RawValues.locals`), through any of
their places. -/
def undefAllocs (f : Func) : Array InstId :=
  let insts := f.allInsts
  if !insts.any (·.op.isUndefStore) then f.raw.locals else
  let roots := placeRoots insts
  let dead := deadUndefStores f
  insts.foldl (init := f.raw.locals) fun acc i => match i.op with
    | .store (.inst p) (.undef _) =>
      if dead.contains i.id then acc else
      match roots.find? (·.1 == p) with
      | some (_, r) => if acc.contains r then acc else acc.push r
      | none => acc
    | _ => acc

/-- The byte offset of field `idx` of the non-`packed` struct `tid`; `none` for every other type. -/
def structFieldOffset? (types : Array Ty) (layouts : Array Layout) (tid : TyId) (idx : Nat) :
    Option Nat := do
  let some (.struct _ layout fields) := types[tid]? | none
  if layout == "packed" then none
  let offsets := (layouts[tid]?.map (·.offsets)).getD #[]
  if offsets.size != fields.size then none
  offsets[idx]?

/-- The instruction `i` of `insts` uses the places `ps` only as a byte local's (`byteLocalOk`):
as the pointer of a `load` or `store`, of a field pointer of a non-`packed` struct, or in
`dbg`. -/
def byteLocalUseOk (f : Func) (insts : Array Inst) (ps : Array InstId) (i : Inst) : Bool :=
  if !(placeOperands i.op).any (·.instIn ps) then true else
  match i.op with
  | .load p => p.instIn ps
  | .store p v => p.instIn ps && !v.instIn ps
  | .fieldPtr p@(.inst b) idx =>
    p.instIn ps && (f.layouts[i.ty]?.map (·.hostSize)).getD 0 == 0 &&
      ((instPtrChild? f.types insts b).bind (structFieldOffset? f.types f.layouts · idx)).isSome
  | .dbg .. => true
  | _ => false

/-- The `alloc` `a` can be a byte local (`Zig.Bytes`): its type has no pointer, and each of its
places is the `alloc` or a field pointer of a non-`packed` struct, used only by `load`, `store`
(as the pointer), `struct_field_ptr` and `dbg`. -/
def byteLocalOk (f : Func) (insts : Array Inst) (roots : Array (InstId × InstId)) (a : InstId) :
    Bool :=
  let ps := placesOf roots a
  (instPtrChild? f.types insts a).any (!hasPtr f.types ·) && insts.all (byteLocalUseOk f insts ps)

/-- The byte locals of `f`: the `undefAllocs` that do not escape by their uses and are
`byteLocalOk`. Each is a `Locals` field of type `Zig.Bytes T`. -/
def byteLocals (f : Func) : Array InstId :=
  let insts := f.allInsts
  let roots := placeRoots insts
  let base := usesEscapingAllocs f
  (undefAllocs f).filter fun a => !base.contains a && byteLocalOk f insts roots a

/-- The `alloc`s of `f` that escape: by their uses (`usesEscapingAllocs`), and the `undefAllocs`
that cannot be byte locals (`byteLocalOk`), whose undefined bytes memory holds. They are in the order of
the `alloc`s in the body, in which the generated function allocates their blocks: the order of the frame in
the semantics (`Sem.slotsOf`). -/
def escapingAllocs (f : Func) : Array InstId :=
  let insts := f.allInsts
  let roots := placeRoots insts
  let base := usesEscapingAllocs f
  let undef := undefAllocs f
  ((insts.filter (·.op.isAlloc)).map (·.id)).filter fun a =>
    base.contains a || (undef.contains a && !byteLocalOk f insts roots a)

/-- The ordered constraints of an asm op: outputs, then inputs (`Air2Lean/AsmAllowlist.lean`). -/
def asmConstraints (outputs inputs : Array AsmOperand) : List String :=
  (outputs.map (·.constraint) ++ inputs.map (·.constraint)).toList

/-- The allowlist entry of an asm op on the target `arch`, if any: a reviewed one, else, on an
architecture whose instruction model needs no review, the entry of a block that the model covers
(`asmIsaEntry?`; it does not read the operand values) or of a block of environment reads
(`asmEnvEntry?`). -/
def Op.asmAllowEntry? (arch : String) : Op → Option AsmAllowEntry
  | .asm source _ clobbers outputs inputs =>
    let shape (os : Array AsmOperand) := os.map fun o => { o with ref := none }
    asmAllowed? arch source (asmConstraints outputs inputs) clobbers.toList <|>
      asmIsaEntry? arch source (shape outputs) (shape inputs) clobbers.toList <|>
      asmEnvEntry? arch source (shape outputs) (shape inputs) clobbers.toList
  | _ => none  -- keep: only `asm` has an allowlist entry

/-- An inline asm op that is not on the reviewed allowlist for the target `arch`. The checker
accepts one only as a declared device event (`Zig.vasm`, L13), which runs in `Zig.MemM`. -/
def Op.isDeviceAsm (arch : String) (op : Op) : Bool :=
  match op with
  | .asm .. => (op.asmAllowEntry? arch).isNone
  | _ => false  -- keep: only `asm` can be a device event

/-- An allowlisted asm op that runs in `Zig.MemM` (A01): an environment read (`Zig.Asm.envWord`,
ASM-05) or a memory-region contract (`Zig.Asm.readRegion`/`writeRegion`, ASM-06). -/
def Op.isMemAsm (arch : String) (op : Op) : Bool :=
  (op.asmAllowEntry? arch).any fun e => e.semantics == .envRead || !e.regions.isEmpty

/-- An allowlisted asm op that reads the environment (`Zig.Asm.envWord`, ASM-05). Declared to the
translator it is a device event (`Op.isDeclaredAsm`). -/
def Op.isEnvReadAsm (arch : String) (op : Op) : Bool :=
  (op.asmAllowEntry? arch).any (·.semantics == .envRead)

/-- An op that only a function that uses memory has (`Effects.memoryOnly`). A call's std model
depends on `--io-model` (`modelledStdFn`). -/
def memoryOp (op : Op) (io : IoModel := .std) : Bool :=
  (op.effectsIn io).memoryOnly

/-- A constant that points into memory. -/
def Val.pointsToMem (v : Val) : Bool :=
  match v with
  | .ptrConst .. | .ptrNull .. | .ptrOther .. | .ptrInt .. | .sliceConst .. => true
  | .agg _ elems => elems.attach.any fun ⟨e, _⟩ => e.pointsToMem
  | .optSome _ v | .errUnionOk _ v | .unionVal _ _ v => v.pointsToMem
  | _ => false
termination_by sizeOf v
decreasing_by all_goals simp_wf; decreasing_trivial

/-- An `undefined` operand of type `t` is a pointer without an address (`Zig.undefPtr`): `t` is a
single/many-item pointer. -/
def admitsUndefPtr (types : Array Ty) (t : TyId) : Bool :=
  match types[t]? with | some (.ptr "one" ..) | some (.ptr "many" ..) => true | _ => false

/-- `admitsUndefPtr` of a type of `f`. -/
def Func.admitsUndefPtr (f : Func) (t : TyId) : Bool :=
  Air2Lean.admitsUndefPtr f.types t

/-- The arguments of `op`, a call, that are or contain an `undefined` which no value of the model
stands for (`Func.admitsUndefPtr`): `(k, argument k)`. The program check admits one only where no
callee reads the parameter (`readParams`, `Check.lean`'s `undefArgIssues`), and the emitter
passes `Zig.undefArg`. `Thread.spawn`'s `SpawnConfig` is not a value of the model. -/
def Func.undefArgs (f : Func) (op : Op) : Array (Nat × Val) :=
  match op with
  | .call callee args =>
    let config := match callee with
      | .func name .. => threadFn? name f.ioModel == some .spawn
      | _ => false
    args.zipIdx.filterMap fun (a, k) =>
      if a.hasUndefExcept f.admitsUndefPtr && !(config && k == 0) then some (k, a) else none
  | _ => #[]

/-- An operand of `op` is an admitted `undefined` pointer: an oracle read in `Zig.Mem`
(`Zig.undefPtr`). `checkUndefOperands` admits it as a pointer operand too. -/
def Func.readsUndefPtr (f : Func) (op : Op) : Bool :=
  (valueOperands op ++ ptrOperands op).any (Val.hasUndefExcept (!f.admitsUndefPtr ·))

/-- A pointer or optional pointer type: `Zig.Ptr` or `Option Zig.Ptr` in the model; a slice
(`Zig.Slice`) too. -/
def ptrValueTy (types : Array Ty) (t : TyId) : Bool :=
  match types[t]? with
  | some (.ptr ..) => true
  | some (.optional c) => match types[c]? with | some (.ptr ..) => true | _ => false
  | _ => false

/-- The instruction `i` of `f` yields a **pointer value**: its type is a pointer or optional
pointer (`ptrValueTy`) and it is neither a place (`roots`: `placeRoots`) nor a parameter (whose
type `pureParam` classifies). Every operation on a pointer value reads `Zig.Mem` (its address
`Zig.ptrAddr`, a comparison `Zig.ptrEqAddr`, a null test `Zig.ptrIsNull`, a projection
`Zig.ptrProject`, an access `Zig.load`/`Zig.store`, an alignment check), so this is the one
reason for every such emission (`FCtx.isPtr` in `Emit.lean`), whatever produced the value: a
pointer field read out of a union, struct, array or optional, a cast, `@ptrFromInt`, a call. -/
def Func.ptrValueAt (f : Func) (roots : Array (InstId × InstId)) (i : Inst) : Bool :=
  ptrValueTy f.types i.ty && !i.op.isArg && !roots.any (·.1 == i.id)

/-- The instruction `i` of `f` (`roots`: its places, `placeRoots`) uses memory by itself. -/
def Func.usesMemoryAt (f : Func) (roots : Array (InstId × InstId)) (i : Inst) : Bool :=
  let values := valueOperands i.op
  memoryOp i.op f.ioModel || i.op.isDeviceAsm f.dialect.arch ||
  i.op.isMemAsm f.dialect.arch ||
  values.any Val.pointsToMem ||
  f.readsUndefPtr i.op ||
  -- A pointer value (`@ptrFromInt` resolves its address against the memory's blocks,
  -- `Zig.ptrFromAddr`).
  f.ptrValueAt roots i ||
  -- A nullable (C/allowzero) pointer needs address observations also where it is a place,
  -- which `ptrValueAt` does not count.
  nullablePtrTy f.types f.layouts i.ty ||
  -- A place operand that is a pointer constant is memory, not a local.
  i.op.effects.places.any Val.pointsToMem

/-- `f` uses memory by itself, not counting its calls. A C-ABI conversion at a bound extern call
(`Func.abiCalls`) reads addresses and bytes (`Zig.abiPtrCheck`). -/
def Func.usesMemoryLocally (f : Func) : Bool :=
  let insts := f.allInsts
  !f.params.all (pureParam f.types f.layouts) || hasPtr f.types f.ret || !(escapingAllocs f).isEmpty ||
    !f.abiCalls.isEmpty || insts.any (f.usesMemoryAt (placeRoots insts))

/-- Is `id`'s value read anywhere in `f`, chasing it through a block-exit `br` that only
forwards it as the block's own value: a call to a generic/inline std function (e.g. `fetchAdd`)
always wraps its body in a `dbg_inline_block` that closes with a `br` carrying the call's
result, even when the caller discards it (`_ = ctx.counter.fetchAdd(...)`) — so `id` (the RMW
itself) is always referenced by that closing `br`, and the real "is it discarded" question is
whether the block's own id (the `br`'s target) is read afterward. -/
partial def valueUsed (allInsts : Array Inst) (id : InstId) : Bool :=
  allInsts.any fun i =>
    (valueOperands i.op).contains (.inst id) &&
    match i.op with
    | .br target _ => valueUsed allInsts target
    | _ => true

/-- A function type. The exporter writes it as `other`, with the name `fn (…) …`; it is only
behind a pointer (M20). -/
def isFnTy (t : Ty) : Bool := match t with | .other n => n.startsWith "fn (" | _ => false

/-- Why the C-ABI conversion does not cover a pointer to the function type `t`, if it does not: a
call through the converted pointer passes the values by the C calling convention and the declared
parameters only. Read from the exported signatures (`Func.fnTypes`), of `t` and of every function
type that its parameters and result reach without going through a named container; one without a
signature is not covered. -/
def Func.fnTyNotC? (f : Func) (t : TyId) : Option String := Id.run do
  let mut todo := [t]
  let mut seen : Std.HashSet TyId := {}
  while !todo.isEmpty do
    let id := todo.head!
    todo := todo.tail!
    if seen.contains id then continue
    seen := seen.insert id
    let some ty := f.types[id]? | return some "names an unknown type"
    match f.fnTypes.find? (·.ty == id) with
    | some sig =>
      if sig.cc == "auto" then return some "names a function type without a calling convention"
      if !sig.isC then return some "names a calling convention other than C's"
      if sig.varargs then return some "names a variadic parameter list"
      if sig.params.any (·.isNoalias) then return some "names a `noalias` parameter"
      if sig.ret.isNone || sig.params.any (fun p => p.isComptime || p.ty.isNone) then
        return some "names a comptime parameter"
      todo := (sig.params.filterMap (·.ty)).toList ++ sig.ret.toList ++ todo
    | none =>
      if isFnTy ty then
        return some s!"{if id == t then "has" else "names a function type that has"} no signature \
          in the export (`fn_types`); re-export with a compiler built from zig-patch"
      match ty with
      | .struct .. | .union .. | .enum .. => pure ()
      | _ => todo := (childTys ty).toList ++ todo
  return none

/-- The functions that an indirect call can call (M20), as `(function type name, function name)`:
the functions whose address the program takes, under their own type (the globals whose initial
value is a function), and under each type to which a bound extern call converts a pointer to them
(`Func.abiCalls`' `via`). -/
def fnRefs (funcs : Array Func) : Array (String × String) :=
  let taken := funcs.foldl (init := #[]) fun acc f => f.globals.foldl (init := acc) fun acc g =>
    match g.init, f.types[g.ty]? with
    | some (.func nm ..), some (.other tn) => if acc.contains (tn, nm) then acc else acc.push (tn, nm)
    | _, _ => acc
  funcs.foldl (init := taken) fun acc f => f.abiCalls.foldl (init := acc) fun acc c =>
    match c.via with
    | some tn => if acc.contains (tn, c.callee) then acc else acc.push (tn, c.callee)
    | none => acc

/-- `--io-model translated`: the functions that an `Io.VTable` literal of the program holds in a
slot without a contract (`ioSlotContracts`). The export's closure does not follow them (the cut
at the interface boundary, `scripts/fixture-exports.py` `io_vtable_cut`), so they have no AIR
file: each keeps its address (its function block), a call of the slot is rejected at its call
site (`checkIoSlotCall`), and an indirect call of its type that reaches the address anyway throws
`.illegal` (`FCtx.lowerCall`): never the environment's arm, whose contract would then be assumed
of a function of the program. -/
def ioCutFunctions (funcs : Array Func) : Array String :=
  funcs.foldl (init := #[]) fun acc f =>
    if f.ioModel != .translated then acc else
    f.globals.foldl (init := acc) fun acc g =>
      match f.types[g.ty]?, g.init with
      | some (.struct "Io.VTable" _ fields), some (.agg _ elems) =>
        (fields.zip elems).foldl (init := acc) fun acc ((slot, _), e) =>
          if ioSlotHasContract slot then acc else
          match e with
          | .ptrConst _ k _ =>
            match (f.globals[k]?).bind (·.init) with
            | some (.func name ..) => if acc.contains name then acc else acc.push name
            | _ => acc
          | _ => acc
      | _, _ => acc

/-- The function type name of the pointer type `ty`, if it points to a function. -/
def fnPtrTyName? (types : Array Ty) (ty : TyId) : Option String := do
  let .ptr _ _ c ← types[ty]? | none
  let child ← types[c]?
  unless isFnTy child do none
  let .other tn := child | none
  pure tn

/-- The alignment of the functions of `arch` (`fnAlign?`) for a pointer to a function; none for another type. -/
def fnPtrAlign? (types : Array Ty) (arch : String) (ty : TyId) : Option Nat :=
  if (fnPtrTyName? types ty).isSome then fnAlign? arch else none

/-- The alignment that the pointer type `ty` asserts of its address: the exported one, or that of
the functions of `arch` (`fnAlign?`) for a pointer to a function without `align`, which the export
gives none. `none` if it is not known. -/
def ptrAlign? (types : Array Ty) (layouts : Array Layout) (arch : String) (ty : TyId) : Option Nat :=
  match (layouts[ty]?).bind (·.ptrAlign) with
  | some a => some a
  | none => fnPtrAlign? types arch ty

/-- Does a type table have the type `t` whole? If only a signature names it, a container is an entry without its
fields and a pointer can lack its alignment (docs/air-json.md §Function types). The fuel is the nesting; a pointer
ends it. -/
def wholeTy (types : Array Ty) (layouts : Array Layout) : Nat → TyId → Bool
  | 0, _ => false
  | n + 1, t => match types[t]? with
    | some (.ptr ..) => (layouts[t]?.bind (·.ptrAlign)).isSome
    | some (.other _) | none => false
    | some ty => (childTys ty).all (wholeTy types layouts n)

/-- The result type of the function type `tn` in the type table of `f`, from its exported signature (`Func.fnTypes`).
There is none for the calling convention `auto`, or if the table does not have the type whole. -/
def Func.sigRet? (f : Func) (tn : String) : Option TyId :=
  ((f.fnTypes.find? fun (s : FnSig) => match f.types[s.ty]? with | some (.other n) => n == tn | _ => false).bind (·.ret)).filter
    (wholeTy f.types f.layouts (f.types.size + 1))

/-- `--io-model translated`: the slots of `Io.VTable` without a contract (`ioSlotContracts`),
each with its function type, as any translated function of the program declares the struct. An
indirect call of such a type whose callee is not read from a slot of `Io.VTable` (a slot's
function copied to a local, or passed to another function) is rejected (`programIssues`): the
slot check at the call site (`checkIoSlotCall`) cannot see where the pointer came from. -/
def ioUncontractedSlotTys (funcs : Array Func) : Array (String × String) :=
  funcs.foldl (init := #[]) fun acc f =>
    if f.ioModel != .translated then acc else
    f.types.foldl (init := acc) fun acc t => match t with
      | .struct "Io.VTable" _ fields => fields.foldl (init := acc) fun acc (slot, c) =>
        if ioSlotHasContract slot then acc else
        match fnPtrTyName? f.types c with
        | some tn => if acc.contains (slot, tn) then acc else acc.push (slot, tn)
        | none => acc
      | _ => acc

/-- The function type name of the indirect callee `id` (a pointer to a function). -/
def Func.calleeFnTy? (f : Func) (id : InstId) : Option String := do
  let i ← f.allInsts.find? (·.id == id)
  fnPtrTyName? f.types i.ty

/-- An indirect callee: an instruction, or a constant address (`ptrConst`). Every function
pointer resolves through the one table of address-taken functions (`fnRefs`), whatever its
origin (L11). -/
def Val.isIndirectCallee : Val → Bool
  | .inst _ | .ptrConst .. => true
  | _ => false

/-- The function type name of an indirect callee (`Val.isIndirectCallee`). -/
def Func.calleeValFnTy? (f : Func) (callee : Val) : Option String :=
  match callee with
  | .inst id => f.calleeFnTy? id
  | .ptrConst ty .. => fnPtrTyName? f.types ty
  | _ => none

/-- The C-ABI conversions that a call of `callee` in `f` can apply: a direct call's own, and
through a pointer those of every function with one. -/
def Func.abiCallsAt (f : Func) (callee : Val) : Array AbiCall :=
  match callee with
  | .func name .. => (AbiCall.of? f.abiCalls name).toArray
  | _ => match f.calleeValFnTy? callee with
    | some tn => f.abiCalls.filter (·.via == some tn)
    | none => #[]

/-- The functions that an indirect call in `f` can call (`fnRefs`). -/
def Func.indirectCallees (f : Func) (refs : Array (String × String)) : Array String :=
  f.allInsts.flatMap fun i => match i.op with
    | .call v _ => match f.calleeValFnTy? v with
      | some tn => refs.filterMap fun (t, nm) => if t == tn then some nm else none
      | none => #[]
    | _ => #[]

def Func.callees (f : Func) (refs : Array (String × String)) : Array String :=
  f.allInsts.filterMap (fun i => match i.op with
    | .call (.func nm false ..) _ => some nm
    | _ => none) ++ f.indirectCallees refs

/-- The functions of the program that a call of `callee` in `f` can run, all of them translated
(`translated`); `none` if it can run other code: an extern, modelled or missing callee, or the
environment of an open interface (`Func.openFnTys`). -/
def Func.callTargets? (f : Func) (refs : Array (String × String)) (translated : String → Bool)
    (callee : Val) : Option (Array String) := do
  let targets ← match callee with
    | .func name .. => some #[name]
    | _ => do
      let tn ← f.calleeValFnTy? callee
      if f.openFnTys.contains tn then none
      some (refs.filterMap fun (t, name) => if t == tn then some name else none)
  if targets.all translated then some targets else none

/-- The parameters `(function, index)` that some run may read: the function uses the parameter in
an instruction other than `dbg`, except as argument `k` of a call all of whose targets
(`Func.callTargets?`) leave their parameter `k` unread. The least such set, so a parameter that
recursive calls only pass around is unread. A `noalias` parameter counts as read
(`Noalias.analyze`), and so does an argument with a C-ABI conversion (`Func.abiCalls`), which
observes the value. -/
def readParams (funcs : Array Func) (refs : Array (String × String))
    (translated : String → Bool) : Std.HashSet (String × Nat) := Id.run do
  let mut read : Std.HashSet (String × Nat) := {}
  -- `(p, targets, k)`: parameter `p` is passed as argument `k` of a call of `targets`.
  let mut passed : Array ((String × Nat) × Array String × Nat) := #[]
  for f in funcs do
    let insts := f.allInsts
    let params : Std.HashMap InstId Nat := insts.foldl (init := {}) fun acc i => match i.op with
      | .arg k => acc.insert i.id k
      | _ => acc
    for k in f.noalias do read := read.insert (f.name, k)
    for i in insts do
      let (uses, args, targets) : Array Val × Array Val × Option (Array String) := match i.op with
        | .call callee args => (#[callee], args, f.callTargets? refs translated callee)
        | op => (valueOperands op ++ ptrOperands op, #[], none)
      let abi := match i.op with
        | .call callee _ => f.abiCallsAt callee
        | _ => #[]
      for v in uses do
        for a in v.insts do
          if let some p := params[a]? then read := read.insert (f.name, p)
      for (v, k) in args.zipIdx do
        for a in v.insts do
          if let some p := params[a]? then
            match v, targets, abi.any (·.param? k |>.isSome) with
            | .inst _, some targets, false => passed := passed.push ((f.name, p), targets, k)
            | _, _, _ => read := read.insert (f.name, p)
  -- Each round that changes `read` adds the parameter of an entry of `passed`.
  for _ in [:passed.size] do
    let next := passed.filter fun (p, targets, k) =>
      !read.contains p && targets.any fun t => read.contains (t, k)
    if next.isEmpty then return read
    read := next.foldl (fun read (p, _, _) => read.insert p) read
  return read

/-- The names of the functions in `funcs` that use memory: the local reasons, then every caller
of such a function, up to a fixpoint. -/
def memoryFunctions (funcs : Array Func) (externalMemory : Array String := #[]) : Array String := Id.run do
  let refs := fnRefs funcs
  let mut mem := externalMemory ++ funcs.filterMap fun f =>
    if f.usesMemoryLocally then some f.name else none
  -- A nonempty round adds a new source-function name. There are at most `funcs.size`
  -- such names, so every caller in the finite graph is included after these rounds.
  for _ in [:funcs.size] do
    let next := funcs.filterMap fun f =>
      if !mem.contains f.name && (f.callees refs).any mem.contains then some f.name else none
    if next.isEmpty then return mem
    mem := mem ++ next
  return mem

/-- `f` calls through a pointer of an open interface's function type (`Func.openFnTys`): the
call's last arm calls the environment (`docs/interfaces.md`). -/
def Func.hasOpenCall (f : Func) : Bool :=
  !f.openFnTys.isEmpty && f.allInsts.any fun i => match i.op with
    | .call v _ => (f.calleeValFnTy? v).any f.openFnTys.contains
    | _ => false

/-- `f` has a sync op itself: an atomic op, a call to `Thread.spawn`/`.join`, or a call into
the environment (`Func.hasOpenCall`: it can run any code, sync ops included). -/
def Func.syncLocally (f : Func) : Bool :=
  f.allInsts.any (fun i => (i.op.effectsIn f.ioModel).sync) || f.hasOpenCall

/-- The type of the operand `v` in `f`. -/
def Func.operandTy? (f : Func) (v : Val) : Option TyId :=
  match v with
  | .inst id => (f.allInsts.find? (·.id == id)).map (·.ty)
  | v => v.constTy?

/-- The instruction `i` of `f` is a step on state that other threads change and no race check
covers: a page mapping (`Effects.shared`), or a device event, which is an
access through a volatile pointer or a declared `asm`. The emitter puts a stop before each one in a
concurrent function (`FCtx.sharedMName`). An environment read counts whether it is declared or not:
the declaration is an option of the emission, and the class of a function must not depend on it. -/
def Func.sharedStepAt (f : Func) (i : Inst) : Bool :=
  let e := i.op.effectsIn f.ioModel
  e.shared || i.op.isDeviceAsm f.dialect.arch || i.op.isEnvReadAsm f.dialect.arch ||
  e.access.any fun (v, _) => (f.operandTy? v).any (volatilePtrTy f.types f.layouts)

/-- `f` has a step on shared state itself (`Func.sharedStepAt`). The call of a registry model is
one more (`concClosure`). -/
def Func.sharedLocally (f : Func) : Bool :=
  f.allInsts.any f.sharedStepAt

/-- The functions that the calls of `f` start as tasks: `Thread.spawn`, `Io.async`,
`Io.Group.async`. -/
def Func.tasks (f : Func) : Array String :=
  f.allInsts.filterMap fun i => match i.op with
    | .call (.func _ _ (some task)) _ => some task
    | _ => none

/-- The functions of the program that a call in `f` can run: its callees, and for a call into the
environment every function whose address the program takes, since the environment can hold the
address of any of them. -/
def Func.runs (f : Func) (refs : Array (String × String)) : Array String :=
  f.callees refs ++ if f.hasOpenCall then refs.map (·.2) else #[]

/-- The closure of `concFunctions`: `conc` are the concurrent functions found so far, `reached`
the other ones that concurrent code can reach. A round that is not the last one adds a source
function to one of the two, so `2 * funcs.size` rounds are enough. `models` are the registry
models: a call that can run one is a step on shared state. -/
def concClosure (funcs : Array Func) (models : Array String) (refs : Array (String × String)) :
    Nat → Array String → Array String → Array String
  | 0, conc, _ => conc
  | n + 1, conc, reached =>
    let run := funcs.flatMap fun f =>
      if conc.contains f.name || reached.contains f.name then f.runs refs else #[]
    let nextReached := funcs.filterMap fun f =>
      if !reached.contains f.name && run.contains f.name then some f.name else none
    let nextConc := funcs.filterMap fun f =>
      if !conc.contains f.name && ((f.callees refs).any conc.contains ||
          ((reached.contains f.name || nextReached.contains f.name) &&
            (f.sharedLocally || (f.callees refs).any models.contains)))
      then some f.name else none
    if nextReached.isEmpty && nextConc.isEmpty then conc
    else concClosure funcs models refs n (conc ++ nextConc) (reached ++ nextReached)

/-- The names of the concurrent functions in `funcs` (`Zig.ConcM`). The least set with

* every function with a sync op of its own (`Func.syncLocally`);
* every function with a step on shared state (`Func.sharedLocally`, or a call that can run one of
  the registry models `models`) that concurrent code can reach: a task (`Func.tasks`), a
  concurrent function, or a function that one of these can run (`Func.runs`, an indirect call
  through its type included). Without a stop before that step, the schedules in which another
  thread moves first are missing;
* every caller of a concurrent function.

A registry model counts whatever its declared `effects` are. It can read or change state that no
race check covers (the host, `Mem.host`), and `preserves` only says that it changes nothing: the
other threads change what it reads.

So a program without a sync op and without a task has none, and its allocations stay plain
`Zig.MemM` steps. A concurrent function also uses memory (`memoryOp`). -/
def concFunctions (funcs : Array Func) (models : Array String) : Array String :=
  let conc := funcs.filterMap fun f => if f.syncLocally then some f.name else none
  let tasks := funcs.flatMap fun f => f.tasks
  if conc.isEmpty && tasks.isEmpty then #[]
  else concClosure funcs models (fnRefs funcs) (2 * funcs.size) conc tasks

/-- The names of the functions in `funcs` that reach an OS primitive whose model takes the OS
environment (`OsFn.env`): the callers of such a primitive, then every caller of such a function
or spawner of such a task (`Thread.spawn`'s eager fallback runs the task in the caller), up to
a fixpoint. Each takes `[Zig.Os.HasEnv]` (`FCtx.extBinder`). -/
partial def envFunctions (funcs : Array Func) : Array String :=
  let refs := fnRefs funcs
  let reaches (f : Func) : Array String := f.callees refs ++ f.tasks
  let rec go (env : Array String) : Array String :=
    let next := funcs.filterMap fun f =>
      if !env.contains f.name && (reaches f).any env.contains then some f.name else none
    if next.isEmpty then env else go (env ++ next)
  go (funcs.filterMap fun f =>
    if f.allInsts.any (fun i => match i.op with
      | .call (.func name ..) _ => (osFn? name).any (·.env)
      | _ => false) then some f.name else none)

/-- The position of the args tuple of a call that spawns a thread: `Thread.spawn(config, f, args)`
(`f` is comptime), `Io.Group.async(g, io, f, args)`/`.concurrent`. -/
def ThreadFn.spawnArgs? : ThreadFn → Option Nat
  | .spawn => some 1
  | .groupAsync | .groupConcurrent => some 2
  | _ => none

/-- The position of the args tuple of any call that starts a task: a spawn (`spawnArgs?`) or
`Io.async(io, f, args)`. -/
def ThreadFn.taskArgs? : ThreadFn → Option Nat
  | .futureAsync => some 1
  | fn => fn.spawnArgs?

/-- The field types of the args tuple `v` of a call in `f`. -/
def Func.tupleFields? (f : Func) (v : Option Val) : Option (Array TyId) :=
  (v.bind fun v => match v with
    | .inst p => (f.allInsts.find? (·.id == p)).map (·.ty)
    | v => v.constTy?).bind fun t => match f.types[t]? with
      | some (.tuple fs) => some fs
      | _ => none

/-- The targets of `funcs` that the calls of `kinds` spawn: each function that such a call runs,
with all captured argument types in source order, in first-use order. -/
def callTargets (kinds : List ThreadFn) (funcs : Array Func) :
    Array (String × Func × Array TyId) :=
  funcs.foldl (init := #[]) fun acc f => f.allInsts.foldl (init := acc) fun acc i =>
    match i.op with
    | .call (.func name _ (some sf)) args =>
      if let some k := ((threadFn? name f.ioModel).filter kinds.contains).bind (·.spawnArgs?) then
        if acc.any (·.1 == sf) then acc else
        match f.tupleFields? (args[k]?) with
        | some fields => acc.push (sf, f, fields)
        | none => acc
      else acc
    | _ => acc

/-- The spawn targets of `funcs`: each function that a `Thread.spawn` runs (`callTargets`). -/
def spawnTargets : Array Func → Array (String × Func × Array TyId) := callTargets [.spawn]

/-- The group targets of `funcs`: each function that a task of an `Io.Group` runs (`callTargets`).
They are separate from `spawnTargets`: the task also leaves its group. -/
def groupTargets : Array Func → Array (String × Func × Array TyId) :=
  callTargets [.groupAsync, .groupConcurrent]

/-- The future targets of `funcs`: each function that an `Io.async` runs, with its captured
argument types in source order and the call's `Io.Future` result type, in first-use order
(`docs/futures.md`). They are separate from `spawnTargets`: the task writes its result. -/
def futureTargets (funcs : Array Func) : Array (String × Func × Array TyId × TyId) :=
  funcs.foldl (init := #[]) fun acc f => f.allInsts.foldl (init := acc) fun acc i =>
    match i.op with
    | .call (.func name _ (some sf)) args =>
      if threadFn? name f.ioModel == some .futureAsync then
        if acc.any (·.1 == sf) then acc else
        match f.tupleFields? (args[1]?), f.types[i.ty]? with
        | some fields, some (.future r) => acc.push (sf, f, fields, r)
        | _, _ => acc
      else acc
    | _ => acc

end Air2Lean
