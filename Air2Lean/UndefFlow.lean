import Air2Lean.Check

/-!
# Values with undefined parts

Zig lets a function return, pass, store and copy a value of which a part is `undefined`:
`return .{ .len = 0, .buf = undefined }`. Such a value is no Lean value of its type. The translation
carries it as its bytes, `Zig.Bytes T` (`ZigLean/Mem/RawValue.lean`): a copy keeps the undefined
bytes, and a read of a part decodes that part. `apply` finds these values over the whole program and
writes them to `Func.raw`, which the memory analysis (`undefAllocs`), the program check
(`undefValueIssues`) and the emitter read.

**Which values.** A forward walk of every body follows the bytes that are *known undefined* on some
path (`Ranges`): those of an `undefined` constant or store, in the value or the local, until a write
that can reach them. A value with such bytes is carried as bytes. Everything else keeps its Lean
type: in `var out: [32]u8 = undefined; fill(&out); return out;` the array may be written, so `out` is
decoded, and undefined bytes that are still there throw `.unspecified`. A loop is taken to do the
writes of its body, so a local that a loop fills is decoded too.

**A loaded array of which only items are read.** Zig 0.14.1 and 0.15.2 lower `a[i]` of a local array
to a `load` of the array and an `array_elem_val`: in `var w: [64]u32 = undefined;` with a loop that
computes `w[i]` from `w[i - 16]`, the `load` meets items that are still undefined and that nothing
uses. For such a `load` (`itemLoads`) an undefined byte that *may* be left is enough (`.unset`): the
array is carried as bytes, and the item is decoded where it is read.

**Which uses.** A value is carried as bytes only if each of its uses can take bytes (`useOk`): a
copy (`ret`, a block result, a `store`, an argument, an optional, error union or aggregate made of
it) or the read of a part. A part without parts of its own (an integer, a pointer, a vector) is
decoded where it is read. Otherwise the value is decoded where it is made, as every value was
before, and an `undefined` constant is rejected (`undefValueIssues`).

The analysis chooses a representation; no theorem depends on its precision. A value that it misses
is decoded, and one that it finds without need has defined bytes only. The meaning of either is the
library's.
-/

namespace Air2Lean

namespace UndefFlow

/-! ## Byte ranges -/

/-- Byte ranges `(offset, size)`: sorted, not empty, with a gap between any two. -/
abbrev Ranges := Array (Nat × Nat)

def norm (rs : Ranges) : Ranges :=
  ((rs.filter (·.2 != 0)).qsort (·.1 < ·.1)).foldl (init := #[]) fun acc (o, n) =>
    match acc.back? with
    | some (o', n') =>
      if o ≤ o' + n' then acc.pop.push (o', Nat.max (o' + n') (o + n) - o') else acc.push (o, n)
    | none => #[(o, n)]

def union (a b : Ranges) : Ranges := norm (a ++ b)

def minus (a b : Ranges) : Ranges :=
  norm <| b.foldl (init := a) fun a (o, n) => a.flatMap fun (o', n') =>
    let start := Nat.max o' (o + n)
    #[(o', Nat.min (o' + n') o - o'), (start, o' + n' - start)]

/-- The part of `a` in the `size` bytes at `off`, from `off`. -/
def within (a : Ranges) (off size : Nat) : Ranges :=
  norm <| a.map fun (o, n) =>
    let start := Nat.max o off
    (start - off, Nat.min (o + n) (off + size) - start)

def shift (a : Ranges) (off : Nat) : Ranges := a.map fun (o, n) => (off + o, n)

/-- `a` in some item of `stride` bytes. -/
def inItem (a : Ranges) (stride : Nat) : Ranges :=
  norm <| a.flatMap fun (o, n) =>
    if stride == 0 then #[] else if n ≥ stride then #[(0, stride)] else
    let s := o % stride
    #[(s, Nat.min n (stride - s)), (0, s + n - stride)]

/-! ## Places -/

/-- A pointer into a local: `size` bytes at `off` of the `alloc` `root`. `ty`: it points to that
part, of this type; `none`: somewhere into these bytes. -/
structure Place where
  root : InstId
  off : Nat
  size : Nat
  ty : Option TyId

/-- The facts about one function that the walk reads. -/
structure Ctx where
  f : Func
  index : OperandTypes
  places : Std.HashMap InstId Place
  /-- The allocs that are byte locals, and those that are stack blocks. -/
  byteLocals : Array InstId
  escaping : Array InstId
  itemLoads : Std.HashSet InstId
  /-- The function uses memory: only there can a value with a pointer be bytes. -/
  mem : Bool
  /-- The function can return bytes. -/
  retOk : Bool
  /-- The functions that a call runs, all of them translated (`Func.callTargets?`), and those that an
  indirect call can run besides other code. -/
  targets : Val → Option (Array String)
  known : Val → Array String

def Ctx.errBits (c : Ctx) : Nat := c.f.dialect.errorSetBits

def Ctx.size? (c : Ctx) (t : TyId) : Option Nat :=
  (modelLayout c.f.types c.f.layouts t c.errBits).toOption.map (·.1)

def Ctx.sizeOf (c : Ctx) (t : TyId) : Nat := (c.size? t).getD 0

/-- A value of type `t` can be carried as bytes. -/
def Ctx.tyOk (c : Ctx) (t : TyId) : Bool :=
  !uninhabitedTy c.f.types t && (c.mem || !hasPtr c.f.types t) &&
    (checkMemTy "" c.f.types c.f.layouts 0 t c.errBits).toBool

/-- A read of a value of type `t` can be carried as bytes: `t` has parts. A read of any other type
is a read of its bytes: it decodes them, and undefined ones throw `.unspecified`. -/
def Ctx.hasParts (c : Ctx) (t : TyId) : Bool :=
  let types := c.f.types
  let layouts := c.f.layouts
  (fieldPart? types layouts c.errBits t 0).isSome || (itemPart? types layouts t).isSome ||
    (flaggedOptional? types layouts t).isSome || (errUnionPart? types layouts c.errBits t).isSome

def Ctx.place? (c : Ctx) (v : Val) : Option Place :=
  match v with
  | .inst x => c.places[x]?
  | _ => none

/-- The size of the host integer of the pointer type `ptr`: 0 unless it is a bit-pointer. -/
def hostSize (f : Func) (ptr : TyId) : Nat := (f.layouts[ptr]?.map (·.hostSize)).getD 0

/-- The pointer types through which the walk follows an access: no device access and no
bit-pointer. -/
def plainAccess (f : Func) (ptr : TyId) : Bool :=
  (ptrChild f.types ptr).isSome && !volatilePtrTy f.types f.layouts ptr &&
    hostSize f ptr == 0

/-- Every pointer of `f` into one of its locals. -/
def places (f : Func) (insts : Array Inst) (sizeOf : TyId → Nat) (errBits : Nat) :
    Std.HashMap InstId Place :=
  insts.foldl (init := {}) fun acc i =>
    let base? (v : Val) : Option Place := match v with
      | .inst b => acc[b]?
      | _ => none
    let into (b : Val) (part : TyId → Option (TyId × Nat)) : Std.HashMap InstId Place :=
      match base? b with
      | none => acc
      | some p =>
        let exact := do
          guard (hostSize f i.ty == 0)
          let (t, o) ← part (← p.ty)
          some { p with off := p.off + o, size := sizeOf t, ty := some t }
        acc.insert i.id (exact.getD { p with ty := none })
    let payload (b : Val) := into b fun t =>
      (errUnionPart? f.types f.layouts errBits t).map fun (c, _, _, po, _) => (c, po)
    match i.op with
    | .alloc => match ptrChild f.types i.ty with
      | some t => acc.insert i.id { root := i.id, off := 0, size := sizeOf t, ty := some t }
      | none => acc
    | .fieldPtr b k => into b (fieldPart? f.types f.layouts errBits · k)
    | .elemPtr b (.int _ k) => into b fun t => do
      let (c, n, stride) ← itemPart? f.types f.layouts t
      if 0 ≤ k && k < n then some (c, k.toNat * stride) else none
    | .optPayloadPtr _ b => into b fun t => match f.types[t]? with
      | some (.optional c) => some (c, 0)
      | _ => none
    | .errPayloadPtr _ b | .tryPtr b _ => payload b
    | .bitcast _ b => into b fun t =>
      (ptrChild f.types i.ty).bind fun t' => if f.types[t]? == f.types[t']? then some (t, 0) else none
    | op => match op.effects.derives with
      | some b => into b fun _ => none
      | none => acc

/-- The bytes of locals that `i` can write, as `(alloc, range)`: those a pointer that it stores
through names, and those a pointer that it hands on (an argument, a stored pointer) names, unless
the pointer is `const`. -/
def Ctx.writes (c : Ctx) (i : Inst) : Array (InstId × Nat × Nat) :=
  let range (v : Val) : Array (InstId × Nat × Nat) :=
    ((c.place? v).map fun p => (p.root, p.off, p.size)).toArray
  let part (v : Val) (part : TyId → Option (Nat × Nat)) : Array (InstId × Nat × Nat) :=
    match c.place? v with
    | some p => match p.ty.bind part with
      | some (o, n) => #[(p.root, p.off + o, n)]
      | none => #[(p.root, p.off, p.size)]
    | none => #[]
  let isConst (v : Val) : Bool := match (c.index.valTy? v).bind (c.f.types[·]?) with
    | some (.ptr _ isConst _) => isConst
    | _ => false
  match i.op with
  | .optPayloadPtr true p => part p fun t =>
    (flaggedOptional? c.f.types c.f.layouts t).map fun payload => (c.sizeOf payload, 1)
  | .errPayloadPtr true p => part p fun t =>
    (errUnionPart? c.f.types c.f.layouts c.errBits t).map fun (_, _, _, _, eo) =>
      (eo, Zig.errCodeSize c.errBits)
  | .setUnionTag p _ => part p fun t => match c.f.types[t]? with
    | some (.union _ _ (some tag) fields) =>
      (unionOffsets c.f.types c.f.layouts tag (fields.map (·.2)) c.errBits).map fun (to, _) =>
        (to, c.sizeOf tag)
    | _ => none
  | op =>
    let e := op.effects
    let handedOn := if c.places.contains i.id then #[] else
      e.values.filter fun v => !isConst v && !e.access.any (·.1 == v)
    (e.access.filter (!·.2 matches .load)).flatMap (range ·.1) ++ handedOn.flatMap range

/-! ## The walk -/

/-- Which undefined bytes of a local: those that no write since can have reached (`known`), or those
that no `store` since has surely written (`unset`: a call, a loop or a pointer to some item may
have). -/
inductive Track where
  | known
  | unset
  deriving BEq

/-- What is known at one point: the undefined bytes of each local. `none`: no path reaches it. -/
abbrev Locals := Option (Array ((InstId × Track) × Ranges))

def Locals.get (l : Locals) (a : InstId × Track) : Ranges :=
  ((l.getD #[]).find? (·.1 == a)).map (·.2) |>.getD #[]

def Locals.set (l : Locals) (a : InstId × Track) (rs : Ranges) : Locals :=
  l.map fun xs => let xs := xs.filter (·.1 != a); if rs.isEmpty then xs else xs.push (a, rs)

def Locals.join (a b : Locals) : Locals :=
  match a, b with
  | none, x | x, none => x
  | some _, some ys => ys.foldl (init := a) fun acc (r, rs) => acc.set r (union (acc.get r) rs)

/-- What the walk found in one function: the values carried as bytes with their undefined bytes, those of the
result, of the arguments, and the locals that receive such a value. -/
structure Found where
  vals : Std.HashMap InstId Ranges := {}
  ret : Option Ranges := none
  args : Array (String × Nat × Ranges) := #[]
  locals : Array InstId := #[]
  deriving Inhabited

structure State extends Found where
  mem : Locals := some #[]
  /-- The state at each `br` to a block that is being walked. -/
  exits : Std.HashMap InstId Locals := {}

/-- What the whole program determines: the functions that return bytes and the parameters that are
bytes, with their undefined bytes, and the locals of each function that receive such a value. -/
structure Tables where
  rets : Std.HashMap String Ranges := {}
  params : Std.HashMap (String × Nat) Ranges := {}
  locals : Std.HashMap String (Array InstId) := {}

abbrev M := ReaderT (Ctx × Tables × Std.HashSet InstId × (String → Nat → Bool)) (StateM State)

/-- The undefined bytes of `v`: a value carried as bytes, or a constant with undefined parts. -/
def known (v : Val) : M (Option Ranges) := do
  let (c, _) ← read
  match v with
  | .inst x => return (← get).vals[x]?
  | v =>
    if !v.hasUndefExcept c.f.admitsUndefPtr then return none
    let parts := do undefParts c.f.dialect c.f.types c.f.layouts (← c.index.valTy? v) v
    return some (norm ((parts.getD #[]).map fun p => (p.off, p.size)))

/-- `known`, if a copy of `v` has to be carried as bytes: always for a constant, and for a value if
some byte of it is undefined. -/
def flowing (v : Val) : M (Option Ranges) := do
  match v, ← known v with
  | .inst _, some rs => return if rs.isEmpty then none else some rs
  | _, r => return r

/-- The value of `x`, of type `ty`, is carried as bytes, `rs` of them undefined. -/
def setVal (x : InstId) (ty : TyId) (rs : Ranges) : M Unit := do
  let (c, _, decoded, _) ← read
  if !decoded.contains x && c.tyOk ty then
    modify fun s => { s with vals := s.vals.insert x (union (s.vals[x]?.getD #[]) rs) }

/-- `x` is a part of the value `a`, carried as bytes: `part` of the bytes known undefined in `a`. -/
def setPart (x : InstId) (ty : TyId) (a : Val) (part : Ranges → Ranges) : M Unit := do
  let (c, _) ← read
  if c.hasParts ty then
    if let some rs ← known a then
      let rs := part rs
      if !rs.isEmpty then setVal x ty rs

/-- The bytes at the place `p` that a load of the whole type `ty` copies. -/
def loadKnown (p : Val) (ty : TyId) : M (Option Ranges) := do
  let (c, _) ← read
  let some pl := c.place? p | return none
  if pl.ty.isNone || !((c.index.valTy? p).any (plainAccess c.f)) then return none
  let rs := within ((← get).mem.get (pl.root, .known)) pl.off (c.sizeOf ty)
  if c.byteLocals.contains pl.root then
    -- The bytes of a whole byte local are at hand.
    return if p.isInst pl.root || c.hasParts ty && !rs.isEmpty then some rs else none
  return if c.escaping.contains pl.root && c.hasParts ty && !rs.isEmpty then some rs else none

/-- A load through `p` can meet a byte of a local that is still undefined. -/
def loadUnset (p : Val) : M Bool := do
  let (c, _) ← read
  let some pl := c.place? p | return false
  return (c.byteLocals.contains pl.root || c.escaping.contains pl.root) &&
    (c.index.valTy? p).any (plainAccess c.f) &&
    !(within ((← get).mem.get (pl.root, .unset)) pl.off pl.size).isEmpty

/-- The bytes `ranges` of locals are written: they leave the undefined bytes `track`. -/
def write (track : Track) (ranges : Array (InstId × Nat × Nat)) : M Unit :=
  modify fun s =>
    let mem := ranges.foldl (init := s.mem) fun mem (a, o, n) =>
      mem.set (a, track) (minus (mem.get (a, track)) #[(o, n)])
    { s with mem }

/-- One instruction, without its bodies. -/
def step (i : Inst) : M Unit := do
  let (c, tables, _, paramOk) ← read
  let types := c.f.types
  let layouts := c.f.layouts
  write .known (c.writes i)
  match i.op with
  | .arg k => if let some rs := tables.params[(c.f.name, k)]? then setVal i.id i.ty rs
  | .load p =>
    if let some rs ← loadKnown p i.ty then setVal i.id i.ty rs
    else if c.itemLoads.contains i.id && (← loadUnset p) then setVal i.id i.ty #[]
  | .retLoad p =>
    if c.retOk && c.tyOk c.f.ret then
      if let some rs ← loadKnown p c.f.ret then
        modify fun s => { s with
          vals := s.vals.insert i.id rs, ret := some (union (s.ret.getD #[]) rs) }
  | .store p v =>
    let rs? ← flowing v
    if let some pl := c.place? p then
      if pl.ty.isSome then write .unset #[(pl.root, pl.off, pl.size)]
    if let some rs := rs? then
      if let some pl := c.place? p then
        if pl.ty.isSome then
          for key in [(pl.root, Track.known), (pl.root, .unset)] do
            modify fun s => { s with mem := s.mem.set key (union (s.mem.get key) (shift rs pl.off)) }
        if v matches .inst _ then
          modify fun s => if s.locals.contains pl.root then s else { s with locals := s.locals.push pl.root }
  | .ret v =>
    if c.retOk && c.tyOk c.f.ret then
      if let some rs ← known v then modify fun s => { s with ret := some (union (s.ret.getD #[]) rs) }
  | .br t v => if let some rs ← flowing v then setVal t (← blockTy t) rs
  | .structFieldVal a k =>
    if let some (_, o) := (c.index.valTy? a).bind (fieldPart? types layouts c.errBits · k) then
      setPart i.id i.ty a (within · o (c.sizeOf i.ty))
  | .optPayload a => setPart i.id i.ty a (within · 0 (c.sizeOf i.ty))
  | .errPayload a | .«try» a _ =>
    if let some (_, _, _, po, _) := (c.index.valTy? a).bind (errUnionPart? types layouts c.errBits) then
      setPart i.id i.ty a (within · po (c.sizeOf i.ty))
  | .arrayElemVal a k =>
    if let some (_, _, stride) := (c.index.valTy? a).bind (itemPart? types layouts) then
      setPart i.id i.ty a fun rs => match k with
        | .int _ k => within rs (k.toNat * stride) (c.sizeOf i.ty)
        | _ => inItem rs stride
  | .call callee args =>
    if let some targets := c.targets callee then
      for (a, k) in args.zipIdx do
        if let some rs ← flowing a then
          for name in targets do
            if paramOk name k then modify fun s => { s with args := s.args.push (name, k, rs) }
    let rets := (c.known callee).filterMap (tables.rets[·]?)
    if !rets.isEmpty then setVal i.id i.ty (rets.foldl union #[])
  | op =>
    if let some v := op.madeValue? i.ty then
      -- The undefined parts of the constants in it, and those of the values.
      let mut any := v.hasUndefExcept c.f.admitsUndefPtr
      let mut rs := norm (((undefParts c.f.dialect types layouts i.ty v).getD #[]).map fun p => (p.off, p.size))
      for (x, _, o) in (madeParts? types layouts c.errBits v).getD #[] do
        if let some r ← flowing (.inst x) then
          any := true
          rs := union rs (shift r o)
      if any then setVal i.id i.ty rs
where
  blockTy (t : InstId) : M TyId := do
    let (c, _) ← read
    return (c.index.instructions[t]?).getD c.f.types.size

/-- A body, in order. The state after a block is that of its `br`s. -/
partial def walk (body : Array Inst) : M Unit := do
  let (c, _) ← read
  for i in body do
    step i
    let mem := (← get).mem
    match i.op.effects.control with
    | .next => pure ()
    | .block inner =>
      walk inner
      modify fun s => { s with mem := (s.exits[i.id]?).getD none, exits := s.exits.erase i.id }
    | .«try» inner =>
      walk inner
      modify fun s => { s with mem }
    | .branch bodies =>
      for b in bodies do
        modify fun s => { s with mem }
        walk b
      modify fun s => { s with mem := none }
    | .loop bodies =>
      -- The loop is taken to do its writes.
      write .known ((bodies.flatMap fun b => b.foldl flattenInst #[]).flatMap c.writes)
      let mem := (← get).mem
      for b in bodies do
        modify fun s => { s with mem }
        walk b
      modify fun s => { s with mem := none }
    | .br t =>
      modify fun s => { s with
        exits := s.exits.insert t (((s.exits[t]?).getD none).join s.mem), mem := none }
    | .repeat _ | .dispatch _ | .exit => modify fun s => { s with mem := none }

/-! ## Uses -/

/-- The use `u` of the value of `x`, carried as bytes, takes bytes. `vals`: the values carried as
bytes; `argOk`: a parameter that is bytes or that no function reads. -/
def Ctx.useOk (c : Ctx) (vals : Std.HashMap InstId Ranges) (retRaw : Bool)
    (argOk : String → Nat → Bool) (x : InstId) (u : Inst) : Bool :=
  let types := c.f.types
  let layouts := c.f.layouts
  let xty := (c.index.instructions[x]?).getD types.size
  let isX (v : Val) : Bool := v.isInst x
  match u.op with
  | .dbg .. => true
  | .structFieldVal a k => isX a && (fieldPart? types layouts c.errBits xty k).isSome
  | .isNull a | .isNonNull a | .optPayload a => isX a && (flaggedOptional? types layouts xty).isSome
  | .isErr a | .isNonErr a | .errPayload a | .errCode a =>
    isX a && (errUnionPart? types layouts c.errBits xty).isSome
  | .«try» a _ => isX a && (errUnionPart? types layouts c.errBits xty).isSome
  | .unionTag a => isX a && match types[xty]? with
    | some (.union _ _ (some tag) fields) => (unionOffsets types layouts tag (fields.map (·.2)) c.errBits).isSome
    | _ => false
  | .arrayElemVal a k => isX a && !isX k && (itemPart? types layouts xty).isSome
  | .store p v => isX v && !isX p && (c.index.valTy? p).any fun pty =>
    plainAccess c.f pty && ((ptrChild types pty).bind (types[·]?)) == types[xty]? &&
      match c.place? p with
      | some pl => c.byteLocals.contains pl.root || c.escaping.contains pl.root
      | none => true
  | .ret v => isX v && retRaw
  | .br t v => isX v && vals.contains t
  | .call callee args => !isX callee && (c.targets callee).any fun targets =>
    args.zipIdx.all fun (a, k) => !isX a || targets.all (argOk · k)
  | op => vals.contains u.id && ((op.madeValue? u.ty).bind (madeParts? types layouts c.errBits)).isSome

/-! ## The program -/

/-- A constant operand of `f` with an undefined part: without one, and without a value from another
function, `f` has no value to carry as bytes. -/
private def hasUndefined (insts : Array Inst) : Bool :=
  insts.any fun i => (placeOperands i.op).any (·.hasUndefExcept fun _ => false)

/-- The `load`s of `insts` of which only items are read: each use is an `array_elem_val` or debug
information. -/
private def itemLoads (insts : Array Inst) : Std.HashSet InstId := Id.run do
  let mut items : Std.HashSet InstId := {}
  let mut others : Std.HashSet InstId := {}
  for u in insts do
    for x in (placeOperands u.op).flatMap Val.insts do
      match u.op with
      | .dbg .. => pure ()
      | .arrayElemVal a k => if a.isInst x && !k.isInst x then items := items.insert x else others := others.insert x
      | _ => others := others.insert x
  return .ofArray ((insts.filter fun i => i.op matches .load _).map (·.id) |>.filter fun x =>
    items.contains x && !others.contains x)

/-- The functions of `funcs` whose signature code outside them fixes: the target of a thread or a
task, of a call with a C-ABI conversion, or of a function pointer that the environment of an open
interface can have (`Func.openFnTys`). `refs`: `fnRefs`. -/
private def fixedSignature (funcs : Array Func) (refs : Array (String × String)) : Std.HashSet String :=
  .ofArray <| (spawnTargets funcs ++ groupTargets funcs).map (·.1) ++ (futureTargets funcs).map (·.1) ++
    funcs.flatMap fun f => f.abiCalls.map (·.callee) ++
      (refs.filter fun (tn, _) => f.openFnTys.contains tn).map (·.2)

/-- `funcs` with the values that they carry as bytes (`Func.raw`). `modelled`: the symbols with a
registry model. -/
partial def apply (funcs : Array Func) (modelled : String → Bool := fun _ => false) : Array Func := Id.run do
  let insts := funcs.map (·.allInsts)
  let sources := insts.map hasUndefined
  if !sources.contains true then return funcs
  let refs := fnRefs funcs
  let fixed := fixedSignature funcs refs
  let byName : Std.HashMap String Func := funcs.foldl (fun m f => m.insert f.name f) {}
  let translated (n : String) : Bool := match byName[n]? with
    | some f => !modelled n && !modelledStdFn n f.ioModel && !ownerCheckedUnlocks.contains n
    | none => false
  let read := readParams funcs refs translated
  let mem : Std.HashSet String := .ofArray (memoryFunctions funcs)
  let callees := funcs.map fun f => dedup (f.callees refs)
  let ctxOf (f : Func) (j : Nat) (locals : Array InstId) : Ctx :=
    let f := { f with raw := { locals } }
    let c : Ctx := {
      f, index := f.operandTypes, places := {}
      byteLocals := byteLocals f, escaping := escapingAllocs f, itemLoads := itemLoads insts[j]!,
      mem := mem.contains f.name,
      retOk := !fixed.contains f.name && translated f.name
      targets := f.callTargets? refs translated
      known := fun callee => match callee with
        | .func n .. => #[n]
        | _ => ((f.calleeValFnTy? callee).map fun tn =>
            (refs.filter (·.1 == tn)).map (·.2)).getD #[] }
    { c with places := places f insts[j]! c.sizeOf c.errBits }
  -- `decoded`: the values of each function that a use cannot take as bytes; `noParams`: the
  -- parameters among them. Both only grow, and the tables are built anew from them.
  let mut decoded : Array (Std.HashSet InstId) := funcs.map fun _ => {}
  let mut noParams : Std.HashSet (String × Nat) := {}
  let mut tables : Tables := {}
  let mut ctxs : Std.HashMap Nat Ctx := {}
  let mut found : Array Found := funcs.map fun _ => {}
  repeat
    let paramOk (n : String) (k : Nat) : Bool :=
      translated n && !fixed.contains n && !noParams.contains (n, k) && read.contains (n, k) &&
        !((byName[n]?).any (·.noalias.contains k))
    -- The least tables.
    let mut changed := false
    for h : j in [0:funcs.size] do
      let f := funcs[j]
      let active := sources[j]! || callees[j]!.any tables.rets.contains ||
        (Array.range f.params.size).any fun k => tables.params.contains (f.name, k)
      if !active then continue
      let c := match ctxs[j]? with
        | some c => c
        | none => ctxOf f j ((tables.locals[f.name]?).getD #[])
      ctxs := ctxs.insert j c
      let ((), s) := (walk f.body).run (c, tables, decoded[j]!, paramOk) |>.run {}
      found := found.set! j s.toFound
      if let some rs := s.ret then
        let rs := union ((tables.rets[f.name]?).getD #[]) rs
        if tables.rets[f.name]? != some rs then
          tables := { tables with rets := tables.rets.insert f.name rs }
          changed := true
      for (n, k, rs) in s.args do
        let rs := union ((tables.params[(n, k)]?).getD #[]) rs
        if tables.params[(n, k)]? != some rs then
          tables := { tables with params := tables.params.insert (n, k) rs }
          changed := true
      let old := (tables.locals[f.name]?).getD #[]
      let new := s.locals.filter (!old.contains ·)
      if !new.isEmpty then
        tables := { tables with locals := tables.locals.insert f.name (old ++ new) }
        ctxs := ctxs.erase j
        changed := true
    if changed then continue
    -- The values with a use that cannot take bytes.
    let argOk (n : String) (k : Nat) : Bool :=
      tables.params.contains (n, k) || (translated n && !read.contains (n, k))
    let mut more := false
    for h : j in [0:funcs.size] do
      let some c := ctxs[j]? | continue
      let vals := found[j]!.vals
      let bad := insts[j]!.foldl (init := #[]) fun bad u =>
        ((placeOperands u.op).flatMap Val.insts).foldl (init := bad) fun bad x =>
          if vals.contains x && !bad.contains x && !c.useOk vals (tables.rets.contains funcs[j].name) argOk x u
          then bad.push x else bad
      for x in bad do
        more := true
        decoded := decoded.modify j (·.insert x)
        if let some i := insts[j]!.find? (·.id == x) then
          if let .arg k := i.op then noParams := noParams.insert (funcs[j].name, k)
    if !more then break
    tables := {}
    ctxs := {}
    found := funcs.map fun _ => {}
  return funcs.zipIdx.map fun (f, j) =>
    if !ctxs.contains j then f else
    let vals := found[j]!.vals
    { f with raw := {
        insts := (insts[j]!.map (·.id)).filter vals.contains
        locals := (tables.locals[f.name]?).getD #[]
        params := (Array.range f.params.size).filter fun k => tables.params.contains (f.name, k)
        ret := tables.rets.contains f.name
        callees := callees[j]!.filter tables.rets.contains
        args := callees[j]!.flatMap fun n =>
          (Array.range (((byName[n]?).map (·.params.size)).getD 0)).filterMap fun k =>
            if tables.params.contains (n, k) then some (n, k) else none } }
where
  dedup (xs : Array String) : Array String :=
    xs.foldl (init := #[]) fun acc x => if acc.contains x then acc else acc.push x

end UndefFlow

/-- `apply`, with the per-function checks run again on every function that has such a value: its
locals can now be stack blocks. -/
def carryUndefined (funcs : Array Func) (modelled : String → Bool := fun _ => false)
    (device : Option DeviceContract := none) : Except String (Array Func) := do
  let funcs := UndefFlow.apply funcs modelled
  for f in funcs do
    if f.raw != {} then check f device
  return funcs

end Air2Lean
