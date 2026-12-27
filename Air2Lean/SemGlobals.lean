import Air2Lean.Sem
import ZigLean.Conc.Tls

/-!
# The memory at program start

The memory at program start has one block per global of the program (`withGlobals`), and a pointer
constant into a global is a pointer into its block (`Sem.operand`). Which globals have a block, their
order and their alignment are the program's block table (`assignGlobalBlocks`,
`Air2Lean/Program.lean`), which the emitter's `mem0` is built on too: AIR bookkeeping that the two
sides share. Everything else is the interpreter's own.

**Initial values.** The bytes of a block are the global's initial value, part by part (`constBytes`):
each part through the memory dictionary of its type (`itemEnc?`, the one loads and stores use), put
together by the dictionary of the type around it (`structEncOf`, `arrayEnc`, `optEncOf`, `errUnionEncOf`,
`unionEncOf`, …), so no layout is restated here. Two things have no `Value`, so they are bytes at once:

* an `undefined` part, at any depth, is undefined bytes, or undefined bits in a packed struct, packed
  union or bit-packed vector; the parts around it (an optional's flag, a union's tag) are defined;
* a NaN constant has its exact bits, which the dictionary of a float leaves undefined because an
  operation's NaN has none. As in the generated code, only a NaN that is the value itself, an array item
  or a field of a struct or tuple: elsewhere its bits stay undefined (an over-approximation).

A function is one undefined byte, so that a pointer to it has a block: the address of `f` is
`Value.ptr ⟨some b, 0⟩` for the block `b` of `f`'s global (`Program.funcOfBlock?` is the way back).

**Kinds.** A `var` is a writable block (`.global`), every other global read-only (`.constGlobal`: a store
to it is illegal behaviour, `Zig.store`). Two unnamed constants share a block when their bytes and their
types' alignments are equal, where the emitter compares the terms it writes (with their types), and two
without bytes when they are the same constant of one function. A partition that differs from the emitter's moves
later blocks, so a disagreement on an address shows it, and a certificate compares the two tables first
(`withBlocks`, `Air2Lean/Certificate.lean`).

**`extern` globals.** The initial value of one is the environment's (`ExtInit`, the generated
`ExternInit`): any value of its type, encoded through its type's dictionary, and any external storage
that a pointer in it can point into, as blocks after the program's. No external code writes these during
the run (EXT-06). A memory at program start exists only for an environment that gives each `extern`
global a value of its type (`Start.mem`).

**`threadlocal` globals.** The block of one is the main thread's instance, and its number the key that
`runtime_nav_ptr` looks up (`Zig.tlsPtr`, `Global.tlsKey`). Every thread that the program spawns makes
its own instances from the same initial bytes (`threadStorage`, `Zig.ConcM.tlsThread`). A constant has one value
in every thread, so a pointer constant into such a global has none (`Global.block` is `none`).

**No encoding.** A global whose initial value has no bytes here (a part whose type has no dictionary, or
of another type than its place) keeps its place in the block table as undefined bytes, but no pointer to
it has a value (`Global.block`, `Global.tlsKey` are `none`): a use of its address is stuck, and so are the
globals whose initial values point into it. The rest of the program is not affected. There is no memory at
program start at all, and no global has a block, for unnamed constants that point into each other in a cycle
(`Func.constOrder`; `Check` rejects them too).

After the globals come the names that `@tagName` and `@errorName` give (`tagNameOf`, `errorNameOf`): a
read-only block per name, its bytes and a 0. Which names there are and their order is the program's table
too (`assignNameBlocks`); `Func.nameBlocks` gives the blocks to the interpreter.
-/

namespace Air2Lean.Sem

open Zig

/-! ## The bytes of a constant -/

/-- The dictionary `e` for a part whose bytes are known already: they are the value (`Value.bytes`). -/
@[instance_reducible] def carry (e : Zig.Enc Value) : Zig.Enc Value :=
  { e with encode := fun
    | .bytes bs => (Zig.Raw.ofArray e.size bs).toArray
    | _ => Array.replicate e.size .undef }

/-- The constant's own type `t'` is the type `t` of its place, possibly under another id. -/
def sameTy (f : Func) (t' t : TyId) : Bool := t' == t || f.types[t']? == f.types[t]?

/-- The pointer constant `v`: into a global's block, address zero of a nullable pointer, or an integer's
address, which has no block. -/
def ptrInit (f : Func) (blockOf : Nat → Option Nat) : Val → Option Zig.Ptr
  | .ptrConst t g off => if f.ptrTy t then (blockOf g).map fun b => ⟨some b, Int.ofNat off⟩ else none
  | .ptrNull t => if f.nullPtr t then some Zig.Ptr.null else none
  | .ptrInt t addr => if f.ptrTy t then some ⟨none, Int.ofNat addr⟩ else none
  | _ => none

/-- The value of a constant without parts (`constVal`'s, `null`, an error, a pointer, a slice of a pointer
and a length); `none` for every other one. -/
def scalarInit (f : Func) (blockOf : Nat → Option Nat) : Val → Option Value
  | v@(.ptrConst ..) | v@(.ptrNull _) | v@(.ptrInt ..) => (ptrInit f blockOf v).map .ptr
  | .sliceConst t p (.int _ n) =>
    if f.sliceTy t then (ptrInit f blockOf p).map fun q => .slice ⟨q, BitVec.ofInt 64 n⟩ else none
  | .optNull t => if optTy f t then some .optNone else none
  | .err t n => if errIn f t n then some (.errName n) else none
  | .errUnionErr t n => if errUnionIn f t n then some (.errErr n) else none
  | v => match (constVal f v).run with
    | some (.ok w) => some w
    | _ => none

/-- The value `w`, if it is one of the type `t` (`valOkIn`). -/
def ofTy (f : Func) (t : TyId) (w : Value) : Option Value :=
  if valOkIn f (f.types.size + 1) t w then some w else none

/-- The dictionary of the one value `x` of `d`: its bits and which of them are determined. -/
def constPacked (d : PackedDict) (x : Value) : PackedDict where
  bits := d.bits
  inst := {
    toBits := fun _ => @Zig.Packed.toBits Value d.bits d.inst x
    ofBits := fun _ => .void
    mask := fun _ => if d.det then BitVec.allOnes _ else @Zig.Packed.mask Value d.bits d.inst x }
  ok := fun _ => true
  det := d.det

/-- `w` undefined bits. -/
def undefPacked (w : Nat) : PackedDict where
  bits := w
  inst := { toBits := fun _ => 0, ofBits := fun _ => .void, mask := fun _ => 0 }
  ok := fun _ => true
  det := false

/-- The constants `ds` one after the other, the first in the lowest bits (`structPacked`), as one. -/
def packedAgg (ds : List PackedDict) : PackedDict :=
  constPacked (structPacked ds) (.ofList (ds.map fun _ => .void))

/-- The value of the packed union type `t` whose field is the constant `x`: its bits low, those above it
undefined (`rawInit`). -/
def packedUnionVal (f : Func) (t : TyId) (x : PackedDict) : Option Value :=
  match packedUnion? f t, layoutOf f t with
  | some d, some (size, _) =>
    some (.bytes (@Zig.PackedU.initOf (byteOrder f) (packedWidth f d.bits size) Value x.bits x.inst size .void).toArray)
  | _, _ => none

mutual

/-- The logical bits of the constant `v` of the packable type `t` (`packedOf`), an `undefined` part's not
determined: a packed struct's fields and a vector's lanes from the lowest bit up, a packed union's field in
the low bits and the bits above it undefined. `undefOk`: an `undefined` part is admitted. -/
def packedInit (f : Func) (undefOk : Bool) (t : TyId) : Val → Option PackedDict
  | .undef _ => if undefOk then (packable? f t).map (undefPacked ·.bits) else none
  | .agg t' ⟨elems⟩ =>
    if !sameTy f t' t then none else
    match f.types[t]? with
    | some (.struct _ layout fields) =>
      if layout == "packed" && fields.size == elems.length then
        (packedInits f undefOk (fields.toList.map (·.2)) elems).map packedAgg
      else none
    | some (.vector n c) =>
      if n == elems.length then (packedInits f undefOk (List.replicate n c) elems).map packedAgg else none
    | _ => none
  | .unionVal t' k v =>
    if !sameTy f t' t then none else
    match f.types[t]?, packedUnion? f t with
    | some (.union _ _ none fields), some d => match fields[k]? with
      | some ft => ((packedInit f undefOk ft.2 v).bind (packedUnionVal f t)).map (constPacked d)
      | none => none
    | _, _ => none
  | v => match packable? f t, scalarInit f (fun _ => none) v with
    | some d, some x => if d.ok x then some (constPacked d x) else none
    | _, _ => none
termination_by structural v => v

/-- `packedInit` of the constants `vs` of the types `ts`. -/
def packedInits (f : Func) (undefOk : Bool) : List TyId → List Val → Option (List PackedDict)
  | t :: ts, v :: vs => do pure ((← packedInit f undefOk t v) :: (← packedInits f undefOk ts vs))
  | _, _ => some []
termination_by structural _ vs => vs

end

/-- May a packed struct or union constant have an `undefined` part? Not where the type is stored extended
(`Dialect.packedExt`): the padding then depends on the value, and the emitter has no such constant
(`Check.lean`'s `undefParts`). -/
def packedUndefOk (f : Func) : Bool := !f.dialect.packedExt

/-- The bytes of the vector type `t` with lanes of the type `c`, of which one is `undefined`, from the
lanes' own bytes (`parts`) and bits (`bits`), `size` in all: a lane at its stride (`vecStride?`; not a `bool`
lane of the self-hosted x86_64 backend) is its bytes, any other its bits in the vector's integer, lane 0
the highest at big endian (`Zig.Vec.packedEncOf`). -/
def undefLanes (f : Func) (t c : TyId) (size : Nat) (parts : Option (List Value))
    (bits : Option (List PackedDict)) : Option (Array Zig.Byte) :=
  let strided := match vecStride? (f.layouts[t]?.getD {}) with
    | some (.x86 _) => !isBool f c
    | some .array => true
    | none => false
  if strided then
    parts.map fun ps => Zig.padTo size (ps.toArray.flatMap fun | .bytes bs => bs | _ => #[])
  else bits.map fun ds =>
    let d := packedAgg (if f.dialect.bigEndian then ds.reverse else ds)
    Zig.padTo size ((byteOrder f).arrange (@Zig.Packed.bytes Value d.bits d.inst .void))

/-- The bytes of a type of parts with the bytes `parts`, through its dictionary `e` over `carry`. -/
def joined (e : Option (Zig.Enc Value)) (parts : Option Value) : Option (Array Zig.Byte) :=
  match e, parts with
  | some e, some w => some (e.encode w)
  | _, _ => none

mutual

/-- The bytes of the constant `v` in a place of the type `t`; `none`: no bytes here (see above).
`exact`: a NaN here has its exact bits. -/
def constBytes (f : Func) (blockOf : Nat → Option Nat) (exact : Bool) (t : TyId) :
    Val → Option (Array Zig.Byte)
  | .undef _ => (layoutOf f t).map fun l => Array.replicate l.1 .undef
  | .agg t' ⟨elems⟩ =>
    if !sameTy f t' t then none else
    match f.types[t]?, itemEnc? f t with
    | some (.struct _ layout fields), some _ =>
      if fields.size != elems.length then none
      else if layout == "packed" then
        joined (packedEncOf f t ((packedInits f (packedUndefOk f) (fields.toList.map (·.2)) elems).map packedAgg))
          (some .void)
      else joined (structEncOf f.layouts[t]? fields.size
          (fields.toList.mapM fun ft => (itemEnc? f ft.2).map carry))
        ((constParts f blockOf exact (fields.toList.map (·.2)) elems).map .ofList)
    | some (.tuple fields), some _ =>
      if fields.size != elems.length then none
      else joined (structEncOf f.layouts[t]? fields.size (fields.toList.mapM fun ft => (itemEnc? f ft).map carry))
        ((constParts f blockOf exact fields.toList elems).map .ofList)
    | some (.array _ c _), some _ =>
      if aggCount? f t != some elems.length then none
      else joined ((itemEnc? f c).map fun e => arrayEnc elems.length (carry e))
        ((constParts f blockOf exact (List.replicate elems.length c) elems).map .ofList)
    | some (.vector n c), some e =>
      if n != elems.length then none
      else if elems.any Val.isUndef then
        undefLanes f t c e.size (constParts f blockOf false (List.replicate n c) elems)
          (packedInits f true (List.replicate n c) elems)
      else joined (some e) ((elems.mapM fun v => (scalarInit f blockOf v).bind (ofTy f c)).map .ofList)
    | _, _ => none
  | .optSome t' v =>
    if !sameTy f t' t then none else
    match f.types[t]?, itemEnc? f t with
    | some (.optional c), some _ =>
      let payload := constBytes f blockOf false c v
      -- An optional pointer, slice or error has no flag: it is its payload's bytes.
      if ptrOpt f t || (f.types[c]? matches some (.errorSet _)) then payload
      else joined (optEncOf f t c ((itemEnc? f c).map carry)) (payload.map (.optSome <| .bytes ·))
    | _, _ => none
  | .errUnionOk t' v =>
    if !sameTy f t' t then none else
    match f.types[t]?, itemEnc? f t with
    | some (.errorUnion s p), some _ =>
      joined (errUnionEncOf f t s ((itemEnc? f p).map carry))
        ((constBytes f blockOf false p v).map (.errOk <| .bytes ·))
    | _, _ => none
  | .unionVal t' k p =>
    if !sameTy f t' t then none else
    match f.types[t]?, itemEnc? f t with
    | some (.union _ layout tag fields), some e => match fields[k]?, tag with
      | none, _ => none
      | some ft, some tag => match unionTagVal? f t k with
        | some tv => joined (unionEncOf (itemEnc? f tag) (unionOffsets? f t) (layoutOf f t)
            ((unionParts f fields).mapM fun ((_, ft), k) =>
              (unionTagVal? f t k).bind fun tv => (itemEnc? f ft).map fun e => (tv, carry e)))
          ((constBytes f blockOf false ft.2 p).map fun bs => .ofList [tv, .bytes bs])
        | none => none
      | some ft, none =>
        if layout == "packed" then joined (some e) ((packedInit f (packedUndefOk f) ft.2 p).bind (packedUnionVal f t))
        else joined (some e) ((constBytes f blockOf false ft.2 p).map .bytes)
    | _, _ => none
  | .sliceConst t' p n =>
    -- An `undefined` pointer or length is a word of undefined bytes.
    let part (undef : Bool) (off : Nat) (bs : Array Zig.Byte) :=
      if undef then Zig.writeBytes bs off (Array.replicate f.dialect.ptrBytes .undef) else bs
    if p.isUndef || n.isUndef then
      let p' := if p.isUndef then some Zig.Ptr.null else ptrInit f blockOf p
      match p', (match n with | .int _ k => some k | .undef _ => some 0 | _ => none), itemEnc? f t with
      | some q, some k, some e =>
        let v : Value := .slice ⟨q, BitVec.ofInt 64 k⟩
        if f.sliceTy t' && f.sliceTy t && sliceFits f v then
          some (part n.isUndef f.dialect.ptrBytes (part p.isUndef 0 (e.encode v)))
        else none
      | _, _, _ => none
    else joined (itemEnc? f t) ((scalarInit f blockOf (.sliceConst t' p n)).bind (ofTy f t))
  | .float t' bits => match floatTy? f t, itemEnc? f t with
    | some fmt, some e =>
      if exact && sameTy f t' t && (Zig.Float.ofBits (BitVec.ofNat fmt.width bits) : Zig.Float fmt).isNaN then
        -- The bits as one integer; a float stored in words (an `f80` at big endian from Zig 0.17) has no
        -- bytes here, because the emitter's constant does not follow its words.
        if (f.layouts[t]?.getD {}).floatWords.isEmpty then
          some (Zig.padTo e.size (Zig.intBytesOf (byteOrder f) (BitVec.ofNat fmt.width bits)))
        else none
      else joined (some e) ((scalarInit f blockOf (.float t' bits)).bind (ofTy f t))
    | _, _ => none
  | v => joined (itemEnc? f t) ((scalarInit f blockOf v).bind (ofTy f t))
termination_by structural v => v

/-- The bytes of the parts `vs` of the types `ts`, each as a value of `carry`. -/
def constParts (f : Func) (blockOf : Nat → Option Nat) (exact : Bool) :
    List TyId → List Val → Option (List Value)
  | t :: ts, v :: vs => do
    pure (.bytes (← constBytes f blockOf exact t v) :: (← constParts f blockOf exact ts vs))
  | _, _ => some []
termination_by structural _ vs => vs

end

/-! ## The environment and the blocks -/

/-- The environment's part of the memory at program start (EXT-06; the generated `ExternInit`): the value of
each `extern` global, by name, and the external storage that a pointer in one can point into, as blocks after
the program's own. A theorem about a program start holds for the environments that its hypotheses name. -/
structure ExtInit where
  value : String → Option Value := fun _ => none
  storage : List Zig.ExternBlock := []

/-- One block of the memory at program start. -/
structure StartBlock where
  align : Nat
  kind : Zig.BlockKind
  /-- Its bytes, or the `extern` global whose value the environment gives: its name, and the dictionary
  and the test of its type. -/
  init : Array Zig.Byte ⊕ (String × Zig.Enc Value × (Value → Bool))

/-- The bytes of the block for the environment `ext`; `none` where it gives an `extern` global no value of
its type. -/
def StartBlock.bytes (b : StartBlock) (ext : ExtInit) : Option (Array Zig.Byte) :=
  match b.init with
  | .inl bs => some bs
  | .inr (name, e, ok) => (ext.value name).bind fun w => if ok w then some (e.encode w) else none

/-- A program with the blocks of its globals and names, and its memory at program start (`withGlobals`). -/
structure Start where
  /-- The program with `Global.block`, `Global.tlsKey` and `Func.nameBlocks`. -/
  prog : Program
  /-- The blocks in order: block `k` is `blocks[k]`. -/
  blocks : List StartBlock

/-- The bytes of the global `g` of `f` at program start, the globals of `f` having the blocks
`blockOf`: its initial value's (`constBytes`), one undefined byte for a function. `none`: no bytes here, also
for a global without an initial value in the export. -/
def initBytes (f : Func) (blockOf : Nat → Option Nat) (g : Global) : Option (Array Zig.Byte) :=
  match g.init with
  | some (.func ..) => some #[.undef]
  | some v => constBytes f.noBody blockOf true g.ty v
  | none => none

/-- `x` in a list ordered by key, unless its key is there. -/
def insertTls (x : Zig.BlockId × Array Zig.Byte × Nat) :
    List (Zig.BlockId × Array Zig.Byte × Nat) → List (Zig.BlockId × Array Zig.Byte × Nat)
  | [] => [x]
  | y :: ys => if x.1 < y.1 then x :: y :: ys else if x.1 == y.1 then y :: ys else y :: insertTls x ys

/-- The `threadlocal` globals of a program with blocks (`Start.prog`), by key: key, initial bytes and alignment
(the generated `tlsInit`). It reads the blocks that `withGlobals` set and does not compute them, so that a
statement about the program's threads (`Sem.dispatch`) does not depend on the block table's functions. One
without a key is left out, and every use of it is stuck (`navKey?`). -/
def tlsOf (p : Program) : List (Zig.BlockId × Array Zig.Byte × Nat) :=
  (p.funcs.toList.flatMap fun f => f.globals.toList.filterMap fun g => g.tlsKey.bind fun key =>
    (initBytes f (fun j => (f.globals[j]?).bind Global.block) g).map fun bs => (key, bs, g.tlsAlign)).foldl
    (fun out x => insertTls x out) []

/-- The memory at program start under the placement `σ` for the environment `ext` (the generated `mem0`):
the blocks, then the external storage. `none` for an environment that does not give each `extern` global a
value of its type. -/
def Start.mem (s : Start) (σ : Zig.Placement) (ext : ExtInit := {}) : Option Zig.Mem :=
  (s.blocks.mapM fun (b : StartBlock) => (b.bytes ext).map fun bs => (bs, b.align, b.kind)).map fun blocks =>
    let m := Zig.Mem.ofGlobals σ (blocks ++ ext.storage.map Zig.ExternBlock.global)
    let tls := tlsOf s.prog
    if tls.isEmpty then m else m.mainTls (tls.map (·.1)).toArray

/-- The block of `g`, of `f`, at program start, with the alignment `align` and the initial bytes `bytes`
(`initBytes`), and whether its address has a value. Without bytes it is undefined bytes, of its type's size
(one for a type without a size in the export, as an `extern` function's). -/
def startBlock (f : Func) (g : Global) (align : Nat) (bytes : Option (Array Zig.Byte)) : StartBlock × Bool :=
  let kind := if g.name.isSome && !g.isConst then .global else .constGlobal
  let noAddr := (⟨align, kind, .inl (Array.replicate (((layoutOf f g.ty).map (·.1)).getD 1) .undef)⟩, false)
  match g.isExtern, bytes with
  | true, _ => match g.name, g.init, g.threadlocal, itemEnc? f g.ty with
    | some name, none, false, some e =>
      (⟨align, kind, .inr (name, e, valOkIn f.noBody (f.types.size + 1) g.ty)⟩, true)
    | _, _, _, _ => noAddr
  | false, some bs => (⟨align, kind, .inl bs⟩, true)
  | false, none => noAddr

/-- The blocks whose address has no value: those of `bad`, and at most `n` steps away each block that points
into one (`refs`: the blocks that a block's initial value points into). -/
def closeRefs (refs : Array (Array Nat)) : Nat → Array Bool → Array Bool
  | 0, bad => bad
  | n + 1, bad =>
    let bad' := bad.mapIdx fun k b => b || (refs.getD k #[]).any (bad.getD · true)
    if bad' == bad then bad else closeRefs refs n bad'

/-- The program `p` with the block of each of its globals (`Global.block`, `Global.tlsKey`) and names
(`Func.nameBlocks`), and its memory at program start. The blocks are the program's block table
(`assignGlobalBlocks`); an unnamed constant shares the block of an earlier one with the same bytes and
alignment. An error says why there is no such memory (see above). -/
def withGlobals (p : Program) : Except String Start := do
  -- The block of the global `g` for a pointer constant: none for a `threadlocal` one.
  let blockOf (f : Func) (ids : Array Nat) (g : Nat) : Option Nat :=
    if f.globals[g]?.any (·.threadlocal) then none else (ids[g]?).filter (· != noGlobalBlock)
  -- A constant's key sees the final blocks of the constants it points into (`Func.constOrder`).
  let gb := assignGlobalBlocks (κ := Nat × (Array Zig.Byte ⊕ (String × TyId × Option Val))) p.funcs
    fun f ids g => (((f.layouts[g.ty]?).bind (·.align)).getD 1,
      match initBytes f (blockOf f ids) g with
      | some bs => .inl bs
      | none => .inr (f.name, g.ty, g.init))
  if let some (k, j) := gb.cyclic[0]? then
    throw s!"unnamed constant {j} of function {k} is on a cycle of pointers between constants (not staged)"
  let defs ← gb.defs.zipIdx.mapM fun ((k, j), id) => do
    let some f := p.funcs[k]? | throw "a global block without its function"
    let some g := f.globals[j]? | throw s!"{f.name}: a global block without its global"
    let ids := gb.ids[k]!.2
    pure (g, startBlock f g gb.aligns[id]! (initBytes f (blockOf f ids) g), startBlock f g gb.aligns[id]! none,
      ((g.init.map Val.ptrGlobals).getD #[]).filterMap (blockOf f ids))
  let noAddr := closeRefs (defs.map (·.2.2.2)) defs.size (defs.map fun d => !d.2.1.2)
  let blocks := defs.mapIdx fun id (_, b, b₀, _) => if noAddr.getD id true then b₀.1 else b.1
  let (nameBlocks, names) := assignNameBlocks p.funcs gb.defs.size
  let funcs := p.funcs.zipIdx.map fun (f, k) =>
    { f with nameBlocks, globals := f.globals.mapIdx fun j g =>
      let id := (gb.ids[k]!.2[j]?).filter fun id => !noAddr.getD id true
      { g with block := if g.threadlocal then none else id, tlsKey := if g.threadlocal then id else none,
               tlsAlign := (id.bind (gb.aligns[·]?)).getD 1 } }
  pure { prog := { p with funcs }
         blocks := blocks.toList ++ names.toList.map fun n =>
           ⟨1, .constGlobal, .inl (n.toUTF8.data.map (Zig.Byte.int ·.toBitVec) |>.push (.int 0))⟩ }

/-! ## Thread-local storage of a spawned thread -/

/-- A thread that runs `x` in a program with the `threadlocal` globals `tls`: it makes its own instances
first and frees them at its end (`Zig.ConcM.tlsThread`), as the generated dispatcher does. -/
def threadStorage {Tgt : Type} (tls : List (Zig.BlockId × Array Zig.Byte × Nat))
    (x : Zig.ConcM Tgt Unit) : Zig.ConcM Tgt Unit :=
  match tls with
  | [] => x
  | inits => Zig.ConcM.tlsThread inits x

end Air2Lean.Sem
