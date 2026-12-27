import Air2Lean.Sem
import ZigLean.Conc.Tls

/-!
# The memory at program start

The memory at program start has one block per global of the program (`withGlobals`), and a pointer
constant into a global is a pointer into its block (`Sem.operand`). Which globals have a block, their
order and their alignment are the program's block table (`assignGlobalBlocks`,
`Air2Lean/Program.lean`), which the emitter's `mem0` is built on too: AIR bookkeeping that the two
sides share. Everything else is the interpreter's own.

**Initial values.** The bytes of a block are those of the global's initial value (`constBytes`,
`Air2Lean/Sem.lean`), as a store of the constant writes them.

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
