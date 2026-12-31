import ZigLean.Asm
import Air2Lean.AsmAllowlist
import Air2Lean.AsmContract
import Air2Lean.Air.Dialect

/-!
# Inline assembly in the interpreter: the wrapper of a block

`Air2Lean/Sem.lean` runs an assembly block as the emitted code does (`Air2Lean/Emit.lean`, the `asm` case):
the same steps of `ZigLean/Asm.lean` in the same order around the same function of the block. This module has
the steps, over an abstract type of values (`AsmOps`); `Sem.evalAsm` gives them the interpreter's values.

The block itself is not defined here. `Program.asm` answers what a block computes (`AsmRun`), and no
answer is stuck. `Air2Lean/SemAsmIsa.lean` has the answer of the translator: the decoded block of the
instruction model, the one that `airIsa_<hash>` is defined by. It is a parameter because every
certificate reads all of the interpreter: a reference from here to the instruction model would put both
architectures' premises (ASM-07) under each of them.
-/

namespace Air2Lean

/-- An assembly block with what fixes its function: the target, the template, the operands' constraints
and names (`ref` is `none`), the bits of their types (a pointer output has 64, the offset that moves it), the
clobbers and the memory regions of its allowlist entry. -/
structure AsmSite where
  dialect : Dialect
  source : String
  outputs : Array AsmOperand
  inputs : Array AsmOperand
  outBits : Array Nat
  inBits : Array Nat
  clobbers : Array String
  regions : List AsmRegion

/-- What a block computes: the outputs, in output order, and the bytes of each written region. -/
structure AsmResult where
  outs : List (BitVec 128)
  written : List (Array Zig.Byte) := []

/-- The function of each block: from its parameters (the inputs, then the old values of the read-write
outputs, pointers left out) and the bytes of each read region. -/
abbrev AsmRun := AsmSite → List (BitVec 128) → List (Array Zig.Byte) → Zig.Result AsmResult

/-- No block has a function. -/
def AsmRun.none : AsmRun := fun _ _ _ => ExceptT.mk Option.none

/-- The values of an interpreter, as the wrapper uses them. `bits` is stuck for a value that no register
holds, `ofBits` for such a type. -/
structure AsmOps (V : Type) where
  load : TyId → Zig.Ptr → Nat → Zig.MemM V
  store : TyId → Zig.Ptr → Nat → V → Zig.MemM Unit
  bits : TyId → V → Zig.Result (BitVec 128)
  ofBits : TyId → BitVec 128 → Zig.Result V
  ptr? : V → Option Zig.Ptr
  nat? : V → Option Nat
  ofPtr : Zig.Ptr → V
  void : V

/-- Where a block's output goes: it is the block's result, memory at a pointer (with its alignment and the size of
the pointee), or a local without an address (`Locals` of the emitted code), whose value before the block is `old`. -/
inductive AsmPlace (V : Type) where
  | result
  | mem (p : Zig.Ptr) (align size : Nat)
  | cell (old : Zig.Result V)

/-- The memory location of an output, for the aliasing guard. -/
def AsmPlace.loc? {V : Type} : AsmPlace V → Option (Zig.Ptr × Nat)
  | .mem p _ size => some (p, size)
  | _ => none

def AsmPlace.isResult {V : Type} : AsmPlace V → Bool
  | .result => true
  | _ => false

/-- An operand whose reference is evaluated. -/
structure AsmSlot (V : Type) where
  /-- The operand without its reference. -/
  op : AsmOperand
  /-- The type of the value: of an output behind a pointer, its pointee. -/
  ty : TyId
  /-- The place of an output (an input has the default). -/
  place : AsmPlace V := .result
  /-- The value of an input. -/
  value : Option V := none

section Wrapper
variable {V : Type} (O : AsmOps V)

/-- A step that has no meaning. -/
def asmStuck {α : Type} : Zig.MemM α := StateT.lift (ExceptT.mk none)

/-- The pointer and the byte length of a region, from the operands' values before the block. -/
def asmRegionAt (arg : Nat → Option V) (rg : AsmRegion) : Zig.Result (Zig.Ptr × Nat) :=
  match (arg rg.base).bind O.ptr?, (arg rg.len.operand).bind O.nat? with
  | some p, some n => pure (p, n * rg.len.scale)
  | _, _ => ExceptT.mk none

/-- The old value of a read-write output. -/
def asmOld (o : AsmSlot V) : Zig.MemM (Option V) :=
  if o.op.isReadWrite then match o.place with
    | .mem p a _ => some <$> O.load o.ty p a
    | .cell old => some <$> StateT.lift old
    | .result => asmStuck
  else pure none

/-- The new value of an output: a pointer is its old value moved by the block's offset. -/
def asmNew (o : AsmSlot V) (old : Option V) (x : BitVec 128) : Zig.Result V :=
  match old.bind O.ptr? with
  | some p => pure (O.ofPtr (Zig.Asm.movePtr p (x.setWidth 64)))
  | none => O.ofBits o.ty x

/-- Each output of an environment read is a query of its own (premise ASM-05). -/
def asmEnv : List Nat → Zig.MemM (List (BitVec 128))
  | [] => pure []
  | w :: ws => do
    let x ← Zig.Asm.envWord w
    pure (x.setWidth 128 :: (← asmEnv ws))

/-- Store the outputs behind pointers, in output order. A local is the frame's: `runAsm` gives its value back. -/
def asmStore : List (AsmSlot V × V) → Zig.MemM Unit
  | [] => pure ()
  | (o, v) :: rest => (match o.place with
    | .mem p a _ => O.store o.ty p a v
    | _ => pure ()) >>= fun _ => asmStore rest

def asmWriteRegions : List ((Zig.Ptr × Nat) × Array Zig.Byte) → Zig.MemM Unit
  | [] => pure ()
  | ((p, n), bs) :: rest => do
    Zig.Asm.writeRegion p n bs
    asmWriteRegions rest

/-- The aliasing guard, where the block has it (`on`). -/
def asmGuard (on : Bool) (locs : List (Zig.Ptr × Nat)) : Zig.MemM Unit :=
  if on then Zig.Asm.guard locs else pure ()

/-- The outputs of the block of the entry `entry` and the bytes that it writes: the function that `run` gives
it at the inputs and the old values `olds` (a pointer is no parameter), or the environment's words, on a system
whose program can read them (`AsmAllowEntry.os`). -/
def asmBlock (run : AsmRun) (types : Array Ty) (dialect : Dialect) (entry : AsmAllowEntry) (source : String)
    (clobbers : Array String) (outs ins : List (AsmSlot V)) (olds : List (Option V)) (bytes : List (Array Zig.Byte)) :
    Zig.MemM AsmResult :=
  let outBits := outs.map fun o => if types[o.ty]? matches some (.ptr ..) then 64 else asmTyBits types o.ty
  match entry.semantics with
  | .envRead => if entry.os.isEmpty || entry.os.contains dialect.os then ({ outs := · }) <$> asmEnv outBits else asmStuck
  | .isa => StateT.lift do
    let params := (ins.map fun i => (i.ty, i.value)) ++ (outs.zip olds).map fun (o, v) => (o.ty, v)
    let vals ← (params.filterMap fun (t, v) =>
      v.bind fun v => if (O.ptr? v).isSome then none else some (t, v)).mapM fun (t, v) => O.bits t v
    run
      { dialect, source, clobbers, regions := entry.regions
        outputs := (outs.map (·.op)).toArray, inputs := (ins.map (·.op)).toArray
        outBits := outBits.toArray, inBits := (ins.map fun i => asmTyBits types i.ty).toArray } vals bytes
  | .opaque | .spinHint => asmStuck

/-- After the block: the written regions, then the outputs behind pointers. It gives the block's value, that of the
output without a pointer, and the new value of every output, in output order. A result that has not a component for
each output and region is stuck. -/
def asmFinish (outs : List (AsmSlot V)) (olds : List (Option V)) (writes : List (Zig.Ptr × Nat)) (r : AsmResult) :
    Zig.MemM (V × List V) :=
  if r.outs.length == outs.length && r.written.length == writes.length then do
    asmWriteRegions (writes.zip r.written)
    let news ← StateT.lift ((outs.zip (olds.zip r.outs)).mapM fun (o, old, x) => asmNew O o old x)
    asmStore O (outs.zip news)
    pure (((outs.zip news).find? (·.1.place.isResult)).elim O.void (·.2), news)
  else asmStuck

/-- Run a block of the entry `entry`: the aliasing guard over the written locations, the old values of the
read-write outputs, the read regions, the block, the written regions and the outputs. With regions the guard is
after the old values, which have their lengths, and covers the read regions too. The caller writes the outputs that
are locals, from the values given back: the emitted code writes a local between the stores of the outputs, which do not
read it. -/
def runAsm (run : AsmRun) (types : Array Ty) (dialect : Dialect) (entry : AsmAllowEntry) (source : String)
    (clobbers : Array String) (outs ins : List (AsmSlot V)) : Zig.MemM (V × List V) := do
  let locs := outs.filterMap (·.place.loc?)
  asmGuard entry.regions.isEmpty locs
  let olds ← outs.mapM (asmOld O)
  let arg (k : Nat) : Option V := ((olds ++ ins.map (·.value))[k]?).join
  let reads ← StateT.lift ((entry.regions.filter (·.access == .read)).mapM (asmRegionAt O arg))
  let writes ← StateT.lift ((entry.regions.filter (·.access == .write)).mapM (asmRegionAt O arg))
  asmGuard (!entry.regions.isEmpty) (locs ++ writes ++ reads)
  let bytes ← reads.mapM fun (p, n) => Zig.Asm.readRegion p n
  let r ← asmBlock O run types dialect entry source clobbers outs ins olds bytes
  asmFinish O outs olds writes r

end Wrapper

end Air2Lean
