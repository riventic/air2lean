import Air2Lean.Emit
import Air2Lean.SemAsm

/-!
# The assembly blocks of a certificate (`--air-certificate`)

What the generator writes for the functions with inline assembly: the program's table of blocks
(`Program.asm`, `AsmRun.table`), whose rows name the generated definition `airIsa_<hash>` that answers each site, and
the facts by which a step unfolds a block. The rules are in `Air2Lean/CertAsm.lean`; `Certificate.lean` has the hooks.

A row's definition is the one that the emitter calls (`asmOpName`, `asmKey`). It is not taken on trust that it
is the site's: the block that the row's site decodes to is compared with the one that the module's definition of that
name was made of (`misnamed?`), and a difference leaves the function without a certificate.
-/

namespace Air2Lean.AsmCert

def bool (b : Bool) : String := if b then "true" else "false"
def list {α : Type} (f : α → String) (xs : List α) : String := "[" ++ ", ".intercalate (xs.map f) ++ "]"
def arr {α : Type} (f : α → String) (xs : Array α) : String := "#" ++ list f xs.toList

/-- An operand, with its reference as `ref` prints it. -/
def operand (ref : Option Val → String) (o : AsmOperand) : String :=
  s!"\{ constraint := {o.constraint.quote}, name := {o.name.quote}, ref := {ref o.ref} }"

def region (r : AsmRegion) : String :=
  let access := match r.access with | .read => ".read" | .write => ".write"
  s!"\{ base := {r.base}, len := \{ operand := {r.len.operand}, scale := {r.len.scale} }, access := {access} }"

/-- `op` as a term, for an `asm` instruction. -/
def printOp (val : Val → String) : Op → Option String
  | .asm source vol clobbers outputs inputs =>
    let ref : Option Val → String | some v => s!"(some {val v})" | none => "none"
    some s!"(.asm {source.quote} {bool vol} {arr String.quote clobbers} {arr (operand ref) outputs} {arr (operand ref) inputs})"
  | _ => none

/-- An assembly block of a function whose certificate has a rule for it. -/
structure Block where
  inst : Inst
  entry : AsmAllowEntry
  source : String
  clobbers : Array String
  outputs : Array AsmOperand
  inputs : Array AsmOperand
  outBits : Array Nat
  inBits : Array Nat
  /-- The decoded block; `none` for an environment read. -/
  isa : Option IsaBlock

/-- The type of `v` in `f`. -/
def valTy? (f : Func) : Val → Option TyId
  | .inst id => (f.allInsts.find? (·.id == id)).map (·.ty)
  | v => v.constTy?

/-- The type of an output: the instruction's, or the pointee of its reference. -/
def outTy? (f : Func) (i : Inst) (o : AsmOperand) : Option TyId := match o.ref with
  | none => some i.ty
  | some r => (valTy? f r).bind (ptrChild f.types)

/-- The block at the instruction `i` of `f`, or why a certificate has no rule for it. -/
def block (device : Option DeviceContract) (f : Func) (i : Inst) : Except String Block := do
  let .asm source _ clobbers outputs inputs := i.op | throw "no assembly block"
  if i.op.isSpinHint then throw "a spin hint (`Zig.spinLoopHintC`), which the semantics does not have"
  if i.op.isDeclaredAsm device then throw "an assembly block that the device contract declares, whose meaning is its trace"
  let some entry := i.op.asmAllowEntry? f.dialect.arch
    | throw "an assembly block outside the allowlist, whose meaning is its trace"
  if entry.semantics == .opaque then throw "an assembly block that the instruction model does not cover (premise ASM-01)"
  for (o, t) in outputs.map (fun o => (o, outTy? f i o)) ++ inputs.map (fun o => (o, o.ref.bind (valTy? f))) do
    match t.bind (f.types[·]?) with
    | some (.int _ w) =>
      unless 0 < w && w ≤ 64 do throw s!"the operand `{o.name}` of an assembly block has {w} bits"
    | some (.vector ..) => throw s!"the operand `{o.name}` of an assembly block is a vector"
    | some (.ptr ..) => throw s!"the operand `{o.name}` of an assembly block is a pointer to a memory region"
    | _ => throw s!"the operand `{o.name}` of an assembly block is no integer"
  unless entry.regions.isEmpty do throw "an assembly block with a memory region"
  let outBits := asmOutputWidths f.types (valTy? f) i.ty outputs
  let inBits := inputs.map fun o => (o.ref.map (asmValBits f)).getD 0
  let isa ← match entry.semantics with
    | .isa => match asmIsaBlock f.dialect.arch source outputs inputs outBits inBits clobbers entry.regions with
      | .ok b => pure (some b)
      | .error e => throw s!"an assembly block that does not decode: {e.message}"
    | _ => pure none
  return { inst := i, entry, source, clobbers, outputs, inputs, outBits, inBits, isa }

/-- The generated definition that the emitter calls at `b` (`collectAsmOps`). -/
def Block.name (b : Block) : String :=
  asmOpName b.clobbers b.outputs
    (asmKey b.source (b.outputs.map (·.constraint) ++ b.inputs.map (·.constraint)) b.inBits b.outBits) (isa := true)

/-- `airIsa_<hash>`'s body, by which two decoded blocks are compared. -/
def rendered : IsaBlock → List String
  | .regs a b => toString a :: asmIsaRenderBlock a.model b
  | .str b => asmIsaRenderStrBlock b

/-- The definition of the block's name in the generated module (`defs`, `collectAsmOps`) is of another block. -/
def Block.misnamed (defs : Array AsmDef) (b : Block) : Bool :=
  b.isa.any fun isa => !(defs.find? (·.name == b.name)).any fun d => (d.isa.map rendered) == some (rendered isa)

/-- Why `f` has no certificate for one of its blocks. -/
def reason (device : Option DeviceContract) (defs : Array AsmDef) (f : Func) : Except String Unit := do
  for i in f.allInsts do
    if i.op matches .asm .. then
      let b ← (block device f i).mapError (s!"inst {i.id}: " ++ ·)
      if b.misnamed defs then
        throw s!"inst {i.id}: the generated definition `{b.name}` is of another assembly block"

/-- The blocks of `f`, which has a certificate. -/
def blocks (f : Func) : Array Block :=
  f.allInsts.filterMap fun i => (block none f i).toOption

def hasBlocks (f : Func) : Bool := f.allInsts.any (·.op matches .asm ..)

/-- The site of `b` as a term. -/
def Block.site (dialect : Dialect → String) (f : Func) (b : Block) : String :=
  let ops := arr (operand fun _ => "none")
  s!"\{ dialect := {dialect f.dialect}, source := {b.source.quote}, outputs := {ops b.outputs}, inputs := {ops b.inputs}, " ++
  s!"outBits := {arr toString b.outBits}, inBits := {arr toString b.inBits}, clobbers := {arr String.quote b.clobbers}, " ++
  s!"regions := {list region b.entry.regions} }"

/-- The parameters of the block's function: the widths of the inputs, then of the read-write outputs. -/
def Block.params (b : Block) : List Nat :=
  b.inBits.toList ++ (asmRwWidths b.outputs b.outBits (b.outputs.map fun _ => false)).toList

/-- The answer of `airIsa_<hash>` in the module `ns`, at the registers `i0`, `i1`, … -/
def Block.answer (ns : String) (b : Block) : String :=
  let args := String.join (b.params.zipIdx.map fun (w, k) => s!" (i{k}.setWidth {w})")
  let name := s!"{ns}.{b.name}"
  let outs := (List.range b.outputs.size).map fun k => s!"({name}{args}){tupleProjection b.outputs.size k}.setWidth 128"
  let value := s!"\{ outs := {list id outs}, written := [] }"
  if b.isa.any (·.mayFault) then s!"Zig.Asm.isaFault ({name}_fault{args}) {value}" else s!"pure {value}"

def one (x : String) : Array String := #[x, ""]

/-- The program's table and the equation of each of its rows, of the certified functions `frag`. The answers are the
definitions of the generated module `ns`. -/
def table (dialect : Dialect → String) (ns : String) (frag : Array Func) : Array String := Id.run do
  let mut rows : Array (String × Block × Array String) := #[]
  for f in frag do
    for b in blocks f do
      if b.isa.isNone then continue
      let site := b.site dialect f
      match rows.findIdx? (·.1 == site) with
      | some k => rows := rows.modify k fun (s, b, fs) => (s, b, if fs.contains f.name then fs else fs.push f.name)
      | none => rows := rows.push (site, b, #[f.name])
  let regs (b : Block) := list (s!"i{·}") (List.range b.params.length)
  let mut lines := #[]
  for ((site, b, fs), k) in rows.zipIdx do
    lines := lines ++ one (s!"/-- A block of {", ".intercalate (fs.toList.map (s!"`{·}`"))}, answered by `{ns}.{b.name}`. -/\n" ++
      s!"def asmRow_{k} : AsmRow := ({site},\n  fun regs bytes => match regs, bytes with\n    | {regs b}, [] => {b.answer ns}\n" ++
      "    | _, _ => Sem.stuck)")
  let all := list (s!"asmRow_{·}") (List.range rows.size)
  lines := lines ++ one ("/-- The function of each assembly block of the certified functions. A block without a row is stuck. -/\n" ++
    s!"def asmRows : List AsmRow := {all}")
  return lines

/-- The equations of the rows, after the program: `asm_<k>` is what the block of row `k` computes. -/
def rowFacts (dialect : Dialect → String) (ns : String) (frag : Array Func) : Array String := Id.run do
  let mut rows : Array (String × Block) := #[]
  for f in frag do
    for b in blocks f do
      let site := b.site dialect f
      if b.isa.isSome && !rows.any (·.1 == site) then rows := rows.push (site, b)
  let mut lines := #[]
  for ((site, b), k) in rows.zipIdx do
    let n := b.params.length
    let regs := list (s!"i{·}") (List.range n)
    let binder := if n == 0 then "" else s!" ({" ".intercalate ((List.range n).map (s!"i{·}"))} : BitVec 128)"
    let here := s!"(AsmRun.table_here asmRow_{k} {list (s!"asmRow_{·}") ((List.range rows.size).drop (k + 1))})"
    let proof := (List.range k).foldl (fun p _ => s!"((AsmRun.table_next (by decide +kernel)).trans {p})") here
    lines := lines ++ one (s!"theorem asm_{k}{binder} :\n    program.asm {site} {regs} [] =\n      {b.answer ns} :=\n" ++
      s!"  congrFun (congrFun (show AsmRun.table asmRows asmRow_{k}.1 = asmRow_{k}.2 from {proof}) {regs}) []")
  -- Whether an output is read-write, by its constraint.
  let outs := ((frag.flatMap blocks).flatMap (·.outputs)).foldl (init := (#[] : Array (String × Bool)))
    fun seen o => let t := operand (fun _ => "none") o
      if seen.any (·.1 == t) then seen else seen.push (t, o.isReadWrite)
  for ((o, rw), k) in outs.zipIdx do
    lines := lines.push s!"theorem asmRw_{k} : AsmOperand.isReadWrite {o} = {bool rw} := by decide +kernel"
  let names := (List.range rows.size).map (s!"asm_{·}") ++ (List.range outs.size).map (s!"asmRw_{·}")
  unless names.isEmpty do
    lines := lines ++ one s!"attribute [local air_sem] {" ".intercalate names}"
  return lines

/-- The fact of each block of `f`, whose AIR is `air`: its allowlist entry, as far as the wrapper reads it. -/
def entryFacts (val : Val → String) (f : Func) (air : String) : Array String := Id.run do
  let mut lines := #[]
  let bs := blocks f
  for b in bs do
    let some op := printOp val b.inst.op | continue
    let sem := match b.entry.semantics with | .envRead => ".envRead" | _ => ".isa"
    let regions := list region b.entry.regions
    let os := list String.quote b.entry.os
    let ref : Option Val → String | some v => s!"(some {val v})" | none => "none"
    lines := lines.push (s!"theorem {air}_asm{b.inst.id} (run : AsmRun) (env : Env) :\n" ++
      s!"    evalAsm run {air} env ⟨{b.inst.id}, {b.inst.ty}, {op}⟩ =\n" ++
      s!"      evalAsmAs run {air} env {b.inst.ty} {sem} {regions} {os} {b.source.quote} {arr String.quote b.clobbers}\n" ++
      s!"        {arr (operand ref) b.outputs} {arr (operand ref) b.inputs} :=\n" ++
      s!"  evalAsm_entry {sem} {regions} {os} (by decide +kernel) run env {b.inst.id}")
  if bs.isEmpty then return #[]
  return lines ++ #[s!"attribute [local air_sem] {" ".intercalate (bs.toList.map fun b => s!"{air}_asm{b.inst.id}")}", ""]

end Air2Lean.AsmCert
