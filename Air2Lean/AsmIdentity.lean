import Air2Lean.AsmIsaBlock
import Air2Lean.Memory

/-!
# The identity of an assembly definition

The generated module has one definition (`airIsa_<hash>`, `airAsm_<hash>`) per distinct assembly block of the
program, and every occurrence of the block calls it. Two occurrences may share a definition only if everything
that determines it is equal. That is `AsmIdentity`: the definition (`AsmIdentity.def`) is a function of the identity
alone, and its name is a hash of the identity's text (`AsmIdentity.key`).

`AsmIdentity.ofInst?` is the only place that builds one. The module's preamble (`collectAsmOps`) and each call
(`Emit.lean`, the `asm` case) both use it, so they cannot disagree.

The hash has 32 bits, so two identities can have one name. Nothing relies on it that they do not:
`asmNameCollision?` compares the identities, and the translator stops on a collision (`checkAsmNames`).
-/

namespace Air2Lean

/-- What determines an operand's part of the definition: how the template names it, its constraint (which says
too whether it is read-write), the width of its type, and whether it is a pointer (the base of a memory region,
ASM-06), which is no parameter. -/
structure AsmIdentityOperand where
  name : String
  constraint : String
  bits : Nat
  isPtr : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Everything that determines the generated definition of an assembly block. `isa`: the block is defined over
the instruction model (an `isa` allowlist entry), else it is an `opaque`. -/
structure AsmIdentity where
  arch : String
  source : String
  outputs : List AsmIdentityOperand
  inputs : List AsmIdentityOperand
  clobbers : List String
  regions : List AsmRegion
  isa : Bool
  deriving BEq, Repr, Inhabited

/-- One distinct asm op across the whole program (`docs/generated-code.md` §asm): the generated
definition's name and `BitVec` widths. -/
structure AsmDef where
  identity : AsmIdentity
  name : String
  /-- The width of each input that is no pointer. -/
  inputWidths : Array Nat
  /-- The width of each output, in output order. -/
  outputWidths : Array Nat
  /-- The width of each read-write (`+r`, `+m`) output, in output order: the definition's trailing
  parameters, the old values (A01). Empty for a register-only op. -/
  rwWidths : Array Nat := #[]
  /-- The regions that the block reads (one `Array Zig.Byte` parameter each, after the old
  values) and writes (one `Array Zig.Byte` result each, after the outputs): A01, ASM-06. -/
  readRegions : Nat := 0
  writeRegions : Nat := 0
  /-- The decoded block of an `isa` allowlist entry (A02): the op is a defined function over the
  target's instruction model (`airIsa_<hash>`), not an `opaque`. -/
  isa : Option IsaBlock := none

namespace AsmIdentity

/-! ## The text of an identity -/

/-- A string with its length before it, so that no content can look like the text around it. -/
def strKey (s : String) : String := s!"{s.length}:{s}"

/-- A list with its number of items before it. -/
def listKey {α : Type} (key : α → String) (xs : List α) : String :=
  s!"{xs.length}[{String.join (xs.map key)}]"

def boolKey (b : Bool) : String := if b then "1" else "0"

def operandKey (o : AsmIdentityOperand) : String :=
  s!"{strKey o.name}{strKey o.constraint}{o.bits};{boolKey o.isPtr}"

def regionKey (r : AsmRegion) : String :=
  let access := match r.access with | .read => "r" | .write => "w"
  s!"{r.base};{r.len.operand};{r.len.scale};{access}"

/-- The identity as text: every field, each string and list with its length first. -/
def key (d : AsmIdentity) : String :=
  s!"{strKey d.arch}{strKey d.source}{listKey operandKey d.outputs}{listKey operandKey d.inputs}\
    {listKey strKey d.clobbers}{listKey regionKey d.regions}{boolKey d.isa}"

/-- A small FNV-1a hash. Not Lean's own `hash`: a generated name must not depend on a core
implementation detail. -/
def hash (key : String) : UInt32 :=
  key.foldl (init := (0x811c9dc5 : UInt32)) fun h c => (h ^^^ c.val) * 0x01000193

/-! ## The definition -/

/-- An operand as the decoder reads it (it does not read references). -/
def _root_.Air2Lean.AsmIdentityOperand.operand (o : AsmIdentityOperand) : AsmOperand :=
  { constraint := o.constraint, name := o.name, ref := none }

def outputOperands (d : AsmIdentity) : Array AsmOperand := (d.outputs.map (·.operand)).toArray
def inputOperands (d : AsmIdentity) : Array AsmOperand := (d.inputs.map (·.operand)).toArray

/-- The definition's name. A defined block (A02, premise ASM-07) is `airIsa_<hash>`, an uninterpreted one
`airAsm_<hash>` (ASM-01); under the effect contract (`asmIsEffect`: a read-write or memory output, or an
admitted `"memory"` clobber; premise ASM-03) they are `airIsaFx_<hash>` and `airAsmFx_<hash>`. The premise
rules and the opaque policy go by these names. -/
def name (d : AsmIdentity) : String :=
  let stem := if d.isa then "airIsa" else "airAsm"
  let fx := if asmIsEffect d.clobbers.toArray d.outputOperands then "Fx" else ""
  s!"{stem}{fx}_{hash d.key}"

/-- The definition. `none` for an `isa` block that does not decode or fails the footprint check (the checker
rejects that program, `checkOp`). -/
def def? (d : AsmIdentity) : Option AsmDef := do
  let widths (os : List AsmIdentityOperand) := (os.map (·.bits)).toArray
  let isa ← if d.isa then
      some <$> (asmIsaBlock d.arch d.source d.outputOperands d.inputOperands (widths d.outputs) (widths d.inputs)
        d.clobbers.toArray d.regions).toOption
    else pure none
  return {
    identity := d, name := d.name, isa
    inputWidths := widths (d.inputs.filter (!·.isPtr))
    outputWidths := widths d.outputs
    -- A pointer output passes no old value: the wrapper moves it by the block's offset (`Zig.Asm.movePtr`).
    rwWidths := widths (d.outputs.filter fun o => o.operand.isReadWrite && !o.isPtr)
    readRegions := (d.regions.filter (·.access == .read)).length
    writeRegions := (d.regions.filter (·.access == .write)).length }

end AsmIdentity

/-! ## The blocks of a program -/

/-- Which operands of an asm op (AIR order: outputs, then inputs) are pointers, each the base of
an allowlisted memory region (A01, ASM-06; the checker admits no other pointer operand). They
are not arguments of the definition: the wrapper accesses their regions, and a pointer output is its old
value moved by the block's offset (`Zig.Asm.movePtr`). -/
def asmPtrOperands (types : Array Ty) (tyOf : Val → Option TyId)
    (outputs inputs : Array AsmOperand) : Array Bool :=
  let isPtr (t : Option TyId) : Bool := match t.bind (types[·]?) with
    | some (.ptr ..) => true
    | _ => false
  outputs.map (fun o => isPtr ((o.ref.bind tyOf).bind (ptrChild types))) ++
    inputs.map (fun i => isPtr (i.ref.bind tyOf))

/-- The bit width of each output of an asm op: the result (no `ref`) has the instruction's type
`resTy`; an lvalue output has its pointer's child type. -/
def asmOutputWidths (types : Array Ty) (tyOf : Val → Option TyId) (resTy : TyId)
    (outputs : Array AsmOperand) : Array Nat :=
  -- A pointer output (a region base, A01) gets the block's 64-bit offset.
  let tyBits (tid : TyId) : Nat := match types[tid]? with
    | some (.ptr ..) => 64
    | _ => asmTyBits types tid
  outputs.map fun o => match o.ref with
    | none => tyBits resTy
    | some r => ((tyOf r).bind fun p => match types[p]? with
        | some (.ptr _ _ c) => some (tyBits c)
        | _ => none).getD 0

/-- The identity of the asm instruction `i`, whose operands have the types `tyOf`; `none` for any other
instruction and for a block without a definition: a spin hint, a device event, an environment read. -/
def AsmIdentity.ofInst? (arch : String) (types : Array Ty) (tyOf : Val → Option TyId) (i : Inst) :
    Option AsmIdentity :=
  match i.op with
  | .asm source _ clobbers outputs inputs => do
    if i.op.isSpinHint || i.op.isEnvReadAsm arch then none
    let entry ← i.op.asmAllowEntry? arch
    let isPtr := asmPtrOperands types tyOf outputs inputs
    let operand (o : AsmOperand) (bits k : Nat) : AsmIdentityOperand :=
      { name := o.name, constraint := o.constraint, bits, isPtr := isPtr[k]?.getD false }
    let outBits := asmOutputWidths types tyOf i.ty outputs
    let inBits := inputs.map fun o => ((o.ref.bind tyOf).map (asmTyBits types)).getD 0
    return {
      arch := asmTargetArch arch, source, clobbers := clobbers.toList, regions := entry.regions
      isa := entry.semantics == .isa
      outputs := (outputs.zip outBits).toList.zipIdx.map fun ((o, w), k) => operand o w k
      inputs := (inputs.zip inBits).toList.zipIdx.map fun ((o, w), k) => operand o w (outputs.size + k) }
  | _ => none

/-- Every distinct asm definition of `funcs`, in first-seen order. -/
def collectAsmOps (funcs : Array Func) : Array AsmDef := Id.run do
  let mut defs : Array AsmDef := #[]
  for f in funcs do
    let insts := f.allInsts
    let tyOf (v : Val) : Option TyId := match v with
      | .inst id => (insts.find? (·.id == id)).map (·.ty)
      | v => v.constTy?
    for i in insts do
      let some d := AsmIdentity.ofInst? f.dialect.arch f.types tyOf i | continue
      if defs.any (·.identity == d) then continue
      -- An `isa` op that does not decode has no declaration (`asmIsaUndecoded`).
      if let some def_ := d.def? then defs := defs.push def_
  return defs

/-- Two definitions of one name, which `collectAsmOps` has only for different identities. -/
def asmNameCollision? (defs : Array AsmDef) : Option (AsmDef × AsmDef) :=
  defs.toList.zipIdx.findSome? fun (d, k) => ((defs.extract 0 k).find? (·.name == d.name)).map (·, d)

/-- Fail closed on two assembly blocks whose generated names are equal: a call of one would run the other. -/
def checkAsmNames (defs : Array AsmDef) : Except String Unit :=
  match asmNameCollision? defs with
  | none => pure ()
  | some (a, b) => throw s!"ASM_NAME_COLLISION: two different assembly blocks have the generated name \
      `{a.name}` (a 32-bit hash): asm {a.identity.source.quote} and asm {b.identity.source.quote}. Rename an \
      operand of one of them. Nothing was written."

end Air2Lean
