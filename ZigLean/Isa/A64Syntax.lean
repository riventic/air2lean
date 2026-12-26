import ZigLean.Isa.Syntax

/-!
# aarch64 instructions for inline asm: the syntax (A02)

The registers, operands and instructions that the aarch64 model has, and which forms of them have
an encoding (`Instr.encodable`), as the decoder (`Air2Lean/AsmIsaA64.lean`) reads them. What an
instruction does and its footprint (the widths it reads, whether it reads or sets the flags) are
`ZigLean/Isa/A64.lean`. `ZigLean/Isa/Syntax.lean` says why the two are apart.
-/

namespace Zig.Isa.A64

/-- A register that a block can name: `x0` to `x30`, `v0` to `v31`, or the condition flags. -/
inductive Reg where
  | x (n : Fin 31)
  | v (n : Fin 32)
  | nzcv
  deriving DecidableEq, Repr

/-- Registers that no block may write, even as a declared clobber: `x18` (the platform register:
Apple and Windows reserve it), `x19` (LLVM's base pointer in a function with a realigned dynamic
frame) and `x29` (the frame pointer). LLVM only warns about a clobber of a reserved register and
does not preserve it. No vector register is reserved. -/
def Reg.reserved : Reg → Bool
  | .x n => n == 18 || n == 19 || n == 29
  | .v _ | .nzcv => false

/-- The operand size: the `w` registers or the `x` registers. -/
inductive Size where
  | w | x
  deriving DecidableEq, Repr, Inhabited

@[reducible] def Size.width : Size → Width
  | .w => .w32
  | .x => .w64

/-- A source operand: a register, the zero register, or an immediate (as the value the
instruction computes with: `#1, lsl #12` is `4096`). -/
inductive Src where
  | loc (l : Loc Reg)
  | zr
  | imm (v : BitVec 64)
  deriving DecidableEq, Repr

/-! ## Flags and conditions -/

structure Flags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq, Repr

/-- The flags in the layout of the system register NZCV. -/
def Flags.toBits (f : Flags) : BitVec 64 :=
  (BitVec.ofBool f.n ++ BitVec.ofBool f.z ++ BitVec.ofBool f.c ++ BitVec.ofBool f.v).setWidth 64 <<< 28

def Flags.ofBits (b : BitVec 64) : Flags :=
  ⟨b.getLsbD 31, b.getLsbD 30, b.getLsbD 29, b.getLsbD 28⟩

/-- The condition codes; `cs` and `cc` are also spelt `hs` and `lo`. `nv` is `al` (Arm ARM
C1.2.4). -/
inductive Cond where
  | eq | ne | cs | cc | mi | pl | vs | vc | hi | ls | ge | lt | gt | le | al | nv
  deriving DecidableEq, Repr

/-- The condition with the lowest bit of its code inverted (the aliases `cset`, `cinc`, …). -/
def Cond.invert : Cond → Cond
  | .eq => .ne | .ne => .eq
  | .cs => .cc | .cc => .cs
  | .mi => .pl | .pl => .mi
  | .vs => .vc | .vc => .vs
  | .hi => .ls | .ls => .hi
  | .ge => .lt | .lt => .ge
  | .gt => .le | .le => .gt
  | .al => .nv | .nv => .al

/-! ## Operations -/

inductive Shift where
  | lsl | lsr | asr | ror
  deriving DecidableEq, Repr

inductive Ext where
  | uxtb | uxth | uxtw | uxtx | sxtb | sxth | sxtw | sxtx
  deriving DecidableEq, Repr

/-- How `add` and `sub` change their second register operand: shifted, or extended from its low
bits and shifted left. -/
inductive Mod where
  | shift (sh : Shift) (amount : Nat)
  | ext (e : Ext) (amount : Nat)
  deriving DecidableEq, Repr

inductive LogicOp where
  | and | orr | eor
  deriving DecidableEq, Repr

inductive UnOp where
  | clz | cls | rbit | rev | rev16 | rev32
  deriving DecidableEq, Repr

inductive MovOp where
  | movz | movn | movk
  deriving DecidableEq, Repr

inductive SelOp where
  | csel | csinc | csinv | csneg
  deriving DecidableEq, Repr

/-- The bit-field moves: zeros or copies of the field's sign bit around the field, or the
destination's old bits. -/
inductive BfOp where
  | ubfm | sbfm | bfm
  deriving DecidableEq, Repr

/-- The modelled operations. The sources are in the order of the assembly syntax. -/
inductive Op where
  /-- `add`, `sub`, `adds`, `subs` (`cmp`, `cmn`, `neg`, `negs`): sources `n`, `m`. -/
  | addSub (sub setFlags : Bool) (mod : Mod)
  /-- `adc`, `sbc`, `adcs`, `sbcs` (`ngc`, `ngcs`): sources `n`, `m`. -/
  | adcSbc (sub setFlags : Bool)
  /-- `and`, `orr`, `eor`, `ands` and with `invert` `bic`, `orn`, `eon`, `bics` (`mov`, `mvn`,
  `tst`): sources `n`, `m`. -/
  | logic (op : LogicOp) (invert setFlags : Bool) (sh : Shift) (amount : Nat)
  /-- `lsl`, `lsr`, `asr`, `ror`: sources `n` and the amount, a register or an immediate. -/
  | shift (sh : Shift)
  /-- `clz`, `cls`, `rbit`, `rev`, `rev16`, `rev32`: source `n`. -/
  | un (op : UnOp)
  /-- `madd`, `msub` (`mul`, `mneg`): sources `n`, `m`, `a`. -/
  | mulAdd (sub : Bool)
  /-- `udiv`, `sdiv`: sources `n`, `m`. -/
  | div (signed : Bool)
  /-- `movz`, `movn`: the 16-bit immediate. `movk`: the destination's old value, then the
  immediate. -/
  | movWide (op : MovOp) (shift : Nat)
  /-- `csel`, `csinc`, `csinv`, `csneg` (`cset`, `csetm`, `cinc`, `cinv`, `cneg`): sources `n`,
  `m`. -/
  | sel (op : SelOp) (c : Cond)
  /-- `ubfm`, `sbfm` (`ubfx`, `sbfx`, `ubfiz`, `sbfiz`, `uxtb`, `uxth`, `sxtb`, `sxth`, `sxtw`): source
  `n`. `bfm` (`bfi`, `bfxil`): the destination's old value, then `n`. -/
  | bitfield (op : BfOp) (immr imms : Nat)
  /-- `extr`: sources `n` (the upper half) and `m`. (`ror` by an immediate is `shift`.) -/
  | extr (lsb : Nat)
  /-- `ccmp` (`sub`), `ccmn`: sources `n`, `m`; the flags are `other` if the condition does not
  hold. -/
  | condCmp (sub : Bool) (other : Flags) (c : Cond)
  /-- `smaddl`, `umaddl`, `smsubl`, `umsubl` (`smull`, `umull`, `smnegl`, `umnegl`): 32-bit sources `n`
  and `m`, 64-bit source `a`. -/
  | mulAddLong (signed sub : Bool)
  /-- `smulh`, `umulh`: sources `n`, `m`. -/
  | mulHigh (signed : Bool)
  /-- `crc32b`, `crc32h`, `crc32w`, `crc32x` and with `castagnoli` `crc32cb`, `crc32ch`, `crc32cw`,
  `crc32cx`: sources the 32-bit checksum `n` and the data `m`, of width `data`. -/
  | crc32 (castagnoli : Bool) (data : Width)
  /-- `nop`, `yield`, `sev`, `sevl` and `isb`: no effect on the registers, the flags or memory. -/
  | hint
  deriving DecidableEq, Repr

/-! ## Instructions -/

structure Instr where
  op : Op
  sz : Size
  /-- The destination; `none` is the zero register: the result is dropped (`cmp`, `tst`); a
  conditional compare and a hint have none. -/
  dst : Option (Loc Reg)
  srcs : List Src
  deriving DecidableEq, Repr

/-! ## Encodable forms -/

/-- An operand location: a general register. The flags are no operand, and a memory operand is
accessed only by a load or a store, which this file does not have. -/
def isGpr : Loc Reg → Bool
  | .reg (.x _) | .vreg _ => true
  | _ => false

/-- A general register or the zero register. -/
def Src.isReg : Src → Bool
  | .loc l => isGpr l
  | .zr => true
  | .imm _ => false

/-- The immediate of `add` and `sub`: 12 bits, or 12 bits shifted left by 12. -/
def addImm (v : BitVec 64) : Bool :=
  v.toNat < 4096 || (v.toNat % 4096 == 0 && v.toNat < 4096 * 4096)

/-- The immediate of the logical instructions (`DecodeBitMasks`): an element of 2, 4, …, `n` bits
that is a rotated run of ones (neither all zeros nor all ones), replicated to `n` bits. Such a
value is one that a rotation by the element's size does not change and in which each element has
one step from 0 to 1 and one back. -/
def bitmaskImm {n : Nat} (v : BitVec n) : Bool :=
  [2, 4, 8, 16, 32, 64].any fun e =>
    e ≤ n && v.rotateLeft (e % n) == v &&
      (v ^^^ v.rotateLeft 1).cpop.toNat == 2 * (n / e)

/-- Does the immediate fit the operand size (its bits above the size are 0)? -/
def fitsSize (sz : Size) (v : BitVec 64) : Bool :=
  (v.setWidth sz.width.bits).setWidth 64 == v

/-- Does the operation exist at this size with these operands? Where register number 31 is the
stack pointer (the first source and the destination of `add` and `sub` with an immediate or an
extended register, the destination of a logical immediate; not the destination of a form that
sets the flags) the zero register is not an operand. -/
def Op.encodable (sz : Size) (dst : Option (Loc Reg)) (srcs : List Src) : Op → Bool
  | .addSub _ setFlags mod =>
    match srcs, mod with
    | [n, .imm v], mod =>
      mod == .shift .lsl 0 && addImm v && n.isReg && n != .zr && (dst.isSome || setFlags)
    | [n, m], .shift sh k => n.isReg && m.isReg && sh != .ror && k < sz.width.bits
    | [n, m], .ext _ k => n.isReg && n != .zr && m.isReg && k ≤ 4 && (dst.isSome || setFlags)
    | _, _ => false
  | .logic op invert setFlags sh k =>
    (!setFlags || op == .and) &&
    match srcs with
    | [n, .imm v] =>
      !invert && sh == .lsl && k == 0 && n.isReg && (dst.isSome || setFlags) &&
        fitsSize sz v && bitmaskImm (v.setWidth sz.width.bits)
    | [n, m] => n.isReg && m.isReg && k < sz.width.bits
    | _ => false
  | .shift _ =>
    match srcs with
    | [n, .imm k] => n.isReg && k.toNat < sz.width.bits
    | [n, m] => n.isReg && m.isReg
    | _ => false
  | .un op => srcs.length == 1 && srcs.all Src.isReg && (op != .rev32 || sz == .x)
  | .mulAdd _ => srcs.length == 3 && srcs.all Src.isReg
  | .adcSbc _ _ | .div _ | .sel _ _ => srcs.length == 2 && srcs.all Src.isReg
  | .movWide op k =>
    k % 16 == 0 && k < sz.width.bits &&
    match dst, op, srcs with
    | some d, .movk, [.loc l, .imm v] => l == d && v.toNat < 65536
    | some _, .movz, [.imm v] | some _, .movn, [.imm v] => v.toNat < 65536
    | _, _, _ => false
  | .bitfield op r s =>
    r < sz.width.bits && s < sz.width.bits &&
    match op, dst, srcs with
    | .bfm, some d, [.loc l, n] => l == d && n.isReg
    | .bfm, _, _ => false
    | _, _, [n] => n.isReg
    | _, _, _ => false
  | .extr k => srcs.length == 2 && srcs.all Src.isReg && k < sz.width.bits
  | .condCmp .. =>
    dst.isNone &&
    match srcs with
    | [n, .imm v] => n.isReg && v.toNat < 32
    | [n, m] => n.isReg && m.isReg
    | _ => false
  | .mulAddLong _ _ => sz == .x && srcs.length == 3 && srcs.all Src.isReg
  | .mulHigh _ => sz == .x && srcs.length == 2 && srcs.all Src.isReg
  | .crc32 _ data => sz == .w && data != .w128 && srcs.length == 2 && srcs.all Src.isReg
  | .hint => sz == .x && dst.isNone && srcs.isEmpty

def Instr.encodable (i : Instr) : Bool :=
  i.dst.all isGpr && i.op.encodable i.sz i.dst i.srcs

end Zig.Isa.A64
