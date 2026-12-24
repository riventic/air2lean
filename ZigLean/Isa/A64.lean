import ZigLean.Crc
import ZigLean.Isa.Placement
import ZigLean.Permutation

/-!
# aarch64 instruction semantics for inline asm (A02 phase 4)

The aarch64 instance of the instruction model (`ZigLean/Isa/Core.lean`): the A64 base integer
instructions over general registers, at both operand sizes (`w` and `x` registers), with shifted
and extended register operands, immediates and the condition flags, and the CRC32 instructions
(FEAT_CRC32), which are over general registers too. That the target's CPU has a feature is the
translator's check (`Air2Lean/AsmFeatures.lean`), not a condition of the model.

What this file is: a hand-written reading of the Arm Architecture Reference Manual for A-profile
(DDI 0487, C6.2 and the shared pseudocode functions named below). Its evidence is the
differential test `tests/roadmap/asm-semantics/check-a64.sh`, which runs every form of the model
natively and compares results and flags, and `ZigLean/Isa/A64Vectors.lean`. That the CPU and the
compiled block do what this file says is the aarch64 half of premise ASM-07 (`docs/premises.md`);
the translator defines a covered aarch64 asm block over this model (`Air2Lean/AsmIsaA64.lean`).

## Machine state

The registers (`Reg`) are `x0` to `x30` and the condition flags `nzcv`. Register number 31 is
the zero register or the stack pointer, by instruction. The zero register is an operand of its
own (`Src.zr`; as a destination `none`), and the stack pointer is not modelled: a form in which
number 31 means `sp` is not encodable here with the zero register (`Op.encodable`).

`nzcv` holds the flags as the system register NZCV does (`mrs x0, nzcv`): N, Z, C, V in bits 31
to 28, every other bit 0. Unlike on x86, the flags are state: `adc`, `csel` and their kind read
them, and Zig declares no flag clobber for an aarch64 asm block, so a block that sets the flags
must clobber `nzcv` itself (`Block.check` rejects it otherwise), and one that reads them must
set them first.

## One rule for every instruction

An instruction is an operation (`Op`: a function of the source values and the flags), a size, a
destination and sources. `Instr.effect` reads the sources, applies `Op.eval` and writes the
result, and the flags if the operation sets them. So the footprint, and that a checked block is
independent of its operand placement, are proved once for the family, not per operation; a new
operation is a case of `Op`.

No instruction of this file faults. A division by zero gives 0 (`udiv`, `sdiv`), where x86 `div`
raises #DE.
-/

namespace Zig.Isa.A64

/-- A register that a block can name: `x0` to `x30`, or the condition flags. -/
inductive Reg where
  | x (n : Fin 31)
  | nzcv
  deriving DecidableEq, Repr

/-- Registers that no block may write, even as a declared clobber: `x18` (the platform register:
Apple and Windows reserve it), `x19` (LLVM's base pointer in a function with a realigned dynamic
frame) and `x29` (the frame pointer). LLVM only warns about a clobber of a reserved register and
does not preserve it. -/
def Reg.reserved : Reg → Bool
  | .x n => n == 18 || n == 19 || n == 29
  | .nzcv => false

def flagsLoc : Loc Reg := .reg .nzcv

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

/-- `ConditionHolds`. -/
def Cond.holds (f : Flags) : Cond → Bool
  | .eq => f.z
  | .ne => !f.z
  | .cs => f.c
  | .cc => !f.c
  | .mi => f.n
  | .pl => !f.n
  | .vs => f.v
  | .vc => !f.v
  | .hi => f.c && !f.z
  | .ls => !(f.c && !f.z)
  | .ge => f.n == f.v
  | .lt => f.n != f.v
  | .gt => f.n == f.v && !f.z
  | .le => !(f.n == f.v && !f.z)
  | .al => true
  | .nv => true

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

/-- `AddWithCarry`: the sum and its flags. -/
def addWithCarry {n : Nat} (x y : BitVec n) (carry : Bool) : BitVec n × Flags :=
  let r := x + y + (BitVec.ofBool carry).setWidth n
  (r, { n := r.msb, z := r == 0
        c := decide (2 ^ n ≤ x.toNat + y.toNat + carry.toNat)
        v := decide (r.toInt ≠ x.toInt + y.toInt + carry.toNat) })

/-- `ShiftReg`; the amount is less than `n` (`Op.encodable`) or reduced modulo `n`. -/
def Shift.eval {n : Nat} (v : BitVec n) (k : Nat) : Shift → BitVec n
  | .lsl => v <<< k
  | .lsr => v >>> k
  | .asr => v.sshiftRight k
  | .ror => v.rotateRight k

/-- `ExtendReg` without its shift: the low 8, 16, 32 or 64 bits, extended (or cut) to `n`. -/
def Ext.eval {n : Nat} (v : BitVec 64) : Ext → BitVec n
  | .uxtb => (v.setWidth 8).setWidth n
  | .uxth => (v.setWidth 16).setWidth n
  | .uxtw => (v.setWidth 32).setWidth n
  | .uxtx => v.setWidth n
  | .sxtb => (v.setWidth 8).signExtend n
  | .sxth => (v.setWidth 16).signExtend n
  | .sxtw => (v.setWidth 32).signExtend n
  | .sxtx => v.signExtend n

def Mod.eval {n : Nat} (v : BitVec 64) : Mod → BitVec n
  | .shift sh k => sh.eval (v.setWidth n) k
  | .ext e k => (e.eval v : BitVec n) <<< k

def LogicOp.eval {n : Nat} (a b : BitVec n) : LogicOp → BitVec n
  | .and => a &&& b
  | .orr => a ||| b
  | .eor => a ^^^ b

/-- `rev16` swaps the bytes of each halfword, `rev32` (64-bit form only) those of each word.
`cls` counts the bits after the sign bit that equal it. -/
def UnOp.eval {n : Nat} (a : BitVec n) : UnOp → BitVec n
  | .clz => a.clz
  | .cls => (a ^^^ a.sshiftRight 1).clz - 1
  | .rbit => a.reverse
  | .rev => Zig.byteSwap a
  | .rev16 =>
    let low := BitVec.ofNat n 0x00ff00ff00ff00ff
    ((a &&& low) <<< 8) ||| ((a >>> 8) &&& low)
  | .rev32 => (Zig.byteSwap a).rotateRight 32

/-- `ubfm`, `sbfm` and `bfm` with the immediates `r` and `s`: for `r ≤ s` the field is the bits `r`
to `s` of `v`, moved to bit 0; else it is the low `s + 1` bits, moved to bit `n - r`. -/
def BfOp.eval {n : Nat} (old v : BitVec n) (r s : Nat) (op : BfOp) : BitVec n :=
  let low := if r ≤ s then r else 0
  let pos := if r ≤ s then 0 else n - r
  let width := s + 1 - low
  let field := (v >>> low).setWidth width
  match op with
  | .ubfm => field.setWidth n <<< pos
  | .sbfm => field.signExtend n <<< pos
  | .bfm => (old &&& ~~~((BitVec.allOnes width).setWidth n <<< pos)) ||| (field.setWidth n <<< pos)

/-- The smallest width that has the bits below `k`. -/
def lowWidth (k : Nat) : Width :=
  if k ≤ 8 then .w8 else if k ≤ 16 then .w16 else if k ≤ 32 then .w32 else .w64

/-- Source `k` cut to `n` bits. -/
def arg (n : Nat) (vs : List (BitVec 64)) (k : Nat) : BitVec n := (vs[k]?.getD 0).setWidth n

/-- The result of an operation at `n` bits on its source values (each zero-extended from the
width it is read at) and the flags, and the flags it computes (written only by an operation with
`Op.setsFlags`). -/
def Op.eval (n : Nat) (vs : List (BitVec 64)) (f : Flags) : Op → BitVec n × Flags
  | .addSub sub _ mod =>
    let m : BitVec n := mod.eval (vs[1]?.getD 0)
    if sub then addWithCarry (arg n vs 0) (~~~m) true else addWithCarry (arg n vs 0) m false
  | .adcSbc sub _ =>
    let m := arg n vs 1
    addWithCarry (arg n vs 0) (if sub then ~~~m else m) f.c
  | .logic op invert _ sh k =>
    let m := sh.eval (arg n vs 1) k
    let r := op.eval (arg n vs 0) (if invert then ~~~m else m)
    (r, { n := r.msb, z := r == 0, c := false, v := false })
  | .shift sh => (sh.eval (arg n vs 0) ((arg n vs 1).toNat % n), f)
  | .un op => (op.eval (arg n vs 0), f)
  | .mulAdd sub =>
    let p := arg n vs 0 * arg n vs 1
    (if sub then arg n vs 2 - p else arg n vs 2 + p, f)
  | .div signed =>
    (if signed then (arg n vs 0).sdiv (arg n vs 1) else arg n vs 0 / arg n vs 1, f)
  | .movWide op k =>
    (match op with
      | .movz => arg n vs 0 <<< k
      | .movn => ~~~(arg n vs 0 <<< k)
      | .movk => (arg n vs 0 &&& ~~~(BitVec.ofNat n 0xffff <<< k)) ||| (arg n vs 1 <<< k), f)
  | .sel op c =>
    (if c.holds f then arg n vs 0 else
      match op with
      | .csel => arg n vs 1
      | .csinc => arg n vs 1 + 1
      | .csinv => ~~~(arg n vs 1)
      | .csneg => -(arg n vs 1), f)
  | .bitfield op r s =>
    (match op with
      | .bfm => BfOp.eval (arg n vs 0) (arg n vs 1) r s op
      | _ => BfOp.eval 0 (arg n vs 0) r s op, f)
  | .extr k => ((arg n vs 1 >>> k) ||| (arg n vs 0 <<< (n - k)), f)
  | .condCmp sub other c =>
    let m := arg n vs 1
    (0, if c.holds f then
        (if sub then addWithCarry (arg n vs 0) (~~~m) true else addWithCarry (arg n vs 0) m false).2
      else other)
  | .mulAddLong signed sub =>
    let long (k : Nat) : BitVec n :=
      if signed then (arg 32 vs k).signExtend n else (arg 32 vs k).setWidth n
    let p := long 0 * long 1
    (if sub then arg n vs 2 - p else arg n vs 2 + p, f)
  | .mulHigh signed =>
    let long (k : Nat) : BitVec (n + n) :=
      if signed then (arg n vs k).signExtend (n + n) else (arg n vs k).setWidth (n + n)
    (((long 0 * long 1) >>> n).setWidth n, f)
  | .crc32 castagnoli data =>
    ((Crc.crc32 (if castagnoli then Crc.castagnoli else Crc.ieee) (arg 32 vs 0)
      (arg data.bits vs 1)).setWidth n, f)
  | .hint => (0, f)

/-- The widths at which the operation reads its sources. An extended register is read at 32
bits, for `uxtx` and `sxtx` at the operand size. The source of a bit-field move is read up to the
field's last bit (`sxtw x0, w1` does not depend on the upper half of `x1`). -/
def Op.srcWidths (sz : Size) : Op → List Width
  | .addSub _ _ (.ext e _) => [sz.width, if e = .uxtx ∨ e = .sxtx then sz.width else .w32]
  | .addSub _ _ (.shift _ _) | .adcSbc _ _ | .logic .. | .shift _ | .div _ | .sel _ _ =>
    [sz.width, sz.width]
  | .un _ => [sz.width]
  | .mulAdd _ => [sz.width, sz.width, sz.width]
  | .extr _ | .condCmp .. | .mulHigh _ => [sz.width, sz.width]
  | .bitfield .bfm _ s => [sz.width, lowWidth (s + 1)]
  | .bitfield _ _ s => [lowWidth (s + 1)]
  | .mulAddLong _ _ => [.w32, .w32, .w64]
  | .crc32 _ data => [.w32, data]
  | .hint => []
  | .movWide .movk _ => [sz.width, .w64]
  | .movWide _ _ => [.w64]

def Op.setsFlags : Op → Bool
  | .addSub _ s _ | .adcSbc _ s | .logic _ _ s _ _ => s
  | .condCmp .. => true
  | _ => false

def Op.readsFlags : Op → Bool
  | .adcSbc _ _ | .sel _ _ | .condCmp .. => true
  | _ => false

/-! ## Instructions -/

structure Instr where
  op : Op
  sz : Size
  /-- The destination; `none` is the zero register: the result is dropped (`cmp`, `tst`); a
  conditional compare and a hint have none. -/
  dst : Option (Loc Reg)
  srcs : List Src
  deriving DecidableEq, Repr

/-- The value of a source read at width `w`, zero-extended. -/
def Src.val (s : State Reg) (w : Width) : Src → BitVec 64
  | .loc l => (s.get w l).setWidth 64
  | .zr => 0
  | .imm v => v

/-- The sources with the widths they are read at. -/
def Instr.operands (i : Instr) : List (Src × Width) := i.srcs.zip (i.op.srcWidths i.sz)

/-- The values of the sources. -/
def Instr.vals (i : Instr) (s : State Reg) : List (BitVec 64) :=
  i.operands.map fun a => a.1.val s a.2

def Instr.result (i : Instr) (s : State Reg) : BitVec i.sz.width.bits × Flags :=
  i.op.eval i.sz.width.bits (i.vals s) (Flags.ofBits (s flagsLoc))

/-- The writes: the destination, then the flags. -/
def Instr.effect (i : Instr) (s : State Reg) : List (Write Reg) :=
  (match i.dst with
    | some l => [⟨i.sz.width, l, (i.result s).1⟩]
    | none => []) ++
  if i.op.setsFlags then [⟨.w64, flagsLoc, (i.result s).2.toBits⟩] else []

def Instr.step (i : Instr) (s : State Reg) : State Reg := (i.effect s).foldl State.write s

def Src.locs : Src → List (Loc Reg)
  | .loc l => [l]
  | _ => []

def Instr.reads (i : Instr) : List (Loc Reg × Width) :=
  (i.operands.flatMap fun a => a.1.locs.map (·, a.2)) ++
    if i.op.readsFlags then [(flagsLoc, .w64)] else []

def Instr.writes (i : Instr) : List (Loc Reg × Width) :=
  i.dst.toList.map (·, i.sz.width) ++ if i.op.setsFlags then [(flagsLoc, .w64)] else []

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
  | .crc32 .. => sz == .w && srcs.length == 2 && srcs.all Src.isReg
  | .hint => sz == .x && dst.isNone && srcs.isEmpty

def Instr.encodable (i : Instr) : Bool :=
  i.dst.all isGpr && i.op.encodable i.sz i.dst i.srcs

instance : InstrSet Instr Reg where
  step := Instr.step
  fault _ _ := none
  mayFault _ := false
  encodable := Instr.encodable
  reads := Instr.reads
  writes := Instr.writes
  reserved := Reg.reserved
  fault_eq_none _ _ _ := rfl

/-- One decoded aarch64 asm block. -/
abbrev Block := Zig.Isa.Block Instr Reg

/-! ## Placement: proved for the family, not per operation -/

def Src.place (f : Loc Reg → Loc Reg) : Src → Src
  | .loc l => .loc (f l)
  | .zr => .zr
  | .imm v => .imm v

/-- The instruction with its operands placed. -/
def Instr.place (f : Loc Reg → Loc Reg) (i : Instr) : Instr :=
  { i with dst := i.dst.map f, srcs := i.srcs.map (Src.place f) }

/-- The operands that the instruction names. -/
def Instr.locs (i : Instr) : List (Loc Reg) :=
  i.operands.flatMap (·.1.locs) ++ i.dst.toList

theorem Instr.effect_writes (i : Instr) (s : State Reg) :
    (i.effect s).map (fun e => (e.l, e.w)) = i.writes := by
  rcases i with ⟨op, sz, dst, srcs⟩
  cases dst <;> cases h : op.setsFlags <;> simp [Instr.effect, Instr.writes, h]

theorem Instr.operands_place (f : Loc Reg → Loc Reg) (i : Instr) :
    (i.place f).operands = i.operands.map fun a => (a.1.place f, a.2) := by
  simp [Instr.operands, Instr.place, List.zip_map_left, Prod.map]

theorem Src.val_place {f : Loc Reg → Loc Reg} {s p : State Reg} {w : Width} {a : Src}
    (h : ∀ l ∈ a.locs, p.get w (f l) = s.get w l) : (a.place f).val p w = a.val s w := by
  cases a with
  | loc l => simp [Src.place, Src.val, h l (by simp [Src.locs])]
  | zr => rfl
  | imm v => rfl

theorem Instr.vals_place {f : Loc Reg → Loc Reg} {i : Instr} {s p : State Reg}
    (h : ∀ lw ∈ i.reads, p.get lw.2 (f lw.1) = s.get lw.2 lw.1) : (i.place f).vals p = i.vals s := by
  simp only [Instr.vals, Instr.operands_place, List.map_map]
  apply List.map_congr_left
  intro a ha
  refine Src.val_place fun l hl => h (l, a.2) ?_
  simp only [Instr.reads, List.mem_append, List.mem_flatMap, List.mem_map]
  exact .inl ⟨a, ha, l, hl, rfl⟩

/-- The result of an operation that does not read the flags does not depend on them. -/
theorem Op.eval_flags {op : Op} (h : op.readsFlags = false) (n : Nat) (vs : List (BitVec 64))
    (f g : Flags) : (op.eval n vs f).1 = (op.eval n vs g).1 ∧
      (op.setsFlags = true → (op.eval n vs f).2 = (op.eval n vs g).2) := by
  cases op <;> simp_all [Op.eval, Op.setsFlags, Op.readsFlags]

theorem Instr.result_place {f : Loc Reg → Loc Reg} (hf : ∀ r, f (.reg r) = .reg r) {i : Instr}
    {s p : State Reg} (h : ∀ lw ∈ i.reads, p.get lw.2 (f lw.1) = s.get lw.2 lw.1) :
    ((i.place f).result p).1 = (i.result s).1 ∧
      (i.op.setsFlags = true → ((i.place f).result p).2 = (i.result s).2) := by
  simp only [Instr.result, Instr.vals_place h]
  cases hr : i.op.readsFlags with
  | false => exact Op.eval_flags hr _ _ _ _
  | true =>
    have hp : p flagsLoc = s flagsLoc := by
      have := h (flagsLoc, .w64) (by simp [Instr.reads, hr])
      simpa [State.get, flagsLoc, hf] using this
    rw [hp]
    exact ⟨rfl, fun _ => rfl⟩

theorem Instr.effect_place {f : Loc Reg → Loc Reg} (hf : ∀ r, f (.reg r) = .reg r) {i : Instr}
    {s p : State Reg} (h : ∀ lw ∈ i.reads, p.get lw.2 (f lw.1) = s.get lw.2 lw.1) :
    (i.place f).effect p = (i.effect s).map (Write.place f) := by
  obtain ⟨h1, h2⟩ := Instr.result_place hf h
  have hflags : (if i.op.setsFlags then
        [(⟨.w64, flagsLoc, ((i.place f).result p).2.toBits⟩ : Write Reg)] else []) =
      (if i.op.setsFlags then [(⟨.w64, flagsLoc, (i.result s).2.toBits⟩ : Write Reg)]
        else []).map (Write.place f) := by
    split
    · rename_i hs
      simp [Write.place, flagsLoc, hf, h2 hs]
    · rfl
  have hdst : (match (i.place f).dst with
        | some l => [(⟨i.sz.width, l, ((i.place f).result p).1⟩ : Write Reg)]
        | none => []) =
      (match i.dst with
        | some l => [(⟨i.sz.width, l, (i.result s).1⟩ : Write Reg)]
        | none => []).map (Write.place f) := by
    rw [h1]
    cases hd : i.dst <;> simp [Instr.place, hd, Write.place]
  unfold Instr.effect
  rw [List.map_append, ← hflags, ← hdst]
  rfl

theorem Instr.locs_place (f : Loc Reg → Loc Reg) (i : Instr) :
    (i.place f).locs = i.locs.map f := by
  have hsrc : ∀ a : Src, (a.place f).locs = a.locs.map f := by intro a; cases a <;> rfl
  have hdst : (i.place f).dst.toList = i.dst.toList.map f := by
    cases hd : i.dst <;> simp [Instr.place, hd]
  simp [Instr.locs, Instr.operands_place, List.flatMap_map, List.map_flatMap, hsrc, hdst]

theorem Instr.mem_locs {i : Instr} {l : Loc Reg} (h : l ∈ i.locs) :
    (∃ w, (l, w) ∈ i.reads) ∨ ∃ w, (l, w) ∈ i.writes := by
  simp only [Instr.locs, List.mem_append, List.mem_flatMap] at h
  rcases h with ⟨a, ha, hl⟩ | h
  · refine .inl ⟨a.2, ?_⟩
    simp only [Instr.reads, List.mem_append, List.mem_flatMap, List.mem_map]
    exact .inl ⟨a, ha, l, hl, rfl⟩
  · exact .inr ⟨i.sz.width, List.mem_append.mpr (.inl (List.mem_map.mpr ⟨l, h, rfl⟩))⟩

instance : PlacedInstrSet Instr Reg where
  effect := Instr.effect
  place := Instr.place
  locs := Instr.locs
  step_eq_effect _ _ := rfl
  effect_writes := Instr.effect_writes
  effect_place := Instr.effect_place
  fault_place _ _ _ _ _ := rfl
  locs_place := Instr.locs_place
  mem_locs := Instr.mem_locs

/-! ## The simp set of an aarch64 block (`ZigLean/Isa/Core.lean`) -/

@[zig_unfold] theorem step_eq (i : Instr) (s : State Reg) : InstrSet.step i s = i.step s := rfl

@[zig_unfold] theorem fault_eq (i : Instr) (s : State Reg) : InstrSet.fault i s = none := rfl

/-- The flags that a block wrote, read back. -/
@[zig_unfold] theorem Flags.ofBits_toBits (f : Flags) : Flags.ofBits f.toBits = f := by
  rcases f with ⟨n, z, c, v⟩
  cases n <;> cases z <;> cases c <;> cases v <;> decide

attribute [zig_unfold] Instr.step Instr.effect Instr.result Instr.vals Instr.operands State.write
  Op.srcWidths Op.setsFlags Op.eval Src.val Size.width arg Mod.eval Shift.eval Ext.eval
  LogicOp.eval UnOp.eval BfOp.eval lowWidth addWithCarry flagsLoc Cond.holds

/-- The sum and the carry of `addWithCarry` are the sum of the naturals: what a proof about a
carry chain needs (`attribute [-zig_unfold] addWithCarry in` keeps `simp [zig_unfold]` from
unfolding the sum). -/
theorem addWithCarry_toNat {n : Nat} (x y : BitVec n) (c : Bool) :
    (addWithCarry x y c).1.toNat + 2 ^ n * (addWithCarry x y c).2.c.toNat =
      x.toNat + y.toNat + c.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  have hc : c.toNat ≤ 1 := by cases c <;> decide
  simp only [addWithCarry, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofBool, ← Nat.add_mod]
  generalize 2 ^ n = p at *
  by_cases h : p ≤ x.toNat + y.toNat + c.toNat
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    simp only [h, decide_true, Bool.toNat_true]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp [h]

/-- `sub`: the sum with the inverted operand and a carry in is the difference. -/
theorem addWithCarry_not {n : Nat} (x y : BitVec n) :
    (addWithCarry x (~~~y) true).1 = x - y := by
  have : x + ~~~y + (BitVec.ofBool true).setWidth n = x - y := by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp
  simpa [addWithCarry] using this

theorem cmp_z {n : Nat} (x y : BitVec n) :
    (addWithCarry x (~~~y) true).2.z = decide (x = y) := by
  have h : (addWithCarry x (~~~y) true).2.z = ((addWithCarry x (~~~y) true).1 == 0) := rfl
  rw [h, addWithCarry_not, Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg (· + y) h
    simpa [BitVec.sub_add_cancel] using this
  · rintro rfl; simp

theorem cmp_c {n : Nat} (x y : BitVec n) :
    (addWithCarry x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  have := x.isLt
  have := y.isLt
  simp only [addWithCarry, BitVec.toNat_not, Bool.toNat_true]
  congr 1
  apply propext
  omega

theorem cmp_nv {n : Nat} (h : 0 < n) (x y : BitVec n) :
    ((addWithCarry x (~~~y) true).2.n == (addWithCarry x (~~~y) true).2.v) =
      decide (y.toInt ≤ x.toInt) := by
  cases n with
  | zero => omega
  | succ n =>
    have h1 : (addWithCarry x (~~~y) true).2.n = (addWithCarry x (~~~y) true).1.msb := rfl
    have h2 : (addWithCarry x (~~~y) true).2.v = decide ((addWithCarry x (~~~y) true).1.toInt ≠
      x.toInt + (~~~y).toInt + 1) := rfl
    have hn : (~~~y).toInt = - y.toInt - 1 := by
      have := y.isLt
      have := (~~~y).isLt
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_not]
      rw [Nat.pow_succ] at *
      split <;> split <;> omega
    rw [h1, h2, addWithCarry_not, BitVec.msb_eq_toInt, BitVec.toInt_sub, hn]
    have hx := BitVec.toInt_lt (x := x)
    have hx' := BitVec.le_toInt (x := x)
    have hy := BitVec.toInt_lt (x := y)
    have hy' := BitVec.le_toInt (x := y)
    simp only [Nat.add_sub_cancel] at *
    generalize x.toInt = a at *
    generalize y.toInt = b at *
    have hp : ((2 ^ (n + 1) : Nat) : Int) = 2 * 2 ^ n := by rw [Nat.pow_succ]; push_cast; omega
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq, decide_eq_decide]
    have h0 : (a - b).bmod (2 ^ (n + 1)) = a - b ∨ 2 ^ n ≤ a - b ∧ (a - b).bmod (2 ^ (n + 1)) = a - b - 2 * 2 ^ n
        ∨ a - b < - 2 ^ n ∧ (a - b).bmod (2 ^ (n + 1)) = a - b + 2 * 2 ^ n := by
      have hpos : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
      by_cases h1 : 2 ^ n ≤ a - b
      · refine .inr (.inl ⟨h1, ?_⟩)
        rw [← Int.sub_bmod_right, Int.bmod_eq_of_le] <;> omega
      by_cases h2 : a - b < - 2 ^ n
      · refine .inr (.inr ⟨h2, ?_⟩)
        rw [← Int.add_bmod_right, Int.bmod_eq_of_le] <;> omega
      · exact .inl (Int.bmod_eq_of_le (by omega) (by omega))
    generalize (a - b).bmod (2 ^ (n + 1)) = r at *
    generalize (2 : Int) ^ n = p at *
    omega
/-- What each condition says after `cmp x, y`: the comparison it is named for, unsigned (`cs`, `cc`,
`hi`, `ls`) or signed (`ge`, `lt`, `gt`, `le`). -/
theorem Cond.holds_cmp {n : Nat} (h : 0 < n) (x y : BitVec n) (c : Cond) :
    c.holds (addWithCarry x (~~~y) true).2 = match c with
      | .eq => decide (x = y)
      | .ne => decide (x ≠ y)
      | .cs => decide (y.toNat ≤ x.toNat)
      | .cc => decide (x.toNat < y.toNat)
      | .hi => decide (y.toNat < x.toNat)
      | .ls => decide (x.toNat ≤ y.toNat)
      | .ge => decide (y.toInt ≤ x.toInt)
      | .lt => decide (x.toInt < y.toInt)
      | .gt => decide (y.toInt < x.toInt)
      | .le => decide (x.toInt ≤ y.toInt)
      | .mi => (addWithCarry x (~~~y) true).2.n
      | .pl => !(addWithCarry x (~~~y) true).2.n
      | .vs => (addWithCarry x (~~~y) true).2.v
      | .vc => !(addWithCarry x (~~~y) true).2.v
      | .al | .nv => true := by
  have hu : x = y ↔ x.toNat = y.toNat := BitVec.toNat_inj.symm
  have hs : x = y ↔ x.toInt = y.toInt := BitVec.toInt_inj.symm
  cases c <;> simp only [Cond.holds, cmp_z, cmp_c, cmp_nv h, bne]
  case ne => simp
  case hi | ls | cc => rw [Bool.eq_iff_iff]; simp [hu] <;> omega
  case gt | le | lt => rw [Bool.eq_iff_iff]; simp [hs] <;> omega

end Zig.Isa.A64
