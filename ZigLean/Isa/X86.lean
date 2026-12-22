import ZigLean.Isa.Core
import ZigLean.Permutation

/-!
# x86_64 instruction semantics for inline asm (A02, premise ASM-07)

The translator turns an inline-asm block whose instructions are all in this file into a
*defined* function (`airIsa_<hash>`, `Air2Lean/AsmIsa.lean`): the block's decoded instruction
list, run on a small machine state (`ZigLean/Isa/Core.lean`: locations, blocks, the footprint
check). A fact about such a block (`bswap` is an involution, `divl` gives quotient and remainder)
is a theorem about this file's definitions, not a hypothesis.

What this file is: a hand-written reading of the Intel SDM vol. 2 and the AMD APM vol. 3 for the
general-register instructions below, at every operand width. It is trusted (premise ASM-07,
`docs/premises.md`); its evidence is `ZigLean/Isa/X86Vectors.lean` (the native observations of
`tests/roadmap/asm-semantics`, kernel-checked against these definitions) and the differential
test of `examples/asm` on x86_64 hardware.

The registers (`Reg`) are the general registers by number: 0 = `rax`, 1 = `rcx`, 2 = `rdx`,
3 = `rbx`, 4 = `rsp`, …

Flags are not state: no instruction of this file reads a flag (`adc`, `setcc`, `cmovcc` and the
conditional jumps are not modelled, so a block with one is not covered). The qualified backend
declares the flags clobbered for every x86 asm block (`src/codegen/llvm/FuncGen.zig`
`airAssembly` appends `~{dirflag},~{fpsr},~{flags}`), so an instruction's flag writes need no
`cc` clobber.

## Faults

`Instr.fault` is the instruction's own fault condition on the current state: `div` raises #DE
(`Fault.trap`) for a zero divisor and for a quotient that does not fit. `bsr`/`bsf` of zero
leave the destination undefined (Intel) or unchanged (AMD): the model chooses neither
(`Fault.unspecified`, a conservative `Zig.Error.unspecified` in the wrapper).
-/

namespace Zig.Isa.X86

abbrev Reg := Fin 16

def rax : Loc Reg := .reg 0
def rdx : Loc Reg := .reg 2

abbrev Fault := Zig.Isa.Fault

/-- A source operand: a location or an immediate (already sign-extended to 64 bits). -/
inductive Src where
  | loc (l : Loc Reg)
  | imm (v : BitVec 64)
  deriving DecidableEq, Repr

inductive BinOp where
  | mov | add | sub | and | or | xor
  deriving DecidableEq, Repr

inductive UnOp where
  | inc | dec | neg | not | bswap
  deriving DecidableEq, Repr

inductive CntOp where
  | lzcnt | tzcnt | popcnt | bsr | bsf
  deriving DecidableEq, Repr

/-- The modelled instructions, in AT&T operand order (source, then destination). -/
inductive Instr where
  /-- `mov`, `add`, `sub`, `and`, `or`, `xor`. -/
  | bin (op : BinOp) (w : Width) (src : Src) (dst : Loc Reg)
  /-- `inc`, `dec`, `neg`, `not`, `bswap`. -/
  | un (op : UnOp) (w : Width) (dst : Loc Reg)
  /-- `lzcnt`, `tzcnt`, `popcnt`, `bsr`, `bsf`. -/
  | cnt (op : CntOp) (w : Width) (src dst : Loc Reg)
  | xchg (w : Width) (a b : Loc Reg)
  /-- Unsigned divide of `rdx:rax` (8-bit: of `ax`) by the operand. -/
  | div (w : Width) (src : Loc Reg)
  deriving DecidableEq, Repr

def Src.val (s : State Reg) (w : Width) : Src → BitVec w.bits
  | .loc l => s.get w l
  | .imm v => v.setWidth w.bits

/-- Source value, then the old destination value, at the operand width. -/
def BinOp.eval {n : Nat} : BinOp → BitVec n → BitVec n → BitVec n
  | .mov, a, _ => a
  | .add, a, b => b + a
  | .sub, a, b => b - a
  | .and, a, b => b &&& a
  | .or, a, b => b ||| a
  | .xor, a, b => b ^^^ a

def UnOp.eval {n : Nat} : UnOp → BitVec n → BitVec n
  | .inc, a => a + 1
  | .dec, a => a - 1
  | .neg, a => -a
  | .not, a => ~~~a
  | .bswap, a => Zig.byteSwap a

/-- `lzcnt` and `tzcnt` of zero are the operand size. `bsr` is the index of the highest set
bit, `bsf` of the lowest one; both are meaningful only for a nonzero source (`Instr.fault`). -/
def CntOp.eval {n : Nat} : CntOp → BitVec n → BitVec n
  | .lzcnt, a => a.clz
  | .tzcnt, a => a.ctz
  | .popcnt, a => a.cpop
  | .bsr, a => BitVec.ofNat n (n - 1) - a.clz
  | .bsf, a => a.ctz

/-- The dividend and the divisor of `div`. -/
def divOperands (s : State Reg) (w : Width) (src : Loc Reg) : Nat × Nat :=
  (match w with
    | .w8 => (s.get .w16 rax).toNat
    | _ => (s.get w rdx).toNat * 2 ^ w.bits + (s.get w rax).toNat,
   (s.get w src).toNat)

def Instr.step : Instr → State Reg → State Reg
  | .bin op w src dst, s => s.set w dst (op.eval (src.val s w) (s.get w dst))
  | .un op w dst, s => s.set w dst (op.eval (s.get w dst))
  | .cnt op w src dst, s => s.set w dst (op.eval (s.get w src))
  | .xchg w a b, s => (s.set w a (s.get w b)).set w b (s.get w a)
  | .div w src, s =>
    let nd := divOperands s w src
    match w with
    -- `al` is the quotient, `ah` the remainder.
    | .w8 => s.set .w16 rax (BitVec.ofNat _ (nd.1 % nd.2 * 256 + nd.1 / nd.2))
    | _ => (s.set w rax (BitVec.ofNat _ (nd.1 / nd.2))).set w rdx (BitVec.ofNat _ (nd.1 % nd.2))

/-- The instruction's fault on the state it runs in, if any (`Fault.trap` is #DE). -/
def Instr.fault : Instr → State Reg → Option Fault
  | .div w src, s =>
    let nd := divOperands s w src
    if nd.2 = 0 ∨ 2 ^ w.bits ≤ nd.1 / nd.2 then some .trap else none
  | .cnt .bsr w src _, s => if s.get w src = 0 then some .unspecified else none
  | .cnt .bsf w src _, s => if s.get w src = 0 then some .unspecified else none
  -- `bswap` of a 16-bit register is undefined (Intel SDM vol. 2A, BSWAP); `Block.check`
  -- rejects it and the 8-bit form, which has no encoding.
  | .un .bswap .w16 _, _ => some .unspecified
  | .un .bswap .w8 _, _ => some .unspecified
  | _, _ => none

/-- Can the instruction fault on some state? (`bswap` at 8 or 16 bits is not listed:
`Block.check` rejects it.) -/
def Instr.mayFault : Instr → Bool
  | .div _ _ => true
  | .cnt .bsr _ _ _ => true
  | .cnt .bsf _ _ _ => true
  | _ => false

/-- Does the instruction exist in this form? -/
def Instr.encodable : Instr → Bool
  | .bin _ _ (.loc l) dst => !(l.isMem && dst.isMem)
  | .bin _ _ (.imm _) _ => true
  | .un .bswap w dst => (w = .w32 || w = .w64) && !dst.isMem
  | .un _ _ _ => true
  | .cnt _ w _ dst => w != .w8 && !dst.isMem
  | .xchg _ a b => !(a.isMem && b.isMem)
  | .div _ _ => true

def Src.reads (w : Width) : Src → List (Loc Reg × Width)
  | .loc l => [(l, w)]
  | .imm _ => []

/-- The locations whose value the instruction's result depends on. `xor` and `sub` of a
location with itself give 0 whatever it held (the zeroing idiom). -/
def Instr.reads : Instr → List (Loc Reg × Width)
  | .bin .mov w src _ => src.reads w
  | .bin op w src dst =>
    if (op = .xor || op = .sub) && src = .loc dst then [] else src.reads w ++ [(dst, w)]
  | .un _ w dst => [(dst, w)]
  | .cnt _ w src _ => [(src, w)]
  | .xchg w a b => [(a, w), (b, w)]
  | .div .w8 src => [(src, .w8), (rax, .w16)]
  | .div w src => [(src, w), (rax, w), (rdx, w)]

def Instr.writes : Instr → List (Loc Reg × Width)
  | .bin _ w _ dst => [(dst, w)]
  | .un _ w dst => [(dst, w)]
  | .cnt _ w _ dst => [(dst, w)]
  | .xchg w a b => [(a, w), (b, w)]
  | .div .w8 _ => [(rax, .w16)]
  | .div w _ => [(rax, w), (rdx, w)]

theorem Instr.fault_eq_none {i : Instr} (he : i.encodable = true) (hf : i.mayFault = false)
    (s : State Reg) : i.fault s = none := by
  cases i with
  | bin op w src dst => rfl
  | un op w dst =>
    cases op <;> first | rfl | (cases w <;> first | rfl | simp [Instr.encodable] at he)
  | cnt op w src dst => cases op <;> first | rfl | simp [Instr.mayFault] at hf
  | xchg w a b => rfl
  | div w src => simp [Instr.mayFault] at hf

instance : InstrSet Instr Reg where
  step := Instr.step
  fault := Instr.fault
  mayFault := Instr.mayFault
  encodable := Instr.encodable
  reads := Instr.reads
  writes := Instr.writes
  reserved r := r == 4 -- `rsp`
  fault_eq_none := Instr.fault_eq_none

/-- One decoded x86_64 asm block. -/
abbrev Block := Zig.Isa.Block Instr Reg

/-! ## The simp set of an x86_64 block

`simp [zig_unfold]` runs a literal block (`ZigLean/Isa/Core.lean`); the lemmas below remove the cuts
and the `Nat` round trip of `div` for operands that came from narrower `BitVec`s. -/

@[zig_unfold] theorem step_eq (i : Instr) (s : State Reg) : InstrSet.step i s = i.step s := rfl

@[zig_unfold] theorem fault_eq (i : Instr) (s : State Reg) : InstrSet.fault i s = i.fault s := rfl

attribute [zig_unfold] Instr.step Instr.fault Src.val BinOp.eval UnOp.eval CntOp.eval divOperands
  rax rdx

/-- A `BitVec n` as a number is below every `k ≥ 2 ^ n`: the cuts of a read vanish. -/
@[zig_unfold] theorem toNat_mod_of_pow_le {n : Nat} (v : BitVec n) {k : Nat} (h : 2 ^ n ≤ k) :
    v.toNat % k = v.toNat :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt h)

/-- The quotient of `div` with a zero upper half is `BitVec` division. -/
@[zig_unfold] theorem ofNat_toNat_div {n : Nat} (a b : BitVec n) :
    BitVec.ofNat n (a.toNat / b.toNat) = a / b := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt)]

/-- The remainder of `div` with a zero upper half is `BitVec` remainder. -/
@[zig_unfold] theorem ofNat_toNat_mod {n : Nat} (a b : BitVec n) :
    BitVec.ofNat n (a.toNat % b.toNat) = a % b := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.isLt)]

/-- A quotient of an `n`-bit dividend fits `n` bits: no #DE for overflow. -/
@[zig_unfold] theorem pow_le_toNat_div {n : Nat} (a : BitVec n) (d : Nat) {k : Nat}
    (h : 2 ^ n ≤ k) : (k ≤ a.toNat / d) = False :=
  eq_false (Nat.not_le.mpr
    (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt) h))

@[zig_unfold] theorem toNat_eq_zero {n : Nat} (a : BitVec n) : (a.toNat = 0) = (a = 0) := by
  apply propext
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    simpa using h
  · intro h
    simp [h]

end Zig.Isa.X86
