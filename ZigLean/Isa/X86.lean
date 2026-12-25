import ZigLean.Isa.Core
import ZigLean.Isa.X86Arith
import ZigLean.Isa.X86Syntax
import ZigLean.Isa.X86Vector
import ZigLean.Permutation

/-!
# x86_64 instruction semantics for inline asm (A02, premise ASM-07)

The translator turns an inline-asm block whose instructions are all in this file (their types are in
`ZigLean/Isa/X86Syntax.lean`) into a *defined* function (`airIsa_<hash>`,
`Air2Lean/AsmIsaBlock.lean`): the block's decoded instruction list, run on a small machine state
(`ZigLean/Isa/Core.lean`: the state, blocks, the footprint check). A fact about such a block (`bswap`
is an involution, `divl` gives quotient and remainder) is a theorem about this file's definitions,
not a hypothesis.

What this file is: a hand-written reading of the Intel SDM vol. 2 and the AMD APM vol. 3 for the
general-register instructions below, at every operand width, and for the 128-bit vector instructions
(`Instr.vec`; what they compute is `ZigLean/Isa/X86Vector.lean`). It is trusted (premise ASM-07,
`docs/premises.md`); its evidence is `ZigLean/Isa/X86Vectors.lean` (the native observations of
`tests/roadmap/asm-semantics`, kernel-checked against these definitions), the differential
test of `examples/asm` on x86_64 hardware, and for the vector instructions the native rows of
`tests/roadmap/asm-semantics/check-x86-vector.sh`.

A vector instruction reads and writes the low 128 bits of the registers. What a VEX form does to the bits
above them (it clears them, the legacy form keeps them) is not state: no operand of a block has them
(`ZigLean/Isa/Core.lean`).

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

The legacy SSE form of a vector instruction raises #GP for a memory operand whose address is no multiple of
16. The state has no addresses, so the model has these forms on registers only (`Instr.encodable`); a VEX
form accepts every address (Intel SDM vol. 1, 14.9).
-/

namespace Zig.Isa.X86

def rax : Loc Reg := .reg (.gpr 0)
def rdx : Loc Reg := .reg (.gpr 2)
def xmm0 : Loc Reg := .reg (.xmm 0)

abbrev Fault := Zig.Isa.Fault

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

/-- The result, from the sources and the value of `xmm0`, which only `sha256rnds2` depends on. -/
def VecOp.eval : VecOp → (src2 src1 xmm0 : BitVec 128) → BitVec 128
  | .paddd, a, b, _ => X86.paddd a b
  | .palignr n, a, b, _ => X86.palignr n a b
  | .sha256msg1, a, b, _ => X86.sha256msg1 a b
  | .sha256msg2, a, b, _ => X86.sha256msg2 a b
  | .sha256rnds2, a, b, c => X86.sha256rnds2 a b c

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
  | .vec op _ src2 src1 dst, s =>
    s.set .w128 dst (op.eval (s.get .w128 src2) (s.get .w128 src1) (s.get .w128 xmm0))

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

/-- Does the instruction exist in this form? None but the vector instructions has a 128-bit operand or an
operand in a vector register: `mov` with one is another instruction. A vector instruction has memory for
`src2` in its VEX form only (module comment, Faults). -/
def Instr.encodable : Instr → Bool
  | .bin _ w (.loc l) dst => w != .w128 && isGeneral l && isGeneral dst && !(l.isMem && dst.isMem)
  | .bin _ w (.imm _) dst => w != .w128 && isGeneral dst
  | .un .bswap w dst => (w = .w32 || w = .w64) && isGeneral dst && !dst.isMem
  | .un _ w dst => w != .w128 && isGeneral dst
  | .cnt _ w src dst => w != .w8 && w != .w128 && isGeneral src && isGeneral dst && !dst.isMem
  | .xchg w a b => w != .w128 && isGeneral a && isGeneral b && !(a.isMem && b.isMem)
  | .div w src => w != .w128 && isGeneral src
  | .vec op vex src2 src1 dst =>
    isVector src1 && isVector dst &&
      if vex then op.hasVex && (isVector src2 || src2.isMem) else isVector src2 && src1 == dst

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
  | .vec op _ src2 src1 _ =>
    [(src2, .w128), (src1, .w128)] ++ if op = .sha256rnds2 then [(xmm0, .w128)] else []

def Instr.writes : Instr → List (Loc Reg × Width)
  | .bin _ w _ dst => [(dst, w)]
  | .un _ w dst => [(dst, w)]
  | .cnt _ w _ dst => [(dst, w)]
  | .xchg w a b => [(a, w), (b, w)]
  | .div .w8 _ => [(rax, .w16)]
  | .div w _ => [(rax, w), (rdx, w)]
  | .vec _ _ _ _ dst => [(dst, .w128)]

theorem Instr.fault_eq_none {i : Instr} (he : i.encodable = true) (hf : i.mayFault = false)
    (s : State Reg) : i.fault s = none := by
  cases i with
  | bin op w src dst => rfl
  | un op w dst =>
    cases op <;> first | rfl | (cases w <;> first | rfl | simp [Instr.encodable] at he)
  | cnt op w src dst => cases op <;> first | rfl | simp [Instr.mayFault] at hf
  | xchg w a b => rfl
  | div w src => simp [Instr.mayFault] at hf
  | vec op vex src2 src1 dst => rfl

instance : InstrSet Instr Reg where
  step := Instr.step
  fault := Instr.fault
  mayFault := Instr.mayFault
  encodable := Instr.encodable
  reads := Instr.reads
  writes := Instr.writes
  reserved r := r == .gpr 4 -- `rsp`
  fault_eq_none := Instr.fault_eq_none

/-- One decoded x86_64 asm block. -/
abbrev Block := Zig.Isa.Block Instr Reg

/-! ## The simp set of an x86_64 block

`simp [zig_unfold]` runs a literal block (`ZigLean/Isa/Core.lean`); the lemmas of
`ZigLean/Isa/X86Arith.lean` remove the cuts and the `Nat` round trip of `div` for operands that came
from narrower `BitVec`s. -/

@[zig_unfold] theorem step_eq (i : Instr) (s : State Reg) : InstrSet.step i s = i.step s := rfl

@[zig_unfold] theorem fault_eq (i : Instr) (s : State Reg) : InstrSet.fault i s = i.fault s := rfl

attribute [zig_unfold] Instr.step Instr.fault Src.val BinOp.eval UnOp.eval CntOp.eval divOperands
  VecOp.eval rax rdx xmm0

end Zig.Isa.X86
