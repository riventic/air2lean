import ZigLean.Isa.X86Placement

/-!
# The footprint check's rules are needed (A02, ASM-07 item 4)

`Zig.Isa.Block.check_placement` proves that a block which passes `Block.check` computes the
same under every admissible placement. Each mutant below is the check without one of its rules.
For each, the kernel checks a block that

* the check rejects with exactly that rule's violation (so the mutated check would accept it,
  and the theorem's proof would fail), and
* computes another value on the machine than in the model, under an admissible placement and an
  entry state that holds the inputs (so the mutated check would be unsound).

The mutants (`assurance/mutation-map.json`, A02):

- `"stale-read-unchecked"`: an input is read after a write to an output without `&`. The
  compiler may give both one register.
- `"stale-address-unchecked"`: a memory operand is accessed after a write to a register output
  without `&`. The compiler may hold the operand's address in that register.
- `"undefined-read-unchecked"`: a 64-bit read of a 32-bit input. The upper half of the register
  is whatever the caller left.
- `"undeclared-write-unchecked"`: a write to a register that is neither an output nor a clobber.
  The compiler may hold an input there.
- `"mem-width-unchecked"`: a 64-bit read of a 32-bit memory operand. The bytes after the operand
  are not the operand's.
- `"output-undefined-unchecked"`: an output that no instruction writes. Its register holds what
  the caller left.

The two other violations are not about placement: `declaration` (inconsistent operands) and
`noEncoding` (the instruction does not exist in this form).

The last example is the positive case: a block that passes the check under a placement that
shares one register between its input and its output.
-/

namespace AsmPlacement

open Zig.Isa hiding Block Fault
open Zig.Isa.X86

/-- The machine state with `v` in the general register `r` and 0 elsewhere. -/
def only (r : Fin 16) (v : BitVec 128) : State Reg := fun l => if l = .reg (.gpr r) then v else 0

/-- An input of 64 bits is held whole. -/
theorem read_w64 (v : BitVec 128) :
    ((v.setWidth Width.w64.bits).setWidth 128).setWidth Width.w64.bits = v.setWidth Width.w64.bits :=
  BitVec.setWidth_setWidth_of_le _ (by decide)

/-- The outputs of the placed block on the machine, from `p0`. -/
def machine (P : Placement Reg) (b : Block) (p0 : State Reg) (k : Nat) : Option (BitVec 128) :=
  (P.exec b p0).map (P.out b · k)

/-! ## `"stale-read-unchecked"` -/

/-- `movq $0, %[ret]; addq %[x], %[ret]` with `[ret] "=r"` and `[x] "r"`. -/
def staleRead : Block where
  instrs := [.bin .mov .w64 (.imm 0) (.vreg 0), .bin .add .w64 (.loc (.vreg 1)) (.vreg 0)]
  inputs := [(.vreg 1, .w64)]
  outputs := [(.vreg 0, .w64)]

/-- Both operands in `rax`. -/
def shared : Placement Reg := ⟨fun _ => .gpr 0, fun _ => []⟩

theorem staleRead_rejected : staleRead.check = some (.staleRead 1 (.vreg 1)) := by decide

theorem staleRead_admissible : shared.Admissible staleRead := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [staleRead, shared, Block.operandLocs, Block.inputLocs, Block.outputLocs, Placement.loc]

theorem staleRead_entry : shared.Entry staleRead [5] (only 0 5) := by
  simp [Placement.Entry, staleRead, shared, Placement.loc, only, initState, State.get]
  exact (read_w64 _).symm

/-- The model adds the input to 0; the machine adds the zeroed register to itself. -/
theorem staleRead_differs :
    staleRead.out [5] 0 = 5 ∧ machine shared staleRead (only 0 5) 0 = some 0 := by
  constructor <;> rfl

/-! ## `"stale-address-unchecked"` -/

/-- `movq %[x], %[ret]; movq %[ret], %[m]` with `[ret] "=r"`, `[m] "=m"` and `[x] "r"`. -/
def staleAddress : Block where
  instrs := [.bin .mov .w64 (.loc (.vreg 2)) (.vreg 0), .bin .mov .w64 (.loc (.vreg 0)) (.mem 1)]
  inputs := [(.vreg 2, .w64)]
  outputs := [(.vreg 0, .w64), (.mem 1, .w64)]

/-- `ret` in `rax`, `x` in `rcx`, the address of `m` in `rax`. -/
def addressInOutput : Placement Reg :=
  ⟨fun k => if k = 0 then .gpr 0 else .gpr 1, fun _ => [.gpr 0]⟩

theorem staleAddress_rejected : staleAddress.check = some (.staleAddress 1 (.mem 1)) := by decide

theorem staleAddress_admissible : addressInOutput.Admissible staleAddress := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [staleAddress, addressInOutput, Block.operandLocs, Block.inputLocs, Block.outputLocs,
      Placement.loc]

theorem staleAddress_entry : addressInOutput.Entry staleAddress [7] (only 1 7) := by
  simp [Placement.Entry, staleAddress, addressInOutput, Placement.loc, only, initState, State.get]
  exact (read_w64 _).symm

/-- The second instruction stores through `rax`, which no longer holds the address. -/
theorem staleAddress_differs :
    addressInOutput.exec staleAddress (only 1 7) = none := by
  rfl

/-! ## `"undefined-read-unchecked"` -/

/-- `movq %[x], %[ret]` with a 32-bit `x`: the instruction reads all 64 bits of its register. -/
def undefinedRead : Block where
  instrs := [.bin .mov .w64 (.loc (.vreg 1)) (.vreg 0)]
  inputs := [(.vreg 1, .w32)]
  outputs := [(.vreg 0, .w64)]

/-- `ret` in `rax`, `x` in `rcx`: no register is shared. -/
def apart : Placement Reg := ⟨fun k => if k = 0 then .gpr 0 else .gpr 1, fun _ => []⟩

theorem undefinedRead_rejected : undefinedRead.check = some (.undefinedRead 0 (.vreg 1)) := by
  decide

theorem undefinedRead_admissible : apart.Admissible undefinedRead := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [undefinedRead, apart, Block.operandLocs, Block.inputLocs, Block.outputLocs,
      Placement.loc]

/-- `rcx` holds the input 5 in its low half and the caller's bits above it. -/
theorem undefinedRead_entry : apart.Entry undefinedRead [5] (only 1 0xdead00000005#128) := by
  simp [Placement.Entry, undefinedRead, apart, Placement.loc, only, initState, State.get]
  decide

theorem undefinedRead_differs :
    undefinedRead.out [5] 0 = 5 ∧
      machine apart undefinedRead (only 1 0xdead00000005#128) 0 = some 0xdead00000005#128 := by
  constructor <;> rfl

/-! ## `"undeclared-write-unchecked"` -/

/-- `xorl %%ecx, %%ecx; movq %[x], %[ret]` without an `rcx` clobber. -/
def undeclaredWrite : Block where
  instrs := [.bin .xor .w32 (.loc (.reg (.gpr 1))) (.reg (.gpr 1)),
    .bin .mov .w64 (.loc (.vreg 1)) (.vreg 0)]
  inputs := [(.vreg 1, .w64)]
  outputs := [(.vreg 0, .w64)]

theorem undeclaredWrite_rejected :
    undeclaredWrite.check = some (.undeclaredWrite 0 (.reg (.gpr 1))) := by decide

/-- Without the clobber the compiler may hold `x` in `rcx`. -/
theorem undeclaredWrite_admissible : apart.Admissible undeclaredWrite := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [undeclaredWrite, apart, Block.operandLocs, Block.inputLocs, Block.outputLocs,
      Placement.loc]

theorem undeclaredWrite_entry : apart.Entry undeclaredWrite [5] (only 1 5) := by
  simp [Placement.Entry, undeclaredWrite, apart, Placement.loc, only, initState, State.get]
  exact (read_w64 _).symm

theorem undeclaredWrite_differs :
    undeclaredWrite.out [5] 0 = 5 ∧ machine apart undeclaredWrite (only 1 5) 0 = some 0 := by
  constructor <;> rfl

/-! ## `"mem-width-unchecked"` -/

/-- The machine state with `v` in the memory operand `k` and 0 elsewhere. -/
def onlyMem (k : Nat) (v : BitVec 128) : State Reg := fun l => if l = .mem k then v else 0

/-- `movq %[x], %[ret]` with a 32-bit `[x] "m"`: the instruction reads 8 bytes at the operand. -/
def memWidth : Block where
  instrs := [.bin .mov .w64 (.loc (.mem 1)) (.vreg 0)]
  inputs := [(.mem 1, .w32)]
  outputs := [(.vreg 0, .w64)]

theorem memWidth_rejected : memWidth.check = some (.memWidth 0 (.mem 1)) := by decide

theorem memWidth_admissible : apart.Admissible memWidth := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [memWidth, apart, Block.operandLocs, Block.inputLocs, Block.outputLocs, Placement.loc]

/-- The operand's 4 bytes hold 5; the bytes after them are not the operand's. -/
theorem memWidth_entry : apart.Entry memWidth [5] (onlyMem 1 0xdead00000005#128) := by
  simp [Placement.Entry, memWidth, apart, Placement.loc, onlyMem, initState, State.get]
  decide

theorem memWidth_differs :
    memWidth.out [5] 0 = 5 ∧
      machine apart memWidth (onlyMem 1 0xdead00000005#128) 0 = some 0xdead00000005#128 := by
  constructor <;> rfl

/-! ## `"output-undefined-unchecked"` -/

/-- An empty template with `[ret] "=r"`: nothing writes the output. -/
def outputUndefined : Block where
  instrs := []
  inputs := []
  outputs := [(.vreg 0, .w64)]

theorem outputUndefined_rejected : outputUndefined.check = some (.outputUndefined 0) := by decide

theorem outputUndefined_admissible : apart.Admissible outputUndefined := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [outputUndefined, apart, Block.operandLocs, Block.inputLocs, Block.outputLocs,
      Placement.loc]

theorem outputUndefined_entry : apart.Entry outputUndefined [] (only 0 9) := by
  simp [Placement.Entry, outputUndefined]

/-- The model's output is 0; the machine's is what `rax` held. -/
theorem outputUndefined_differs :
    outputUndefined.out [] 0 = 0 ∧ machine apart outputUndefined (only 0 9) 0 = some 9 := by
  constructor <;> rfl

/-! ## A checked block under a sharing placement -/

/-- `lzcntq %[x], %[ret]` with `[ret] "=r"` and `[x] "r"`. -/
def lzcnt : Block where
  instrs := [.cnt .lzcnt .w64 (.vreg 1) (.vreg 0)]
  inputs := [(.vreg 1, .w64)]
  outputs := [(.vreg 0, .w64)]

theorem lzcnt_checked : lzcnt.check = none := by decide

theorem lzcnt_admissible : shared.Admissible lzcnt := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [lzcnt, shared, Block.operandLocs, Block.inputLocs, Block.outputLocs, Placement.loc]

/-- The theorem's hypotheses are satisfiable with both operands in one register, and its
conclusion is what the machine computes: `lzcnt(1) = 63`. -/
theorem lzcnt_shared (x : BitVec 128) (p0 : State Reg) (h : p0 (.reg (.gpr 0)) = x) :
    ∃ p, shared.exec lzcnt p0 = some p ∧
      shared.out lzcnt p 0 = lzcnt.out [x] 0 := by
  have hentry : shared.Entry lzcnt [x] p0 := by
    simp [Placement.Entry, lzcnt, shared, Placement.loc, initState, State.get, h]
    exact (read_w64 _).symm
  obtain ⟨p, hrun, hout, _⟩ := Block.check_placement lzcnt_checked lzcnt_admissible hentry
  exact ⟨p, hrun, hout 0⟩

theorem lzcnt_shared_one : machine shared lzcnt (only 0 1) 0 = some 63 := by rfl

/-! ## An input tied to an early-clobber output

An early-clobber output shares no register with an untied input. A tied input is the output's own
register: the block may read it until it writes the output. -/

/-- `addq %[y], %[ret]` with `[ret] "=&r"`, `[_] "0"` and `[y] "r"`. -/
def tiedEarly : Block where
  instrs := [.bin .add .w64 (.loc (.vreg 2)) (.vreg 0)]
  inputs := [(.vreg 0, .w64), (.vreg 2, .w64)]
  outputs := [(.vreg 0, .w64)]
  early := [.vreg 0]

theorem tiedEarly_checked : tiedEarly.check = none := by decide

theorem tiedEarly_admissible : apart.Admissible tiedEarly := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [tiedEarly, apart, Block.operandLocs, Block.inputLocs, Block.outputLocs, Placement.loc]

/-! ## `"register-file-unchecked"` -/

/-- `movq %[x], %[ret]` with `x` operands: not the general-register `mov`, which would keep the upper
half of the vector register that the real instruction clears. -/
def vectorMov (w : Width) : Block where
  instrs := [.bin .mov w (.loc (.vec 1)) (.vec 0)]
  inputs := [(.vec 1, w)]
  outputs := [(.vec 0, w)]

theorem vectorMov_rejected : ∀ w ∈ [Width.w8, .w16, .w32, .w64, .w128],
    (vectorMov w).check = some (.noEncoding 0) := by decide

end AsmPlacement
