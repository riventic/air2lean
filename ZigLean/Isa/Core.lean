import ZigLean.Basic
import ZigLean.Isa.Syntax
import ZigLean.SimpAttr

/-!
# Instruction models for inline asm: what every architecture shares (A02)

A block of inline asm is a list of decoded instructions, run on a small machine state. This file
has the semantic parts that do not depend on the architecture: the state, a block with its
declared operands, its value and fault, and the footprint check, over the operand sizes and
locations of `ZigLean/Isa/Syntax.lean`. An architecture supplies its
instructions through `InstrSet`: `ZigLean/Isa/X86.lean` (x86_64) and `ZigLean/Isa/A64.lean`
(aarch64). `ZigLean/Isa/Placement.lean` proves, once for all of them, that a checked block computes
the same under every operand placement.

## Machine state

A location (`Loc R`, with `R` the architecture's named registers) is a register, or an operand
of the block:

* `reg r`: the register `r`, named by a `{reg}` constraint or by the template itself;
* `vreg k`: operand `k` (AIR order: outputs, then inputs) in a general register of the compiler's
  choice (`r`). The model gives it a location of its own; the footprint check (`Block.check`)
  admits only blocks whose result does not depend on that choice;
* `vec k`: the same for a vector register (`x` on x86_64, `w` on aarch64). An instruction exists
  only with operands of its own register file (`InstrSet.encodable`);
* `mem k`: operand `k` under a memory constraint (`m`): the operand's own bytes. The generated
  wrapper loads them before the block and stores them after it (`ZigLean/Asm.lean`).

The registers `R` are those of every file of the architecture: the general registers and the vector
registers are different elements, so the files are disjoint.

Every location holds 128 bits: the low 128 bits of a vector register, with lane 0 lowest, or a
general register, whose 64 bits are the low ones. The bits of a vector register above 128 are not
in the model, and no operand has them. A 32-bit write to a general register zero-extends (Intel SDM
vol. 1, 3.4.1.1; Arm ARM B1.2.1), an 8- or 16-bit write keeps the upper bits (x86; no A64
instruction writes a general register at those widths); a write to memory changes only its own
bytes. The instructions on vector registers write all 128 bits.
-/

namespace Zig.Isa

variable {I R : Type}

abbrev State (R : Type) := Loc R → BitVec 128

/-- The low `w` bits of a location. -/
def State.get (s : State R) (w : Width) (l : Loc R) : BitVec w.bits := (s l).setWidth w.bits

/-- A `w`-bit write: a write of at least 64 bits, or a 32-bit write to a register (which
zero-extends), replaces the location; any other write keeps the bits above `w`. -/
def State.set [DecidableEq R] (s : State R) (w : Width) (l : Loc R) (v : BitVec w.bits) :
    State R := fun l' =>
  if l' = l then
    if w.whole && !(w = .w32 && l.isMem) then v.setWidth 128
    else (s l &&& ~~~ (BitVec.allOnes w.bits).setWidth 128) ||| v.setWidth 128
  else s l'

inductive Fault where
  /-- A CPU exception, delivered as a signal. -/
  | trap
  /-- The architecture leaves the result open. -/
  | unspecified
  deriving DecidableEq, Repr

/-- The instructions of one architecture, with register names `R`. -/
class InstrSet (I : Type) (R : outParam Type) where
  step : I → State R → State R
  /-- The instruction's fault on the state it runs in, if any. -/
  fault : I → State R → Option Fault
  /-- Can the instruction fault on some state? The translator emits a block's fault function and
  the wrapper's guard only for a block with such an instruction. -/
  mayFault : I → Bool
  /-- Does the instruction exist in this form, with a defined result? -/
  encodable : I → Bool
  /-- The locations, with widths, whose value the instruction's result depends on. -/
  reads : I → List (Loc R × Width)
  writes : I → List (Loc R × Width)
  /-- The registers that no block may write, declared or not (the stack pointer). -/
  reserved : R → Bool
  fault_eq_none : ∀ {i : I}, encodable i = true → mayFault i = false → ∀ s, fault i s = none

def runInstrs [InstrSet I R] : List I → State R → State R
  | [], s => s
  | i :: rest, s => runInstrs rest (InstrSet.step i s)

/-- The first fault of the instructions, run in order. -/
def faultInstrs [InstrSet I R] : List I → State R → Option Fault
  | [], _ => none
  | i :: rest, s => (InstrSet.fault i s).or (faultInstrs rest (InstrSet.step i s))

/-- A block without a faulting instruction never faults: the generic half of the fault guard. The
translator omits the guard for a block that passed `Block.check` and has no `mayFault`
instruction. -/
theorem faultInstrs_eq_none [InstrSet I R] {is : List I}
    (he : is.all InstrSet.encodable = true) (hf : is.any InstrSet.mayFault = false)
    (s : State R) : faultInstrs is s = none := by
  induction is generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at he
    simp only [List.any_cons, Bool.or_eq_false_iff] at hf
    simp [faultInstrs, InstrSet.fault_eq_none he.1 hf.1, ih he.2 hf.2]

/-! ## Blocks -/

/-- One decoded asm block with its declared operands. -/
structure Block (I R : Type) where
  instrs : List I
  /-- The locations that hold a value on entry, with the operand's width, in the order of the
  generated function's parameters: the inputs, then the read-write outputs. -/
  inputs : List (Loc R × Width)
  /-- The outputs, in output order. -/
  outputs : List (Loc R × Width)
  /-- The early-clobber (`&`) outputs: no other operand shares their register. An input tied to one
  is the same operand to the model: one location, which holds the input until it is written. -/
  early : List (Loc R) := []
  /-- The clobbered registers. -/
  clobbers : List R := []
  deriving Repr

/-- The state on entry: each input location holds its value, cut to the operand's width. Every
other bit is 0 here and is never read by a block that passes `Block.check`. -/
def initState [DecidableEq R] : List (Loc R × Width) → List (BitVec 128) → State R
  | (l, w) :: ins, v :: vs => fun l' =>
    if l' = l then (v.setWidth w.bits).setWidth 128 else initState ins vs l'
  | _, _ => fun _ => 0

namespace Block

/-- Output `k` after the block, on the input values `vals`. -/
def out [DecidableEq R] [InstrSet I R] (b : Block I R) (vals : List (BitVec 128)) (k : Nat) :
    BitVec 128 :=
  match b.outputs[k]? with
  | some (l, w) => ((runInstrs b.instrs (initState b.inputs vals)).get w l).setWidth 128
  | none => 0

/-- Can an instruction of the block fault? Only then does it get a fault function and a guard. -/
def mayFault [InstrSet I R] (b : Block I R) : Bool := b.instrs.any InstrSet.mayFault

/-- The block's fault on the input values `vals`, if any. -/
def fault [DecidableEq R] [InstrSet I R] (b : Block I R) (vals : List (BitVec 128)) :
    Option Fault :=
  faultInstrs b.instrs (initState b.inputs vals)

end Block

/-! ## Footprint check

`Block.check` compares what the instructions read and write with what the block declares. It is
what makes one function a model of the block under *every* register assignment the compiler may
choose and whatever the registers held before:

* a write goes only to an output or to a clobbered register, never to a reserved one;
* a read sees only bits that an input or an earlier instruction of the block defined: an input
  defines the bits of its operand's type (the bits above them are whatever the caller left), a
  register write of at least 32 bits (`Width.whole`) defines the whole register;
* an output without `&` may get the register of an input (the compiler assumes that every input
  is read before any output is written), so after a write to such an output no other input may
  be read;
* the address of a memory operand is an input too (a pointer in a register the compiler
  chooses), so after a write to a register output without `&` no memory operand may be
  accessed;
* a memory operand is accessed at exactly its own width;
* every output holds defined bits at the end.

The translator runs it and rejects a block with a `Violation`; the generated module states the
result as a theorem (`airIsa_<hash>_wf`, by `decide`). -/

inductive Violation (R : Type) where
  /-- The declared operands are inconsistent (a location twice, a clobbered operand register). -/
  | declaration
  /-- Instruction `i` has no encoding or an undefined result at this width or operand kind. -/
  | noEncoding (i : Nat)
  /-- Instruction `i` accesses the memory operand `l` at another width than the operand's. -/
  | memWidth (i : Nat) (l : Loc R)
  /-- Instruction `i` reads bits of `l` that neither an input nor the block defined. -/
  | undefinedRead (i : Nat) (l : Loc R)
  /-- Instruction `i` reads the input `l` after a write to an output that may share its
  register. -/
  | staleRead (i : Nat) (l : Loc R)
  /-- Instruction `i` accesses the memory operand `l` after a write to a register output that
  may share the register holding `l`'s address. -/
  | staleAddress (i : Nat) (l : Loc R)
  /-- Instruction `i` writes `l`, which is neither an output nor a clobber (or is reserved). -/
  | undeclaredWrite (i : Nat) (l : Loc R)
  /-- Output `k` does not hold defined bits at the end of the block. -/
  | outputUndefined (k : Nat)
  deriving DecidableEq, Repr

/-- The check's state: how many low bits of each location are defined, and the inputs whose
register an output write may have reused. -/
structure Track (R : Type) where
  defined : Loc R → Nat
  stale : List (Loc R)

namespace Block

def inputLocs (b : Block I R) : List (Loc R) := b.inputs.map (·.1)

def outputLocs (b : Block I R) : List (Loc R) := b.outputs.map (·.1)

/-- May the compiler give the input `i` and the output `o` one register? Not a register and a
memory operand, and not two different named registers. -/
def mayShare (i o : Loc R) : Bool := i.isMem == o.isMem && !(i.isReg && o.isReg)

variable [DecidableEq R]

/-- A memory operand is a declared operand and is accessed at its own width. -/
def memWidthOk (b : Block I R) (l : Loc R) (w : Width) : Bool :=
  !l.isMem || ((b.inputs ++ b.outputs).any (·.1 == l) &&
    (b.inputs ++ b.outputs).all fun lw => lw.1 != l || lw.2 == w)

def writable [InstrSet I R] (b : Block I R) (l : Loc R) : Bool :=
  (match l with
    | .reg r => !InstrSet.reserved (I := I) r
    | _ => true) && (b.outputLocs.contains l ||
    match l with
    | .reg r => b.clobbers.contains r
    | _ => false)

def declared (b : Block I R) : Bool :=
  distinct b.inputLocs && distinct b.outputLocs &&
    b.clobbers.all (fun r => !(b.inputLocs ++ b.outputLocs).contains (.reg r)) &&
    b.early.all b.outputLocs.contains

def checkReads (b : Block I R) (n : Nat) (t : Track R) :
    List (Loc R × Width) → Option (Violation R)
  | [] => none
  | (l, w) :: rest =>
    if !b.memWidthOk l w then some (.memWidth n l)
    else if t.defined l < w.bits then some (.undefinedRead n l)
    else if t.stale.contains l then
      some (if l.isMem then .staleAddress n l else .staleRead n l)
    else checkReads b n t rest

def applyWrites [InstrSet I R] (b : Block I R) (n : Nat) :
    List (Loc R × Width) → Track R → Except (Violation R) (Track R)
  | [], t => .ok t
  | (l, w) :: rest, t =>
    if !b.memWidthOk l w then .error (.memWidth n l)
    else if !b.writable l then .error (.undeclaredWrite n l)
    else if l.isMem && t.stale.contains l then .error (.staleAddress n l)
    else applyWrites b n rest
      { defined := fun l' =>
          if l' = l then
            if l.isMem then w.bits
            else if w.whole then 128
            else Nat.max (t.defined l) w.bits
          else t.defined l'
        stale :=
          if b.outputLocs.contains l && !b.early.contains l then
            t.stale ++ b.inputLocs.filter (fun i => !b.outputLocs.contains i && mayShare i l) ++
              -- A register output may take the register of a memory operand's address.
              (if l.isMem then [] else (b.inputLocs ++ b.outputLocs).filter (·.isMem))
          else t.stale }

def checkOutputs (t : Track R) : Nat → List (Loc R × Width) → Option (Violation R)
  | _, [] => none
  | k, (l, w) :: rest =>
    if t.defined l < w.bits then some (.outputUndefined k) else checkOutputs t (k + 1) rest

def checkFrom [InstrSet I R] (b : Block I R) :
    Nat → List I → Track R → Option (Violation R)
  | _, [], t => checkOutputs t 0 b.outputs
  | n, i :: rest, t =>
    if !InstrSet.encodable i then some (.noEncoding n)
    else match checkReads b n t (InstrSet.reads i) with
      | some v => some v
      | none =>
        match applyWrites b n (InstrSet.writes i) t with
        | .error v => some v
        | .ok t' => checkFrom b (n + 1) rest t'

/-- The first violation of the footprint rules, or `none` (see the section comment). -/
def check [InstrSet I R] (b : Block I R) : Option (Violation R) :=
  if !b.declared then some .declaration
  else checkFrom b 0 b.instrs
    { defined := fun l => ((b.inputs.find? (·.1 == l)).map (·.2.bits)).getD 0, stale := [] }

end Block

/-! ## The simp set of a block

A generated `airIsa_<hash>` is `Block.out` of a literal block. `simp [zig_unfold]` runs the
block: the definitions above unfold (they are in `zig_unfold`), each architecture adds the
definitions of its instructions, and the state is a function that is applied to literal
locations. What is left is a `BitVec` term over the function's parameters.

`runInstrs` and `faultInstrs` unfold by lemmas that are not `rfl`: `simp` then puts each step into
the proof. As `rfl` steps the kernel would have to find them again by unfolding, which costs
exponentially much in the instructions that read a result of the one before (a carry chain). -/

@[zig_unfold] theorem runInstrs_nil [InstrSet I R] (s : State R) :
    runInstrs ([] : List I) s = s := by rw [runInstrs]

@[zig_unfold] theorem runInstrs_cons [InstrSet I R] (i : I) (rest : List I) (s : State R) :
    runInstrs (i :: rest) s = runInstrs rest (InstrSet.step i s) := by rw [runInstrs]

@[zig_unfold] theorem faultInstrs_nil [InstrSet I R] (s : State R) :
    faultInstrs ([] : List I) s = none := by rw [faultInstrs]

@[zig_unfold] theorem faultInstrs_cons [InstrSet I R] (i : I) (rest : List I) (s : State R) :
    faultInstrs (i :: rest) s =
      (InstrSet.fault i s).or (faultInstrs rest (InstrSet.step i s)) := by rw [faultInstrs]

attribute [zig_unfold] Block.out Block.fault initState State.get State.set Width.bits Width.whole
  Loc.isMem

end Zig.Isa

namespace Zig.Asm

/-- The result `v` of a defined block (`airIsa_<hash>`) whose fault on the same inputs is
`fault`: the generated wrapper guards the call with the block's own fault function, the
instructions' condition. A CPU exception (x86 `#DE`) is `Zig.Error.trap`; a result the
architecture leaves open (`bsr` of zero) is `Zig.Error.unspecified`. -/
def isaFault {α : Type} (fault : Option Zig.Isa.Fault) (v : α) : Result α :=
  match fault with
  | none => pure v
  | some .trap => throw .trap
  | some .unspecified => throw .unspecified

@[simp] theorem isaFault_none {α : Type} (v : α) : isaFault none v = pure v := rfl

@[simp] theorem isaFault_trap {α : Type} (v : α) : isaFault (some .trap) v = throw .trap := rfl

@[simp] theorem isaFault_unspecified {α : Type} (v : α) :
    isaFault (some .unspecified) v = throw .unspecified := rfl

/-- The rest of a run after a block that can fault, by the fault: two runs of one block reach it with
results of their own. -/
theorem isaFault_bind {α β : Type} (c : Option Zig.Isa.Fault) (x : α) (k : α → Result β) :
    isaFault c x >>= k = match c with
      | none => k x
      | some .trap => throw .trap
      | some .unspecified => throw .unspecified := by
  match c with
  | none | some .trap | some .unspecified => rfl

theorem isaFault_map {α β : Type} (c : Option Zig.Isa.Fault) (x : α) (g : α → β) :
    g <$> isaFault c x = isaFault c (g x) := by
  match c with
  | none | some .trap | some .unspecified => rfl

end Zig.Asm
