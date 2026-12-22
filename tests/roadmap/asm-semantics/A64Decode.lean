import Air2Lean.AsmBackends
import Air2Lean.AsmIsaA64

/-!
# What the aarch64 decoder accepts and rejects (A02 phase 4, `check-a64.sh`)

Fail-closed rows for `Air2Lean/AsmIsaA64.lean`: everything the model does not have is rejected with
the operand or instruction at fault, and a block whose declaration does not match its
instructions is a footprint violation. The positive half (each accepted spelling means what the
assembler encodes) is `A64Probe.lean`.

Mutants (`assurance/mutation-map.json`, A02), each a rule of the decoder or the check that one block
here needs; the block next to it differs only in what the rule asks for and is accepted:

- `"flags-undeclared-unchecked"`: a block that sets the flags without the clobber `nzcv`. Zig
  declares no flag clobber on aarch64, so the compiler may hold a condition across the block.
- `"flags-undefined-unchecked"`: `cset` with flags that the block did not set.
- `"reserved-unchecked"`: a write to `x18`, which Apple's kernel may change at any time.
- `"bare-narrow-unchecked"`: `%[x]` of a 32-bit operand, which prints the `x` register.
- `"stack-pointer-unchecked"`: `add x0, xzr, #1`, whose encoding is `add x0, sp, #1`.
- `"semicolon-unchecked"`: two statements separated by `;`, which starts a comment on Apple targets.
- `"architecture-unchecked"`: a backend qualified by the other architecture's rows.
-/

namespace A64Decode

open Air2Lean

abbrev Operand := String × String × Nat

def asOperands (os : List Operand) : Array AsmOperand :=
  (os.map fun (name, constraint, _) => { name, constraint, ref := none }).toArray

/-- The translator's decoder and checks on an aarch64 block. -/
def block (source : String) (outputs inputs : List Operand) (clobbers : List String := []) :
    Except AsmIsaError IsaBlock :=
  asmIsaBlock "aarch64" source (asOperands outputs) (asOperands inputs)
    (outputs.map (·.2.2)).toArray (inputs.map (·.2.2)).toArray clobbers.toArray []

def accepts (source : String) (outputs inputs : List Operand) (clobbers : List String := []) :
    Bool :=
  (block source outputs inputs clobbers).toBool

/-- Rejected as outside the model, with `why` in the message. -/
def uncovered (source : String) (outputs inputs : List Operand) (why : String)
    (clobbers : List String := []) : Bool :=
  match block source outputs inputs clobbers with
  | .error (.uncovered m) => (m.splitOn why).length > 1
  | _ => false

/-- Rejected by the footprint check, with `why` in the message. -/
def violates (source : String) (outputs inputs : List Operand) (why : String)
    (clobbers : List String := []) : Bool :=
  match block source outputs inputs clobbers with
  | .error (.violation m) => (m.splitOn why).length > 1
  | _ => false

def ret : Operand := ("ret", "=r", 64)
def x : Operand := ("x", "r", 64)
def y : Operand := ("y", "r", 64)

/-! ## Flags -/

#guard accepts "cmp %[x], %[y]\ncset %[ret], hi" [ret] [x, y] ["nzcv"]
-- `"flags-undeclared-unchecked"`
#guard violates "cmp %[x], %[y]\ncset %[ret], hi" [ret] [x, y] "nzcv"
-- `"flags-undefined-unchecked"`
#guard violates "cset %[ret], hi" [ret] [] "reads bits of the condition flags" ["nzcv"]
#guard violates "adc %[ret], %[x], %[y]" [ret] [x, y] "reads bits of the condition flags" ["nzcv"]

/-! ## Registers -/

#guard accepts "add x17, %[x], #1\nmov %[ret], x17" [("ret", "=r", 64)] [x] ["x17"]
#guard violates "add x17, %[x], #1\nmov %[ret], x17" [ret] [x] "writes x17"
-- `"reserved-unchecked"`
#guard violates "add x18, %[x], #1\nmov %[ret], x18" [ret] [x] "writes x18" ["x18"]
#guard violates "mov x29, %[x]\nmov %[ret], x29" [ret] [x] "writes x29" ["x29"]
#guard uncovered "mov %[ret], %[x]" [ret] [("x", "{x18}", 64)] "pinned register 'x18'"
-- `"bare-narrow-unchecked"`
#guard accepts "rev %[ret:w], %[x:w]" [("ret", "=r", 32)] [("x", "r", 32)]
#guard uncovered "rev %[ret], %[x]" [("ret", "=r", 32)] [("x", "r", 32)] "is not 64 bits wide"
-- The upper half of a 32-bit input is undefined, that of a 32-bit result is 0.
#guard violates "mov %[ret], %[x:x]" [ret] [("x", "r", 32)] "reads bits of operand 1"
#guard accepts "mov %[ret:w], %[x:w]" [ret] [("x", "r", 32)]
-- An early write to an output that may share an input's register.
#guard violates "mov %[ret], #0\nadd %[ret], %[ret], %[x]" [ret] [x] "after a write to an output"
#guard accepts "mov %[ret], #0\nadd %[ret], %[ret], %[x]" [("ret", "=&r", 64)] [x]
#guard uncovered "add %[ret], %[x:w], %[y]" [ret] [x, y] "w and x registers"
#guard uncovered "mov %[ret], x31" [ret] [] "'x31'"
#guard uncovered "mov %[ret], x01" [ret] [] "'x01'"
#guard uncovered "mov %[ret], sp" [ret] [] "'sp'"
#guard uncovered "mov sp, %[x]" [] [x] "'sp'"

/-! ## Encodings -/

-- `"stack-pointer-unchecked"`: register 31 is `sp` with an immediate or an extension, `xzr` with
-- a shift.
#guard uncovered "add %[ret], xzr, #1" [ret] [] "no encoding"
#guard uncovered "add %[ret], xzr, %[x:w], uxtw" [ret] [x] "no encoding"
#guard uncovered "and xzr, %[x], #1" [] [x] "no encoding"
#guard accepts "add %[ret], xzr, %[x], lsl #1" [ret] [x]
#guard uncovered "add %[ret], %[x], #4097" [ret] [x] "no encoding"
-- `add x, y, #-1` is `sub x, y, #1` to the assembler; with the flags it is another instruction.
#guard uncovered "adds %[ret], %[x], #-1" [ret] [x] "no modelled form" ["nzcv"]
#guard uncovered "add %[ret], %[x], #4096, lsl #12" [ret] [x] "no modelled form"
#guard uncovered "add %[ret], %[x], %[y], ror #1" [ret] [x, y] "no encoding"
#guard uncovered "add %[ret], %[x], %[y], lsl #64" [ret] [x, y] "no encoding"
#guard uncovered "add %[ret], %[x], %[y], uxtx #5" [ret] [x, y] "no encoding"
#guard uncovered "add %[ret], %[x], %[y], uxtw" [ret] [x, y] "wrong size"
#guard uncovered "and %[ret], %[x], #0" [ret] [x] "no encoding"
#guard uncovered "and %[ret], %[x], #-1" [ret] [x] "no encoding"
#guard uncovered "and %[ret], %[x], #5" [ret] [x] "no encoding"
#guard uncovered "bic %[ret], %[x], #1" [ret] [x] "no encoding"
#guard uncovered "and %[ret:w], %[x:w], #0x100000000" [ret] [x] "does not fit"
#guard uncovered "lsl %[ret:w], %[x:w], #32" [ret] [x] "no encoding"
#guard uncovered "rev32 %[ret:w], %[x:w]" [ret] [x] "no encoding"
#guard uncovered "movz %[ret:w], #1, lsl #32" [ret] [x] "no encoding"
#guard uncovered "movz %[ret], #1, lsl #8" [ret] [x] "no encoding"
#guard uncovered "movz %[ret], #65536" [ret] [x] "no encoding"
#guard uncovered "mov %[ret], #0x123456789" [ret] [] "no single instruction"
#guard uncovered "cset %[ret], al" [ret] [] "no modelled form"

/-! ## Outside the model -/

#guard uncovered "ldr %[ret], [%[x]]" [ret] [x] "'ldr'"
#guard uncovered "ldxr %[ret], [%[x]]" [ret] [x] "'ldxr'"
#guard uncovered "svc #0" [ret] [x] "'svc'"
#guard uncovered "b 1f" [ret] [x] "'b'"
#guard uncovered "mrs %[ret], cntvct_el0" [ret] [] "'mrs'"
#guard uncovered "fmov d0, %[x]" [ret] [x] "'fmov'"
#guard uncovered "crc32x %[ret:w], %[x:w], %[y]" [ret] [x, y] "'crc32x' is not modelled"
#guard uncovered "yield" [] [] "'yield' is not modelled"
#guard uncovered "mov %[ret], x0 // comment" [ret] [] "'x0 // comment'"
#guard uncovered "nop %%%% nop" [] [] "'%%'"
#guard uncovered "mov %[ret:s], %[x]" [ret] [x] "modifier 's'"
#guard uncovered "mov %[ret], %[nope]" [ret] [x] "names no operand"
#guard uncovered "mov %[ret], %[m]" [ret] [("m", "m", 64)] "memory operand"
#guard uncovered "mov %[ret], %[x]" [ret] [("x", "r", 128)] "128 bits wide"
#guard uncovered "mov %[ret], %[x]" [ret] [x] "memory" ["memory"]

-- `;` separates statements on ELF targets and starts a comment on Apple targets
-- (`"semicolon-unchecked"`): there the block would be the first instruction alone.
#guard uncovered "mov %[ret], %[x]; add %[ret], %[ret], #1" [ret] [x] "starts a comment"
#guard accepts "mov %[ret], %[x]\nadd %[ret], %[ret], #1" [ret] [x]
-- A 64-bit operand does not fit a `w` register; a 32-bit one is in either.
#guard uncovered "mov %[ret], %[x]" [ret] [("x", "{w1}", 64)] "pinned register 'w1'"
#guard accepts "mov %[ret:w], %[x:w]" [ret] [("x", "{w1}", 32)]
#guard accepts "mov %[ret:w], %[x:w]" [ret] [("x", "{x1}", 32)]

/-! ## Which blocks have an entry

An aarch64 block needs no reviewed entry when the model covers its instructions and operands
(`asmIsaEntry?`); an x86_64 block always needs one; a block that the model does not cover has none on
either, so the checker rejects it unless a device contract declares it. -/

def hasEntry (arch source : String) (outputs inputs : List Operand) : Bool :=
  (asmIsaEntry? arch source (asOperands outputs) (asOperands inputs) []).isSome

#guard hasEntry "aarch64" "rev %[ret], %[x]" [ret] [x]
#guard !hasEntry "aarch64" "rev %[ret], %[x]\nldr %[ret], [%[x]]" [ret] [x]
#guard !hasEntry "aarch64" "mov %[ret], sp" [ret] []
#guard !hasEntry "aarch64" "crc32x %[ret:w], %[x:w], %[y]" [ret] [x, y]
#guard !hasEntry "aarch64" "" [] []
#guard !hasEntry "x86_64" "movq %[x], %[ret]" [ret] [x]
#guard !hasEntry "" "movq %[x], %[ret]" [ret] [x]
#guard !hasEntry "aarch64_be" "rev %[ret], %[x]" [ret] [x]

/-! ## The backend rule

Only LLVM's assembler is probed on aarch64 (`A64Probe.lean`); another backend qualifies no
instruction, and neither does the x86_64 half of the table (`"architecture-unchecked"`: `add` with `r`
operands is a shape of both). -/

def backend (arch : AsmIsaArch) (backend : String) (s : AsmIsaShape) : Bool :=
  ZigVersion.all.all fun v => asmIsaQualified v backend .has s arch

def addShape : AsmIsaShape :=
  { stem := "add", width := .w64, suffix := false, kinds := [.reg, .reg, .reg] }

#guard backend .aarch64 "stage2_llvm" addShape
#guard !backend .aarch64 "stage2_aarch64" addShape
#guard !backend .x86_64 "stage2_llvm" addShape
#guard !backend .aarch64 "stage2_x86_64" { addShape with kinds := [.reg, .reg] }
#guard !backend .aarch64 "stage2_llvm" { addShape with stem := "lzcnt" }

end A64Decode
