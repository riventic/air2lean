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
- `"field-source-unchecked"`: a bit field that ends above its narrower source.
- `"insert-old-unchecked"`: `bfi` into an output that holds no value on entry.
- `"conditional-flags-unchecked"`: `ccmp` with flags that the block did not set.
- `"checksum-data-size-unchecked"`: `crc32cx` with a `w` register for its 64 bits of data.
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

/-! ## Bit fields

A field is not empty and lies in the register. The source is read up to the field's last bit: a
narrower input is enough where the field ends in it, and only there. -/

#guard accepts "ubfx %[ret], %[x], #60, #4" [ret] [x]
#guard uncovered "ubfx %[ret], %[x], #60, #5" [ret] [x] "the field is empty or does not fit"
#guard uncovered "ubfx %[ret], %[x], #3, #0" [ret] [x] "the field is empty or does not fit"
#guard uncovered "bfi %[ret:w], %[x:w], #31, #2" [("ret", "+r", 32)] [x] "does not fit"
#guard uncovered "ubfm %[ret:w], %[x:w], #32, #0" [ret] [x] "no encoding"
#guard uncovered "sbfm %[ret], %[x], #0, #64" [ret] [x] "no encoding"
#guard uncovered "ubfx %[ret], %[x], #-1, #4" [ret] [x] "no modelled form"
#guard uncovered "ubfx %[ret], %[x:w], #1, #4" [ret] [x] "w and x registers"
#guard uncovered "bfc %[ret], #1, #4" [("ret", "+r", 64)] [] "'bfc'"
#guard accepts "sxtw %[ret], %[x:w]" [ret] [("x", "r", 32)]
#guard accepts "sxth %[ret], %[x:w]" [ret] [("x", "r", 16)]
#guard violates "sxth %[ret], %[x:w]" [ret] [("x", "r", 8)] "reads bits of operand 1"
#guard uncovered "sxtw %[ret:w], %[x:w]" [ret] [x] "no modelled form"
#guard uncovered "sxtw %[ret], %[x]" [ret] [x] "no modelled form"
#guard uncovered "uxtb %[ret], %[x:w]" [ret] [x] "no modelled form"
#guard uncovered "uxtw %[ret], %[x:w]" [ret] [x] "'uxtw'"
#guard accepts "ubfx %[ret:w], %[x:w], #8, #8" [ret] [("x", "r", 16)]
-- `"field-source-unchecked"`: bit 16 of a 16-bit input is not the operand's.
#guard violates "ubfx %[ret:w], %[x:w], #8, #9" [ret] [("x", "r", 16)] "reads bits of operand 1"
-- `"insert-old-unchecked"`: `bfi` keeps the destination's other bits, so it reads them.
#guard accepts "bfi %[ret], %[x], #8, #8" [("ret", "+r", 64)] [x]
#guard violates "bfi %[ret], %[x], #8, #8" [ret] [x] "reads bits of operand 0"
#guard uncovered "bfi xzr, %[x], #8, #8" [] [x] "no encoding"
#guard uncovered "extr %[ret:w], %[x:w], %[y:w], #32" [ret] [x, y] "no encoding"
#guard uncovered "extr %[ret], %[x], %[y], #-1" [ret] [x, y] "no modelled form"

/-! ## Conditional compares

The flags are read and written: the block sets them first and clobbers them. -/

def between : String := "cmp %[x], #10\nccmp %[x], #20, #2, hs\ncset %[ret], ls"

#guard accepts between [ret] [x] ["nzcv"]
#guard violates between [ret] [x] "nzcv"
-- `"conditional-flags-unchecked"`
#guard violates "ccmp %[x], #20, #2, hs\ncset %[ret], ls" [ret] [x] "reads bits of the condition flags"
  ["nzcv"]
#guard uncovered "cmp %[x], #1\nccmp %[x], #32, #2, hs" [] [x] "no encoding" ["nzcv"]
#guard uncovered "cmp %[x], #1\nccmp %[x], #2, #16, hs" [] [x] "the flags are 4 bits" ["nzcv"]
#guard uncovered "cmp %[x], #1\nccmp %[x], #-1, #0, hs" [] [x] "no modelled form" ["nzcv"]
#guard uncovered "cmp %[x], #1\nccmp %[x], %[y:w], #0, hs" [] [x, y] "w and x registers" ["nzcv"]
#guard uncovered "cmp %[x], #1\nccmp %[x], %[y], #0" [] [x, y] "no modelled form" ["nzcv"]

/-! ## Long multiplies: `w` factors, `x` results -/

#guard accepts "umull %[ret], %[x:w], %[y:w]" [ret] [("x", "r", 32), ("y", "r", 32)]
#guard uncovered "umull %[ret:w], %[x:w], %[y:w]" [ret] [x, y] "no modelled form"
#guard uncovered "umull %[ret], %[x], %[y]" [ret] [x, y] "no modelled form"
#guard uncovered "smaddl %[ret], %[x:w], %[y:w]" [ret] [x, y] "no modelled form"
#guard uncovered "smulh %[ret:w], %[x:w], %[y:w]" [ret] [x, y] "no encoding"

/-! ## Checksums: `w` registers, except the data of the 64-bit forms -/

#guard accepts "crc32b %[ret:w], %[x:w], %[y:w]" [ret] [("x", "r", 32), ("y", "r", 8)]
#guard accepts "crc32ch %[ret:w], wzr, %[y:w]" [ret] [("y", "r", 16)]
#guard accepts "crc32cx %[ret:w], %[x:w], %[y]" [ret] [("x", "r", 32), y]
-- `"checksum-data-size-unchecked"`
#guard uncovered "crc32cx %[ret:w], %[x:w], %[y:w]" [ret] [x, y] "no modelled form"
#guard uncovered "crc32w %[ret:w], %[x:w], %[y]" [ret] [x, y] "no modelled form"
#guard uncovered "crc32b %[ret], %[x], %[y:w]" [ret] [x, y] "no modelled form"
#guard uncovered "crc32w %[ret:w], %[x:w], #1" [ret] [x] "no modelled form"
#guard uncovered "crc32w %[ret:w], %[x:w]" [ret] [x] "no modelled form"
-- The data of `crc32h` is 16 bits: those above an 8-bit operand's are not the operand's.
#guard violates "crc32h %[ret:w], %[x:w], %[y:w]" [ret] [x, ("y", "r", 8)] "reads bits of operand 2"

/-! ## Outside the model -/

#guard uncovered "ldr %[ret], [%[x]]" [ret] [x] "'ldr'"
#guard uncovered "ldxr %[ret], [%[x]]" [ret] [x] "'ldxr'"
#guard uncovered "svc #0" [ret] [x] "'svc'"
#guard uncovered "b 1f" [ret] [x] "'b'"
-- Only a device contract can declare a read of the environment, and only of a listed register.
#guard uncovered "mrs %[ret], cntvct_el0" [ret] [] "'mrs' reads the environment"
#guard uncovered "mrs %[ret], cntpct_el0" [ret] [] "asmA64SysRegs"
#guard uncovered "msr tpidr_el0, %[x]" [] [x] "'msr'"
#guard uncovered "fmov d0, %[x]" [ret] [x] "'fmov'"
#guard uncovered "aese v0.16b, v1.16b" [] [] "'aese'"
#guard uncovered "sha256h q0, q1, v2.4s" [] [] "'sha256h'"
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

/-! ## Hints: no effect -/

#guard accepts "isb\nadd %[ret], %[x], #1\nisb sy\nyield\nhint #4" [ret] [x]
#guard uncovered "wfe" [] [] "'wfe'"
#guard uncovered "hint #2" [] [] "only nop"
#guard uncovered "hint #7" [] [] "only nop"
#guard uncovered "dmb ish" [] [] "'dmb'"
#guard uncovered "isb ish" [] [] "no modelled form"
#guard uncovered "nop #1" [] [] "no modelled form"

/-! ## Which blocks have an entry

An aarch64 block needs no reviewed entry when the model covers its instructions and operands
(`asmIsaEntry?`); an x86_64 block always needs one; a block that the model does not cover has none on
either, so the checker rejects it unless a device contract declares it. -/

def hasEntry (arch source : String) (outputs inputs : List Operand) : Bool :=
  (asmIsaEntry? arch source (asOperands outputs) (asOperands inputs) []).isSome

#guard hasEntry "aarch64" "rev %[ret], %[x]" [ret] [x]
#guard !hasEntry "aarch64" "rev %[ret], %[x]\nldr %[ret], [%[x]]" [ret] [x]
#guard !hasEntry "aarch64" "mov %[ret], sp" [ret] []
#guard hasEntry "aarch64" "crc32x %[ret:w], %[x:w], %[y]" [ret] [x, y]
#guard !hasEntry "aarch64" "crc32x %[ret:w], %[x:w], %[y:w]" [ret] [x, y]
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
