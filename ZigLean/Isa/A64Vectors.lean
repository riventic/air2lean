import ZigLean.Isa.A64

/-!
# aarch64 instruction model against recorded native results (A02 phase 4)

Each `example` with numbers is one native observation, checked by the kernel against the model
(`ZigLean/Isa/A64.lean`), with no hypothesis: the rows of
`tests/roadmap/asm-semantics/expected_aarch64.txt` (the probe of `check.sh`, Zig 0.17.1, on an Apple
M-series CPU). `tests/roadmap/asm-semantics/check-a64.sh` compares every operation of the model
with the CPU, result and flags, on many inputs; these are the rows a reader can check by hand.

The last section shows what a proof about a block looks like: `simp [zig_unfold]` runs the block
and leaves a `BitVec` term.
-/

namespace Zig.Isa.A64.Vectors

/-- `op %[ret], %[x]` at 64 bits. -/
def un (op : UnOp) : Block where
  instrs := [{ op := .un op, sz := .x, dst := some (.vreg 0), srcs := [.loc (.vreg 1)] }]
  inputs := [(.vreg 1, .w64)]
  outputs := [(.vreg 0, .w64)]

/-- `udiv %[ret], %[x], %[y]` at 64 bits. -/
def udiv : Block where
  instrs := [{ op := .div false, sz := .x, dst := some (.vreg 0),
               srcs := [.loc (.vreg 1), .loc (.vreg 2)] }]
  inputs := [(.vreg 1, .w64), (.vreg 2, .w64)]
  outputs := [(.vreg 0, .w64)]

example : (un .rev).check = none := by decide
example : udiv.check = none := by decide

-- expected_aarch64.txt: `x=… rev=… clz=… rbit=…`
example : (un .rev).out [0x0123456789abcdef] 0 = 0xefcdab8967452301 := by decide +kernel
example : (un .rev).out [0x00f0000000000000] 0 = 0x000000000000f000 := by decide +kernel
example : (un .clz).out [0] 0 = 64 := by decide
example : (un .clz).out [1] 0 = 63 := by decide
example : (un .clz).out [0x8000000000000000] 0 = 0 := by decide
example : (un .clz).out [0x0123456789abcdef] 0 = 7 := by decide
example : (un .rbit).out [1] 0 = 0x8000000000000000 := by decide +kernel
example : (un .rbit).out [0x0123456789abcdef] 0 = 0xf7b3d591e6a2c480 := by decide +kernel

-- expected_aarch64.txt: `udiv 100/0=0 (no #DE on aarch64) udiv 100/7=14`
example : udiv.out [100, 0] 0 = 0 := by decide
example : udiv.out [100, 7] 0 = 14 := by decide

/-! ## Symbolic blocks -/

/-- `cmp %[x], %[y]; csel %[ret], %[x], %[y], lo` with the clobber `nzcv`. -/
def umin : Block where
  instrs := [
    { op := .addSub true true (.shift .lsl 0), sz := .x, dst := none,
      srcs := [.loc (.vreg 1), .loc (.vreg 2)] },
    { op := .sel .csel .cc, sz := .x, dst := some (.vreg 0),
      srcs := [.loc (.vreg 1), .loc (.vreg 2)] }]
  inputs := [(.vreg 1, .w64), (.vreg 2, .w64)]
  outputs := [(.vreg 0, .w64)]
  clobbers := [.nzcv]

example : umin.check = none := by decide
-- Without the clobber the flag write is undeclared.
example : { umin with clobbers := [] }.check = some (.undeclaredWrite 0 (.reg .nzcv)) := by decide

example (x : BitVec 64) : (un .rev).out [x] 0 = Zig.byteSwap x := by simp [un, zig_unfold]

example (x y : BitVec 64) : udiv.out [x, y] 0 = x / y := by simp [udiv, zig_unfold]

end Zig.Isa.A64.Vectors
