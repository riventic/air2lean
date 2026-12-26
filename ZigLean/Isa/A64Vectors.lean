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

/-! ## Published CRC values

The CRC-32C examples of RFC 3720 (iSCSI), appendix B.4: 32 bytes of data, here as four `crc32cx` on
little-endian words, and the check values of CRC-32C and CRC-32 (the message `123456789`), as
`crc32{c}x` and `crc32{c}b`. The algorithms invert the state before and after. -/

/-- `crc32{c}x` on the 64-bit words, then `crc32{c}b` on a last byte if there is one, from the
state in `%[init]`. -/
def crc (c : Bool) (words : Nat) (byte : Bool) : Block where
  instrs := { op := .logic .orr false false .lsl 0, sz := .w, dst := some (.vreg 0),
              srcs := [.zr, .loc (.vreg 1)] } ::
    ((List.range words).map fun k => { op := .crc32 c .w64, sz := .w, dst := some (.vreg 0),
                                       srcs := [.loc (.vreg 0), .loc (.vreg (2 + k))] }) ++
    if byte then [{ op := .crc32 c .w8, sz := .w, dst := some (.vreg 0),
                    srcs := [.loc (.vreg 0), .loc (.vreg (2 + words))] }] else []
  inputs := (.vreg 1, .w32) :: (List.range words).map (fun k => (.vreg (2 + k), .w64)) ++
    if byte then [(.vreg (2 + words), .w8)] else []
  outputs := [(.vreg 0, .w32)]
  early := [.vreg 0]

example : (crc true 4 false).check = none := by decide
example : (crc true 1 true).check = none := by decide

example : (crc true 4 false).out [0xffffffff, 0, 0, 0, 0] 0 = 0xffffffff ^^^ 0x8a9136aa := by
  decide +kernel
example : (crc true 4 false).out [0xffffffff, 0xffffffffffffffff, 0xffffffffffffffff,
    0xffffffffffffffff, 0xffffffffffffffff] 0 = 0xffffffff ^^^ 0x62a8ab43 := by decide +kernel
example : (crc true 4 false).out [0xffffffff, 0x0706050403020100, 0x0f0e0d0c0b0a0908,
    0x1716151413121110, 0x1f1e1d1c1b1a1918] 0 = 0xffffffff ^^^ 0x46dd794e := by decide +kernel
example : (crc true 4 false).out [0xffffffff, 0x18191a1b1c1d1e1f, 0x1011121314151617,
    0x08090a0b0c0d0e0f, 0x0001020304050607] 0 = 0xffffffff ^^^ 0x113fdb5c := by decide +kernel
example : (crc true 1 true).out [0xffffffff, 0x3837363534333231, 0x39] 0 =
    0xffffffff ^^^ 0xe3069283 := by decide +kernel
example : (crc false 1 true).out [0xffffffff, 0x3837363534333231, 0x39] 0 =
    0xffffffff ^^^ 0xcbf43926 := by decide +kernel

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

example (x : BitVec 64) : (un .rev).out [x.setWidth 128] 0 = (Zig.byteSwap x).setWidth 128 := by simp [un, zig_unfold]

example (x y : BitVec 64) :
    udiv.out [x.setWidth 128, y.setWidth 128] 0 = (x / y).setWidth 128 := by simp [udiv, zig_unfold]

end Zig.Isa.A64.Vectors
