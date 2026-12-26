import ZigLean.Isa.Lanes

/-!
# x86_64 vector instructions as functions of 128-bit registers (A02, premise ASM-07)

What the vector instructions of the model (`ZigLean/Isa/X86.lean`, `VecOp`) compute: a reading of the
"Operation" sections of their entries in the Intel SDM vol. 2. `src2` is the operand
`xmm3/m128`, or `xmm2/m128` of a two-operand form (AT&T: the first register written), `src1` the other
source, which in a two-operand form is the old value of the destination. The functions `Ch`, `Maj`, `Σ₀`,
`Σ₁`, `σ₀` and `σ₁` of the SHA-256 instructions are those of FIPS 180-4 (`ZigLean/Sha2.lean`).
`ZigLean/Isa/X86Sha.lean` proves that these instructions compute SHA-256.
-/

namespace Zig.Isa.X86

open Zig.Sha2

/-- One of the two rounds of `sha256rnds2` on the working variables `a … h`; `wk` is the message word plus
the round constant. -/
def shaRound (wk : BitVec 32) (v : Vector (BitVec 32) 8) : Vector (BitVec 32) 8 :=
  let t := ch v[4] v[5] v[6] + bigSigma sha256.Sigma1 v[4] + wk + v[7]
  #v[t + maj v[0] v[1] v[2] + bigSigma sha256.Sigma0 v[0], v[0], v[1], v[2], t + v[3], v[4], v[5], v[6]]

/-- `sha256rnds2`: `src2` holds `a b e f` and `src1` holds `c d g h` (highest lane first), the two lowest
lanes of `xmm0` the words of the two rounds; the result holds the new `a b e f`. -/
def sha256rnds2 (src2 src1 xmm0 : BitVec 128) : BitVec 128 :=
  let v := shaRound (lane xmm0 1) (shaRound (lane xmm0 0)
    #v[lane src2 3, lane src2 2, lane src1 3, lane src1 2, lane src2 1, lane src2 0, lane src1 1, lane src1 0])
  ofLanes v[5] v[4] v[1] v[0]

/-- `sha256msg1`: `W_t + σ₀(W_{t+1})` for the four words `W_t` of `src1`; the word after them is the lowest
lane of `src2`. -/
def sha256msg1 (src2 src1 : BitVec 128) : BitVec 128 :=
  let s := smallSigma sha256.sigma0
  ofLanes (lane src1 0 + s (lane src1 1)) (lane src1 1 + s (lane src1 2)) (lane src1 2 + s (lane src1 3))
    (lane src1 3 + s (lane src2 0))

/-- `sha256msg2`: adds `σ₁(W_{t-2})` to the four lanes of `src1`. The first two of these words are the highest
lanes of `src2`, the other two are the first two results. -/
def sha256msg2 (src2 src1 : BitVec 128) : BitVec 128 :=
  let s := smallSigma sha256.sigma1
  let w16 := lane src1 0 + s (lane src2 2)
  let w17 := lane src1 1 + s (lane src2 3)
  ofLanes w16 w17 (lane src1 2 + s w16) (lane src1 3 + s w17)

/-- `paddd`: the lanes' sums. -/
def paddd (src2 src1 : BitVec 128) : BitVec 128 :=
  ofLanes (lane src1 0 + lane src2 0) (lane src1 1 + lane src2 1) (lane src1 2 + lane src2 2)
    (lane src1 3 + lane src2 3)

theorem paddd_comm (a b : BitVec 128) : paddd a b = paddd b a := by
  simp only [paddd, BitVec.add_comm]

/-- `palignr`: 16 bytes from byte `n` on of the 32 bytes with `src1` above `src2`; bytes beyond the 32
are 0. -/
def palignr (n : BitVec 8) (src2 src1 : BitVec 128) : BitVec 128 :=
  ((src1 ++ src2) >>> (8 * n.toNat)).setWidth 128

end Zig.Isa.X86
