import ZigLean.Mem.Enc

/-!
# `@Vector(n, T)`

`Zig.Vec α n`: Zig's SIMD vector. Distinct from the array `Vector α n` (`ZigLean/Mem/Enc.lean`):
same lanes, but the ABI size and alignment round up to a power of 2 (`docs/air-json.md` §Type,
`k = "vector"`), so `Check.lean`'s `modelLayout` gives it a different formula than the array's
plain `n * Enc.size α`.

`Emit.lean` lifts a scalar op lane-wise with `map`/`map2`/`map2M` (the same function the scalar
case calls, e.g. `Zig.add`); every other lane-wise op (`div`, `@min`, bitwise, shifts,
comparisons, casts, …) is the scalar expression in `mapM`/`map2M`/`map3M` (`Emit.lean`'s
`emitLaneWise`), builds `select` and `reduce` (`std.builtin.ReduceOp`, Zig's lane
order: lane 0 first) from here, and expands `@shuffle` to an explicit per-lane pick at emission
time (the mask is comptime-known, so no runtime shuffle function is needed).
-/

namespace Zig

/-- The smallest power of 2 that is `≥ n` (`n = 0`: `1`). -/
def ceilPow2 (n : Nat) : Nat := if n ≤ 1 then 1 else 2 ^ (Nat.log2 (n - 1) + 1)

/-- `@Vector(n, α)`. -/
structure Vec (α : Type) (n : Nat) where
  lanes : Vector α n
  deriving Repr, Inhabited, BEq

/-- Decidable equality (a vector field of a packed struct, whose generated `structure` derives
`DecidableEq`). `==` stays the derived `BEq`. -/
instance {α : Type} {n : Nat} [DecidableEq α] : DecidableEq (Vec α n) := fun a b =>
  if h : a.lanes = b.lanes then isTrue (by cases a; cases b; simp_all)
  else isFalse (by intro e; cases e; exact h rfl)

/-- `n * Enc.size α`, rounded up to a power of 2: the ABI size and alignment of a vector whose
lanes fill whole bytes (`packedVecLayout n (8 * elemSize)`). -/
def vecLayout (n elemSize : Nat) : Nat := ceilPow2 (n * elemSize)

/-- A vector over an arbitrary encodable lane type: the lanes one after the other, each
`Enc.size α` bytes. The lane types that the translator emits (`BitVec w`, `Float fmt`, `Bool`)
use the higher-priority bit-packed instances below. -/
instance {α : Type} {n : Nat} [Enc α] : Enc (Vec α n) where
  size := vecLayout n (Enc.size α)
  align := vecLayout n (Enc.size α)
  encode v := padTo (vecLayout n (Enc.size α)) ((v.lanes.toArray.map Enc.encode).flatten)
  decode bs := do
    let xs ← (Array.range n).mapM fun i =>
      (Enc.decode (bs.extract (i * Enc.size α) ((i + 1) * Enc.size α)) : Result α)
    if h : xs.size = n then pure ⟨⟨xs, h⟩⟩ else throw .unspecified

/-! ## Bit-packed lanes (`docs/vector-proofs.md` §Memory layout)

With the LLVM backend (`stage2_llvm`), a vector in memory is the integer of its
`n * w` lane bits: lane `i` occupies bits `[i * w, (i + 1) * w)`, where `w` is the lane's
`@bitSizeOf` (not its ABI size), and the ABI size and alignment are both `⌈n * w / 8⌉` rounded
up to a power of 2 (Zig's `Type.abiSize`/`abiAlignment`, observed by
`tests/roadmap/vector-layouts/probe.zig`). For lanes that fill whole bytes (`u8`, `u32`, `f64`,
…) this is the lanes one after the other; for `u9`, `u24`, `u40` or `f80` the lanes are not
byte-aligned and the scalar ABI padding (`@sizeOf(u24) = 4`) is absent. `Check.lean`'s
`modelLayout` admits the non-byte case only for an AIR file whose profile names that backend. -/

/-- The ABI size and alignment of `@Vector(n, T)` with `@bitSizeOf(T) = w` (LLVM backend). -/
def packedVecLayout (n w : Nat) : Nat := ceilPow2 ((n * w + 7) / 8)

/-- The packed integer of lanes of `w` bits: the first lane in the low bits. -/
def packLanes {w : Nat} : List (BitVec w) → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ w * packLanes xs

/-- Lane `i` of the packed integer `x`: bits `[i * w, (i + 1) * w)`. -/
def laneOf (w x i : Nat) : BitVec w := BitVec.ofNat w (x >>> (i * w))

/-- The `n * w`-bit integer that holds the lanes of `v`, through each lane's bits `toBits`. -/
def Vec.packBits {α : Type} {n : Nat} (w : Nat) (toBits : α → BitVec w) (v : Vec α n) :
    BitVec (n * w) :=
  BitVec.ofNat (n * w) (packLanes (v.lanes.toList.map toBits))

/-- The encoding of a vector whose lanes are `w` bits wide: the bytes of `Vec.packBits`
(`intBytes`, little-endian, the bits above `n * w` in its last byte are padding), then undefined
padding bytes up to `packedVecLayout`. A decode reads the `n * w`-bit integer (`intOfBytes`, as a
load of `uN`) and splits it into lanes. -/
@[reducible] def Vec.packedEnc {α : Type} (n w : Nat) (toBits : α → BitVec w) (ofBits : BitVec w → α) :
    Enc (Vec α n) where
  size := packedVecLayout n w
  align := packedVecLayout n w
  encode v := padTo (packedVecLayout n w) (intBytes (v.packBits w toBits))
  decode bs := do
    let x ← intOfBytes (n * w) bs
    pure ⟨Vector.ofFn fun i => ofBits (laneOf w x.toNat i)⟩

/-- `@Vector(n, uW)`/`@Vector(n, iW)` in memory: bit-packed `W`-bit lanes. -/
instance (priority := high) {w n : Nat} : Enc (Vec (BitVec w) n) := Vec.packedEnc n w id id

/-- `@Vector(n, fW)` in memory: bit-packed lanes of the float's bits (`f80`: 80-bit stride). A
NaN lane's bits are undefined (`Float.detMask`), as a scalar NaN's are. -/
instance (priority := high) {fmt : FloatFmt} {n : Nat} : Enc (Vec (Float fmt) n) :=
  { Vec.packedEnc n fmt.width Float.bits Float.mk with
    encode v := padTo (packedVecLayout n fmt.width)
      (maskedBytes (v.packBits fmt.width Float.bits) (v.packBits fmt.width Float.detMask)) }

/-- The ABI size and alignment of `@Vector(n, bool)`: its lanes are bits, so `⌈n / 8⌉` bytes,
rounded up to a power of 2 (`packedVecLayout n 1`, `Check.lean`'s `modelLayout`). -/
def boolVecLayout (n : Nat) : Nat := ceilPow2 ((n + 7) / 8)

/-- The bit of a `bool` lane (`Zig.Packed Bool 1`'s `toBits`). -/
def boolBit (b : Bool) : BitVec 1 := if b then 1#1 else 0#1

/-- `@Vector(n, bool)` in memory: bit-packed 1-bit lanes, lane `i` is bit `i` of the `uN` of its
`n` bits (`intBytes`: the bits above `n` in the last byte are padding). -/
instance (priority := high) {n : Nat} : Enc (Vec Bool n) :=
  Vec.packedEnc n 1 boolBit (· == 1#1)

/-! ## Element-stride lanes (`docs/vector-proofs.md` §Element-stride layout)

The self-hosted x86_64 backend (`stage2_x86_64`) does not bit-pack integer and float lanes: a
lane sits at its ABI stride, as in the array `[n]T`, and the vector is padded to its alignment,
which the CPU's vector features set (`X86VecCpu`). A `bool` vector is bit-packed there too, at
another size and alignment above 64 lanes. The C backend (`stage2_c`) lays every vector out as
the array `[n]T`, a `bool` lane in a byte (`VecStride.array`). `Emit.lean` passes these encodings
explicitly for such a profile (`Layout.stridedLanes`); the proofs are in
`ZigLean/VecStride.lean`. -/

/-- The features of an x86_64 CPU that set the self-hosted backend's vector alignment (Zig's
`Type.abiAlignment`): `avx` (a vector of more than 16 bytes is 32-byte aligned), `avx512f` (more
than 32 bytes: 64), and `boolAvx`, the feature of the `bool` rule (more than 128 lanes: 32), which
is AVX2 in Zig 0.14.1 and AVX from 0.15.2. The default is the baseline CPU, none of them. -/
structure X86VecCpu where
  avx : Bool := false
  boolAvx : Bool := false
  avx512f : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The ABI alignment of `@Vector(n, T)` with the self-hosted x86_64 backend at the CPU `cpu`,
`T` an integer or float of ABI size `s`. -/
def x86VecAlign (cpu : X86VecCpu) (n s : Nat) : Nat :=
  if n = 0 ∨ s = 0 then 1
  else if cpu.avx512f ∧ 32 < n * s then 64
  else if cpu.avx ∧ 16 < n * s then 32
  else 16

/-- The ABI size of `@Vector(n, T)` with the self-hosted x86_64 backend at the CPU `cpu`: the
lanes at their ABI stride `s`, rounded up to the alignment. -/
def x86VecSize (cpu : X86VecCpu) (n s : Nat) : Nat := alignUp (n * s) (x86VecAlign cpu n s)

/-- The ABI alignment of `@Vector(n, bool)` with the self-hosted x86_64 backend at the CPU
`cpu`. -/
def x86BoolVecAlign (cpu : X86VecCpu) (n : Nat) : Nat :=
  if n = 0 then 1
  else if cpu.avx512f ∧ 256 < n then 64
  else if cpu.boolAvx ∧ 128 < n then 32
  else if n > 64 then 16 else ceilPow2 ((n + 7) / 8)

/-- The ABI size of `@Vector(n, bool)` with the self-hosted x86_64 backend at the CPU `cpu`: one
bit a lane, rounded up to the alignment. -/
def x86BoolVecSize (cpu : X86VecCpu) (n : Nat) : Nat :=
  alignUp ((n + 7) / 8) (x86BoolVecAlign cpu n)

/-- The ABI alignment of `@Vector(n, T)` with the C backend (`stage2_c`): the array `[n]T`'s, the
lane's alignment `a` (a `bool` lane: 1), 1 for no lanes. -/
def arrayVecAlign (n a : Nat) : Nat := if n = 0 then 1 else a

/-- How a backend that keeps a vector's lanes at their ABI stride (`Vec.stridedEnc`) aligns the
vector, and how it stores a `bool` lane:

* `x86 cpu`: the self-hosted x86_64 backend at the CPU's features (`x86VecAlign`); a `bool`
  vector is bit-packed (`Vec.x86BoolEnc` at `x86BoolVecAlign`);
* `array`: the C backend, the array `[n]T` (`arrayVecAlign`); a `bool` lane is a byte of its own
  (`Enc Bool`, 0 or 1), like any other lane. -/
inductive VecStride where
  | x86 (cpu : X86VecCpu)
  | array
  deriving DecidableEq, Repr, Inhabited

/-- The ABI alignment of a vector of `n` lanes of ABI size `s` and alignment `a`. -/
def VecStride.align : VecStride → (n s a : Nat) → Nat
  | .x86 cpu, n, s, _ => x86VecAlign cpu n s
  | .array, n, _, a => arrayVecAlign n a

/-- The ABI size: the lanes at their stride `s`, rounded up to `VecStride.align` (the size of
`Vec.stridedEnc` at that alignment). -/
def VecStride.size (r : VecStride) (n s a : Nat) : Nat := alignUp (n * s) (r.align n s a)

/-- A vector whose lanes sit at their ABI stride: the image of the array `[n]T` of its lanes
(`Enc (Vector α n)`), then undefined padding bytes up to the alignment `align`: the size is
`alignUp (n * Enc.size α) align`, so the lanes always fit. A decode reads the array. -/
@[reducible] def Vec.stridedEnc {α : Type} [Enc α] (n align : Nat) : Enc (Vec α n) where
  size := alignUp (n * Enc.size α) align
  align := align
  encode v := padTo (alignUp (n * Enc.size α) align) (Enc.encode v.lanes)
  decode bs := do
    let lanes ← (Enc.decode (bs.extract 0 (n * Enc.size α)) : Result (Vector α n))
    pure ⟨lanes⟩

/-- `Vec.packedEnc` at the size `size` and alignment `align` of another backend: the bytes of
the `n * w`-bit integer of the lanes, then undefined padding bytes up to `size`. -/
@[reducible] def Vec.packedEncAt {α : Type} (n w size align : Nat) (toBits : α → BitVec w)
    (ofBits : BitVec w → α) : Enc (Vec α n) where
  size := size
  align := align
  encode v := padTo size (intBytes (v.packBits w toBits))
  decode bs := do
    let x ← intOfBytes (n * w) bs
    pure ⟨Vector.ofFn fun i => ofBits (laneOf w x.toNat i)⟩

/-- `@Vector(n, bool)` with the self-hosted x86_64 backend at the alignment `align`
(`x86BoolVecAlign`): bit-packed lanes (`Vec.packedEnc`'s image), then undefined padding bytes up
to the alignment (`x86BoolVecSize` bytes). -/
@[reducible] def Vec.x86BoolEnc (n align : Nat) : Enc (Vec Bool n) :=
  Vec.packedEncAt n 1 (alignUp ((n + 7) / 8) align) align boolBit (· == 1#1)

/-- A vector with every lane `a` (`splat`). -/
def Vec.splat {α : Type} {n : Nat} (a : α) : Vec α n := ⟨Vector.replicate n a⟩

/-- Lane `i` replaced by `x`: the value that a write of one lane leaves in memory. -/
def Vec.set {α : Type} {n : Nat} (v : Vec α n) (i : Fin n) (x : α) : Vec α n :=
  ⟨v.lanes.set i x⟩

/-- Lane-wise unary op. -/
def Vec.map {α β : Type} {n : Nat} (f : α → β) (v : Vec α n) : Vec β n := ⟨v.lanes.map f⟩

/-- Lane-wise binary op (`add_wrap`, `bit_and`, …). -/
def Vec.map2 {α β γ : Type} {n : Nat} (f : α → β → γ) (a : Vec α n) (b : Vec β n) : Vec γ n :=
  ⟨Vector.zipWith f a.lanes b.lanes⟩

/-- Lane-wise unary op in a monad, lane 0 first: `Result` (throws on the first lane that throws) or
`MemM` (a transcendental function, `Float.libmCall`: one call per lane). The monad is the one of `f`,
not the one that the context expects: a body lifts the whole op, not each lane. -/
@[elab_without_expected_type]
def Vec.mapM {m : Type → Type} [Monad m] {α β : Type} {n : Nat} (f : α → m β) (v : Vec α n) :
    m (Vec β n) := do
  let lanes ← v.lanes.mapM f
  pure ⟨lanes⟩

/-- Lane-wise binary op in `Result` (checked arithmetic: throws on the first lane that
overflows). -/
def Vec.map2M {α β γ : Type} {n : Nat} (f : α → β → Result γ) (a : Vec α n) (b : Vec β n) :
    Result (Vec γ n) := do
  let lanes ← (a.lanes.zip b.lanes).mapM fun (x, y) => f x y
  pure ⟨lanes⟩

/-- Lane-wise ternary op in `Result` (`@mulAdd`). -/
def Vec.map3M {α β γ δ : Type} {n : Nat} (f : α → β → γ → Result δ) (a : Vec α n) (b : Vec β n)
    (c : Vec γ n) : Result (Vec δ n) := do
  let lanes ← ((a.lanes.zip b.lanes).zip c.lanes).mapM fun ((x, y), z) => f x y z
  pure ⟨lanes⟩

/-- A vector of pairs as a pair of vectors (`@addWithOverflow` on vectors). -/
def Vec.unzip {α β : Type} {n : Nat} (v : Vec (α × β) n) : Vec α n × Vec β n :=
  (⟨v.lanes.map (·.1)⟩, ⟨v.lanes.map (·.2)⟩)

/-- `select`: lane `i` is `a`'s lane if `pred`'s lane `i` is true, else `b`'s. -/
def Vec.select {α : Type} {n : Nat} (pred : Vec Bool n) (a b : Vec α n) : Vec α n :=
  ⟨pred.lanes.mapFinIdx fun i p _ => if p then a.lanes[i] else b.lanes[i]⟩

/-- `@reduce`: fold the vector left to right, lane 0 first (Zig's lane order). Unreachable for
`n = 0`: no Zig vector has length 0 (`[Inhabited α]` is only for the `!`-indexed lane 0, never
actually hit at `n = 0`). -/
def Vec.reduce {α : Type} {n : Nat} [Inhabited α] (f : α → α → α) (v : Vec α n) : α :=
  (v.lanes.toArray.extract 1 n).foldl f v.lanes.toArray[0]!

/-- `@reduce`, monadic (float `.Min`/`.Max`: `Zig.Float.minChk`/`maxChk` can throw). -/
def Vec.reduceM {α : Type} {n : Nat} [Inhabited α] (f : α → α → Result α) (v : Vec α n) :
    Result α :=
  (v.lanes.toArray.extract 1 n).foldlM f v.lanes.toArray[0]!

end Zig
