import ZigLean.VecMem
import ZigLean.Endian
import ZigLean.Float.Allowed
import ZigLean.Float.TargetOps
import ZigLean.Mem.Thread
import Air2Lean.Air.Dialect

/-! T04: the model's side of the two aarch64 profiles' recorded probe results
(`tests/roadmap/aarch64-abi/expected/<zig>/<triple>-<mode>.txt`, `docs/aarch64-abi.md`).

* Kernel-checked: for each profile, the recorded sizes and alignments of the probed integers,
  floats (incl. that profile's `c_longdouble`), vectors and atomic cells, and its atomic width
  limit, are the model's (`Zig.Enc`, `Zig.intSize`/`intAlign`, `Zig.packedVecLayout`)
  — `linuxGnu_layouts`, `macosNone_layouts`.
* Run time, `lake env lean --run tests/roadmap/aarch64-abi/Model.lean TRIPLE FILE`: FILE's layout
  lines must be exactly that profile's kernel-checked table (so the theorem is about that file),
  and each float/atomic result line must be allowed by the model (`Zig.Float.Allowed`: bit for
  bit, or any NaN for a NaN), except the declared divergences of that profile, which must
  diverge. A divergence is printed and never counted as a match. `--image` checks the
  extended-precision vector images whose padding the packed-vector probe masks.
* Synchronization rows: each `rmw` row is the model's `RmwOp.apply`; the `order` rows are the
  same for every ordering the compiler accepts; the `litmus` rows are the sequentially forced
  counts and zero forbidden outcomes; the `limit` rows are the rejected-program messages. The
  `atomic_ext` rows (bool, enum, pointer and float cells) are native observations only: the
  model has no such atomics.
* `f80atomic` rows: each atomic op on an `f80` cell (`atomic_f80.zig`), with the compiler's
  rejection or, if it runs, whether it does the op. The translator rejects every float atomic,
  so none is a claim of the model; each is printed as rejected, never counted as a match
  (`f80AtomicRow?`).
* `futex` rows (`futex.zig`): `Futex.lean` checks each one against the outcomes of the OS rows
  (`ZigLean/Os/Futex.lean`); this file only requires that the profile's rows are recorded. So
  for the `unfair` rows (aarch64-macos-none: `os_unfair_lock`), which `Futex.lean` records as
  native observations that no OS row models.
* `fma` rows: each `@mulAdd` is the result of the translator's rule for the file's target, Zig
  version and CPU (`Air2Lean.Dialect.f16MulAdd`; `f32`/`f64`: the fused instruction).
* `cpu` rows: the probe at the profile's other CPUs (`cpus`), as its differences from the
  baseline. Only the CPU's name, its features and the `fma` rows may differ, and every `fma` row
  must be the rule's result for that CPU's features (`cpuRows`). -/

open Zig

namespace T04

inductive LaneKind where
  | int | bool | float
  deriving BEq, Repr

/-- A profile's recorded layouts. Integers: name, bits, size, align. Floats: name, format,
size, align. Vectors: name, lanes, lane bits, lane kind, size, align. Atomic cells: name,
bits, size, align. -/
structure Recorded where
  ints : List (String × Nat × Nat × Nat)
  floats : List (String × FloatFmt × Nat × Nat)
  vectors : List (String × Nat × Nat × LaneKind × Nat × Nat)
  atomics : List (String × Nat × Nat × Nat)
  /-- The widest integer `@atomicRmw` accepts (`limits/atomic_u256.zig` must be rejected). -/
  atomicMaxBits : Nat
  cacheLine : Nat
  deriving BEq, Repr

/-- The translator's alignment cap of a float of `bits` bits on the profile of `os` at Zig
version `v` (`Air2Lean.Dialect.floatAlignCap`, the target row's `floatAlign8`). -/
def floatCap (os : String) (v : Air2Lean.ZigVersion) (bits : Nat) : Option Nat :=
  ({ version := v, arch := "aarch64", os } : Air2Lean.Dialect).floatAlignCap bits

/-- The model's layout of each recorded row, under the float caps `cap` (the encoding the
generated code binds, `Zig.floatEncOf .little fmt (cap bits)`). An atomic cell is a plain
integer cell: the model's atomics need it naturally aligned (size = alignment), the premise of
single-copy atomicity on aarch64 (LDXP/STXP, CASP need 16-byte alignment for 128 bits). -/
def Recorded.consistent (r : Recorded) (cap : Nat → Option Nat) : Bool :=
  r.ints.all (fun (_, bits, size, align) =>
      Enc.size (BitVec bits) == size && Enc.align (BitVec bits) == align) &&
    r.floats.all (fun (_, fmt, size, align) =>
      let e := floatEncOf .little fmt (cap fmt.width)
      e.size == size && e.align == align) &&
    r.vectors.all (fun (_, n, w, kind, size, align) =>
      if kind == .float && w == 80 && cap 80 == some 8 then
        let e := floatEncOf .little .f80 (cap 80)
        VecStride.array.size n e.size e.align == size &&
          VecStride.array.align n e.size e.align == align
      else
        let l := if kind == .bool then boolVecLayout n else packedVecLayout n w
        l == size && l == align) &&
    r.atomics.all (fun (_, bits, size, align) =>
      Enc.size (BitVec bits) == size && Enc.align (BitVec bits) == align && size == align &&
        bits ≤ r.atomicMaxBits)

/-- The rows both profiles share; `c_longdouble` and the alignments of `f80` and `f128` are
the profile's and the version's. -/
def common (longDouble : FloatFmt) (size f80Align f128Align : Nat) : Recorded where
  ints := [("u7", 7, 1, 1), ("i7", 7, 1, 1), ("u24", 24, 4, 4), ("i24", 24, 4, 4),
    ("u40", 40, 8, 8), ("i40", 40, 8, 8), ("u65", 65, 16, 16), ("u96", 96, 16, 16),
    ("u128", 128, 16, 16), ("i128", 128, 16, 16)]
  floats := [("f16", .f16, 2, 2), ("f32", .f32, 4, 4), ("f64", .f64, 8, 8),
    ("f80", .f80, 16, f80Align), ("f128", .f128, 16, f128Align),
    ("c_longdouble", longDouble, size, size)]
  vectors := [("u9x4", 4, 9, .int, 8, 8), ("i9x2", 2, 9, .int, 4, 4),
    ("u12x3", 3, 12, .int, 8, 8), ("u4x4", 4, 4, .int, 2, 2), ("u1x8", 8, 1, .int, 1, 1),
    ("u24x2", 2, 24, .int, 8, 8), ("u24x3", 3, 24, .int, 16, 16),
    ("u40x2", 2, 40, .int, 16, 16), ("f80x2", 2, 80, .float, 32, if f80Align == 8 then 8 else 32),
    ("bool5", 5, 1, .bool, 1, 1), ("bool16", 16, 1, .bool, 2, 2), ("u8x3", 3, 8, .int, 4, 4),
    ("u16x3", 3, 16, .int, 8, 8), ("u32x3", 3, 32, .int, 16, 16)]
  atomics := [("u8", 8, 1, 1), ("u16", 16, 2, 2), ("u24", 24, 4, 4), ("u32", 32, 4, 4),
    ("u40", 40, 8, 8), ("u64", 64, 8, 8), ("u128", 128, 16, 16)]
  atomicMaxBits := 128
  cacheLine := 128

/-- aarch64-linux-gnu, ReleaseSafe: `long double` is IEEE binary128. Zig 0.17.1 (LLVM 22) aligns
`f80` to 8 bytes; `f128`, as `long double`, keeps 16 (the native `float` rows). -/
def linuxGnu (v : Air2Lean.ZigVersion) : Recorded :=
  common .f128 16 (if v == .v0_17_1 then 8 else 16) 16
/-- aarch64-macos-none, ReleaseSafe: `long double` is `double`. Zig 0.17.1 aligns `f80` and `f128`
to 8 bytes. -/
def macosNone (v : Air2Lean.ZigVersion) : Recorded :=
  let a := if v == .v0_17_1 then 8 else 16
  common .f64 8 a a

/-- Every recorded version's table is the model's under the translator's float caps
(`floatCap`): the encoding the generated code binds has the recorded size and alignment. -/
theorem linuxGnu_layouts :
    Air2Lean.Target.aarch64Probed.all (fun v => (linuxGnu v).consistent (floatCap "linux" v)) = true := by
  decide
theorem macosNone_layouts :
    Air2Lean.Target.aarch64Probed.all (fun v => (macosNone v).consistent (floatCap "macos" v)) = true := by
  decide

/-- The probed vectors resolve to the bit-packed instances that `packedVecLayout` describes. -/
example : Enc.size (Vec (BitVec 24) 3) = 16 := rfl
example : Enc.size (Vec (Float .f80) 2) = 32 := rfl
example : Enc.size (Vec Bool 16) = 2 := rfl
/-- Up to 0.16.0 `f80` is 16/16 (no cap); at 0.17.1 the capped encoding keeps the size 16 and
aligns to 8, and on aarch64-macos so does `f128`. -/
example : floatCap "linux" .v0_16_0 80 = none ∧ floatCap "linux" .v0_17_1 80 = some 8 ∧
    floatCap "linux" .v0_17_1 128 = none ∧ floatCap "macos" .v0_17_1 128 = some 8 := by decide
example : (floatEncOf .little .f80 (some 8)).size = 16 ∧ (floatEncOf .little .f80 (some 8)).align = 8 :=
  ⟨rfl, rfl⟩
example : (linuxGnu .v0_16_0).floats ≠ (macosNone .v0_16_0).floats := by decide

/-! ## Float and atomic results (run time) -/

def hexNat? (s : String) : Option Nat :=
  if s.isEmpty then none else s.toList.foldlM (init := 0) fun acc c =>
    if '0' ≤ c && c ≤ '9' then some (16 * acc + (c.toNat - '0'.toNat))
    else if 'a' ≤ c && c ≤ 'f' then some (16 * acc + (c.toNat - 'a'.toNat + 10))
    else none

/-- The model's result of one probe case. -/
inductive Out where
  | float (fmt : FloatFmt) (x : Float fmt)
  | nat (v : Nat)
  | bool (b : Bool)
  | unspecified

/-- `Float.Allowed` for a float; exact equality otherwise. -/
def Out.allows : Out → String → Bool
  | .float fmt x, s => match hexNat? s with
    | some r =>
      let y : Float fmt := ⟨BitVec.ofNat fmt.width r⟩
      decide (r < 2 ^ fmt.width) && (if x.isNaN then y.isNaN else x == y)
    | none => false
  | .nat v, s => hexNat? s == some v
  | .bool b, s => s == toString b
  | .unspecified, _ => false

def bitsF (fmt : FloatFmt) (n : Nat) : Float fmt := ⟨BitVec.ofNat fmt.width n⟩
/-- The bits below the exponent of a normal number with fraction `frac`: f80 stores the integer
bit. -/
def rest (fmt : FloatFmt) (frac : Nat) : Nat :=
  if fmt = .f80 then 2 ^ fmt.fracBits + frac else frac

/-- `probe.zig`'s `floatCases` and `probeF80`, in the model's default (`ieee`) semantics. -/
def floatCase (fmt : FloatFmt) (name : String) : Option Out :=
  let n (k : Nat) : Float fmt := Zig.Float.ofInt fmt false (BitVec.ofNat 8 k)
  let one := n 1
  let three := n 3
  let half := Zig.Float.div one (n 2)
  let zero : Float fmt := Zig.Float.zero false
  let tiny := bitsF fmt 1
  let minNormal := Zig.Float.pack fmt false 1 (rest fmt 0)
  let max := Zig.Float.pack fmt false (2 ^ fmt.expBits - 2) (rest fmt (2 ^ fmt.fracBits - 1))
  let eps := Zig.Float.pack fmt false (fmt.bias - fmt.fracBits) (rest fmt 0)
  let f := Out.float fmt
  let invalid : List (String × Nat) := [("unnormal(e=1,i=0)", 0x0001_0000000000000001),
    ("pseudo-inf", 0x7fff_0000000000000000), ("pseudo-nan", 0x7fff_4000000000000000),
    ("pseudo-denormal", 0x0000_8000000000000000)]
  match name with
  | "1/3" => f (Zig.Float.div one three)
  | "sqrt(2)" => f (Zig.Float.sqrt (n 2))
  | "0/0" => f (Zig.Float.div zero zero)
  | "nan+1" => f (Zig.Float.add Zig.Float.nan one)
  | "-nan" => f (Zig.Float.neg Zig.Float.nan)
  | "tiny*0.5" => f (Zig.Float.mul tiny half)
  | "tiny*1.5" => f (Zig.Float.mul tiny (Zig.Float.div three (n 2)))
  | "min_normal*0.5" => f (Zig.Float.mul minNormal half)
  | "min_normal-tiny" => f (Zig.Float.sub minNormal tiny)
  | "max*2" => f (Zig.Float.mul max (n 2))
  | "mulAdd(1+e,1-e,-1)" => f (Zig.Float.fma (Zig.Float.add one eps) (Zig.Float.sub one eps) (Zig.Float.neg one))
  | "f64(1/3)" => Out.float .f64 (Zig.Float.conv .f64 (Zig.Float.div one three))
  | "f64(tiny)" => Out.float .f64 (Zig.Float.conv .f64 tiny)
  | "of(f64.tiny)" => f (Zig.Float.conv fmt (bitsF .f64 1))
  | "of(u128.max)" => f (Zig.Float.ofInt fmt false (BitVec.allOnes 128))
  | "u64(1e19)" =>
    match (Zig.Float.toInt false 64 true (Zig.Float.ofInt fmt false (BitVec.ofNat 64 (10 ^ 19)))).run with
    | some (.ok v) => Out.nat v.toNat
    | _ => Out.unspecified
  | "isnan(0/0)" => Out.bool (Zig.Float.div zero zero).isNaN
  | _ =>
    if fmt ≠ .f80 then none else
    invalid.findSome? fun (enc, b) =>
      let x := bitsF .f80 b
      if name == enc ++ "+0" then some (Out.float .f80 (Zig.Float.add x (Zig.Float.zero false)))
      else if name == s!"isnan({enc})" then some (Out.bool (Zig.Float.ne x x))
      else none

/-- The sequential reading of the model's atomics (`ZigLean/Mem/Thread.lean`: `cmpxchgAt`
compares the `bits`-bit value, `atomicRmwAt` wraps) for `probe.zig`'s `atomic` sequence from
`max - 1`: cmpxchg succeeds, the second fails with `max`, fetch-add returns `max`, xchg
returns `max + 2` (wrapped), the load gives `0x5a`. The padding bytes are undefined in the
model, so the raw cell images are not compared. -/
def atomicCase (bits : Nat) (won lost added swapped loaded : String) : Bool :=
  let max := 2 ^ bits - 1
  won == "true" && hexNat? lost == some max && hexNat? added == some max &&
    hexNat? swapped == some ((max + 2) % 2 ^ bits) && hexNat? loaded == some 0x5a

/-- Results that differ from the model on that profile, with the reason. Each must diverge:
a listed case that matches fails the check (the list is stale). -/
def softF80Divergences : List (String × String) := [
  -- `unnormal+0` itself is allowed: the model classifies the unnormal it returns as a NaN.
  ("fop f80 isnan(unnormal(e=1,i=0))", "soft-float f80 (compiler_rt) treats an unnormal as a number, not NaN (the model and x87: NaN)"),
  ("fop f80 pseudo-denormal+0", "soft-float f80 keeps the pseudo-denormal encoding; the model (x87) normalizes it")]

/-- Zig before 0.16.0: the soft-float `@sqrt` of f80 and f128 on aarch64 is computed at f64
precision (`sqrt(2)` has 53 correct bits, the rest zero). 0.16.0 rounds correctly. -/
def divergences : List (String × String) := softF80Divergences

/-- The declared divergences of each version: the soft-float `f80` rows, and before 0.16.0 the
`f64`-precise `@sqrt`. (Padded-width `cmpxchg` and `.Max`/`.Min` rows are not declared: they
are `rejectedByTranslator`.) -/
def divergencesIn (version : String) : List (String × String) :=
  if version == "0.17.1" then softF80Divergences
  else if version == "0.14.1" || version == "0.15.2" then divergences ++ [
    ("fop f80 sqrt(2)", "@sqrt of f80 is correct to f64 precision only (compiler_rt before 0.16.0)"),
    ("fop f128 sqrt(2)", "@sqrt of f128 is correct to f64 precision only (compiler_rt before 0.16.0)")]
  else divergences

/-! ## Synchronization rows (run time) -/

def rmwOp? : String → Option RmwOp
  | "Xchg" => some .xchg | "Add" => some .add | "Sub" => some .sub | "And" => some .and
  | "Nand" => some .nand | "Or" => some .or | "Xor" => some .xor | "Max" => some .max
  | "Min" => some .min | _ => none

/-- `rmw <type> <op> <cell> <operand> <returned> <final>`: the call returns the old cell and
leaves the model's `RmwOp.apply` of it (signed `Max`/`Min` for `iN`). -/
def rmwCase (bits : Nat) (signed : Bool) (op : RmwOp) (cell operand returned final : String) : Bool :=
  match hexNat? cell, hexNat? operand, hexNat? returned, hexNat? final with
  | some c, some v, some r, some f =>
    c < 2 ^ bits && v < 2 ^ bits && r == c &&
      f == (op.apply signed (BitVec.ofNat bits c) (BitVec.ofNat bits v)).toNat
  | _, _, _, _ => false

def splitOnce (c : Char) (s : String) : Option (String × String) :=
  match s.splitOn c.toString with
  | [a, b] => some (a, b)
  | _ => none

/-- `order <op> <ordering>:<result> ...`: the orderings that the compiler accepts, in order, and
a result independent of them (a store or load of 9, 7; adds from 9; cmpxchg from 14, each
consecutive and successful). -/
def orderCase (kind : String) (cells : List String) : Bool :=
  let pairs := cells.filterMap (splitOnce ':')
  pairs.length == cells.length &&
  match kind with
  | "load" => pairs == [("monotonic", "7"), ("acquire", "7"), ("seq_cst", "7")]
  | "store" => pairs == [("monotonic", "9"), ("release", "9"), ("seq_cst", "9")]
  | "rmw" => pairs == [("monotonic", "9"), ("acquire", "a"), ("release", "b"), ("acq_rel", "c"),
      ("seq_cst", "d")]
  | "cmpxchg" =>
    let names := ["monotonic/monotonic", "acquire/monotonic", "acquire/acquire",
      "release/monotonic", "release/acquire", "acq_rel/monotonic", "acq_rel/acquire",
      "seq_cst/monotonic", "seq_cst/acquire", "seq_cst/seq_cst"]
    pairs.map (·.1) == names &&
      (pairs.zipIdx.all fun ((_, v), i) => v == s!"{String.ofList (Nat.toDigits 16 (14 + i))},true")
  | _ => false

/-- Native observations of cell types the model's integer atomics do not cover. -/
def atomicExtRows : List (List String) := [
  ["bool", "1", "1", "false", "true", "true"], ["enum_u8", "1", "1", "red", "true", "green"],
  ["pointer", "8", "8", "true", "true", "5"],
  ["f32", "4", "4", "3fc00000", "40700000", "bf800000", "bfc00000"],
  ["f64", "8", "8", "3ff8000000000000", "400e000000000000", "bff0000000000000", "bff8000000000000"]]

/-- `litmus`: no forbidden outcome, and the counters the sequential model forces (four threads
adding `per_thread` each, wrapping at the cell width). -/
def litmusCase : List String → Bool
  | ["mp_release_acquire", "violations", "0", "rounds", _] => true
  | ["sb_seq_cst", "both_zero", "0", "unset", "0", "rounds", _] => true
  | ["counters", "u8", a, "u24", b, "u128", c, "cas_u64", d, "per_thread", n] =>
    match n.toNat? with
    | some n => a.toNat? == some (4 * n % 2 ^ 8) && b.toNat? == some (4 * n % 2 ^ 24) &&
        c.toNat? == some (4 * n) && d.toNat? == some (4 * n)
    | none => false
  | _ => false

/-- The program that the compiler must reject, and its first error (spaces as `_`). -/
def limitMessages : List (String × String) := [
  ("atomic_array", "expected_bool,_integer,_float,_enum,_packed_struct,_or_pointer_type;_found_'[2]u8'"),
  ("atomic_vector", "expected_bool,_integer,_float,_enum,_packed_struct,_or_pointer_type;_found_'@Vector(2,_u32)'"),
  ("bool_add", "@atomicRmw_with_bool_only_allowed_with_.Xchg"),
  ("cmpxchg_failure_release", "failure_atomic_ordering_must_not_be_release_or_acq_rel"),
  ("cmpxchg_failure_stronger", "failure_atomic_ordering_must_be_no_stricter_than_success"),
  ("float_and", "@atomicRmw_with_float_only_allowed_with_.Xchg,_.Add,_.Sub,_.Max,_and_.Min"),
  ("load_acq_rel", "@atomicLoad_atomic_ordering_must_not_be_release_or_acq_rel"),
  ("load_release", "@atomicLoad_atomic_ordering_must_not_be_release_or_acq_rel"),
  ("rmw_unordered", "@atomicRmw_atomic_ordering_must_not_be_unordered"),
  ("store_acq_rel", "@atomicStore_atomic_ordering_must_not_be_acquire_or_acq_rel"),
  ("store_acquire", "@atomicStore_atomic_ordering_must_not_be_acquire_or_acq_rel")]

def intBits? (name : String) : Option Nat :=
  if name.startsWith "u" || name.startsWith "i" then (name.drop 1).toString.toNat? else none

def fmtOf? : String → Option FloatFmt
  | "f16" => some .f16 | "f32" => some .f32 | "f64" => some .f64
  | "f80" => some .f80 | "f128" => some .f128 | _ => none

/-! ## `@mulAdd` and the CPU (run time) -/

/-- The value of the term that the translator emits for an `f16` `@mulAdd` under `rule` on
aarch64 (`FCtx.mulAddExpr` in `Air2Lean/Emit.lean`; `test_mul_add.py` checks the emitted terms).
`none`: a rule that no ReleaseSafe row has (`viaF32OrF64`, checked on the rows of
`tests/roadmap/mul-add-lowering/F16Debug.lean`). -/
def f16MulAdd (rule : Air2Lean.F16MulAdd) (a b c : Float .f16) : Option (Float .f16) :=
  let wide (x : Float .f16) : Float .f64 := Zig.Float.conv .f64 x
  match rule with
  | .fused => some (Zig.Float.fmaFused a b c)
  | .viaF32 => some (Zig.Float.fma a b c)
  | .viaF64 _ => some (Zig.Float.conv .f16 (Zig.Float.fmaFused (wide a) (wide b) (wide c)))
  | .viaF64MulAdd =>
    some (Zig.Float.conv .f16 (Zig.Float.add (Zig.Float.mul (wide a) (wide b)) (wide c)))
  | .viaF32OrF64 => none

/-- The translator's `f16` `@mulAdd` rule for the profile `os` (aarch64, the LLVM backend,
ReleaseSafe), a Zig version and a CPU with or without `fullfp16`. -/
def f16Rule (os : String) (version : Air2Lean.ZigVersion) (fullfp16 : Bool) : Air2Lean.F16MulAdd :=
  ({ version, arch := "aarch64", os, backend := Air2Lean.Target.llvmBackend, buildMode := "ReleaseSafe",
     features := if fullfp16 then #["fp_armv8", "fullfp16"] else #["fp_armv8"] } :
    Air2Lean.Dialect).f16MulAdd

/-- An `fma <type> <a> <b> <c> <result>` row is the model's `@mulAdd`: the `f16` rule, and the
fused instruction on `f32` and `f64`. -/
def fmaCase (rule : Air2Lean.F16MulAdd) (ty a b c r : String) : Bool :=
  match fmtOf? ty, hexNat? a, hexNat? b, hexNat? c with
  | some fmt, some a, some b, some c =>
    let out : Option Out := match fmt with
      | .f16 => (f16MulAdd rule (bitsF .f16 a) (bitsF .f16 b) (bitsF .f16 c)).map (.float .f16 ·)
      | .f32 | .f64 => some (.float fmt (Zig.Float.fmaFused (bitsF fmt a) (bitsF fmt b) (bitsF fmt c)))
      | _ => none
    out.any (·.allows r)
  | _, _, _, _ => false

/-- The other CPUs of a profile whose probe output is recorded (`CPUS` in
`scripts/aarch64-abi.py`). -/
def cpus : String → List String
  | "aarch64-linux-gnu" => ["generic+fullfp16", "generic+lse+rcpc", "generic+outline_atomics"]
  | "aarch64-macos-none" => ["generic", "generic+lse", "apple_m1-fullfp16", "apple_m1+outline_atomics"]
  | _ => []

/-- The layout table that the file's lines record, in `Recorded`'s shape (the vector shapes and
the `c_longdouble` format, which the lines do not carry, are taken from `ref`). -/
def parseLayouts (ref : Recorded) (lines : List (List String)) : Except String Recorded := do
  let nat (s : String) : Except String Nat := s.toNat?.elim (throw s!"not a number: {s}") pure
  let mut r : Recorded := ⟨[], [], [], [], 0, 0⟩
  for l in lines do
    match l with
    | "int" :: name :: size :: align :: bits :: _ =>
      unless intBits? name == bits.toNat? do throw s!"int {name}: {bits} bits"
      r := { r with ints := r.ints ++ [(name, ← nat bits, ← nat size, ← nat align)] }
    | "float" :: name :: size :: align :: _ =>
      let fmt ← match fmtOf? name, ref.floats.find? (·.1 == name) with
        | some fmt, _ => pure fmt
        | none, some (_, fmt, _) => pure fmt
        | none, none => throw s!"float {name}: unknown"
      r := { r with floats := r.floats ++ [(name, fmt, ← nat size, ← nat align)] }
    | "vector" :: name :: size :: align :: _ =>
      let some (_, n, w, b, _) := ref.vectors.find? (·.1 == name) | throw s!"vector {name}: unknown"
      r := { r with vectors := r.vectors ++ [(name, n, w, b, ← nat size, ← nat align)] }
    | "atomic" :: name :: size :: align :: "pad00" :: _ =>
      let some bits := intBits? name | throw s!"atomic {name}: not an integer"
      r := { r with atomics := r.atomics ++ [(name, bits, ← nat size, ← nat align)] }
    | ["limit", "atomic_u256", msg] =>
      match msg.splitOn "-bit" with
      | pre :: _ => r := { r with atomicMaxBits := ← nat ((pre.splitOn "expected_").getLast!) }
      | _ => throw "limit: unparsable"
    | ["sync", "cache_line", v] => r := { r with cacheLine := ← nat v }
    | _ => pure ()
  return r

/-- An integer representation with padding bits (bit width other than `8 * @sizeOf`): the
translator rejects a `cmpxchg` and an RMW `.Max`/`.Min` on it (`PADDED_ATOMIC`,
`CheckCtx.checkPaddedAtomic` in `Air2Lean/Check.lean`), so a divergent native result of exactly
those operations is not a claim of the model. -/
def padded (ty : String) : Bool :=
  match intBits? ty with
  | some bits => bits != 8 * Zig.intSize bits
  | none => false

/-- The `atomic` row of a padded type when only its `cmpxchg` results differ: the first
`cmpxchg` failed (`won = false`, the cell keeps `max - 1`) and every later result follows from
the cell it actually left. Any other difference stays a failure. -/
def paddedAtomicCase (bits : Nat) (won lost added swapped loaded : String) : Bool :=
  let max := 2 ^ bits - 1
  won == "false" && hexNat? lost == some (max - 1) && hexNat? added == some (max - 1) &&
    hexNat? swapped == some ((max + 1) % 2 ^ bits) && hexNat? loaded == some 0x5a

/-- A result line that diverges in an operation the translator rejects (`PADDED_ATOMIC`): a
padded `atomic` row whose only difference is its `cmpxchg` (`paddedAtomicCase`), or an `rmw`
`.Max`/`.Min` row of a padded type. -/
def rejectedByTranslator : List String → Bool
  | ["atomic", name, _, _, _, _, won, lost, added, swapped, loaded, _] =>
    padded name && (intBits? name).any fun bits => paddedAtomicCase bits won lost added swapped loaded
  | ["rmw", ty, op, _, _, _, _] => padded ty && (op == "Max" || op == "Min")
  | _ => false

/-- The value of a `feature <name> <0|1>` row. -/
def feature (rows : List (List String)) (name : String) : Option Bool :=
  rows.findSome? fun l => match l with
    | ["feature", n, v] => if n == name then some (v == "1") else none
    | _ => none

/-- The `cpu <name> …` rows of one CPU against the baseline rows `base` (whose `fullfp16` is
`baseFp16`). A row that differs
from the baseline must be the CPU's name, a feature, an `fma` row, or a row of an operation
that the translator rejects (`rejectedByTranslator`, never a match); the count of unchanged
rows must be the rest; and every `fma` row, changed or not, must be the rule's result with the
CPU's `fullfp16`. Returns the number of `fma` rows checked and the rejected rows, or what is
wrong. -/
def cpuRows (os : String) (version : Air2Lean.ZigVersion) (baseFp16 : Bool) (cpu : String)
    (base rows : List (List String)) : Except String (Nat × List String) := do
  let changed := rows.filter (·.head? != some "same")
  let [["same", same, "of", total]] := rows.filter (·.head? == some "same")
    | throw s!"cpu {cpu}: no single `same <k> of <n>` row"
  unless same.toNat?.isSome && total.toNat? == same.toNat?.map (· + changed.length) do
    throw s!"cpu {cpu}: `same {same} of {total}` with {changed.length} changed rows"
  -- The rows of `probe.zig` (the other baseline rows are those of the vector probe, the limit
  -- programs and the `f80` atomics, which run at the baseline CPU only, and the `lower` rows of
  -- every CPU, which `Lowering.lean` checks).
  let probe := base.filter fun l =>
    !(l.head?.any (["vector", "lane", "load", "pad", "limit", "f80atomic", "lower"].contains ·))
  unless total.toNat? == some probe.length do
    throw s!"cpu {cpu}: `same {same} of {total}`, but the baseline has {probe.length} probe rows"
  let mut rejected : List String := []
  for l in changed do
    match l with
    | ["meta", "cpu", _] | ["feature", _, _] | ["fma", _, _, _, _, _] => pure ()
    | _ =>
      if rejectedByTranslator l then rejected := rejected ++ [s!"cpu {cpu} {" ".intercalate (l.take 5)}"]
      else throw s!"cpu {cpu}: `{" ".intercalate l}` depends on the CPU, which the model does not state"
  let rule := f16Rule os version ((feature changed "fullfp16").getD baseFp16)
  let fmas := base.filter (·.head? == some "fma")
  for l in fmas do
    let ["fma", ty, a, b, c, r] := l | throw s!"malformed {" ".intercalate l}"
    -- The CPU's row: the changed one with these operands, else the baseline's.
    let r := (changed.findSome? fun l' => match l' with
      | ["fma", ty', a', b', c', r'] => if [ty', a', b', c'] == [ty, a, b, c] then some r' else none
      | _ => none).getD r
    unless fmaCase rule ty a b c r do
      throw s!"cpu {cpu}: fma {ty} {a} {b} {c} = {r} is not the model's result"
  for l in changed do
    if let ["fma", ty, a, b, c, _] := l then
      unless fmas.any (·.take 5 == ["fma", ty, a, b, c]) do
        throw s!"cpu {cpu}: fma {ty} {a} {b} {c} is not a baseline row"
  return (fmas.length, rejected)

/-- The atomic ops on an `f80` cell that the probe builds (`F80_OPS` in `scripts/aarch64-abi.py`). -/
def f80AtomicOps : List String :=
  ["load_monotonic", "load_acquire", "load_seq_cst", "store_monotonic", "store_release",
    "store_seq_cst", "rmw_Xchg", "rmw_Add", "rmw_Sub", "rmw_Max", "rmw_Min", "cmpxchg_strong",
    "cmpxchg_weak"]

/-- The native outcome of a well-formed `f80atomic` row, or `none`: Sema rejects the op (`zig`),
the LLVM backend fails on it (`llvm`), or the program runs and records whether the cell and the
returned value are those of the op without atomics. The translator rejects every float atomic
whatever the row records (`CheckCtx.atomicChild`, "a float atomic is outside the subset";
`tests/roadmap/aarch64-abi/test_float_atomics.py`), so no such row is a claim of the model. On
Zig 0.17.1 an `@atomicStore` runs and leaves another value in the cell
(`docs/upstream/f80-atomic-store.md`). -/
def f80AtomicRow? : List String → Option String
  | "f80atomic" :: op :: outcome =>
    let flag (name s : String) := s == s!"{name}=model" || s == s!"{name}=other"
    let what := match outcome with
      | ["zig", msg] => some s!"Sema rejects it ({msg})"
      | ["llvm", msg] => some s!"LLVM fails on it ({msg})"
      | ["runs", cell, result] =>
        if flag "cell" cell && flag "result" result then some s!"runs, {cell} {result}" else none
      | _ => none
    if f80AtomicOps.contains op then what.map (s!"{op}: " ++ ·) else none
  | _ => none

/-! ## Whole images (`image.zig`, `expected/<zig>/<triple>-<mode>-image.txt`)

Each scalar float value that `image.zig` stores (`1.0`, `-2.0`) must have the size and alignment
of the encoding the generated code binds for it (`floatEncOf .little fmt (floatCap os v bits)`),
and its bytes must be that encoding's: a value byte equal, a padding byte (`.undef` in the model)
anything. The f80 vector is checked before and after the store. The other
aggregate images remain observations. -/

/-- The value of an `image` row: name, format, bits. -/
def imageValues (longDouble : FloatFmt) : List (String × FloatFmt × Nat) :=
  [("f80", .f80, 0x3fff8000000000000000), ("f80neg", .f80, 0xc0008000000000000000),
   ("f128", .f128, 0x3fff0000000000000000000000000000),
   ("c_longdouble", longDouble,
     if longDouble = .f64 then 0x3ff0000000000000 else 0x3fff0000000000000000000000000000)]

/-- The rows `image.zig` prints that are observations only. -/
def imageObservations : List String := ["f80array2", "f128x2"]

def imageMatches {α : Type} (enc : Enc α) (value : α)
    (size align : Nat) (bytes : List String) : Bool :=
  let model := (enc.encode value).toList
  enc.size == size && enc.align == align && model.length == bytes.length &&
    (model.zip bytes).all fun (b, s) => match b with
      | .undef => true
      | .int x => hexNat? s == some x.toNat
      | _ => false

/-- Read the same target rule as normalization. The second image replaces lane 1
with 0.5. Both lanes must match through the entire encoding, modulo padding. -/
def vectorImageCase (os : String) (v : Air2Lean.ZigVersion) (changed : Bool)
    (size align : Nat) (bytes : List String) : Bool :=
  let d : Air2Lean.Dialect :=
    { version := v, arch := "aarch64", os, backend := "stage2_llvm", buildMode := "ReleaseSafe" }
  let e := floatEncOf .little .f80 (d.floatAlignCap 80)
  let v : Vec F80 2 := ⟨#v[bitsF .f80 0x3fff8000000000000000, bitsF .f80 0xc0008000000000000000]⟩
  d.llvmF80ArrayLanes.any fun array =>
    let enc : Enc (Vec F80 2) := if array then @Vec.stridedEnc F80 e 2 e.align else inferInstance
    imageMatches enc (if changed then v.set 1 (bitsF .f80 0x3ffe8000000000000000) else v) size align bytes

/-- `Model.lean --image TRIPLE FILE`: the whole-image rows of `image.zig`. -/
def mainImage (triple path : String) : IO UInt32 := do
  let lines := ((← IO.FS.readFile path).splitOn "\n").filter (!·.isEmpty) |>.map
    (·.splitOn " " |>.filter (!·.isEmpty))
  let version := lines.findSome? fun l => match l with | ["meta", "zig", v] => some v | _ => none
  let some zig := version.bind Air2Lean.ZigVersion.ofString?
    | IO.eprintln s!"aarch64-abi: {path}: no `meta zig` line of a translator version"; return 1
  unless Air2Lean.Target.aarch64Probed.contains zig do
    IO.eprintln s!"aarch64-abi: {path}: Zig {version.getD ""} is not a probed version"; return 1
  let (os, longDouble) ← match triple with
    | "aarch64-linux-gnu" => pure ("linux", FloatFmt.f128)
    | "aarch64-macos-none" => pure ("macos", FloatFmt.f64)
    | _ => IO.eprintln s!"aarch64-abi: no profile {triple}"; return 2
  -- The file must be this profile's: its caps and `c_longdouble` are the triple's.
  unless lines.contains ["meta", "os", os] do
    IO.eprintln s!"aarch64-abi: {path}: no `meta os {os}` line (not a {triple} file)"; return 1
  let mut seen : List String := []
  let mut bad : List String := []
  for l in lines do
    match l with
    | "image" :: name :: size :: align :: bytes =>
      seen := seen ++ [name]
      match (imageValues longDouble).find? (·.1 == name), size.toNat?, align.toNat? with
      | some (_, fmt, bits), some s, some a =>
        let enc := floatEncOf .little fmt (floatCap os zig fmt.width)
        unless imageMatches enc (bitsF fmt bits) s a bytes do bad := bad ++ [s!"image {name}"]
      | none, some s, some a =>
        if name == "f80x2" || name == "f80x2[1]" then
          unless vectorImageCase os zig (name == "f80x2[1]") s a bytes do bad := bad ++ [s!"image {name}"]
        else if imageObservations.contains name then
          IO.println s!"observation (not a match) image {name} {size} {align}"
        else bad := bad ++ [s!"image {name}: unknown row"]
      | _, _, _ => bad := bad ++ [s!"image {name}: malformed"]
    | "struct" :: _ => IO.println s!"observation (not a match) {" ".intercalate l}"
    | _ => pure ()
  for name in (imageValues longDouble).map (·.1) ++ ["f80x2", "f80x2[1]"] ++ imageObservations do
    unless seen.count name == 1 do bad := bad ++ [s!"image {name}: {seen.count name} rows, expected 1"]
  for b in bad do IO.eprintln s!"aarch64-abi: {path}: {b}"
  unless bad.isEmpty do return 1
  IO.println s!"aarch64-abi: {path}: {(imageValues longDouble).length} scalar and 2 vector images match Zig {version.getD ""}"
  return 0

def main (args : List String) : IO UInt32 := do
  if let ["--image", triple, path] := args then return ← mainImage triple path
  let [triple, path] := args
    | IO.eprintln "usage: Model.lean [--image] aarch64-linux-gnu|aarch64-macos-none FILE"; return 2
  let some table := (match triple with
      | "aarch64-linux-gnu" => some linuxGnu | "aarch64-macos-none" => some macosNone | _ => none)
    | IO.eprintln s!"aarch64-abi: no kernel-checked table for {triple}"; return 2
  let lines := ((← IO.FS.readFile path).splitOn "\n").filter (!·.isEmpty) |>.map
    (·.splitOn " " |>.filter (!·.isEmpty))
  let version := lines.findSome? fun l => match l with | ["meta", "zig", v] => some v | _ => none
  let some version := version | IO.eprintln s!"aarch64-abi: {path}: no `meta zig` line"; return 1
  let some zig := Air2Lean.ZigVersion.ofString? version
    | IO.eprintln s!"aarch64-abi: {path}: Zig {version} is not a version of the translator"; return 1
  -- The kernel-checked tables cover the probed versions only (`linuxGnu_layouts`).
  unless Air2Lean.Target.aarch64Probed.contains zig do
    IO.eprintln s!"aarch64-abi: {path}: Zig {version} has no kernel-checked {triple} table"; return 1
  let ref := table zig
  let os := if triple == "aarch64-linux-gnu" then "linux" else "macos"
  -- The baseline CPU's rows, and each other CPU's.
  let cpuLines := lines.filterMap fun l => match l with | "cpu" :: cpu :: row => some (cpu, row) | _ => none
  let lines := lines.filter (·.head? != some "cpu")
  let some fullfp16 := feature lines "fullfp16"
    | IO.eprintln s!"aarch64-abi: {path}: no `feature fullfp16` line"; return 1
  let rule := f16Rule os zig fullfp16
  -- Every synchronization row the probe prints must be present (a missing row is not a pass).
  let required : List (String × Nat) := [("fma", 6), ("rmw", 110), ("order", 4), ("atomic_ext", 5),
    ("litmus", 3), ("limit", 1 + limitMessages.length), ("f80atomic", f80AtomicOps.length),
    -- Checked row by row against the OS rows by `Futex.lean`; here only that they are recorded.
    ("futex", if triple == "aarch64-linux-gnu" then 88 else 39),
    ("unfair", if triple == "aarch64-linux-gnu" then 0 else 14)]
  for (kind, n) in required do
    let count := (lines.filter (·.headD "" == kind)).length
    unless count == n do
      IO.eprintln s!"aarch64-abi: {path}: {count} `{kind}` rows, expected {n}"
      return 1
  let r ← match parseLayouts ref lines with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"aarch64-abi: {path}: {e}")
  unless r == ref do
    IO.eprintln s!"aarch64-abi: {path}: layout lines differ from the kernel-checked {triple} table:\n{repr r}"
    return 1
  let mut matched := 0
  let mut rejected : List String := []
  let mut diverged : List String := []
  let mut bad : List String := []
  for l in lines do
    let (key, ok) ← match l with
      | ["fop", ty, name, obs] =>
        let some fmt := fmtOf? ty | pure (s!"fop {ty} {name}", false)
        let some out := floatCase fmt name | pure (s!"fop {ty} {name}", false)
        pure (s!"fop {ty} {name}", out.allows obs)
      | ["fma", ty, a, b, c, r] => pure (s!"fma {ty} {a} {b} {c}", fmaCase rule ty a b c r)
      | ["atomic", name, _, _, pad, _, won, lost, added, swapped, loaded, _] =>
        let some bits := intBits? name | pure (s!"atomic {name} {pad}", false)
        pure (s!"atomic {name} {pad}", atomicCase bits won lost added swapped loaded)
      -- A malformed result line is a failure, not a skipped case.
      | ["rmw", ty, opName, cell, operand, returned, final] =>
        let key := s!"rmw {ty} {opName} {cell} {operand}"
        match intBits? ty, rmwOp? opName with
        | some bits, some op => pure (key, rmwCase bits (ty.startsWith "i") op cell operand returned final)
        | _, _ => pure (key, false)
      | "order" :: kind :: cells => pure (s!"order {kind}", orderCase kind cells)
      | "atomic_ext" :: rest => pure (s!"atomic_ext {rest.headD ""}", atomicExtRows.contains rest)
      | "litmus" :: rest => pure (s!"litmus {rest.headD ""}", litmusCase rest)
      | ["limit", "atomic_u256", _] => pure ("", true)
      | ["limit", name, msg] => pure (s!"limit {name}", limitMessages.lookup name == some msg)
      | "fop" :: rest | "fma" :: rest | "atomic" :: rest | "rmw" :: rest | "limit" :: rest =>
        pure (s!"malformed {" ".intercalate rest}", false)
      | _ => pure ("", true)
    if key.isEmpty then continue
    match (divergencesIn version).lookup key, ok with
    | none, true => matched := matched + 1
    | none, false =>
      if rejectedByTranslator l then rejected := rejected ++ [key]
      else bad := bad ++ [s!"{key}: the recorded result is not allowed by the model"]
    | some why, false => diverged := diverged ++ [s!"{key}: {why}"]
    | some _, true => bad := bad ++ [s!"{key}: declared divergence now matches (stale)"]
  let keys := lines.filterMap fun l => match l with
    | ["fop", ty, name, _] => some s!"fop {ty} {name}"
    | ["rmw", ty, op, cell, operand, _, _] => some s!"rmw {ty} {op} {cell} {operand}"
    | "atomic" :: name :: _ :: _ :: pad :: _ => some s!"atomic {name} {pad}"
    | _ => none
  for (key, _) in divergencesIn version do
    unless keys.contains key do bad := bad ++ [s!"{key}: declared divergence is not in the file"]
  let f80Rows := lines.filter (·.headD "" == "f80atomic")
  let mut floatAtomics : List String := []
  for l in f80Rows do
    match f80AtomicRow? l with
    | some d => floatAtomics := floatAtomics ++ [d]
    | none => bad := bad ++ [s!"malformed {" ".intercalate l}"]
  -- With the row count, every op present means each one exactly once.
  for op in f80AtomicOps do
    unless f80Rows.any (·[1]? == some op) do bad := bad ++ [s!"f80atomic {op}: not in the file"]
  -- The other CPUs: exactly the profile's, each with only the rows the model states.
  let mut cpuFmas := 0
  unless (cpuLines.map (·.1)).eraseDups == cpus triple do
    bad := bad ++ [s!"`cpu` rows of {(cpuLines.map (·.1)).eraseDups}, expected {cpus triple}"]
  for cpu in cpus triple do
    match cpuRows os zig fullfp16 cpu lines (cpuLines.filterMap fun (c, row) => if c == cpu then some row else none) with
    | .ok (n, rows) => cpuFmas := cpuFmas + n; rejected := rejected ++ rows
    | .error e => bad := bad ++ [e]
  for d in diverged do IO.println s!"divergence (not a match) {d}"
  for k in rejected do
    IO.println s!"rejected by the translator (PADDED_ATOMIC, not a match) {k}: a padded-width \
      cmpxchg or .Max/.Min"
  for d in floatAtomics do
    IO.println s!"rejected by the translator (float atomic, not a match) f80atomic {d}"
  for b in bad do IO.eprintln s!"aarch64-abi: {b}"
  unless bad.isEmpty do return 1
  IO.println s!"aarch64-abi: {triple} (Zig {version}): {r.ints.length + r.floats.length + r.vectors.length + r.atomics.length} \
    layout rows equal the kernel-checked table; {matched} float, atomic and synchronization results allowed by the model; \
    {diverged.length} declared divergences, {rejected.length} padded-width results and \
    {floatAtomics.length} f80 atomic ops the translator rejects (none counted as matches); \
    {cpuFmas} @mulAdd results at {(cpus triple).length} other CPUs, whose other rows are the baseline's"
  return 0

end T04

/-- Replay every profile's layout and image files in one elaboration. -/
def main (args : List String) : IO UInt32 := do
  if let ["--matrix", root] := args then
    for version in Air2Lean.Target.aarch64Probed do
      for triple in ["aarch64-linux-gnu", "aarch64-macos-none"] do
        let stem := s!"{root}/{version}/{triple}-ReleaseSafe"
        let result ← T04.main [triple, stem ++ ".txt"]
        if result != 0 then return result
        let imageResult ← T04.mainImage triple (stem ++ "-image.txt")
        if imageResult != 0 then return imageResult
    return 0
  T04.main args
