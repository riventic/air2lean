import Air2Lean.Air.Dialect

/-!
# Which float operations have one native route

A compiler_rt helper whose result is not the IEEE one makes a float operation depend on how the
build computes it: LLVM folds known operands exactly and rewrites an operation to another helper,
also in Debug. The model then has a value only where every route agrees (`Zig.Float.agree`,
`ZigLean/Float/Routes.lean`, `docs/floats.md` §Routes).

`HelperRow.all` records the operations that a build always computes by the helper alone, because
Zig emits the call itself. The table fails closed: an operation, format, target, version or backend
without a row may differ. A row needs positive evidence, the helper call in the generated code of
all four build modes and every operand pattern of `tests/roadmap/float-routes`, whose record
`Routes.lean` compares with the table in both directions.
-/

namespace Air2Lean

/-- A float operation with a compiler_rt helper on `f80` or `f128`; `conv16` is `@floatCast` to
`f16`. `mulAdd` has one at every width. -/
inductive HelperOp where
  | mul | div | mulAdd | rem | sqrt | floor | ceil | trunc | conv16
  deriving DecidableEq, Repr, Inhabited

def HelperOp.all : List HelperOp :=
  [.mul, .div, .mulAdd, .rem, .sqrt, .floor, .ceil, .trunc, .conv16]

/-- What a row rests on, beside the generated code that every row has. -/
inductive HelperEvidence where
  /-- The floatops differential test compares native results of the target with the model. -/
  | native
  /-- The generated code alone: no native run compares these results. -/
  | assembly
  deriving DecidableEq, Repr

/-- `ops` on floats of `bits` bits call the helper in every build of the targets and versions. -/
structure HelperRow where
  backend : Backend := .llvm
  targets : List (String × String)
  versions : List ZigVersion := ZigVersion.all
  bits : List Nat
  ops : List HelperOp := HelperOp.all
  source : HelperEvidence
  deriving Repr

/-- The recorded rows. Zig emits an LLVM instruction or intrinsic only for a format that it takes
the target to support: `f80` on x86, `f128` where it is `long double` (from 0.17 also on others).
Elsewhere it emits the call, which LLVM neither folds nor rewrites. -/
def HelperRow.all : List HelperRow :=
  let linux (arch : String) := (arch, "linux")
  let wasm := [("wasm32", "wasi"), ("wasm32", "freestanding")]
  let before016 : List ZigVersion := [.v0_14_1, .v0_15_2]
  let before017 : List ZigVersion := [.v0_14_1, .v0_15_2, .v0_16_0]
  [-- `f80` off x86.
   { targets := [("aarch64", "macos")], bits := [80, 128], source := .native },
   { targets := [linux "aarch64", linux "s390x", linux "mips64"] ++ wasm, bits := [80],
     source := .assembly },
   -- `f128`.
   { targets := [linux "x86_64"], versions := before017, bits := [128], source := .native },
   { targets := [linux "x86_64"], versions := [.v0_17_1], bits := [128],
     ops := [.mulAdd, .rem, .sqrt, .floor, .ceil, .trunc], source := .native },
   { targets := [linux "aarch64"] ++ wasm, bits := [128], ops := [.sqrt], source := .assembly },
   { targets := [linux "mips64"], versions := before017, bits := [128], source := .assembly },
   { targets := [linux "mips64"], versions := [.v0_17_1], bits := [128], ops := [.sqrt, .conv16],
     source := .assembly },
   { targets := [linux "s390x"], versions := before016, bits := [128], ops := [.conv16],
     source := .assembly },
   { targets := wasm, versions := before017, bits := [128], ops := [.conv16], source := .assembly },
   -- `f16` `@mulAdd` by `__fmah`.
   { targets := [linux "s390x"], versions := before016, bits := [16], ops := [.mulAdd],
     source := .assembly },
   { targets := [linux "mips64"], versions := [.v0_14_1, .v0_17_1], bits := [16], ops := [.mulAdd],
     source := .assembly },
   { targets := wasm, versions := before017, bits := [16], ops := [.mulAdd], source := .assembly },
   -- The self-hosted x86_64 backend emits every call itself; `f80` `*`, `/` and `@sqrt` are x87.
   { backend := .x86_64, targets := [linux "x86_64"], bits := [16, 32, 64], ops := [.mulAdd],
     source := .assembly },
   { backend := .x86_64, targets := [linux "x86_64"], bits := [80],
     ops := [.mulAdd, .rem, .floor, .ceil, .trunc, .conv16], source := .assembly },
   { backend := .x86_64, targets := [linux "x86_64"], bits := [128], source := .assembly }]

namespace Dialect

/-- Every build of the profile computes `op` on a `bits`-bit float by the compiler_rt helper alone.
`false`, "may differ", without a row: also for a legacy profile and an unrecorded backend. -/
def helperOnly (d : Dialect) (op : HelperOp) (bits : Nat) : Bool :=
  HelperRow.all.any fun r => r.backend == d.backendKind && r.targets.contains (d.arch, d.os) &&
    r.versions.contains d.version && r.bits.contains bits && r.ops.contains op

/-- The model must state several routes of `op` on a `bits`-bit float: the build may compute it
without the helper, and the function that the model has for the helper is not the IEEE one. That is
so in `compiler-rt` mode for the operations below, in either mode for the `@sqrt` before 0.16.0 that
goes through `f64`. `@mulAdd` has its own list (`mulAddRoutes?`). `Zig.Float.truncRt017Chk` already
has no value where the routes of an `f80` `@trunc` differ. `tests/roadmap/float-routes/Routes.lean`
checks the operations left out against the library. -/
def severalRoutes (d : Dialect) (op : HelperOp) (bits : Nat) : Bool :=
  let rt := d.floatSemantics == .compilerRt
  let legacy := d.version.compilerRt == .legacy
  let softF80 := d.floatRules == .aarch64
  !d.helperOnly op bits && match op, bits with
    | .mul, 128 | .div, 128 | .rem, 80 | .conv16, 80 | .conv16, 128 => rt
    | .div, 80 => rt && softF80
    | .floor, 80 | .ceil, 80 => rt && legacy
    | .sqrt, 128 => legacy
    | .sqrt, 80 => legacy && softF80
    | _, _ => false

end Dialect

/-- One way to compute a `@mulAdd`, as a `Zig.Float` function. `rt`: by compiler_rt's routine
of the version, else exactly rounded in the format it computes in. -/
inductive MulAddRoute where
  /-- `fmaChk`, `fmaRtChk`, `fmaRt017Chk`: an `f16` through `f32`, an `f80` through `f128`. -/
  | direct (rt : Bool)
  /-- An `f16` through the `f64` multiply-add (`Zig.Float.viaF64`). -/
  | viaF64 (rt : Bool)
  /-- An `f16` through an `f64` multiplication and an `f64` addition. -/
  | viaF64MulAdd
  deriving DecidableEq, Repr

/-- The routes of a `bits`-bit `@mulAdd` beside the exact single rounding, which
`Zig.Float.fmaRoutes` adds; `none` where every route is one function: an instruction of the format,
the helper alone, and in `ieee` mode `f32`, `f64` and `f128`, whose model is the exact rounding. An
`f16` widened for a routine is also listed with the widened operation done exactly: LLVM can fold
that operation after the widening. -/
def Dialect.mulAddRoutes? (d : Dialect) (bits : Nat) : Option (MulAddRoute × List MulAddRoute) :=
  let rt := d.floatSemantics == .compilerRt
  let aarch64 := d.floatRules == .aarch64
  let only := d.helperOnly .mulAdd bits
  match bits with
  | 16 => match d.f16MulAdd with
    | .fused => none
    | .viaF32 =>
      if only then none
      else some (if rt && !aarch64 then (.direct true, [.direct false]) else (.direct false, []))
    | .viaF64 libcall =>
      some (if rt && libcall then (.viaF64 true, [.viaF64 false]) else (.viaF64 false, []))
    | .viaF64MulAdd => some (.viaF64MulAdd, [])
    | .viaF32OrF64 => some (.direct false, [.viaF64 false])
  | 32 | 64 => if only || aarch64 || !rt then none else some (.direct true, [])
  | 80 => if only then none else some (.direct rt, [])
  | _ => if only || !rt then none else some (.direct true, [])

end Air2Lean
