/-!
# Dialect: the version and target facts of one translation

The translator's single registry of Zig versions (`ZigVersion`) and qualified targets
(`Target`), and the `Dialect` record that `Dialect.ofProfile` (`Air2Lean/Air/Profile.lean`)
derives from a validated `BuildProfile`: the Zig version, target, pointer width, byte order,
error width, backend and build mode of a program. `Normalize`, `Check`, `Emit` and the profile
validation ask the dialect (or one of the per-version facts below) instead of comparing version
strings or target names. `scripts/version-literals.py` rejects a Zig version literal anywhere else
in `Air2Lean/`, and checks this registry against `compatibility.json`.

To add a Zig version: add a constructor, its spelling in `ZigVersion.toString` and its place in
`ZigVersion.all`; every fact below is an exhaustive match, so Lean then lists each decision the
new version needs (`PLAN.md` §Zig version support).
-/

namespace Air2Lean

/-- A Zig compiler whose AIR the translator reads. -/
inductive ZigVersion where
  | v0_14_1 | v0_15_2 | v0_16_0 | v0_17_1
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace ZigVersion

/-- Every supported version, newest first (the order of `--help` and diagnostics). -/
def all : List ZigVersion := [.v0_17_1, .v0_16_0, .v0_15_2, .v0_14_1]

/-- The version as the exporter writes `zig_version`. -/
def toString : ZigVersion → String
  | v0_14_1 => "0.14.1"
  | v0_15_2 => "0.15.2"
  | v0_16_0 => "0.16.0"
  | v0_17_1 => "0.17.1"

instance : ToString ZigVersion := ⟨ZigVersion.toString⟩

/-- The default version, the one the scripts and the CLI help name: `compatibility.json`'s
`zig.default` (`scripts/version-literals.py` fails when they differ). -/
def defaultVersion : ZigVersion := .v0_17_1

/-- `all` as the CLI help lists it, the default marked: `0.17.1 (default), 0.16.0 and 0.15.2`. -/
def helpList : String :=
  let names := all.map fun v => if v == defaultVersion then s!"{v} (default)" else v.toString
  match names.reverse with
  | [] => ""
  | [only] => only
  | last :: before => ", ".intercalate before.reverse ++ " and " ++ last

/-- The supported version spelled `s`, if any. -/
def ofString? (s : String) : Option ZigVersion := all.find? (·.toString == s)

/-- The error for a `zig_version` outside `all`. -/
def unsupported (s : String) : String :=
  s!"unsupported zig_version '{s}' (supported: {", ".intercalate (all.map toString)})"

/-- `@bitCast` semantics (`docs/bitcast-semantics.md`, `Air2Lean/BitCast.lean`). -/
inductive BitCast where
  /-- Up to 0.16.0: a reinterpretation of the in-memory representation. -/
  | memory
  /-- From 0.17.0: the logical bit order (arrays and vectors element 0 lowest, no padding). -/
  | logical
  deriving DecidableEq, Repr, Inhabited

def bitCast : ZigVersion → BitCast
  | v0_14_1 | v0_15_2 | v0_16_0 => .memory
  | v0_17_1 => .logical

/-- A store of an integer with padding bits (`u10`, `i24`, an `enum(u24)` tag) writes the whole
ABI integer, zero- or sign-extended, and a load is poison unless the padding is that extension
(`Zig.intEncExt`, `docs/architecture-audit/enc-exactness.md`). Before 0.17.0 a store leaves the
padding unspecified and a load ignores it (`Zig.intEncOf`). -/
def intPaddingExtended : ZigVersion → Bool
  | v0_14_1 | v0_15_2 | v0_16_0 => false
  | v0_17_1 => true

/-- How Zig lays out an `f80` where `long double` is not `f80` (every qualified target but
x86_64): the byte widths of the integer words it stores its 80 bits in, lowest word first
(`Zig.floatEncOf`'s `words`). Up to 0.16 one `u80` (`[]`); from 0.17 the 64-bit mantissa, then the
16-bit sign and exponent, each at the target's byte order (`[8, 2]`; native:
`tests/roadmap/big-endian/f80.zig`). At little endian both are the same bytes. -/
def f80Words : ZigVersion → List Nat
  | v0_14_1 | v0_15_2 | v0_16_0 => []
  | v0_17_1 => [8, 2]

/-- The compiler_rt float routines whose results differ by version (`docs/floats.md`
§Per-version differences; `--float-semantics compiler-rt`). -/
inductive CompilerRt where
  /-- Before 0.16.0: the `f128` square root rounds through `f64`, a subnormal `f128` quotient
  flushes to zero, and the `f80` floor/ceil extension is the legacy one. -/
  | legacy
  /-- 0.16.0: the correctly rounded square root and the 0.16.0 quotient (`Float.divRt016`). -/
  | v016
  /-- 0.17.1: as 0.16.0, `f80` `@trunc` keeps a pseudo-denormal (`Float.truncRt017Chk`), and
  `@mulAdd`'s `fma.zig` has 0.17.1's fixes (`Float.fmaRt017Chk`). -/
  | v017
  deriving DecidableEq, Repr, Inhabited

def compilerRt : ZigVersion → CompilerRt
  | v0_14_1 | v0_15_2 => .legacy
  | v0_16_0 => .v016
  | v0_17_1 => .v017

/-- LLVM widens an `f16` `@mulAdd` that has no `f16` instruction to an `f64` `fma` and rounds
that to `f16` (0.17.1); the LLVM of the earlier versions widens it to `f32` (`docs/floats.md`
§Targets, `F16MulAdd`). -/
def f16MulAddThroughF64 : ZigVersion → Bool
  | v0_14_1 | v0_15_2 | v0_16_0 => false
  | v0_17_1 => true

/-- The AIR tag spelling (`Air2Lean/Air/Canon.lean`'s `versionTags`): 0.17.0 renamed and split
tags, which are read back in the 0.16.0 spelling. -/
inductive AirTags where
  | base
  | v017
  deriving DecidableEq, Repr, Inhabited

def airTags : ZigVersion → AirTags
  | v0_14_1 | v0_15_2 | v0_16_0 => .base
  | v0_17_1 => .v017

/-- The type `i0` exists (0.17.0 removed it; one in a 0.17.1 file is a malformed export). -/
def hasI0 : ZigVersion → Bool
  | v0_14_1 | v0_15_2 | v0_16_0 => true
  | v0_17_1 => false

/-- A generic function instance is named `<name>__func_<n>` (0.17.1) instead of
`<name>__anon_<n>` (`Air2Lean/Air/Anon.lean`'s `funcInstances017`). -/
def funcInstanceNames : ZigVersion → Bool
  | v0_14_1 | v0_15_2 | v0_16_0 => false
  | v0_17_1 => true

/-- The exporter's `build_mode` tags that name `std.builtin.OptimizeMode` differently: 0.17.0
renamed it `std.lang.Optimize` with the tags `debug`, `safe`, `fast`, `small`. Each pair is
(this version's tag, the 0.16.0 spelling). -/
def buildModeRenames : ZigVersion → List (String × String)
  | v0_14_1 | v0_15_2 | v0_16_0 => []
  | v0_17_1 => [("debug", "Debug"), ("safe", "ReleaseSafe"), ("fast", "ReleaseFast"), ("small", "ReleaseSmall")]

/-- Before the packed PROT type, std.posix.mmap took the raw protection bits. -/
def mmapProtIsU32 : ZigVersion → Bool
  | v0_14_1 | v0_15_2 => true
  | v0_16_0 | v0_17_1 => false

/-- Sema checks a `@bitCast` operand's outer type only, so an array of `auto` structs, tagged
unions or non-pointer optionals is a memory reinterpretation (`reprBitSize`); 0.16.0 checks the
items too. -/
def bitCastAutoItems : ZigVersion → Bool
  | v0_14_1 | v0_15_2 => true
  | v0_16_0 | v0_17_1 => false

/-- `codegen.zig`'s `generateSymbol`, which the self-hosted backends share, misplaces the fields of a
constant tuple with a comptime field: up to 0.15.2 it pads a field up to the unaligned offset of a
comptime field after it, not to the next runtime field
(`docs/upstream/stage2-comptime-tuple-constant.md`). -/
def misplacesComptimeTuple : ZigVersion → Bool
  | v0_14_1 | v0_15_2 => true
  | v0_16_0 | v0_17_1 => false

/-- Comptime lane pointers into bit-packed vectors have native evidence
(`tests/roadmap/vector-layouts`: `probe.zig` and `lanes.zig` with the stock compiler of each
version), so `normalize` models them as bit-pointers; so do those into element-stride vectors of
the self-hosted x86_64 backend (`strided_lanes.zig`, `Dialect.laneStridePtrs`). A new version
starts without it. -/
def lanePtrEvidence : ZigVersion → Bool
  | v0_14_1 | v0_15_2 | v0_16_0 | v0_17_1 => true

/-- The self-hosted x86_64 backend aligns a `bool` vector of more than 128 lanes to 32 bytes
with AVX2 (Zig 0.14.1's `Type.abiAlignment`); later versions need only AVX
(`tests/roadmap/vector-layouts/probe_strided.zig` at `sandybridge`, which has AVX but not AVX2). -/
def x86BoolVecAvx2 : ZigVersion → Bool
  | v0_14_1 => true
  | v0_15_2 | v0_16_0 | v0_17_1 => false

/-- The self-hosted x86_64 backend compiles a runtime-index lane store (`vector_store_elem`) into
an element-stride vector, at lane `i`'s cell (`tests/roadmap/vector-layouts/strided_runtime.zig`).
0.14.1's backend stops at it ("TODO implement vector_store_elem"), so no binary has one, and
0.16.0 and later reject a runtime vector index in Sema. A new version starts without it. -/
def stridedStoreElem : ZigVersion → Bool
  | v0_15_2 => true
  | v0_14_1 | v0_16_0 | v0_17_1 => false

/-- The versions with `lanePtrEvidence`, newest first. -/
def lanePtrVersions : List ZigVersion := all.filter (·.lanePtrEvidence)

/-- `@errorName` indexes the name table with the sign-extended error code, so a code with the
error integer's top bit set reads out of bounds (`tests/roadmap/error-width`,
`docs/upstream/zig-0.14.1-error-name-sign-extension.md`); fixed from 0.15.2. -/
def errorNameSignExtends : ZigVersion → Bool
  | v0_14_1 => true
  | v0_15_2 | v0_16_0 | v0_17_1 => false

/-- `Thread.spawn`'s `SpawnConfig` layout was audited for the fallible spawn policy
(`docs/spawn-failure.md`). -/
def spawnConfigAudited : ZigVersion → Bool
  | v0_14_1 | v0_15_2 | v0_16_0 | v0_17_1 => true

/-- `Io.Group` exists, and its caller fallback is audited for the fallible spawn policy. -/
def ioGroup : ZigVersion → Bool
  | v0_14_1 | v0_15_2 => false
  | v0_16_0 | v0_17_1 => true

end ZigVersion

/-- A byte order. -/
inductive Endian where
  | little | big
  deriving DecidableEq, Repr, Inhabited

/-- The spelling of `profile.endian` (`std.builtin.Endian`'s tag). -/
def Endian.toString : Endian → String
  | .little => "little"
  | .big => "big"

instance : ToString Endian := ⟨Endian.toString⟩

def Endian.ofString? : String → Option Endian
  | "little" => some .little
  | "big" => some .big
  | _ => none

/-- How a target lowers the float ops whose lowering differs between targets (`docs/floats.md`
§Targets). An `f16` `@mulAdd` also depends on the Zig version and on the CPU (`F16MulAdd`). -/
inductive FloatRules where
  /-- The reference (x86_64-linux): `f80` on the x87 and `@mulAdd` through compiler_rt (no FMA
  instruction). The targets without rules of their own (s390x, mips64, wasm32) keep it, but for
  `f80` arithmetic, which they compute in soft float (`F80Lowering.unmodelled`: rejected). -/
  | reference
  /-- aarch64 (premise MTH-04): soft-float `f80` (`Zig.Float.softF80Chk`; `__divxf3`; before
  0.16.0, `@sqrt` through `f64`) and the fused `fmadd` for `@mulAdd` on `f32`/`f64`. They need
  the float instructions (`fp_armv8`, `Target.requiredFeatures`). -/
  | aarch64
  deriving DecidableEq, Repr, Inhabited

/-- How the backend computes an `f16` `@mulAdd` (`Dialect.f16MulAdd`, `docs/floats.md` §Targets;
native rows: `tests/roadmap/aarch64-abi`, `docs/aarch64-abi.md` §`@mulAdd`). -/
inductive F16MulAdd where
  /-- The `f16` `fmadd` instruction (aarch64 with `fullfp16`): one rounding to `f16`. -/
  | fused
  /-- An `f32` multiply-add of the extended operands, rounded to `f16`: LLVM's widening up to
  0.16.0, and compiler_rt's `__fmah`. -/
  | viaF32
  /-- An `f64` multiply-add of the extended operands, rounded to `f16`: LLVM's widening from
  0.17.1. `libcall`: the `f64` multiply-add is the `fma` routine (compiler_rt's in `compiler-rt`
  mode), not an instruction. -/
  | viaF64 (libcall : Bool)
  /-- As `viaF64`, with an `f64` multiplication (exact: 11 + 11 bits) and an `f64` addition in
  place of the multiply-add (wasm32, which has no such instruction). -/
  | viaF64MulAdd
  /-- `viaF32` in one function and `viaF64` in another, which the profile does not tell
  (`Dialect.f16MulAddPerFunction`): no value where they differ (`Dialect.mulAddRoutes?`). -/
  | viaF32OrF64
  deriving DecidableEq, Repr, Inhabited

/-- How the backend computes a float `@mod` (`Dialect.floatModLowering?`, `docs/floats.md`
§Semantics, `docs/build-modes.md` §stage2_x86_64). -/
inductive FloatModLowering where
  /-- The LLVM backend: `a < 0 ? @rem(@rem(a, b) + b, b) : @rem(a, b)` (`Zig.Float.mod`). -/
  | select
  /-- The self-hosted x86_64 backend at every version: `r = @rem(a, b)`, plus `b` once when `r`
  is not zero and its sign bit differs from `b`'s (`Zig.Float.modAddOnce`). -/
  | addOnce
  deriving DecidableEq, Repr, Inhabited

/-- The `Zig.Float` function of the lowering (`<name>Chk`, `<name>RtChk`). -/
def FloatModLowering.fnName : FloatModLowering → String
  | .select => "mod"
  | .addOnce => "modAddOnce"

/-- How a target computes `f80` arithmetic: every `f80` op other than `@bitCast`, `-x`, `@abs`
and the exact widening of a narrower float (`Dialect.f80Arith`, `checkF80Arith`;
docs/architecture-audit/2026-12-17-f80-arithmetic-unmodelled-targets.md). -/
inductive F80Lowering where
  /-- compiler_rt soft float that no float rule states (s390x, mips64, wasm32, the default of a
  new row): it reads an unnormal as a number where the x87 reads a NaN, and `__divxf3` is not
  correctly rounded. `f80` arithmetic is rejected. -/
  | unmodelled
  /-- The x87 (`FloatRules.reference`). It needs the CPU feature `x87` and no `soft_float`:
  otherwise LLVM calls compiler_rt (`__ltxf2`, `__divxf3`) as on an `unmodelled` target. -/
  | x87
  /-- aarch64's compiler_rt soft float (`FloatRules.aarch64`, premise MTH-04). -/
  | softFloat
  deriving DecidableEq, Repr, Inhabited

/-- A Linux architecture's errno numbering (`Zig.Os.Linux.Errnos`): MIPS has its own table, the
other architectures the generic one. -/
inductive LinuxErrnos where
  | generic
  | mips
  deriving DecidableEq, Repr, Inhabited

/-- A target that the memory model admits: the architecture and OS components of the Zig
triple, with the ABI facts that the model takes for it (`docs/profiles.md`). Integer and float
sizes and alignments are the reference model's (`Zig.intSize`/`Zig.intAlign`; `f80` and `f128`
are 16/16) under the target's alignment caps (`intAlign8`, `longDoubleAlign`, `floatAlign8`,
`vecAlign8`; `Dialect.intAlignCap`, `floatAlignCap`, `vecAlignCap`); the exporter writes `c_longdouble` as the float of `longDoubleBits` bits. -/
structure Target where
  arch : String
  os : String
  pointerBits : Nat
  endian : Endian
  /-- `c_longdouble` (Zig's `cTypeBitSize(.longdouble)`). -/
  longDoubleBits : Nat
  /-- The Linux errno numbering (`std.os.linux.E`), which the OS futex rows' results use
  (`Zig.Os.Linux.Errnos`): mips64 has its own. -/
  linuxErrnos : LinuxErrnos := .generic
  /-- Linux's `access_ok` rejects a user pointer with bits 63 and 55 set, so the OS futex rows
  return `-EFAULT` for it (`Zig.Os.Linux.Abi.kernelHigh`): not on s390x, whose user and kernel
  address spaces are separate. -/
  linuxKernelHigh : Bool := true
  /-- The Zig versions at which an integer (and a packed type's backing integer) aligns to at
  most 8 bytes, not 16 (Zig's `cMaxIntAlignment`): s390x at every version, mips64 at 0.14.1
  (later versions give it 16). The native layouts: `tests/roadmap/big-endian/wide_align.zig`. -/
  intAlign8 : List ZigVersion := []
  /-- C's `long double` alignment, which Zig gives `f128` when `long double` is `f128`
  (`longDoubleBits = 128`): 8 on s390x. -/
  longDoubleAlign : Nat := 16
  /-- The Zig versions at which a float of each width aligns to 8 bytes, not 16. aarch64 from
  Zig 0.17 (LLVM 22's data layout): `f80`, and `f128` where it is not `c_longdouble`
  (aarch64-macos); the native rows: `float f80`/`float f128` of
  `tests/roadmap/aarch64-abi/expected/<version>/`. `f80` where `long double` is not `f80`: Zig
  lays it out as a `u80` up to 0.16 (the integer alignment, `intAlign8`) and as a 64-bit and a
  16-bit word from 0.17 (`ZigVersion.f80Words`, aligned as a `u64`): s390x at every version,
  mips64 at 0.14.1 and 0.17.1 (`tests/roadmap/big-endian/f80.zig`). Unprobed targets keep 16; the
  alignment comparison rejects a float in memory there if the compiler disagrees. -/
  floatAlign8 : List (Nat × List ZigVersion) := []
  /-- The Zig versions at which a vector aligns to at most 8 bytes, not its size: s390x from 0.17
  (whatever the CPU: `-mcpu=arch8` too). -/
  vecAlign8 : List ZigVersion := []
  floatRules : FloatRules := .reference
  /-- How the target computes `f80` arithmetic; a row states it, or it is rejected. -/
  f80 : F80Lowering := .unmodelled
  /-- An `f16` `@mulAdd` from Zig 0.17.1 (`ZigVersion.f16MulAddThroughF64`) on a CPU without an
  `f16` multiply-add: LLVM's `f64` `fma`, a routine on x86_64 and an instruction on aarch64
  (`fmadd`) and s390x (`wfmadb`); wasm32 multiplies and adds in `f64`, and mips64 calls `__fmah`. -/
  f16MulAdd017 : F16MulAdd := .viaF64 (libcall := true)
  /-- The CPU features that the row's rules need: a profile without one is rejected
  (`BuildProfile.collect`). aarch64: `fp_armv8`, the float instructions of `FloatRules.aarch64`
  (without them every float op is a compiler_rt call, which those rules do not state). -/
  requiredFeatures : List String := []
  /-- The widest atomic integer in bits (Zig's `max_atomic_bits` at the baseline CPU: x86_64
  has no `cx16`). The checker rejects a wider one. -/
  atomicBits : Nat
  /-- The Zig versions whose AIR is accepted for this target. aarch64: those with a native probe
  record (`tests/roadmap/aarch64-abi/expected/<version>/`, `docs/aarch64-abi.md`), listed so that
  a new version needs its own record. -/
  versions : List ZigVersion := ZigVersion.all
  /-- The accepted ABI components of the triple; empty: any. -/
  abis : List String := []
  /-- A native run of the vector-layouts probe (`tests/roadmap/vector-layouts/probe.zig`: lane
  images, and loads/stores through comptime lane pointers) is checked against the model on this
  target: x86_64-linux in the test job, aarch64-macos (L09's record), aarch64-linux (the `load`
  and `pad` rows of the T04 files) and wasm32 (under Node's WASI, every version:
  `tests/roadmap/vector-layouts/README.md`); s390x-linux and mips64-linux:
  `tests/roadmap/big-endian`'s `vector_lanes.zig` (lane images, lane loads and stores, at every
  version under qemu). `Dialect.lanePtrBitPtrs` needs it. -/
  lanePtrProbe : Bool := false
  /-- The Zig versions at which the C backend's vector layout (`Dialect.arrayVectorLanes`, the
  array `[n]T`) has a native probe record on this target: `probe_strided.zig` compiled with
  `-ofmt=c` and run in Debug and ReleaseSafe (`tests/roadmap/vector-layouts`,
  `stage2-c-x86_64-linux.txt`). Listed, so that a new version or target needs its own record. -/
  arrayVecVersions : List ZigVersion := []
  /-- LLVM profiles measured with array-stride f80 vectors and lane stores
  (`tests/roadmap/vector-layouts/f80_image.zig`). -/
  f80ArrayVersions : List ZigVersion := []
  deriving Repr, BEq

/-- The Zig versions with T04 probe records for both aarch64 profiles. -/
def Target.aarch64Probed : List ZigVersion := [.v0_17_1, .v0_16_0, .v0_15_2, .v0_14_1]

/-- Versions with native stage2_x86_64 Linux baseline records. A new
version requires its own records before its AIR can qualify. -/
def Target.x86Stage2Recorded : List ZigVersion := [.v0_15_2, .v0_16_0, .v0_17_1]

/-- The qualified targets: 64-bit little endian (`ZigLean/Mem`), 64-bit big endian (s390x,
mips64; `ZigLean/Endian.lean`) and 32-bit little endian (`ZigLean/Mem/Width.lean`). wasm32
admits integer atomics up to its 32-bit `atomicBits` and rejects pointer atomics (`Check.lean`).
The two aarch64 targets are qualified separately (`docs/aarch64-abi.md`). -/
def Target.qualified : List Target := [
  { arch := "x86_64", os := "linux", pointerBits := 64, endian := .little, longDoubleBits := 80,
    -- Without SSE/SSE2 the x87 can round f32/f64 arithmetic twice.
    f80 := .x87, requiredFeatures := ["sse", "sse2"], atomicBits := 64, lanePtrProbe := true,
    arrayVecVersions := [.v0_17_1, .v0_16_0, .v0_15_2, .v0_14_1] },
  { arch := "aarch64", os := "macos", pointerBits := 64, endian := .little, longDoubleBits := 64,
    floatRules := .aarch64, f80 := .softFloat, f16MulAdd017 := .viaF64 (libcall := false),
    requiredFeatures := ["fp_armv8"], atomicBits := 128, versions := Target.aarch64Probed,
    floatAlign8 := [(80, [.v0_17_1]), (128, [.v0_17_1])], lanePtrProbe := true,
    f80ArrayVersions := [.v0_17_1] },
  { arch := "aarch64", os := "linux", pointerBits := 64, endian := .little, longDoubleBits := 128,
    floatRules := .aarch64, f80 := .softFloat, f16MulAdd017 := .viaF64 (libcall := false),
    requiredFeatures := ["fp_armv8"], atomicBits := 128, floatAlign8 := [(80, [.v0_17_1])],
    versions := Target.aarch64Probed, abis := ["gnu"], lanePtrProbe := true,
    f80ArrayVersions := [.v0_17_1] },
  { arch := "s390x", os := "linux", pointerBits := 64, endian := .big, longDoubleBits := 128,
    linuxKernelHigh := false, intAlign8 := ZigVersion.all, longDoubleAlign := 8,
    floatAlign8 := [(80, ZigVersion.all)], vecAlign8 := [.v0_17_1],
    f16MulAdd017 := .viaF64 (libcall := false), atomicBits := 64, lanePtrProbe := true },
  -- MIPS64 n64 (`mips64-linux-muslabi64`, `mips64r2` baseline): `long double` is `f128` and
  -- `@mulAdd` goes through compiler_rt as on the reference (no fused multiply-add at r2).
  { arch := "mips64", os := "linux", pointerBits := 64, endian := .big, longDoubleBits := 128,
    linuxErrnos := .mips, intAlign8 := [.v0_14_1], floatAlign8 := [(80, [.v0_14_1, .v0_17_1])],
    f16MulAdd017 := .viaF32, atomicBits := 64, lanePtrProbe := true },
  -- `lanePtrProbe`: the probe runs under Node's WASI; LLVM lays out wasm32-freestanding the same
  -- (one data layout for both OSes).
  { arch := "wasm32", os := "freestanding", pointerBits := 32, endian := .little,
    longDoubleBits := 128, f16MulAdd017 := .viaF64MulAdd, atomicBits := 32, lanePtrProbe := true },
  { arch := "wasm32", os := "wasi", pointerBits := 32, endian := .little, longDoubleBits := 128,
    f16MulAdd017 := .viaF64MulAdd, atomicBits := 32, lanePtrProbe := true }]

-- A row's `f80` lowering is the one its float rules state: soft float exactly under the aarch64
-- rules, the x87 only under the reference rules.
#guard Target.qualified.all fun t =>
  (t.f80 == .softFloat) == (t.floatRules == .aarch64) && (t.f80 != .x87 || t.floatRules == .reference)

/-- The qualified target of an architecture and OS name, if any. -/
def Target.find? (arch os : String) : Option Target :=
  Target.qualified.find? fun t => t.arch == arch && t.os == os

/-- `x86_64-linux/aarch64-macos/…`, for diagnostics. -/
def Target.scope : String :=
  "/".intercalate (Target.qualified.map fun t => s!"{t.arch}-{t.os}")

/-- The code generators Zig names (the union of `std.builtin.CompilerBackend` of Zig 0.14.1–0.16.0
and `std.lang.CompilerBackend` of 0.17.1; `stage2_spirv64` is 0.14.1's name, `stage2_spirv` and
`stage2_powerpc` came in 0.15, `stage2_loongarch` and `zsf_spork8` in 0.17): the only values of a
profile's `backend` that `BuildProfile.collect` admits (any other string is rejected by name). Every
one but LLVM and self-hosted x86_64 has unrecorded lowerings (`Dialect.backendKind`). -/
def Target.zigBackends : List String :=
  ["other", "stage1", "stage2_llvm", "stage2_c", "stage2_wasm", "stage2_arm", "stage2_x86_64",
   "stage2_aarch64", "stage2_x86", "stage2_riscv64", "stage2_sparc64", "stage2_spirv",
   "stage2_spirv64", "stage2_powerpc", "stage2_loongarch", "zsf_spork8"]

/-- A translation's code generator, as the backend-specific lowerings read it
(`Dialect.backendKind`). Every lowering selector of `Dialect` and `Check` matches on it
exhaustively: it states the lowering of each kind it has evidence for and `none` (or its fail-closed
value) for `unrecorded`, so a backend without evidence for an operation's lowering has that
operation rejected, never given another backend's meaning
(`docs/architecture-audit/2026-12-17-backend-optin-llvm-semantics.md`). -/
inductive Backend where
  /-- `stage2_llvm`. -/
  | llvm
  /-- `stage2_x86_64`, the self-hosted x86_64 code generator. -/
  | x86_64
  /-- `stage2_c`, the C code generator. -/
  | c
  /-- `stage2_wasm`, the self-hosted wasm code generator. -/
  | wasm
  /-- Any other Zig backend: no lowering of it is recorded. -/
  | unrecorded
  /-- A legacy (schema 1–11) profile or a constructed function (`unverified`): the reference
  model, the LLVM backend on x86_64-linux (`docs/profiles.md`). -/
  | legacy
  deriving DecidableEq, Repr, Inhabited

/-- The LLVM code generator, whose layouts (bit-packed vector lanes, the big-endian bit-pointer
host) the model follows. -/
def Target.llvmBackend : String := "stage2_llvm"

/-- The float semantics mode (`--float-semantics`, `docs/floats.md` §Semantics). `ieee`: every
float op is the model's own IEEE-correct result (`ZigLean/Float/Ops.lean`; what a proof assumes).
`compilerRt`: `f128` division and `@mulAdd` instead match the compiler_rt routines the reference
target (`x86_64-linux -mcpu=baseline`) actually calls, bit-exact (`ZigLean/Float/CompilerRt.lean`)
— opt-in per example (`examples/<ex>/translate.args`), since most examples never reach the
divergence and a proof should not have to know it exists. Groups C (f80 invalid encodings), D
(f32/f64 mixed-sign-zero `@min`/`@max`) and I (a signaling NaN in `@min`/`@max`) throw
`.unspecified` in both modes, unconditionally: `docs/floats.md` §f80 invalid encodings, §+0 and −0
in @min/@max. The profile's target (`Dialect.floatRules`) selects the aarch64 rules in both
modes. -/
inductive FloatSemantics where
  | ieee
  | compilerRt
  deriving DecidableEq, Repr, Inhabited

/-- The `--float-semantics` spelling (`ieee`, `compiler-rt`). -/
def FloatSemantics.name : FloatSemantics → String
  | .ieee => "ieee"
  | .compilerRt => "compiler-rt"

/-- The mode a `--float-semantics` spelling names; `none` for any other word. -/
def FloatSemantics.ofName? (s : String) : Option FloatSemantics :=
  [FloatSemantics.ieee, .compilerRt].find? (·.name == s)

/-- The facts of one translation, derived from its validated build profile
(`Dialect.ofProfile`), and the translation options that select a model (`noLibc`,
`floatSemantics`), which the translator's command line sets. A legacy (schema < 12) profile has
the unverified 64-bit little-endian facts: no architecture, an `unverified` backend and build
mode, 16-bit errors. -/
structure Dialect where
  version : ZigVersion
  /-- The target architecture (`x86_64`, `aarch64`, `s390x`, `mips64`, `wasm32`); empty for a legacy
  profile, whose reference model is x86_64 (`Air2Lean/AsmAllowlist.lean`). -/
  arch : String := ""
  /-- The target OS (`linux`, `macos`, …); empty for a legacy profile. -/
  os : String := ""
  /-- The pointer size in bytes (`Zig.PtrWidth.bytes`): 8, or 4 on wasm32. -/
  ptrBytes : Nat := 8
  endian : Endian := .little
  /-- `error_set_bits` (`--error-limit`): the width of every stored error code. -/
  errorSetBits : Nat := 16
  /-- The code generator (`stage2_llvm`, `stage2_x86_64`, …); `unverified` for a legacy profile. -/
  backend : String := "unverified"
  /-- The build mode in its 0.16.0 spelling (`Debug`, `ReleaseSafe`, …); `unverified` for a
  legacy profile. -/
  buildMode : String := "unverified"
  /-- `--assume-no-libc`: the program is linked without libc, so the `long double` libm routines
  of a target whose `c_longdouble` is `f128` (`sqrtl`, `fmal`, `floorl`, …) are compiler_rt's.
  The opt-in must agree with any recorded linkage. Without it the checker rejects the `f128`
  ops that call them (`docs/floats.md` §Targets). -/
  noLibc : Bool := false
  /-- The profile's CPU features (`profile.features`); none for a legacy profile. A rule that
  depends on the CPU reads its feature here (`f16MulAdd`: `fullfp16`). -/
  features : Array String := #[]
  /-- The profile's `link_libc`; `none` when the export does not record it. It selects std's thread
  implementation (`usesPthreads`). -/
  linkLibc : Option Bool := none
  /-- `--float-semantics` (`FloatSemantics`): which float functions the model, and so the AIR
  interpreter (`Air2Lean/Sem.lean` §Floats), states. -/
  floatSemantics : FloatSemantics := .ieee
  deriving Repr, Inhabited, BEq

/-- The alignment of every function's address on `arch` (the compiler's `minFunctionAlignment`, one
table from Zig 0.14.1 to 0.17.1), which a pointer to a function without `align` asserts
(`ptrAlign?`). `none` for an architecture without a row, also a legacy profile's (`Dialect.arch`
empty): nothing is known there, and the checker rejects a cast to such a pointer.
On mips64 Sema's own test ignores bit 0 of the address (`functionPointerMask`: MIPS16 and microMIPS
code); the model asserts all 8, so there it calls the cast of an address 1 past a multiple
of 8 illegal where Zig's test passes. A target of 32-bit Arm, whose bit 0 marks Thumb code, would
need that mask. -/
def fnAlign? (arch : String) : Option Nat :=
  match arch with
  | "x86_64" | "wasm32" => some 1
  | "aarch64" => some 4
  | "mips64" => some 8
  | "s390x" => some 2
  | _ => none

-- Every qualified target has a row.
#guard Target.qualified.all fun t => (fnAlign? t.arch).isSome

namespace Dialect

/-- Whether the target's `c_char` is signed (`std.Target.cCharSignedness`); `none` for an architecture without a
row. A legacy profile's reference model is x86_64. -/
def cCharSigned? (d : Dialect) : Option Bool :=
  match d.arch with
  | "" | "x86_64" | "wasm32" | "mips64" => some true
  | "aarch64" => some (d.os == "macos")
  | "s390x" => some false
  | _ => none

-- Every qualified target has a row.
#guard Target.qualified.all fun t => ({ version := .v0_17_1, arch := t.arch } : Dialect).cCharSigned?.isSome

/-- The dialect of a hand-built function: `version` with the legacy profile's facts. -/
def ofVersion (version : ZigVersion) : Dialect := { version }

/-- `std.Thread.use_pthreads` on Linux and macOS: libc is linked, which macOS requires
(`Target.requiresLibC`). An export that does not record `link_libc` counts as one without libc
(fail closed). -/
def usesPthreads (d : Dialect) : Bool :=
  d.os == "macos" || (d.os == "linux" && d.linkLibc == some true)

/-- The profile's code generator (`Backend`). -/
def backendKind (d : Dialect) : Backend :=
  match d.backend with
  | "stage2_llvm" => .llvm
  | "stage2_x86_64" => .x86_64
  | "stage2_c" => .c
  | "stage2_wasm" => .wasm
  | "unverified" => .legacy
  | _ => .unrecorded

/-- The dialect with the translation options that select the model: `--assume-no-libc`
(`noLibc`) and `--float-semantics`. The translator (`Air2Lean/Main.lean`) and the AIR
interpreter's conformance harness apply them through this one function. -/
def withOptions (d : Dialect) (noLibc : Bool) (floatSemantics : FloatSemantics) : Dialect :=
  { d with noLibc := d.noLibc || noLibc, floatSemantics }

def bigEndian (d : Dialect) : Bool := d.endian == .big

def bitCast (d : Dialect) : ZigVersion.BitCast := d.version.bitCast

/-- How the backend stores and loads an integer with padding bits (`u10`, `i24`, an `enum(u24)`
tag; `docs/architecture-audit/enc-exactness.md`):

* `loose`: LLVM up to 0.16.0; a store leaves the padding unspecified, a load ignores it
  (`Zig.intEncOf`).
* `extended`: LLVM from 0.17.0 (`ZigVersion.intPaddingExtended`) and the self-hosted x86_64
  backend at every version (Debug x86_64 from 0.15.2, `tests/roadmap/enc-exactness`); a store
  writes the extension of the whole ABI integer, a load is poison (LLVM) or reads the whole
  integer (self-hosted) unless the padding is that extension (`Zig.intEncExt`).
* `unknown`: any other backend, and a legacy profile (`unverified`), where the backend that
  compiled the program is not recorded. `Check.lean`'s `checkPaddedStorage` rejects such an
  integer in memory. -/
inductive IntPadding where
  | loose
  | extended
  | unknown
  deriving Repr, BEq

def intPadding (d : Dialect) : IntPadding :=
  match d.backendKind with
  | .x86_64 => .extended
  | .llvm => if d.version.intPaddingExtended then .extended else .loose
  | .c | .wasm | .unrecorded | .legacy => .unknown

/-- A byte order as a `Zig.ByteOrder` term. -/
def orderTermOf (bigEndian : Bool) : String := if bigEndian then ".big" else ".little"

/-- The profile's byte order as a `Zig.ByteOrder` term. -/
def orderTerm (d : Dialect) : String := orderTermOf d.bigEndian

/-- The byte order term of `Zig.intEncExt` if integers with padding bits are stored extended
(`IntPadding.extended`), else `none`. -/
def intExtOrder? (d : Dialect) : Option String :=
  if d.intPadding == .extended then some d.orderTerm else none

/-- A packed struct or packed union is stored as the whole ABI integer of its backing integer
(`IntPadding.extended`) on a big-endian target, so padding bytes come first: `Zig.Packed.encodeExt`,
`Zig.loadBitsExt` (`ZigLean/PackedExt.lean`). At little endian the padding comes last, where
`Zig.Packed.encodeOf` leaves it undefined. -/
def packedExt (d : Dialect) : Bool := d.bigEndian && d.intPadding == .extended

/-- Whether the backend's loads and stores of a `?E`, and of an `E!T` whose `T` has no runtime
bits, are undefined at an error width with padding bits (`--error-limit`; `Check.lean`'s
`checkErrIntStorage`). Zig 0.17's LLVM backend lowers both to the error integer itself
(`lowerType`) and extends a padded integer at a store and truncates it at a load
(`IntPadding.extended`), taking the signedness from `Type.intInfo`, which is `unreachable` for an
optional or error-union type (`FuncGen.load`/`FuncGen.store`, 0.17.1). The stock release compilers
then emit sign extension and `trunc nsw` for these types, where an `E` store zero-extends and an `E`
load is `trunc nuw`: an `E` read through the payload pointer of a stored `?E` whose code has the
top bit set is poison (`docs/architecture-audit/enc-exactness.md`, row `?E`). The self-hosted
x86_64 backend and LLVM up to 0.16.0 store and load these as the error integer. -/
def errIntReprUndefined (d : Dialect) : Bool :=
  d.backendKind == .llvm && d.version.intPaddingExtended

/-- The qualified target; `none` for a legacy profile (the x86_64 reference model). -/
def target? (d : Dialect) : Option Target := Target.find? d.arch d.os

/-- The Linux futex rows' ABI argument (`Zig.Os.Linux.Abi`: the byte order, the errno numbering
and whether a high address faults), or `none` for the default, the ABI of x86_64 and aarch64 (and
of a legacy profile), so those translations keep their terms. -/
def linuxAbiArg? (d : Dialect) : Option String :=
  let errnos := (d.target?.map (·.linuxErrnos)).getD .generic
  let high := (d.target?.map (·.linuxKernelHigh)).getD true
  if !d.bigEndian && errnos == .generic && high then none
  else
    let e := match errnos with | .generic => ".generic" | .mips => ".mips"
    some s!"(abi := \{ order := {d.orderTerm}, errnos := {e}, kernelHigh := {high} })"

/-- The 8-byte alignment cap where the target's version list `vs` holds this version. -/
def alignCap8 (d : Dialect) (vs : Target → List ZigVersion) : Option Nat :=
  if d.target?.any fun t => (vs t).contains d.version then some 8 else none

/-- The cap on an integer's alignment at this version (`Target.intAlign8`), if any. -/
def intAlignCap (d : Dialect) : Option Nat := d.alignCap8 (·.intAlign8)

/-- The cap on the alignment of a float of `bits` bits, if below the reference 16: `f128` as C's
`long double` (`Target.longDoubleAlign`), and the widths of `Target.floatAlign8` at this version. -/
def floatAlignCap (d : Dialect) (bits : Nat) : Option Nat :=
  d.target?.bind fun t =>
    if bits == 128 && t.longDoubleBits == 128 && t.longDoubleAlign < 16 then some t.longDoubleAlign
    else if t.floatAlign8.any fun (b, vs) => b == bits && vs.contains d.version then some 8
    else none

/-- The words of an `f80` in memory (`ZigVersion.f80Words`); `[]` where `long double` is `f80`
and at little endian, where every word split gives the same bytes. -/
def f80Words (d : Dialect) : List Nat :=
  if !d.bigEndian || d.target?.any (·.longDoubleBits == 80) then [] else d.version.f80Words

/-- The cap on a vector's alignment at this version (`Target.vecAlign8`), if any. -/
def vecAlignCap (d : Dialect) : Option Nat := d.alignCap8 (·.vecAlign8)

/-- The target's float rules; the reference for a legacy profile. -/
def floatRules (d : Dialect) : FloatRules := (d.target?.map (·.floatRules)).getD .reference

/-- `f80` arithmetic has a modelled lowering (`Target.f80`, `F80Lowering`): the x87 on a CPU with
`x87` and without `soft_float` (conservatively also for the self-hosted backend, which uses the
x87 even with `soft_float`), or aarch64's soft float. A legacy profile (no architecture) is the
x86_64 reference; a profile of any other architecture without a row is rejected anyway, and
this keeps its diagnostics closed. -/
def f80Arith (d : Dialect) : Bool :=
  match d.target?.map Target.f80 with
  | none => d.arch.isEmpty
  | some .unmodelled => false
  | some .x87 => d.features.contains "x87" && !d.features.contains "soft_float"
  | some .softFloat => true

/-- The build mode is one that LLVM optimizes. -/
def optimized (d : Dialect) : Bool :=
  ["ReleaseSafe", "ReleaseFast", "ReleaseSmall"].contains d.buildMode

/-- The compiler may compute a transcendental call itself (`Zig.LibmImpl.folds`): LLVM folds a call on
a known operand with its host's libm, or rewrites it to another call, in every mode except Debug
(docs/architecture-audit/2026-12-08-libm-fold.md). The C backend's output goes through a C compiler
that may do the same at a level that the profile does not record. Zig's own x86_64 and wasm backends
emit the call. An unknown build mode or backend counts as folding: more results are then possible.
(`optimized` decides the unknown mode the other way for its own purpose.) -/
def libmFolds (d : Dialect) : Bool :=
  match d.backendKind with
  | .llvm => d.buildMode != "Debug"
  | .x86_64 | .wasm => false
  | .c | .unrecorded | .legacy => true

/-- The only builds without a compiler's own results. -/
theorem libmFolds_eq_false_iff (d : Dialect) : d.libmFolds = false ↔
    d.backend = "stage2_llvm" ∧ d.buildMode = "Debug" ∨ d.backend = "stage2_x86_64" ∨
      d.backend = "stage2_wasm" := by
  unfold libmFolds backendKind
  split <;> rename_i h <;> split at h <;> simp_all

/-- The lowering of an `f16` `@mulAdd` differs between the functions of one program: Zig 0.17.1 on
an aarch64 CPU without `fullfp16`, in a build that LLVM does not optimize (Debug). There LLVM selects
with GlobalISel, which widens to `f32`, and hands every function that GlobalISel cannot select (one
with a `<<|` or `*|`, a `bool` vector, …) to SelectionDAG, which widens to `f64`. The optimized modes
use SelectionDAG alone. Native rows for both: `tests/roadmap/mul-add-lowering/f16_debug.zig`
(`docs/aarch64-abi.md` §`@mulAdd`). -/
def f16MulAddPerFunction (d : Dialect) : Bool :=
  d.version.f16MulAddThroughF64 && d.floatRules == .aarch64 && !d.optimized

/-- How an `f16` `@mulAdd` is computed: by the `f16` instruction on an aarch64 CPU with
`fullfp16` (aarch64-macos's baseline `apple_m1` has it, aarch64-linux's `generic` does not),
else through `f32` up to 0.16.0 and as the target's row says from 0.17.1 (a legacy profile:
x86_64's), but on aarch64 only in an optimized build (`f16MulAddPerFunction`). The self-hosted
x86_64 backend calls `__fmah` at every version. The build mode changes no other target's lowering
(Debug and ReleaseSafe code of x86_64, s390x, mips64 and wasm32 at 0.17.1). -/
def f16MulAdd (d : Dialect) : F16MulAdd :=
  if d.floatRules == .aarch64 && d.features.contains "fullfp16" then .fused
  else if d.f16MulAddPerFunction then .viaF32OrF64
  else if d.version.f16MulAddThroughF64 && d.backendKind != .x86_64 then
    (d.target?.map (·.f16MulAdd017)).getD (.viaF64 (libcall := true))
  else .viaF32

/-- How a float `@mod` is computed: the LLVM lowering (also for a legacy profile, the LLVM
reference model) or the self-hosted x86_64 backend's; `none` for any other backend, whose lowering
is not modelled (the C backend's `zig_mod_f*` is `a - @divFloor(a, b) * b`, rounded twice), so
`Check` rejects the op there. -/
def floatModLowering? (d : Dialect) : Option FloatModLowering :=
  match d.backendKind with
  | .llvm | .legacy => some .select
  | .x86_64 => some .addOnce
  | .c | .wasm | .unrecorded => none

/-- The backend is LLVM (or a legacy profile, the LLVM reference model): the lowerings recorded
from LLVM (its aarch64 atomics, its `long double` libm calls) are its own. -/
def llvmLowered (d : Dialect) : Bool :=
  match d.backendKind with
  | .llvm | .legacy => true
  | .x86_64 | .c | .wasm | .unrecorded => false

/-- Whether the backend sign-extends a read of a signed `packed union` field (or signed enum tag)
whose width is not 8, 16, 32 or 64 bits, as the model reads it: the LLVM backend (and a legacy
profile) does; the self-hosted x86_64 backend does not (`docs/build-modes.md` §stage2_x86_64);
any other backend's lowering is not recorded. `Check` rejects such a read where this is false. -/
def signExtendsNarrowUnionFields (d : Dialect) : Bool :=
  d.llvmLowered

/-- Whether the backend ignores the padding bits of a packed struct value (a `packed struct(u24)` in 4
bytes), as the model does: LLVM (and a legacy profile) at every version, the self-hosted x86_64
backend from 0.15.2. At 0.14.1 its `==` compares the padding, so a struct that started `undefined`
is unequal to one with the same fields. The C backend compares it at every version, and returns it
from `@bitCast` up to 0.16.0
(docs/architecture-audit/2026-12-21-packed-struct-padding-0141-and-c.md). Any other backend's lowering
is not recorded. `Check` rejects such a value where this is false (`checkPaddedPackedStruct`). -/
def masksPackedStruct (d : Dialect) : Bool :=
  d.llvmLowered || (d.backendKind == .x86_64 && d.version != .v0_14_1)

/-- Whether the backend saturates a `*|` of `bits`-wide integers (or lanes) at the type's limits.
Zig 0.14.1's self-hosted x86_64 backend (`src/arch/x86_64/CodeGen.zig`, `airMulSat`) saturates at the
limits of the register that holds the integer, so `@as(u24, 0xffffff) *| 2` is `0x1fffffe`: only the
register widths are right. (Wider than 64 bits: `intMulLowered`.) `+|` and `-|` use the type's own
limits there. Only a recorded miscompile makes this false. -/
def mulSatLowered (d : Dialect) (bits : Nat) : Bool :=
  d.backendKind != .x86_64 || d.version != .v0_14_1 || [8, 16, 32, 64].contains bits

/-- Whether the backend sign-extends the result of `@byteSwap`/`@bitReverse` of a signed `bits`-wide
integer (or lane), as the model reads it. The C backend up to 0.16.0 does not above 64 bits
(`stage1/zig.h`, `zig_byte_swap_i128`, `zig_bit_reverse_i128`: the unsigned result reinterpreted):
`@bitReverse(@as(i72, 1)) < 0` is false. `i128` has no bits to extend. 0.17.1 rewrote the helpers.
Only a recorded miscompile makes this false. -/
def permuteSignExtended (d : Dialect) (bits : Nat) : Bool :=
  d.backendKind != .c || d.version == .v0_17_1 || bits ≤ 64 || bits == 128

/-- Whether the backend multiplies `bits`-wide integers (`mul`, `mul_safe`, `mul_wrap`, `mul_sat`,
`mul_with_overflow`, `reduce` with `.Mul`; a vector lane counts) as the model does. Zig 0.14.1's self-hosted x86_64
backend (`src/arch/x86_64/CodeGen.zig`, `airMulWithOverflow`, 65–128 bits) takes the overflow
bit of two 64-bit partial products from a signed `imul` (a product in `[2^63, 2^64)` counts as an
overflow) and tests overflow only at 128 bits (`u65`–`u127` wrap without truncating, and signed
65–127-bit products overflow unseen; `__muloti4`); `docs/architecture-audit/2026-12-17-stage2-0141-u128-mul-overflow.md`.
Every width above 64 bits is rejected there (`i128` happens to be right; wider ones are not
analysed). 0.15.2 rewrote the lowering and is right. Integer multiplication is the language's,
not a backend choice, so only a recorded miscompile makes this false. -/
def intMulLowered (d : Dialect) (bits : Nat) : Bool :=
  match d.backendKind with
  | .x86_64 => d.version != .v0_14_1 || bits ≤ 64
  | .llvm | .legacy | .c | .wasm | .unrecorded => true

/-- Whether the backend computes `<<|` (`shl_sat`) as the model does, at every type and amount. The
self-hosted x86_64 backend does not: `@as(i64, 1) <<| 32` is `maxInt(i64)` and
`@as(i33, maxInt(i33)) <<| 1` is `0x1fffffffe`, natively at 0.15.2, 0.16.0 and 0.17.1. Its overflow
test for an amount that the code generator tracks as an immediate is an address computation
(`src/codegen/x86_64/CodeGen.zig`, `.shl_sat`, the same text at the three versions; 0.14.1 has
another lowering, which rejects most types), and which operands it tracks as immediates is not in
the AIR. So no type or amount is taken as right there
(docs/architecture-audit/2026-12-21-stage2-padding-and-shl-sat.md). Like `intMulLowered`, only a
recorded miscompile makes this false. -/
def shlSatLowered (d : Dialect) : Bool :=
  match d.backendKind with
  | .x86_64 => false
  | .llvm | .legacy | .c | .wasm | .unrecorded => true

/-- Whether the backend computes error values as the model does at an error width whose code takes
`codeSize` bytes. The self-hosted backends write the code of a constant `E`, `?E` and `E!T` as a `u16`
at every width (`src/codegen.zig`, `generateSymbol`, `err_val: u16`, the same at 0.14.1–0.17.1), so a
code of 1 or 4 bytes shifts everything after it: natively a constant `E!u8` of 7 at `--error-limit
100000` is an error. Only 2-byte codes have native runs of a backend other than LLVM, so every other
width is taken as wrong there, for every error value and not only for a constant
(docs/architecture-audit/2026-12-24-stage2-error-width.md). -/
def errorWidthLowered (d : Dialect) (codeSize : Nat) : Bool :=
  d.llvmLowered || codeSize == 2

/-- Whether the backend masks the padding bits of an integer that it gets from an atomic operation
or from a padded packed union (a `u24` in 4 bytes), as the model reads it. LLVM truncates both. The
self-hosted x86_64 backend returns the whole cell of an atomic load or RMW, which an earlier RMW
(`.Add`, `.Sub`, `.Nand`) or other bytes left dirty (`atomicOp`, `airAtomicLoad`), and passes the
padding of a packed union on to its fields and casts, at every version
(docs/architecture-audit/2026-12-21-stage2-padding-and-shl-sat.md). Any other backend's lowering is
not recorded. `Check` rejects both where this is false (`checkPaddedAtomic`,
`checkPaddedUnion`). -/
def masksPadding (d : Dialect) : Bool :=
  d.llvmLowered

/-- Why `masksPadding` is false, for a diagnostic. -/
def unmaskedText (d : Dialect) : String :=
  if d.backendKind == .x86_64 then "the self-hosted x86_64 backend does not mask"
  else "the model states to be masked for the LLVM backend only"

/-- Whether Sema expands a safety-checked `@enumFromInt` to an exhaustive enum into an unchecked
`bitcast` to the enum, `is_named_enum_value` of it and a safety check with the `invalidEnumValue`
handler (`checkExpandedEnumCasts` then reads that cast as checked). Zig 0.14.1's
`Sema.zirEnumFromInt` (`src/Sema.zig` 8867–8883) emits `intcast_safe` only for a backend with the
feature `safety_checked_instructions` (`src/target.zig` `backendSupportsFeature`: LLVM only);
otherwise it emits the `bitcast`, and the check only for a backend with `is_named_enum_value`
(LLVM and the self-hosted x86_64 backend). So the expansion with its check is the self-hosted
x86_64 backend's at 0.14.1. The C and wasm backends get the `bitcast` without a check, which
stays `.illegal`. From 0.15.2 Sema always emits `intcast_safe`: the AIR export precedes the
backend's Legalize pass (`expand_intcast_safe`, `src/Air/Legalize.zig`). An unrecorded backend
or a legacy profile is not assumed to expand. -/
def enumFromIntExpanded (d : Dialect) : Bool :=
  match d.backendKind with
  | .x86_64 => d.version == .v0_14_1
  | .llvm | .legacy | .c | .wasm | .unrecorded => false

/-- An aarch64 profile whose CPU features show an LLVM lowering (`affected`), that has no CPU
features, or whose backend is not LLVM: such a profile cannot be classified and counts as affected
(fail closed). -/
def aarch64Lowers (d : Dialect) (affected : Bool) : Bool :=
  d.arch == "aarch64" && (d.features.isEmpty || affected || !d.llvmLowered)

/-- The CPU, as a diagnostic names it. -/
def aarch64CpuText (d : Dialect) : String :=
  if d.features.isEmpty then "an aarch64 profile without CPU features" else
    s!"an aarch64 CPU with features {", ".intercalate d.features.toList}"

/-- A 16-byte `cmpxchg` calls compiler_rt's `__aarch64_cas16_*` (an aarch64 CPU with
`outline_atomics` and without `lse`; `lse2` does not matter), whose failure path can return a torn
pair (`docs/architecture-audit/2026-12-08-outline-cas16-torn-read.md`). -/
def cas16ViaHelper (d : Dialect) : Bool :=
  d.aarch64Lowers (d.features.contains "outline_atomics" && !d.features.contains "lse")

/-- A `seq_cst` 16-byte load is `ldp` followed by `dmb ish` (an aarch64 CPU with `lse2`), which is
not an RCsc Load-Acquire: a `stlr` before it in the same thread is not ordered before it, so store
buffering between `seq_cst` operations is possible
(`docs/architecture-audit/2026-12-14-sc-load-128-lse2.md`). Without `lse2` it is `caspal` (`lse`)
or an `ldaxp`/`stlxp` loop, both RCsc. -/
def scLoad16ViaLdp (d : Dialect) : Bool :=
  d.aarch64Lowers (d.features.contains "lse2")

/-- The backend bit-packs vector lanes in memory (`ZigLean/Vec.lean`'s `Vec.packedEnc`,
`tests/roadmap/vector-layouts`); other backends lay lanes out differently. -/
def packedVectorLanes (d : Dialect) : Bool :=
  match d.backendKind with
  | .llvm => true
  | .x86_64 | .c | .wasm | .unrecorded | .legacy => false

/-- The backend lays a vector out as the array `[n]T` (`Zig.VecStride.array`: the lane's
alignment, `n * @sizeOf(T)` bytes, a `bool` lane in a byte of its own): the C backend
(`stage2_c`), with the native evidence of `tests/roadmap/vector-layouts/probe_strided.zig`
(`stage2-c-x86_64-linux.txt`) for the target and version (`Target.arrayVecVersions`) and a
build mode it ran in (Debug and ReleaseSafe; ReleaseFast and ReleaseSmall stay out, BM-4). Any
other C-backend profile keeps the byte-stride layout comparison, which rejects such a vector. -/
def arrayVectorLanes (d : Dialect) : Bool :=
  d.backendKind == .c && ["Debug", "ReleaseSafe"].contains d.buildMode &&
    d.target?.any (·.arrayVecVersions.contains d.version)

/-- LLVM normally bit-packs f80. A capped scalar alignment requires independent
vector evidence: the measured array layout puts each 80-bit value in a 16-byte
cell, including stores through a lane pointer. Unknown profiles get no layout. -/
def llvmF80ArrayLanes (d : Dialect) : Option Bool :=
  if d.floatAlignCap 80 == none then some false
  else if d.floatAlignCap 80 == some 8 && ["Debug", "ReleaseSafe"].contains d.buildMode &&
      d.target?.any (·.f80ArrayVersions.contains d.version) then some true
  else none

/-- A C-backend profile outside `arrayVectorLanes`: no probe shows its vector layout, so every
vector in memory is rejected (`Layout.unprobedLanes`). The byte-stride comparison alone would
admit a one-lane vector, whose `bool` lane the C backend reads as a C `bool` byte. -/
def vectorLayoutUnprobed (d : Dialect) : Bool :=
  match d.backendKind with
  | .c => !d.arrayVectorLanes
  | .wasm | .unrecorded => true
  | .llvm | .x86_64 | .legacy => false

/-- The backend keeps integer and float lanes at their ABI stride and pads a vector to its
alignment (`ZigLean/VecStride.lean`'s `Vec.stridedEnc` at `Zig.VecStride.align`): the self-hosted
x86_64 backend (`x86VecSize`; a `bool` vector bit-packed, `x86BoolVecSize`), whose CPU's `avx`,
`avx512f` (`x86VecAvx`, `x86VecAvx512f`) and the `bool` rule's feature (`x86VecBoolAvx`) set the
alignment, the layout that `tests/roadmap/vector-layouts/probe_strided.zig` checks at the
baseline CPU, `sandybridge` (AVX), `x86_64_v3` (AVX2) and `x86_64_v4` (AVX-512); and the C
backend's array layout (`arrayVectorLanes`). -/
def stridedVectorLanes (d : Dialect) : Bool :=
  match d.backendKind with
  | .x86_64 => true
  | .c => d.arrayVectorLanes
  | .llvm | .wasm | .unrecorded | .legacy => false

/-- The profile's CPU has AVX: an element-stride vector of more than 16 bytes is 32-byte
aligned (`Zig.X86VecCpu.avx`). -/
def x86VecAvx (d : Dialect) : Bool := d.features.contains "avx"

/-- The profile's CPU has the feature of the `bool` vector rule: more than 128 lanes are 32-byte
aligned (`Zig.X86VecCpu.boolAvx`; AVX2 in Zig 0.14.1, `ZigVersion.x86BoolVecAvx2`, else AVX). -/
def x86VecBoolAvx (d : Dialect) : Bool :=
  d.features.contains (if d.version.x86BoolVecAvx2 then "avx2" else "avx")

/-- The profile's CPU has AVX-512F: an element-stride vector of more than 32 bytes, or a `bool`
vector of more than 256 lanes, is 64-byte aligned (`Zig.X86VecCpu.avx512f`). -/
def x86VecAvx512f (d : Dialect) : Bool := d.features.contains "avx512f"

/-- The profile's version and target have native lane-pointer evidence
(`ZigVersion.lanePtrEvidence`, `Target.lanePtrProbe`). -/
def lanePtrProbed (d : Dialect) : Bool :=
  d.version.lanePtrEvidence && (d.target?.any (·.lanePtrProbe))

/-- `normalize` makes a comptime lane pointer into a bit-packed vector a bit-pointer into the
vector's integer (`lanePtrLayout`): LLVM's layout, checked natively only on the targets with
`Target.lanePtrProbe` and only for the versions with `ZigVersion.lanePtrEvidence`. -/
def lanePtrBitPtrs (d : Dialect) : Bool :=
  d.packedVectorLanes && d.lanePtrProbed

/-- `normalize` makes a comptime lane pointer into an element-stride vector
(`stridedVectorLanes`) the vector's address with the lane's cell at byte `i * @sizeOf(T)` for an
integer or float lane (`laneStrideLayout`), and the bit-pointer of `lanePtrLayout` for a `bool`
lane: the self-hosted x86_64 backend's `load` and `store` through `*align(a:0:n:i) T` add
`i * @sizeOf(T)` to the vector's address and test or set bit `i` of a `bool` vector
(`codegen/x86_64/CodeGen.zig` of every version; 0.14.1 takes another path only for COFF).
Checked natively only on the targets with `Target.lanePtrProbe`
(`tests/roadmap/vector-layouts/strided_lanes.zig` on x86_64-linux) and only for the versions with
`ZigVersion.lanePtrEvidence`. The C backend's lane pointers (`arrayVectorLanes`) have no
translated evidence: they stay rejected. -/
def laneStridePtrs (d : Dialect) : Bool :=
  d.stridedVectorLanes && !d.arrayVectorLanes && d.lanePtrProbed

/-- The targets of `Target.lanePtrProbe`, for diagnostics. -/
def lanePtrTargets : List String :=
  Target.qualified.filterMap fun t => if t.lanePtrProbe then some s!"{t.arch}-{t.os}" else none

/-- The dialect may use a backend whose `lowerPtr` measures an `eu_payload` base with the error
union type instead of its payload: `codegen/llvm.zig` (Zig 0.14.1–0.17.1) and
`codegen/wasm/CodeGen.zig` (observed in 0.16.0); a legacy profile names no backend, so the LLVM
backend, the default of every optimized build, cannot be excluded; and a backend whose lowering is
not recorded may do the same (fail closed). `Check.lean`'s `checkLlvmPayloadConstant` fails closed
for them. -/
def misplacesEuPayload (d : Dialect) : Bool :=
  match d.backendKind with
  | .llvm | .wasm | .legacy | .unrecorded => true
  | .x86_64 | .c => false

/-- The dialect may use a backend with the constants of `ZigVersion.misplacesComptimeTuple`;
`codegen/llvm.zig` and `codegen/c.zig` have constants of their own. `Check.lean`'s `checkConstant`
fails closed for it. -/
def misplacesComptimeTuple (d : Dialect) : Bool :=
  d.version.misplacesComptimeTuple && match d.backendKind with
  | .x86_64 | .wasm | .unrecorded => true
  | .llvm | .c | .legacy => false

end Dialect

end Air2Lean
