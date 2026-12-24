import ZigLean.Float
import Air2Lean.Air.FloatRoutes

/-!
# The table of helper calls against the generated code

`record.txt` (`probe.py`) has one line `<backend> <target> <zig> <op> <bits> one|differ …` per
build and operation. The translator's table (`Air2Lean.Dialect.helperOnly`) must say the same for
every line, and `false` for every build that the record does not have. The second half checks what
the table leaves out: an operation whose model function is the IEEE one needs no routes.

Run from the repository root: `lake env lean tests/roadmap/float-routes/Routes.lean`.
-/

open Air2Lean

namespace FloatRoutes

structure Row where
  backend : String
  arch : String
  os : String
  version : ZigVersion
  op : HelperOp
  bits : Nat
  one : Bool

def op? (s : String) : Option HelperOp :=
  HelperOp.all.find? fun op => (toString (repr op)).endsWith s!".{s}"

def row? (line : String) : Option Row := do
  let backend :: target :: version :: op :: bits :: verdict := line.splitOn " " | none
  let [arch, os] := target.splitOn "-" | none
  let one ← match verdict with
    | ["one"] => some true
    | ["differ", _] => some false
    | _ => none
  pure { backend, arch, os, version := ← ZigVersion.ofString? version, op := ← op? op,
         bits := ← bits.toNat?, one }

def lines : List String := ((include_str "record.txt").splitOn "\n").filter (· != "")
def rows : List Row := lines.filterMap row?

def dialect (backend arch os : String) (version : ZigVersion) : Dialect :=
  { version, backend, arch, os }

def Row.dialect (r : Row) : Dialect := FloatRoutes.dialect r.backend r.arch r.os r.version

-- No line is dropped, and none is there twice.
#guard rows.length == lines.length && lines.eraseDups.length == lines.length

-- The table is the record.
#guard rows.all fun r => r.dialect.helperOnly r.op r.bits == r.one

/-- Every build a profile can name, a legacy one (`unverified`), and targets without a row. -/
def builds : List Dialect :=
  let targets := ("", "") :: ("riscv64", "linux") :: ("x86_64", "windows") ::
    Target.qualified.map fun t => (t.arch, t.os)
  (("unverified" :: Target.zigBackends).flatMap fun backend => targets.flatMap fun (arch, os) =>
    ZigVersion.all.map (dialect backend arch os))

-- Fail closed: one route only where the record has it.
#guard builds.all fun d => HelperOp.all.all fun op => [16, 32, 64, 80, 128].all fun bits =>
  !d.helperOnly op bits || rows.any fun r =>
    r.one && r.op == op && r.bits == bits && r.backend == d.backend && r.arch == d.arch &&
      r.os == d.os && r.version == d.version

-- A build without a row has the routes, in every format whose helper is not IEEE.
#guard builds.all fun d => rows.any (fun r => r.backend == d.backend && r.arch == d.arch &&
    r.os == d.os) ||
  ({ d with floatSemantics := .compilerRt }.severalRoutes .mul 128 &&
    { d with floatSemantics := .compilerRt }.severalRoutes .div 128 && (d.mulAddRoutes? 80).isSome)

-- Every qualified target of the LLVM backend, and the self-hosted x86_64 backend, has its record.
#guard Target.qualified.all fun t => ZigVersion.all.all fun v => HelperOp.all.all fun op =>
  [80, 128].all fun bits => rows.any fun r => r.backend == Target.llvmBackend && r.arch == t.arch &&
    r.os == t.os && r.version == v && r.op == op && r.bits == bits

-- An `f16` `@mulAdd` by the helper alone is `__fmah`, which goes through `f32`.
#guard builds.all fun d => !d.helperOnly .mulAdd 16 || d.f16MulAdd == .viaF32

end FloatRoutes

namespace Zig.FloatRoutes

/-! ## The operations without routes -/

variable {fmt : FloatFmt}

/-- `Dialect.severalRoutes` lists `*` at `f128` only. -/
example (a b : Float fmt) (h : fmt ≠ .f128) : Float.mulRt a b = Float.mul a b := by
  simp [Float.mulRt, h]

example (a b : Float fmt) (h : fmt ≠ .f128) : Float.divRt a b = Float.div a b := by
  simp [Float.divRt, h]

example (a b : Float fmt) (h : fmt ≠ .f128) : Float.divRt016 a b = Float.div a b := by
  simp [Float.divRt016, h]

example (a b : Float fmt) (h : fmt ≠ .f80) : Float.remRtChk a b = Float.remChk a b := by
  simp [Float.remRtChk, Float.remChk, Float.remRt, h]

example (fmt2 : FloatFmt) (x : Float fmt) (h : fmt ≠ .f80 ∨ fmt2 ≠ .f16) :
    Float.convRtChk fmt2 x = Float.convChk fmt2 x := by
  rcases h with h | h <;> simp [Float.convRtChk, Float.convChk, Float.convRt, h]

/-- The legacy `@floor` differs on a pseudo-denormal only, an `f80` encoding. -/
example (x : Float fmt) (h : fmt ≠ .f80) : Float.floorRtLegacyChk x = Float.floorChk x :=
  Float.floorRtLegacyChk_eq x (by cases fmt <;> simp_all [Float.isPseudoDenormalF80])

example (x : Float fmt) (h : fmt ≠ .f80) : Float.ceilRtLegacyChk x = Float.ceilChk x :=
  Float.ceilRtLegacyChk_eq x (by cases fmt <;> simp_all [Float.isPseudoDenormalF80])

/-- In `ieee` mode the `@mulAdd` of `f32`, `f64` and `f128` is the exact single rounding. -/
example (a b c : Float fmt) (h16 : fmt ≠ .f16) (h80 : fmt ≠ .f80) :
    Float.fmaExact a b c = Float.fma a b c := by
  unfold Float.fmaExact Float.fma
  split <;> simp_all

/-! ## Counterexamples

Each native result was observed (`docs/architecture-audit/2026-12-08-libm-fold.md`), or read off the
generated code where the text says so: the helper alone and the other route give two values, so no
one of them is the model's. -/

def isValue (r : Result (Float fmt)) (bits : Nat) : Bool :=
  match r.run with | some (.ok v) => v.bits.toNat == bits | _ => false

def noValue (r : Result (Float fmt)) : Bool :=
  match r.run with | some (.error .unspecified) => true | _ => false

/-- `1 + 2^-32` and `2^-200` in `f80`. -/
def x80 : Float .f80 := ⟨0x3fff8000000080000000#80⟩
def z80 : Float .f80 := ⟨0x3f378000000000000000#80⟩

#guard isValue (Float.fmaChk x80 x80 z80) 0x3fff8000000100000000
#guard isValue (pure (Float.fmaExact x80 x80 z80)) 0x3fff8000000100000001
#guard noValue (Float.fmaRoutes Float.fmaChk [] x80 x80 z80)

/-- `@mulAdd(f64, 1/16, 1.0, 2^1023)`: a Debug build adds. -/
def x64 : Float .f64 := ⟨0x3fb0000000000000#64⟩
def one64 : Float .f64 := ⟨0x3ff0000000000000#64⟩
def big64 : Float .f64 := ⟨0x7fe0000000000000#64⟩

#guard (Float.fmaRt x64 one64 big64).isNaN
#guard isValue (Float.fmaChk x64 one64 big64) 0x7fe0000000000000
#guard noValue (Float.fmaRoutes Float.fmaRtChk [] x64 one64 big64)
#guard isValue (Float.fmaRoutes Float.fmaRt017Chk [] x64 one64 big64) 0x7fe0000000000000

/-- `2^-15` as an `f80` widened to `f128`: the merged conversion loses it. -/
def tiny128 : Float .f128 := Float.conv .f128 (Float.roundRat .f80 false (1 / 2 ^ 15))

#guard isValue (Float.convRtChk .f16 tiny128) 0x200
#guard isValue (Float.convRtChk .f16 (Float.conv .f80 tiny128)) 0
#guard noValue (Float.convRoutes .f16 tiny128)

/-- `2^-16382 / 2` in `f128` before 0.16.0: the helper flushes it, the multiplication by `1/2` (the
generated code of `x / 2`) does not. -/
def min128 : Float .f128 := ⟨0x00010000000000000000000000000000#128⟩
def two128 : Float .f128 := Float.roundRat .f128 false 2

#guard isValue (pure (Float.divRt min128 two128)) 0
#guard isValue (pure (Float.mulRt min128 (Float.roundRat .f128 false (1 / 2)))) (2 ^ 111)
#guard noValue (Float.divRoutes Float.divRt id min128 two128)
-- Both quotients truncate to zero.
#guard isValue (Float.divRoutes Float.divRt Float.trunc min128 two128) 0

-- Where the routes agree the result is that value, and two NaNs agree.
#guard isValue (Float.mulRoutes two128 two128) (Float.roundRat .f128 false 4).bits.toNat
#guard match (Float.mulRoutes (Float.nan : Float .f128) two128).run with
  | some (.ok v) => v.isNaN
  | _ => false
#guard isValue (Float.fmaRoutes Float.fmaRtChk [] x64 one64 one64) 0x3ff1000000000000

end Zig.FloatRoutes
