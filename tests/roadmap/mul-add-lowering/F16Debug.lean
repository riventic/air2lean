import ZigLean.Float
import Air2Lean.Air.FloatRoutes

/-!
# The `f16` `@mulAdd` rule against the native rows of a Debug and a ReleaseSafe build

`expected/f16.txt` has the rows of `f16_debug.zig` on aarch64-linux without `fullfp16`
(`f16_native.sh`): `<zig> <mode> <a> <b> <c> <plain> <besideShlSat>`. For each row, the model's
result under the rule of that build's dialect (`Air2Lean.Dialect.f16MulAdd`) must allow the results
of both functions: a value is both of them, `.unspecified` allows any.

The mutants are the two routes that a Zig 0.17.1 Debug build could wrongly get alone. Every one of the
four operand triples must reject the one through `f32` (`besideShlSat` rounds through `f64`) and the
one through `f64` (`plain` rounds through `f32`).

Run from the repository root: `lake env lean tests/roadmap/mul-add-lowering/F16Debug.lean`.
-/

open Air2Lean

namespace F16Debug

/-- A route's function in `ieee` mode (`FCtx.mulAddRouteFn`). `test_mul_add.py` checks the emitted
terms. -/
def route : MulAddRoute → Zig.Float .f16 → Zig.Float .f16 → Zig.Float .f16 → Zig.Result (Zig.Float .f16)
  | .direct _ => Zig.Float.fmaChk
  | .viaF64 _ => Zig.Float.viaF64 Zig.Float.fmaChk
  | .viaF64MulAdd => Zig.Float.viaF64 Zig.Float.mulThenAdd

/-- The model's result under a build's dialect. -/
def model (d : Dialect) (a b c : Zig.Float .f16) : Zig.Result (Zig.Float .f16) :=
  match d.mulAddRoutes? 16 with
  | some (first, others) => Zig.Float.fmaRoutes (route first) (others.map route) a b c
  | none => pure (Zig.Float.fmaFused a b c)

structure Row where
  version : ZigVersion
  mode : String
  a : Zig.Float .f16
  b : Zig.Float .f16
  c : Zig.Float .f16
  plain : Zig.Float .f16
  beside : Zig.Float .f16

def hex? (s : String) : Option (Zig.Float .f16) :=
  (s.foldl (fun n ch => do
    let n ← n
    let d ← if ch.isDigit then some (ch.toNat - '0'.toNat)
      else if 'a' ≤ ch ∧ ch ≤ 'f' then some (ch.toNat - 'a'.toNat + 10) else none
    pure (16 * n + d)) (some 0)).map fun n => Zig.Float.ofBits (BitVec.ofNat 16 n)

def row? (line : String) : Option Row :=
  match line.splitOn " " with
  | [v, mode, a, b, c, p, q] => do
    pure ⟨← ZigVersion.ofString? v, mode, ← hex? a, ← hex? b, ← hex? c, ← hex? p, ← hex? q⟩
  | _ => none

def lines : List String :=
  ((include_str "expected/f16.txt").splitOn "\n").filter (· != "")

def rows : List Row := lines.filterMap row?

/-- The dialect of the row's build. -/
def Row.dialect (r : Row) : Dialect :=
  { version := r.version, arch := "aarch64", os := "linux", backend := Target.llvmBackend,
    buildMode := r.mode, features := #["fp_armv8"] }

def Row.rule (r : Row) : F16MulAdd := r.dialect.f16MulAdd

/-- The result `x` allows both native results: it is their value, or it has none. -/
def Row.allows (r : Row) (x : Zig.Result (Zig.Float .f16)) : Bool :=
  match x.run with
  | some (.ok v) => v == r.plain && v == r.beside
  | some (.error .unspecified) => true
  | _ => false

/-- The mutant that has the value of the one route `m`. -/
def Row.allowsOnly (r : Row) (m : MulAddRoute) : Bool := r.allows (route m r.a r.b r.c)

def perFunction : List Row := rows.filter fun r => r.version == .v0_17_1 && r.mode == "Debug"

-- Every version in both modes, four triples each; no line is dropped.
#guard rows.length == lines.length
#guard ZigVersion.all.all fun v => ["Debug", "ReleaseSafe"].all fun m =>
  (rows.filter fun r => r.version == v && r.mode == m).length == 4

-- The dialect's rule holds on every row, and it is `viaF32OrF64` in the Debug build of 0.17.1 alone.
#guard rows.all fun r => r.allows (model r.dialect r.a r.b r.c)
#guard rows.all fun r => (r.rule == .viaF32OrF64) == (r.version == .v0_17_1 && r.mode == "Debug")

-- The mutants: on each triple either fixed route contradicts the native build, and so would
-- `f32` for the ReleaseSafe build of 0.17.1.
#guard perFunction.length == 4
#guard perFunction.all fun r => !r.allowsOnly (.direct false) && !r.allowsOnly (.viaF64 false)
#guard (rows.filter fun r => r.version == .v0_17_1 && r.mode == "ReleaseSafe").all fun r =>
  !r.allowsOnly (.direct false)

-- A build mode that the profile does not name gets neither fixed route.
#guard ({ version := .v0_17_1, arch := "aarch64", os := "linux", backend := Target.llvmBackend,
          features := #["fp_armv8"] } : Dialect).f16MulAdd == .viaF32OrF64

-- Where the routes agree the result is that value: 1.5 * 2 + 1 = 4.
#guard rows.all fun r =>
  match (model r.dialect ⟨0x3e00#16⟩ ⟨0x4000#16⟩ ⟨0x3c00#16⟩).run with
  | some (.ok v) => v.bits == 0x4400#16
  | _ => false

end F16Debug
