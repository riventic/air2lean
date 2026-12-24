import ZigLean.Float
import Air2Lean.Air.Dialect

/-!
# The `f16` `@mulAdd` rule against the native rows of a Debug and a ReleaseSafe build

`expected/f16.txt` has the rows of `f16_debug.zig` on aarch64-linux without `fullfp16`
(`f16_native.sh`): `<zig> <mode> <a> <b> <c> <plain> <besideShlSat>`. For each row, the model's
result under the rule of that build's dialect (`Air2Lean.Dialect.f16MulAdd`) must allow the results
of both functions: a value is both of them, `.unspecified` allows any.

The mutants are the two rules that a Zig 0.17.1 Debug build could wrongly get. Every one of the four
operand triples must reject `viaF32` (`besideShlSat` rounds through `f64`) and `viaF64` (`plain`
rounds through `f32`).

Run from the repository root: `lake env lean tests/roadmap/mul-add-lowering/F16Debug.lean`.
-/

open Air2Lean

namespace F16Debug

/-- The value of the term that the translator emits on aarch64 (`FCtx.mulAddExpr`); `none` is
`.unspecified`. `test_mul_add.py` checks the emitted terms. -/
def model (rule : F16MulAdd) (a b c : Zig.Float .f16) : Option (Zig.Float .f16) :=
  let wide (x : Zig.Float .f16) : Zig.Float .f64 := Zig.Float.conv .f64 x
  match rule with
  | .fused => some (Zig.Float.fmaFused a b c)
  | .viaF32 => some (Zig.Float.fma a b c)
  | .viaF64 _ => some (Zig.Float.conv .f16 (Zig.Float.fmaFused (wide a) (wide b) (wide c)))
  | .viaF64MulAdd => some (Zig.Float.conv .f16 (Zig.Float.add (Zig.Float.mul (wide a) (wide b)) (wide c)))
  | .viaF32OrF64 => match (Zig.Float.fmaF16Either a b c).run with
    | some (.ok r) => some r
    | _ => none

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

/-- The rule of the row's build. -/
def Row.rule (r : Row) : F16MulAdd :=
  ({ version := r.version, arch := "aarch64", os := "linux", backend := Target.llvmBackend,
     buildMode := r.mode, features := #["fp_armv8"] } : Dialect).f16MulAdd

/-- The model's result under `rule` allows both native results. -/
def Row.allows (r : Row) (rule : F16MulAdd) : Bool :=
  (model rule r.a r.b r.c).all fun x => x == r.plain && x == r.beside

def perFunction : List Row := rows.filter fun r => r.version == .v0_17_1 && r.mode == "Debug"

-- Every version in both modes, four triples each; no line is dropped.
#guard rows.length == lines.length
#guard ZigVersion.all.all fun v => ["Debug", "ReleaseSafe"].all fun m =>
  (rows.filter fun r => r.version == v && r.mode == m).length == 4

-- The dialect's rule holds on every row, and it is `viaF32OrF64` in the Debug build of 0.17.1 alone.
#guard rows.all fun r => r.allows r.rule
#guard rows.all fun r => (r.rule == .viaF32OrF64) == (r.version == .v0_17_1 && r.mode == "Debug")

-- The mutants: on each triple either fixed route contradicts the native build, and so would
-- `viaF32` for the ReleaseSafe build of 0.17.1.
#guard perFunction.length == 4
#guard perFunction.all fun r => !r.allows .viaF32 && !r.allows (.viaF64 false)
#guard (rows.filter fun r => r.version == .v0_17_1 && r.mode == "ReleaseSafe").all fun r =>
  !r.allows .viaF32

-- A build mode that the profile does not name gets neither fixed route.
#guard ({ version := .v0_17_1, arch := "aarch64", os := "linux", backend := Target.llvmBackend,
          features := #["fp_armv8"] } : Dialect).f16MulAdd == .viaF32OrF64

-- Where the two routes agree the result is that value: 1.5 * 2 + 1 = 4.
#guard model .viaF32OrF64 (Zig.Float.ofBits 0x3e00#16) (Zig.Float.ofBits 0x4000#16) (Zig.Float.ofBits 0x3c00#16)
  == some (Zig.Float.ofBits 0x4400#16)

end F16Debug
