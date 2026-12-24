import WasmCorrespondence.V0_16_0.Expected
import WasmCorrespondence.V0_16_0.Proofs
import WasmCorrespondence.V0_16_0.X64.Gen
import WasmCorrespondence.V0_16_0.A64.Gen
import WasmCorrespondence.V0_16_0.Wasm32.Gen
import WasmCorrespondence.V0_16_0.Wasi.Gen

/-!
# T05: every translation of the float kernels meets the one contract

`meets` proves the contract of `Floats.lean` for the four targets of `Proofs.lean`, with one proof
per kernel; the theorems after it are its instances, each about one target's generated module. The
translations have the float semantics of the compiled program (`--float-semantics compiler-rt`). The
file of the 0.17.1 translations is written; the file of the 0.16.0 ones is it with that version's
names (`scripts/fixtures.py instance`), and what differs between the versions is in `Expected.lean`.
-/

namespace WasmCorrespondence.V0_16_0.FloatProofs

open Zig WasmCorrespondence WasmCorrespondence.V0_16_0 Proofs

/-- A target's float profile: the `@mulAdd` of `f32` (the instruction on aarch64, this version's
`fmaf` elsewhere: baseline x86_64 has no FMA) and the `@sin` routine that the translation records. -/
def profile : Target → FloatProfile
  | .x64 => ⟨Expected.fmaRoutine, X64.libmImpl⟩
  | .a64 => ⟨.fused, A64.libmImpl⟩
  | .wasm32 => ⟨Expected.fmaRoutine, Wasm32.libmImpl⟩
  | .wasi => ⟨Expected.fmaRoutine, Wasi.libmImpl⟩

/-- A target's translation. -/
def kernels : Target → FloatKernels
  | .x64 => ⟨X64.f64_arith, X64.f64_sqrt, X64.f64_to_i64, X64.f32_fma, X64.f64_sin⟩
  | .a64 => ⟨A64.f64_arith, A64.f64_sqrt, A64.f64_to_i64, A64.f32_fma, A64.f64_sin⟩
  | .wasm32 => ⟨Wasm32.f64_arith, Wasm32.f64_sqrt, Wasm32.f64_to_i64, Wasm32.f32_fma, Wasm32.f64_sin⟩
  | .wasi => ⟨Wasi.f64_arith, Wasi.f64_sqrt, Wasi.f64_to_i64, Wasi.f32_fma, Wasi.f64_sin⟩

private theorem arith (t : Target) (a b : BitVec 64) :
    (kernels t).f64_arith a b = (f64Arith a b).toBits? := by
  -- compiler_rt's `*` and `/` on `f64` are the IEEE operations.
  have e : f64Arith a b =
      let x : Float .f64 := Zig.Float.ofBits a
      let y : Float .f64 := Zig.Float.ofBits b
      Zig.Float.sub (Zig.Float.add (Zig.Float.mulRt x y) (Zig.Float.divRt016 x y)) y := by
    simp only [f64Arith, Zig.Float.mulRt_eq_mul (fmt := .f64) (by decide),
      Zig.Float.divRt016_eq_div (fmt := .f64) (by decide)]
  rw [e]
  cases t <;> simp only [kernels, zig_run, zig_unfold] <;>
    generalize Zig.Float.toBits? _ = w <;> rcases w with _ | _ | _ <;> rfl

private theorem sqrt (t : Target) (a : BitVec 64) : (kernels t).f64_sqrt a = (f64Sqrt a).toBits? := by
  cases t <;> simp only [kernels, zig_run, zig_unfold, f64Sqrt] <;>
    generalize Zig.Float.toBits? _ = w <;> rcases w with _ | _ | _ <;> rfl

private theorem to_i64 (t : Target) (a : BitVec 64) : (kernels t).f64_to_i64 a = f64ToI64 a := by
  cases t <;> simp only [kernels, zig_run, zig_unfold, f64ToI64] <;>
    generalize Zig.Float.toInt _ _ _ _ = w <;> rcases w with _ | _ | _ <;> rfl

private theorem fma (t : Target) (a b c : BitVec 64) :
    (kernels t).f32_fma a b c = f32FmaWord (profile t).fma a b c := by
  cases t
  case a64 =>
    refine Eq.trans ?_ (f32FmaWord_fused a b c).symm
    simp only [kernels, zig_run, zig_unfold, f32Word, f32Fma, FmaRule.eval, fma_rules, trunc,
      intCast_unsigned_widen (n := FloatFmt.f32.width) _ 64 (by decide)]
    generalize Zig.Float.toBits? _ = w
    rcases w with _ | _ | _ <;> rfl
  all_goals
    rw [f32FmaWord_eq]
    change ((kernels _).f32_fma a b c).run = _
    simp [kernels, profile, Expected.fmaRoutine, zig_run, FmaRule.compute, FmaRule.call, trunc,
      intCast_unsigned_widen (n := FloatFmt.f32.width) _ 64 (by decide), StateT.run'_eq]
    rfl

private theorem sin (t : Target) (a : BitVec 64) :
    (kernels t).f64_sin a = sinCall (profile t).libm a := by
  funext m
  change ((kernels t).f64_sin a).run m = (sinCall (profile t).libm a).run m
  cases t <;> simp [kernels, profile, sinCall, zig_run, callR, callM, StateT.run'_eq]

/-- Every translation meets the contract at its float profile. -/
theorem meets (t : Target) : (kernels t).Meets (profile t) :=
  ⟨arith t, sqrt t, to_i64 t, fma t, sin t⟩

/-! ## Instances: one target's generated module each -/

theorem f64_arith_x64 (a b : BitVec 64) : X64.f64_arith a b = (f64Arith a b).toBits? :=
  (meets .x64).arith a b
theorem f64_arith_a64 (a b : BitVec 64) : A64.f64_arith a b = (f64Arith a b).toBits? :=
  (meets .a64).arith a b
theorem f64_arith_wasm32 (a b : BitVec 64) : Wasm32.f64_arith a b = (f64Arith a b).toBits? :=
  (meets .wasm32).arith a b
theorem f64_arith_wasi (a b : BitVec 64) : Wasi.f64_arith a b = (f64Arith a b).toBits? :=
  (meets .wasi).arith a b

theorem f64_sqrt_x64 (a : BitVec 64) : X64.f64_sqrt a = (f64Sqrt a).toBits? := (meets .x64).sqrt a
theorem f64_sqrt_a64 (a : BitVec 64) : A64.f64_sqrt a = (f64Sqrt a).toBits? := (meets .a64).sqrt a
theorem f64_sqrt_wasm32 (a : BitVec 64) : Wasm32.f64_sqrt a = (f64Sqrt a).toBits? :=
  (meets .wasm32).sqrt a
theorem f64_sqrt_wasi (a : BitVec 64) : Wasi.f64_sqrt a = (f64Sqrt a).toBits? := (meets .wasi).sqrt a

theorem f64_to_i64_x64 (a : BitVec 64) : X64.f64_to_i64 a = f64ToI64 a := (meets .x64).to_i64 a
theorem f64_to_i64_a64 (a : BitVec 64) : A64.f64_to_i64 a = f64ToI64 a := (meets .a64).to_i64 a
theorem f64_to_i64_wasm32 (a : BitVec 64) : Wasm32.f64_to_i64 a = f64ToI64 a :=
  (meets .wasm32).to_i64 a
theorem f64_to_i64_wasi (a : BitVec 64) : Wasi.f64_to_i64 a = f64ToI64 a := (meets .wasi).to_i64 a

theorem f32_fma_x64 (a b c : BitVec 64) :
    X64.f32_fma a b c = f32FmaWord Expected.fmaRoutine a b c := (meets .x64).fma a b c
theorem f32_fma_a64 (a b c : BitVec 64) : A64.f32_fma a b c = f32Word (f32Fma .fused a b c) :=
  ((meets .a64).fma a b c).trans (f32FmaWord_fused a b c)
theorem f32_fma_wasm32 (a b c : BitVec 64) :
    Wasm32.f32_fma a b c = f32FmaWord Expected.fmaRoutine a b c := (meets .wasm32).fma a b c
theorem f32_fma_wasi (a b c : BitVec 64) :
    Wasi.f32_fma a b c = f32FmaWord Expected.fmaRoutine a b c := (meets .wasi).fma a b c

theorem f64_sin_x64 (a : BitVec 64) :
    X64.f64_sin a = sinCall X64.libmImpl a :=
  (meets .x64).sin a
theorem f64_sin_a64 (a : BitVec 64) :
    A64.f64_sin a = sinCall A64.libmImpl a :=
  (meets .a64).sin a
theorem f64_sin_wasm32 (a : BitVec 64) :
    Wasm32.f64_sin a = sinCall Wasm32.libmImpl a :=
  (meets .wasm32).sin a
theorem f64_sin_wasi (a : BitVec 64) :
    Wasi.f64_sin a = sinCall Wasi.libmImpl a :=
  (meets .wasi).sin a

/-- wasm32's `f32_fma` has the values that x86_64's has, and aarch64's has more: it rounds once, so it
has a value for all operands whose result is not a NaN. -/
theorem f32_fma_targets :
    X64.f32_fma = Wasm32.f32_fma ∧ Wasi.f32_fma = Wasm32.f32_fma ∧ A64.f32_fma ≠ Wasm32.f32_fma :=
  ⟨((meets .x64).f32_fma_eq_iff (meets .wasm32)).mpr rfl,
    ((meets .wasi).f32_fma_eq_iff (meets .wasm32)).mpr rfl,
    fun h => absurd (((meets .a64).f32_fma_eq_iff (meets .wasm32)).mp h) (by decide)⟩

end WasmCorrespondence.V0_16_0.FloatProofs
