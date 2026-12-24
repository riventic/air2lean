import WasmCorrespondence.V0_17_1.FloatProofs

/-!
# T05: a native theorem does not elaborate as the wasm32 one

For each class of kernel, the wasm32 statement with the native theorem as its proof is an elaboration
error (`fail_if_success`), and the wasm32 instance proves it. The statements of an exact kernel differ
only in the translation they name, so nothing but that name rejects the native theorem. The same for
wasm32-wasi against wasm32-freestanding. `check.sh` builds this module; `Proofs.meets_iff` is the
theorem that the whole contract of a 64-bit target is false of a wasm32 translation.
-/

namespace WasmCorrespondence.V0_17_1.Relabel

open Zig Zig.FAssn WasmCorrespondence WasmCorrespondence.V0_17_1 Proofs FloatProofs

/-! ## Exact -/

example (a b : BitVec 64) : Wasm32.des_time_add64 a b = pure (timeAdd 64 a b) := by
  fail_if_success exact des_time_add64_x64 a b
  fail_if_success exact des_time_add64_a64 a b
  exact des_time_add64_wasm32 a b

example (a b : BitVec 64) : Wasm32.int_divmod a b = divMod a b := by
  fail_if_success exact int_divmod_x64 a b
  exact int_divmod_wasm32 a b

example (κ : StackPos) [κ.Budgeted] (seed n : BitVec 64) :
    FTotalTriple (room κ queueRoom ⋆ unmetered) (Wasm32.des_queue_drain seed n)
      (fun r => ⟪r = queueDrain seed n⟫ ⋆ (room κ queueRoom ⋆ unmetered)) := by
  fail_if_success exact des_queue_drain_x64 κ seed n
  fail_if_success exact des_queue_drain_a64 κ seed n
  exact des_queue_drain_wasm32 κ seed n

example (a : BitVec 64) : Wasm32.f64_to_i64 a = f64ToI64 a := by
  fail_if_success exact f64_to_i64_x64 a
  exact f64_to_i64_wasm32 a

/-! ## Tolerated -/

example (a b : BitVec 64) : Wasm32.f64_arith a b = (f64Arith a b).toBits? := by
  fail_if_success exact f64_arith_x64 a b
  exact f64_arith_wasm32 a b

example (a b c : BitVec 64) : Wasm32.f32_fma a b c = f32Word (f32Fma Expected.fmaRoutine a b c) := by
  fail_if_success exact f32_fma_x64 a b c
  fail_if_success exact f32_fma_a64 a b c
  exact f32_fma_wasm32 a b c

example (a : BitVec 64) :
    Wasm32.f64_sin a = (do
      let r ← Zig.Float.libmCall Wasm32.libmImpl .sin (Zig.Float.ofBits a : Float .f64)
      r.toBits?) := by
  fail_if_success exact f64_sin_x64 a
  exact f64_sin_wasm32 a

/-! ## Target-specific -/

example : Wasm32.usize_bits = pure 32 := by
  fail_if_success exact usize_bits_x64
  exact usize_bits_wasm32

example (n : BitVec 64) : Wasm32.pw_succ n = succAt .w32 n := by
  fail_if_success exact pw_succ_x64 n
  exact pw_succ_wasm32 n

/-! ## wasm32-freestanding against wasm32-wasi -/

example (a b : BitVec 64) : Wasi.des_time_add64 a b = pure (timeAdd 64 a b) := by
  fail_if_success exact des_time_add64_wasm32 a b
  exact des_time_add64_wasi a b

end WasmCorrespondence.V0_17_1.Relabel
