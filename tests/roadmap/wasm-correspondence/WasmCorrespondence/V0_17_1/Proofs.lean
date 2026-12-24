import WasmCorrespondence.Contracts
import WasmCorrespondence.V0_17_1.Expected
import WasmCorrespondence.V0_17_1.X64.Gen
import WasmCorrespondence.V0_17_1.A64.Gen
import WasmCorrespondence.V0_17_1.Wasm32.Gen
import WasmCorrespondence.V0_17_1.Wasi.Gen
import WasmCorrespondence.V0_17_1.X64.Queue
import WasmCorrespondence.V0_17_1.A64.Queue
import WasmCorrespondence.V0_17_1.Wasm32.Queue
import WasmCorrespondence.V0_17_1.Wasi.Queue

/-!
# T05: every translation of the kernels meets the one contract

`kernels.zig` translated from its x86_64-linux, aarch64-macos, wasm32-freestanding and
wasm32-wasi exports by one Zig version (`check.sh`). `meets` proves the contract of
`Contracts.lean` for all four at once: each field has one proof, run on every target; the queue's is
the module `Queue` of each target, one text. The theorems after it are its instances, each about one
target's generated module, which is what a claim of `relation.json` cites (a theorem is never
relabeled to another target). The file of the 0.17.1 translations is written; the file of the 0.16.0
ones is it with that version's names (`scripts/fixtures.py instance`), and what differs between the
versions is in `Expected.lean`.
-/

namespace WasmCorrespondence.V0_17_1.Proofs

open Zig Zig.FAssn WasmCorrespondence WasmCorrespondence.V0_17_1

/-- The translated targets. -/
inductive Target where
  | x64
  | a64
  | wasm32
  | wasi

/-- A target's profile: the pointer width, the `@mulAdd` of `f32` (the instruction on aarch64, this
version's `fmaf` elsewhere: baseline x86_64 has no FMA) and the `@sin` routine that the translation
records. -/
def Target.profile : Target → Profile
  | .x64 => ⟨.w64, Expected.fmaRoutine, X64.libmImpl⟩
  | .a64 => ⟨.w64, .fused, A64.libmImpl⟩
  | .wasm32 => ⟨.w32, Expected.fmaRoutine, Wasm32.libmImpl⟩
  | .wasi => ⟨.w32, Expected.fmaRoutine, Wasi.libmImpl⟩

/-- A target's translation. -/
def kernels : Target → Kernels
  | .x64 => ⟨X64.des_time_add32, X64.des_time_add64, X64.des_event_before, X64.des_queue_drain,
      X64.f64_arith, X64.f64_sqrt, X64.f64_to_i64, X64.f32_fma, X64.f64_sin, X64.usize_bits,
      X64.pw_byte_count, X64.pw_succ, X64.int_mix, X64.int_divmod, X64.int_add_checked,
      X64.int_shl_exact⟩
  | .a64 => ⟨A64.des_time_add32, A64.des_time_add64, A64.des_event_before, A64.des_queue_drain,
      A64.f64_arith, A64.f64_sqrt, A64.f64_to_i64, A64.f32_fma, A64.f64_sin, A64.usize_bits,
      A64.pw_byte_count, A64.pw_succ, A64.int_mix, A64.int_divmod, A64.int_add_checked,
      A64.int_shl_exact⟩
  | .wasm32 => ⟨Wasm32.des_time_add32, Wasm32.des_time_add64, Wasm32.des_event_before,
      Wasm32.des_queue_drain, Wasm32.f64_arith, Wasm32.f64_sqrt, Wasm32.f64_to_i64, Wasm32.f32_fma,
      Wasm32.f64_sin, Wasm32.usize_bits, Wasm32.pw_byte_count, Wasm32.pw_succ, Wasm32.int_mix,
      Wasm32.int_divmod, Wasm32.int_add_checked, Wasm32.int_shl_exact⟩
  | .wasi => ⟨Wasi.des_time_add32, Wasi.des_time_add64, Wasi.des_event_before,
      Wasi.des_queue_drain, Wasi.f64_arith, Wasi.f64_sqrt, Wasi.f64_to_i64, Wasi.f32_fma,
      Wasi.f64_sin, Wasi.usize_bits, Wasi.pw_byte_count, Wasi.pw_succ, Wasi.int_mix,
      Wasi.int_divmod, Wasi.int_add_checked, Wasi.int_shl_exact⟩

/-! ## The integer kernels, one theorem each for every target -/

set_option maxRecDepth 20000 in
theorem int_mix_eq (t : Target) (a b : BitVec 64) : (kernels t).int_mix a b = pure (intMix a b) := by
  -- The 128-bit product does not overflow, and the rotate count is `b % 64`.
  have hm : ¬ 2 ^ 128 ≤ a.toNat * b.toNat := by
    have := Nat.mul_lt_mul'' a.isLt b.isLt
    rw [← Nat.pow_add] at this
    exact Nat.not_le.mpr this
  -- `std.math.rotl`'s count: `b % 64` through `u7`, `u16` and `u6`.
  have hb : b.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have hr : (BitVec.setWidth 6 (BitVec.setWidth 16 (BitVec.setWidth 7 (b % 64#64)) % 64#16)).toNat =
      b.toNat % 64 := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]
    omega
  -- `Zig.rem` by the literal, stated once: unfolding it inside the walk leaves the kernel a
  -- divisor test it times out on.
  have er : Zig.rem false b (64 : BitVec 64) = pure (b % 64) := by
    simp only [Zig.rem, show (64 : BitVec 64) ≠ 0 by decide, Bool.false_eq_true, ↓reduceIte]
    rfl
  cases t <;>
    simp only [kernels, X64.int_mix, A64.int_mix, Wasm32.int_mix, Wasi.int_mix, er] <;>
    simp [zig_run, zig_unfold, hm, Zig.mul, BitVec.umulOverflow, trunc, intCast_unsigned_eq,
      BitVec.ofNat_toNat, Zig.mod, hb, shl_or_shr_neg_eq_rotateLeft, hr] <;>
    simp [intMix, shl, shr, addWrap, subWrap, mulWrap]

theorem int_divmod_eq (t : Target) (a b : BitVec 64) : (kernels t).int_divmod a b = divMod a b := by
  have intMin64 : BitVec.intMin 64 = 9223372036854775808#64 := by decide
  have allOnes64 : BitVec.allOnes 64 = 18446744073709551615#64 := by decide
  cases t <;> by_cases h1 : a = 9223372036854775808#64 <;> by_cases h2 : b = -1 <;>
    by_cases h3 : b = 0 <;>
    simp_all [kernels, zig_run, zig_unfold, divMod, divTrunc, Zig.mod, remOverflows,
      BitVec.sdivOverflow_eq] <;> rfl

theorem int_add_checked_eq (t : Target) (a b : BitVec 64) :
    (kernels t).int_add_checked a b = addChecked a b := by
  cases t <;> by_cases h : 2 ^ 64 ≤ a.toNat + b.toNat <;>
    simp [kernels, zig_run, zig_unfold, addChecked, h] <;> rfl

theorem int_shl_exact_eq (t : Target) (a b : BitVec 64) :
    (kernels t).int_shl_exact a b = shlExact b := by
  by_cases h : b.toNat < 64
  · have h' : ¬ 64 ≤ b.toNat := by omega
    cases t <;> simp [kernels, zig_run, zig_unfold, shlExact, intCast_unsigned_eq, h, h']
  · have h' : 64 ≤ b.toNat := by omega
    cases t <;> simp [kernels, zig_run, zig_unfold, shlExact, intCast_unsigned_eq, h, h'] <;> rfl

/-! ## The float kernels, one theorem each for every target -/

theorem f64_arith_eq (t : Target) (a b : BitVec 64) :
    (kernels t).f64_arith a b = (f64Arith a b).toBits? := by
  cases t <;>
    simp only [kernels, zig_run, zig_unfold, f64Arith, Float.toBits?,
      Float.mulRt_eq_mul (fmt := .f64) (by decide), Float.divRt016_eq_div (fmt := .f64) (by decide)] <;>
    split <;> rfl

theorem f64_sqrt_eq (t : Target) (a : BitVec 64) :
    (kernels t).f64_sqrt a = (f64Sqrt a).toBits? := by
  cases t <;> simp only [kernels, zig_run, zig_unfold, f64Sqrt, Float.toBits?] <;> split <;> rfl

theorem f64_to_i64_eq (t : Target) (a : BitVec 64) : (kernels t).f64_to_i64 a = f64ToI64 a := by
  cases t <;> simp [kernels, zig_run, zig_unfold, f64ToI64]

theorem f32_fma_eq (t : Target) (a b c : BitVec 64) :
    (kernels t).f32_fma a b c = f32Word (f32Fma t.profile.fma a b c) := by
  cases t <;>
    simp only [kernels, Target.profile, Expected.fmaRoutine, zig_run, zig_unfold, f32Word, f32Fma,
      FmaRule.eval, Float.toBits?, trunc] <;> split <;> rfl

theorem f64_sin_eq (t : Target) (a : BitVec 64) :
    (kernels t).f64_sin a =
      (Float.libm t.profile.libm .sin (Float.ofBits a : Float .f64)).toBits? := by
  cases t <;> simp only [kernels, Target.profile, zig_run, zig_unfold, Float.toBits?] <;> split <;> rfl

/-- Every translation meets the contract at its profile. -/
theorem meets (t : Target) : (kernels t).Meets t.profile where
  queue_drain κ _ seed n := by
    cases t
    · exact X64.drain κ seed n
    · exact A64.drain κ seed n
    · exact Wasm32.drain κ seed n
    · exact Wasi.drain κ seed n
  f64_arith := f64_arith_eq t
  f64_sqrt := f64_sqrt_eq t
  f64_to_i64 := f64_to_i64_eq t
  f32_fma := f32_fma_eq t
  f64_sin := f64_sin_eq t
  time_add32 a b := by
    cases t <;>
      rcases addWithOverflow_max_cases (a.setWidth 32) (b.setWidth 32) 4294967295#32 (by decide)
        with h | h | h <;>
      simp [kernels, zig_run, zig_unfold, timeAdd, trunc, isNonErr, isErr, unwrapPayload,
        unwrapErr, h] <;> rfl
  time_add64 a b := by
    cases t <;>
      rcases addWithOverflow_max_cases a b 18446744073709551615#64 (by decide) with h | h | h <;>
      simp [kernels, zig_run, zig_unfold, timeAdd, isNonErr, isErr, unwrapPayload, unwrapErr,
        h] <;> rfl
  event_before t1 s1 t2 s2 := by
    cases t <;> by_cases h1 : t1.toNat < t2.toNat <;> by_cases h2 : t1 = t2 <;>
      by_cases h3 : s1.toNat % 2 ^ 32 < s2.toNat % 2 ^ 32 <;>
      simp [kernels, zig_run, zig_unfold, eventBefore, trunc, h1, h2, h3]
  usize_bits := by cases t <;> simp [kernels, Target.profile,zig_run, zig_unfold] <;> rfl
  pw_byte_count n := by
    -- The product as each width's translation computes it, where it fits.
    have e64 : n * 4#64 = BitVec.ofNat 64 (4 * n.toNat) := by bv_omega
    have e32 : 4 * n.toNat < 4294967296 →
        BitVec.setWidth 64 (BitVec.setWidth 32 n * 4#32) = BitVec.ofNat 64 (4 * n.toNat) := by
      intro h; bv_omega
    have hn : ¬ 18446744073709551616 ≤ n.toNat := by have := n.isLt; omega
    -- Every test of the translations (`std.math.cast`, `@mulWithOverflow`) and of the contract,
    -- in terms of three: `n` fits 32 bits, `4 * n` fits 32 bits, `4 * n` fits 64 bits.
    have g1 : 4294967295 < n.toNat ↔ ¬ n.toNat < 4294967296 := by omega
    have g2 : 4294967296 ≤ n.toNat ↔ ¬ n.toNat < 4294967296 := by omega
    have g3 : 4294967296 ≤ 4 * n.toNat ↔ ¬ 4 * n.toNat < 4294967296 := by omega
    have g4 : 18446744073709551616 ≤ 4 * n.toNat ↔ ¬ 4 * n.toNat < 18446744073709551616 := by
      omega
    have g5 : n.toNat * 4 < 18446744073709551616 ↔ 4 * n.toNat < 18446744073709551616 := by omega
    have g6 : n.toNat < 4294967296 →
        (n.toNat % 4294967296 * 4 < 4294967296 ↔ 4 * n.toNat < 4294967296) := by
      intro h; rw [Nat.mod_eq_of_lt h]; omega
    cases t <;> by_cases a : n.toNat < 4294967296 <;> by_cases b : 4 * n.toNat < 4294967296 <;>
      by_cases c : 4 * n.toNat < 18446744073709551616 <;>
      simp [kernels, Target.profile,byteCountAt, zig_run, zig_unfold, intCast_unsigned_eq,
        mulWithOverflow_unsigned, optPayload, e64, e32, hn, g1, g2, g3, g4, g5, g6, a, b, c] <;>
      omega
  pw_succ n := by
    -- The increment as each width's translation computes it, where it fits.
    have s64 : n + 1#64 = BitVec.ofNat 64 (n.toNat + 1) := by bv_omega
    have s32 : ¬ 4294967295 ≤ n.toNat % 4294967296 →
        BitVec.setWidth 64 (BitVec.setWidth 32 n + 1#32) =
          BitVec.ofNat 64 (n.toNat % 4294967296 + 1) := by
      intro h; bv_omega
    cases t <;> by_cases c1 : 18446744073709551615 ≤ n.toNat <;>
      by_cases c2 : 4294967295 ≤ n.toNat % 4294967296 <;>
      simp [kernels, Target.profile,succAt, zig_run, zig_unfold, trunc, s64, s32, c1, c2]
  int_mix := int_mix_eq t
  int_divmod := int_divmod_eq t
  int_add_checked := int_add_checked_eq t
  int_shl_exact := int_shl_exact_eq t

/-- **No native contract holds of a wasm32 translation**, and no wasm32 one of a native translation. -/
theorem not_relabeled :
    ¬ (kernels .wasm32).Meets Target.x64.profile ∧ ¬ (kernels .wasm32).Meets Target.a64.profile ∧
      ¬ (kernels .wasi).Meets Target.x64.profile ∧ ¬ (kernels .wasi).Meets Target.a64.profile ∧
      ¬ (kernels .x64).Meets Target.wasm32.profile ∧ ¬ (kernels .a64).Meets Target.wasm32.profile := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    exact absurd ((meets _).profile_unique h).1 (by decide)

/-! ## Instances: one target's generated module each -/

theorem des_time_add32_x64 (a b : BitVec 64) : X64.des_time_add32 a b = pure (timeAdd 32 a b) :=
  (meets .x64).time_add32 a b
theorem des_time_add32_a64 (a b : BitVec 64) : A64.des_time_add32 a b = pure (timeAdd 32 a b) :=
  (meets .a64).time_add32 a b
theorem des_time_add32_wasm32 (a b : BitVec 64) :
    Wasm32.des_time_add32 a b = pure (timeAdd 32 a b) := (meets .wasm32).time_add32 a b
theorem des_time_add32_wasi (a b : BitVec 64) : Wasi.des_time_add32 a b = pure (timeAdd 32 a b) :=
  (meets .wasi).time_add32 a b

theorem des_time_add64_x64 (a b : BitVec 64) : X64.des_time_add64 a b = pure (timeAdd 64 a b) :=
  (meets .x64).time_add64 a b
theorem des_time_add64_a64 (a b : BitVec 64) : A64.des_time_add64 a b = pure (timeAdd 64 a b) :=
  (meets .a64).time_add64 a b
theorem des_time_add64_wasm32 (a b : BitVec 64) :
    Wasm32.des_time_add64 a b = pure (timeAdd 64 a b) := (meets .wasm32).time_add64 a b
theorem des_time_add64_wasi (a b : BitVec 64) : Wasi.des_time_add64 a b = pure (timeAdd 64 a b) :=
  (meets .wasi).time_add64 a b

theorem des_event_before_x64 (t1 s1 t2 s2 : BitVec 64) :
    X64.des_event_before t1 s1 t2 s2 = pure (eventBefore t1 s1 t2 s2) :=
  (meets .x64).event_before t1 s1 t2 s2
theorem des_event_before_a64 (t1 s1 t2 s2 : BitVec 64) :
    A64.des_event_before t1 s1 t2 s2 = pure (eventBefore t1 s1 t2 s2) :=
  (meets .a64).event_before t1 s1 t2 s2
theorem des_event_before_wasm32 (t1 s1 t2 s2 : BitVec 64) :
    Wasm32.des_event_before t1 s1 t2 s2 = pure (eventBefore t1 s1 t2 s2) :=
  (meets .wasm32).event_before t1 s1 t2 s2
theorem des_event_before_wasi (t1 s1 t2 s2 : BitVec 64) :
    Wasi.des_event_before t1 s1 t2 s2 = pure (eventBefore t1 s1 t2 s2) :=
  (meets .wasi).event_before t1 s1 t2 s2

theorem des_queue_drain_x64 (κ : StackPos) [κ.Budgeted] (seed n : BitVec 64) :
    FTotalTriple (room κ queueRoom ⋆ unmetered) (X64.des_queue_drain seed n)
      (fun r => ⟪r = queueDrain seed n⟫ ⋆ (room κ queueRoom ⋆ unmetered)) :=
  (meets .x64).queue_drain κ seed n
theorem des_queue_drain_a64 (κ : StackPos) [κ.Budgeted] (seed n : BitVec 64) :
    FTotalTriple (room κ queueRoom ⋆ unmetered) (A64.des_queue_drain seed n)
      (fun r => ⟪r = queueDrain seed n⟫ ⋆ (room κ queueRoom ⋆ unmetered)) :=
  (meets .a64).queue_drain κ seed n
theorem des_queue_drain_wasm32 (κ : StackPos) [κ.Budgeted] (seed n : BitVec 64) :
    FTotalTriple (room κ queueRoom ⋆ unmetered) (Wasm32.des_queue_drain seed n)
      (fun r => ⟪r = queueDrain seed n⟫ ⋆ (room κ queueRoom ⋆ unmetered)) :=
  (meets .wasm32).queue_drain κ seed n
theorem des_queue_drain_wasi (κ : StackPos) [κ.Budgeted] (seed n : BitVec 64) :
    FTotalTriple (room κ queueRoom ⋆ unmetered) (Wasi.des_queue_drain seed n)
      (fun r => ⟪r = queueDrain seed n⟫ ⋆ (room κ queueRoom ⋆ unmetered)) :=
  (meets .wasi).queue_drain κ seed n

theorem f64_arith_x64 (a b : BitVec 64) : X64.f64_arith a b = (f64Arith a b).toBits? :=
  (meets .x64).f64_arith a b
theorem f64_arith_a64 (a b : BitVec 64) : A64.f64_arith a b = (f64Arith a b).toBits? :=
  (meets .a64).f64_arith a b
theorem f64_arith_wasm32 (a b : BitVec 64) : Wasm32.f64_arith a b = (f64Arith a b).toBits? :=
  (meets .wasm32).f64_arith a b
theorem f64_arith_wasi (a b : BitVec 64) : Wasi.f64_arith a b = (f64Arith a b).toBits? :=
  (meets .wasi).f64_arith a b

theorem f64_sqrt_x64 (a : BitVec 64) : X64.f64_sqrt a = (f64Sqrt a).toBits? := (meets .x64).f64_sqrt a
theorem f64_sqrt_a64 (a : BitVec 64) : A64.f64_sqrt a = (f64Sqrt a).toBits? := (meets .a64).f64_sqrt a
theorem f64_sqrt_wasm32 (a : BitVec 64) : Wasm32.f64_sqrt a = (f64Sqrt a).toBits? :=
  (meets .wasm32).f64_sqrt a
theorem f64_sqrt_wasi (a : BitVec 64) : Wasi.f64_sqrt a = (f64Sqrt a).toBits? :=
  (meets .wasi).f64_sqrt a

theorem f64_to_i64_x64 (a : BitVec 64) : X64.f64_to_i64 a = f64ToI64 a := (meets .x64).f64_to_i64 a
theorem f64_to_i64_a64 (a : BitVec 64) : A64.f64_to_i64 a = f64ToI64 a := (meets .a64).f64_to_i64 a
theorem f64_to_i64_wasm32 (a : BitVec 64) : Wasm32.f64_to_i64 a = f64ToI64 a :=
  (meets .wasm32).f64_to_i64 a
theorem f64_to_i64_wasi (a : BitVec 64) : Wasi.f64_to_i64 a = f64ToI64 a :=
  (meets .wasi).f64_to_i64 a

theorem f32_fma_x64 (a b c : BitVec 64) :
    X64.f32_fma a b c = f32Word (f32Fma Expected.fmaRoutine a b c) := (meets .x64).f32_fma a b c
theorem f32_fma_a64 (a b c : BitVec 64) : A64.f32_fma a b c = f32Word (f32Fma .fused a b c) :=
  (meets .a64).f32_fma a b c
theorem f32_fma_wasm32 (a b c : BitVec 64) :
    Wasm32.f32_fma a b c = f32Word (f32Fma Expected.fmaRoutine a b c) := (meets .wasm32).f32_fma a b c
theorem f32_fma_wasi (a b c : BitVec 64) :
    Wasi.f32_fma a b c = f32Word (f32Fma Expected.fmaRoutine a b c) := (meets .wasi).f32_fma a b c

theorem f64_sin_x64 (a : BitVec 64) :
    X64.f64_sin a = (Float.libm X64.libmImpl .sin (Float.ofBits a : Float .f64)).toBits? :=
  (meets .x64).f64_sin a
theorem f64_sin_a64 (a : BitVec 64) :
    A64.f64_sin a = (Float.libm A64.libmImpl .sin (Float.ofBits a : Float .f64)).toBits? :=
  (meets .a64).f64_sin a
theorem f64_sin_wasm32 (a : BitVec 64) :
    Wasm32.f64_sin a = (Float.libm Wasm32.libmImpl .sin (Float.ofBits a : Float .f64)).toBits? :=
  (meets .wasm32).f64_sin a
theorem f64_sin_wasi (a : BitVec 64) :
    Wasi.f64_sin a = (Float.libm Wasi.libmImpl .sin (Float.ofBits a : Float .f64)).toBits? :=
  (meets .wasi).f64_sin a

/-- wasm32 computes `f32_fma` as x86_64 does, and not as aarch64 does: there only the tolerance
`Kernels.Meets.f32_fma_tolerated` relates them. -/
theorem f32_fma_targets :
    X64.f32_fma = Wasm32.f32_fma ∧ Wasi.f32_fma = Wasm32.f32_fma ∧ A64.f32_fma ≠ Wasm32.f32_fma :=
  ⟨((meets .x64).f32_fma_eq_iff (meets .wasm32)).mpr rfl,
    ((meets .wasi).f32_fma_eq_iff (meets .wasm32)).mpr rfl,
    fun h => absurd (((meets .a64).f32_fma_eq_iff (meets .wasm32)).mp h) (by decide)⟩

theorem usize_bits_x64 : X64.usize_bits = pure 64 := (meets .x64).usize_bits
theorem usize_bits_a64 : A64.usize_bits = pure 64 := (meets .a64).usize_bits
theorem usize_bits_wasm32 : Wasm32.usize_bits = pure 32 := (meets .wasm32).usize_bits
theorem usize_bits_wasi : Wasi.usize_bits = pure 32 := (meets .wasi).usize_bits

theorem pw_byte_count_x64 (n : BitVec 64) : X64.pw_byte_count n = pure (byteCountAt .w64 n) :=
  (meets .x64).pw_byte_count n
theorem pw_byte_count_a64 (n : BitVec 64) : A64.pw_byte_count n = pure (byteCountAt .w64 n) :=
  (meets .a64).pw_byte_count n
theorem pw_byte_count_wasm32 (n : BitVec 64) :
    Wasm32.pw_byte_count n = pure (byteCountAt .w32 n) := (meets .wasm32).pw_byte_count n
theorem pw_byte_count_wasi (n : BitVec 64) : Wasi.pw_byte_count n = pure (byteCountAt .w32 n) :=
  (meets .wasi).pw_byte_count n

theorem pw_succ_x64 (n : BitVec 64) : X64.pw_succ n = succAt .w64 n := (meets .x64).pw_succ n
theorem pw_succ_a64 (n : BitVec 64) : A64.pw_succ n = succAt .w64 n := (meets .a64).pw_succ n
theorem pw_succ_wasm32 (n : BitVec 64) : Wasm32.pw_succ n = succAt .w32 n :=
  (meets .wasm32).pw_succ n
theorem pw_succ_wasi (n : BitVec 64) : Wasi.pw_succ n = succAt .w32 n := (meets .wasi).pw_succ n

theorem int_mix_x64 (a b : BitVec 64) : X64.int_mix a b = pure (intMix a b) :=
  (meets .x64).int_mix a b
theorem int_mix_a64 (a b : BitVec 64) : A64.int_mix a b = pure (intMix a b) :=
  (meets .a64).int_mix a b
theorem int_mix_wasm32 (a b : BitVec 64) : Wasm32.int_mix a b = pure (intMix a b) :=
  (meets .wasm32).int_mix a b
theorem int_mix_wasi (a b : BitVec 64) : Wasi.int_mix a b = pure (intMix a b) :=
  (meets .wasi).int_mix a b

theorem int_divmod_x64 (a b : BitVec 64) : X64.int_divmod a b = divMod a b :=
  (meets .x64).int_divmod a b
theorem int_divmod_a64 (a b : BitVec 64) : A64.int_divmod a b = divMod a b :=
  (meets .a64).int_divmod a b
theorem int_divmod_wasm32 (a b : BitVec 64) : Wasm32.int_divmod a b = divMod a b :=
  (meets .wasm32).int_divmod a b
theorem int_divmod_wasi (a b : BitVec 64) : Wasi.int_divmod a b = divMod a b :=
  (meets .wasi).int_divmod a b

theorem int_add_checked_x64 (a b : BitVec 64) : X64.int_add_checked a b = addChecked a b :=
  (meets .x64).int_add_checked a b
theorem int_add_checked_a64 (a b : BitVec 64) : A64.int_add_checked a b = addChecked a b :=
  (meets .a64).int_add_checked a b
theorem int_add_checked_wasm32 (a b : BitVec 64) : Wasm32.int_add_checked a b = addChecked a b :=
  (meets .wasm32).int_add_checked a b
theorem int_add_checked_wasi (a b : BitVec 64) : Wasi.int_add_checked a b = addChecked a b :=
  (meets .wasi).int_add_checked a b

theorem int_shl_exact_x64 (a b : BitVec 64) : X64.int_shl_exact a b = shlExact b :=
  (meets .x64).int_shl_exact a b
theorem int_shl_exact_a64 (a b : BitVec 64) : A64.int_shl_exact a b = shlExact b :=
  (meets .a64).int_shl_exact a b
theorem int_shl_exact_wasm32 (a b : BitVec 64) : Wasm32.int_shl_exact a b = shlExact b :=
  (meets .wasm32).int_shl_exact a b
theorem int_shl_exact_wasi (a b : BitVec 64) : Wasi.int_shl_exact a b = shlExact b :=
  (meets .wasi).int_shl_exact a b

end WasmCorrespondence.V0_17_1.Proofs
