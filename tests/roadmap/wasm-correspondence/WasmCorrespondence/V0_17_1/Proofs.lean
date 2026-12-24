import WasmCorrespondence.Contracts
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
`Contracts.lean` for all four at once: each field has one proof, run on every target; the event
queue's is each target's module `Queue`, one text. The theorems after it are its instances, each
about one target's generated module, which is what a claim of `relation.json` cites (a theorem is
never relabeled to another target). The float kernels are in `FloatProofs.lean`. The file of the
0.17.1 translations is written; the file of the 0.16.0 ones is it with that version's names
(`scripts/fixtures.py instance`).
-/

namespace WasmCorrespondence.V0_17_1.Proofs

open Zig Zig.FAssn WasmCorrespondence WasmCorrespondence.V0_17_1

/-- The translated targets. -/
inductive Target where
  | x64
  | a64
  | wasm32
  | wasi

/-- The pointer width of a target's profile. -/
def Target.width : Target → PtrWidth
  | .x64 | .a64 => .w64
  | .wasm32 | .wasi => .w32

/-- A target's translation. -/
def kernels : Target → Kernels
  | .x64 => ⟨X64.des_time_add32, X64.des_time_add64, X64.des_event_before, X64.des_queue_drain,
      X64.usize_bits, X64.pw_byte_count, X64.pw_succ, X64.int_mix, X64.int_divmod,
      X64.int_add_checked, X64.int_shl_exact⟩
  | .a64 => ⟨A64.des_time_add32, A64.des_time_add64, A64.des_event_before, A64.des_queue_drain,
      A64.usize_bits, A64.pw_byte_count, A64.pw_succ, A64.int_mix, A64.int_divmod,
      A64.int_add_checked, A64.int_shl_exact⟩
  | .wasm32 => ⟨Wasm32.des_time_add32, Wasm32.des_time_add64, Wasm32.des_event_before,
      Wasm32.des_queue_drain, Wasm32.usize_bits, Wasm32.pw_byte_count, Wasm32.pw_succ,
      Wasm32.int_mix, Wasm32.int_divmod, Wasm32.int_add_checked, Wasm32.int_shl_exact⟩
  | .wasi => ⟨Wasi.des_time_add32, Wasi.des_time_add64, Wasi.des_event_before,
      Wasi.des_queue_drain, Wasi.usize_bits, Wasi.pw_byte_count, Wasi.pw_succ, Wasi.int_mix,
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

/-- Every translation meets the contract at its profile's pointer width. -/
theorem meets (t : Target) : (kernels t).Meets t.width where
  queue_drain κ _ seed n := by
    cases t
    · exact X64.drain κ seed n
    · exact A64.drain κ seed n
    · exact Wasm32.drain κ seed n
    · exact Wasi.drain κ seed n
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
  usize_bits := by cases t <;> simp [kernels, Target.width, zig_run, zig_unfold] <;> rfl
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
      simp [kernels, Target.width, byteCountAt, zig_run, zig_unfold, intCast_unsigned_eq,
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
      simp [kernels, Target.width, succAt, zig_run, zig_unfold, trunc, s64, s32, c1, c2]
  int_mix := int_mix_eq t
  int_divmod := int_divmod_eq t
  int_add_checked := int_add_checked_eq t
  int_shl_exact := int_shl_exact_eq t

/-- **No contract is relabeled**: a target meets the contract of another only when their pointer
widths agree, so no native contract holds of a wasm32 translation. -/
theorem meets_iff (t t' : Target) : (kernels t).Meets t'.width ↔ t.width = t'.width :=
  ⟨fun h => (meets t).width_unique h, fun h => h ▸ meets t⟩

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
