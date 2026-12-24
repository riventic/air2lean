import ZigLean.Mem.WidthLemmas
import ZigLean.Bit
import ZigLean.Permutation
import ZigLean.Sep.Fsym.AutoAll
import WasmCorrespondence.Queue

/-!
# T05: the contracts of the DES, integer and pointer-width kernels, stated once for every target

`kernels.zig` is translated once per target profile (`check.sh`): x86_64-linux, aarch64-macos,
wasm32-freestanding and wasm32-wasi. A `Kernels` value is one such translation, and
`Kernels.Meets k w` is the contract of a translation `k` for a profile of pointer width `w`.
It is stated here once, without naming a target, and what follows from it is proved once
(`Kernels.Meets.exact_agree`, `Kernels.Meets.des_queue_drain_agree`,
`Kernels.Meets.usize_bits_eq_iff`, the `timeAdd` and `eventBefore` facts). `V0_17_1/Proofs.lean`
proves that each translation meets it at its profile's width; the statements about one target's
generated module are instances. The float kernels have a contract of their own (`Floats.lean`).

The classes are those of `relation.json` (docs/research/T05.md): the contract of an **exact**
kernel does not mention `w`, so two translations that meet the contract are equal on it whatever
their targets (the event queue, which uses memory: both runs return one value); the contract of a
**target-specific** kernel (`usize_bits`) is a function of `w`.
-/

namespace WasmCorrespondence

open Zig Zig.FAssn

/-- The translations of the kernels of `kernels.zig` for one target profile, the float kernels
apart (`FloatKernels`). Every export maps `u64` words to a `u64` word. -/
structure Kernels where
  des_time_add32 : BitVec 64 → BitVec 64 → Result (BitVec 64)
  des_time_add64 : BitVec 64 → BitVec 64 → Result (BitVec 64)
  des_event_before : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Result (BitVec 64)
  des_queue_drain : BitVec 64 → BitVec 64 → MemM (BitVec 64)
  usize_bits : Result (BitVec 64)
  pw_byte_count : BitVec 64 → Result (BitVec 64)
  pw_succ : BitVec 64 → Result (BitVec 64)
  int_mix : BitVec 64 → BitVec 64 → Result (BitVec 64)
  int_divmod : BitVec 64 → BitVec 64 → Result (BitVec 64)
  int_add_checked : BitVec 64 → BitVec 64 → Result (BitVec 64)
  int_shl_exact : BitVec 64 → BitVec 64 → Result (BitVec 64)

/-- Flow's `addDuration` rule at `n` bits on operands truncated to `n` bits: the sum, or
`maxInt(u64)` (the kernels' `none`) when it overflows `n` bits or is the reserved `2 ^ n - 1`. -/
def timeAdd (n : Nat) (a b : BitVec 64) : BitVec 64 :=
  ((addBelowMaxOpt (a.setWidth n) (b.setWidth n)).map (·.setWidth 64)).getD (-1)

/-- The event order: the earlier time first, then the lower 32-bit sequence number. -/
def eventBefore (t1 s1 t2 s2 : BitVec 64) : BitVec 64 :=
  if t1.toNat < t2.toNat ∨ (t1 = t2 ∧ s1.toNat % 2 ^ 32 < s2.toNat % 2 ^ 32) then 1 else 0

/-- `pointer_width.byteCount` (T02) on a `u64` at pointer width `w`: `maxInt(u64)` (the kernels'
`none`) when `n` does not fit a `usize` or `4 * n` overflows it, else `4 * n`. -/
def byteCountAt (w : PtrWidth) (n : BitVec 64) : BitVec 64 :=
  if w.bound ≤ n.toNat ∨ w.bound ≤ 4 * n.toNat then -1 else BitVec.ofNat 64 (4 * n.toNat)

/-- `pointer_width.succ` (T02) on a `u64` truncated to a `usize` of width `w`: the checked
increment, which overflows at `maxInt(usize)`. -/
def succAt (w : PtrWidth) (n : BitVec 64) : Result (BitVec 64) :=
  if w.bound ≤ n.toNat % w.bound + 1 then throw .overflow
  else pure (BitVec.ofNat 64 (n.toNat % w.bound + 1))

/-- `int_mix`: the high half of the 128-bit product, a rotate, `@clz`/`@ctz`/`@popCount`
(`u7` results), `@byteSwap` of the low 32 and 16 bits and `@bitReverse`, combined with wrapping
`u64` arithmetic. The builtins are the library's model (`ZigLean/Bit`, `ZigLean/Permutation`),
which the translation calls too; the native and wasm32 records check that model. -/
def intMix (a b : BitVec 64) : BitVec 64 :=
  let r0 := ((a.setWidth 128 * b.setWidth 128) >>> 64).setWidth 64
  let r1 := r0 ^^^ (a.rotateLeft (b.toNat % 64) + b * 0x9e3779b97f4a7c15#64)
  let r2 := r1 + ((clz 7 a).setWidth 64 ||| (ctz 7 b).setWidth 64 <<< 8 |||
    (popcount 7 (a ^^^ b)).setWidth 64 <<< 16)
  let r3 := r2 ^^^ ((byteSwap (a.setWidth 32)).setWidth 64 <<< 24 ^^^ bitReverse b)
  r3 - (byteSwap (b.setWidth 16)).setWidth 64 * (a.setWidth 7).setWidth 64

/-- `int_divmod` on `i64`: `@divTrunc(a, b) *% 31 +% @mod(a, b)`. `minInt / -1` is the
`integerOverflow` panic and a zero divisor the `divisionByZero` panic (the two cases are
disjoint). -/
def divMod (a b : BitVec 64) : Result (BitVec 64) :=
  if a = BitVec.intMin 64 ∧ b = -1 then throw .overflow
  else if b = 0 then throw .divByZero
  else pure (a.sdiv b * 31 + a.smod b)

/-- `int_add_checked`: the `u64` sum; an overflow is the `integerOverflow` panic. -/
def addChecked (a b : BitVec 64) : Result (BitVec 64) :=
  if 2 ^ 64 ≤ a.toNat + b.toNat then throw .overflow else pure (a + b)

/-- `int_shl_exact`: `std.math.shl(u64, a, b) ^ (a << @intCast(b))`. Below 64 the two shifts are
equal, so the result is `0`; at 64 or more the `u6` cast is the `integerOverflow` panic. -/
def shlExact (b : BitVec 64) : Result (BitVec 64) :=
  if 64 ≤ b.toNat then throw .overflow else pure 0

/-- The stack room of `des_queue_drain`: its array of 32 events (`Event` is 16 bytes on every
target). -/
def queueRoom : Nat := stackCharge 512 8

/-- The contract of a translation for a profile of pointer width `w`. Only `pw_byte_count`,
`pw_succ` and `usize_bits` mention `w`; every other kernel's contract is one statement for every
target. -/
structure Kernels.Meets (k : Kernels) (w : PtrWidth) : Prop where
  time_add32 : ∀ a b, k.des_time_add32 a b = pure (timeAdd 32 a b)
  time_add64 : ∀ a b, k.des_time_add64 a b = pure (timeAdd 64 a b)
  event_before : ∀ t1 s1 t2 s2, k.des_event_before t1 s1 t2 s2 = pure (eventBefore t1 s1 t2 s2)
  /-- From room for its array under any stack budget, the call returns, with the hash of the events
  in the event order, and gives the room back. -/
  queue_drain : ∀ (κ : StackPos) [κ.Budgeted] seed n,
    FTotalTriple (room κ queueRoom ⋆ unmetered) (k.des_queue_drain seed n)
      (fun r => ⟪r = queueDrain seed n⟫ ⋆ (room κ queueRoom ⋆ unmetered))
  usize_bits : k.usize_bits = pure (BitVec.ofNat 64 w.bits)
  pw_byte_count : ∀ n, k.pw_byte_count n = pure (byteCountAt w n)
  pw_succ : ∀ n, k.pw_succ n = succAt w n
  int_mix : ∀ a b, k.int_mix a b = pure (intMix a b)
  int_divmod : ∀ a b, k.int_divmod a b = divMod a b
  int_add_checked : ∀ a b, k.int_add_checked a b = addChecked a b
  int_shl_exact : ∀ a b, k.int_shl_exact a b = shlExact b

/-! ## The rotate of `std.math.rotl` -/

/-- `std.math.rotl(u64, x, k)` lowers to `x << k | x >> -%k` with a `u6` count: the rotate. -/
theorem shl_or_shr_neg_eq_rotateLeft (x : BitVec 64) (k : BitVec 6) :
    shl x k ||| shr false x (addWrap 1#6 (~~~k)) = x.rotateLeft k.toNat := by
  have hk := k.isLt
  have hneg : (addWrap 1#6 (~~~k)).toNat = (64 - k.toNat) % 64 := by
    simp only [addWrap, BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat]; omega
  rw [BitVec.rotateLeft_def]
  simp only [shl, shr, hneg, Nat.mod_eq_of_lt hk, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : k.toNat = 0
  · have hz : x >>> 64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
      exact Nat.div_eq_of_lt x.isLt
    simp [h0, hz]
  · rw [Nat.mod_eq_of_lt (by omega : 64 - k.toNat < 64)]

/-! ## The representability rule -/

/-- Below the reserved maximum the result is the exact sum of the truncated operands. -/
theorem timeAdd_exact {n : Nat} (hn : n ≤ 64) (a b : BitVec 64)
    (h : a.toNat % 2 ^ n + b.toNat % 2 ^ n < 2 ^ n - 1) :
    (timeAdd n a b).toNat = a.toNat % 2 ^ n + b.toNat % 2 ^ n := by
  have hle : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hn
  have hs := addBelowMaxOpt_eq_some (a.setWidth n) (b.setWidth n)
    (by simpa [BitVec.toNat_setWidth] using h)
  simp only [timeAdd, hs.1, Option.map_some, Option.getD_some, BitVec.toNat_setWidth, hs.2]
  exact Nat.mod_eq_of_lt (by omega)

/-- An overflow of `n` bits and the reserved maximum itself are `none`. -/
theorem timeAdd_none {n : Nat} (a b : BitVec 64)
    (h : 2 ^ n - 1 ≤ a.toNat % 2 ^ n + b.toNat % 2 ^ n) : timeAdd n a b = -1 := by
  have hs := (addBelowMaxOpt_eq_none_iff (a.setWidth n) (b.setWidth n)).mpr
    (by simpa [BitVec.toNat_setWidth] using h)
  simp [timeAdd, hs]

/-! ## The event order -/

theorem eventBefore_irrefl (t s : BitVec 64) : eventBefore t s t s = 0 := by
  simp [eventBefore]

theorem eventBefore_asymm (t1 s1 t2 s2 : BitVec 64) (h : eventBefore t1 s1 t2 s2 = 1) :
    eventBefore t2 s2 t1 s1 = 0 := by
  unfold eventBefore at h ⊢
  split at h
  · rename_i hc
    split
    · rename_i hc'
      exfalso
      rcases hc' with h' | ⟨rfl, h'⟩ <;> rcases hc with hc | ⟨hc, hs⟩ <;>
        first | omega | (subst hc; omega)
    · rfl
  · exact absurd h (by decide)

/-! ## What two translations share -/

/-- The exact kernels do not depend on the target: translations that meet the contract, for any
two pointer widths, are the same functions on them. -/
theorem Kernels.Meets.exact_agree {k k' : Kernels} {w w' : PtrWidth} (h : k.Meets w)
    (h' : k'.Meets w') :
    k.des_time_add32 = k'.des_time_add32 ∧ k.des_time_add64 = k'.des_time_add64 ∧
      k.des_event_before = k'.des_event_before ∧ k.int_mix = k'.int_mix ∧
      k.int_divmod = k'.int_divmod ∧ k.int_add_checked = k'.int_add_checked ∧
      k.int_shl_exact = k'.int_shl_exact := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext a b; rw [h.time_add32, h'.time_add32]
  · funext a b; rw [h.time_add64, h'.time_add64]
  · funext t1 s1 t2 s2; rw [h.event_before, h'.event_before]
  · funext a b; rw [h.int_mix, h'.int_mix]
  · funext a b; rw [h.int_divmod, h'.int_divmod]
  · funext a b; rw [h.int_add_checked, h'.int_add_checked]
  · funext a b; rw [h.int_shl_exact, h'.int_shl_exact]

/-- **The queue drain from program start**, on any target: under a placement `σ` that gives the main
thread a stack budget `S` for the array, the run returns the hash of the events in the event order.
No premise about the run. -/
theorem Kernels.Meets.des_queue_drain_run {k : Kernels} {w : PtrWidth} (h : k.Meets w) (σ : Placement)
    (S : Nat) (hS : queueRoom ≤ S) (hr : ((Mem.ofGlobals σ []).reserveAt? 0 S).isSome)
    (seed n : BitVec 64) :
    ∃ m, (k.des_queue_drain seed n).run ((Mem.ofGlobals σ []).withStack S) =
      pure (queueDrain seed n, m) := by
  have ht : FTotalTriple (globals [] ⋆ stackStart S) (k.des_queue_drain seed n)
      (fun r => ⟪r = queueDrain seed n⟫ ⋆ (room (.budget 0 S 0) queueRoom ⋆ unmetered)) := by
    refine (h.queue_drain (.budget 0 S 0) seed n).pre fun r hr => ?_
    rw [room_pos (κ := .budget 0 S 0) (k := queueRoom) (by decide) (show 0 + queueRoom ≤ S by omega)]
    exact sep_assoc.mpr (sep_emp.mp (sep_comm hr))
  obtain ⟨v, m, r, hrun, -, hq, -⟩ :=
    FTotalTriple.run_init_stack σ [] (by simp [Mem.GlobalsFit]) (by simp) S hr ht
  obtain rfl := (sep_lift.mp hq).1
  exact ⟨m, hrun⟩

/-- **Two targets drain the queue alike**: whatever their placements and stack budgets, both runs
return, with one result. The memories are each target's own. -/
theorem Kernels.Meets.des_queue_drain_agree {k k' : Kernels} {w w' : PtrWidth} (h : k.Meets w)
    (h' : k'.Meets w') {σ σ' : Placement} {S S' : Nat} (hS : queueRoom ≤ S) (hS' : queueRoom ≤ S')
    (hr : ((Mem.ofGlobals σ []).reserveAt? 0 S).isSome)
    (hr' : ((Mem.ofGlobals σ' []).reserveAt? 0 S').isSome) (seed n : BitVec 64) :
    ∃ v m m', (k.des_queue_drain seed n).run ((Mem.ofGlobals σ []).withStack S) = pure (v, m) ∧
      (k'.des_queue_drain seed n).run ((Mem.ofGlobals σ' []).withStack S') = pure (v, m') :=
  have ⟨m, e⟩ := h.des_queue_drain_run σ S hS hr seed n
  have ⟨m', e'⟩ := h'.des_queue_drain_run σ' S' hS' hr' seed n
  ⟨_, m, m', e, e'⟩

private theorem pure_eq_pure (x y : BitVec 64) : (pure x : Result (BitVec 64)) = pure y ↔ x = y :=
  ⟨fun e => Except.ok.inj (Option.some.inj e), fun e => e ▸ rfl⟩

/-- The target-specific kernel tells the pointer widths apart, and nothing else. -/
theorem Kernels.Meets.usize_bits_eq_iff {k k' : Kernels} {w w' : PtrWidth} (h : k.Meets w)
    (h' : k'.Meets w') : k.usize_bits = k'.usize_bits ↔ w = w' := by
  rw [h.usize_bits, h'.usize_bits]
  cases w <;> cases w' <;> simp only [pure_eq_pure] <;> decide

/-- **A contract is not relabeled**: a translation meets the contract of one pointer width only, so
no 64-bit target's contract holds of a wasm32 translation, and no wasm32 one of a 64-bit
translation. -/
theorem Kernels.Meets.width_unique {k : Kernels} {w w' : PtrWidth} (h : k.Meets w)
    (h' : k.Meets w') : w = w' :=
  (h.usize_bits_eq_iff h').mp rfl

/-! ## The pointer-width kernels

Both are target-specific: two translations compute the same function exactly when their widths
agree (`2 ^ 30` items of 4 bytes overflow a 32-bit `usize` only; `2 ^ 32 - 1` is the 32-bit
maximum only), and on an input whose result fits both widths they agree whatever the widths. -/

/-- Where `4 * n` fits both widths, the byte count does not depend on the width. -/
theorem Kernels.Meets.pw_byte_count_agree {k k' : Kernels} {w w' : PtrWidth} (h : k.Meets w)
    (h' : k'.Meets w') (n : BitVec 64) (hw : 4 * n.toNat < w.bound)
    (hw' : 4 * n.toNat < w'.bound) :
    k.pw_byte_count n = k'.pw_byte_count n ∧
      k.pw_byte_count n = pure (BitVec.ofNat 64 (4 * n.toNat)) := by
  have e : ∀ v : PtrWidth, 4 * n.toNat < v.bound →
      byteCountAt v n = BitVec.ofNat 64 (4 * n.toNat) := fun v hv => ite_eq_right (by omega)
  rw [h.pw_byte_count, h'.pw_byte_count, e w hw, e w' hw']
  exact ⟨rfl, rfl⟩

/-- Where `n + 1` fits both widths, the increment does not depend on the width. -/
theorem Kernels.Meets.pw_succ_agree {k k' : Kernels} {w w' : PtrWidth} (h : k.Meets w)
    (h' : k'.Meets w') (n : BitVec 64) (hw : n.toNat + 1 < w.bound)
    (hw' : n.toNat + 1 < w'.bound) :
    k.pw_succ n = k'.pw_succ n ∧ k.pw_succ n = pure (n + 1) := by
  have e : ∀ v : PtrWidth, n.toNat + 1 < v.bound → succAt v n = pure (n + 1) := by
    intro v hv
    have hb : v.bound ≤ 2 ^ 64 := by cases v <;> decide
    have hm : n.toNat % v.bound = n.toNat := Nat.mod_eq_of_lt (by omega)
    have hn : BitVec.ofNat 64 (n.toNat + 1) = n + 1 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ofNat, BitVec.toNat_add]
    simp only [succAt, hm, ite_eq_right (show ¬ v.bound ≤ n.toNat + 1 by omega), hn]
  rw [h.pw_succ, h'.pw_succ, e w hw, e w' hw']
  exact ⟨rfl, rfl⟩

/-- The byte count tells the pointer widths apart, and nothing else. -/
theorem Kernels.Meets.pw_byte_count_eq_iff {k k' : Kernels} {w w' : PtrWidth} (h : k.Meets w)
    (h' : k'.Meets w') : k.pw_byte_count = k'.pw_byte_count ↔ w = w' := by
  refine ⟨fun e => ?_, fun e => funext fun n => by subst e; rw [h.pw_byte_count, h'.pw_byte_count]⟩
  have d := congrFun e (BitVec.ofNat 64 (2 ^ 30))
  rw [h.pw_byte_count, h'.pw_byte_count, pure_eq_pure] at d
  cases w <;> cases w' <;> first | rfl | exact absurd d (by decide)

/-- The increment tells the pointer widths apart, and nothing else. -/
theorem Kernels.Meets.pw_succ_eq_iff {k k' : Kernels} {w w' : PtrWidth} (h : k.Meets w)
    (h' : k'.Meets w') : k.pw_succ = k'.pw_succ ↔ w = w' := by
  refine ⟨fun e => ?_, fun e => funext fun n => by subst e; rw [h.pw_succ, h'.pw_succ]⟩
  have d := congrFun e (BitVec.ofNat 64 (2 ^ 32 - 1))
  rw [h.pw_succ, h'.pw_succ] at d
  cases w <;> cases w' <;> first | rfl | exact absurd (congrArg ExceptT.run d) (by decide)

/-- `des_time_add64` below the reserved maximum, on any target: the exact `u64` sum. -/
theorem Kernels.Meets.time_add64_exact {k : Kernels} {w : PtrWidth} (h : k.Meets w)
    (a b : BitVec 64) (hs : a.toNat + b.toNat < 2 ^ 64 - 1) :
    k.des_time_add64 a b = pure (a + b) ∧ (a + b).toNat = a.toNat + b.toNat := by
  have hs' := addBelowMaxOpt_eq_some a b hs
  refine ⟨?_, hs'.2⟩
  rw [h.time_add64]
  simp [timeAdd, hs'.1]

end WasmCorrespondence
