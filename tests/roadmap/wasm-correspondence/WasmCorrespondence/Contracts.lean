import ZigLean.Mem.WidthLemmas
import ZigLean.Bit
import ZigLean.Permutation
import ZigLean.Sep.Fsym.AutoAll
import WasmCorrespondence.Queue
import WasmCorrespondence.Floats

/-!
# T05: the contracts of the kernels, stated once for every target

`kernels.zig` is translated once per target profile (`check.sh`): x86_64-linux, aarch64-macos,
wasm32-freestanding and wasm32-wasi. A `Kernels` value is one such translation, and
`Kernels.Meets k p` is the contract of a translation `k` for a profile `p`: its pointer width, how it
does `@mulAdd` on `f32`, and its `@sin` routine. The contract is stated here once, without naming a
target, and what follows from it is proved once. `V0_17_1/Proofs.lean` proves that each translation
meets it at its profile; the statements about one target's generated module are instances.

The classes are those of `relation.json` (docs/research/T05.md):

* the contract of an **exact** kernel does not mention `p`, so two translations that meet it are
  equal on it whatever their targets (`exact_agree`, and `des_queue_drain_agree` for the kernel that
  uses memory);
* a **tolerated** kernel returns a float: `f64_arith` and `f64_sqrt` are exact but for the bits of a
  NaN (`Allowed`), `f32_fma` depends on `p.fma` and `f64_sin` on `p.libm`, with the tolerances
  `f32_fma_tolerated` and `f64_sin_tolerated`;
* the contract of a **target-specific** kernel (`usize_bits`, `pw_byte_count`, `pw_succ`) is a
  function of `p.width`.
-/

namespace WasmCorrespondence

open Zig Zig.FAssn

/-- What of a target profile the kernels' results depend on. -/
structure Profile where
  width : PtrWidth
  fma : FmaRule
  libm : LibmImpl

/-- The translations of the kernels of `kernels.zig` for one target profile. Every export maps
`u64` words to a `u64` word. -/
structure Kernels where
  des_time_add32 : BitVec 64 → BitVec 64 → Result (BitVec 64)
  des_time_add64 : BitVec 64 → BitVec 64 → Result (BitVec 64)
  des_event_before : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Result (BitVec 64)
  des_queue_drain : BitVec 64 → BitVec 64 → MemM (BitVec 64)
  f64_arith : BitVec 64 → BitVec 64 → Result (BitVec 64)
  f64_sqrt : BitVec 64 → Result (BitVec 64)
  f64_to_i64 : BitVec 64 → Result (BitVec 64)
  f32_fma : BitVec 64 → BitVec 64 → BitVec 64 → Result (BitVec 64)
  f64_sin : BitVec 64 → Result (BitVec 64)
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

/-- The bits of an `f32` result in a `u64`; a NaN's are `.unspecified`. -/
def f32Word (r : Float .f32) : Result (BitVec 64) := (BitVec.setWidth 64) <$> r.toBits?

/-- The contract of a translation for the profile `p`. `pw_byte_count`, `pw_succ` and `usize_bits`
mention its width, `f32_fma` and `f64_sin` its routines; every other kernel's contract is one
statement for every target. -/
structure Kernels.Meets (k : Kernels) (p : Profile) : Prop where
  time_add32 : ∀ a b, k.des_time_add32 a b = pure (timeAdd 32 a b)
  time_add64 : ∀ a b, k.des_time_add64 a b = pure (timeAdd 64 a b)
  event_before : ∀ t1 s1 t2 s2, k.des_event_before t1 s1 t2 s2 = pure (eventBefore t1 s1 t2 s2)
  /-- From room for its array under any stack budget, the call returns, with the hash of the events
  in the event order, and gives the room back. -/
  queue_drain : ∀ (κ : StackPos) [κ.Budgeted] seed n,
    FTotalTriple (room κ queueRoom ⋆ unmetered) (k.des_queue_drain seed n)
      (fun r => ⟪r = queueDrain seed n⟫ ⋆ (room κ queueRoom ⋆ unmetered))
  f64_arith : ∀ a b, k.f64_arith a b = (f64Arith a b).toBits?
  f64_sqrt : ∀ a, k.f64_sqrt a = (f64Sqrt a).toBits?
  f64_to_i64 : ∀ a, k.f64_to_i64 a = f64ToI64 a
  f32_fma : ∀ a b c, k.f32_fma a b c = f32Word (f32Fma p.fma a b c)
  f64_sin : ∀ a, k.f64_sin a = (Float.libm p.libm .sin (Float.ofBits a : Float .f64)).toBits?
  usize_bits : k.usize_bits = pure (BitVec.ofNat 64 p.width.bits)
  pw_byte_count : ∀ n, k.pw_byte_count n = pure (byteCountAt p.width n)
  pw_succ : ∀ n, k.pw_succ n = succAt p.width n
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
two profiles, are the same functions on them. On `f64_arith` and `f64_sqrt` this is equality of the
model's results, where a NaN is `.unspecified`: the words of two targets agree up to a NaN's bits
(`Allowed.agree`). -/
theorem Kernels.Meets.exact_agree {k k' : Kernels} {p p' : Profile} (h : k.Meets p)
    (h' : k'.Meets p') :
    k.des_time_add32 = k'.des_time_add32 ∧ k.des_time_add64 = k'.des_time_add64 ∧
      k.des_event_before = k'.des_event_before ∧ k.int_mix = k'.int_mix ∧
      k.int_divmod = k'.int_divmod ∧ k.int_add_checked = k'.int_add_checked ∧
      k.int_shl_exact = k'.int_shl_exact ∧ k.f64_to_i64 = k'.f64_to_i64 ∧
      k.f64_arith = k'.f64_arith ∧ k.f64_sqrt = k'.f64_sqrt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext a b; rw [h.time_add32, h'.time_add32]
  · funext a b; rw [h.time_add64, h'.time_add64]
  · funext t1 s1 t2 s2; rw [h.event_before, h'.event_before]
  · funext a b; rw [h.int_mix, h'.int_mix]
  · funext a b; rw [h.int_divmod, h'.int_divmod]
  · funext a b; rw [h.int_add_checked, h'.int_add_checked]
  · funext a b; rw [h.int_shl_exact, h'.int_shl_exact]
  · funext a; rw [h.f64_to_i64, h'.f64_to_i64]
  · funext a b; rw [h.f64_arith, h'.f64_arith]
  · funext a; rw [h.f64_sqrt, h'.f64_sqrt]

private theorem pure_eq_pure (x y : BitVec 64) : (pure x : Result (BitVec 64)) = pure y ↔ x = y :=
  ⟨fun e => Except.ok.inj (Option.some.inj e), fun e => e ▸ rfl⟩

/-- The target-specific kernel tells the pointer widths apart, and nothing else. -/
theorem Kernels.Meets.usize_bits_eq_iff {k k' : Kernels} {p p' : Profile} (h : k.Meets p)
    (h' : k'.Meets p') : k.usize_bits = k'.usize_bits ↔ p.width = p'.width := by
  rw [h.usize_bits, h'.usize_bits]
  cases p.width <;> cases p'.width <;> simp only [pure_eq_pure] <;> decide

/-! ## The event queue -/

/-- **The queue drain from program start**, on any target: under a placement `σ` that gives the main
thread a stack budget `S` for the array, the run returns the hash of the events in the event order.
No premise about the run. -/
theorem Kernels.Meets.des_queue_drain_run {k : Kernels} {p : Profile} (h : k.Meets p) (σ : Placement)
    (S : Nat) (hS : queueRoom ≤ S) (hr : ((Mem.ofGlobals σ []).reserveAt? 0 S).isSome)
    (seed n : BitVec 64) :
    ∃ m, (k.des_queue_drain seed n).run ((Mem.ofGlobals σ []).withStack S) =
      pure (queueDrain seed n, m) := by
  have ht : FTotalTriple (globals [] ⋆ stackStart S) (k.des_queue_drain seed n)
      (fun r => ⟪r = queueDrain seed n⟫ ⋆ (room (.budget 0 S 0) queueRoom ⋆ unmetered)) := by
    refine (h.queue_drain (.budget 0 S 0) seed n).pre fun r hr => ?_
    rw [room_pos (by decide) (show 0 + queueRoom ≤ S by omega)]
    exact sep_assoc.mpr (sep_emp.mp (sep_comm hr))
  obtain ⟨v, m, r, hrun, -, hq, -⟩ :=
    FTotalTriple.run_init_stack σ [] (by simp [Mem.GlobalsFit]) (by simp) S hr ht
  obtain rfl := (sep_lift.mp hq).1
  exact ⟨m, hrun⟩

/-- **Two targets drain the queue alike**: whatever their placements and stack budgets, both runs
return, with one result. The memories are each target's own. -/
theorem Kernels.Meets.des_queue_drain_agree {k k' : Kernels} {p p' : Profile} (h : k.Meets p)
    (h' : k'.Meets p') {σ σ' : Placement} {S S' : Nat} (hS : queueRoom ≤ S) (hS' : queueRoom ≤ S')
    (hr : ((Mem.ofGlobals σ []).reserveAt? 0 S).isSome)
    (hr' : ((Mem.ofGlobals σ' []).reserveAt? 0 S').isSome) (seed n : BitVec 64) :
    ∃ v m m', (k.des_queue_drain seed n).run ((Mem.ofGlobals σ []).withStack S) = pure (v, m) ∧
      (k'.des_queue_drain seed n).run ((Mem.ofGlobals σ' []).withStack S') = pure (v, m') :=
  have ⟨m, e⟩ := h.des_queue_drain_run σ S hS hr seed n
  have ⟨m', e'⟩ := h'.des_queue_drain_run σ' S' hS' hr' seed n
  ⟨_, m, m', e, e'⟩

/-! ## The float kernels -/

/-- **`@mulAdd` on `f32` between two targets**: each result is the word of a float, and the two
floats are equal or neighbours, whatever the operands. -/
theorem Kernels.Meets.f32_fma_tolerated {k k' : Kernels} {p p' : Profile} (h : k.Meets p)
    (h' : k'.Meets p') (a b c : BitVec 64) :
    ∃ r r' : Float .f32, k.f32_fma a b c = f32Word r ∧ k'.f32_fma a b c = f32Word r' ∧
      (r = r' ∨ Adjacent r r') :=
  ⟨_, _, h.f32_fma a b c, h'.f32_fma a b c, FmaRule.tolerated _ _ _ _ _⟩

/-- A NaN or infinite operand leaves no tolerance. -/
theorem Kernels.Meets.f32_fma_agree_of_not_finite {k k' : Kernels} {p p' : Profile} (h : k.Meets p)
    (h' : k'.Meets p') (a b c : BitVec 64)
    (hn : (Float.ofBits (a.setWidth 32) : Float .f32).toRat? = none ∨
      (Float.ofBits (b.setWidth 32) : Float .f32).toRat? = none ∨
      (Float.ofBits (c.setWidth 32) : Float .f32).toRat? = none) :
    k.f32_fma a b c = k'.f32_fma a b c := by
  rw [h.f32_fma, h'.f32_fma, f32Fma, f32Fma, FmaRule.eval_of_not_finite _ hn,
    FmaRule.eval_of_not_finite _ hn]

private theorem f32Word_inj {r r' : Float .f32} (h : f32Word r = f32Word r') :
    r.toBits? = r'.toBits? := by
  unfold f32Word at h
  unfold Float.toBits? at h ⊢
  split at h <;> split at h
  · rfl
  · cases congrArg ExceptT.run h
  · cases congrArg ExceptT.run h
  · have e : r.bits.setWidth 64 = r'.bits.setWidth 64 := (pure_eq_pure _ _).mp h
    have e' := congrArg BitVec.toNat e
    have l := r.bits.isLt
    have l' := r'.bits.isLt
    simp only [FloatFmt.width] at l l'
    simp only [BitVec.toNat_setWidth] at e'
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e'
    rw [BitVec.eq_of_toNat_eq e']

/-- **The tolerance is needed**: two targets compute one `f32_fma` exactly when they do `@mulAdd`
the same way. -/
theorem Kernels.Meets.f32_fma_eq_iff {k k' : Kernels} {p p' : Profile} (h : k.Meets p)
    (h' : k'.Meets p') : k.f32_fma = k'.f32_fma ↔ p.fma = p'.fma := by
  refine ⟨fun e => FmaRule.eval_injective fun a b c => f32Word_inj ?_,
    fun e => funext fun a => funext fun b => funext fun c => by rw [h.f32_fma, h'.f32_fma, e]⟩
  rw [← h.f32_fma, ← h'.f32_fma, e]

/-- **`@sin` between two targets** whose routines meet the contract: the word of a zero is itself on
both, a NaN or infinite operand gives an unspecified NaN on both, and any other operand gives the
word of a finite float on each, with no bound on their distance (`sin_tolerated`). -/
theorem Kernels.Meets.f64_sin_tolerated {k k' : Kernels} {p p' : Profile} (h : k.Meets p)
    (h' : k'.Meets p') (C : LibmContract .sin .f64 (Float.libm p.libm .sin))
    (C' : LibmContract .sin .f64 (Float.libm p'.libm .sin)) (a : BitVec 64) :
    let x : Float .f64 := Float.ofBits a
    (x.toRat? = none → k.f64_sin a = throw .unspecified ∧ k'.f64_sin a = throw .unspecified) ∧
      (x.toRat? = some 0 → k.f64_sin a = pure a ∧ k'.f64_sin a = pure a) ∧
      ∀ q, x.toRat? = some q → ∃ r r' : Float .f64, k.f64_sin a = pure r.bits ∧
        k'.f64_sin a = pure r'.bits ∧ (∃ v, r.toRat? = some v) ∧ ∃ v, r'.toRat? = some v := by
  have number : ∀ {r : Float .f64} {v}, r.toRat? = some v → r.toBits? = pure r.bits := by
    intro r v hv
    unfold Float.toRat? at hv
    unfold Float.toBits? Float.isNaN
    cases hc : r.classify <;> simp_all
  have nan : ∀ {r : Float .f64}, r.isNaN = true → r.toBits? = throw .unspecified := by
    intro r hr; rw [Float.toBits?, if_pos hr]
  obtain ⟨t1, t2, t3⟩ := sin_tolerated C C' (Float.ofBits a)
  rw [h.f64_sin, h'.f64_sin]
  refine ⟨fun hx => ⟨nan (t1 hx).1, nan (t1 hx).2⟩, fun hx => ?_, fun q hq => ?_⟩
  · rw [(t2 hx).1, (t2 hx).2]
    exact ⟨number hx, number hx⟩
  · obtain ⟨⟨v, hv⟩, v', hv'⟩ := t3 q hq
    exact ⟨_, _, number hv, number hv', ⟨v, hv⟩, v', hv'⟩

/-! ## The pointer-width kernels

Both are target-specific: two translations compute the same function exactly when their widths
agree (`2 ^ 30` items of 4 bytes overflow a 32-bit `usize` only; `2 ^ 32 - 1` is the 32-bit
maximum only), and on an input whose result fits both widths they agree whatever the widths. -/

/-- Where `4 * n` fits both widths, the byte count does not depend on the width. -/
theorem Kernels.Meets.pw_byte_count_agree {k k' : Kernels} {p p' : Profile} (h : k.Meets p)
    (h' : k'.Meets p') (n : BitVec 64) (hw : 4 * n.toNat < p.width.bound)
    (hw' : 4 * n.toNat < p'.width.bound) :
    k.pw_byte_count n = k'.pw_byte_count n ∧
      k.pw_byte_count n = pure (BitVec.ofNat 64 (4 * n.toNat)) := by
  have e : ∀ v : PtrWidth, 4 * n.toNat < v.bound →
      byteCountAt v n = BitVec.ofNat 64 (4 * n.toNat) := fun v hv => ite_eq_right (by omega)
  rw [h.pw_byte_count, h'.pw_byte_count, e _ hw, e _ hw']
  exact ⟨rfl, rfl⟩

/-- Where `n + 1` fits both widths, the increment does not depend on the width. -/
theorem Kernels.Meets.pw_succ_agree {k k' : Kernels} {p p' : Profile} (h : k.Meets p)
    (h' : k'.Meets p') (n : BitVec 64) (hw : n.toNat + 1 < p.width.bound)
    (hw' : n.toNat + 1 < p'.width.bound) :
    k.pw_succ n = k'.pw_succ n ∧ k.pw_succ n = pure (n + 1) := by
  have e : ∀ v : PtrWidth, n.toNat + 1 < v.bound → succAt v n = pure (n + 1) := by
    intro v hv
    have hb : v.bound ≤ 2 ^ 64 := by cases v <;> decide
    have hm : n.toNat % v.bound = n.toNat := Nat.mod_eq_of_lt (by omega)
    have hn : BitVec.ofNat 64 (n.toNat + 1) = n + 1 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ofNat, BitVec.toNat_add]
    simp only [succAt, hm, ite_eq_right (show ¬ v.bound ≤ n.toNat + 1 by omega), hn]
  rw [h.pw_succ, h'.pw_succ, e _ hw, e _ hw']
  exact ⟨rfl, rfl⟩

/-- The byte count tells the pointer widths apart, and nothing else. -/
theorem Kernels.Meets.pw_byte_count_eq_iff {k k' : Kernels} {p p' : Profile} (h : k.Meets p)
    (h' : k'.Meets p') : k.pw_byte_count = k'.pw_byte_count ↔ p.width = p'.width := by
  refine ⟨fun e => ?_, fun e => funext fun n => by rw [h.pw_byte_count, h'.pw_byte_count, e]⟩
  have d := congrFun e (BitVec.ofNat 64 (2 ^ 30))
  rw [h.pw_byte_count, h'.pw_byte_count, pure_eq_pure] at d
  revert d
  cases p.width <;> cases p'.width <;> first | exact fun _ => rfl | exact fun d => absurd d (by decide)

/-- The increment tells the pointer widths apart, and nothing else. -/
theorem Kernels.Meets.pw_succ_eq_iff {k k' : Kernels} {p p' : Profile} (h : k.Meets p)
    (h' : k'.Meets p') : k.pw_succ = k'.pw_succ ↔ p.width = p'.width := by
  refine ⟨fun e => ?_, fun e => funext fun n => by rw [h.pw_succ, h'.pw_succ, e]⟩
  have d := congrFun e (BitVec.ofNat 64 (2 ^ 32 - 1))
  rw [h.pw_succ, h'.pw_succ] at d
  revert d
  cases p.width <;> cases p'.width <;>
    first | exact fun _ => rfl | exact fun d => absurd (congrArg ExceptT.run d) (by decide)

/-- **A contract is not relabeled**: a translation meets the contract of one pointer width and one
`@mulAdd` rule only, so a target whose profile differs in either does not meet another's. -/
theorem Kernels.Meets.profile_unique {k : Kernels} {p p' : Profile} (h : k.Meets p) (h' : k.Meets p') :
    p.width = p'.width ∧ p.fma = p'.fma :=
  ⟨(h.usize_bits_eq_iff h').mp rfl, (h.f32_fma_eq_iff h').mp rfl⟩

/-- `des_time_add64` below the reserved maximum, on any target: the exact `u64` sum. -/
theorem Kernels.Meets.time_add64_exact {k : Kernels} {p : Profile} (h : k.Meets p)
    (a b : BitVec 64) (hs : a.toNat + b.toNat < 2 ^ 64 - 1) :
    k.des_time_add64 a b = pure (a + b) ∧ (a + b).toNat = a.toNat + b.toNat := by
  have hs' := addBelowMaxOpt_eq_some a b hs
  refine ⟨?_, hs'.2⟩
  rw [h.time_add64]
  simp [timeAdd, hs'.1]

end WasmCorrespondence
