import ZigLean.Sep.Sync.IoSlots
import ZigLean.Sep.Iface.ClockIface

/-!
# std's timeouts and the clock slot of a `std.Io`

`IoClocks K` is what the clock contract of one `Io` says of its clocks: which ones it covers (`on`), and
the range of each. An implementation need not have a model of every clock of std's `Io.Clock`
(`Io.Threaded` over OSK-01 has none of the CPU clocks), so a caller shows `on` for the clock it reads.

`IoTimeout K` is the value of an `Io.Timeout` in nanoseconds on a clock of `K`: none, a duration from
now, or a deadline. What a wait with it needs and reports is stated over the clocks `V : IoClocks K`, so
a client's statement names both:
- `Ok V to`: the contract covers the timeout's clock, and the wait's arithmetic on `i96` does not
  overflow, whatever the clock returns in `V` (`OkLeft` for a wait that subtracts the other way round,
  `OkFutex` for one futex wait, which only computes the time left until a deadline);
- `Expired V to`: the clock returned values in `V` that are at or past the deadline. For a duration
  these are two reads `s` and `v` with `s + d ≤ v`. Nothing orders two reads of a clock in general, so
  this says what the clock said, not that time has passed; a `V` that is narrower says more.

`IoClockSlot` is the slot `now` of one `Io` value, as `IoFutexSlots` is its futex slots. `S.State V ns R`
is what a thread needs to read the clock: the slot holds a function that meets the clock contract at
the clocks `V` with its own state `R`, and `R` (`ns` gives a timestamp's nanoseconds). With it std's
`Io.Clock.now` is a call by contract at every clock that `V` covers (`now_spec`), for every `Io`. A slot
that holds a clock with order (`clockOrdPost`) has the state (`state_of_ord`).
-/

namespace Zig

open FAssn

/-- The clocks of `K` that a clock contract covers, and the range of each in nanoseconds (module doc). -/
structure IoClocks (K : Type) where
  /-- The contract covers the clock. -/
  on : K → Prop
  /-- The values that a read of the clock gives. -/
  range : K → Int → Prop

instance {K : Type} : CoeFun (IoClocks K) fun _ => K → Int → Prop := ⟨IoClocks.range⟩

/-- An `Io.Timeout` in nanoseconds on a clock of `K` (module doc). -/
inductive IoTimeout (K : Type) where
  | none
  | duration (k : K) (d : Int)
  | deadline (k : K) (t : Int)

namespace IoTimeout

variable {K : Type} (V : IoClocks K)

/-- An `i96`. -/
def Fits (x : Int) : Prop := -2 ^ 95 ≤ x ∧ x < 2 ^ 95

/-- The timeout's clock is covered, and the arithmetic of a wait with it does not overflow (module
doc). -/
def Ok : IoTimeout K → Prop
  | none => True
  | duration k d => V.on k ∧ ∀ s, V k s → Fits (s + d) ∧ ∀ v, V k v → Fits (v - (s + d))
  | deadline k t => V.on k ∧ ∀ v, V k v → Fits (v - t)

/-- `Ok` for a wait that computes the time left, `deadline - now` (`Io.Event.waitTimeout`), where
`Ok`'s wait computes `now - deadline`. The ranges differ at one end of `i96`. -/
def OkLeft : IoTimeout K → Prop
  | none => True
  | duration k d => V.on k ∧ ∀ s, V k s → Fits (s + d) ∧ ∀ v, V k v → Fits (s + d - v)
  | deadline k t => V.on k ∧ ∀ v, V k v → Fits (t - v)

/-- `Ok` for one futex wait with the timeout (`Io.Timeout.toDurationFromNow`), which computes the time
left until a deadline, and nothing for a duration. -/
def OkFutex : IoTimeout K → Prop
  | deadline k t => V.on k ∧ ∀ v, V k v → Fits (t - v)
  | _ => True

/-- The clock was at or past the timeout's deadline (module doc). -/
def Expired : IoTimeout K → Prop
  | none => False
  | duration k d => ∃ s v, V k s ∧ V k v ∧ s + d ≤ v
  | deadline k t => ∃ v, V k v ∧ t ≤ v

/-- `dl` is a deadline for the timeout: the timeout itself, or a clock's value plus the duration. -/
def Deadline : IoTimeout K → IoTimeout K → Prop
  | duration k d, dl => ∃ s, V k s ∧ dl = deadline k (s + d)
  | to, dl => dl = to

variable {V} {to dl : IoTimeout K}

theorem OkLeft.futex (h : OkLeft V to) : OkFutex V to := by
  cases to with
  | deadline => exact h
  | _ => trivial

/-- The deadline of a timeout without overflow has none. -/
theorem Deadline.ok (h : Deadline V to dl) (ho : Ok V to) : Ok V dl := by
  cases to with
  | none => obtain rfl : dl = none := h; exact ho
  | duration k d => obtain ⟨s, hs, rfl⟩ := h; exact ⟨ho.1, (ho.2 s hs).2⟩
  | deadline k t => obtain rfl : dl = deadline k t := h; exact ho

theorem Deadline.okLeft (h : Deadline V to dl) (ho : OkLeft V to) : OkLeft V dl := by
  cases to with
  | none => obtain rfl : dl = none := h; exact ho
  | duration k d => obtain ⟨s, hs, rfl⟩ := h; exact ⟨ho.1, (ho.2 s hs).2⟩
  | deadline k t => obtain rfl : dl = deadline k t := h; exact ho

/-- A clock past the deadline is past the timeout. -/
theorem Deadline.expired (h : Deadline V to dl) (he : Expired V dl) : Expired V to := by
  cases to with
  | none => obtain rfl : dl = none := h; exact he
  | duration k d => obtain ⟨s, hs, rfl⟩ := h; obtain ⟨v, hv, hle⟩ := he; exact ⟨s, v, hs, hv, hle⟩
  | deadline k t => obtain rfl : dl = deadline k t := h; exact he

/-- Only a timeout that never expires has no deadline. -/
theorem Deadline.ne_none (h : Deadline V to dl) (he : Expired V to) : dl ≠ none := by
  cases to with
  | none => exact he.elim
  | duration k d => obtain ⟨s, -, rfl⟩ := h; exact nofun
  | deadline k t => obtain rfl : dl = deadline k t := h; exact nofun

/-! The arithmetic of std's `Io.Timestamp` on `i96` within `Fits`. -/

variable {a b : BitVec 96}

theorem Fits.add (h : Fits (a.toInt + b.toInt)) :
    a.saddOverflow b = false ∧ (a + b).toInt = a.toInt + b.toInt := by
  obtain ⟨h₁, h₂⟩ := h
  have ho : a.saddOverflow b = false := by
    simp only [BitVec.saddOverflow, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  exact ⟨ho, BitVec.toInt_add_of_not_saddOverflow (by simp [ho])⟩

theorem Fits.sub (h : Fits (a.toInt - b.toInt)) :
    a.ssubOverflow b = false ∧ (a - b).toInt = a.toInt - b.toInt := by
  obtain ⟨h₁, h₂⟩ := h
  have ho : a.ssubOverflow b = false := by
    simp only [BitVec.ssubOverflow, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  exact ⟨ho, BitVec.toInt_sub_of_not_ssubOverflow (by simp [ho])⟩

/-- std's check `now - deadline >= 0`. -/
theorem Fits.past (h : Fits (a.toInt - b.toInt)) (hg : ge true (a - b) (0 : BitVec 96) = true) :
    b.toInt ≤ a.toInt := by
  have h₀ : (0 : Int) ≤ (a - b).toInt := by
    simpa [ge, le, BitVec.sle] using hg
  rw [h.sub.2] at h₀; omega

/-- std's check `deadline - now <= 0`. -/
theorem Fits.due (h : Fits (a.toInt - b.toInt)) (hl : le true (a - b) (0 : BitVec 96) = true) :
    a.toInt ≤ b.toInt := by
  have h₀ : (a - b).toInt ≤ 0 := by simpa [le, BitVec.sle] using hl
  rw [h.sub.2] at h₀; omega

end IoTimeout

/-- The slot `now` of one `Io` value (module doc), for the clocks `K` and the timestamps `T`. -/
structure IoClockSlot (Tgt K T : Type) extends IoVtable where
  /-- The offset of `now` in `Io.VTable`. -/
  off : Nat
  /-- The program's call through a pointer of the slot's type (`userdata`, the clock). -/
  call : Ptr → Option Ptr × K → ConcM Tgt T

namespace IoClockSlot

variable {Tgt K T : Type} (S : IoClockSlot Tgt K T)

/-- std's `Io.Clock.now`. -/
def now (k : K) : ConcM Tgt T := do S.call (← S.read S.off) (S.ud, k)

/-- What a thread needs to read the clocks of `V` (module doc). -/
def State (V : IoClocks K) (ns : T → Int) (R : FAssn) : FAssn := fun r =>
  ∃ fc, FnSpec (clockReadOn V.on S.ud R) (clockReadIn (fun k t => V k (ns t)) R) (S.call fc) ∧
    (S.Slot S.off fc ⋆ R) r

/-- When `V` covers every clock, the slot's function meets `clockReadPre`/`clockReadIn`. -/
theorem state_every {V : IoClocks K} (hV : ∀ k, V.on k) (ns : T → Int) (R : FAssn) :
    S.State V ns R = fun r => ∃ fc, FnSpec (clockReadPre S.ud R) (clockReadIn (fun k t => V k (ns t)) R)
      (S.call fc) ∧ (S.Slot S.off fc ⋆ R) r := by
  unfold State
  rw [clockReadOn_every hV]

/-- **A slot that holds a clock with order** (`clockOrdPre`/`clockOrdPost`) has the state, at the same
clocks. -/
theorem state_of_ord {D mono : K → Prop} {ns : T → Int} {V : K → Int → Prop} {R : (K → Int) → FAssn}
    {f : Ptr} (h : ∀ lo, FnSpec (clockOrdPre D S.ud R lo) (clockOrdPost mono ns V R lo) (S.call f)) :
    ∀ r, (S.Slot S.off f ⋆ FAssn.ex R) r → S.State ⟨D, V⟩ ns (FAssn.ex R) r :=
  fun _ hr => ⟨f, clockReadOn_of_ord h, hr⟩

/-- The state with a resource `P` that the clock does not use: a thread that waits with a timeout holds
both. -/
theorem state_frame {V : IoClocks K} {ns : T → Int} {R P : FAssn} :
    ∀ r, (P ⋆ S.State V ns R) r → S.State V ns (P ⋆ R) r := by
  rintro r ⟨r₁, r₂, hd, rfl, hP, fc, hS, hr⟩
  refine ⟨fc, fun a => CTriple.lift fun ha => ?_, ?_⟩
  · refine ((hS a).pre fun _ h => sep_lift.2 ⟨ha, h⟩).frameL.post fun v r h => ?_
    unfold clockReadIn at h ⊢
    rwa [sep_left_comm_eq] at h
  · rw [sep_left_comm_eq]
    exact ⟨r₁, r₂, hd, rfl, hP, hr⟩

/-- The state has its resource. -/
theorem State.right {V : IoClocks K} {ns : T → Int} {R : FAssn} {r : Res} (h : S.State V ns R r) :
    ((fun _ => True) ⋆ R) r :=
  h.elim fun _ h => sep_mono_left (fun _ _ => trivial) h.2

/-- **A clock read by contract**, for every `Io` and every clock that the contract covers: a timestamp
in the clock's range, and the state again. -/
theorem now_spec (V : IoClocks K) (ns : T → Int) (R : FAssn) (k : K) (hk : V.on k) :
    CTriple (S.State V ns R) (S.now k) (fun v => ⟪V k (ns v)⟫ ⋆ S.State V ns R) := by
  rintro n m r rF hh ⟨fc, hS, hr⟩ hc ho
  have hf : m.Knows (S.Slot S.off fc) := by
    obtain ⟨r₁, r₂, hd, he, h₁, -⟩ := hr
    exact .of_holds hh (⟨r₁, r₂, hd, he, h₁, trivial⟩ : (_ ⋆ fun _ => True) r)
  rw [now, S.read_run hf]
  exact ((FnSpec.clockReadOn hS k hk).frameL.post fun v r h => by
    obtain ⟨r₁, r₂, hd, he, h₁, h₂⟩ := h
    obtain ⟨hv, h₂⟩ := sep_lift.1 h₂
    exact sep_lift.2 ⟨hv, fc, hS, r₁, r₂, hd, he, h₁, h₂⟩) n m r rF hh hr hc ho

end IoClockSlot

end Zig
