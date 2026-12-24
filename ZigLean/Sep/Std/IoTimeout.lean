import ZigLean.Sep.Sync.IoSlots

/-!
# std's timeouts and the clock slot of a `std.Io`

`IoTimeout K` is the value of an `Io.Timeout` in nanoseconds on a clock of `K`: none, a duration from
now, or a deadline. What a wait with it needs and reports is stated over the range `V` of each clock
(`clockReadIn`), so a client's statement names both:
- `Ok V to`: the wait's arithmetic on `i96` does not overflow, whatever the clock returns in `V`
  (`OkLeft` for a wait that subtracts the other way round);
- `Expired V to`: the clock returned values in `V` that are at or past the deadline. For a duration
  these are two reads `s` and `v` with `s + d ≤ v`. Nothing orders two reads of a clock in general, so
  this says what the clock said, not that time has passed; a `V` that is narrower says more.

`IoClockSlot` is the slot `now` of one `Io` value, as `IoFutexSlots` is its futex slots. `S.State V R` is
what a thread needs to read the clock: the slot holds a function that meets the clock contract with
the range `V` and its own state `R`, and `R`. With it std's `Io.Clock.now` is a call by contract
(`now_spec`), for every `Io`.
-/

namespace Zig

open FAssn

/-- An `Io.Timeout` in nanoseconds on a clock of `K` (module doc). -/
inductive IoTimeout (K : Type) where
  | none
  | duration (k : K) (d : Int)
  | deadline (k : K) (t : Int)

namespace IoTimeout

variable {K : Type} (V : K → Int → Prop)

/-- An `i96`. -/
def Fits (x : Int) : Prop := -2 ^ 95 ≤ x ∧ x < 2 ^ 95

/-- No overflow in the arithmetic of a wait with the timeout (module doc). -/
def Ok : IoTimeout K → Prop
  | none => True
  | duration k d => ∀ s, V k s → Fits (s + d) ∧ ∀ v, V k v → Fits (v - (s + d))
  | deadline k t => ∀ v, V k v → Fits (v - t)

/-- `Ok` for a wait that computes the time left, `deadline - now` (`Io.Event.waitTimeout`), where
`Ok`'s wait computes `now - deadline`. The ranges differ at one end of `i96`. -/
def OkLeft : IoTimeout K → Prop
  | none => True
  | duration k d => ∀ s, V k s → Fits (s + d) ∧ ∀ v, V k v → Fits (s + d - v)
  | deadline k t => ∀ v, V k v → Fits (t - v)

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

/-- The deadline of a timeout without overflow has none. -/
theorem Deadline.ok (h : Deadline V to dl) (ho : Ok V to) : Ok V dl := by
  cases to with
  | none => obtain rfl : dl = none := h; exact ho
  | duration k d => obtain ⟨s, hs, rfl⟩ := h; exact (ho s hs).2
  | deadline k t => obtain rfl : dl = deadline k t := h; exact ho

theorem Deadline.okLeft (h : Deadline V to dl) (ho : OkLeft V to) : OkLeft V dl := by
  cases to with
  | none => obtain rfl : dl = none := h; exact ho
  | duration k d => obtain ⟨s, hs, rfl⟩ := h; exact (ho s hs).2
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

/-- What a thread needs to read the clock (module doc). -/
def State (V : K → T → Prop) (R : FAssn) : FAssn := fun r =>
  ∃ fc, FnSpec (clockReadPre S.ud R) (clockReadIn V R) (S.call fc) ∧ (S.Slot S.off fc ⋆ R) r

/-- **A clock read by contract**, for every `Io`: a timestamp in the clock's range, and the state
again. -/
theorem now_spec (V : K → T → Prop) (R : FAssn) (k : K) :
    CTriple (S.State V R) (S.now k) (fun v => ⟪V k v⟫ ⋆ S.State V R) := by
  rintro n m r rF hh ⟨fc, hS, hr⟩ hc ho
  have hk : m.Knows (S.Slot S.off fc) := by
    obtain ⟨r₁, r₂, hd, he, h₁, -⟩ := hr
    exact .of_holds hh (⟨r₁, r₂, hd, he, h₁, trivial⟩ : (_ ⋆ fun _ => True) r)
  rw [now, S.read_run hk]
  exact ((FnSpec.clockReadIn hS k).frameL.post fun v r h => by
    obtain ⟨r₁, r₂, hd, he, h₁, h₂⟩ := h
    obtain ⟨hv, h₂⟩ := sep_lift.1 h₂
    exact sep_lift.2 ⟨hv, fc, hS, r₁, r₂, hd, he, h₁, h₂⟩) n m r rF hh hr hc ho

end IoClockSlot

end Zig
