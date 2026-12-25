import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Std.IoTimeout
import IoClock.V0_16_0.Gen
import IoClock.V0_16_0.Expected

/-!
# std's clock slot over the OS (`Io.Threaded.now`, premise OSK-01)

* `nowPosix_ct`, `now_ct`: the translated std code gives the next read of the OS clock, in nanoseconds.
* `now_slot`: so the slot meets the clock contract with order (`clockOrdPre`/`clockOrdPost`,
  `ZigLean/Sep/Iface/ClockIface.lean`) at the clocks of OSK-01, by the generic `Os.clockOrd_of_read`.
* `elapsed_spec`, `elapsedRaw_spec`, `elapsed_any`: clients of **every** `Io` whose slot meets that
  contract. They read the clock through std's `Io.Clock.Timestamp.now`/`untilNow` and
  `Io.Clock.now`/`Io.Timestamp.untilNow`.
* `elapsedThreaded_spec`: the client over the vtable that `Io.Threaded.io` returns.
* `threaded_state`: a slot that holds `Io.Threaded.now` is a clock slot as std's waits with a timeout ask
  for one (`IoClockSlot.State`, `ZigLean/Sep/Std/IoTimeout.lean`), at the clocks of OSK-01.
  `nowThreaded_spec`: std's `Io.Clock.now` over it. `duration_ok`: the durations that those waits accept.

`Runs.lean` has the runs, and `Limits.lean` the implementations that meet no such contract.
-/

namespace IoClock.V0_16_0.Clock
open Zig Zig.FAssn Zig.Os

variable [Ext]

/-- The clock of the OS that `Io.Threaded` reads for a clock of `std.Io` (`Io.Threaded.clockToPosix`).
The CPU clocks are outside OSK-01. -/
def osClock : Io_Clock → Option Clock
  | .real => some .real
  | .awake => some .awake
  | .boot => some .boot
  | .cpu_process | .cpu_thread => none

/-- The nanoseconds of a timestamp. -/
abbrev nanos (t : Io_Timestamp) : Int := t.nanoseconds.toInt

/-- What the slot reads of its `userdata`: the address of the `Io.Threaded`, 8-aligned. -/
def threadedAt (t : Ptr) : FAssn := FAssn.ex fun b : BlockId => FAssn.ex fun A : Nat =>
  ⟪t.block = some b ∧ 0 ≤ t.off ∧ 0 < A + t.off.toNat ∧ A + t.off.toNat < 2 ^ 64 ∧
    (A + t.off.toNat) % 8 = 0⟫ ⋆ known b A

set_option maxHeartbeats 1000000 in
/-- **`Io.Threaded.nowPosix`** gives the next read of the clock, in nanoseconds. -/
theorem nowPosix_ct [HasEnv] {c : Io_Clock} {k : Clock} {n : Nat} (hk : osClock c = some k)
    (hl : HasEnv.env.clock k n < timespecLimit) :
    CTriple (clockOwn n ⋆ plain) (Io_Threaded_nowPosix c)
      (fun r => ⟪nanos r = HasEnv.env.clock k n⟫ ⋆ clockOwn (n + 1) ⋆ plain) := by
  have hs := toNat_secOf hl
  have hn := toNat_nsecOf (HasEnv.env.clock k n)
  unfold timespecLimit at hl
  cases c <;> cases hk <;>
    fsym [Auto.intCast_nonneg_step, Auto.mul_nonneg_step, Auto.add_nonneg_step]

theorem now_ct [HasEnv] {c : Io_Clock} {k : Clock} {n : Nat} {t : Ptr} (hk : osClock c = some k)
    (hl : HasEnv.env.clock k n < timespecLimit) :
    CTriple (clockOwn n ⋆ (threadedAt t ⋆ plain)) (Io_Threaded_now (some t) c)
      (fun r => ⟪nanos r = HasEnv.env.clock k n⟫ ⋆ clockOwn (n + 1) ⋆ (threadedAt t ⋆ plain)) := by
  unfold threadedAt
  fsym [nowPosix_ct hk hl]

/-! ## The slot -/

/-- What the calls of the slot share: the threaded clock's state, the `Io.Threaded` at `t`. -/
abbrev Clocks [HasEnv] (t : Ptr) (lo : Io_Clock → Int) : FAssn :=
  clocksFrom HasEnv.env osClock lo ⋆ (threadedAt t ⋆ plain)

/-- The range of a reading: it fits a `timespec`. -/
abbrev Range (_ : Io_Clock) (v : Int) : Prop := 0 ≤ v ∧ v < timespecLimit

/-- **The translated slot `now` of `Io.Threaded` meets the clock contract with order**
(`clockOrdPre`/`clockOrdPost`), at the clocks of OSK-01. -/
theorem now_slot [HasEnv] (hmono : HasEnv.env.ClockMono) (hlt : ∀ k i, HasEnv.env.clock k i < timespecLimit)
    (t : Ptr) (lo : Io_Clock → Int) :
    FnSpec (clockOrdPre (fun c => (osClock c).isSome) (some t) (Clocks t) lo)
      (clockOrdPost (KindMono osClock) nanos Range (Clocks t) lo)
      (fun a => Io_Threaded_now a.1 a.2) :=
  clockOrd_of_read hmono hlt (fun _ _ n hk => now_ct hk (hlt _ n)) lo

/-! ## Clients of every `Io` -/

/-- The environment's `now` functions: `Ext.call0`. -/
def env : EnvFn Tgt (Option Ptr × Io_Clock) Io_Timestamp := fun f a => Ext.call0 f a.1 a.2

/-- The program's `now` functions, at their addresses in `mem0`. -/
def tbl [HasEnv] : Table Tgt (Option Ptr × Io_Clock) Io_Timestamp :=
  [(threadedNow, fun a => Io_Threaded_now a.1 a.2), (wallFn, fun a => wallNow a.1 a.2)]

section
variable [HasEnv] {D mono : Io_Clock → Prop} {A B : Int} {R : (Io_Clock → Int) → FAssn}

set_option maxHeartbeats 1000000 in
/-- **`elapsed` on a monotone clock is not negative**, for every `Io` whose slot `now` holds a function `f`
that meets the clock contract with order, with timestamps in a range that `i96` can subtract. -/
theorem elapsed_spec (io : V0_16_0.Io) (f : Ptr) (hv : 0 ≤ io.vtable.off) (hAB : B - A ≤ 2 ^ 95)
    (h : ∀ lo, FnSpec (clockOrdPre D io.userdata R lo)
      (clockOrdPost mono nanos (fun _ v => A ≤ v ∧ v < B) R lo) (tbl.callOr env f))
    {c : Io_Clock} (hD : D c) (hm : mono c) (lo : Io_Clock → Int) :
    CTriple (vtR (io.vtable.add 704) [f] ⋆ R lo) (elapsed io c)
      (fun d => ⟪0 ≤ d.raw.nanoseconds.toInt ∧ d.clock = c⟫ ⋆ vtR (io.vtable.add 704) [f] ⋆ FAssn.ex R) := by
  fsym [FnSpec.clockOrd h c hD hm]

set_option maxHeartbeats 1000000 in
/-- The same for std's `Io.Clock.now` and `Io.Timestamp.untilNow`. -/
theorem elapsedRaw_spec (io : V0_16_0.Io) (f : Ptr) (hv : 0 ≤ io.vtable.off) (hAB : B - A ≤ 2 ^ 95)
    (h : ∀ lo, FnSpec (clockOrdPre D io.userdata R lo)
      (clockOrdPost mono nanos (fun _ v => A ≤ v ∧ v < B) R lo) (tbl.callOr env f))
    {c : Io_Clock} (hD : D c) (hm : mono c) (lo : Io_Clock → Int) :
    CTriple (vtR (io.vtable.add 704) [f] ⋆ R lo) (elapsedRaw io c)
      (fun d => ⟪0 ≤ d.nanoseconds.toInt⟫ ⋆ vtR (io.vtable.add 704) [f] ⋆ FAssn.ex R) := by
  fsym [FnSpec.clockOrd h c hD hm]

set_option maxHeartbeats 1000000 in
/-- **`elapsed` on any clock** of `D` returns, and says nothing of the sign. -/
theorem elapsed_any (io : V0_16_0.Io) (f : Ptr) (hv : 0 ≤ io.vtable.off) (hAB : B - A ≤ 2 ^ 95)
    (h : ∀ lo, FnSpec (clockOrdPre D io.userdata R lo)
      (clockOrdPost mono nanos (fun _ v => A ≤ v ∧ v < B) R lo) (tbl.callOr env f))
    {c : Io_Clock} (hD : D c) (lo : Io_Clock → Int) :
    CTriple (vtR (io.vtable.add 704) [f] ⋆ R lo) (elapsed io c)
      (fun d => ⟪A - B < d.raw.nanoseconds.toInt ∧ d.raw.nanoseconds.toInt < B - A ∧ d.clock = c⟫ ⋆
        vtR (io.vtable.add 704) [f] ⋆ FAssn.ex R) := by
  fsym [FnSpec.clockOrd_any h c hD]

end

/-! ## The clients over `Io.Threaded` -/

section
variable [HasEnv] (hmono : HasEnv.env.ClockMono) (hlt : ∀ k i, HasEnv.env.clock k i < timespecLimit)
include hmono hlt

/-- The dispatch at `Io.Threaded.now`'s address meets the contract. -/
theorem threaded_dispatch (t : Ptr) (lo : Io_Clock → Int) :
    FnSpec (clockOrdPre (fun c => (osClock c).isSome) (some t) (Clocks t) lo)
      (clockOrdPost (KindMono osClock) nanos Range (Clocks t) lo) (tbl.callOr env threadedNow) :=
  Table.contract_of_sel (C := FnSpec _ _) (by rfl) env (now_slot hmono hlt t lo)

attribute [local fsym_atom] clocksFrom threadedAt

/-- **`elapsed` over std's `Io.Threaded`** on `awake` and `boot` is not negative: the vtable is the one
that `Io.Threaded.io` returns. -/
theorem elapsedThreaded_spec {t : Ptr} {c : Io_Clock} {k : Clock} (hk : osClock c = some k)
    (hm : k.monotone = true) (lo : Io_Clock → Int) :
    CTriple (vtR (threadedVt.add 704) [threadedNow] ⋆ Clocks t lo) (elapsedThreaded t c)
      (fun d => ⟪0 ≤ d.raw.nanoseconds.toInt ∧ d.clock = c⟫ ⋆ vtR (threadedVt.add 704) [threadedNow] ⋆
        FAssn.ex (Clocks t)) := by
  fsym [elapsed_spec ⟨some t, threadedVt⟩ threadedNow (Int.le_refl 0) (by decide)
    (threaded_dispatch hmono hlt t) (c := c) (by simp [hk]) ⟨k, hk, hm⟩]

end

/-! ## `Io.Threaded` as a clock slot (`IoClockSlot`) -/

section
variable [HasEnv]

/-- The slot `now` (at 704) of the `Io` value `v`, called as the program calls it. -/
def clockSlot (v : V0_16_0.Io) : IoClockSlot Tgt Io_Clock Io_Timestamp where
  toIoVtable := ⟨v.userdata, v.vtable⟩
  off := 704
  call := tbl.callOr env

/-- std's translated `Io.Clock.now` is the slot's clock read. -/
theorem now_eq (v : V0_16_0.Io) (c : Io_Clock) : Io_Clock_now c v = (clockSlot v).now c := by
  have h (f : Ptr) : tbl.callOr env f (v.userdata, c) =
      if f == threadedNow then Io_Threaded_now v.userdata c
      else if f == wallFn then wallNow v.userdata c else extCall (Ext.call0 f v.userdata c) := by
    simp only [Table.callOr, callIndirect, tbl, List.map_cons, List.map_nil]
    cases f == threadedNow <;> cases f == wallFn <;> rfl
  simp only [Io_Clock_now, clockSlot, IoClockSlot.now, IoVtable.read, h, StateT.run'_eq,
    StateT.run_bind, StateT.run_pure, CNorm.run_callMC, CNorm.run_liftM, bind_assoc, pure_bind,
    map_bind, map_pure]
  refine congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun f => ?_))
  split
  · simp [CNorm.run_callC]
  · split <;> simp [CNorm.run_callC]

/-- The clocks that `Io.Threaded` answers: those of OSK-01, each in the range of a `timespec`. -/
def threadedClocks : IoClocks Io_Clock := ⟨fun c => (osClock c).isSome, Range⟩

/-- **A slot that holds `Io.Threaded.now` is a clock slot**, at the clocks of OSK-01: with the state of
the threaded clock it has what std's waits with a timeout ask of the `Io`'s clock. -/
theorem threaded_state (hmono : HasEnv.env.ClockMono) (hlt : ∀ k i, HasEnv.env.clock k i < timespecLimit)
    {t vt : Ptr} (hvt : 0 ≤ vt.off) :
    ∀ r, (vtR (vt.add 704) [threadedNow] ⋆ FAssn.ex (Clocks t)) r →
      (clockSlot ⟨some t, vt⟩).State threadedClocks nanos (FAssn.ex (Clocks t)) r := fun r hr =>
  (clockSlot ⟨some t, vt⟩).state_of_ord (threaded_dispatch hmono hlt t) r
    (sep_mono_left (fun _ h => sep_lift.2 ⟨hvt, h⟩) hr)

/-- **std's `Io.Clock.now` over `Io.Threaded`**, by the slot's contract, at each clock of OSK-01. -/
theorem nowThreaded_spec {t vt : Ptr} {c : Io_Clock} (hc : (osClock c).isSome) :
    CTriple ((clockSlot ⟨some t, vt⟩).State threadedClocks nanos (FAssn.ex (Clocks t)))
      (Io_Clock_now c ⟨some t, vt⟩)
      (fun v => ⟪Range c (nanos v)⟫ ⋆
        (clockSlot ⟨some t, vt⟩).State threadedClocks nanos (FAssn.ex (Clocks t))) :=
  now_eq ⟨some t, vt⟩ c ▸ (clockSlot ⟨some t, vt⟩).now_spec threadedClocks nanos _ c hc

end

omit [Ext] in
/-- **The timeouts that std's waits accept over `Io.Threaded`**: every duration up to `2^94` ns on a clock
of OSK-01. Neither wait's arithmetic overflows. -/
theorem duration_ok {c : Io_Clock} (hc : (osClock c).isSome) {d : Int} (h₀ : 0 ≤ d) (hd : d ≤ 2 ^ 94) :
    IoTimeout.Ok threadedClocks (.duration c d) ∧ IoTimeout.OkLeft threadedClocks (.duration c d) := by
  refine ⟨⟨hc, fun s hs => ⟨?_, fun v hv => ?_⟩⟩, hc, fun s hs => ⟨?_, fun v hv => ?_⟩⟩ <;>
    simp only [threadedClocks, Range, timespecLimit, IoTimeout.Fits] at * <;> omega

/-! ## A wrong clock -/

/-- `wallNow` gives the next read of the wall clock, whatever clock it is asked for. -/
theorem wallNow_ct [HasEnv] {c : Io_Clock} {n : Nat} {t : Ptr}
    (hl : HasEnv.env.clock .real n < timespecLimit) :
    CTriple (clockOwn n ⋆ (threadedAt t ⋆ plain)) (wallNow (some t) c)
      (fun r => ⟪nanos r = HasEnv.env.clock .real n⟫ ⋆ clockOwn (n + 1) ⋆ (threadedAt t ⋆ plain)) := by
  fsym [now_ct (c := .real) rfl hl]

end IoClock.V0_16_0.Clock
