import IoClock.V0_16_0.Clock

/-!
# Runs of the clock slot, and what no proof can say

The kernel computes each run, in the environment `setBack`: an OS of OSK-01 whose wall clock is set
back between two reads.

* `threaded_awake`, `threaded_real`: two reads of `Io.Threaded`'s slot. The monotone clock goes on, and
  the wall clock goes back.
* `start`, `threaded_order`: the start memory has the slot's state, so the contract is about a program
  that runs, and its order is the one of the run.
* `wall_no_clock`: `wallNow`, which answers with the wall clock, meets no clock contract with order at
  `awake`, whatever its state and range are.
* `cpu_no_clock`: `Io.Threaded.now` meets no contract that includes a CPU clock: OSK-01 has no model of
  it, and the call has no behaviour.
* `elapsed_back`, `elapsed_wall`: the client `elapsed` gives a negative duration on the wall clock, and
  on `awake` over `wallNow`. So its result on a clock without order says nothing of the sign.
-/

namespace IoClock.V0_16_0.Runs
open Zig Zig.FAssn Zig.Os IoClock.V0_16_0.Clock

/-- An OS whose wall clock is set back between the first read and the second, from 5 s + 7 ns to
3 s + 9 ns. Its monotone clocks tick once per read, ten times. -/
def setBack : Os.Env :=
  { Os.Env.example with clock := fun k i => match k with
      | .real => if i = 0 then 5000000007 else 3000000009
      | _ => 5000000007 + min i 10 }

/-- OSK-01 allows it: the monotone clocks do not go back, and every reading fits a `timespec`. -/
theorem setBack_mono : setBack.ClockMono := by
  intro k hk i j hij
  cases k <;> simp_all [setBack, Clock.monotone] <;> omega

theorem setBack_lt (k : Clock) (i : Nat) : setBack.clock k i < timespecLimit := by
  unfold timespecLimit setBack
  cases k <;> simp only [] <;> (try split) <;> omega

attribute [local instance] Ext.closed
local instance : HasEnv := ⟨setBack⟩

/-- The bytes of a vtable up to its slot `now`, which has `f`. -/
def vtBytes (f : Ptr) : Array Byte := ⟨List.replicate 704 .undef ++ (Enc.encode f).toList⟩

/-- An `Io.Threaded` (its bytes are never read), a vtable with `Io.Threaded.now` and one with `wallNow`. -/
def gs : List (Array Byte × Nat × BlockKind) :=
  [(Array.replicate 8 .undef, 8, .global), (vtBytes threadedNow, 8, .constGlobal),
    (vtBytes wallFn, 8, .constGlobal)]

/-- The `Io.Threaded`. -/
def t : Ptr := ⟨some 0, 0⟩

/-- The memory at the start. -/
abbrev m₀ : Mem := Mem.ofGlobals .fresh gs

/-- The outcome of a run in the calling thread. -/
def out {α : Type} (x : ConcM Tgt α) : Option (Except Error α) :=
  ((Sched.soloRun 100 x).run m₀).run.map (·.map (·.1))

/-- Two reads of the clock `c`: the nanoseconds of both timestamps. -/
def twice (now : Option Ptr × Io_Clock → ConcM Tgt Io_Timestamp) (c : Io_Clock) : ConcM Tgt (Int × Int) := do
  let a ← now (some t, c)
  let b ← now (some t, c)
  pure (nanos a, nanos b)

theorem threaded_awake :
    out (twice (fun a => Io_Threaded_now a.1 a.2) .awake) = some (.ok (5000000007, 5000000008)) := by
  decide +kernel

theorem threaded_real :
    out (twice (fun a => Io_Threaded_now a.1 a.2) .real) = some (.ok (5000000007, 3000000009)) := by
  decide +kernel

theorem wall_awake :
    out (twice (fun a => wallNow a.1 a.2) .awake) = some (.ok (5000000007, 3000000009)) := by
  decide +kernel

theorem threaded_cpu : out (Io_Threaded_now (some t) .cpu_process) = some (.error .unspecified) := by
  decide +kernel

/-- The client over the vtable at the global `j`: the nanoseconds between two reads. -/
def between (j : Nat) (c : Io_Clock) : ConcM Tgt Int := do
  let d ← elapsed ⟨some t, ⟨some j, 0⟩⟩ c
  pure d.raw.nanoseconds.toInt

theorem elapsed_awake : out (between 1 .awake) = some (.ok 1) := by decide +kernel

theorem elapsed_back : out (between 1 .real) = some (.ok (-1999999998)) := by decide +kernel

theorem elapsed_wall : out (between 2 .awake) = some (.ok (-1999999998)) := by decide +kernel

/-! ## The contracts at the start memory -/

/-- The start memory has the resource `P`, next to some frame. -/
def Has (P : FAssn) : Prop := ∃ r rF, P r ∧ Holds m₀ r rF

theorem fseq : m₀.FSeq := Mem.init_fseq _ _ (by decide +kernel)

/-- What a triple says of a run from the start memory. -/
theorem of_run {α : Type} {P : FAssn} {x : ConcM Tgt α} {Q : α → FAssn} (h : CTriple P x Q) (hP : Has P)
    {o : Except Error α} (ho : out x = some o) :
    (∃ v r, o = .ok v ∧ Q v r) ∨ o = .error .stackOverflow := by
  obtain ⟨r, rF, hp, hh⟩ := hP
  have h := h.toSolo 100 m₀ r rF hh hp fseq
  unfold out at ho
  split at h
  · next e => rw [e] at ho; cases ho
  · next e => rw [e] at ho; cases ho; exact .inr (by rw [h]; rfl)
  · next v m e =>
    rw [e] at ho; cases ho
    obtain ⟨r', -, hq, -⟩ := h
    exact .inl ⟨v, r', rfl, hq⟩

/-- **The start memory has the state of `Io.Threaded`'s slot.** -/
theorem start : Has (Clocks t fun _ => 0) := by
  have hns : m₀.NoStack := Mem.noStack_of_stacks (Mem.ofGlobals_stacks .fresh gs).1
  let A := (m₀.blocks[0]?.map (·.addr)).getD 0
  have hA : 0 < A ∧ A < 2 ^ 64 ∧ A % 8 = 0 ∧ (m₀.blocks[0]?).map (·.addr) = some A := by decide +kernel
  obtain ⟨h0, h1, h2, hb⟩ := hA
  obtain ⟨blk, hb, hblk⟩ := Option.map_eq_some_iff.mp hb
  have hh : Holds m₀ rnil ⟨m₀.fheap, Know.none, Ghost.unit⟩ :=
    ⟨fun _ => .inl rfl, SMatch.of_fmatch (by simpa using FMatch.fheap m₀) fun _ => by
      rw [Ghost.add_unit]; exact SCell.empty_zero,
      Know.sub_none _, Know.sub_none _, by simpa [Ghost.add_unit] using GOk.unit hns⟩
  have hh := ((hh.addKnow (Know.sub_single ⟨blk, hb, hblk⟩ : Know.Sub (.single (.addr 0 A)) m₀.kn)).addPlain hns
    fun _ => rfl).addEnv .clock fun _ => rfl
  have hp : (threadedAt t ⋆ plain) ⟨FHeap.empty, Know.single (.addr 0 A), Ghost.plain⟩ :=
    ⟨⟨FHeap.empty, Know.single (.addr 0 A), Ghost.unit⟩, ⟨FHeap.empty, Know.none, Ghost.plain⟩,
      FHeap.disjoint_empty _, by simp [Know.union_none, Ghost.unit_add],
      ⟨0, A, sep_lift.2 ⟨⟨rfl, Int.le_refl 0, h0, h1, h2⟩, rfl, rfl, rfl⟩⟩, plain_intro⟩
  obtain ⟨r₁, r₂, hd, he, hc, hr⟩ := envOwn_sep_intro (k := .clock) (v := m₀.env .clock) hp
  refine ⟨_, ⟨m₀.fheap, Know.none, Ghost.unit⟩, ⟨r₁, r₂, hd, he, clocksFrom_intro _ hc, hr⟩, ?_⟩
  simpa [Know.none_union, Ghost.unit_add] using hh

/-- **A clock with order gives reads in order**, at a monotone clock and whatever its state is. -/
theorem order {D mono : Io_Clock → Prop} {V : Io_Clock → Int → Prop} {R : (Io_Clock → Int) → FAssn}
    {now : Option Ptr × Io_Clock → ConcM Tgt Io_Timestamp}
    (h : ∀ lo, FnSpec (clockOrdPre D (some t) R lo) (clockOrdPost mono nanos V R lo) now)
    {c : Io_Clock} (hD : D c) (hm : mono c) {lo : Io_Clock → Int} (hR : Has (R lo)) {a b : Int}
    (ho : out (twice now c) = some (.ok (a, b))) : a ≤ b := by
  have ht : CTriple (R lo) (twice now c) (fun p => ⟪p.1 ≤ p.2⟫ ⋆ FAssn.ex R) := by
    fsym [FnSpec.clockOrd h c hD hm]
  rcases of_run ht hR ho with ⟨v, r, e, hq⟩ | e
  · cases e; exact (sep_lift.1 hq).1
  · cases e

/-- The order of the contract at `awake` is the order of the run. -/
theorem threaded_order : (5000000007 : Int) ≤ 5000000008 :=
  order (now_slot setBack_mono setBack_lt t) (c := .awake) rfl ⟨_, rfl, rfl⟩ start threaded_awake

/-- **`wallNow` is no clock with order**: no clocks `D` with `awake`, no range `V` and no state `R` that
the program has at the start make it meet the contract. -/
theorem wall_no_clock {D : Io_Clock → Prop} (hD : D .awake) {V : Io_Clock → Int → Prop}
    {R : (Io_Clock → Int) → FAssn} {lo : Io_Clock → Int} (hR : Has (R lo)) :
    ¬ ∀ lo, FnSpec (clockOrdPre D (some t) R lo) (clockOrdPost (KindMono osClock) nanos V R lo)
      (fun a => wallNow a.1 a.2) := fun h =>
  absurd (order h hD ⟨_, rfl, rfl⟩ hR wall_awake) (by decide)

/-- **`Io.Threaded.now` is no clock that includes a CPU clock.** -/
theorem cpu_no_clock {D mono : Io_Clock → Prop} (hD : D .cpu_process) {V : Io_Clock → Int → Prop}
    {R : (Io_Clock → Int) → FAssn} {lo : Io_Clock → Int} (hR : Has (R lo)) :
    ¬ ∀ lo, FnSpec (clockOrdPre D (some t) R lo) (clockOrdPost mono nanos V R lo)
      (fun a => Io_Threaded_now a.1 a.2) := fun h => by
  rcases of_run (FnSpec.clockOrd_any h _ hD lo) hR threaded_cpu with ⟨_, _, e, -⟩ | e <;> cases e

end IoClock.V0_16_0.Runs
