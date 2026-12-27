import Air2Lean.SemCallers
import ZigLean.Mem.Noalias
import ZigLean.Mem.Thread

/-!
What the congruence of a run up to the reads of its thread needs (V02, `Sem.run_congr`,
docs/air-semantics.md §Callers with memory).

* **The primitives without it.** `Zig.naEnter` and `Zig.naMark` (the scopes of `noalias` parameters
  count the entries of the footprint) and `Zig.forkWith` (the child starts with the clock of its
  parent, which counts the parent's reads) observe the reads: `naEnter_not`, `naMark_not`,
  `forkWith_not`. A body in `Zig.MemM` runs none of them, and `run_congr` is about those; a spawn, which
  only a body in `Zig.ConcM` runs, forks.
* **The hypothesis `Mem.ReadsWf`.** For `entries` and `threads` a memory with every other condition, from
  which a step succeeds and the same step after two reads of the same byte is a race (or the other way
  round): `entries_needed`, `threads_needed`. For `own` two memories that differ in one read of the
  running thread, one with every condition and one without `own`: a store succeeds in the first and is a
  race in the second (`own_needed`). Without `running` (the thread has a clock), one read breaks
  `entries` (`running_needed`). No run from `Mem.ofGlobals` reaches such a memory.
* **The escape `ReadErr`** of a caller's theorem (`Sem.RelN`). `caller(s) = first(s)` with
  `first(s) = s[0]`: from a slice whose second item is undefined the program returns the first item
  (`check caller.unread.run`), and the generated caller, which reads the slice whole, ends in the error
  of that read (`check caller.unread.read`; its control `check caller.read.read`).

`lean --run` prints one `check ok <name>` or `check FAILED <name>` line per check and fails when
any check failed.
-/

namespace ReadCongrTest

open Air2Lean Air2Lean.Sem

/-! ## The primitives that observe the reads -/

/-- The memory at program start with one global of one byte. -/
def m₀ : Zig.Mem := .ofGlobals .fresh [(#[.int 7], 1, .global)]

/-- `m₀` after one read. -/
def m₁ : Zig.Mem := Near.recorded m₀ 0 0 1 .read

theorem near : Near m₀ m₁ :=
  have wf := readsWf_ofGlobals ..
  .of_upToReads ((UpToReads.refl m₀).recordAt 0 0 1) wf (wf.recorded 0 0 1 .read)

/-- `x` leaves two memories that differ in `f`, which `Near` memories share. -/
theorem not_congr {α : Type} {x : Zig.MemM α} {m m' : Zig.Mem} (h : Near m m') (f : Zig.Mem → Nat)
    (hf : ∀ a b, Near a b → f b = f a)
    (hne : (match (x.run m).run, (x.run m').run with
      | some (.ok p), some (.ok q) => f p.2 != f q.2
      | _, _ => false) = true) : ¬ReadCongr x := by
  intro hc
  have hr := hc.run m m' h
  unfold RelR at hr
  split at hne
  · rename_i hp hq
    simp only [hp, hq] at hr
    simp [hf _ _ hr.2] at hne
  · cases hne

/-- `noalias` scopes count the footprint's entries. -/
theorem naEnter_not : ¬ReadCongr Zig.naEnter :=
  not_congr near (fun m => (m.noalias[0]!).seen)
    (fun _ _ h => (congrArg (fun m : Zig.Mem => (m.noalias[0]!).seen) h.rest :)) (by decide +kernel)

/-- The memories in the scope of a call. -/
def scope (m : Zig.Mem) : Zig.Mem := { m with noalias := #[{ tid := 0, seen := 0 }] }

theorem near_scope : Near (scope m₀) (scope m₁) := near.update (M := scope m₀) rfl rfl rfl

/-- The mark after an instruction logs the reads since the last one. -/
theorem naMark_not : ¬ReadCongr (Zig.naMark (some 0) none) :=
  not_congr near_scope (fun m => (m.noalias[0]!).seen)
    (fun _ _ h => (congrArg (fun m : Zig.Mem => (m.noalias[0]!).seen) h.rest :)) (by decide +kernel)

/-- A new thread has observed the reads of its parent: they are in its clock. -/
theorem forkWith_not (gated : Bool) : ¬ReadCongr (Zig.Thread.forkWith gated) := by
  refine not_congr near (fun m => if m.current = 1 then 0 else (m.clocks[1]!).get 0) (fun a b h => ?_)
    (by cases gated <;> decide +kernel)
  rw [h.current]
  split
  · rfl
  · rw [h.others 1 (Ne.symm ‹_›)]

/-! ## The hypothesis -/

/-- Outcome of a run: `none` without behaviour, else its error if any. -/
def outcome {α : Type} (x : Zig.MemM α) (m : Zig.Mem) : Option (Option Zig.Error) :=
  match (x.run m).run with
  | some (.ok _) => some none
  | some (.error e) => some (some e)
  | none => none

def p : Zig.Ptr := ⟨some 0, 0⟩

/-- The step, and the step after two reads, as a caller that reads a slice does them. -/
def store : Zig.MemM Unit := Zig.store (α := BitVec 8) 1 p 9
def after {α : Type} (x : Zig.MemM α) : Zig.MemM α := do
  discard <| Zig.load (BitVec 8) 1 p
  discard <| Zig.load (BitVec 8) 1 p
  x

/-- Two threads that run, the clock `c` of the second, and one access to byte 0 of the block. -/
def two (c : Zig.VClock) (e : Zig.FootprintEntry) : Zig.Mem :=
  { m₀ with clocks := #[#[], c], threads := #[{ spawner := 0, joined := true }, { spawner := 0, joined := false }],
            footprint := #[e] }

/-- The conditions `entries`, `threads` and `own` of `Mem.ReadsWf` on `two c e`, for a kernel
computation (`conds_iff`). -/
def conds (c : Zig.VClock) (e : Zig.FootprintEntry) : Bool × Bool × Bool :=
  (e.clock.get 0 == 0, c.get 0 == 0, e.tid != 0 || Zig.VClock.le e.clock (Near.next (two c e)))

theorem conds_iff {c : Zig.VClock} {e : Zig.FootprintEntry} :
    conds c e = (true, true, true) ↔ (two c e).ReadsWf := by
  simp only [conds, Prod.mk.injEq, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  case mpr =>
    intro h
    have he : e ∈ (two c e).footprint := by simp [two]
    exact ⟨Nat.le_zero.mp (h.entries e he),
      Nat.le_zero.mp (h.threads 1), Classical.or_iff_not_imp_left.mpr fun ht => h.own e he (Classical.not_not.mp ht)⟩
  rintro ⟨h1, h2, h3⟩
  refine ⟨Nat.succ_pos 1, fun e' he => ?_, fun t => ?_, fun e' he ht => ?_⟩
  · obtain rfl : e' = e := by simpa [two] using he
    exact Nat.le_of_eq h1
  · rcases t with _ | _ | t
    · exact Nat.le_refl _
    · exact Nat.le_of_eq h2
    · rw [show (two c e).clocks[t + 2]! = #[] by simp [two]; rfl]; exact Nat.zero_le _
  · obtain rfl : e' = e := by simpa [two] using he
    exact h3.resolve_left fun h => h ht

/-- An access of thread 1 that has observed two accesses of thread 0, which has made none. -/
def eEntries : Zig.FootprintEntry := { tid := 1, clock := #[2, 1], block := 0, off := 0, len := 1, kind := .write }

/-- **`entries` is needed**: the store is ordered before the access that has observed it, and after two
reads it races with it. -/
theorem entries_needed : conds #[] eEntries = (false, true, true) ∧
    outcome store (two #[] eEntries) = some none ∧
    outcome (after store) (two #[] eEntries) = some (some .illegal) := by
  decide +kernel

/-- An own access that has observed an access of thread 1 that thread 0 has not. -/
def eOwn : Zig.FootprintEntry := { tid := 0, clock := #[0, 1], block := 0, off := 0, len := 1, kind := .read }

/-- **`own` is needed**: the store races with an earlier read of its own thread. Without that read the
memory is the same, and the store succeeds. -/
theorem own_needed : conds #[] eOwn = (true, true, false) ∧
    outcome store { two #[] eOwn with footprint := #[] } = some none ∧
    outcome store (two #[] eOwn) = some (some .illegal) := by
  decide +kernel

/-- An access of thread 1, which ran on and observed two accesses of thread 0. -/
def eThreads : Zig.FootprintEntry := { tid := 1, clock := #[0, 1], block := 0, off := 0, len := 1, kind := .read }

/-- **`threads` is needed**: the end of the block races with the access of a thread that is not known to
be over, and after two reads it does not. -/
theorem threads_needed : conds #[2] eThreads = (true, false, true) ∧
    outcome (Zig.free p) (two #[2] eThreads) = some (some .illegal) ∧
    outcome (after (Zig.free p)) (two #[2] eThreads) = some none := by
  decide +kernel

/-- `m₀` with a running thread that has no clock. -/
def noClock : Zig.Mem := { m₀ with clocks := #[] }

/-- **`running` is needed** for the others to last: `noClock` has them (no access, and every clock is
empty), and after one read the footprint has an access that has observed more accesses of the running
thread than its clock counts (`Mem.ClockWf` fails). -/
theorem running_needed : noClock.footprint = #[] ∧ noClock.clocks = #[] ∧
    (match ((Zig.load (BitVec 8) 1 p).run noClock).run with
      | some (.ok (_, m)) => m.footprint.any fun e => (m.clocks[m.current]!).get m.current < e.clock.get m.current
      | _ => false) = true :=
  ⟨rfl, rfl, by decide +kernel⟩

/-! ## The escape of a read error -/

def tU8 : TyId := 0
def tSlice : TyId := 1
def tNoret : TyId := 2
def tUsize : TyId := 3

def types : Array Ty := #[.int false 8, .ptr "slice" true tU8, .noreturn, .int false 64]
def layouts : Array Layout :=
  #[{ size := some 1, align := some 1 }, { size := some 16, align := some 8, ptrAlign := some 1 }, {},
    { size := some 8, align := some 8 }]

def fn (name : String) (body : Array Inst) : Func :=
  { dialect := .ofVersion .v0_17_1, name, params := #[tSlice], ret := tU8, types, layouts, globals := #[], body }

/-- `first(s) = s[0]`. -/
def first : Func := fn "t.first" #[⟨0, tSlice, .arg 0⟩, ⟨1, tU8, .sliceElemVal (.inst 0) (.int tUsize 0)⟩, ⟨2, tNoret, .ret (.inst 1)⟩]
/-- `caller(s) = first(s)`. -/
def caller : Func :=
  fn "t.caller" #[⟨0, tSlice, .arg 0⟩, ⟨1, tU8, .call (.func "t.first" false) #[.inst 0]⟩, ⟨2, tNoret, .ret (.inst 1)⟩]
def prog : Prog := { funcs := #[first, caller] }
instance : Models prog := .empty rfl

/-- Two items, the second one undefined. -/
def mUndef : Zig.Mem :=
  { blocks := #[{ bytes := #[.int 7, .undef], align := 1, kind := .heap, live := true, addr := 4096 }] }
def mInit : Zig.Mem :=
  { blocks := #[{ bytes := #[.int 7, .int 8], align := 1, kind := .heap, live := true, addr := 4096 }] }
def s : Zig.Slice := ⟨p, 2⟩

def value (x : Zig.MemM Value) (m : Zig.Mem) : Option (Except Zig.Error Value) := (x.run' m).run

structure Check where
  name : String
  ok : Bool

def checks : List Check := [
  ⟨"caller.unread.run", value (run prog "t.caller" [.slice s]) mUndef == some (.ok (.int false 8 7))⟩,
  ⟨"caller.unread.read", outcome (Zig.readSlice (BitVec 8) 1 s) mUndef == some (some .unspecified)⟩,
  ⟨"caller.read.read", outcome (Zig.readSlice (BitVec 8) 1 s) mInit == some none⟩]

end ReadCongrTest

def main : IO Unit := do
  let mut failed := 0
  for check in ReadCongrTest.checks do
    if check.ok then IO.println s!"check ok {check.name}"
    else
      failed := failed + 1
      IO.println s!"check FAILED {check.name}"
  IO.println s!"checks: {ReadCongrTest.checks.length}, failed: {failed}"
  if failed != 0 then throw (IO.userError s!"{failed} read-congruence checks failed")
