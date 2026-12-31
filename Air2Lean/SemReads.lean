import Air2Lean.SemView

/-!
# The congruence of a run up to the reads of its thread (V02)

A generated function with memory that calls a function of slices reads the slices first
(`Zig.readSlice`) and passes the items on. The AIR callee reads only the items that it needs. The two
runs go on from memories with other read entries in the footprint and another number of accesses in the
running thread's clock (`docs/air-semantics.md` §Pure-function slices).

`Near m m'` states what the memories share, on the memories whose bookkeeping fits the running thread
(`Mem.ReadsWf`). `ReadCongr x`: `x` does the same from two such memories and leaves two such memories.
This module proves it for every primitive of `Zig.MemM` that the interpreter runs;
`Air2Lean/SemCallers.lean` lifts it to the interpreter's run.
-/

namespace Air2Lean.Sem

open Zig

/-! ## Memories up to the reads of the running thread -/

/-- The running thread's clock at its next access. -/
abbrev Near.next (m : Mem) : VClock := VClock.bump m.clocks[m.current]! m.current

/-- The bookkeeping of the race check fits the running thread: the thread has a clock (`running`), no
recorded access (`entries`) and no other thread (`threads`) has observed an access of it that it has not
made yet, and its next access has observed its earlier ones (`own`). Every memory that a run from
`Mem.ofGlobals` reaches has this property (`readsWf_ofGlobals`, `run_congr`). Without any one of the
last three, reads change the outcome of a later step; without the first, an access does not keep the
others (tests/roadmap/air-semantics/ReadCongr.lean). -/
structure _root_.Zig.Mem.ReadsWf (m : Mem) : Prop where
  running : m.current < m.clocks.size
  entries : m.ClockWf
  threads : ∀ t : ThreadId, (m.clocks[t]!).get m.current ≤ (m.clocks[m.current]!).get m.current
  own : ∀ e ∈ m.footprint, e.tid = m.current → VClock.le e.clock (Near.next m) = true

/-- The clock `c` without the component of the thread `t`. -/
def offOwn (t : ThreadId) (c : VClock) : ThreadId → Nat := fun i => if i = t then 0 else c.get i

/-- The entry `e` is no plain read of the thread `t`. -/
def notOwnRead (t : ThreadId) (e : FootprintEntry) : Bool := !(e.tid == t && e.kind == .read)

/-- What the entry `e` says up to the number of accesses of the thread `t`: an entry of another thread
is itself, one of `t` is without `t`'s component of its clock. -/
def entryUpTo (t : ThreadId) (e : FootprintEntry) : FootprintEntry × (ThreadId → Nat) :=
  if e.tid = t then ({ e with clock := #[] }, offOwn t e.clock) else (e, fun _ => 0)

/-- **Memories up to the reads of the running thread.** `m` and `m'` agree in every field but the
footprint and the running thread's clock. The footprints agree without the plain reads of the running
thread, and the running thread's clock (also as its other accesses recorded it) agrees in every
component but its own, the number of its accesses. The relation is an equivalence on the memories with
`Mem.ReadsWf`. -/
structure Near (m m' : Mem) : Prop where
  rest : { m' with footprint := m.footprint, clocks := m.clocks } = m
  size : m'.clocks.size = m.clocks.size
  others : ∀ t : ThreadId, t ≠ m.current → m'.clocks[t]! = m.clocks[t]!
  clock : offOwn m.current m'.clocks[m.current]! = offOwn m.current m.clocks[m.current]!
  entries : (m'.footprint.toList.filter (notOwnRead m.current)).map (entryUpTo m.current) =
    (m.footprint.toList.filter (notOwnRead m.current)).map (entryUpTo m.current)
  left : m.ReadsWf
  right : m'.ReadsWf

namespace Near

theorem refl {m : Mem} (h : m.ReadsWf) : Near m m := ⟨rfl, rfl, fun _ _ => rfl, rfl, rfl, h, h⟩

theorem current {m m' : Mem} (h : Near m m') : m'.current = m.current := (congrArg Mem.current h.rest :)
theorem threads {m m' : Mem} (h : Near m m') : m'.threads = m.threads := (congrArg Mem.threads h.rest :)
theorem blocks {m m' : Mem} (h : Near m m') : m'.blocks = m.blocks := (congrArg Mem.blocks h.rest :)

/-- The second memory is the first with another footprint and other clocks. -/
theorem eq_with {m m' : Mem} (h : Near m m') :
    m' = { m with footprint := m'.footprint, clocks := m'.clocks } := by
  conv => rhs; rw [← h.rest]

theorem symm {m m' : Mem} (h : Near m m') : Near m' m := by
  have hc := h.current
  refine ⟨h.eq_with.symm, h.size.symm, ?_, ?_, ?_, h.right, h.left⟩
  · intro t ht; exact (h.others t (hc ▸ ht)).symm
  · rw [hc]; exact h.clock.symm
  · rw [hc]; exact h.entries.symm

theorem trans {m₁ m₂ m₃ : Mem} (h : Near m₁ m₂) (h' : Near m₂ m₃) : Near m₁ m₃ := by
  have hc := h.current
  refine ⟨?_, h'.size.trans h.size, ?_, ?_, ?_, h.left, h'.right⟩
  · conv => rhs; rw [← h.rest, ← h'.rest]
  · intro t ht; rw [h'.others t (hc ▸ ht), h.others t ht]
  · have := h'.clock; rw [hc] at this; exact this.trans h.clock
  · have := h'.entries; rw [hc] at this; exact this.trans h.entries

/-- A step that keeps the running thread, the footprint and the clocks, and changes every other field
alike. -/
theorem update {m m' M : Mem} (h : Near m m') (hc : M.current = m.current)
    (hf : M.footprint = m.footprint) (hk : M.clocks = m.clocks) :
    Near M { M with footprint := m'.footprint, clocks := m'.clocks } := by
  have hc' := h.current
  refine ⟨by cases M; rfl, by simpa only [hk] using h.size, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hc, hk] using h.others
  · simpa only [hc, hk] using h.clock
  · simpa only [hc, hf] using h.entries
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hc, hk]; exact h.left.running
    · unfold Mem.ClockWf; rw [hc, hk, hf]; exact h.left.entries
    · rw [hc, hk]; exact h.left.threads
    · unfold next; rw [hc, hk, hf]; exact h.left.own
  · refine ⟨?_, ?_, ?_, ?_⟩
    · show M.current < _; rw [hc, ← hc']; exact h.right.running
    · unfold Mem.ClockWf; dsimp only; rw [hc, ← hc']; exact h.right.entries
    · dsimp only; rw [hc, ← hc']; exact h.right.threads
    · unfold next; dsimp only; rw [hc, ← hc']; exact h.right.own

/-- A run that only reads, as `UpToReads` states it, reaches a memory up to reads. -/
theorem of_upToReads {m m' : Mem} (h : UpToReads m m') (hm : m.ReadsWf) (hm' : m'.ReadsWf) :
    Near m m' := by
  obtain ⟨rs, hfp, hrs⟩ := h.reads
  refine ⟨h.rest, h.clocks_size, ?_, ?_, ?_, hm, hm'⟩
  · intro t ht
    rw [h.clocks, Array.set!_eq_setIfInBounds]
    simp only [getElem!_def, Array.getElem?_setIfInBounds, Ne.symm ht, ite_false]
  · funext i
    unfold offOwn
    split
    · rfl
    · exact h.observed i ‹_›
  · have : rs.toList.filter (notOwnRead m.current) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      obtain ⟨h1, h2⟩ := hrs e (Array.mem_toList_iff.mp he)
      simp [notOwnRead, h1, h2]
    rw [hfp, Array.toList_append, List.filter_append, this, List.append_nil]

/-! ### The checks of an access -/

theorem get_next {m m' : Mem} (h : Near m m') {i : ThreadId} (hi : i ≠ m.current) :
    (next m').get i = (next m).get i := by
  have hc := congrFun h.clock i
  simp only [offOwn, ite_eq_right hi] at hc
  simp only [next, h.current]
  rw [VClock.get_bump_ne _ _ _ hi, VClock.get_bump_ne _ _ _ hi, hc]

theorem _root_.Zig.Mem.ReadsWf.lt_next {m : Mem} {c : VClock}
    (h : c.get m.current ≤ (m.clocks[m.current]!).get m.current) :
    c.get m.current < (next m).get m.current := by
  rw [VClock.get_bump_self]; omega

/-- Whether an earlier clock is below the running thread's next one does not depend on the number of
its accesses. -/
theorem le_next {m m' : Mem} (h : Near m m') {c : VClock}
    (hc : c.get m.current ≤ (m.clocks[m.current]!).get m.current)
    (hc' : c.get m.current ≤ (m'.clocks[m.current]!).get m.current) :
    VClock.le c (next m') = VClock.le c (next m) := by
  rw [Bool.eq_iff_iff, VClock.le_iff, VClock.le_iff]
  refine forall_congr' fun i => ?_
  by_cases hi : i = m.current
  · subst hi
    have h1 := Mem.ReadsWf.lt_next hc
    have h2 := Mem.ReadsWf.lt_next (m := m') (c := c) (by rw [h.current]; exact hc')
    rw [h.current] at h2
    constructor <;> intro <;> omega
  · rw [h.get_next hi]

/-- The next clock is above no earlier one. -/
theorem _root_.Zig.Mem.ReadsWf.next_le {m : Mem} {c : VClock}
    (hc : c.get m.current ≤ (m.clocks[m.current]!).get m.current) : VClock.le (next m) c = false :=
  VClock.le_eq_false (Mem.ReadsWf.lt_next hc)

/-- An entry that is no access of the running thread is in both footprints. -/
theorem mem_other {m m' : Mem} (h : Near m m') {e : FootprintEntry} (he : e ∈ m.footprint)
    (ht : e.tid ≠ m.current) : e ∈ m'.footprint := by
  have hk : e ∈ m.footprint.toList.filter (notOwnRead m.current) :=
    List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr he, by simp [notOwnRead, ht]⟩
  have := List.mem_map_of_mem (f := entryUpTo m.current) hk
  rw [← h.entries, List.mem_map] at this
  obtain ⟨e', he', heq⟩ := this
  have he'' := Array.mem_toList_iff.mp (List.mem_filter.mp he').1
  unfold entryUpTo at heq
  rw [ite_eq_right ht] at heq
  split at heq
  · rename_i ht'
    have := congrArg (·.1.tid) heq
    exact absurd (this.symm.trans ht') ht
  · cases (Prod.mk.inj heq).1; exact he''

/-- The race check's outcome for one entry. -/
def raceOf (c : VClock) (b : BlockId) (o n : Nat) (k : AccessKind) (e : FootprintEntry) : Option Error :=
  if e.block == b && 0 < n && 0 < e.len && o < e.off + e.len && e.off < o + n &&
    VClock.concurrent e.clock c then racePair e.kind k else none

theorem raceAt_none {fp : Array FootprintEntry} {c : VClock} {b : BlockId} {o n : Nat} {k : AccessKind} :
    raceAt fp c b o n k = none ↔ ∀ e ∈ fp, raceOf c b o n k e = none :=
  Array.findSome?_eq_none_iff

theorem raceAt_cases (fp : Array FootprintEntry) (c : VClock) (b : BlockId) (o n : Nat) (k : AccessKind) :
    raceAt fp c b o n k = none ∨ raceAt fp c b o n k = some .illegal := by
  cases h : raceAt fp c b o n k with
  | none => exact .inl rfl
  | some err =>
    obtain ⟨e, _, he⟩ := Array.exists_of_findSome?_eq_some h
    right
    split at he
    · unfold racePair at he
      split at he <;> cases he
      rfl
    · cases he

theorem raceAt_none_of {m m' : Mem} (h : Near m m') {b : BlockId} {o n : Nat} {k : AccessKind}
    (h' : raceAt m'.footprint (next m') b o n k = none) : raceAt m.footprint (next m) b o n k = none := by
  rw [raceAt_none] at h' ⊢
  intro e he
  by_cases ht : e.tid = m.current
  · have hle := h.left.own e he ht
    simp only [raceOf, VClock.concurrent, next, hle, Bool.not_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ite_false]
  · have hwf := h.left.entries e he
    have he' := h.mem_other he ht
    have hwf' := h.right.entries e he'
    rw [h.current] at hwf'
    have := h' e he'
    simp only [raceOf, VClock.concurrent] at this ⊢
    simp only [h.le_next hwf hwf', Mem.ReadsWf.next_le (m := m') (by rw [h.current]; exact hwf')] at this
    simp only [Mem.ReadsWf.next_le hwf]
    exact this

/-- **The race check** gives both memories the same answer. -/
theorem raceCheck_eq {m m' : Mem} (h : Near m m') (b : BlockId) (o n : Nat) (k : AccessKind) :
    raceCheck m' (next m') b o n k = raceCheck m (next m) b o n k := by
  have hs : m'.solo = m.solo := by unfold Mem.solo; rw [h.current, h.threads]
  have he : m'.isErrno b = m.isErrno b := by unfold Mem.isErrno; rw [h.blocks]
  unfold raceCheck
  rw [hs, he]
  split
  · rfl
  · rcases raceAt_cases m.footprint (next m) b o n k with h1 | h1 <;>
      rcases raceAt_cases m'.footprint (next m') b o n k with h2 | h2 <;> rw [h1, h2]
    · rw [h.symm.raceAt_none_of h1] at h2; cases h2
    · rw [h.raceAt_none_of h2] at h1; cases h1

theorem freeRaces_of {m m' : Mem} (h : Near m m') {b : BlockId} {n : Nat}
    (hr : m.freeRaces b n = true) : m'.freeRaces b n = true := by
  unfold Mem.freeRaces at hr ⊢
  simp only [Array.any_eq_true'] at hr ⊢
  obtain ⟨e, he, hr⟩ := hr
  have ht : e.tid ≠ m.current := by
    intro ht; simp [ht] at hr
  have he' := h.mem_other he ht
  refine ⟨e, he', ?_⟩
  have hwf' := h.right.entries e he'
  have hwt' := h.right.threads e.tid
  rw [h.current] at hwf' hwt'
  rw [h.others _ ht] at hwt'
  rw [show VClock.le e.clock (VClock.bump m'.clocks[m'.current]! m'.current) = _ from
      h.le_next (h.left.entries e he) hwf', h.others _ ht,
    show VClock.le m.clocks[e.tid]! (VClock.bump m'.clocks[m'.current]! m'.current) = _ from
      h.le_next (h.left.threads e.tid) hwt', h.current, h.threads]
  exact hr

/-- **The race check of the end of a block** gives both memories the same answer. -/
theorem freeRaces_eq {m m' : Mem} (h : Near m m') (b : BlockId) (n : Nat) :
    m'.freeRaces b n = m.freeRaces b n := by
  rw [Bool.eq_iff_iff]; exact ⟨h.symm.freeRaces_of, h.freeRaces_of⟩

/-- **One recorded access**: `m` with the access of the running thread. -/
def recorded (m : Mem) (b : BlockId) (o n : Nat) (k : AccessKind) : Mem :=
  { m with
    clocks := m.clocks.set! m.current (next m)
    footprint := m.footprint.push { tid := m.current, clock := next m, block := b, off := o, len := n, kind := k }
    scOff := m.scOffIf (m.writesCompared b o n k) }

/-- The clocks after an access. -/
theorem get!_set! {m : Mem} (hr : m.current < m.clocks.size) (t : ThreadId) :
    (m.clocks.set! m.current (next m))[t]! = if t = m.current then next m else m.clocks[t]! := by
  rw [Array.set!_eq_setIfInBounds]
  simp only [getElem!_def, Array.getElem?_setIfInBounds]
  by_cases h : t = m.current
  · subst h; simp [hr]
  · simp [h, Ne.symm h]

theorem _root_.Zig.Mem.ReadsWf.recorded {m : Mem} (h : m.ReadsWf) (b : BlockId) (o n : Nat)
    (k : AccessKind) : (recorded m b o n k).ReadsWf := by
  have hown := get!_set! h.running m.current
  rw [ite_eq_left rfl] at hown
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Near.recorded, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact h.running
  · intro e he
    simp only [Near.recorded, Array.mem_push] at he ⊢
    rw [hown]
    rcases he with he | rfl
    · exact Nat.le_of_lt (Mem.ReadsWf.lt_next (h.entries e he))
    · exact Nat.le_refl _
  · intro t
    simp only [Near.recorded]
    rw [hown, get!_set! h.running]
    split
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (Mem.ReadsWf.lt_next (h.threads t))
  · intro e he ht
    simp only [Near.recorded, Array.mem_push, next] at he ht ⊢
    have hle : VClock.le (next m) (VClock.bump (m.clocks.set! m.current (next m))[m.current]! m.current) = true := by
      rw [hown]; exact VClock.le_bump _ _
    rcases he with he | rfl
    · exact VClock.le_trans (h.own e he ht) hle
    · exact hle

/-- Recording the same access keeps the memories equal up to reads, of every kind. -/
theorem record {m m' : Mem} (h : Near m m') (b : BlockId) (o n : Nat) (k : AccessKind) :
    Near (recorded m b o n k) (recorded m' b o n k) := by
  have hc := h.current
  have hs : m'.scOffIf (m'.writesCompared b o n k) = m.scOffIf (m.writesCompared b o n k) := by
    rw [h.eq_with]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, h.left.recorded b o n k, h.right.recorded b o n k⟩
  · have he := h.eq_with
    generalize m'.footprint = fp, m'.clocks = ck at he
    subst he
    rfl
  · simp only [recorded, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact h.size
  · intro t ht
    simp only [recorded] at ht ⊢
    rw [get!_set! h.left.running, get!_set! h.right.running, ite_eq_right ht, ite_eq_right (hc ▸ ht)]
    exact h.others t ht
  · simp only [recorded]
    rw [get!_set! h.left.running, ite_eq_left rfl, get!_set! h.right.running, ite_eq_left hc.symm]
    funext i
    unfold offOwn
    split
    · rfl
    · exact h.get_next ‹_›
  · simp only [recorded, Array.toList_push, List.filter_append, List.map_append, hc]
    rw [h.entries]
    congr 1
    simp only [List.filter_cons, List.filter_nil]
    have : (notOwnRead m.current { tid := m.current, clock := next m', block := b, off := o, len := n, kind := k }) =
        notOwnRead m.current { tid := m.current, clock := next m, block := b, off := o, len := n, kind := k } := rfl
    rw [this]
    split
    · simp only [List.map_cons, List.map_nil, entryUpTo, ite_true]
      congr 2
      funext i
      unfold offOwn
      split
      · rfl
      · exact h.get_next ‹_›
    · rfl

/-- **Revived bytes** (`Mem.forgetFrom`): forgetting the accesses to the end of a block keeps the
memories equal up to reads. An entry's clock takes no part in what is forgotten. -/
theorem forgetFrom {m m' : Mem} (h : Near m m') (b : BlockId) (S : Nat) :
    Near (m.forgetFrom b S) (m'.forgetFrom b S) := by
  have hc := h.current
  have htid : ∀ e : FootprintEntry, (e.forgetFrom b S).tid = e.tid := by
    intro e; unfold FootprintEntry.forgetFrom; split
    · rfl
    · split <;> rfl
  have hkind : ∀ e : FootprintEntry, (e.forgetFrom b S).kind = e.kind := by
    intro e; unfold FootprintEntry.forgetFrom; split
    · rfl
    · split <;> rfl
  have hclock : ∀ e : FootprintEntry, (e.forgetFrom b S).clock = #[] ∨ (e.forgetFrom b S).clock = e.clock := by
    intro e; unfold FootprintEntry.forgetFrom; split
    · exact .inl rfl
    · split <;> exact .inr rfl
  have hwf : ∀ {m : Mem}, m.ReadsWf → (m.forgetFrom b S).ReadsWf := by
    intro m hm
    refine ⟨hm.running, ?_, hm.threads, ?_⟩
    · intro e he
      obtain ⟨e₀, h₀, rfl⟩ := Array.mem_map.mp he
      have := hm.entries e₀ h₀
      rcases hclock e₀ with hk | hk <;> rw [hk]
      · exact Nat.zero_le _
      · exact this
    · intro e he ht
      obtain ⟨e₀, h₀, rfl⟩ := Array.mem_map.mp he
      rcases hclock e₀ with hk | hk <;> rw [hk]
      · exact VClock.le_default _
      · exact hm.own e₀ h₀ ((htid e₀).symm.trans ht)
  refine ⟨?_, h.size, h.others, h.clock, ?_, hwf h.left, hwf h.right⟩
  · have he := h.eq_with
    generalize m'.footprint = fp, m'.clocks = ck at he
    subst he
    rfl
  · have hf : (notOwnRead m.current ∘ FootprintEntry.forgetFrom b S) = notOwnRead m.current := by
      funext e; simp only [Function.comp, notOwnRead, htid, hkind]
    let F : FootprintEntry × (ThreadId → Nat) → FootprintEntry × (ThreadId → Nat) := fun p =>
      (p.1.forgetFrom b S, if p.1.block = b ∧ S ≤ p.1.off then fun _ => 0 else p.2)
    have hF : (entryUpTo m.current ∘ FootprintEntry.forgetFrom b S) = F ∘ entryUpTo m.current := by
      funext e
      simp only [Function.comp, entryUpTo, htid, F]
      by_cases ht : e.tid = m.current
      · simp only [ht, ite_true]
        unfold FootprintEntry.forgetFrom
        by_cases h1 : e.block = b ∧ S ≤ e.off
        · simp only [h1, and_self, ite_true]
          congr 1
          funext i; unfold offOwn; split
          · rfl
          · exact Nat.le_zero.mp (VClock.le_iff.mp (VClock.le_default #[]) i)
        · simp only [h1, ite_false]
          split <;> rfl
      · simp only [ht, ite_false, ite_self]
    simp only [Mem.forgetFrom, Array.toList_map, List.filter_map, List.map_map, hf, hF]
    rw [← List.map_map, ← List.map_map, h.entries]

end Near

/-! ## The congruence of a computation

`ReadCongr x`: from two memories up to reads (`Near`), `x` has the same outcome and leaves two such
memories. Every primitive that the interpreter runs has it. A primitive that observes the footprint
itself or the running thread's clock has it not: `Zig.naEnter`, `Zig.naMark` (the `noalias` scopes count
the footprint's entries) and `Zig.forkWith` (the child starts with the clock); the interpreter runs none
of them (tests/roadmap/air-semantics/ReadCongr.lean has the counterexamples). -/

/-- The same value, and memories up to reads. -/
def SameUpTo {α : Type} (p q : α × Mem) : Prop := p.1 = q.1 ∧ Near p.2 q.2

/-- `x` does the same from memories up to reads. -/
structure ReadCongr {α : Type} (x : MemM α) : Prop where
  run : ∀ m m', Near m m' → RelR SameUpTo (x.run m) (x.run m')

namespace ReadCongr

variable {α β : Type}

theorem pure (a : α) : ReadCongr (Pure.pure a : MemM α) := ⟨fun _ _ h => relR_pure ⟨rfl, h⟩⟩

theorem lift (r : Result α) : ReadCongr (StateT.lift r : MemM α) := by
  refine ⟨fun m m' h => ?_⟩
  simp only [StateT.run_lift]
  unfold RelR
  rw [Result.run_bind', Result.run_bind']
  rcases r.run with _ | (e | a)
  · trivial
  · rfl
  · exact ⟨rfl, h⟩

theorem throw (e : Error) : ReadCongr (MonadExcept.throw e : MemM α) := ⟨fun _ _ _ => rfl⟩

theorem bind {x : MemM α} {f : α → MemM β} (hx : ReadCongr x) (hf : ∀ a, ReadCongr (f a)) :
    ReadCongr (x >>= f) := by
  refine ⟨fun m m' h => ?_⟩
  simp only [StateT.run_bind]
  refine relR_bind (hx.run m m' h) ?_
  rintro ⟨a, m₁⟩ ⟨b, m₂⟩ ⟨h1, h2⟩
  cases h1
  exact (hf a).run m₁ m₂ h2

theorem map {x : MemM α} (f : α → β) (hx : ReadCongr x) : ReadCongr (f <$> x) := by
  rw [← bind_pure_comp]; exact hx.bind fun _ => .pure _

theorem relR_map_self {r : Result (α × Mem)} (g : α × Mem → α × Mem)
    (h : ∀ p, r.run = some (.ok p) → SameUpTo p (g p)) : RelR SameUpTo r (g <$> r) := by
  unfold RelR
  rw [ExceptT.run_map]
  rcases hr : r.run with _ | (e | p)
  · trivial
  · rfl
  · exact h p hr

/-- A step whose run is `f`, which reads neither the footprint nor the clocks and keeps them. -/
theorem of_update {x : MemM α} (f : Mem → Result (α × Mem)) (hx : ∀ m, x.run m = f m)
    (hf : ∀ m fp ck, f { m with footprint := fp, clocks := ck } =
      (fun p => (p.1, { p.2 with footprint := fp, clocks := ck })) <$> f m)
    (hk : ∀ m p, (f m).run = some (.ok p) →
      p.2.current = m.current ∧ p.2.footprint = m.footprint ∧ p.2.clocks = m.clocks) :
    ReadCongr x := by
  refine ⟨fun m m' h => ?_⟩
  rw [hx, hx, h.eq_with, hf m m'.footprint m'.clocks]
  refine relR_map_self _ fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := hk m p hp
  exact ⟨rfl, h.update h1 h2 h3⟩

/-- A step that computes its result (`g`) from the memory without the footprint and the clocks, and
keeps the memory. -/
theorem of_read {x : MemM α} (g : Mem → Result α) (hx : ∀ m, x.run m = (fun a => (a, m)) <$> g m)
    (hg : ∀ m fp ck, g { m with footprint := fp, clocks := ck } = g m) : ReadCongr x :=
  of_update _ hx (fun m fp ck => by simp only [hg, Functor.map_map]) fun m p hp => by
    obtain ⟨a, _, rfl⟩ := Result.map_ok_inv hp
    exact ⟨rfl, rfl, rfl⟩

theorem get_read (g : Mem → Result α) (hg : ∀ m fp ck, g { m with footprint := fp, clocks := ck } = g m) :
    ReadCongr (do g (← get) : MemM α) :=
  of_read g (fun _ => rfl) hg

/-! ### The primitives -/

theorem access (p : Ptr) (n al : Nat) : ReadCongr (do (← get).access p n al : MemM (BlockId × Block × Nat)) :=
  get_read (·.access p n al) fun _ _ _ => rfl

theorem access_bind (p : Ptr) (n al : Nat) {k : BlockId × Block × Nat → MemM α} (hk : ∀ r, ReadCongr (k r)) :
    ReadCongr (do let r ← (← get).access p n al; k r) := by
  simpa only [bind_assoc] using (access p n al).bind hk

theorem recordAccess (b : BlockId) (o n : Nat) (k : AccessKind) : ReadCongr (Zig.recordAccess b o n k) := by
  refine ⟨fun m m' h => ?_⟩
  have hrun : ∀ m : Mem, (Zig.recordAccess b o n k).run m =
      match raceCheck m (Near.next m) b o n k with
      | some err => MonadExcept.throw err
      | none => Pure.pure ((), Near.recorded m b o n k) := by
    intro m
    simp only [Zig.recordAccess, StateT.run_bind, StateT.run_get, pure_bind]
    split <;> rename_i he <;> simp only [Near.next, he] <;> rfl
  rw [hrun, hrun, h.raceCheck_eq]
  split
  · rfl
  · exact relR_pure ⟨rfl, h.record b o n k⟩

theorem recordAccessIn (b : BlockId) (blk : Block) (o n : Nat) (k : AccessKind) :
    ReadCongr (Zig.recordAccessIn b blk o n k) := by
  unfold Zig.recordAccessIn
  split
  · split
    · exact .throw _
    · exact .pure _
  · exact .recordAccess ..

theorem loadBytes (p : Ptr) (n al : Nat) (k : AccessKind) : ReadCongr (Zig.loadBytes p n al k) :=
  access_bind _ _ _ fun _ => (recordAccessIn ..).bind fun _ => .pure _

theorem setBlock (b : BlockId) (blk : Block) :
    ReadCongr (do let m ← get; set { m with blocks := m.blocks.set! b blk } : MemM Unit) :=
  of_update (fun m => Pure.pure ((), { m with blocks := m.blocks.set! b blk })) (fun _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ hp => by cases hp; exact ⟨rfl, rfl, rfl⟩)

theorem storeBytes (p : Ptr) (al : Nat) (bs : Array Byte) (k : AccessKind) :
    ReadCongr (Zig.storeBytes p al bs k) := by
  have h := (get_read (·.accessW p bs.size al) fun _ _ _ => rfl).bind (f := fun r => do
    Zig.recordAccess r.1 r.2.2 bs.size k
    let m ← get
    set { m with blocks := m.blocks.set! r.1 { r.2.1 with bytes := writeBytes r.2.1.bytes r.2.2 bs } })
    fun r => (recordAccess ..).bind fun _ => setBlock _ _
  simpa only [Zig.storeBytes, bind_assoc] using h

theorem alloc (kind : BlockKind) (size al : Nat) : ReadCongr (Zig.alloc kind size al) :=
  of_update (fun m => if m.allocOk kind size al then
      Pure.pure ((⟨some m.blocks.size, 0⟩ : Ptr), m.afterAlloc kind size al) else MonadExcept.throw .stackOverflow)
    (fun m => by
      simp only [Zig.alloc, StateT.run_bind, StateT.run_get, pure_bind]
      split <;> rfl)
    (fun m fp ck => by
      show (if m.allocOk kind size al then _ else _) = _
      split <;> rfl)
    (fun m p hp => by split at hp <;> cases hp; exact ⟨rfl, rfl, rfl⟩)

theorem free (p : Ptr) : ReadCongr (Zig.free p) := by
  refine ⟨fun m m' h => ?_⟩
  simp only [Zig.free, StateT.run_bind, StateT.run_get, pure_bind]
  rw [h.blocks]
  split
  · rfl
  · split
    · split
      · rw [h.freeRaces_eq]
        split
        · rfl
        · rename_i b _ _ blk _ _ _
          refine relR_pure ⟨rfl, ?_⟩
          rw [h.eq_with]
          exact h.update (M := m.afterFree b blk) rfl rfl rfl
      · rfl
    · rfl

theorem tick : ReadCongr Zig.tick :=
  of_update (fun m => Pure.pure ((), { m with ticks := m.ticks + 1 })) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ hp => by cases hp; exact ⟨rfl, rfl, rfl⟩)

theorem enterFrame : ReadCongr Zig.enterFrame :=
  of_update (fun m => match (m.stackOf m.current).budget with
      | none => Pure.pure ((), m)
      | some S => if S < m.stackDepth m.current + frameBase then MonadExcept.throw .stackOverflow
        else Pure.pure ((), { m with stacks := m.pushEntry none frameBase }))
    (fun m => by
      simp only [Zig.enterFrame, StateT.run_bind, StateT.run_get, pure_bind]
      rcases (m.stackOf m.current).budget with _ | S
      · rfl
      · dsimp only; split <;> rfl)
    (fun m fp ck => by
      show (match (m.stackOf m.current).budget with | none => _ | some S => _) = _
      split
      · rfl
      · show (if _ < m.stackDepth m.current + frameBase then _ else _) = _
        split <;> rfl)
    (fun m p hp => by
      split at hp
      · cases hp; exact ⟨rfl, rfl, rfl⟩
      · split at hp <;> cases hp; exact ⟨rfl, rfl, rfl⟩)

theorem leaveFrame : ReadCongr Zig.leaveFrame :=
  of_update (fun m => Pure.pure ((), match (m.stackOf m.current).budget with
      | none => m
      | some _ => { m with stacks := setStackAt m.stacks m.current (m.stackOf m.current).closeFrame }))
    (fun _ => rfl)
    (fun m fp ck => by
      rw [map_pure]
      refine congrArg (fun M => (Pure.pure ((), M) : Result (Unit × Mem))) ?_
      show (match (m.stackOf m.current).budget with | none => _ | some _ => _) = _
      dsimp only
      split <;> rfl)
    (fun m p hp => by cases hp; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩)

theorem load {α : Type} [Enc α] (al : Nat) (p : Ptr) : ReadCongr (Zig.load α al p) :=
  (loadBytes ..).bind fun bs => get_read (fun m => decodeLoad m.blocks bs) fun _ _ _ => rfl

theorem ptrAddr (p : Ptr) : ReadCongr (Zig.ptrAddr p) :=
  of_read (fun m => match p.block with
      | none => if 0 ≤ p.off then Pure.pure p.off else MonadExcept.throw .unspecified
      | some b => match m.blocks[b]? with
        | some blk => Pure.pure (blk.addr + p.off)
        | none => MonadExcept.throw .illegal)
    (fun m => by
      rcases p with ⟨_ | b, o⟩
      · simp only [Zig.ptrAddr]
        split <;> rfl
      · simp only [Zig.ptrAddr, StateT.run_bind, StateT.run_get, pure_bind]
        rcases m.blocks[b]? with _ | blk <;> rfl)
    fun _ _ _ => rfl

theorem ptrFromAddr (n : Nat) : ReadCongr (Zig.ptrFromAddr n) :=
  of_read (fun m => (Prod.fst <$> (Zig.ptrFromAddr n).run m))
    (fun m => by
      simp only [Zig.ptrFromAddr, StateT.run_bind, StateT.run_get, pure_bind]
      split
      · rfl
      · rfl
      · split
        · rfl
        · split <;> rfl)
    fun _ _ _ => by
      simp only [Zig.ptrFromAddr, StateT.run_bind, StateT.run_get, pure_bind]
      split
      · rfl
      · rfl
      · split
        · rfl
        · split <;> rfl

theorem ptrProject (p : Ptr) (f : Ptr → Ptr) : ReadCongr (Zig.ptrProject p f) :=
  of_read (fun m => if f p = p ∨ ((f p).block = p.block ∧ m.inBounds p ∧ m.inBounds (f p)) then
      Pure.pure (f p) else if p.isUndef then Pure.pure p else MonadExcept.throw .illegal)
    (fun m => by
      show Zig.ptrProject p f m = _
      unfold Zig.ptrProject
      dsimp only
      split
      · rfl
      · split <;> rfl)
    fun _ _ _ => rfl

theorem checkParent (size al : Nat) (q : Ptr) : ReadCongr (Zig.checkParent size al q) :=
  (access q size al).bind fun _ => .pure _

theorem store [Enc α] (al : Nat) (p : Ptr) (v : α) : ReadCongr (Zig.store al p v) := storeBytes ..

theorem storeUndef [Enc α] (al : Nat) (p : Ptr) : ReadCongr (Zig.storeUndef α al p) := storeBytes ..

theorem ite {c : Prop} [Decidable c] {x y : MemM α} (hx : ReadCongr x) (hy : ReadCongr y) :
    ReadCongr (if c then x else y) := by split <;> assumption

theorem optIsSome [Enc α] (p : Ptr) : ReadCongr (Zig.optIsSome α p) := by
  refine (loadBytes ..).bind fun bs => ?_
  split
  · exact .ite (.pure _) (.ite (.pure _) (.throw _))
  · exact .throw _

theorem optSetSome [Enc α] (p : Ptr) : ReadCongr (Zig.optSetSome α p) :=
  (storeBytes ..).bind fun _ => .pure _

theorem memset [Enc α] (al : Nat) (p : Ptr) (n : BitVec 64) (v : Option α) :
    ReadCongr (Zig.memset al p n v) :=
  .ite (.pure _) (access_bind _ _ _ fun _ => storeBytes ..)

theorem memmove (size da sa : Nat) (d s : Ptr) (n : BitVec 64) : ReadCongr (Zig.memmove size da sa d s n) := by
  unfold Zig.memmove
  refine .ite (.pure _) ?_
  exact access_bind _ _ _ fun _ => (loadBytes ..).bind fun _ => storeBytes ..

theorem memcpy (size da sa : Nat) (d s : Ptr) (n k : BitVec 64) : ReadCongr (Zig.memcpy size da sa d s n k) :=
  .ite (.throw _) (memmove ..)

theorem checkCopyLen {w : Nat} (n k : BitVec w) : ReadCongr (Zig.checkCopyLen n k) :=
  .ite (.pure _) (.throw _)

theorem checkIndex {w : Nat} (n k : BitVec w) : ReadCongr (Zig.checkIndex n k) :=
  .ite (.pure _) (.throw _)

theorem checkSentinelIndex {w : Nat} (n k : BitVec w) : ReadCongr (Zig.checkSentinelIndex n k) :=
  .ite (.pure _) (.throw _)

theorem mapM_lift {β γ : Type} (g : β → Result γ) (xs : Array β) :
    ReadCongr (xs.mapM fun b => (StateT.lift (g b) : MemM γ)) := by
  rw [Array.mapM_eq_foldlM]
  rw [← Array.foldlM_toList]
  generalize (#[] : Array γ) = acc
  induction xs.toList generalizing acc with
  | nil => exact .pure _
  | cons b bs ih =>
    rw [List.foldlM_cons]
    exact ((lift _).bind fun _ => .pure _).bind fun acc => ih acc

theorem readSlice [Enc α] (al : Nat) (s : Slice) : ReadCongr (Zig.readSlice α al s) := by
  unfold Zig.readSlice
  refine .ite (.pure _) ?_
  dsimp only
  split
  · exact mapM_lift ..
  · exact (loadBytes ..).bind fun _ => mapM_lift ..

theorem ptrLt (a b : Ptr) : ReadCongr (Zig.ptrLt a b) := (ptrAddr a).bind fun _ => (ptrAddr b).bind fun _ => .pure _

theorem ptrLe (a b : Ptr) : ReadCongr (Zig.ptrLe a b) := (ptrAddr a).bind fun _ => (ptrAddr b).bind fun _ => .pure _

theorem ptrEqAddr (a b : Ptr) : ReadCongr (Zig.ptrEqAddr a b) :=
  (ptrAddr a).bind fun _ => (ptrAddr b).bind fun _ => .pure _

theorem optPtrEqAddr (a b : Option Ptr) : ReadCongr (Zig.optPtrEqAddr a b) := by
  unfold Zig.optPtrEqAddr
  split
  · exact .pure _
  · exact ptrEqAddr ..
  · exact (lift _).bind fun _ => .pure _
  · exact (lift _).bind fun _ => .pure _

theorem ptrAddrOf (w : PtrWidth) (p : Ptr) : ReadCongr (Zig.ptrAddrOf w p) :=
  (ptrAddr p).bind fun _ => .ite (.pure _) (.throw _)

theorem checkAddr (al : Nat) (b : Bool) (n : Nat) : ReadCongr (Zig.checkAddr al b n) :=
  .ite (.throw _) (.pure _)

theorem checkAlign (al : Nat) (p : Ptr) : ReadCongr (Zig.checkAlign al p) :=
  .ite (.pure _) ((ptrAddr p).bind fun _ => .ite (.throw _) (.pure _))

theorem ptrIsNull (p : Ptr) : ReadCongr (Zig.ptrIsNull p) := (ptrAddr p).bind fun _ => .pure _

theorem ptrRequireNonNull (p : Ptr) : ReadCongr (Zig.ptrRequireNonNull p) :=
  .ite (.pure _) ((ptrIsNull p).bind fun _ => .ite (.throw _) (.pure _))

/-- A word of the oracle: its position is no footprint and no clock. -/
theorem arbitraryWord : ReadCongr Zig.arbitraryWord :=
  of_update (fun m => Pure.pure (m.arbitrary.getD m.arbitraryNext 0, { m with arbitraryNext := m.arbitraryNext + 1 }))
    (fun _ => rfl) (fun _ _ _ => rfl) fun m p hp => by cases hp; exact ⟨rfl, rfl, rfl⟩

theorem returnAddress : ReadCongr Zig.returnAddress := arbitraryWord

theorem returnAddressOf (w : PtrWidth) : ReadCongr (Zig.returnAddressOf w) := returnAddress.map _

theorem libmCall (impl : Zig.LibmImpl) (op : Zig.LibmOp) {fmt : FloatFmt} (x : Zig.Float fmt) :
    ReadCongr (Zig.Float.libmCall impl op x) := arbitraryWord.bind fun _ => .pure _

/-- The current thread's instance of a `threadlocal` global: its record, not its clock. -/
theorem tlsPtr (key : BlockId) : ReadCongr (Zig.tlsPtr key) :=
  of_read (fun m => match m.tlsInstance m.current key with
      | some b => Pure.pure ⟨some b, 0⟩
      | none => MonadExcept.throw .illegal)
    (fun m => by
      unfold Zig.tlsPtr
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      cases h : m.tlsInstance m.current key <;> simp only [h] <;> rfl)
    fun _ _ _ => rfl

theorem ptrNonnull (p : Ptr) : ReadCongr (Zig.ptrNonnull p) :=
  .ite (.pure _) ((ptrIsNull p).bind fun _ => .ite (.throw _) (.pure _))

theorem ptrProjectNonnull (p : Ptr) (f : Ptr → Ptr) : ReadCongr (Zig.ptrProjectNonnull p f) :=
  .ite (.pure _) ((ptrIsNull p).bind fun _ => .ite (.throw _) (ptrProject ..))

theorem ptrToOptional (p : Ptr) : ReadCongr (Zig.ptrToOptional p) :=
  .ite (.pure _) ((ptrIsNull p).bind fun _ => .ite (.pure _) (.pure _))

/-- The check of a C-ABI conversion reads the bytes of the block without recording an access. -/
theorem abiPtrCheck (r : AbiPtrReq) (p : Ptr) : ReadCongr (Zig.abiPtrCheck r p) :=
  of_read (fun m => if m.abiPtrOk r p then Pure.pure () else MonadExcept.throw .illegal)
    (fun m => by
      simp only [Zig.abiPtrCheck, StateT.run_bind, StateT.run_get, pure_bind]
      cases m.abiPtrOk r p <;> rfl)
    fun _ _ _ => rfl

theorem abiPtr (r : AbiPtrReq) (p : Ptr) : ReadCongr (Zig.abiPtr r p) := (abiPtrCheck r p).bind fun _ => .pure _

theorem abiPtrOpt (r : AbiPtrReq) (p : Ptr) : ReadCongr (Zig.abiPtrOpt r p) :=
  (abiPtrCheck r p).bind fun _ => ptrToOptional p

theorem ptrFromAddrNullable (n : Nat) : ReadCongr (Zig.ptrFromAddrNullable n) :=
  .ite (.pure _) (ptrFromAddr n)

theorem bitLoad {n : Nat} [Packed α n] (r : Sem.BitRule) (o : ByteOrder) (host al off : Nat) (p : Ptr) :
    ReadCongr (r.load o α host al off p) := by
  obtain ⟨get, h⟩ := r.load_eq o α host al off p
  rw [h]
  refine (loadBytes ..).bind fun bs => ?_
  split
  · exact .lift _
  · exact .throw _

theorem bitStore {n : Nat} [Packed α n] (r : Sem.BitRule) (o : ByteOrder) (host al off : Nat) (p : Ptr)
    (v : α) : ReadCongr (r.store o host al off p v) := by
  obtain ⟨put, h⟩ := r.store_eq o host al off p v
  rw [h]
  exact (loadBytes ..).bind fun _ => storeBytes ..

theorem bitStoreUndef (r : Sem.BitRule) (o : ByteOrder) (n host al off : Nat) (p : Ptr) :
    ReadCongr (r.storeUndef o n host al off p) := by
  obtain ⟨put, h⟩ := r.storeUndef_eq o n host al off p
  rw [h]
  exact (loadBytes ..).bind fun _ => storeBytes ..

theorem optionalErrorIsSomeW (b : Nat) (d : ErrorDomain) (al : Nat) (p : Ptr) :
    ReadCongr (Zig.optionalErrorIsSomeW b d al p) :=
  (loadBytes ..).bind fun _ => (lift _).bind fun _ => .pure _

theorem errIsErrAtW [Enc α] (b al : Nat) (p : Ptr) : ReadCongr (Zig.errIsErrAtW b α al p) :=
  ((loadBytes ..).bind fun _ => lift _).bind fun _ => .pure _

theorem errCodeAtW [Enc α] (b al : Nat) (p : Ptr) : ReadCongr (Zig.errCodeAtW b α al p) := by
  refine ((loadBytes ..).bind fun _ => lift _).bind fun e => ?_
  split
  · exact .pure _
  · exact .throw _

theorem tryPayloadPtrW [Enc α] (b al : Nat) (p : Ptr) : ReadCongr (Zig.tryPayloadPtrW b α al p) := by
  refine ((loadBytes ..).bind fun _ => lift _).bind fun e => ?_
  split
  · exact .pure _
  · exact .map _ (ptrProject ..)

theorem errSetOkW [Enc α] (b al : Nat) (p : Ptr) : ReadCongr (Zig.errSetOkW b α al p) :=
  (storeBytes ..).bind fun _ => ptrProject ..

theorem finiteErrIsErrAtW [Enc α] (b : Nat) (d : ErrorDomain) (al : Nat) (p : Ptr) :
    ReadCongr (Zig.finiteErrIsErrAtW b d α al p) := by
  refine ((loadBytes ..).bind fun _ => lift _).bind fun e => ?_
  split
  · exact (lift _).bind fun _ => .pure _
  · exact .pure _

theorem finiteErrCodeAtW [Enc α] (b : Nat) (d : ErrorDomain) (al : Nat) (p : Ptr) :
    ReadCongr (Zig.finiteErrCodeAtW b d α al p) := (errCodeAtW ..).bind fun _ => lift _

theorem finiteTryPayloadPtrW [Enc α] (b : Nat) (d : ErrorDomain) (al : Nat) (p : Ptr) :
    ReadCongr (Zig.finiteTryPayloadPtrW b d α al p) := (tryPayloadPtrW ..).bind fun _ => lift _

/-! ### The primitives of the OS model

Their steps read the memory whole; `get_bind` and `get_set` take the two facts that make this harmless:
the continuation does not depend on the footprint and the clocks, and the update keeps them. -/

/-- Nothing runs after an error. -/
theorem throw_bind (e : Error) (k : β → MemM α) : ReadCongr (MonadExcept.throw e >>= k) := ⟨fun _ _ _ => rfl⟩

/-- A step that reads the memory without the footprint and the clocks. -/
theorem get_bind {k : Mem → MemM α} (hk : ∀ m, ReadCongr (k m))
    (hc : ∀ m fp ck, k { m with footprint := fp, clocks := ck } = k m) : ReadCongr (do k (← get)) := by
  refine ⟨fun m m' h => ?_⟩
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  have : k m' = k m := by rw [h.eq_with]; exact hc _ _ _
  rw [this]
  exact (hk m).run m m' h

/-- An update of the memory that keeps memories equal up to reads. -/
theorem modify_near {F : Mem → Mem} (hF : ∀ m m', Near m m' → Near (F m) (F m')) :
    ReadCongr (modify F : MemM Unit) := ⟨fun m m' h => relR_pure ⟨rfl, hF m m' h⟩⟩

/-- An update of the memory that reads neither the footprint nor the clocks and keeps them. -/
theorem _root_.Air2Lean.Sem.Near.step {F : Mem → Mem}
    (hF : ∀ m fp ck, F { m with footprint := fp, clocks := ck } = { F m with footprint := fp, clocks := ck })
    (hk : ∀ m, (F m).current = m.current ∧ (F m).footprint = m.footprint ∧ (F m).clocks = m.clocks)
    (m m' : Mem) (h : Near m m') : Near (F m) (F m') := by
  have : F m' = { F m with footprint := m'.footprint, clocks := m'.clocks } := by
    conv => lhs; rw [h.eq_with]
    exact hF _ _ _
  rw [this]
  exact h.update (hk m).1 (hk m).2.1 (hk m).2.2

/-- An update and a continuation that read the same memory. -/
theorem get_set {F : Mem → Mem} {k : Mem → MemM α} (hF : ∀ m m', Near m m' → Near (F m) (F m'))
    (hk : ∀ m, ReadCongr (k m)) (hc : ∀ m fp ck, k { m with footprint := fp, clocks := ck } = k m) :
    ReadCongr (do let m ← get; set (F m); k m) := by
  refine ⟨fun m m' h => ?_⟩
  simp only [StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind]
  have : k m' = k m := by rw [h.eq_with]; exact hc _ _ _
  rw [this]
  exact (hk m).run _ _ (hF m m' h)

theorem changeErrno (m m' : Mem) (h : Near m m') : Near m.changeErrno m'.changeErrno := by
  refine Near.step (F := Mem.changeErrno) ?_ ?_ m m' h
  · intro m fp ck
    unfold Mem.changeErrno
    show (match m.errnoBlock with | none => _ | some b => _) = _
    rcases m.errnoBlock with _ | b
    · rfl
    · unfold Mem.setErrno
      dsimp only
      rcases m.blocks[b]? with _ | blk
      · rfl
      · dsimp only; split <;> rfl
  · intro m
    unfold Mem.changeErrno
    rcases m.errnoBlock with _ | b
    · exact ⟨rfl, rfl, rfl⟩
    · unfold Mem.setErrno
      dsimp only
      rcases m.blocks[b]? with _ | blk
      · exact ⟨rfl, rfl, rfl⟩
      · dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩

theorem errnoReturn (f : Mem → α) (hf : ∀ m fp ck, f { m with footprint := fp, clocks := ck } = f m) :
    ReadCongr (Os.errnoReturn f) :=
  (modify_near changeErrno).bind fun _ => get_bind (fun _ => .pure _) fun m fp ck => by rw [hf]

theorem errnoPtr : ReadCongr Os.errnoPtr := by
  unfold Os.errnoPtr
  refine get_bind (fun m => ?_) fun _ _ _ => rfl
  split
  · exact .ite (.pure _) (errnoReturn _ fun _ _ _ => rfl)
  · refine (alloc ..).bind fun p => .bind (modify_near ?_) fun _ => errnoReturn (fun _ => p) fun _ _ _ => rfl
    exact Near.step (fun _ _ _ => rfl) fun _ => ⟨rfl, rfl, rfl⟩

theorem mapPages (os : Os.Target) (hint : Option Ptr) (len : BitVec 64) (prot flags fd : BitVec 32)
    (offset : BitVec 64) : ReadCongr (Os.mapPages os hint len prot flags fd offset) := by
  unfold Os.mapPages
  dsimp only
  split
  · exact throw_bind ..
  split
  · exact throw_bind ..
  refine get_set (F := fun m => { m with allocs := m.allocs + 1 })
    (Near.step (fun _ _ _ => rfl) fun _ => ⟨rfl, rfl, rfl⟩) (fun m => ?_) fun _ _ _ => rfl
  split
  · exact .pure _
  · exact get_set (F := fun m => m.afterMmap os.pageSize len.toNat)
      (Near.step (fun _ _ _ => rfl) fun _ => ⟨rfl, rfl, rfl⟩) (fun _ => .pure _) fun _ _ _ => rfl

theorem mmap (os : Os.Target) (hint : Option Ptr) (len : BitVec 64) (prot flags fd : BitVec 32)
    (offset : BitVec 64) : ReadCongr (Os.mmap os hint len prot flags fd offset) :=
  (mapPages ..).bind fun _ => errnoReturn _ fun _ _ _ => rfl

theorem mappingAt (p : Ptr) : ReadCongr (Os.mappingAt p) := by
  unfold Os.mappingAt
  split
  · exact .throw _
  · refine get_bind (fun m => ?_) fun _ _ _ => rfl
    split
    · exact .throw _
    · split
      · exact .ite (.pure _) (.throw _)
      · exact .throw _

theorem munmap (os : Os.Target) (s : Slice) : ReadCongr (Os.munmap os s) := by
  unfold Os.munmap
  refine (mappingAt _).bind fun ⟨b, blk, lo⟩ => ?_
  dsimp only
  split
  · exact .throw _
  split
  · exact .throw _
  · exact (recordAccess ..).bind fun _ => modify_near
      (Near.step (F := fun m => { m.retire b _ _ with blocks := _, dirtyFree := _ })
        (fun _ _ _ => rfl) fun _ => ⟨rfl, rfl, rfl⟩)

theorem mremapLive (os : Os.Target) (p : Ptr) (b : BlockId) (blk : Block) (lo : Nat) (newLen : BitVec 64)
    (flags : BitVec 32) : ReadCongr (Os.mremapLive os p b blk lo newLen flags) := by
  unfold Os.mremapLive
  dsimp only
  split
  · exact .throw _
  split
  · exact (recordAccess ..).bind fun _ =>
      (modify_near (Near.step (F := fun m => m.mremapShrunk ..) (fun _ _ _ => rfl) fun _ => ⟨rfl, rfl, rfl⟩)).bind
        fun _ => .pure _
  refine get_set (F := fun m => { m with allocs := m.allocs + 1 })
    (Near.step (fun _ _ _ => rfl) fun _ => ⟨rfl, rfl, rfl⟩) (fun m => ?_) fun _ _ _ => rfl
  split
  · exact .pure _
  split
  · split
    · exact .pure _
    · exact (recordAccess ..).bind fun _ => get_set (F := fun m => m.mremapMoved ..)
        (Near.step (fun _ _ _ => rfl) fun _ => ⟨rfl, rfl, rfl⟩) (fun _ => .pure _) fun _ _ _ => rfl
  split
  · exact .pure _
  · refine (modify_near fun m m' h => ?_).bind fun _ => .pure _
    exact Near.step (F := fun M => { M.mremapGrown os.pageSize b blk lo (alignUp newLen.toNat os.pageSize) with
      footprint := M.footprint }) (fun _ _ _ => rfl) (fun _ => ⟨rfl, rfl, rfl⟩) _ _ (h.forgetFrom b blk.bytes.size)

theorem remapPages (os : Os.Target) (old : Option Ptr) (oldLen newLen : BitVec 64) (flags : BitVec 32)
    (new : Option Ptr) : ReadCongr (Os.remapPages os old oldLen newLen flags new) := by
  unfold Os.remapPages
  dsimp only
  split
  · exact throw_bind ..
  split
  · exact throw_bind ..
  · rw [pure_bind]
    refine (mappingAt _).bind fun ⟨b, blk, lo⟩ => ?_
    dsimp only
    split
    · exact throw_bind ..
    · exact mremapLive ..

theorem mremap (os : Os.Target) (old : Option Ptr) (oldLen newLen : BitVec 64) (flags : BitVec 32)
    (new : Option Ptr) : ReadCongr (Os.mremap os old oldLen newLen flags new) :=
  (remapPages ..).bind fun _ => errnoReturn _ fun _ _ _ => rfl

theorem sched_getaffinity (os : Os.Env) (pid : BitVec 32) (size : BitVec 64) (set : Ptr) :
    ReadCongr (Os.Linux.sched_getaffinity os pid size set) := by
  unfold Os.Linux.sched_getaffinity
  split
  · exact throw_bind ..
  · rw [pure_bind]
    exact (storeBytes ..).bind fun _ => .pure _

/-! An event of the declared device reads and extends the trace, which is no footprint and no clock. -/

theorem vload (d : Device) (bits al : Nat) (p : Ptr) : ReadCongr (Zig.vload d bits al p) :=
  of_update (Zig.vload d bits al p) (fun _ => rfl)
    (fun m fp ck => by
      unfold Zig.vload
      split
      · rfl
      · dsimp only
        split
        · rfl
        · split
          · split <;> rfl
          · rfl)
    fun m r hr => by
      unfold Zig.vload at hr
      split at hr
      · cases hr
      · split at hr
        · cases hr
        · split at hr
          · split at hr
            · cases hr
            · cases hr; exact ⟨rfl, rfl, rfl⟩
          · cases hr

theorem vstore (d : Device) (bits al : Nat) (p : Ptr) (v : BitVec bits) : ReadCongr (Zig.vstore d bits al p v) :=
  of_update (Zig.vstore d bits al p v) (fun _ => rfl)
    (fun m fp ck => by
      unfold Zig.vstore
      split
      · rfl
      · split
        · rfl
        · split <;> rfl)
    fun m r hr => by
      unfold Zig.vstore at hr
      split at hr
      · cases hr
      · split at hr
        · cases hr
        · split at hr
          · cases hr; exact ⟨rfl, rfl, rfl⟩
          · cases hr

theorem vasm (d : Device) (t : String) (ins : List Nat) (bits : Nat) : ReadCongr (Zig.vasm d t ins bits) :=
  of_update (Zig.vasm d t ins bits) (fun _ => rfl)
    (fun m fp ck => by
      unfold Zig.vasm
      split
      · dsimp only
        split <;> rfl
      · rfl)
    fun m r hr => by
      unfold Zig.vasm at hr
      split at hr
      · split at hr
        · cases hr
        · cases hr; exact ⟨rfl, rfl, rfl⟩
      · cases hr

theorem vasmEffect (d : Device) (t : String) (ins : List Nat) : ReadCongr (Zig.vasmEffect d t ins) :=
  of_update (Zig.vasmEffect d t ins) (fun _ => rfl)
    (fun m fp ck => by unfold Zig.vasmEffect; split <;> rfl)
    fun m r hr => by
      unfold Zig.vasmEffect at hr
      split at hr
      · cases hr; exact ⟨rfl, rfl, rfl⟩
      · cases hr

theorem ptrProjectDevice (d : Device) (p : Ptr) (f : Ptr → Ptr) : ReadCongr (Zig.ptrProjectDevice d p f) := by
  refine ⟨fun m m' h => ?_⟩
  have hp := (ptrProject p f).run m m' h
  show RelR SameUpTo (Zig.ptrProjectDevice d p f m) (Zig.ptrProjectDevice d p f m')
  unfold Zig.ptrProjectDevice
  dsimp only
  split
  · split
    · exact relR_pure ⟨rfl, h⟩
    · exact hp
  · exact hp

end ReadCongr

/-! ## The reads of a caller

The generated caller reads each slice argument whole (`Zig.readSlice`). The read leaves a memory up to
reads, and it fails only where an item has no value or the access is illegal. -/

/-- The errors of a read of memory: the access is illegal behaviour, or the bytes have no value. -/
def ReadErr (e : Error) : Prop := e = .illegal ∨ e = .unspecified

/-- The decoder of `α` gives a value or an error of a read, on all bytes. -/
class DecodesUb (α : Type) [Enc α] : Prop where
  defined : ∀ bs : Array Byte, (Enc.decode bs : Result α).run ≠ none
  errs : ∀ (bs : Array Byte) e, (Enc.decode bs : Result α).run = some (.error e) → ReadErr e

theorem Result.bind_error {α β : Type} {x : Result α} {f : α → Result β} {e : Error}
    (h : (x >>= f).run = some (.error e)) :
    x.run = some (.error e) ∨ ∃ a, x.run = some (.ok a) ∧ (f a).run = some (.error e) := by
  rw [Result.run_bind'] at h
  rcases hx : x.run with _ | (e' | a) <;> simp only [hx, reduceCtorEq] at h
  · cases h; exact .inl rfl
  · exact .inr ⟨a, rfl, h⟩

theorem intOfBytes_errs (n : Nat) (bs : Array Byte) (trunc : Bool) {e : Error}
    (h : (intOfBytes n bs trunc).run = some (.error e)) : ReadErr e := by
  unfold intOfBytes at h
  rw [← Array.foldr_toList] at h
  generalize (bs.extract 0 ((n + 7) / 8)).zipIdx.toList = l at h
  induction l with
  | nil => cases h
  | cons x xs ih =>
    obtain ⟨b, i⟩ := x
    simp only [List.foldr_cons] at h
    rcases Result.bind_error h with h | ⟨hi, _, h⟩
    · exact ih h
    · split at h
      · cases h
      · cases h; exact .inr rfl

instance {n : Nat} : DecodesUb (BitVec n) := 
  ⟨fun bs => intOfBytes_run_ne_none n bs false, fun bs _ h => intOfBytes_errs n bs false h⟩

instance : DecodesUb Bool := ⟨fun bs => by
  change ExceptT.run (match (bs[0]? : Option Byte) with
    | some (.int x) => if x = 0 then pure false else if x = 1 then pure true else throw Error.illegal
    | _ => throw Error.unspecified : Result Bool) ≠ none
  split
  · split
    · nofun
    · split <;> nofun
  · nofun, fun bs e h => by
  change ExceptT.run (match (bs[0]? : Option Byte) with
    | some (.int x) => if x = 0 then pure false else if x = 1 then pure true else throw Error.illegal
    | _ => throw Error.unspecified : Result Bool) = some (.error e) at h
  split at h
  · split at h
    · cases h
    · split at h <;> cases h
      exact .inl rfl
  · cases h; exact .inr rfl⟩

theorem loadBytes_defined (p : Ptr) (n al : Nat) (k : AccessKind) (m : Mem) :
    ((Zig.loadBytes p n al k).run m).run ≠ none := by
  simp only [Zig.loadBytes, StateT.run_bind, StateT.run_get, pure_bind]
  refine Result.bind_run_ne_none
    (Result.bind_run_ne_none (Mem.access_run_ne_none m p n al) fun _ => Result.pure_run_ne_none _) fun ⟨⟨b, blk, o⟩, m₁⟩ => Result.bind_run_ne_none ?_ fun _ => Result.pure_run_ne_none _
  dsimp only
  unfold Zig.recordAccessIn
  split
  · split
    · exact Result.throw_run_ne_none _
    · exact Result.pure_run_ne_none _
  · exact recordAccess_run_ne_none _ _ _ _ _

theorem loadBytes_errs {p : Ptr} {n al : Nat} {k : AccessKind} {m : Mem} {e : Error}
    (h : ((Zig.loadBytes p n al k).run m).run = some (.error e)) : ReadErr e := by
  simp only [Zig.loadBytes, StateT.run_bind, StateT.run_get, pure_bind] at h
  rcases Result.bind_error h with h | ⟨⟨⟨b, blk, o⟩, m₁⟩, hr, h⟩
  · rcases Result.bind_error h with h | ⟨_, _, h⟩
    · rcases access_cases m p n al with ha | ⟨_, _, _, ha⟩ <;> rw [ha] at h <;> cases h
      exact .inl rfl
    · cases h
  · dsimp only at h
    rcases Result.bind_error h with h | ⟨_, _, h⟩
    · unfold Zig.recordAccessIn at h
      split at h
      · split at h <;> cases h
        exact .inl rfl
      · simp only [Zig.recordAccess, StateT.run_bind, StateT.run_get, pure_bind] at h
        split at h
        · rename_i err he
          cases h
          unfold raceCheck at he
          split at he
          · cases he
          · rcases Near.raceAt_cases m₁.footprint
              (VClock.bump m₁.clocks[m₁.current]! m₁.current) b o n k with h1 | h1 <;>
              rw [h1] at he <;> cases he
            exact .inl rfl
        · cases h
    · cases h

theorem mapM_lift_errs {β γ : Type} {P : Error → Prop} (g : β → Result γ)
    (hg : ∀ b e, (g b).run = some (.error e) → P e) (xs : Array β) {m : Mem} {e : Error}
    (h : ((xs.mapM fun b => (StateT.lift (g b) : MemM γ)).run m).run = some (.error e)) : P e := by
  rw [Array.mapM_eq_foldlM, ← Array.foldlM_toList] at h
  generalize (#[] : Array γ) = acc, xs.toList = l at h
  induction l generalizing acc m with
  | nil => cases h
  | cons b bs ih =>
    rw [List.foldlM_cons] at h
    simp only [map_eq_pure_bind, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind] at h
    rcases Result.bind_error h with h | ⟨_, _, h⟩
    · exact hg _ _ h
    · exact ih _ h

/-- A slice read fails only where the access is illegal or an item has no value. -/
theorem readSlice_errs {α : Type} [Enc α] [DecodesUb α] {al : Nat} {s : Slice} {m : Mem} {e : Error}
    (h : ((Zig.readSlice α al s).run m).run = some (.error e)) : ReadErr e := by
  unfold Zig.readSlice at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · exact mapM_lift_errs _ (fun _ _ => DecodesUb.errs _ _) _ h
    · simp only [StateT.run_bind] at h
      rcases Result.bind_error h with h | ⟨_, _, h⟩
      · exact loadBytes_errs h
      · exact mapM_lift_errs _ (fun _ _ => DecodesUb.errs _ _) _ h

theorem mapM_lift_defined {β γ : Type} (g : β → Result γ) (hg : ∀ b, (g b).run ≠ none) (xs : Array β)
    (m : Mem) : ((xs.mapM fun b => (StateT.lift (g b) : MemM γ)).run m).run ≠ none := by
  rw [Array.mapM_eq_foldlM, ← Array.foldlM_toList]
  generalize (#[] : Array γ) = acc, xs.toList = l
  induction l generalizing acc m with
  | nil => exact Result.pure_run_ne_none _
  | cons b bs ih =>
    rw [List.foldlM_cons]
    simp only [map_eq_pure_bind, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    exact Result.bind_run_ne_none (hg b) fun _ => ih _ _

theorem readSlice_defined {α : Type} [Enc α] [DecodesUb α] (al : Nat) (s : Slice) (m : Mem) :
    ((Zig.readSlice α al s).run m).run ≠ none := by
  unfold Zig.readSlice
  split
  · nofun
  · dsimp only
    split
    · exact mapM_lift_defined _ (fun _ => DecodesUb.defined _) _ _
    · simp only [StateT.run_bind]
      exact Result.bind_run_ne_none (loadBytes_defined _ _ _ _ _) fun _ =>
        mapM_lift_defined _ (fun _ => DecodesUb.defined _) _ _

/-- A slice read leaves a memory up to reads. -/
theorem upToReads_of_readSlice {α : Type} [Enc α] {al : Nat} {s : Slice} {m m₁ : Mem} {a : Array α}
    (h : ((Zig.readSlice α al s).run m).run = some (.ok (a, m₁))) : UpToReads m m₁ := by
  unfold Zig.readSlice at h
  split at h
  · cases h; exact .refl _
  · dsimp only at h
    split at h
    · obtain ⟨rfl, -⟩ := mapM_range_ok _ _ _ _ _ h
      exact .refl _
    · simp only [StateT.run_bind] at h
      obtain ⟨⟨bs, m'⟩, hlb, hmap⟩ := Result.bind_ok h
      obtain ⟨b, blk, o, -, -, -, rfl⟩ := loadBytes_ok hlb
      obtain ⟨rfl, -⟩ := mapM_range_ok _ _ _ _ _ hmap
      exact (UpToReads.refl m).readAt blk b o _

theorem Near.readSlice {α : Type} [Enc α] {al : Nat} {s : Slice} {m m₁ : Mem} {a : Array α} (hm : m.ReadsWf)
    (h : ((Zig.readSlice α al s).run m).run = some (.ok (a, m₁))) : Near m m₁ := by
  refine .of_upToReads (upToReads_of_readSlice h) hm ?_
  have := (ReadCongr.readSlice (α := α) al s).run m m (.refl hm)
  unfold RelR at this
  rw [h] at this
  exact this.2.left

/-- The memory at program start has the bookkeeping that the congruence needs. -/
theorem readsWf_ofGlobals (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    (Mem.ofGlobals σ gs).ReadsWf := by
  have hf : ∀ (gs : List (Array Byte × Nat × BlockKind)) (m : Mem), m.ReadsWf →
      (gs.foldl (fun m (bs, a, k) => m.addGlobal bs a k) m).ReadsWf := by
    intro gs
    induction gs with
    | nil => exact fun _ h => h
    | cons g gs ih => exact fun m h => ih _ ⟨h.running, h.entries, h.threads, h.own⟩
  refine hf gs _ ⟨Nat.zero_lt_one, fun e he => absurd he (by simp), fun t => ?_, fun e he => absurd he (by simp)⟩
  have : (#[#[]] : Array VClock)[t]! = #[] := by
    rcases t with _ | t
    · rfl
    · simp; rfl
  show VClock.get (#[#[]] : Array VClock)[t]! 0 ≤ _
  rw [this]
  exact Nat.zero_le _

end Air2Lean.Sem
