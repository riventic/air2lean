import ZigLean.External
import ZigLean.Conc.Lemmas
import ZigLean.Sep.Base.Heap

/-!
# Models whose own log entries are their footprint (E01, premise EXT-04)

`"footprint": "recorded"` binds a model whose bytes no parameter names (`readv`, `writev`: the
iovecs in memory do). The generated call claims nothing, so the model's own entries must carry the
race check. `Contract.Recorded` says that they do, for every successful run:

* **checked**: every added entry is the current thread's, has a clock that no other thread knows
  yet, and passed the race check;
* **complete for writes** (`Kept`): every changed byte lies in an added write entry, no `const` global
  changes, every block keeps its liveness, kind, size and address, and apart from the environment
  nothing else in the memory changes;
* **complete for reads** (`Agree`): the result, the added entries, the environment and the changed
  bytes are the same from every memory that agrees on the bytes of the added entries, on the `const`
  globals, on the environment and on what an access reads without an entry (every block's liveness, kind,
  size and address, and the state of the race check).

A read of a `const` global adds no entry (MM-20), so the agreement names them. That hides no race: no
step writes one (`Mem.accessW` and `recordAccessIn` throw `.illegal`, `Kept.const` for a recorded
model), so it has the same bytes at every time of the run. Without the clause `writev` of a string
literal has no evidence (`tests/roadmap/models/Recorded.lean`, `writev_const`).

`Recorded` composes along `>>=` (`RecordedRun.bind`), so a model's evidence is assembled from its parts.
-/

namespace Zig.External

/-- Byte `i` of block `b`. -/
def byteAt (m : Mem) (b : BlockId) (i : Nat) : Option Byte := (m.blocks[b]?).bind (·.bytes[i]?)

/-- What an access reads of a block without an entry: all but its bytes, and their number. -/
def blockForm (blk : Block) : Block × Nat := ({ blk with bytes := #[] }, blk.bytes.size)

/-- Entry `e` covers byte `i` of block `b`. -/
def _root_.Zig.FootprintEntry.Has (e : FootprintEntry) (b : BlockId) (i : Nat) : Prop :=
  e.block = b ∧ e.off ≤ i ∧ i < e.off + e.len

/-- **The memories that a recorded run cannot tell apart**: `n` agrees with `m` on the bytes of the
entries `δ`, on the `const` globals, on the environment, on every block's liveness, kind, size and
address, and on the state that the race check reads. -/
structure Agree (δ : List FootprintEntry) (m n : Mem) : Prop where
  bytes : ∀ e ∈ δ, ∀ i, e.Has e.block i → byteAt n e.block i = byteAt m e.block i
  const : ∀ (b : BlockId) blk, m.blocks[b]? = some blk → blk.kind = .constGlobal →
    n.blocks[b]? = some blk
  env : n.env = m.env
  forms : ∀ b : BlockId, (n.blocks[b]?).map blockForm = (m.blocks[b]?).map blockForm
  current : n.current = m.current
  threads : n.threads = m.threads
  clocks : n.clocks = m.clocks
  footprint : n.footprint = m.footprint
  compared : n.compared = m.compared
  scOff : n.scOff = m.scOff

/-- The entry `e`, added by a run from `m`, is one that `recordAccess` lets pass. -/
structure Checked (m : Mem) (e : FootprintEntry) : Prop where
  tid : e.tid = m.current
  /-- No other thread knows the entry's clock yet. -/
  own : (m.clocks[m.current]!).get m.current < e.clock.get m.current
  others : ∀ u, u ≠ m.current → e.clock.get u = (m.clocks[m.current]!).get u
  free : raceCheck m e.clock e.block e.off e.len e.kind = none

/-- **What a recorded run that adds the entries `δ` keeps.** -/
structure Kept (δ : List FootprintEntry) (m m' : Mem) : Prop where
  footprint : m'.footprint = m.footprint ++ δ.toArray
  checked : ∀ e ∈ δ, Checked m e
  writes : ∀ b i, byteAt m' b i ≠ byteAt m b i → ∃ e ∈ δ, e.Has b i ∧ e.kind.isWrite = true
  const : ∀ (b : BlockId) blk, m.blocks[b]? = some blk → blk.kind = .constGlobal →
    m'.blocks[b]? = some blk
  forms : ∀ b : BlockId, (m'.blocks[b]?).map blockForm = (m.blocks[b]?).map blockForm
  /-- The clock moves on in the current thread's own component only. -/
  clocks : ∀ t u, (m.clocks[t]!).get u ≤ (m'.clocks[t]!).get u ∧
    (t ≠ m.current ∨ u ≠ m.current → (m'.clocks[t]!).get u = (m.clocks[t]!).get u)
  scOff : ∀ t ∈ m.scOff, t ∈ m'.scOff
  /-- Nothing else changes but the environment. -/
  rest : m' = { m with
    blocks := m'.blocks, footprint := m'.footprint, clocks := m'.clocks, scOff := m'.scOff
    host := m'.host, dev := m'.dev, os := { m.os with clockReads := m'.os.clockReads } }

/-- The runs `m` to `m'` and `n` to `n'` add the same entries, end in the same environment, and
change the same bytes to the same values. -/
structure SameEnd (m m' n n' : Mem) : Prop where
  env : n'.env = m'.env
  clocks : n'.clocks = m'.clocks
  scOff : n'.scOff = m'.scOff
  bytes : ∀ b i, (byteAt m' b i = byteAt m b i ∧ byteAt n' b i = byteAt n b i) ∨
    byteAt n' b i = byteAt m' b i

/-- One action's successful runs are recorded (module doc). -/
def RecordedRun {α : Type} (x : MemM α) : Prop :=
  ∀ m v m', x m = some (.ok (v, m')) → ∃ δ, Kept δ m m' ∧
    ∀ n, Agree δ m n → ∃ n', x n = some (.ok (v, n')) ∧ Kept δ n n' ∧ SameEnd m m' n n'

/-- **The evidence of a `"footprint": "recorded"` binding** (premise EXT-04). -/
def Contract.Recorded {Args Result : Type} (implementation : Args → MemM Result) : Prop :=
  ∀ args, RecordedRun (implementation args)

/-! ## Composition -/

theorem Kept.refl (m : Mem) : Kept [] m m where
  footprint := by simp
  checked := by simp
  writes := fun _ _ h => absurd rfl h
  const := fun _ _ h _ => h
  forms := fun _ => rfl
  clocks := fun _ _ => ⟨Nat.le_refl _, fun _ => rfl⟩
  scOff := fun _ h => h
  rest := rfl

section
variable {δ δ₁ δ₂ : List FootprintEntry} {m m₁ m₂ n n₁ n₂ : Mem}

theorem Kept.current (h : Kept δ m m₁) : m₁.current = m.current := by rw [h.rest]
theorem Kept.threads (h : Kept δ m m₁) : m₁.threads = m.threads := by rw [h.rest]
theorem Kept.compared (h : Kept δ m m₁) : m₁.compared = m.compared := by rw [h.rest]

/-- A check against the longer log is one against the shorter. -/
theorem raceCheck_prefix {c : VClock} {b : BlockId} {o l : Nat} {k : AccessKind}
    (hf : m₁.footprint = m.footprint ++ δ.toArray) (hc : m₁.current = m.current)
    (ht : m₁.threads = m.threads) (h : raceCheck m₁ c b o l k = none) :
    raceCheck m c b o l k = none := by
  have hs : m₁.solo = m.solo := by unfold Mem.solo; rw [hc, ht]
  unfold raceCheck at h ⊢
  rw [hs] at h
  split
  · rfl
  · rename_i hn
    rw [if_neg hn, hf] at h
    unfold raceAt at h ⊢
    rw [Array.findSome?_append] at h
    exact (Option.or_eq_none_iff.mp h).1

theorem Kept.trans (h₁ : Kept δ₁ m m₁) (h₂ : Kept δ₂ m₁ m₂) : Kept (δ₁ ++ δ₂) m m₂ where
  footprint := by rw [h₂.footprint, h₁.footprint]; simp
  checked := fun e he => by
    rcases List.mem_append.mp he with he | he
    · exact h₁.checked e he
    have c := h₂.checked e he
    have hc := h₁.current
    refine ⟨c.tid.trans hc, ?_, fun u hu => ?_, raceCheck_prefix h₁.footprint hc h₁.threads c.free⟩
    · have := (h₁.clocks m.current m.current).1
      have := c.own
      rw [hc] at this
      omega
    · rw [c.others u (hc ▸ hu), hc]
      exact (h₁.clocks m.current u).2 (.inr hu)
  writes := fun b i hne => by
    by_cases h : byteAt m₁ b i = byteAt m b i
    · obtain ⟨e, he, hw⟩ := h₂.writes b i (h ▸ hne)
      exact ⟨e, List.mem_append_right _ he, hw⟩
    · obtain ⟨e, he, hw⟩ := h₁.writes b i h
      exact ⟨e, List.mem_append_left _ he, hw⟩
  const := fun b blk h hk => h₂.const b blk (h₁.const b blk h hk) hk
  forms := fun b => (h₂.forms b).trans (h₁.forms b)
  clocks := fun t u => ⟨Nat.le_trans (h₁.clocks t u).1 (h₂.clocks t u).1, fun h =>
    ((h₂.clocks t u).2 (by rwa [h₁.current])).trans ((h₁.clocks t u).2 h)⟩
  scOff := fun t h => h₂.scOff t (h₁.scOff t h)
  rest := by
    have e₁ := h₁.rest
    have e₂ := h₂.rest
    rw [e₁] at e₂
    exact e₂

theorem Agree.left (h : Agree (δ₁ ++ δ₂) m n) : Agree δ₁ m n :=
  { h with bytes := fun e he => h.bytes e (List.mem_append_left _ he) }

/-- After the first part of two runs, the memories agree for the second. -/
theorem Agree.next (h : Agree (δ₁ ++ δ₂) m n) (hm : Kept δ₁ m m₁) (hn : Kept δ₁ n n₁)
    (hs : SameEnd m m₁ n n₁) : Agree δ₂ m₁ n₁ where
  bytes := fun e he i hi => by
    rcases hs.bytes e.block i with ⟨h1, h2⟩ | h1
    · rw [h1, h2]; exact h.bytes e (List.mem_append_right _ he) i hi
    · exact h1
  const := fun b blk hb hk => by
    have hf := hm.forms b
    rw [hb] at hf
    cases h0 : m.blocks[b]? with
    | none => rw [h0] at hf; cases hf
    | some blk₀ =>
      rw [h0] at hf
      simp only [Option.map_some, Option.some.injEq, blockForm, Prod.mk.injEq, Block.mk.injEq] at hf
      have hk₀ : blk₀.kind = .constGlobal := hf.1.2.2.1.symm.trans hk
      have := hm.const b blk₀ h0 hk₀
      rw [hb] at this
      cases this
      exact hn.const b _ (h.const b _ h0 hk) hk
  env := hs.env
  forms := fun b => ((hn.forms b).trans (h.forms b)).trans (hm.forms b).symm
  current := by rw [hn.current, hm.current, h.current]
  threads := by rw [hn.threads, hm.threads, h.threads]
  clocks := hs.clocks
  footprint := by rw [hn.footprint, hm.footprint, h.footprint]
  compared := by rw [hn.compared, hm.compared, h.compared]
  scOff := hs.scOff

theorem SameEnd.trans (h₁ : SameEnd m m₁ n n₁) (h₂ : SameEnd m₁ m₂ n₁ n₂) :
    SameEnd m m₂ n n₂ where
  env := h₂.env
  clocks := h₂.clocks
  scOff := h₂.scOff
  bytes := fun b i => by
    rcases h₂.bytes b i with ⟨a, b'⟩ | h
    · rcases h₁.bytes b i with ⟨c, d⟩ | h
      · exact .inl ⟨a.trans c, b'.trans d⟩
      · exact .inr (by rw [a, b', h])
    · exact .inr h

end

namespace RecordedRun

variable {α β : Type}

theorem bind {x : MemM α} {f : α → MemM β} (hx : RecordedRun x) (hf : ∀ v, RecordedRun (f v)) :
    RecordedRun (x >>= f) := by
  intro m w m₂ h
  rw [memM_bind_apply] at h
  cases hr : (x m : Option (Except Error (α × Mem))) with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    cases r with
    | error e => cases h
    | ok p =>
      obtain ⟨v, m₁⟩ := p
      obtain ⟨δ₁, k₁, s₁⟩ := hx m v m₁ hr
      obtain ⟨δ₂, k₂, s₂⟩ := hf v m₁ w m₂ h
      refine ⟨δ₁ ++ δ₂, k₁.trans k₂, fun n ha => ?_⟩
      obtain ⟨n₁, r₁, l₁, e₁⟩ := s₁ n ha.left
      obtain ⟨n₂, r₂, l₂, e₂⟩ := s₂ n₁ (ha.next k₁ l₁ e₁)
      exact ⟨n₂, by rw [memM_bind_apply, r₁]; exact r₂, l₁.trans l₂, e₁.trans e₂⟩

theorem throw (e : Error) : RecordedRun (throw e : MemM α) := fun _ _ _ h => nomatch h

/-- A step that keeps the memory, with a result that the agreement fixes. -/
theorem ofView (g : Mem → Option (Except Error α)) {x : MemM α}
    (hx : ∀ m, x m = (g m).map (Except.map (·, m)))
    (hg : ∀ m n, Agree [] m n → g n = g m) : RecordedRun x := by
  intro m v m' h
  have hv : g m = some (.ok v) ∧ m' = m := by
    rw [hx] at h
    cases hr : g m with
    | none => rw [hr] at h; cases h
    | some r => rw [hr] at h; cases r with
      | error e => cases h
      | ok w => cases h; exact ⟨rfl, rfl⟩
  obtain ⟨hv, rfl⟩ := hv
  exact ⟨[], .refl _, fun n ha => ⟨n, by rw [hx, hg _ _ ha, hv]; rfl, .refl _,
    ⟨ha.env, ha.clocks, ha.scOff, fun _ _ => .inl ⟨rfl, rfl⟩⟩⟩⟩

theorem pure (v : α) : RecordedRun (Pure.pure v : MemM α) :=
  ofView (fun _ => some (.ok v)) (fun _ => rfl) fun _ _ _ => rfl

theorem ite {c : Prop} [Decidable c] {x y : MemM α} (hx : RecordedRun x) (hy : RecordedRun y) :
    RecordedRun (if c then x else y) := by
  split
  · exact hx
  · exact hy

end RecordedRun

/-! ## Checked accesses -/

theorem Agree.block {δ : List FootprintEntry} {m n : Mem} (h : Agree δ m n) {b : BlockId}
    {blk : Block} (hb : m.blocks[b]? = some blk) :
    ∃ blk', n.blocks[b]? = some blk' ∧ blockForm blk' = blockForm blk := by
  have hf := h.forms b
  rw [hb] at hf
  cases hn : n.blocks[b]? with
  | none => rw [hn] at hf; cases hf
  | some blk' => rw [hn] at hf; exact ⟨blk', rfl, Option.some.inj hf⟩

theorem blockForm_eq {b b' : Block} (h : blockForm b' = blockForm b) :
    b'.align = b.align ∧ b'.kind = b.kind ∧ b'.live = b.live ∧ b'.addr = b.addr ∧
      b'.bytes.size = b.bytes.size := by
  simp only [blockForm, Prod.mk.injEq, Block.mk.injEq, true_and] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩

/-- An access check passes at the same place. -/
theorem Agree.access {δ : List FootprintEntry} {m n : Mem} (h : Agree δ m n) {p : Ptr} {l a : Nat}
    {b : BlockId} {blk : Block} {o : Nat} (hm : m.access p l a = Pure.pure (b, blk, o)) :
    ∃ blk', n.access p l a = Pure.pure (b, blk', o) ∧ n.blocks[b]? = some blk' ∧
      blockForm blk' = blockForm blk := by
  obtain ⟨hpb, hb, -⟩ := access_eq hm
  obtain ⟨blk', hb', hf⟩ := h.block hb
  obtain ⟨-, hk, hl, ha, hs⟩ := blockForm_eq hf
  refine ⟨blk', ?_, hb', hf⟩
  unfold Mem.access at hm ⊢
  rw [hpb] at hm ⊢
  simp only [hb, hb', hk, hl, ha, hs, h.current] at hm ⊢
  split at hm
  · rename_i hc
    cases hm
    rw [if_pos hc]
  · cases hm

/-- The entry that `recordAccess` adds. -/
def newEntry (m : Mem) (b : BlockId) (o l : Nat) (k : AccessKind) : FootprintEntry :=
  ⟨m.current, (m.clocks[m.current]!).bump m.current, b, o, l, k⟩

/-- A race-free recorded access keeps all but the log and the thread's own clock. -/
theorem Kept.recordAt {m : Mem} {b : BlockId} {o l : Nat} {k : AccessKind} (hnr : NoRace m b o l k) :
    Kept [newEntry m b o l k] m (m.recordAt b o l k) where
  footprint := by simp [Mem.recordAt, newEntry]
  checked := fun e he => by
    obtain rfl := List.mem_singleton.mp he
    exact ⟨rfl, by simp only [newEntry, VClock.get_bump_self]; omega,
      fun u hu => VClock.get_bump_ne _ _ _ hu, hnr⟩
  writes := fun _ _ h => absurd rfl h
  const := fun _ _ h _ => h
  forms := fun _ => rfl
  clocks := fun t u => by
    show _ ≤ ((m.clocks.set! m.current _)[t]!).get u ∧ (_ → ((m.clocks.set! m.current _)[t]!).get u = _)
    by_cases ht : t = m.current
    · subst ht
      by_cases hs : m.current < m.clocks.size
      · rw [Array.getElem!_set!_self _ _ _ hs]
        by_cases hu : u = m.current
        · subst hu; rw [VClock.get_bump_self]; exact ⟨by omega, fun h => by simp at h⟩
        · rw [VClock.get_bump_ne _ _ _ hu]; exact ⟨Nat.le_refl _, fun _ => rfl⟩
      · rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt hs)]
        exact ⟨Nat.le_refl _, fun _ => rfl⟩
    · rw [show (m.clocks.set! m.current ((m.clocks[m.current]!).bump m.current))[t]! = m.clocks[t]! by
        simp [getElem!_def, Array.getElem?_setIfInBounds_ne (Ne.symm ht)]]
      exact ⟨Nat.le_refl _, fun _ => rfl⟩
  scOff := fun t h => by
    show t ∈ m.scOffIf _
    unfold Mem.scOffIf
    split
    · exact Array.mem_push_of_mem _ h
    · exact h
  rest := rfl

theorem Agree.recordAt {δ : List FootprintEntry} {m n : Mem} (h : Agree δ m n) (b : BlockId)
    (o l : Nat) (k : AccessKind) :
    SameEnd m (m.recordAt b o l k) n (n.recordAt b o l k) ∧ newEntry n b o l k = newEntry m b o l k ∧
      (NoRace m b o l k → NoRace n b o l k) := by
  refine ⟨⟨h.env, ?_, ?_, fun _ _ => .inl ⟨rfl, rfl⟩⟩, ?_, fun hr => ?_⟩
  · simp only [Mem.recordAt, h.clocks, h.current]
  · simp only [Mem.recordAt, Mem.scOffIf, Mem.onSc, Mem.writesCompared, h.scOff, h.current, h.compared]
  · simp only [newEntry, h.clocks, h.current]
  · unfold NoRace raceCheck Mem.solo at hr ⊢
    rw [h.current, h.threads, h.footprint, h.clocks]
    exact hr

/-- A successful claim of a range: the access check passed, and the access is recorded unless it is
the read of a `const` global. -/
theorem claimRange_ok {p : Ptr} {l : Nat} {k : AccessKind} {m m' : Mem} {v : Unit}
    (h : claimRange p l k m = some (.ok (v, m'))) :
    ∃ b blk o, m.access p l 1 = Pure.pure (b, blk, o) ∧
      (blk.kind = .constGlobal → k.isWrite = false) ∧ (blk.kind ≠ .constGlobal → NoRace m b o l k) ∧
      m' = m.readAt blk b o l k := by
  unfold claimRange at h
  obtain ⟨_, m₁, hg, h₁⟩ := Conc.Proto.MemM.bind_ok h
  obtain ⟨rfl, rfl⟩ := Conc.Proto.MemM.get_ok hg
  obtain ⟨⟨b, blk, o⟩, m₂, ha, h₂⟩ := Conc.Proto.MemM.bind_ok h₁
  obtain ⟨ha, rfl⟩ := Conc.Proto.MemM.lift_ok ha
  obtain ⟨hr, rfl⟩ := Conc.Proto.recordAccessIn_ok h₂
  refine ⟨b, blk, o, ha, fun hK => ?_, hr, rfl⟩
  cases hk : k.isWrite with
  | false => rfl
  | true =>
    simp only [recordAccessIn, hK, hk, ↓reduceIte] at h₂
    exact (Conc.Proto.MemM.throw_ok h₂).elim

theorem claimRange_run {p : Ptr} {l : Nat} {k : AccessKind} {m : Mem} {b : BlockId} {blk : Block}
    {o : Nat} (ha : m.access p l 1 = Pure.pure (b, blk, o))
    (hw : blk.kind = .constGlobal → k.isWrite = false)
    (hr : blk.kind ≠ .constGlobal → NoRace m b o l k) :
    claimRange p l k m = some (.ok ((), m.readAt blk b o l k)) := by
  have h : recordAccessIn b blk o l k m = some (.ok ((), m.readAt blk b o l k)) := by
    by_cases hK : blk.kind = .constGlobal
    · rw [recordAccessIn_const hK (hw hK), Mem.readAt_const hK]; rfl
    · exact recordAccessIn_run hw (hr hK)
  simp only [claimRange, ha, Bind.bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, liftM,
    monadLift, MonadLift.monadLift, StateT.lift, ExceptT.mk, ExceptT.bind, ExceptT.bindCont, Pure.pure,
    ExceptT.pure, Option.bind_some, h]

namespace RecordedRun

open Conc.Proto

/-- The access of `blk` in two memories that agree: nothing for a read of a `const` global, else the
same new entry. -/
private theorem readAt {p : Ptr} {l a : Nat} {k : AccessKind} {m : Mem} {b : BlockId} {blk : Block}
    {o : Nat} (ha : m.access p l a = Pure.pure (b, blk, o))
    (hw : blk.kind = .constGlobal → k.isWrite = false)
    (hr : blk.kind ≠ .constGlobal → NoRace m b o l k) :
    ∃ δ, Kept δ m (m.readAt blk b o l k) ∧ ∀ n, Agree δ m n → ∃ blk',
      n.access p l a = Pure.pure (b, blk', o) ∧ (blk'.kind = .constGlobal → k.isWrite = false) ∧
      (blk'.kind ≠ .constGlobal → NoRace n b o l k) ∧
      blk'.bytes.extract o (o + l) = blk.bytes.extract o (o + l) ∧
      Kept δ n (n.readAt blk' b o l k) ∧ SameEnd m (m.readAt blk b o l k) n (n.readAt blk' b o l k) := by
  have hb := (access_eq ha).2.1
  by_cases hK : blk.kind = .constGlobal
  · refine ⟨[], by rw [Mem.readAt_const hK]; exact .refl _, fun n hn => ?_⟩
    obtain ⟨blk', ha', hb', -⟩ := hn.access ha
    obtain rfl : blk' = blk := Option.some.inj (hb'.symm.trans (hn.const b blk hb hK))
    refine ⟨blk', ha', hw, fun h => absurd hK h, rfl, ?_⟩
    rw [Mem.readAt_const hK, Mem.readAt_const hK]
    exact ⟨.refl _, hn.env, hn.clocks, hn.scOff, fun _ _ => .inl ⟨rfl, rfl⟩⟩
  · refine ⟨[newEntry m b o l k], by rw [Mem.readAt_of_ne hK]; exact .recordAt (hr hK), fun n hn => ?_⟩
    obtain ⟨blk', ha', hb', hf⟩ := hn.access ha
    have hs := (blockForm_eq hf).2.2.2.2
    have hK' : blk'.kind ≠ .constGlobal := by rwa [(blockForm_eq hf).2.1]
    obtain ⟨se, en, nr⟩ := hn.recordAt b o l k
    refine ⟨blk', ha', fun h => absurd h hK', fun _ => nr (hr hK), Array.ext_getElem? fun i => ?_, ?_⟩
    · simp only [Array.getElem?_extract, hs]
      split
      · rename_i hi
        have := hn.bytes _ (List.mem_singleton_self _) (o + i) ⟨rfl, Nat.le_add_right _ _, by
          simp only [newEntry]; omega⟩
        simpa only [byteAt, newEntry, hb, hb', Option.bind_some] using this
      · rfl
    · rw [Mem.readAt_of_ne hK, Mem.readAt_of_ne hK']
      exact ⟨en ▸ .recordAt (nr (hr hK)), se⟩

theorem loadBytes (p : Ptr) (l a : Nat) : RecordedRun (Zig.loadBytes p l a) := by
  intro m v m' h
  obtain ⟨b, blk, o, ha, hr, rfl, rfl⟩ := loadBytes_ok h
  obtain ⟨δ, hk, hn⟩ := readAt ha (fun _ => rfl) hr
  refine ⟨δ, hk, fun n hag => ?_⟩
  obtain ⟨blk', ha', -, hr', he, hk', hs⟩ := hn n hag
  refine ⟨_, ?_, hk', hs⟩
  rw [← he]
  by_cases hK : blk'.kind = .constGlobal
  · rw [Mem.readAt_const hK]; exact loadBytes_const ha' hK
  · exact loadBytes_read ha' (fun _ => rfl) (hr' hK)

/-- The claim of a range is one recorded access. -/
theorem claimRange (p : Ptr) (l : Nat) (k : AccessKind) : RecordedRun (External.claimRange p l k) := by
  intro m v m' h
  obtain ⟨b, blk, o, ha, hw, hr, rfl⟩ := claimRange_ok h
  obtain ⟨δ, hk, hn⟩ := readAt ha hw hr
  refine ⟨δ, hk, fun n hag => ?_⟩
  obtain ⟨blk', ha', hw', hr', -, hk', hs⟩ := hn n hag
  exact ⟨_, claimRange_run ha' hw' hr', hk', hs⟩

/-- Decoding reads the blocks' addresses only. -/
theorem _root_.Zig.External.decodeLoad_forms {α : Type} [Enc α] {B B' : Array Block}
    (h : ∀ b : BlockId, (B'[b]?).map blockForm = (B[b]?).map blockForm) (bs : Array Byte) :
    (decodeLoad B' bs : Result α) = decodeLoad B bs := by
  have ha : addrIn B' = addrIn B := by
    funext p
    unfold addrIn
    split
    · rfl
    · rename_i b _
      have := h b
      cases h1 : B'[b]? <;> cases h2 : B[b]? <;> rw [h1, h2] at this <;>
        simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at this
      simp only [Option.map_some, (blockForm_eq this).2.2.2.1]
  unfold decodeLoad exposeBytes
  rw [ha]

theorem load {α : Type} [Enc α] (a : Nat) (p : Ptr) : RecordedRun (Zig.load α a p) :=
  bind (loadBytes p _ a) fun bs =>
    ofView (fun m => (decodeLoad m.blocks bs : Result α).run) (fun m => by
      simp only [Bind.bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift,
        MonadLift.monadLift, StateT.lift, ExceptT.bind, ExceptT.mk, Pure.pure, ExceptT.pure,
        ExceptT.run, Option.bind_some, ExceptT.bindCont]
      rcases (decodeLoad m.blocks bs : Option (Except Error α)) with _ | _ | _ <;> rfl)
      fun m n h => congrArg ExceptT.run (decodeLoad_forms h.forms bs)

/-- The bytes after a store. -/
theorem _root_.Zig.External.byteAt_write {m : Mem} {b : BlockId} {blk : Block} {o : Nat}
    {bs : Array Byte} (hb : m.blocks[b]? = some blk) (hfit : o + bs.size ≤ blk.bytes.size)
    (b' : BlockId) (i : Nat) :
    byteAt (m.write b blk o bs) b' i =
      if b' = b ∧ o ≤ i ∧ i < o + bs.size then bs[i - o]? else byteAt m b' i := by
  have hlt := (Array.getElem?_eq_some_iff.mp hb).1
  unfold byteAt Mem.write
  rw [Array.set!_eq_setIfInBounds]
  by_cases h : b' = b
  · subst h
    rw [Array.getElem?_setIfInBounds_self_of_lt hlt, hb, Option.bind_some, Option.bind_some,
      writeBytes_getElem? _ _ _ hfit]
    simp only [true_and]
  · rw [Array.getElem?_setIfInBounds_ne (Ne.symm h)]
    simp only [h, false_and, ↓reduceIte]

private theorem _root_.Zig.External.Kept.write {m : Mem} {b : BlockId} {blk : Block} {o : Nat}
    {bs : Array Byte} (hb : m.blocks[b]? = some blk) (hfit : o + bs.size ≤ blk.bytes.size)
    (hK : blk.kind ≠ .constGlobal) (hnr : NoRace m b o bs.size .write) :
    Kept [newEntry m b o bs.size .write] m ((m.recordAt b o bs.size .write).write b blk o bs) := by
  have k := Kept.recordAt hnr
  have hlt := (Array.getElem?_eq_some_iff.mp hb).1
  have hb' : (m.recordAt b o bs.size .write).blocks[b]? = some blk := hb
  refine { k with
    writes := fun b' i hne => ?_
    const := fun b' c h hc => ?_
    forms := fun b' => ?_
    rest := rfl }
  · rw [byteAt_write hb' hfit] at hne
    split at hne
    · rename_i hc
      exact ⟨_, List.mem_singleton_self _, ⟨hc.1.symm, hc.2⟩, rfl⟩
    · exact absurd rfl hne
  · have hne : b ≠ b' := by rintro rfl; rw [hb] at h; cases h; exact hK hc
    show (m.blocks.set! b _)[b']? = _
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne hne, h]
  · show ((m.blocks.set! b _)[b']?).map _ = _
    rw [Array.set!_eq_setIfInBounds]
    by_cases h : b = b'
    · subst h
      rw [Array.getElem?_setIfInBounds_self_of_lt hlt, hb]
      simp only [Option.map_some, blockForm, writeBytes_size _ _ _ hfit]
    · rw [Array.getElem?_setIfInBounds_ne h]

theorem storeBytes (p : Ptr) (a : Nat) (bs : Array Byte) : RecordedRun (Zig.storeBytes p a bs) := by
  intro m v m' h
  obtain ⟨b, blk, o, ha, hK, hr, rfl⟩ := storeBytes_ok h
  obtain ⟨-, hb, -, h0, hs, -, ho⟩ := access_eq ha
  have hfit : o + bs.size ≤ blk.bytes.size := by omega
  refine ⟨_, .write hb hfit hK hr, fun n hn => ?_⟩
  obtain ⟨blk', ha', hb', hf⟩ := hn.access ha
  have hfit' : o + bs.size ≤ blk'.bytes.size := by rwa [(blockForm_eq hf).2.2.2.2]
  have hK' : blk'.kind ≠ .constGlobal := by rwa [(blockForm_eq hf).2.1]
  obtain ⟨se, en, nr⟩ := hn.recordAt b o bs.size .write
  refine ⟨_, storeBytes_run ha' hK' (nr hr), en ▸ .write hb' hfit' hK' (nr hr),
    se.env, se.clocks, se.scOff, fun b' i => ?_⟩
  rw [byteAt_write (m := m.recordAt b o bs.size .write) hb hfit,
    byteAt_write (m := n.recordAt b o bs.size .write) hb' hfit']
  split
  · exact .inr rfl
  · exact .inl ⟨rfl, rfl⟩

/-- A step of the installed host: the result and the host after it are a function of the host, and
the thread leaves the SC order (`Mem.leaveSc`). -/
theorem hostStep {α : Type} {x : MemM α} (g : Env.Host → Option (Except Error (α × Env.Host)))
    (hx : ∀ m, x m = (g m.host).map (Except.map fun p => (p.1, (m.putEnv .host p.2).leaveSc true))) :
    RecordedRun x := by
  have kept : ∀ (m : Mem) (H : Env.Host), Kept [] m ((m.putEnv .host H).leaveSc true) := fun m H =>
    { Kept.refl m with
      footprint := by simp [Mem.leaveSc, Mem.putEnv]
      scOff := fun t h => by
        show t ∈ (m.putEnv .host H).scOffIf true
        unfold Mem.scOffIf
        split
        · exact Array.mem_push_of_mem _ h
        · exact h
      rest := rfl }
  intro m v m' h
  rw [hx] at h
  cases hr : g m.host with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    cases r with
    | error e => cases h
    | ok p =>
      cases h
      refine ⟨[], kept m p.2, fun n hn => ⟨(n.putEnv .host p.2).leaveSc true, ?_, kept n p.2, ?_⟩⟩
      · rw [hx, (Mem.env_eq_iff.mp hn.env).2.1, hr]; rfl
      · obtain ⟨hd, -, hc⟩ := Mem.env_eq_iff.mp hn.env
        refine ⟨Mem.env_eq_iff.mpr ⟨hd, rfl, hc⟩, hn.clocks, ?_, fun _ _ => .inl ⟨rfl, rfl⟩⟩
        show n.scOffIf true = m.scOffIf true
        unfold Mem.scOffIf Mem.onSc
        rw [hn.scOff, hn.current]

end RecordedRun

end Zig.External
