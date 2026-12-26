import ZigLean.External
import ZigLean.Env.Bytes
import ZigLean.Conc.Lemmas
import ZigLean.Sep.Base.Heap

/-!
# Models whose own log entries are their footprint (E01, premise EXT-04)

`"footprint": "recorded"` binds a model whose bytes no parameter names (`readv`, `writev`: the
iovecs in memory do). The generated call claims nothing, so the model's own entries must carry the
race check. `Contract.Recorded` says that they do, for every run. A run that ends with a value

* adds **checked** entries (`Checked`): each is the current thread's plain read or write of bytes that
  the thread may access (`Mem.access`), has a clock that no other thread knows yet, and passed the
  race check;
* is **complete for writes** (`Kept`): every changed byte lies in an added write entry, no `const`
  global changes, every block keeps its liveness, kind, size and address, and nothing else in the
  memory changes but the thread's own clock, the environment and whether the thread is on the SC order;
* is **complete for reads** (`Agree`): the result, the added entries, the thread's clock, the
  environment and the changed bytes are the same from every memory that agrees on the bytes of the
  added entries, on the `const` globals, on the environment and on what an access reads without an entry
  (every block's liveness, kind, size and address, the current thread, and the threads, clocks and log
  of the race check);
* **leaves the SC order** (ORD-07) if it depends on the environment or changes it (`Trace.Settled`).

A run without a value has no memory to look at: `MemM` drops it. So the evidence names the entries that
the run had added, up to the step that ended it. They are checked, and the run ends in the same way from
every memory that agrees on them. A run that ends with `.illegal` needs none: it is the report of
undefined behaviour itself, and a memory where another byte makes the run end otherwise needs the entry.

**Plain accesses only.** The native access behind an entry is not known here. An atomic entry races with no
atomic access, so it would hide the race of a native plain access: a model of a `memset` with
`.atomicWrite` entries would pass beside an atomic store. A plain entry races with every kind of
conflicting access, so it is right for both.

A read of a `const` global adds no entry (MM-20), so the agreement names them. That hides no race: no
step writes one (`Mem.accessW` and `recordAccessIn` throw `.illegal`, `Kept.const` for a recorded
model), so it has the same bytes at every time of the run. Without the clause `writev` of a string
literal has no evidence (`tests/roadmap/models/Recorded.lean`, `writev_const`).

The evidence composes along `>>=` (`RecordedRun.bind`), so a model's is assembled from its parts.
-/

namespace Zig.External

/-- Byte `i` of block `b`. -/
def byteAt (m : Mem) (b : BlockId) (i : Nat) : Option Byte := (m.blocks[b]?).bind (·.bytes[i]?)

/-- What an access reads of a block without an entry: all but its bytes, and their number. -/
def blockForm (blk : Block) : Block × Nat := ({ blk with bytes := #[] }, blk.bytes.size)

/-- Entry `e` covers byte `i` of block `b`. -/
def _root_.Zig.FootprintEntry.Has (e : FootprintEntry) (b : BlockId) (i : Nat) : Prop :=
  e.block = b ∧ e.off ≤ i ∧ i < e.off + e.len

/-- A plain access. -/
def _root_.Zig.AccessKind.Plain (k : AccessKind) : Prop := k = .read ∨ k = .write

theorem _root_.Zig.AccessKind.Plain.read : AccessKind.read.Plain := by simp [AccessKind.Plain]
theorem _root_.Zig.AccessKind.Plain.write : AccessKind.write.Plain := by simp [AccessKind.Plain]

/-- What a run does besides its result: the entries that it adds to the access log, whether it depends on
the environment or changes it (`asks`), and whether the thread leaves the SC order (`leaves`). -/
structure Trace where
  log : List FootprintEntry
  asks : Bool
  leaves : Bool

/-- One run after the other. -/
def Trace.seq (s t : Trace) : Trace := ⟨s.log ++ t.log, s.asks || t.asks, s.leaves || t.leaves⟩

abbrev Trace.Any (_ : Trace) : Prop := True
/-- The thread leaves the SC order. -/
abbrev Trace.Leaves (t : Trace) : Prop := t.leaves = true
/-- A run that depends on the environment or changes it leaves the SC order (ORD-07). -/
abbrev Trace.Settled (t : Trace) : Prop := t.asks = true → t.leaves = true

/-- **The memories that a recorded run cannot tell apart**: `n` agrees with `m` on the bytes of the
entries `t.log`, on the `const` globals, on every block's liveness, kind, size and address, on the
current thread, on the state that the race check reads, and, if the run asks for it, on the
environment. -/
structure Agree (t : Trace) (m n : Mem) : Prop where
  bytes : ∀ e ∈ t.log, ∀ i, e.Has e.block i → byteAt n e.block i = byteAt m e.block i
  const : ∀ (b : BlockId) blk, m.blocks[b]? = some blk → blk.kind = .constGlobal →
    n.blocks[b]? = some blk
  env : t.asks = true → n.env = m.env
  forms : ∀ b : BlockId, (n.blocks[b]?).map blockForm = (m.blocks[b]?).map blockForm
  current : n.current = m.current
  threads : n.threads = m.threads
  clocks : n.clocks = m.clocks
  footprint : n.footprint = m.footprint

/-- The entry `e`, added by a run from `m`, is one that a checked plain access adds. -/
structure Checked (m : Mem) (e : FootprintEntry) : Prop where
  tid : e.tid = m.current
  plain : e.kind.Plain
  /-- The thread may access the bytes, and a write is not of a `const` global. -/
  access : ∃ blk, m.access ⟨some e.block, e.off⟩ e.len 1 = pure (e.block, blk, e.off) ∧
    (e.kind.isWrite = true → blk.kind ≠ .constGlobal)
  /-- No other thread knows the entry's clock yet. -/
  own : (m.clocks[m.current]!).get m.current < e.clock.get m.current
  others : ∀ u, u ≠ m.current → e.clock.get u = (m.clocks[m.current]!).get u
  free : raceCheck m e.clock e.block e.off e.len e.kind = none

/-- **What a recorded run with the trace `t` keeps.** -/
structure Kept (t : Trace) (m m' : Mem) : Prop where
  footprint : m'.footprint = m.footprint ++ t.log.toArray
  checked : ∀ e ∈ t.log, Checked m e
  writes : ∀ b i, byteAt m' b i ≠ byteAt m b i → ∃ e ∈ t.log, e.Has b i ∧ e.kind.isWrite = true
  const : ∀ (b : BlockId) blk, m.blocks[b]? = some blk → blk.kind = .constGlobal →
    m'.blocks[b]? = some blk
  forms : ∀ b : BlockId, (m'.blocks[b]?).map blockForm = (m.blocks[b]?).map blockForm
  /-- The clock moves on in the current thread's own component only. -/
  clocks : ∀ t u, (m.clocks[t]!).get u ≤ (m'.clocks[t]!).get u ∧
    (t ≠ m.current ∨ u ≠ m.current → (m'.clocks[t]!).get u = (m.clocks[t]!).get u)
  env : t.asks = false → m'.env = m.env
  scOff : m'.scOff = m.scOffIf t.leaves
  /-- Nothing else changes. -/
  rest : m' = { m with
    blocks := m'.blocks, footprint := m'.footprint, clocks := m'.clocks, scOff := m'.scOff
    host := m'.host, dev := m'.dev, os := { m.os with clockReads := m'.os.clockReads } }

/-- The runs `m` to `m'` and `n` to `n'` with the trace `t` end with the same clocks and, if they ask for
the environment, in the same one, and change the same bytes to the same values. -/
structure SameEnd (t : Trace) (m m' n n' : Mem) : Prop where
  env : t.asks = true → n'.env = m'.env
  clocks : n'.clocks = m'.clocks
  bytes : ∀ b i, (byteAt m' b i = byteAt m b i ∧ byteAt n' b i = byteAt n b i) ∨
    byteAt n' b i = byteAt m' b i

/-- One action's runs are recorded (module doc), and the traces of those with a value satisfy `P`: first
the runs that end with a value, then the others but `.illegal`. -/
def RecordedRun {α : Type} (P : Trace → Prop) (x : MemM α) : Prop :=
  (∀ m v m', x m = some (.ok (v, m')) → ∃ t, P t ∧ Kept t m m' ∧
    ∀ n, Agree t m n → ∃ n', x n = some (.ok (v, n')) ∧ Kept t n n' ∧ SameEnd t m m' n n') ∧
  ∀ m, (∀ p, x m ≠ some (.ok p)) → x m ≠ some (.error .illegal) →
    ∃ t : Trace, (∀ e ∈ t.log, Checked m e) ∧ ∀ n, Agree t m n → x n = x m

/-- **The evidence of a `"footprint": "recorded"` binding** (premise EXT-04). -/
def Contract.Recorded {Args Result : Type} (implementation : Args → MemM Result) : Prop :=
  ∀ args, RecordedRun Trace.Settled (implementation args)

/-! ## Composition -/

theorem blockForm_eq {b b' : Block} (h : blockForm b' = blockForm b) :
    b'.align = b.align ∧ b'.kind = b.kind ∧ b'.live = b.live ∧ b'.addr = b.addr ∧
      b'.bytes.size = b.bytes.size := by
  simp only [blockForm, Prod.mk.injEq, Block.mk.injEq, true_and] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩

section
variable {m n : Mem} (hf : ∀ b : BlockId, (n.blocks[b]?).map blockForm = (m.blocks[b]?).map blockForm)
include hf

theorem block_forms {b : BlockId} {blk : Block} (hb : m.blocks[b]? = some blk) :
    ∃ blk', n.blocks[b]? = some blk' ∧ blockForm blk' = blockForm blk := by
  have hf := hf b
  rw [hb] at hf
  cases hn : n.blocks[b]? with
  | none => rw [hn] at hf; cases hf
  | some blk' => rw [hn] at hf; exact ⟨blk', rfl, Option.some.inj hf⟩

theorem isErrno_forms (b : BlockId) : n.isErrno b = m.isErrno b := by
  unfold Mem.isErrno
  cases hb : m.blocks[b]? with
  | none =>
    have := hf b
    rw [hb] at this
    cases hn : n.blocks[b]? with
    | none => rfl
    | some _ => rw [hn] at this; cases this
  | some blk =>
    obtain ⟨blk', hn, hf'⟩ := block_forms hf hb
    have hk := (blockForm_eq hf').2.1
    obtain ⟨_, _, k, _, _⟩ := blk
    obtain ⟨_, _, k', _, _⟩ := blk'
    cases hk
    rw [hn]
    cases k <;> rfl

/-- An access check passes at the same place. -/
theorem access_forms (hc : n.current = m.current) {p : Ptr} {l a : Nat} {b : BlockId} {blk : Block}
    {o : Nat} (hm : m.access p l a = Pure.pure (b, blk, o)) :
    ∃ blk', n.access p l a = Pure.pure (b, blk', o) ∧ n.blocks[b]? = some blk' ∧
      blockForm blk' = blockForm blk := by
  obtain ⟨hpb, hb, -⟩ := access_eq hm
  obtain ⟨blk', hb', hf'⟩ := block_forms hf hb
  obtain ⟨-, hk, hl, ha, hs⟩ := blockForm_eq hf'
  refine ⟨blk', ?_, hb', hf'⟩
  unfold Mem.access at hm ⊢
  rw [hpb] at hm ⊢
  simp only [hb, hb', hk, hl, ha, hs, hc] at hm ⊢
  split at hm
  · rename_i hc
    cases hm
    rw [if_pos hc]
  · cases hm

end

theorem Kept.refl (a : Bool) (m : Mem) : Kept ⟨[], a, false⟩ m m where
  footprint := by simp
  checked := by simp
  writes := fun _ _ h => absurd rfl h
  const := fun _ _ h _ => h
  forms := fun _ => rfl
  clocks := fun _ _ => ⟨Nat.le_refl _, fun _ => rfl⟩
  env := fun _ => rfl
  scOff := rfl
  rest := rfl

section
variable {t t₁ t₂ : Trace} {m m₁ m₂ n n₁ n₂ : Mem}

theorem Kept.current (h : Kept t m m₁) : m₁.current = m.current := by rw [h.rest]
theorem Kept.threads (h : Kept t m m₁) : m₁.threads = m.threads := by rw [h.rest]

/-- A check against the longer log is one against the shorter. -/
theorem raceCheck_prefix {δ : List FootprintEntry} {c : VClock} {b : BlockId} {o l : Nat}
    {k : AccessKind} (hf : m₁.footprint = m.footprint ++ δ.toArray) (hc : m₁.current = m.current)
    (ht : m₁.threads = m.threads) (hE : m₁.isErrno b = m.isErrno b)
    (h : raceCheck m₁ c b o l k = none) : raceCheck m c b o l k = none := by
  have hs : m₁.solo = m.solo := by unfold Mem.solo; rw [hc, ht]
  unfold raceCheck at h ⊢
  rw [hs, hE] at h
  split
  · rfl
  · rename_i hn
    rw [if_neg hn, hf] at h
    unfold raceAt at h ⊢
    rw [Array.findSome?_append] at h
    exact (Option.or_eq_none_iff.mp h).1

/-- An entry that is checked after a part of the run is checked at its start. -/
theorem Kept.back (h : Kept t m m₁) {e : FootprintEntry} (c : Checked m₁ e) : Checked m e where
  tid := c.tid.trans h.current
  plain := c.plain
  access := by
    obtain ⟨blk, ha, hw⟩ := c.access
    obtain ⟨blk', ha', -, hf⟩ := access_forms (fun b => (h.forms b).symm) h.current.symm ha
    exact ⟨blk', ha', fun hk => (blockForm_eq hf).2.1 ▸ hw hk⟩
  own := by
    have := (h.clocks m.current m.current).1
    have := c.own
    rw [h.current] at this
    omega
  others := fun u hu => by
    rw [c.others u (h.current ▸ hu), h.current]
    exact (h.clocks m.current u).2 (.inr hu)
  free := raceCheck_prefix h.footprint h.current h.threads (isErrno_forms h.forms _) c.free

theorem _root_.Zig.Mem.scOffIf_seq {a b : Bool} (hc : m₁.current = m.current)
    (hs : m₁.scOff = m.scOffIf a) : m₁.scOffIf b = m.scOffIf (a || b) := by
  unfold Mem.scOffIf Mem.onSc at hs ⊢
  rw [hs, hc]
  cases a <;> cases b <;> by_cases h : m.scOff.contains m.current = true <;> simp_all

theorem Kept.trans (h₁ : Kept t₁ m m₁) (h₂ : Kept t₂ m₁ m₂) : Kept (t₁.seq t₂) m m₂ where
  footprint := by rw [h₂.footprint, h₁.footprint]; simp [Trace.seq]
  checked := fun e he => (List.mem_append.mp he).elim (h₁.checked e) fun he => h₁.back (h₂.checked e he)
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
  env := fun h => by
    obtain ⟨a₁, a₂⟩ := Bool.or_eq_false_iff.mp h
    exact (h₂.env a₂).trans (h₁.env a₁)
  scOff := h₂.scOff.trans (Mem.scOffIf_seq h₁.current h₁.scOff)
  rest := by
    have e₁ := h₁.rest
    have e₂ := h₂.rest
    rw [e₁] at e₂
    exact e₂

theorem Agree.left (h : Agree (t₁.seq t₂) m n) : Agree t₁ m n :=
  { h with
    bytes := fun e he => h.bytes e (List.mem_append_left _ he)
    env := fun a => h.env (by simp [Trace.seq, a]) }

/-- After the first part of two runs, the memories agree for the second. -/
theorem Agree.next (h : Agree (t₁.seq t₂) m n) (hm : Kept t₁ m m₁) (hn : Kept t₁ n n₁)
    (hs : SameEnd t₁ m m₁ n n₁) : Agree t₂ m₁ n₁ where
  bytes := fun e he i hi => by
    rcases hs.bytes e.block i with ⟨h1, h2⟩ | h1
    · rw [h1, h2]; exact h.bytes e (List.mem_append_right _ he) i hi
    · exact h1
  const := fun b blk hb hk => by
    obtain ⟨blk₀, h0, hf⟩ := block_forms (fun b => (hm.forms b).symm) hb
    have hk₀ : blk₀.kind = .constGlobal := (blockForm_eq hf).2.1.trans hk
    have := hm.const b blk₀ h0 hk₀
    rw [hb] at this
    cases this
    exact hn.const b _ (h.const b _ h0 hk) hk
  env := fun a => by
    cases a₁ : t₁.asks with
    | true => exact hs.env a₁
    | false => rw [hn.env a₁, hm.env a₁]; exact h.env (by simp [Trace.seq, a])
  forms := fun b => ((hn.forms b).trans (h.forms b)).trans (hm.forms b).symm
  current := by rw [hn.current, hm.current, h.current]
  threads := by rw [hn.threads, hm.threads, h.threads]
  clocks := hs.clocks
  footprint := by rw [hn.footprint, hm.footprint, h.footprint]

theorem SameEnd.trans (h₁ : SameEnd t₁ m m₁ n n₁) (h₂ : SameEnd t₂ m₁ m₂ n₁ n₂)
    (hm : Kept t₂ m₁ m₂) (hn : Kept t₂ n₁ n₂) : SameEnd (t₁.seq t₂) m m₂ n n₂ where
  env := fun a => by
    cases a₂ : t₂.asks with
    | true => exact h₂.env a₂
    | false => rw [hm.env a₂, hn.env a₂]; exact h₁.env (by simpa [Trace.seq, a₂] using a)
  clocks := h₂.clocks
  bytes := fun b i => by
    rcases h₂.bytes b i with ⟨a, b'⟩ | h
    · rcases h₁.bytes b i with ⟨c, d⟩ | h
      · exact .inl ⟨a.trans c, b'.trans d⟩
      · exact .inr (by rw [a, b', h])
    · exact .inr h

end

namespace RecordedRun

variable {α β : Type}

/-- One action after the other. The second starts in a memory that only the first one's entries, clock
and environment can tell apart from another, so what a run depends on is in the two logs together, also
if the second ends without a value. -/
theorem bind {P Q R : Trace → Prop} {x : MemM α} {f : α → MemM β} (hx : RecordedRun P x)
    (hf : ∀ v, RecordedRun Q (f v))
    (hR : ∀ s t, P s → Q t → R (s.seq t) := by
      intros
      first
        | exact trivial
        | (simp_all [Trace.seq, Trace.Leaves, Trace.Settled]; done)
        | grind [Trace.seq, Trace.Settled]) :
    RecordedRun R (x >>= f) := by
  refine ⟨fun m w m₂ h => ?_, fun m hv hi => ?_⟩
  · rw [memM_bind_apply] at h
    cases hr : (x m : Option (Except Error (α × Mem))) with
    | none => rw [hr] at h; cases h
    | some r =>
      rw [hr] at h
      cases r with
      | error e => cases h
      | ok p =>
        obtain ⟨v, m₁⟩ := p
        obtain ⟨t₁, p₁, k₁, s₁⟩ := hx.1 m v m₁ hr
        obtain ⟨t₂, p₂, k₂, s₂⟩ := (hf v).1 m₁ w m₂ h
        refine ⟨t₁.seq t₂, hR _ _ p₁ p₂, k₁.trans k₂, fun n ha => ?_⟩
        obtain ⟨n₁, r₁, l₁, e₁⟩ := s₁ n ha.left
        obtain ⟨n₂, r₂, l₂, e₂⟩ := s₂ n₁ (ha.next k₁ l₁ e₁)
        exact ⟨n₂, by rw [memM_bind_apply, r₁]; exact r₂, l₁.trans l₂, e₁.trans e₂ k₂ l₂⟩
  · rw [memM_bind_apply] at hv hi ⊢
    cases hr : (x m : Option (Except Error (α × Mem))) with
    | none =>
      obtain ⟨t, c, s⟩ := hx.2 m (by rw [hr]; exact fun _ h => nomatch h)
        (by rw [hr]; exact fun h => nomatch h)
      exact ⟨t, c, fun n ha => by rw [memM_bind_apply, s n ha, hr]⟩
    | some r =>
      rw [hr] at hv hi
      cases r with
      | error e =>
        obtain ⟨t, c, s⟩ := hx.2 m (by rw [hr]; exact fun _ h => nomatch h)
          (by rw [hr]; exact fun h => hi (by cases h; rfl))
        exact ⟨t, c, fun n ha => by rw [memM_bind_apply, s n ha, hr]⟩
      | ok p =>
        obtain ⟨v, m₁⟩ := p
        obtain ⟨t₁, -, k₁, s₁⟩ := hx.1 m v m₁ hr
        obtain ⟨t₂, c₂, s₂⟩ := (hf v).2 m₁ hv hi
        refine ⟨t₁.seq t₂, fun e he => (List.mem_append.mp he).elim (k₁.checked e) fun he =>
          k₁.back (c₂ e he), fun n ha => ?_⟩
        obtain ⟨n₁, r₁, l₁, e₁⟩ := s₁ n ha.left
        rw [memM_bind_apply, r₁]
        exact s₂ n₁ (ha.next k₁ l₁ e₁)

/-- `bind` for parts of which nothing more is asked than that they are recorded. -/
theorem bindAny {x : MemM α} {f : α → MemM β} (hx : RecordedRun Trace.Any x)
    (hf : ∀ v, RecordedRun Trace.Any (f v)) : RecordedRun Trace.Any (x >>= f) :=
  bind hx hf fun _ _ _ _ => trivial

theorem throw {P : Trace → Prop} (e : Error) : RecordedRun P (throw e : MemM α) :=
  ⟨fun _ _ _ h => (nomatch h), fun _ _ _ => ⟨⟨[], false, false⟩, by simp, fun _ _ => rfl⟩⟩

/-- A step that keeps the memory, with a result that the agreement fixes. -/
theorem ofView {P : Trace → Prop} (a : Bool) (g : Mem → Option (Except Error α)) {x : MemM α}
    (hx : ∀ m, x m = (g m).map (Except.map (·, m)))
    (hg : ∀ m n, Agree ⟨[], a, false⟩ m n → g n = g m) (hP : P ⟨[], a, false⟩ := by
      first | exact trivial | exact fun h => nomatch h) :
    RecordedRun P x := by
  refine ⟨fun m v m' h => ?_, fun m hv _ => ⟨⟨[], a, false⟩, by simp, fun n ha => ?_⟩⟩
  · have hv : g m = some (.ok v) ∧ m' = m := by
      rw [hx] at h
      cases hr : g m with
      | none => rw [hr] at h; cases h
      | some r => rw [hr] at h; cases r with
        | error e => cases h
        | ok w => cases h; exact ⟨rfl, rfl⟩
    obtain ⟨hv, rfl⟩ := hv
    exact ⟨_, hP, .refl a _, fun n ha => ⟨n, by rw [hx, hg _ _ ha, hv]; rfl, .refl a _,
      ⟨ha.env, ha.clocks, fun _ _ => .inl ⟨rfl, rfl⟩⟩⟩⟩
  · rw [hx] at hv
    rw [hx, hx, hg _ _ ha]
    cases hr : g m with
    | none => rfl
    | some r => cases r with
      | error e => rfl
      | ok w => exact absurd (by rw [hr]; rfl) (hv (w, m))

theorem pure {P : Trace → Prop} (v : α) (hP : P ⟨[], false, false⟩ := by
      first | exact trivial | exact fun h => nomatch h) :
    RecordedRun P (Pure.pure v : MemM α) :=
  ofView false (fun _ => some (.ok v)) (fun _ => rfl) (fun _ _ _ => rfl) hP

theorem ite {P : Trace → Prop} {c : Prop} [Decidable c] {x y : MemM α} (hx : RecordedRun P x)
    (hy : RecordedRun P y) : RecordedRun P (if c then x else y) := by
  split
  · exact hx
  · exact hy

end RecordedRun

/-! ## Checked accesses -/

/-- The entry that `recordAccess` adds. -/
def newEntry (m : Mem) (b : BlockId) (o l : Nat) (k : AccessKind) : FootprintEntry :=
  ⟨m.current, (m.clocks[m.current]!).bump m.current, b, o, l, k⟩

/-- A plain access is no atomic write of a word that another thread compared. -/
theorem _root_.Zig.AccessKind.Plain.uncompared {k : AccessKind} (h : k.Plain) (m : Mem) (b : BlockId)
    (o l : Nat) : m.writesCompared b o l k = false := by
  cases k <;> first | rfl | simp [AccessKind.Plain] at h

/-- A race-free plain access that `Mem.access` lets pass keeps all but the log and the thread's own
clock. -/
theorem Kept.recordAt {m : Mem} {p : Ptr} {b : BlockId} {blk : Block} {o l a : Nat} {k : AccessKind}
    (hk : k.Plain) (ha : m.access p l a = Pure.pure (b, blk, o))
    (hw : k.isWrite = true → blk.kind ≠ .constGlobal) (hnr : NoRace m b o l k) :
    Kept ⟨[newEntry m b o l k], false, false⟩ m (m.recordAt b o l k) where
  footprint := by simp [Mem.recordAt, newEntry]
  checked := fun e he => by
    obtain rfl := List.mem_singleton.mp he
    obtain ⟨-, hb, hl, h0, hn, -, ho⟩ := access_eq ha
    refine ⟨rfl, hk, ⟨blk, ?_, hw⟩, by simp only [newEntry, VClock.get_bump_self]; omega,
      fun u hu => VClock.get_bump_ne _ _ _ hu, hnr⟩
    exact access_of_live (p := ⟨some b, o⟩) rfl hb hl (Int.natCast_nonneg o)
      (by show (o : Int) + l ≤ _; omega) (Nat.mod_one _) (access_lo ha)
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
  env := fun _ => rfl
  scOff := by show m.scOffIf _ = _; rw [hk.uncompared]
  rest := rfl

theorem Agree.recordAt {t : Trace} {m n : Mem} (h : Agree t m n) (b : BlockId) (o l : Nat)
    (k : AccessKind) :
    SameEnd t m (m.recordAt b o l k) n (n.recordAt b o l k) ∧
      newEntry n b o l k = newEntry m b o l k ∧ (NoRace m b o l k → NoRace n b o l k) := by
  refine ⟨⟨h.env, ?_, fun _ _ => .inl ⟨rfl, rfl⟩⟩, ?_, fun hr => ?_⟩
  · simp only [Mem.recordAt, h.clocks, h.current]
  · simp only [newEntry, h.clocks, h.current]
  · unfold NoRace raceCheck Mem.solo at hr ⊢
    rw [isErrno_forms h.forms b, h.current, h.threads, h.footprint, h.clocks]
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

/-- A claim of a range either fails with `.illegal` or performs the checked access. -/
theorem claimRange_cases (p : Ptr) (l : Nat) (k : AccessKind) (m : Mem) :
    claimRange p l k m = some (.error .illegal) ∨ ∃ r, claimRange p l k m = some (.ok r) := by
  rcases access_cases m p l 1 with h | ⟨b, blk, o, h⟩
  · left
    simp [claimRange, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, liftM,
      monadLift, MonadLift.monadLift, StateT.lift, throw, throwThe, MonadExceptOf.throw, ExceptT.mk,
      ExceptT.bind, ExceptT.bindCont, Pure.pure, ExceptT.pure]
  by_cases hw : blk.kind = .constGlobal ∧ k.isWrite = true
  · left
    simp [claimRange, h, recordAccessIn, hw.1, hw.2, bind, StateT.bind, get, getThe, MonadStateOf.get,
      StateT.get, liftM, monadLift, MonadLift.monadLift, StateT.lift, throw, throwThe,
      MonadExceptOf.throw, ExceptT.mk, ExceptT.bind, ExceptT.bindCont, Pure.pure, ExceptT.pure]
  have hw : blk.kind = .constGlobal → k.isWrite = false := fun hK =>
    Bool.eq_false_iff.mpr fun h => hw ⟨hK, h⟩
  by_cases hr : blk.kind ≠ .constGlobal → NoRace m b o l k
  · exact .inr ⟨_, claimRange_run h hw hr⟩
  · left
    obtain ⟨hK, hr⟩ := Classical.not_imp.mp hr
    cases he : raceCheck m (VClock.bump (m.clocks[m.current]!) m.current) b o l k with
    | none => exact absurd he hr
    | some e =>
      have hi := Env.Linux.raceCheck_illegal' he
      subst hi
      simp [claimRange, h, recordAccessIn, hK, recordAccess, he, bind, StateT.bind, get, getThe,
        MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, StateT.lift, throw,
        throwThe, MonadExceptOf.throw, ExceptT.mk, ExceptT.bind, ExceptT.bindCont, Pure.pure,
        ExceptT.pure]

namespace RecordedRun

open Conc.Proto

/-- A step that ends with a value or with `.illegal` depends on what its entries name in the first case
only. -/
private theorem ofValues {α : Type} {P : Trace → Prop} {x : MemM α}
    (h : ∀ m v m', x m = some (.ok (v, m')) → ∃ δ, Kept ⟨δ, false, false⟩ m m' ∧
      ∀ n, Agree ⟨δ, false, false⟩ m n → ∃ n', x n = some (.ok (v, n')) ∧
        Kept ⟨δ, false, false⟩ n n' ∧ SameEnd ⟨δ, false, false⟩ m m' n n')
    (hx : ∀ m, x m = some (.error .illegal) ∨ ∃ r, x m = some (.ok r))
    (hP : ∀ δ, P ⟨δ, false, false⟩) : RecordedRun P x :=
  ⟨fun m v m' e => let ⟨δ, hk, hn⟩ := h m v m' e; ⟨_, hP δ, hk, hn⟩, fun m hv hi =>
    (hx m).elim (fun e => absurd e hi) fun ⟨r, e⟩ => absurd e (hv r)⟩

/-- The plain access of `blk` in two memories that agree: nothing for a read of a `const` global, else
the same new entry. -/
private theorem readAt {p : Ptr} {l a : Nat} {k : AccessKind} {m : Mem} {b : BlockId} {blk : Block}
    {o : Nat} (hp : k.Plain) (ha : m.access p l a = Pure.pure (b, blk, o))
    (hw : blk.kind = .constGlobal → k.isWrite = false)
    (hr : blk.kind ≠ .constGlobal → NoRace m b o l k) :
    ∃ δ, Kept ⟨δ, false, false⟩ m (m.readAt blk b o l k) ∧
      ∀ n, Agree ⟨δ, false, false⟩ m n → ∃ blk',
      n.access p l a = Pure.pure (b, blk', o) ∧ (blk'.kind = .constGlobal → k.isWrite = false) ∧
      (blk'.kind ≠ .constGlobal → NoRace n b o l k) ∧
      blk'.bytes.extract o (o + l) = blk.bytes.extract o (o + l) ∧
      Kept ⟨δ, false, false⟩ n (n.readAt blk' b o l k) ∧
      SameEnd ⟨δ, false, false⟩ m (m.readAt blk b o l k) n (n.readAt blk' b o l k) := by
  have hb := (access_eq ha).2.1
  by_cases hK : blk.kind = .constGlobal
  · refine ⟨[], by rw [Mem.readAt_const hK]; exact .refl _ _, fun n hn => ?_⟩
    obtain ⟨blk', ha', hb', -⟩ := access_forms hn.forms hn.current ha
    obtain rfl : blk' = blk := Option.some.inj (hb'.symm.trans (hn.const b blk hb hK))
    refine ⟨blk', ha', hw, fun h => absurd hK h, rfl, ?_⟩
    rw [Mem.readAt_const hK, Mem.readAt_const hK]
    exact ⟨.refl _ _, hn.env, hn.clocks, fun _ _ => .inl ⟨rfl, rfl⟩⟩
  · refine ⟨[newEntry m b o l k], by
      rw [Mem.readAt_of_ne hK]; exact .recordAt hp ha (fun _ => hK) (hr hK), fun n hn => ?_⟩
    obtain ⟨blk', ha', hb', hf⟩ := access_forms hn.forms hn.current ha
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
      exact ⟨en ▸ .recordAt hp ha' (fun _ => hK') (nr (hr hK)), se⟩

theorem loadBytes {P : Trace → Prop} (p : Ptr) (l a : Nat)
    (hP : ∀ δ, P ⟨δ, false, false⟩ := by
      intros; first | exact trivial | exact fun h => nomatch h) : RecordedRun P (Zig.loadBytes p l a) := by
  refine ofValues (fun m v m' h => ?_) (fun m => ?_) hP
  · obtain ⟨b, blk, o, ha, hr, rfl, rfl⟩ := loadBytes_ok h
    obtain ⟨δ, hk, hn⟩ := readAt .read ha (fun _ => rfl) hr
    refine ⟨δ, hk, fun n hag => ?_⟩
    obtain ⟨blk', ha', -, hr', he, hk', hs⟩ := hn n hag
    refine ⟨_, ?_, hk', hs⟩
    rw [← he]
    by_cases hK : blk'.kind = .constGlobal
    · rw [Mem.readAt_const hK]; exact loadBytes_const ha' hK
    · exact loadBytes_read ha' (fun _ => rfl) (hr' hK)
  · exact (Env.Linux.loadBytes_cases p l a m).imp id fun ⟨_, _, _, _, h⟩ => ⟨_, h⟩

/-- A load whose value is not used: the bytes are read, not decoded. -/
theorem loadDiscardBytes {P : Trace → Prop} (l a : Nat) (p : Ptr)
    (hP : ∀ δ, P ⟨δ, false, false⟩ := by
      intros; first | exact trivial | exact fun h => nomatch h) : RecordedRun P (Zig.loadDiscardBytes l a p) := by
  rw [Zig.loadDiscardBytes_eq]
  exact bind (P := fun t => t.asks = false ∧ t.leaves = false) (Q := fun t => t = ⟨[], false, false⟩)
    (loadBytes p l a fun _ => ⟨rfl, rfl⟩) (fun _ => pure () rfl)
    fun ⟨δ, _, _⟩ _ ⟨h1, h2⟩ h => by subst h; cases h1; cases h2; exact hP _

/-- The claim of a range is one recorded plain access. -/
theorem claimRange {P : Trace → Prop} (p : Ptr) (l : Nat) {k : AccessKind} (hp : k.Plain)
    (hP : ∀ δ, P ⟨δ, false, false⟩ := by
      intros; first | exact trivial | exact fun h => nomatch h) : RecordedRun P (External.claimRange p l k) := by
  refine ofValues (fun m v m' h => ?_) (claimRange_cases p l k) hP
  obtain ⟨b, blk, o, ha, hw, hr, rfl⟩ := claimRange_ok h
  obtain ⟨δ, hk, hn⟩ := readAt hp ha hw hr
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

theorem load {α : Type} [Enc α] {P : Trace → Prop} (a : Nat) (p : Ptr)
    (hP : ∀ δ, P ⟨δ, false, false⟩ := by
      intros; first | exact trivial | exact fun h => nomatch h) : RecordedRun P (Zig.load α a p) :=
  bind (P := fun t => t.asks = false ∧ t.leaves = false) (Q := fun t => t = ⟨[], false, false⟩)
    (loadBytes p _ a fun _ => ⟨rfl, rfl⟩) (hR := fun ⟨δ, _, _⟩ _ ⟨h1, h2⟩ h => by
      subst h; cases h1; cases h2; exact hP _) fun bs =>
    ofView false (fun m => (decodeLoad m.blocks bs : Result α).run) (hP := rfl) (fun m => by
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
    (hK : blk.kind ≠ .constGlobal) {p : Ptr} {a : Nat}
    (ha : m.access p bs.size a = Pure.pure (b, blk, o)) (hnr : NoRace m b o bs.size .write) :
    Kept ⟨[newEntry m b o bs.size .write], false, false⟩ m
      ((m.recordAt b o bs.size .write).write b blk o bs) := by
  have k := Kept.recordAt .write ha (fun _ => hK) hnr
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

theorem storeBytes {P : Trace → Prop} (p : Ptr) (a : Nat) (bs : Array Byte)
    (hP : ∀ δ, P ⟨δ, false, false⟩ := by
      intros; first | exact trivial | exact fun h => nomatch h) : RecordedRun P (Zig.storeBytes p a bs) := by
  refine ofValues (fun m v m' h => ?_) (fun m => ?_) hP
  · obtain ⟨b, blk, o, ha, hK, hr, rfl⟩ := storeBytes_ok h
    obtain ⟨-, hb, -, h0, hs, -, ho⟩ := access_eq ha
    have hfit : o + bs.size ≤ blk.bytes.size := by omega
    refine ⟨_, .write hb hfit hK ha hr, fun n hn => ?_⟩
    obtain ⟨blk', ha', hb', hf⟩ := access_forms hn.forms hn.current ha
    have hfit' : o + bs.size ≤ blk'.bytes.size := by rwa [(blockForm_eq hf).2.2.2.2]
    have hK' : blk'.kind ≠ .constGlobal := by rwa [(blockForm_eq hf).2.1]
    obtain ⟨se, en, nr⟩ := hn.recordAt b o bs.size .write
    refine ⟨_, storeBytes_run ha' hK' (nr hr), en ▸ .write hb' hfit' hK' ha' (nr hr),
      se.env, se.clocks, fun b' i => ?_⟩
    rw [byteAt_write (m := m.recordAt b o bs.size .write) hb hfit,
      byteAt_write (m := n.recordAt b o bs.size .write) hb' hfit']
    split
    · exact .inr rfl
    · exact .inl ⟨rfl, rfl⟩
  · exact (Env.Linux.storeBytes_cases p a bs m).imp id fun ⟨_, _, _, _, h⟩ => ⟨_, h⟩

/-- A step of the installed host: the result and the host after it are a function of the host, and
the thread leaves the SC order (`Mem.leaveSc`). -/
theorem hostStep {α : Type} {P : Trace → Prop} {x : MemM α}
    (g : Env.Host → Option (Except Error (α × Env.Host)))
    (hx : ∀ m, x m = (g m.host).map (Except.map fun p => (p.1, (m.putEnv .host p.2).leaveSc true)))
    (hP : P ⟨[], true, true⟩ := by
      first | exact trivial | exact rfl | exact fun _ => rfl) : RecordedRun P x := by
  have kept : ∀ (m : Mem) (H : Env.Host), Kept ⟨[], true, true⟩ m ((m.putEnv .host H).leaveSc true) :=
    fun m H => { Kept.refl true m with
      footprint := by simp [Mem.leaveSc, Mem.putEnv]
      env := fun h => nomatch h
      scOff := rfl
      rest := rfl }
  have host : ∀ {m n : Mem}, Agree ⟨[], true, true⟩ m n → n.host = m.host := fun hn =>
    (Mem.env_eq_iff.mp (hn.env rfl)).2.1
  refine ⟨fun m v m' h => ?_, fun m hv _ => ⟨⟨[], true, true⟩, by simp, fun n hn => ?_⟩⟩
  · rw [hx] at h
    cases hr : g m.host with
    | none => rw [hr] at h; cases h
    | some r =>
      rw [hr] at h
      cases r with
      | error e => cases h
      | ok p =>
        cases h
        refine ⟨_, hP, kept m p.2, fun n hn => ⟨(n.putEnv .host p.2).leaveSc true, ?_, kept n p.2, ?_⟩⟩
        · rw [hx, host hn, hr]; rfl
        · obtain ⟨hd, -, hc⟩ := Mem.env_eq_iff.mp (hn.env rfl)
          exact ⟨fun _ => Mem.env_eq_iff.mpr ⟨hd, rfl, hc⟩, hn.clocks, fun _ _ => .inl ⟨rfl, rfl⟩⟩
  · rw [hx] at hv
    rw [hx, hx, host hn]
    cases hr : g m.host with
    | none => rfl
    | some r => cases r with
      | error e => rfl
      | ok p => exact absurd (by rw [hr]; rfl) (hv _)

end RecordedRun

end Zig.External
