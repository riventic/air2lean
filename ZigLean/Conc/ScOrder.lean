import ZigLean.Conc.Lemmas

/-!
# Locations whose writes are all `seq_cst`

A location is *all `seq_cst`* (`ALoc.AllSc`) if every message is the value of plain memory (no
writer) or a `seq_cst` write of a thread that was on the SC order (`Mem.scOff`), and the newest
message is a `seq_cst` write, or the location's only one. At such a location a `seq_cst` operation of
a thread on the SC order behaves as in an interleaving (premise ORD-07 through the model's floors
`Mem.scReadOk` and `Mem.scSlotOk`):

* a read has one option, the newest message (`loadOpts_allSc`, `casOpts_allSc`,
  `weakCasOpts_allSc`);
* a store has one place, the end (`storeSlots_allSc`);
* the thread stays on the SC order (`weakRead_allSc`), and the location stays all `seq_cst`
  (`ALoc.AllSc.push`).

Reading an older message is not excluded for a thread off the SC order, nor for an operation of
another order: neither has a floor.
-/

namespace Zig

/-- Every message is a plain write or a `seq_cst` write of a thread on the SC order, and the newest
one is a `seq_cst` write or the only one. -/
structure ALoc.AllSc (l : ALoc) : Prop where
  ne : 0 < l.msgs.size
  msgs : ∀ p < l.msgs.size,
    (l.msgs[p]!).writer = none ∨ ((l.msgs[p]!).sc = true ∧ (l.msgs[p]!).dirty = false)
  last : l.msgs.size = 1 ∨ (l.msgs[l.msgs.size - 1]!).sc = true

/-- The newest `seq_cst` message of a location whose newest message is one. -/
theorem ALoc.lastSc_last {l : ALoc} (h0 : 0 < l.msgs.size)
    (h : (l.msgs[l.msgs.size - 1]!).sc = true) : l.lastSc = some (l.msgs.size - 1) := by
  obtain ⟨xs, x, hx⟩ : ∃ xs x, l.msgs = Array.push xs x := 
    Array.eq_push_of_size_ne_zero (by omega)
  unfold ALoc.lastSc
  rw [hx] at h ⊢
  have h : x.sc = true := by simpa using h
  rw [← Array.foldl_toList]
  simp [List.zipIdx_append, h]

namespace Conc.Proto

variable {m : Mem} {li c pos : Nat} {ord : AtomicOrder}

/-- A `seq_cst` read at an all-`seq_cst` location is an edge of the SC order. -/
theorem weakRead_allSc (hl : (m.atomics[li]!).AllSc) (ho : ord.isSc = true)
    (hp : pos < (m.atomics[li]!).msgs.size) :
    m.weakRead ord ((m.atomics[li]!).msgs[pos]!) = false := by
  unfold Mem.weakRead
  rcases hl.msgs pos hp with h | ⟨h1, h2⟩
  · rw [h]
  · split <;> simp [ho, h1, h2]

/-- The read floor of a thread on the SC order at an all-`seq_cst` location is the newest message. -/
theorem scReadOk_allSc (hl : (m.atomics[li]!).AllSc) (ho : ord.isSc = true)
    (hs : m.onSc m.current = true) (hp : pos < (m.atomics[li]!).msgs.size)
    (h : m.scReadOk li ord pos = true) : pos = (m.atomics[li]!).msgs.size - 1 := by
  rcases hl.last with h1 | h1
  · omega
  · unfold Mem.scReadOk at h
    simp only [ho, hs, Bool.and_self, Bool.not_true, Bool.false_or, ALoc.lastSc_last hl.ne h1,
      Option.all_some, weakRead_allSc hl ho hp, Bool.or_false, decide_eq_true_eq] at h
    omega

/-- **A `seq_cst` load or RMW reads the newest message.** -/
theorem loadOpts_allSc {rmw : Bool} (hl : (m.atomics[li]!).AllSc) (ho : ord.isSc = true)
    (hs : m.onSc m.current = true) (h : (loadOpts m li ord rmw)[c]? = some pos) :
    pos = (m.atomics[li]!).msgs.size - 1 :=
  scReadOk_allSc hl ho hs (loadOpts_lt h) (Array.mem_filter.mp (Array.mem_of_getElem? h)).2

/-- **A strong `seq_cst` compare-exchange reads the newest message**, whether it succeeds or fails:
both orders are `seq_cst`. -/
theorem casOpts_allSc {n : Nat} {succ fail : AtomicOrder} {e : BitVec n}
    (hl : (m.atomics[li]!).AllSc) (h1 : succ.isSc = true) (h2 : fail.isSc = true)
    (hs : m.onSc m.current = true) (h : (casOpts m li succ fail e)[c]? = some pos) :
    pos = (m.atomics[li]!).msgs.size - 1 := by
  have hm := Array.mem_of_getElem? h
  unfold casOpts casStrongOpts at hm
  rw [Array.mem_filter, Bool.and_eq_true] at hm
  exact scReadOk_allSc hl (by split <;> assumption) hs (casOpts_pos h).1 hm.2.2

/-- **A weak `seq_cst` compare-exchange reads the newest message**, also when it fails
spuriously. -/
theorem weakCasOpts_allSc {n : Nat} {succ fail : AtomicOrder} {e : BitVec n} {spurious : Bool}
    (hl : (m.atomics[li]!).AllSc) (h1 : succ.isSc = true) (h2 : fail.isSc = true)
    (hs : m.onSc m.current = true)
    (h : (weakCasOpts m li fail e (casOpts m li succ fail e))[c]? = some (pos, spurious)) :
    pos = (m.atomics[li]!).msgs.size - 1 := by
  have hm := Array.mem_of_getElem? h
  simp only [weakCasOpts_eq, Array.mem_append, Array.mem_map, Prod.mk.injEq] at hm
  rcases hm with ⟨p, hp, rfl, -⟩ | ⟨p, hp, rfl, -⟩
  · obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp hp
    exact casOpts_allSc hl h1 h2 hs hj
  · obtain ⟨hr, hf⟩ := Array.mem_filter.mp hp
    obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp hr
    exact scReadOk_allSc hl h2 hs (readOpts_lt hj) (Bool.and_eq_true_iff.mp hf).2

/-- **A `seq_cst` store goes to the end.** -/
theorem storeSlots_allSc {slot : Nat} (hl : (m.atomics[li]!).AllSc) (ho : ord.isSc = true)
    (hs : m.onSc m.current = true) (h : (storeSlots m li ord)[c]? = some slot) :
    slot = (m.atomics[li]!).msgs.size := by
  have hb := storeSlots_bounds h
  rcases hl.last with h1 | h1
  · omega
  · have hk := (Array.mem_filter.mp (Array.mem_of_getElem? h)).2
    unfold Mem.scSlotOk at hk
    simp only [ho, hs, Bool.and_self, Bool.not_true, Bool.false_or, ALoc.lastSc_last hl.ne h1,
      Option.all_some, decide_eq_true_eq] at hk
    have := hl.ne
    omega

end Conc.Proto

/-- A location that has only the value of plain memory is all `seq_cst`. -/
theorem ALoc.AllSc.single {l : ALoc} {x : Msg} (h : l.msgs = #[x]) (hw : x.writer = none) :
    l.AllSc := by
  refine ⟨by simp [h], fun p hp => .inl ?_, .inl (by simp [h])⟩
  have : p = 0 := by simpa [h] using hp
  subst this; simp [h, hw]

/-- A `seq_cst` write of a thread on the SC order at the end keeps the location all `seq_cst`. -/
theorem ALoc.AllSc.push {l : ALoc} (hl : l.AllSc) {x : Msg} (h1 : x.sc = true)
    (h2 : x.dirty = false) : ({ l with msgs := l.msgs.push x } : ALoc).AllSc := by
  refine ⟨by simp, fun p hp => ?_, .inr (by simp [h1])⟩
  simp only [Array.size_push] at hp
  rcases Nat.lt_succ_iff_lt_or_eq.mp hp with h | h
  · have e : (l.msgs.push x)[p]! = l.msgs[p]! := by
      rw [getElem!_pos (l.msgs.push x) p (by simp; omega), getElem!_pos l.msgs p h,
        Array.getElem_push_lt h]
    simpa only [e] using hl.msgs p h
  · subst h; right; simp [h1, h2]

end Zig
