import ZigLean.Conc.Base.Lock
import ZigLean.Conc.WeakCas
import ZigLean.Sep.Fsym.AutoWP

/-!
# Every thread is on the SC order

A `seq_cst` op behaves as in an interleaving only for a thread on the SC order (`Mem.scOff`, premise
ORD-07; `ZigLean/Sep/Sync/WordSc.lean`). A thread's own code runs by thread triples, which say
nothing about it: the step relation (`FStepIn.scOthers`) covers the other threads only. The facts
are in the step's run. `Mem.AllOnSc m` says that every thread is on the order and that nothing in `m`
can make a plain step leave it: no futex word was compared (`Mem.compared`), no thread off the order
freed an address (`Mem.dirtyFree`). So a load, a store, an allocation, a free, a field pointer and a
pure step keep it, and so do a spawn, a join and the preparation of an atomic op.

These are facts of a completed run (`(x.run m).run = some (.ok (a, m'))`), registered as run facts
(`@[fsym_run]`): the walk of a protocol adds them at each step. There is no fact for a step that
leaves the order: a futex op, a clock read, a host or device call, a cancelation request, or an atomic
read that takes another thread's message with a weaker order. A protocol whose invariant holds
`Mem.AllOnSc` has no rule for these steps.
-/

namespace Zig

open Conc Proto

/-- **Every thread is on the SC order**, and nothing in the memory makes a plain step leave it
(module doc). -/
structure Mem.AllOnSc (m : Mem) : Prop where
  /-- No thread is off the order. -/
  off : m.scOff = #[]
  /-- No thread compared a futex word. -/
  cmp : m.compared = #[]
  /-- No thread off the order freed an address. -/
  free : m.dirtyFree = #[]

namespace Mem.AllOnSc

variable {m m' : Mem}

theorem onSc (h : m.AllOnSc) (t : ThreadId) : m.onSc t = true := by simp [Mem.onSc, h.off]

theorem of_eq (h : m.AllOnSc) (h1 : m'.scOff = m.scOff) (h2 : m'.compared = m.compared)
    (h3 : m'.dirtyFree = m.dirtyFree) : m'.AllOnSc :=
  ⟨h1.trans h.off, h2.trans h.cmp, h3.trans h.free⟩

/-- At the start of a program every thread is on the order. -/
theorem start (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    (Mem.ofGlobals σ gs).AllOnSc := by
  suffices h : ∀ m : Mem, m.AllOnSc →
      (gs.foldl (fun m (bs, a, k) => m.addGlobal bs a k) m).AllOnSc from h _ ⟨rfl, rfl, rfl⟩
  induction gs with
  | nil => exact fun _ h => h
  | cons g gs ih => exact fun m h => ih _ (h.of_eq rfl rfl rfl)

/-- No write is to a compared futex word. -/
theorem writesCompared (h : m.AllOnSc) (b : BlockId) (o n : Nat) (k : AccessKind) :
    m.writesCompared b o n k = false := by simp [Mem.writesCompared, h.cmp]

theorem recordAt (h : m.AllOnSc) (b : BlockId) (o n : Nat) (k : AccessKind) :
    (m.recordAt b o n k).AllOnSc :=
  h.of_eq (by simp [Mem.recordAt, Mem.scOffIf, h.writesCompared]) rfl rfl

theorem readAt (h : m.AllOnSc) (blk : Block) (b : BlockId) (o n : Nat) (k : AccessKind) :
    (m.readAt blk b o n k).AllOnSc := by
  unfold Mem.readAt; split
  · exact h
  · exact h.recordAt ..

end Mem.AllOnSc

/-! ## The plain steps -/

section

variable {m m' : Mem}

@[fsym_run] theorem loadBytes_allOnSc {p : Ptr} {n a : Nat} {k : AccessKind} {bs : Array Byte}
    (h : ((loadBytes p n a k).run m).run = some (.ok (bs, m'))) (hm : m.AllOnSc) : m'.AllOnSc := by
  obtain ⟨b, blk, o, -, -, -, rfl⟩ := loadBytes_ok h
  exact hm.readAt ..

@[fsym_run] theorem load_allOnSc {T : Type} [Enc T] {p : Ptr} {a : Nat} {v : T}
    (h : ((load T a p).run m).run = some (.ok (v, m'))) (hm : m.AllOnSc) : m'.AllOnSc := by
  obtain ⟨b, blk, o, -, -, -, rfl⟩ := load_ok h
  exact hm.readAt ..

@[fsym_run] theorem storeBytes_allOnSc {p : Ptr} {a : Nat} {bs : Array Byte} {k : AccessKind} {x : Unit}
    (h : ((storeBytes p a bs k).run m).run = some (.ok (x, m'))) (hm : m.AllOnSc) : m'.AllOnSc := by
  obtain ⟨b, blk, o, -, -, -, rfl⟩ := storeBytes_ok h
  exact (hm.recordAt ..).of_eq rfl rfl rfl

@[fsym_run] theorem store_allOnSc {T : Type} [Enc T] {p : Ptr} {a : Nat} {v : T} {x : Unit}
    (h : ((store a p v).run m).run = some (.ok (x, m'))) (hm : m.AllOnSc) : m'.AllOnSc :=
  storeBytes_allOnSc h hm

@[fsym_run] theorem storeUndef_allOnSc {T : Type} [Enc T] {p : Ptr} {a : Nat} {x : Unit}
    (h : ((storeUndef T a p).run m).run = some (.ok (x, m'))) (hm : m.AllOnSc) : m'.AllOnSc :=
  storeBytes_allOnSc h hm

/-- An allocation reuses no address that a thread off the order freed. -/
@[fsym_run] theorem alloc_allOnSc {k : BlockKind} {size align : Nat} {q : Ptr}
    (h : ((alloc k size align).run m).run = some (.ok (q, m'))) (hm : m.AllOnSc) : m'.AllOnSc := by
  obtain ⟨-, rfl⟩ := alloc_ok h
  exact hm.of_eq (by simp [Mem.afterAlloc, Mem.scOffIf, Mem.reusesDirty, hm.free]) rfl rfl

@[fsym_run] theorem allocStack_allOnSc {size align : Nat} {q : Ptr}
    (h : ((allocStack size align).run m).run = some (.ok (q, m'))) (hm : m.AllOnSc) : m'.AllOnSc :=
  alloc_allOnSc h hm

/-- A free by a thread on the order records no address. -/
@[fsym_run] theorem free_allOnSc {p : Ptr} {x : Unit}
    (h : ((free p).run m).run = some (.ok (x, m'))) (hm : m.AllOnSc) : m'.AllOnSc := by
  obtain ⟨b, blk, -, -, rfl⟩ := free_ok h
  exact hm.of_eq rfl rfl (by simp [Mem.freedRange, hm.onSc])

@[fsym_run] theorem ptrProject_allOnSc {p q : Ptr} {f : Ptr → Ptr}
    (h : ((ptrProject p f).run m).run = some (.ok (q, m'))) (hm : m.AllOnSc) : m'.AllOnSc :=
  (ptrProject_runFacts h).2 ▸ hm

@[fsym_run] theorem lift_allOnSc {α : Type} {x : Result α} {a : α}
    (h : ((StateT.lift x : MemM α).run m).run = some (.ok (a, m'))) (hm : m.AllOnSc) : m'.AllOnSc :=
  (MemM.lift_ok h).2 ▸ hm

/-- Two steps in a row. -/
theorem bind_allOnSc {α β : Type} {x : MemM α} {f : α → MemM β}
    (hx : ∀ {m a m'}, (x.run m).run = some (.ok (a, m')) → m.AllOnSc → m'.AllOnSc)
    (hf : ∀ {a m b m'}, ((f a).run m).run = some (.ok (b, m')) → m.AllOnSc → m'.AllOnSc) {b : β}
    (h : ((x >>= f).run m).run = some (.ok (b, m'))) (hm : m.AllOnSc) : m'.AllOnSc := by
  obtain ⟨a, m₁, h1, h2⟩ := MemM.bind_ok h
  exact hf h2 (hx h1 hm)

/-! ## Threads -/

/-- The child of a thread on the order is on it. -/
theorem fork_allOnSc {t c : ThreadId}
    (h : (Thread.fork.run { m with current := t }).run = some (.ok (c, m'))) (hm : m.AllOnSc) :
    m'.AllOnSc := by
  obtain ⟨-, rfl⟩ := fork_eq h
  exact hm.of_eq (by simp [hm.onSc]) rfl rfl

/-- A join of a thread on the order. -/
theorem join_allOnSc {t u : ThreadId}
    (h : ((Thread.join u).run { m with current := t }).run = some (.ok ((), m'))) (hm : m.AllOnSc) :
    m'.AllOnSc := by
  obtain ⟨-, -, -, rfl⟩ := join_eq h
  have hu : ({ m with current := t } : Mem).onSc u = true := hm.onSc u
  exact hm.of_eq (by simp only [hu]; rfl) rfl rfl

end

/-! ## Atomic ops: what they compared and freed

An atomic op at any order keeps the record of compared futex words and of freed addresses. Whether
its thread stays on the order is the op's own fact (`Word.Ok.scLoad_native`, …). -/

namespace Conc.Word

variable {n c align : Nat} {p : Ptr} {m m' : Mem}

/-- The two records beside `Mem.scOff` stay. -/
abbrev KeepsSc (m m' : Mem) : Prop := m'.compared = m.compared ∧ m'.dirtyFree = m.dirtyFree

theorem prep_keepsSc {m₁ : Mem} {b o len li : Nat} {k : AccessKind}
    (h : ((locIdx b o len).run (m.recordAt b o len k)).run = some (.ok (li, m₁))) : KeepsSc m m₁ := by
  obtain ⟨a, s, next, rfl⟩ := locIdx_updates h
  exact ⟨rfl, rfl⟩

theorem loadM_keepsSc {m : Mem} {li : Nat} {ord : AtomicOrder} {msg : Msg} :
    KeepsSc m (loadM m li ord msg) := by
  unfold loadM; split <;> exact ⟨rfl, rfl⟩

theorem insertM_keepsSc {m : Mem} {li pos : Nat} {msg : Msg} : KeepsSc m (insertM m li pos msg) := by
  unfold insertM; dsimp only; split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem storeM_keepsSc {m : Mem} {li pos : Nat} {ord : AtomicOrder} {v : BitVec n} :
    KeepsSc m (storeM m li pos ord v) := insertM_keepsSc

theorem rmwM_keepsSc {m : Mem} {li pos : Nat} {ord : AtomicOrder} {rd : Msg} {new : BitVec n} :
    KeepsSc m (rmwM m li pos ord rd new) := by
  unfold rmwM
  obtain ⟨h1, h2⟩ := insertM_keepsSc (li := li) (pos := pos + 1)
    (m := if ord.isAcq then acqM (m.leaveSc (m.weakRead ord rd)) rd.relClock
      else m.leaveSc (m.weakRead ord rd))
    (msg := rmwMsg (if ord.isAcq then acqM (m.leaveSc (m.weakRead ord rd)) rd.relClock
      else m.leaveSc (m.weakRead ord rd)) ord rd new)
  refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> split <;> rfl

theorem KeepsSc.trans {m₁ m₂ m₃ : Mem} (h : KeepsSc m₁ m₂) (h' : KeepsSc m₂ m₃) : KeepsSc m₁ m₃ :=
  ⟨h'.1.trans h.1, h'.2.trans h.2⟩

theorem atomicLoad_keepsSc {ord : AtomicOrder} {v : BitVec n}
    (h : ((atomicLoadAt c ord align p).run m).run = some (.ok (v, m'))) : KeepsSc m m' := by
  obtain ⟨_, _, _, _, _, _, -, -, hp, -, -, rfl⟩ := atomicLoadAt_ok h
  exact (prep_keepsSc hp).trans loadM_keepsSc

theorem atomicStore_keepsSc {ord : AtomicOrder} {v : BitVec n} {x : Unit}
    (h : ((atomicStoreAt c ord align p v).run m).run = some (.ok (x, m'))) : KeepsSc m m' := by
  obtain ⟨_, _, _, _, _, _, -, -, hp, -, rfl⟩ := atomicStoreAt_ok h
  exact (prep_keepsSc hp).trans storeM_keepsSc

theorem atomicRmw_keepsSc {op : RmwOp} {signed : Bool} {ord : AtomicOrder} {v old : BitVec n}
    (h : ((atomicRmwAt c op signed ord align p v).run m).run = some (.ok (old, m'))) :
    KeepsSc m m' := by
  obtain ⟨_, _, _, _, _, _, -, -, hp, -, -, rfl⟩ := atomicRmwAt_ok h
  exact (prep_keepsSc hp).trans rmwM_keepsSc

theorem cmpxchg_keepsSc {succ fail : AtomicOrder} {exp new : BitVec n} {r : Option (BitVec n)}
    (h : ((cmpxchgAt c succ fail align p exp new).run m).run = some (.ok (r, m'))) :
    KeepsSc m m' := by
  obtain ⟨_, _, _, _, m₁, _, _, -, -, hp, -, -, ⟨-, -, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := cmpxchgAt_ok h
  · exact (prep_keepsSc hp).trans (KeepsSc.trans (m₂ := m₁.recordAt ..) ⟨rfl, rfl⟩ rmwM_keepsSc)
  · exact (prep_keepsSc hp).trans loadM_keepsSc

theorem cmpxchgWeak_keepsSc {succ fail : AtomicOrder} {exp new : BitVec n} {r : Option (BitVec n)}
    (h : ((cmpxchgWeakAt c succ fail align p exp new).run m).run = some (.ok (r, m'))) :
    KeepsSc m m' := by
  obtain ⟨_, _, _, _, m₁, _, _, _, -, -, hp, -, -, ⟨-, -, -, -, rfl⟩ | ⟨-, -, rfl⟩⟩ :=
    cmpxchgWeakAt_ok h
  · exact (prep_keepsSc hp).trans (KeepsSc.trans (m₂ := m₁.recordAt ..) ⟨rfl, rfl⟩ rmwM_keepsSc)
  · exact (prep_keepsSc hp).trans loadM_keepsSc

end Conc.Word
end Zig
