import ZigLean.Sep.Fsym.Auto
import ZigLean.Sep.Thread.ThreadOwned

/-!
# The `WP` rules of `fsym` (a thread's run in a protocol, `Proto.WP`)

`fsym` walks a goal `P.WP t x Q G m n` with its `WP` backend (`Auto.lean`, §The `WP` backend;
`docs/proof-automation.md` §WP). Its step rules are `@[fsym]` theorems whose conclusion is a
`WP` of one command; this module registers the library's.

**One form for memory steps.** The walk sees a concurrent body in normal form: a memory step of
generated code (`(callMC x).run s`, `(liftM x).run s`, `(callRC x).run s`, `liftR`) is
`ConcM.liftMem x >>= fun a => pure (a, s)` (`fsym_norm`, `CNorm.run_*`), and a sequence of
steps under one `callMC` is one `ConcM.liftMem` per step (`liftMem_bind`). So every rule for a
memory step, of the library or of a protocol (`fsym [r]`), is stated on `ConcM.liftMem x` with a
post over the step's value `a`; a rule stated on the step form (`WP.liftM_fowned`,
`WP.callMC_ptrProject`, …: hand proofs) never applies. Stops (atomics, `sync`, `spawn`, `join`)
keep their step form (`WP.spawnC`, the lock rules `wp_casOn`, …): their definitions are not
unfolded in a `WP` walk.

- **`MemM` segments** of a thread that owns its part (`FOwned`): `WP.liftMem_fowned` (a
  partial thread triple, for a protocol with `Proto.Partial`) and `WP.liftMem_fownedT` (a total
  one, for every protocol; `WP.allocStack_fowned` for a stack local, which may find the stack
  full). The segment's triple is walked by the thread backend, its post inferred.
- **Steps without a stop**: `WP.liftMem_liftR` (a pure function's result, of a program's own
  function by the caller's lemma of its run, `fsym [square_run]`; the checked `+`/`-`/`*`
  that do not overflow by `WP.liftMem_add`/`_sub`/`_mul`, their values as facts),
  `WP.liftMem_checkIndex` (a bounds check of an index in range), `WP.liftMem_pure` (a
  step whose run a protocol lemma gives: a field pointer of a shared object, `fsym
  [WP.liftMem_pure h]`).
- **Stops**: `spawn` and `join` (`WP.spawnC`, `WP.joinC`), the stop before an operation on shared
  state (`WP.yield`, `WP.yieldC`), the spin hint (`WP.spinLoopHint`,
  `WP.spinLoopHintC`, `ZigLean/Conc/Progress.lean`): the thread's ghost value at the stop is fixed
  by the invariant in the context. A detach (`WP.detachC`, `ZigLean/Conc/Detach.lean`) is no
  stop; the handle's record comes from the context's facts.
- A `dispatch` arm `discard x` is `(fun _ => ()) <$> x` (`discard_concM`, `fsym_norm`).

A protocol's own rules (a lock's code, `LockRules.lean`; a contract such as
`MutexImpl.lock_wp`) are passed as `fsym [r, …]` with their protocol arguments.
-/

namespace Zig
namespace Conc
namespace Proto

open Zig

variable {Tgt γ σ α : Type} {P : Proto Tgt γ} {t : ThreadId} {G : ThreadId → γ} {m : Mem}
  {n : Nat} {own : ThreadId → Res} {rO : Res}

/-- A concurrent step whose value is discarded (`discard x`: a generated `dispatch` arm) is its
map to `()` (`WP.map`), so the walk goes into `x`. -/
@[fsym_norm] theorem discard_concM (x : ConcM Tgt α) :
    (discard x : ConcM Tgt Unit) = (fun _ => ()) <$> x := rfl

/-- `WP.liftMem_fowned` with a total thread triple: for every protocol (also one that counts
turns, where `Proto.Partial` fails). -/
theorem WP.liftMem_fownedT {x : MemM α} {Pa : FAssn} {Qa : α → FAssn}
    {Q : α → (ThreadId → γ) → Mem → Nat → Prop} (ht : FTTotalTriple Pa x Qa) (ho : FOwned own rO m)
    (hc : m.current = t) (htl : t < m.threads.size) (hp : Pa (own t))
    (h : ∀ a m' r' hF, (x.run m).run = some (.ok (a, m')) → FOwned (upd own t r') rO m' → Qa a r' →
      m'.current = t → m'.threads = m.threads → m'.waiters = m.waiters →
      m'.woken = m.woken → m'.groups = m.groups → m'.clocks.size = m.clocks.size →
      FStepIn (rO.heap.erase ∪ hF) m m' → Q a G m' n) :
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m n :=
  WP.liftMem_fowned ht.1 ho hc htl hp h (.inr ht.2)

/-- `WP.liftMem_fowned` for a stack local, for every protocol. In the plain mode `allocStack` has a
partial triple only, since the stack may be full (STK-01); it always ends. -/
theorem WP.allocStack_fowned {size align : Nat} {Pa : FAssn} {Qa : Ptr → FAssn}
    {Q : Ptr → (ThreadId → γ) → Mem → Nat → Prop} (ht : FTTriple Pa (allocStack size align) Qa)
    (ho : FOwned own rO m) (hc : m.current = t) (htl : t < m.threads.size) (hp : Pa (own t))
    (h : ∀ a m' r' hF, ((allocStack size align).run m).run = some (.ok (a, m')) →
      FOwned (upd own t r') rO m' → Qa a r' →
      m'.current = t → m'.threads = m.threads → m'.waiters = m.waiters →
      m'.woken = m.woken → m'.groups = m.groups → m'.clocks.size = m.clocks.size →
      FStepIn (rO.heap.erase ∪ hF) m m' → Q a G m' n) :
    P.WP t (ConcM.liftMem (allocStack size align) : ConcM Tgt Ptr) Q G m n :=
  WP.liftMem_fownedN ht ho hc htl hp (fun a m' r' hF hr ho' hq hs =>
    h a m' r' hF hr ho' hq (hs.current.trans hc) hs.threads hs.waiters hs.woken hs.groups hs.size hs)
    fun hn => by
      cases hroom : m.allocOk .stack size align
      · rw [allocStack, alloc_run_noRoom m hroom] at hn; cases hn
      · rw [allocStack, alloc_run_eq m hroom] at hn; cases hn

/-- A `MemM` step whose run the protocol knows (`hx`, a lemma of the protocol's memory: a field
pointer of a shared object, a read of a constant): no stop, its value. -/
theorem WP.liftMem_pure {x : MemM α} {v : α} {m' : Mem}
    {Q : α → (ThreadId → γ) → Mem → Nat → Prop} (hx : x.run m = pure (v, m'))
    (hsz : m'.threads.size = m.threads.size) (h : Q v G m' n) :
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m n := by
  have hr : (x.run m).run = some (.ok (v, m')) := by rw [hx]; rfl
  refine WP.liftMem (fun e he => ?_) (fun a m'' he => ?_) fun hn => ?_
  · rw [hr] at he; cases he
  · rw [hr] at he; cases he; exact ⟨hsz, h⟩
  · rw [hr] at hn; cases hn

/-- **A raw `MemM` step in partial correctness** (no `FOwned`: a step over memory that the
protocol's invariant describes directly): no stop. Its errors are ones at which the native
program stops (`hn`, audit soundness-2026-10-14 S4), so `Proto.ErrOk` holds (`ErrOk.of_run`).
The walk proves `hn` from the step's error outcome with the library's outcome facts
(`@[fsym_run]`: `store_native`, `load_native_of_decode`, …, their premises side goals that the
invariant's facts meet, `wpRunFacts`); a step without such a fact, or whose fact's premises fail,
is not walked by this rule. -/
theorem WP.liftMem_native {x : MemM α} {Q : α → (ThreadId → γ) → Mem → Nat → Prop}
    (hs : P.strict = false) (hn : ∀ e, (x.run m).run = some (.error e) → e.nativeStops)
    (h : ∀ a m', (x.run m).run = some (.ok (a, m')) →
      m'.threads.size = m.threads.size ∧ Q a G m' n) :
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m n :=
  WP.liftMem (ErrOk.of_run hs hn) h fun _ => .inl hs

/-- **A pure step** (`callRC x`, `liftM x` of a `Result`, in normal form): no stop, its value.
It throws only errors the protocol allows (`herr`, `Proto.ErrOk`). -/
theorem WP.liftMem_liftR {x : Result α} {Q : α → (ThreadId → γ) → Mem → Nat → Prop}
    (herr : ∀ e, x.run = some (.error e) → P.ErrOk e)
    (h : ∀ a, x.run = some (.ok a) → Q a G m n)
    (hnone : x.run = none → P.Partial := by
      intro
      first
        | exact .inl rfl
        | exact .inr rfl
        | assumption) :
    P.WP t (ConcM.liftMem (StateT.lift x : MemM α) : ConcM Tgt α) Q G m n := by
  refine WP.liftMem (fun e he => herr e ?_) (fun a m' he => ?_) fun hn => hnone ?_
  · simp only [StateT.run, StateT.lift, ExceptT.run_bind] at he
    match hr : x.run, he with
    | none, he => simp at he
    | some (.error _), he => simpa using he
    | some (.ok _), he => simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at he
  · obtain ⟨hx, rfl⟩ := MemM.lift_ok he
    exact ⟨rfl, h a hx⟩
  · simp only [StateT.run, StateT.lift, ExceptT.run_bind] at hn
    match hr : x.run, hn with
    | none, _ => rfl
    | some (.error _), hn => simp at hn
    | some (.ok _), hn => simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at hn

/-- **A checked unsigned `+` that does not overflow** (as `add_step` of a thread's walk): its
value as a fact. -/
theorem WP.liftMem_add {w : Nat} {a b : BitVec w} {safe : Bool}
    {Q : BitVec w → (ThreadId → γ) → Mem → Nat → Prop}
    (hlt : a.toNat + b.toNat < 2 ^ w) (h : ∀ r : BitVec w, r.toNat = a.toNat + b.toNat → Q r G m n) :
    P.WP t (ConcM.liftMem (StateT.lift (Zig.add false a b safe) : MemM (BitVec w)) : ConcM Tgt (BitVec w))
      Q G m n :=
  WP.liftMem_pure (by rw [Auto.add_ok hlt]; rfl) rfl (h _ (BitVec.toNat_add_of_lt hlt))

/-- **A checked unsigned `-` that does not overflow** (as `sub_step`). -/
theorem WP.liftMem_sub {w : Nat} {a b : BitVec w} {safe : Bool}
    {Q : BitVec w → (ThreadId → γ) → Mem → Nat → Prop}
    (hle : b.toNat ≤ a.toNat) (h : ∀ r : BitVec w, r.toNat + b.toNat = a.toNat → Q r G m n) :
    P.WP t (ConcM.liftMem (StateT.lift (Zig.sub false a b safe) : MemM (BitVec w)) : ConcM Tgt (BitVec w))
      Q G m n :=
  WP.liftMem_pure (by rw [Auto.sub_ok hle]; rfl) rfl (h _ (Auto.sub_val hle))

/-- **A checked unsigned `*` that does not overflow** (as `WP.liftMem_add`): its value as a
fact. -/
theorem WP.liftMem_mul {w : Nat} {a b : BitVec w} {safe : Bool}
    {Q : BitVec w → (ThreadId → γ) → Mem → Nat → Prop}
    (hlt : a.toNat * b.toNat < 2 ^ w)
    (h : ∀ r : BitVec w, r.toNat = a.toNat * b.toNat → Q r G m n) :
    P.WP t (ConcM.liftMem (StateT.lift (Zig.mul false a b safe) : MemM (BitVec w)) :
      ConcM Tgt (BitVec w)) Q G m n :=
  WP.liftMem_pure (by rw [Auto.mul_ok hlt]; rfl) rfl
    (h _ (by rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hlt]))

/-- **The item bounds check** (`checkIndex`, `slice_elem_ptr`/`ptr_elem_ptr`) of an index below
the length (as `checkIndex_of` of a thread's walk): no stop, no error, the memory as it is. -/
theorem WP.liftMem_checkIndex {w : Nat} {len i : BitVec w}
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop} (hlt : i.toNat < len.toNat) (h : Q () G m n) :
    P.WP t (ConcM.liftMem (checkIndex len i) : ConcM Tgt Unit) Q G m n :=
  WP.liftMem_pure (by rw [checkIndex_of_lt hlt]; rfl) rfl h

/-- **A pointer that is not `undefined` is observed** (a null test): no stop, no error, the memory as it
is. Not registered: a proof passes it, `fsym [WP.liftMem_ptrObserve]`. -/
theorem WP.liftMem_ptrObserve {p : Ptr} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hu : p.isUndef = false) (h : Q () G m n) :
    P.WP t (ConcM.liftMem (StateT.lift (ptrObserve p)) : ConcM Tgt Unit) Q G m n :=
  WP.liftMem_pure (by simp [ptrObserve, hu]) rfl h

/-! ## The facts of a step's run (`@[fsym_run]`)

A segment's rule gives the continuation the step's run (`(x.run m).run = some (.ok (a, m'))`);
the walk adds its lightweight field facts (`wpRunFacts`): the protocol fields the step keeps,
and an allocation's pointer and block-count growth. These facts do not expose the whole memory
after an allocation or store. A pure Result step similarly exposes its actual value or error. -/

/-- The actual outcome of integer division, for every width and signedness. Zero-width words
retain the zero-divisor error, and signed overflow uses the runtime's existing predicate. -/
@[fsym_run] theorem divTrunc_runFacts {w : Nat} {s : Bool} {a b : BitVec w}
    {r : Except Error (BitVec w)} (h : (Zig.divTrunc s a b).run = some r) :
    match (generalizing := false) r with
    | .error e => e = .illegal ∧ (b = 0 ∨ s = true ∧ a.sdivOverflow b = true)
    | .ok v => b ≠ 0 ∧ (s = true → a.sdivOverflow b = false) ∧
        v = (if s then a.sdiv b else a.udiv b) := by
  by_cases hb : b = 0
  · rw [Zig.divTrunc, if_pos hb] at h
    simp [throw, throwThe, MonadExceptOf.throw, ExceptT.mk, ExceptT.run] at h
    cases h
    exact ⟨rfl, .inl hb⟩
  · rw [Zig.divTrunc, if_neg hb] at h
    cases s with
    | false =>
      simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at h
      cases h
      exact ⟨hb, by simp, rfl⟩
    | true =>
      by_cases ho : a.sdivOverflow b = true
      · simp [ho, throw, throwThe, MonadExceptOf.throw, ExceptT.mk,
          ExceptT.run] at h
        cases h
        exact ⟨rfl, .inr ⟨rfl, ho⟩⟩
      · have ho' : a.sdivOverflow b = false := Bool.eq_false_iff.mpr ho
        simp [ho', pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at h
        cases h
        exact ⟨hb, fun _ => ho', rfl⟩

/-- A store keeps the block count and protocol fields, including the number of thread clocks. -/
@[fsym_run] theorem store_runFacts {T : Type} [Enc T] {m m' : Mem} {p : Ptr} {a : Nat} {v : T} {x : Unit}
    (h : ((store a p v).run m).run = some (.ok (x, m'))) :
    m'.atomics = m.atomics ∧ m'.waiters = m.waiters ∧ m'.current = m.current ∧
      m'.threads = m.threads ∧ m'.woken = m.woken ∧ m'.groups = m.groups ∧
      m'.clocks.size = m.clocks.size ∧ m'.blocks.size = m.blocks.size := by
  obtain ⟨b, blk, o, -, -, rfl⟩ := store_ok h
  simp [Mem.write, Mem.recordAt]

/-- An allocation returns the old block count and grows it by one, keeping the protocol fields. -/
@[fsym_run] theorem alloc_runFacts {m m' : Mem} {kind : BlockKind} {size align : Nat} {q : Ptr}
    (h : ((alloc kind size align).run m).run = some (.ok (q, m'))) :
    q = ⟨some m.blocks.size, 0⟩ ∧ m'.blocks.size = m.blocks.size + 1 ∧
      m'.atomics = m.atomics ∧ m'.waiters = m.waiters ∧ m'.current = m.current ∧
      m'.threads = m.threads ∧ m'.woken = m.woken ∧ m'.groups = m.groups ∧
      m'.clocks.size = m.clocks.size := by
  obtain ⟨rfl, rfl⟩ := alloc_ok h
  simp [Mem.afterAlloc]

/-- `alloc_runFacts` of a stack local. -/
@[fsym_run] theorem allocStack_runFacts {m m' : Mem} {size align : Nat} {q : Ptr}
    (h : ((allocStack size align).run m).run = some (.ok (q, m'))) :
    q = ⟨some m.blocks.size, 0⟩ ∧ m'.blocks.size = m.blocks.size + 1 ∧
      m'.atomics = m.atomics ∧ m'.waiters = m.waiters ∧ m'.current = m.current ∧
      m'.threads = m.threads ∧ m'.woken = m.woken ∧ m'.groups = m.groups ∧
      m'.clocks.size = m.clocks.size :=
  alloc_runFacts h

/-- A load keeps the blocks. -/
@[fsym_run] theorem load_runFacts {T : Type} [Enc T] {m m' : Mem} {p : Ptr} {a : Nat} {v : T}
    (h : ((load T a p).run m).run = some (.ok (v, m'))) : m'.blocks = m.blocks := by
  obtain ⟨b, blk, o, -, -, -, rfl⟩ := load_ok h
  exact Mem.readAt_blocks

/-- A load keeps every clock below the current thread's (`Mem.ClocksLe`, at `main`'s end). -/
@[fsym_run] theorem load_clocksLe {T : Type} [Enc T] {m m' : Mem} {p : Ptr} {a : Nat} {v : T}
    (h : ((load T a p).run m).run = some (.ok (v, m'))) (hc : m.ClocksLe) : m'.ClocksLe := by
  obtain ⟨b, blk, o, -, -, -, rfl⟩ := load_ok h
  exact hc.readAt _ _ _ _ _

/-- A load keeps the threads, the current thread and the atomic locations (it records a read,
`Mem.readAt`): the thread count of a raw step's rule (`WP.liftMem_native`). -/
@[fsym_run] theorem load_fields {T : Type} [Enc T] {m m' : Mem} {p : Ptr} {a : Nat} {v : T}
    (h : ((load T a p).run m).run = some (.ok (v, m'))) :
    m'.threads = m.threads ∧ m'.current = m.current ∧ m'.atomics = m.atomics := by
  obtain ⟨b, blk, o, -, -, -, rfl⟩ := load_ok h
  exact ⟨Mem.readAt_threads, Mem.readAt_current, Mem.readAt_atomics⟩

/-- What a free keeps: everything but the freed block's `live` flag. -/
@[fsym_run] theorem free_runFacts {m m' : Mem} {q : Ptr} {x : Unit}
    (h : ((free q).run m).run = some (.ok (x, m'))) :
    m'.threads = m.threads ∧ m'.current = m.current ∧ m'.footprint = m.footprint ∧
      m'.atomics = m.atomics ∧ m'.waiters = m.waiters ∧ m'.woken = m.woken ∧
      m'.groups = m.groups ∧ m'.blocks.size = m.blocks.size := by
  obtain ⟨_, _, _, _, rfl⟩ := free_ok h
  simp

/-- `free` keeps the clocks: what happened before a step still happened before the next after a
thread frees a block (e.g. a waiter's stack block, `FEvent.Synced.of_clocks`). -/
@[fsym_run] theorem free_clocks {m m' : Mem} {q : Ptr} {x : Unit}
    (h : ((free q).run m).run = some (.ok (x, m'))) : m'.clocks = m.clocks := by
  obtain ⟨_, _, _, _, rfl⟩ := free_ok h
  rfl

/-- A pure step (`StateT.lift` of a `Result`, a `debug_assert`) keeps the clocks. -/
@[fsym_run] theorem lift_clocks {α : Type} {x : Result α} {a : α} {m m' : Mem}
    (h : ((StateT.lift x : MemM α).run m).run = some (.ok (a, m'))) : m'.clocks = m.clocks := by
  rw [(MemM.lift_ok h).2]

/-- A field pointer that formed is the projection, and leaves the memory as it is. The base is not
`undefined`: a field pointer of the `undefined` pointer is that pointer. -/
@[fsym_run] theorem ptrProject_runFacts {m m' : Mem} {p q : Ptr} {f : Ptr → Ptr}
    (h : ((ptrProject p f).run m).run = some (.ok (q, m'))) (hu : p.isUndef = false) :
    q = f p ∧ m' = m := by
  obtain ⟨hq | ⟨h1, -⟩, rfl⟩ := ptrProject_ok (m := m) (p := p) (project := f) h
  · exact ⟨hq, rfl⟩
  · rw [hu] at h1; cases h1

/-- `ptrProject_runFacts` of a pointer whose block is a hypothesis. -/
@[fsym_run] theorem ptrProject_runFacts_block {m m' : Mem} {p q : Ptr} {f : Ptr → Ptr} {b : BlockId}
    (h : ((ptrProject p f).run m).run = some (.ok (q, m'))) (hb : p.block = some b) :
    q = f p ∧ m' = m :=
  ptrProject_runFacts h (Ptr.isUndef_of_block hb)

/-- A pointer that formed leaves the memory as it is, whatever its base. -/
@[fsym_run] theorem ptrProject_mem {m m' : Mem} {p q : Ptr} {f : Ptr → Ptr}
    (h : ((ptrProject p f).run m).run = some (.ok (q, m'))) : m' = m :=
  (ptrProject_ok (m := m) (p := p) (project := f) h).2

/-- `WP.spawnC_charged` with the new thread's ghost value chosen after the fork: the fork's result is
a function of the memory, so a ghost value per result is one ghost value for the step (a start
value exists for the case of no result). A protocol whose start values carry what the parent
splits off at the fork (`Proto.init` with a part) states the split per fork result. -/
theorem WP.spawnC_after_charged [P.ErrnoStable] {tgt : Tgt} {s : σ}
    {Q : Except ErrName ThreadId × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧
      P.Charged t (.spawn tgt) m.threads.size G g ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      (∃ g₀, P.init tgt g₀) ∧ ∀ child m',
        (Thread.fork.run { m₁ with current := t }).run = some (.ok (child, m')) →
        ∃ g₀, P.init tgt g₀ ∧ Q (.ok child, s) (upd G₁ child g₀) m' k)
    (hsf : P.spawnFails = false := by rfl) :
    P.WP t ((Zig.spawnC tgt : CM Tgt σ (Except ErrName ThreadId)).run s) Q G m n := by
  refine WP.spawnC_charged (fun k hk => ?_) hsf
  obtain ⟨g, hi, hch, hc⟩ := h k hk
  refine ⟨g, hi, hch, fun G₁ m₁ hg hi₁ => ?_⟩
  obtain ⟨⟨g₁, hg₁⟩, hk'⟩ := hc G₁ m₁ hg hi₁
  match hf : (Thread.fork.run { m₁ with current := t }).run with
  | some (.ok (child, m')) =>
    obtain ⟨g₀, hg₀, hq⟩ := hk' child m' hf
    exact ⟨g₀, hg₀, fun c m'' hf' => by cases hf'; exact hq⟩
  | some (.error _) => exact ⟨g₁, hg₁, fun _ _ hf' => by cases hf'⟩
  | none => exact ⟨g₁, hg₁, fun _ _ hf' => by cases hf'⟩

/-- `WP.spawnC_after_charged` without a turn cost. -/
theorem WP.spawnC_after [P.ErrnoStable] {tgt : Tgt} {s : σ}
    {Q : Except ErrName ThreadId × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      (∃ g₀, P.init tgt g₀) ∧ ∀ child m',
        (Thread.fork.run { m₁ with current := t }).run = some (.ok (child, m')) →
        ∃ g₀, P.init tgt g₀ ∧ Q (.ok child, s) (upd G₁ child g₀) m' k)
    (hsf : P.spawnFails = false := by rfl)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((Zig.spawnC tgt : CM Tgt σ (Except ErrName ThreadId)).run s) Q G m n :=
  WP.spawnC_after_charged (Charged.free hcost h) hsf

/-! ## The errors of a raw step (`WP.liftMem_native`)

The library's facts of a step's error outcome, `∀ e, (x.run m).run = some (.error e) →
e.nativeStops`, as run lemmas: on the error outcome that the error premise of
`WP.liftMem_native` (or of a stop's `Step`, `WP.futexWaitC`) introduces, their premises are side
goals (`wpRunFacts`), which the invariant's facts in the context meet. A step with no fact here
keeps its error premise open: `fsym` never assumes a step stops the native program. -/

/-- `alloc_native` of a stack local. -/
theorem allocStack_native {size align : Nat} {m : Mem} :
    ∀ e, ((allocStack size align).run m).run = some (.error e) → e.nativeStops :=
  alloc_native

/-- A field pointer out of its block's bounds throws `.illegal`. -/
theorem ptrProject_native {p : Ptr} {f : Ptr → Ptr} {m : Mem} :
    ∀ e, ((ptrProject p f).run m).run = some (.error e) → e.nativeStops := by
  intro e he
  rcases ptrProject_cases p f m with ⟨q, _, h⟩ | h <;> rw [h] at he <;> cases he
  rfl

/-- A cancelation point's check of a pending request: no error, no state change. -/
theorem _root_.Zig.Thread.cancelPending_run (m : Mem) : (Thread.cancelPending.run m).run =
    some (.ok (m.current != 0 && m.cancels.contains m.current, m)) := rfl

/-- The delivery of the current thread's cancelation request: no error. -/
theorem _root_.Zig.Thread.takeCancel_run (m : Mem) : (Thread.takeCancel.run m).run =
    some (.ok ((), { m with scOff := m.scOffIf true, cancels := m.cancels.erase m.current })) := rfl

theorem _root_.Zig.Thread.cancelPending_native {m : Mem} :
    ∀ e, (Thread.cancelPending.run m).run = some (.error e) → e.nativeStops := by
  intro e h; rw [Thread.cancelPending_run] at h; cases h

theorem _root_.Zig.Thread.cancelPending_ok {m m' : Mem} {b : Bool}
    (h : (Thread.cancelPending.run m).run = some (.ok (b, m'))) :
    b = (m.current != 0 && m.cancels.contains m.current) ∧ m' = m := by
  rw [Thread.cancelPending_run] at h; cases h; exact ⟨rfl, rfl⟩

theorem _root_.Zig.Thread.takeCancel_native {m : Mem} :
    ∀ e, (Thread.takeCancel.run m).run = some (.error e) → e.nativeStops := by
  intro e h; rw [Thread.takeCancel_run] at h; cases h

theorem _root_.Zig.Thread.takeCancel_ok {m m' : Mem} {x : Unit}
    (h : (Thread.takeCancel.run m).run = some (.ok (x, m'))) :
    m' = { m with scOff := m.scOffIf true, cancels := m.cancels.erase m.current } := by
  rw [Thread.takeCancel_run] at h; cases h; rfl

attribute [fsym_run] Thread.cancelPending_native Thread.cancelPending_ok Thread.takeCancel_native
  Thread.takeCancel_ok

attribute [fsym_run] alloc_native allocStack_native store_native storeUndef_native
  storeBytes_native loadBytes_native load_native_of_decode free_native ptrProject_native
  atomicStoreAt_native_single atomicLoadAt_native_single futexWait_native_of_curBytes
  MemM.native_get MemM.native_pure MemM.native_set MemM.native_modify

-- (the first registered: tried after every other rule for a memory step, `WP.liftMem_fowned`
-- first, so a step over the thread's own part takes the thread triple)
attribute [fsym] WP.liftMem_native

-- (after the general pure step: tried first, they leave facts instead of a run's equation)
attribute [fsym] WP.liftMem_liftR
attribute [fsym] WP.liftMem_add WP.liftMem_sub WP.liftMem_mul WP.liftMem_checkIndex

-- the total forms first: the rules are tried last-registered first, so a partial protocol
-- takes the partial triple (no termination needed) and a turn-counting one the total triple
attribute [fsym] WP.allocStack_fowned
attribute [fsym] WP.liftMem_fownedT
attribute [fsym] WP.liftMem_fowned
-- the stops, likewise in two forms: a protocol without a turn cost takes the form without a charge,
-- and one that counts turns the general one, whose charge (`Proto.Charged`) is a side goal
attribute [fsym] WP.spawnC_after_charged WP.joinC_charged WP.yield_charged WP.yieldC_charged
attribute [fsym] WP.atomicLoadC_charged WP.atomicLoadAsC_charged WP.atomicStoreC_charged
  WP.atomicStoreAsC_charged
-- the spawn with the new thread's start value per fork result (`WP.spawnC_after`): a start value
-- that the parent's split at the fork determines comes from the facts of that fork
attribute [fsym] WP.spawnC_after WP.joinC WP.yield WP.yieldC
-- the atomic loads and stores of every width, order and value type: the oracle's pick is a stop at
-- the thread's ghost value, then the op is a raw memory step (after the caller's protocol rules)
attribute [fsym] WP.atomicLoadC WP.atomicLoadAsC WP.atomicStoreC WP.atomicStoreAsC

end Proto
end Conc
end Zig
