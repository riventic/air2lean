import ZigLean.Conc.Logic
import ZigLean.Mem.Lemmas

/-!
# Rules for generated concurrent code

The `WP` rules of `ZigLean/Conc/Logic.lean` for the steps that `Emit.lean` writes in a
concurrent function (`Zig.CM`): a call in `MemM` (`liftM`, `callMC`, `callRC`, `callRC_ok`), a
call of a concurrent function (`callC`), the sync ops (`pickC`, `spawnC`, `joinC`,
`futexWaitC`, `futexWakeC`), and `run'` of a body. A proof unfolds the generated code, applies
these rules one step at a time, and uses the `*_ok` lemmas for what a `MemM` step that gave a
result did: with partial correctness a step can fail (a race is `.illegal`), so the lemmas go
from a result back to the memory. In strict mode each step also needs a proof that it does not
throw: the `*_noErr` lemmas, built from `MemM.bind_err` and the others (from an error back to the
step that threw it), `noRace_of` and `join_run`.
-/

namespace Zig

/-- `std.Thread` (the model's `ThreadId`, 8 bytes): a store of it is a store of an encoding. -/
instance : LawfulEnc ThreadId where
  size_encode _ := handleBytes_size _ (by decide)
  decode_encode t := by
    show (do match ← handleOfBytes 8 (handleBytes (.thread t) 8) with
      | .thread tid => pure tid
      | _ => throw .unspecified : Result ThreadId) = pure t
    rw [handleOfBytes_handleBytes _ (by decide) (by decide)]; rfl

/-- `std.Io` (one value, 16 bytes): a store of it is a store of an encoding. -/
instance : LawfulEnc Io where
  size_encode _ := handleBytes_size .io (by decide)
  decode_encode _ := by
    show (do if (← handleOfBytes 16 (handleBytes .io 16)) = .io then pure ⟨⟩ else throw .unspecified :
      Result Io) = pure ⟨⟩
    rw [handleOfBytes_handleBytes .io (by decide) (by decide)]; rfl

/-- `std.Io.Group` (one value, 16 bytes): a store of it is a store of an encoding. -/
instance : LawfulEnc IoGroup where
  size_encode _ := handleBytes_size .ioGroup (by decide)
  decode_encode _ := by
    show (do
      if (← handleOfBytes 16 (handleBytes .ioGroup 16)) = .ioGroup then pure ⟨⟩
      else throw .unspecified : Result IoGroup) = pure ⟨⟩
    rw [handleOfBytes_handleBytes .ioGroup (by decide) (by decide)]; rfl

/-! ## The atomic operations return

A strict protocol that counts turns needs of each step that it returns (`Proto.Partial`). -/

/-- An RMW write returns in every memory. -/
theorem rmwWriteOf_run_ne_none {li pos : Nat} {ord : AtomicOrder} {rd : Msg} {bs : Array Byte} :
    ∀ m, ((rmwWriteOf li pos ord rd bs).run m).run ≠ none := by
  unfold rmwWriteOf
  refine M.bind_run_ne_none M.get_run_ne_none fun _ =>
    M.bind_run_ne_none (M.modify_run_ne_none _) fun _ => ?_
  cases ord.isAcq <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact M.bind_run_ne_none M.get_run_ne_none fun _ =>
      M.bind_run_ne_none (M.modify_run_ne_none _) fun _ => M.modify_run_ne_none _
  · exact M.bind_run_ne_none (M.modify_run_ne_none _) fun _ =>
      M.bind_run_ne_none M.get_run_ne_none fun _ =>
        M.bind_run_ne_none (M.modify_run_ne_none _) fun _ => M.modify_run_ne_none _

/-- An atomic RMW returns a value or an error, for every pointer, oracle choice and memory. -/
theorem atomicRmwAt_run_ne_none {n : Nat} (c : Nat) (op : RmwOp) (signed : Bool)
    (ord : AtomicOrder) (align : Nat) (p : Ptr) (v : BitVec n) :
    ∀ m, ((atomicRmwAt c op signed ord align p v).run m).run ≠ none := by
  unfold atomicRmwAt
  refine M.bind_run_ne_none (loadPrep_run_ne_none _ _ _ _ _) fun r => ?_
  obtain ⟨li, opts⟩ := r
  dsimp only
  split
  · exact M.bind_run_ne_none M.get_run_ne_none fun _ =>
      M.bind_run_ne_none (M.lift_run_ne_none (intOfBytes_run_ne_none _ _ _)) fun _ =>
        M.bind_run_ne_none (rmwWriteOf_run_ne_none) fun _ => M.pure_run_ne_none _
  · exact M.throw_run_ne_none _

/-- The shared CAS preparation returns in every memory. -/
theorem casReadPrep_run_ne_none (n align : Nat) (p : Ptr) :
    ∀ m, ((casReadPrep n align p).run m).run ≠ none := by
  unfold casReadPrep
  refine M.bind_run_ne_none M.get_run_ne_none fun m => ?_
  refine M.bind_run_ne_none (M.lift_run_ne_none (m.accessW_run_ne_none _ _ _)) fun r => ?_
  obtain ⟨b, _, o⟩ := r
  refine M.bind_run_ne_none (recordAccess_run_ne_none _ _ _ _) fun _ =>
    M.bind_run_ne_none (locIdx_run_ne_none _ _ _) fun _ => ?_
  exact M.bind_run_ne_none M.get_run_ne_none fun _ => M.pure_run_ne_none _

/-- The weak CAS preparation returns in every memory. -/
theorem weakCasPrep_run_ne_none {succ fail : AtomicOrder} (n align : Nat) (p : Ptr) (expected : BitVec n) :
    ∀ m, ((weakCasPrep n succ fail align p expected).run m).run ≠ none := by
  unfold weakCasPrep
  refine M.bind_run_ne_none (casReadPrep_run_ne_none _ _ _) fun r => ?_
  obtain ⟨li, readable⟩ := r
  exact M.bind_run_ne_none M.get_run_ne_none fun _ => M.pure_run_ne_none _

/-- A successful CAS's write access returns in every memory. -/
theorem casMarkWrite_run_ne_none (n align : Nat) (p : Ptr) :
    ∀ m, ((casMarkWrite n align p).run m).run ≠ none := by
  unfold casMarkWrite
  refine M.bind_run_ne_none M.get_run_ne_none fun m => ?_
  refine M.bind_run_ne_none (M.lift_run_ne_none (m.accessW_run_ne_none _ _ _)) fun r => ?_
  obtain ⟨b, _, o⟩ := r
  exact recordAccess_run_ne_none _ _ _ _

/-- A weak `cmpxchg` returns a result or an error, for every pointer, oracle choice and memory. -/
theorem cmpxchgWeakAt_run_ne_none {n : Nat} (c : Nat) (succ fail : AtomicOrder) (align : Nat)
    (p : Ptr) (expected new : BitVec n) :
    ∀ m, ((cmpxchgWeakAt c succ fail align p expected new).run m).run ≠ none := by
  unfold cmpxchgWeakAt
  refine M.bind_run_ne_none (weakCasPrep_run_ne_none _ _ _ _) fun r => ?_
  obtain ⟨li, opts⟩ := r
  dsimp only
  split
  · refine M.bind_run_ne_none M.get_run_ne_none fun _ =>
      M.bind_run_ne_none (M.lift_run_ne_none (intOfBytes_run_ne_none _ _ _)) fun _ => ?_
    split
    · exact M.bind_run_ne_none (casMarkWrite_run_ne_none _ _ _) fun _ =>
        M.bind_run_ne_none (rmwWriteOf_run_ne_none) fun _ => M.pure_run_ne_none _
    · exact M.bind_run_ne_none (readMsg_run_ne_none _ _ _) fun _ => M.pure_run_ne_none _
  · exact M.throw_run_ne_none _

/-- A strong `cmpxchg` returns a result or an error, for every pointer, oracle choice and memory. -/
theorem cmpxchgAt_run_ne_none {n : Nat} (c : Nat) (succ fail : AtomicOrder) (align : Nat)
    (p : Ptr) (expected new : BitVec n) :
    ∀ m, ((cmpxchgAt c succ fail align p expected new).run m).run ≠ none := by
  unfold cmpxchgAt casPrep
  refine M.bind_run_ne_none (M.bind_run_ne_none (casReadPrep_run_ne_none _ _ _) fun _ =>
    M.bind_run_ne_none M.get_run_ne_none fun _ => M.pure_run_ne_none _) fun r => ?_
  obtain ⟨li, opts⟩ := r
  dsimp only
  split
  · refine M.bind_run_ne_none M.get_run_ne_none fun _ =>
      M.bind_run_ne_none (M.lift_run_ne_none (intOfBytes_run_ne_none _ _ _)) fun _ => ?_
    split
    · exact M.bind_run_ne_none (casMarkWrite_run_ne_none _ _ _) fun _ =>
        M.bind_run_ne_none (rmwWriteOf_run_ne_none) fun _ => M.pure_run_ne_none _
    · exact M.bind_run_ne_none (readMsg_run_ne_none _ _ _) fun _ => M.pure_run_ne_none _
  · exact M.throw_run_ne_none _

/-- A decode returns a value or an error. -/
theorem Packed.ofBits?_run_ne_none {α : Type} {n : Nat} [Packed α n] (b : BitVec n) :
    (Packed.ofBits? (α := α) b).run ≠ none := by
  unfold Packed.ofBits?
  split
  · exact Result.pure_run_ne_none _
  · exact Result.throw_run_ne_none _

/-- An atomic RMW on an enum or a `bool` returns a value or an error. -/
theorem atomicRmwAs_run_ne_none {α : Type} {n : Nat} [Packed α n] (c : Nat) (op : RmwOp)
    (ord : AtomicOrder) (align : Nat) (p : Ptr) (v : α) :
    ∀ m, ((atomicRmwAs c op ord align p v).run m).run ≠ none :=
  M.bind_run_ne_none (atomicRmwAt_run_ne_none _ _ _ _ _ _ _) fun _ =>
    M.lift_run_ne_none (Packed.ofBits?_run_ne_none _)

/-- A strong `cmpxchg` on an enum or a `bool` returns a result or an error. -/
theorem cmpxchgAs_run_ne_none {α : Type} {n : Nat} [Packed α n] (c : Nat) (succ fail : AtomicOrder)
    (align : Nat) (p : Ptr) (expected new : α) :
    ∀ m, ((cmpxchgAs c succ fail align p expected new).run m).run ≠ none := by
  unfold cmpxchgAs
  refine M.bind_run_ne_none (cmpxchgAt_run_ne_none _ _ _ _ _ _ _) fun r => ?_
  cases r with
  | none => exact M.pure_run_ne_none _
  | some b =>
    dsimp only
    rw [map_eq_pure_bind]
    exact M.bind_run_ne_none (M.lift_run_ne_none (Packed.ofBits?_run_ne_none _)) fun _ =>
      M.pure_run_ne_none _

namespace Conc
namespace Proto

variable {Tgt γ : Type} {P : Proto Tgt γ}
variable {σ α β : Type} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat}

/-! ## Steps of a concurrent body -/

theorem WP.map {x : ConcM Tgt α} {f : α → β} {Q : β → (ThreadId → γ) → Mem → Nat → Prop}
    (h : P.WP t x (fun a G m d => Q (f a) G m d) G m n) : P.WP t (f <$> x) Q G m n := by
  rw [map_eq_pure_bind]
  exact WP.bind (WP.mono (fun _ _ _ _ hq => WP.pure' hq) h)

/-- A call in `MemM`, lifted into the body: no stop. In strict mode it does not throw
(`herr`). -/
theorem WP.liftM {x : MemM α} {s : σ} {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (herr : ∀ e, (x.run m).run = some (.error e) → P.ErrOk e)
    (h : ∀ a m', (x.run m).run = some (.ok (a, m')) →
      m'.threads.size = m.threads.size ∧ Q (a, s) G m' n)
    (hnone : (x.run m).run = none → P.Partial := by
      intro
      first
        | exact .inl rfl
        | exact .inr rfl
        | assumption
        | exact .inl (by assumption)
        | exact .inr (by assumption)) :
    P.WP t ((liftM x : CM Tgt σ α).run s) Q G m n := by
  show P.WP t (ConcM.liftMem x >>= fun a => pure (a, s)) Q G m n
  exact WP.bind (WP.liftMem herr (fun a m' hr => ⟨(h a m' hr).1, WP.pure' (h a m' hr).2⟩) hnone)

theorem WP.callMC {x : MemM α} {s : σ} {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (herr : ∀ e, (x.run m).run = some (.error e) → P.ErrOk e)
    (h : ∀ a m', (x.run m).run = some (.ok (a, m')) →
      m'.threads.size = m.threads.size ∧ Q (a, s) G m' n)
    (hnone : (x.run m).run = none → P.Partial := by
      intro
      first
        | exact .inl rfl
        | exact .inr rfl
        | assumption
        | exact .inl (by assumption)
        | exact .inr (by assumption)) :
    P.WP t ((callMC x : CM Tgt σ α).run s) Q G m n :=
  WP.liftM (x := x) herr h hnone

/-- A `MemM` call with a known successful run that keeps the number of threads. -/
theorem WP.callMC_ok {α : Type} {x : MemM α} {v : α} {m' : Mem} {s : σ}
    {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop} (hx : (x.run m).run = some (.ok (v, m')))
    (hsz : m'.threads.size = m.threads.size) (h : Q (v, s) G m' n) :
    P.WP t ((Zig.callMC x : CM Tgt σ α).run s) Q G m n := by
  refine WP.callMC (fun e he => ?_) (fun a m'' hr => ?_) fun hn => by rw [hx] at hn; cases hn
  · rw [hx] at he; cases he
  · rw [hx] at hr
    simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨hsz, h⟩

/-- Forming a derived pointer in bounds (`ptrProject`, MM-3): no stop, no error, the memory
does not change. -/
theorem WP.callMC_ptrProject {p : Ptr} {f : Ptr → Ptr} {s : σ}
    {Q : Ptr × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (hin : (ptrProject p f).run m = pure (f p, m)) (h : Q (f p, s) G m n) :
    P.WP t ((Zig.callMC (ptrProject p f) : CM Tgt σ Ptr).run s) Q G m n := by
  refine WP.callMC (fun e he => ?_) (fun a m' hr => ?_) fun hn => ?_
  · rw [hin] at he; cases he
  · rw [hin] at hr; cases hr; exact ⟨rfl, h⟩
  · rw [hin] at hn; cases hn

/-- A step tick (`Zig.tick`, at the start of each loop-body run and recursive entry): no stop,
no error; only the memory's step count moves. -/
theorem WP.callMC_tick {s : σ} {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : Q ((), s) G { m with ticks := m.ticks + 1 } n) :
    P.WP t ((Zig.callMC Zig.tick : CM Tgt σ Unit).run s) Q G m n := by
  refine WP.callMC (fun e he => ?_) (fun a m' hr => ?_) fun hn => ?_
  · rw [tick_run] at he; cases he
  · rw [tick_run] at hr; cases hr; exact ⟨rfl, h⟩
  · rw [tick_run] at hn; cases hn

/-- Pointer formation in partial correctness (`P.strict = false`): an error satisfies every
post, and a result is the projection with the memory unchanged (`p` is not `undefined`: an offset of
the `undefined` pointer is that pointer). -/
theorem WP.callMC_ptrProject_partial {p : Ptr} {f : Ptr → Ptr} {s : σ}
    {Q : Ptr × σ → (ThreadId → γ) → Mem → Nat → Prop} (hs : P.strict = false)
    (hu : p.isUndef = false)
    (h : Q (f p, s) G m n) (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((Zig.callMC (ptrProject p f) : CM Tgt σ Ptr).run s) Q G m n := by
  refine WP.callMC (fun e he => ?_) fun a m' hr => ?_
  · rcases ptrProject_cases p f m with ⟨q, _, hq⟩ | hq
    · rw [hq] at he; cases he
    · rw [hq] at he; cases he; exact ErrOk.illegal hs
  obtain ⟨hq, rfl⟩ := ptrProject_ok (m := m) (p := p) (project := f) hr
  rcases hq with rfl | ⟨h1, _⟩
  · exact ⟨rfl, h⟩
  · rw [hu] at h1; cases h1

/-- The owner check of a mutex unlock (`Zig.mutexOwnerCheck`, at the start of a translated
unlock) that passes and changes nothing (`Lock.Inv.ownerCheck`). -/
theorem WP.ownerCheck {p : Ptr} {f : Unit → ConcM Tgt β} {Q : β → (ThreadId → γ) → Mem → Nat → Prop}
    (hrun : ((Thread.mutexOwnerCheck p).run m).run = some (.ok ((), m)))
    (h : P.WP t (f ()) Q G m n) : P.WP t (mutexOwnerCheck p >>= f) Q G m n :=
  WP.bind (WP.liftMem (fun e he => by rw [hrun] at he; cases he) (fun a m' hr => by
    rw [hrun] at hr; cases hr; exact ⟨rfl, h⟩) fun hn => by rw [hrun] at hn; cases hn)

/-- The item bounds check (`checkIndex`, `slice_elem_ptr`/`ptr_elem_ptr`) of an index below the
length: no stop, no error, the memory does not change. -/
theorem WP.callMC_checkIndex {w : Nat} {len i : BitVec w} {s : σ}
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (hlt : i.toNat < len.toNat) (h : Q ((), s) G m n) :
    P.WP t ((Zig.callMC (checkIndex len i) : CM Tgt σ Unit).run s) Q G m n := by
  rw [checkIndex_of_lt hlt]
  refine WP.callMC (fun e he => by cases he) (fun a m' hr => ?_) fun hn => by cases hn
  cases hr
  exact ⟨rfl, h⟩

/-- A call to a pure function: no stop, the memory does not change. -/
theorem WP.callRC {x : Result α} {s : σ} {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (herr : ∀ e, x.run = some (.error e) → P.ErrOk e)
    (h : ∀ a, x.run = some (.ok a) → Q (a, s) G m n)
    (hnone : x.run = none → P.Partial := by
      intro
      first
        | exact .inl rfl
        | exact .inr rfl
        | assumption
        | exact .inl (by assumption)
        | exact .inr (by assumption)) :
    P.WP t ((callRC x : CM Tgt σ α).run s) Q G m n := by
  show P.WP t (ConcM.liftMem (StateT.lift x) >>= fun a => pure (a, s)) Q G m n
  refine WP.bind (WP.liftMem (fun e he => herr e ?_) (fun a m' hr => ?_) fun hn => hnone (by
    have hn' : ExceptT.run ((fun a => (a, m)) <$> x) = none := hn
    rw [ExceptT.run_map] at hn'
    simpa using hn'))
  · have he' : ExceptT.run ((fun a => (a, m)) <$> x) = some (.error e) := he
    rw [ExceptT.run_map] at he'
    match hx : x.run, he' with
    | none, he' => simp at he'
    | some (.error e'), he' => simp [Except.map] at he'; rw [he']
    | some (.ok _), he' => simp [Except.map] at he'
  have hr' : ExceptT.run ((fun a => (a, m)) <$> x) = some (.ok (a, m')) := hr
  rw [ExceptT.run_map] at hr'
  match hx : x.run, hr' with
  | none, hr' => simp at hr'
  | some (.error _), hr' => simp [Except.map] at hr'
  | some (.ok a'), hr' =>
    simp only [Option.map_eq_map, Option.map_some, Except.map, Option.some.injEq,
      Except.ok.injEq, Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl⟩ := hr'
    exact ⟨rfl, WP.pure' (h _ hx)⟩

/-- A call to a pure function whose result is known. -/
theorem WP.callRC_ok {x : Result α} {v : α} {s : σ} {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (hx : x.run = some (.ok v)) (h : Q (v, s) G m n) :
    P.WP t ((Zig.callRC x : CM Tgt σ α).run s) Q G m n :=
  WP.callRC (fun e he => by rw [hx] at he; cases he) (fun a ha => by
    rw [hx] at ha; cases ha; exact h) fun hn => by rw [hx] at hn; cases hn

/-! **The sync operations.** Each has one general rule, `…_charged`: at the stop the thread shows
the invariant and that its turn is charged (`Proto.Charged`: it pays a turn, or a due thread excuses
it). The rule of a protocol that counts no turns (`P.cost = none`) is its instance
(`Charged.free`). -/

/-- A stop where the oracle picks one of `count m` options: the post holds for every pick, and
the thread goes on as a thread that exists (`t < m₁.threads.size`, `Safe`'s resumption). -/
theorem WP.pickC_charged {count : Mem → Nat} {s : σ}
    {Q : Nat × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧
      P.Charged t (.pick count) m.threads.size G g ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      t < m₁.threads.size →
      ∀ c, (c < count { m₁ with current := t } ∨ count { m₁ with current := t } = 0 ∧ c = 0) →
        Q (c, s) G₁ { m₁ with current := t } k) :
    P.WP t ((pickC count : CM Tgt σ Nat).run s) Q G m n := by
  show P.WP t (ConcM.sync (.pick count) >>= fun a => pure (a, s)) Q G m n
  refine WP.bind (WP.syncC fun k hk => ?_)
  obtain ⟨g, hi, hch, hc⟩ := h k hk
  exact ⟨g, hi, hch, fun G₁ m₁ hg hi₁ ht c hcr => WP.pure' (hc G₁ m₁ hg hi₁ ht c hcr)⟩

/-- `WP.pickC_charged` without a turn cost. -/
theorem WP.pickC_exists {count : Mem → Nat} {s : σ}
    {Q : Nat × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      t < m₁.threads.size →
      ∀ c, (c < count { m₁ with current := t } ∨ count { m₁ with current := t } = 0 ∧ c = 0) →
        Q (c, s) G₁ { m₁ with current := t } k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((pickC count : CM Tgt σ Nat).run s) Q G m n :=
  WP.pickC_charged (Charged.free hcost h)

/-- A stop where the oracle picks one of `count m` options: the post holds for every pick. -/
theorem WP.pickC {count : Mem → Nat} {s : σ} {Q : Nat × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      ∀ c, (c < count { m₁ with current := t } ∨ count { m₁ with current := t } = 0 ∧ c = 0) →
        Q (c, s) G₁ { m₁ with current := t } k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((pickC count : CM Tgt σ Nat).run s) Q G m n :=
  WP.pickC_exists (fun k hk => let ⟨g, hi, hc⟩ := h k hk
    ⟨g, hi, fun G₁ m₁ hg hi₁ _ => hc G₁ m₁ hg hi₁⟩) hcost

/-- A stop where another thread can run first (`ConcM.yield`). -/
theorem WP.yield_charged {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧ P.Charged t .yield m.threads.size G g ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → Q () G₁ { m₁ with current := t } k) :
    P.WP t (ConcM.yield : ConcM Tgt Unit) Q G m n := by
  refine WP.syncC fun k hk => ?_
  obtain ⟨g, hi, hch, hc⟩ := h k hk
  exact ⟨g, hi, hch, fun G₁ m₁ hg hi₁ _ => hc G₁ m₁ hg hi₁⟩

/-- `WP.yield_charged` without a turn cost. -/
theorem WP.yield {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → Q () G₁ { m₁ with current := t } k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (ConcM.yield : ConcM Tgt Unit) Q G m n :=
  WP.yield_charged (Charged.free hcost h)

/-- `WP.yield_charged` for the lifted stop (`Zig.yieldC`). -/
theorem WP.yieldC_charged {s : σ} {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧ P.Charged t .yield m.threads.size G g ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → Q ((), s) G₁ { m₁ with current := t } k) :
    P.WP t ((Zig.yieldC : CM Tgt σ Unit).run s) Q G m n := by
  show P.WP t (ConcM.yield >>= fun a => pure (a, s)) Q G m n
  exact WP.bind (WP.yield_charged fun k hk => let ⟨g, hi, hch, hc⟩ := h k hk
    ⟨g, hi, hch, fun G₁ m₁ hg hi₁ => WP.pure' (hc G₁ m₁ hg hi₁)⟩)

/-- `WP.yieldC_charged` without a turn cost. -/
theorem WP.yieldC {s : σ} {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → Q ((), s) G₁ { m₁ with current := t } k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((Zig.yieldC : CM Tgt σ Unit).run s) Q G m n :=
  WP.yieldC_charged (Charged.free hcost h)

/-- A step on state that other threads change (`Zig.callSharedC`): a stop, then the step. -/
theorem WP.callSharedC_charged {x : MemM α} {s : σ}
    {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧ P.Charged t .yield m.threads.size G g ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
        P.WP t ((Zig.callMC x : CM Tgt σ α).run s) Q G₁ { m₁ with current := t } k) :
    P.WP t ((Zig.callSharedC x : CM Tgt σ α).run s) Q G m n := by
  show P.WP t ((ConcM.yield >>= fun _ => ConcM.liftMem x) >>= fun a => pure (a, s)) Q G m n
  rw [bind_assoc]
  exact WP.bind (WP.yield_charged h)

/-- `WP.callSharedC_charged` without a turn cost. -/
theorem WP.callSharedC {x : MemM α} {s : σ} {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      P.WP t ((Zig.callMC x : CM Tgt σ α).run s) Q G₁ { m₁ with current := t } k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((Zig.callSharedC x : CM Tgt σ α).run s) Q G m n :=
  WP.callSharedC_charged (Charged.free hcost h)

/-- The requests of a canceled group (`groupRequestFrom`), one stop per request. The thread's ghost
value is `g k` while `k` requests are left: it keeps the invariant over one request to any of the
tasks (`hstep`), in any order, and each stop is charged (the first `hfirst`, the others `hch`). -/
theorem WP.groupRequestFrom_charged {s : σ} {g : Nat → γ}
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop} {all : List ThreadId}
    (hstep : ∀ G₁ m₁ u m₂ k, u ∈ all → P.inv (upd G₁ t (g (k + 1))) m₁ → m₁.current = t →
      ((Thread.requestCancel #[u]).run m₁).run = some (.ok ((), m₂)) → P.inv (upd G₁ t (g k)) m₂)
    (hch : ∀ G₁ m₁ k count, 0 < k → G₁ t = g (k + 1) → P.inv (upd G₁ t (g k)) m₁ →
      P.Charged t (.pick count) m₁.threads.size G₁ (g k))
    (h : ∀ G₁ m₁ k, P.inv (upd G₁ t (g 0)) m₁ → m₁.current = t → Q ((), s) G₁ m₁ k)
    (hcur : ∀ G₁ m₁, P.inv G₁ m₁ → P.inv G₁ { m₁ with current := t }) :
    ∀ (k : Nat) (tids : List ThreadId) {G : ThreadId → γ} {m : Mem} {n : Nat},
      k = tids.length → (∀ u ∈ tids, u ∈ all) → P.inv (upd G t (g k)) m → m.current = t →
      (hfirst : ∀ count, 0 < k → P.Charged t (.pick count) m.threads.size G (g k)) →
      P.WP t ((Zig.groupRequestFrom k tids : CM Tgt σ Unit).run s) Q G m n
  | 0, _, _, _, _, _, _, hi, hc, _ => WP.pure' (h _ _ _ hi hc)
  | k + 1, tids, G, m, n, hk, hall, hi, hc, hfirst => by
    simp only [Zig.groupRequestFrom, StateT.run_bind]
    refine WP.bind (WP.pickC_charged fun d _ =>
      ⟨g (k + 1), hi, hfirst _ (Nat.succ_pos k), fun G₁ m₁ hg hi₁ _ c hcr => ?_⟩)
    have hlt : c < tids.length := by
      rcases hcr with hcr | ⟨h0, -⟩
      · exact hcr
      · exact absurd (h0 : tids.length = 0) (by omega)
    have hu : tids[c]?.toArray = #[tids[c]] := by simp [List.getElem?_eq_getElem hlt]
    have hi₁' : P.inv (upd G₁ t (g (k + 1))) { m₁ with current := t } := by
      rw [← hg, upd_same]; exact hcur _ _ hi₁
    refine WP.bind (WP.callMC (fun e he => ?_) (fun _ m₂ hr => ?_) fun hn => ?_)
    · simp [Thread.requestCancel, StateT.run_modify] at he
    rotate_left
    · simp [Thread.requestCancel, StateT.run_modify] at hn
    · rw [hu] at hr
      have hi₂ := hstep _ _ _ _ k (hall _ (List.getElem_mem hlt)) hi₁' rfl hr
      have hc₂ : m₂.current = t := by
        simp only [Thread.requestCancel, StateT.run_modify] at hr
        cases hr; rfl
      have ht₂ : m₂.threads = m₁.threads := by
        simp only [Thread.requestCancel, StateT.run_modify] at hr
        cases hr; rfl
      refine ⟨by rw [ht₂], WP.groupRequestFrom_charged hstep hch h hcur k _ ?_ (fun u hu =>
        hall u (List.mem_of_mem_eraseIdx hu)) hi₂ hc₂ fun count hk => hch _ _ _ count hk hg hi₂⟩
      rw [List.length_eraseIdx_of_lt hlt]; omega

/-- A cancelation request for each of the tasks `tids` (`groupRequestC`,
`WP.groupRequestFrom_charged`), without a turn cost: the thread's ghost value and invariant survive
one request to any of them (`hstep`) and its own turn (`hcur`). -/
theorem WP.groupRequestC {s : σ} {g : γ} {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    {tids : List ThreadId} (hi : P.inv (upd G t g) m) (hc : m.current = t)
    (hstep : ∀ G₁ m₁ u m₂, u ∈ tids → P.inv (upd G₁ t g) m₁ → m₁.current = t →
      ((Thread.requestCancel #[u]).run m₁).run = some (.ok ((), m₂)) → P.inv (upd G₁ t g) m₂)
    (hcur : ∀ G₁ m₁, P.inv G₁ m₁ → P.inv G₁ { m₁ with current := t })
    (h : ∀ G₁ m₁ k, P.inv (upd G₁ t g) m₁ → m₁.current = t → Q ((), s) G₁ m₁ k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((Zig.groupRequestC tids : CM Tgt σ Unit).run s) Q G m n :=
  WP.groupRequestFrom_charged (g := fun _ => g) (fun G₁ m₁ u m₂ _ => hstep G₁ m₁ u m₂)
    (fun _ _ _ _ _ _ _ => .of_none hcost) h hcur _ tids rfl (fun _ hu => hu) hi hc
    fun _ _ => .of_none hcost

/-- A call to another concurrent function: its post, with the locals of the caller. -/
theorem WP.callC {r : ConcM Tgt α} {s : σ} {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : P.WP t r (fun a G m d => Q (a, s) G m d) G m n) :
    P.WP t ((callC r : CM Tgt σ α).run s) Q G m n := by
  show P.WP t (r >>= fun a => pure (a, s)) Q G m n
  exact WP.bind (WP.mono (fun _ _ _ _ hq => WP.pure' hq) h)

/-- `Thread.spawn` of `tgt` in a proof for `available` environments (`Proto.spawnFails = false`):
the new thread starts with the ghost value `g₀`. The turn cost of the new thread is reserved at this
stop (`Proto.Reserves`, in `Proto.Charged`). -/
theorem WP.spawnC_charged {tgt : Tgt} {s : σ}
    {Q : Except ErrName ThreadId × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧
      P.Charged t (.spawn tgt) m.threads.size G g ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      ∃ g₀, P.init tgt g₀ ∧ ∀ child m',
        (Thread.fork.run { m₁ with current := t }).run = some (.ok (child, m')) →
        Q (.ok child, s) (upd G₁ child g₀) m' k)
    (hsf : P.spawnFails = false := by rfl) :
    P.WP t ((spawnC tgt : CM Tgt σ (Except ErrName ThreadId)).run s) Q G m n := by
  show P.WP t (ConcM.sync (.spawn tgt) >>= fun a => pure (a, s)) Q G m n
  refine WP.bind (WP.syncC fun k hk => ?_)
  obtain ⟨g, hi, hch, hc⟩ := h k hk
  refine ⟨g, hi, hch, fun G₁ m₁ hg hi₁ _ => ?_⟩
  obtain ⟨g₀, hg₀, hk'⟩ := hc G₁ m₁ hg hi₁
  exact ⟨(fun hp => by rw [hsf] at hp; cases hp), g₀, hg₀,
    fun child m' hf => WP.pure' (hk' child m' hf)⟩

/-- `WP.spawnC_charged` without a turn cost. -/
theorem WP.spawnC {tgt : Tgt} {s : σ} {Q : Except ErrName ThreadId × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      ∃ g₀, P.init tgt g₀ ∧ ∀ child m',
        (Thread.fork.run { m₁ with current := t }).run = some (.ok (child, m')) →
        Q (.ok child, s) (upd G₁ child g₀) m' k)
    (hsf : P.spawnFails = false := by rfl)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((spawnC tgt : CM Tgt σ (Except ErrName ThreadId)).run s) Q G m n :=
  WP.spawnC_charged (Charged.free hcost h) hsf

/-- The spawn of a deferred task `tgt` (`SyncOp.spawnGated`, `groupDeferC`): as `WP.spawnC_charged`;
in strict mode the new thread's ghost value `g₀` satisfies `joins` (it waits at its `gate`). -/
theorem WP.spawnGated_charged {tgt : Tgt} {Q : ThreadId → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧
      P.Charged t (.spawnGated tgt) m.threads.size G g ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      ∃ g₀, P.init tgt g₀ ∧ (P.strict = true → P.joins g₀) ∧ ∀ child m',
        (Thread.forkGated.run { m₁ with current := t }).run = some (.ok (child, m')) →
        Q child (upd G₁ child g₀) m' k) :
    P.WP t (ConcM.sync (.spawnGated tgt)) Q G m n :=
  WP.syncC fun k hk => let ⟨g, hi, hch, hc⟩ := h k hk
    ⟨g, hi, hch, fun G₁ m₁ hg hi₁ _ => hc G₁ m₁ hg hi₁⟩

/-- `WP.spawnGated_charged` without a turn cost. -/
theorem WP.spawnGated {tgt : Tgt} {Q : ThreadId → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      ∃ g₀, P.init tgt g₀ ∧ (P.strict = true → P.joins g₀) ∧ ∀ child m',
        (Thread.forkGated.run { m₁ with current := t }).run = some (.ok (child, m')) →
        Q child (upd G₁ child g₀) m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (ConcM.sync (.spawnGated tgt)) Q G m n :=
  WP.spawnGated_charged (Charged.free hcost h)

/-- The memory after the current thread consumed the handle of `tid`, whose record is `rec`
(`Thread.claim`). -/
@[reducible] def _root_.Zig.Mem.claimed (m : Mem) (tid : ThreadId) (rec : ThreadRec) : Mem :=
  { m with threads := m.threads.set! tid { rec with joiner := some m.current } }

theorem claim_run {m : Mem} {tid : ThreadId} {rec : ThreadRec} (hr : m.threads[tid]? = some rec)
    (h : Thread.handleOpen m tid = true) (hne : tid ≠ m.current) :
    ((Thread.claim tid).run m).run = some (.ok ((), m.claimed tid rec)) := by
  unfold Thread.claim
  rw [run_get_bind']
  have : (tid == m.current) = false := by simpa using hne
  simp only [hr, h, this]; rfl

/-- The run of a join call: the claimed memory, or `.illegal`. -/
theorem claim_run_eq (m : Mem) (tid : ThreadId) :
    ((Thread.claim tid).run m).run = match m.threads[tid]? with
      | none => some (.error .illegal)
      | some rec => if Thread.handleOpen m tid = true ∧ tid ≠ m.current then
          some (.ok ((), m.claimed tid rec)) else some (.error .illegal) := by
  cases hr : m.threads[tid]? with
  | none => unfold Thread.claim; rw [run_get_bind']; simp only [hr]; rfl
  | some rec =>
    dsimp only
    split
    · rename_i h; exact claim_run hr h.1 h.2
    · rename_i h
      have h' : (!Thread.handleOpen m tid || tid == m.current) = true := by
        cases ho : Thread.handleOpen m tid <;> simp_all
      unfold Thread.claim; rw [run_get_bind']; simp only [hr, h']; rfl

theorem claim_some (tid : ThreadId) (m : Mem) : ((Thread.claim tid).run m).run ≠ none := by
  rw [claim_run_eq]; split
  · simp
  · split <;> simp

/-- What a join call did. -/
theorem claim_eq {m m' : Mem} {tid : ThreadId}
    (h : ((Thread.claim tid).run m).run = some (.ok ((), m'))) :
    ∃ rec, m.threads[tid]? = some rec ∧ Thread.handleOpen m tid = true ∧ tid ≠ m.current ∧
      m' = m.claimed tid rec := by
  rw [claim_run_eq] at h
  split at h
  · cases h
  · rename_i rec hr
    split at h
    · rename_i hc; cases h; exact ⟨rec, hr, hc.1, hc.2, rfl⟩
    · cases h

/-- A join call throws only `.illegal`, which stops the native program. -/
theorem claim_native {m : Mem} {tid : ThreadId} :
    ∀ e, ((Thread.claim tid).run m).run = some (.error e) → e.nativeStops := fun e h => by
  rw [claim_run_eq] at h
  split at h
  · cases h; rfl
  · split at h <;> cases h; rfl

/-- A handle is open for the thread that spawned it. -/
theorem handleOpen_own {m : Mem} {tid : ThreadId} {rec : ThreadRec} (hr : m.threads[tid]? = some rec)
    (hs : rec.spawner = m.current) (hj : rec.joined = false) (hn : rec.joiner = none := by exact rfl)
    (hg : rec.gated = false ∨ m.groups.any (·.2 == .task tid) = false := by exact .inl rfl) :
    Thread.handleOpen m tid = true := by
  have hng : m.isGated tid = false := by rcases hg with hg | hg <;> simp [Mem.isGated, hr, hg]
  simp [Thread.handleOpen, hr, hj, hn, hng, hs]

/-- A join of `tid` (C07): the thread consumes the handle at the call (`Thread.claim`; `herr`: the
protocol allows its error), then it waits. It goes on after thread `tid` ended, so `fin (G₁ tid)`
holds. In strict mode `tid` has a higher rank, and the handle stays this thread's until the join is
done. A thread that is due joins only an ended thread (`Proto.StopOk`, in `Proto.Charged`). -/
theorem WP.joinC_run_charged {tid : ThreadId} {s : σ}
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (herr : ∀ e, ((Thread.claim tid).run m).run = some (.error e) → P.ErrOk e)
    (h : ∀ rec, m.threads[tid]? = some rec → Thread.handleOpen m tid = true → tid ≠ m.current →
      ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) (m.claimed tid rec) ∧
      P.Charged t (.join tid) m.threads.size G g ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      (P.strict = true → P.rank G₁ m₁ t < P.rank G₁ m₁ tid ∧ tid < m₁.threads.size ∧ P.joins g ∧
        Thread.joinValid m₁ t tid = true) ∧ (P.fin (G₁ tid) → ∀ m',
        ((Thread.join tid).run { m₁ with current := t }).run = some (.ok ((), m')) →
        Q ((), s) G₁ m' k)) :
    P.WP t ((joinC tid : CM Tgt σ Unit).run s) Q G m n := by
  show P.WP t ((ConcM.liftMem (Thread.claim tid) >>= fun _ => ConcM.sync (Tgt := Tgt) (.join tid)) >>=
    fun a => pure (a, s)) Q G m n
  refine WP.bind (WP.bind (WP.liftMem herr (fun a m' hm => ?_) fun hn => ?_))
  · obtain ⟨rec, hr, h0, hne, rfl⟩ := claim_eq hm
    have hsz : (m.claimed tid rec).threads.size = m.threads.size := by simp [Mem.claimed]
    refine ⟨hsz, WP.syncC fun k hk => ?_⟩
    obtain ⟨g, hi, hch, hc⟩ := h rec hr h0 hne k hk
    exact ⟨g, hi, by rw [hsz]; exact hch, fun G₁ m₁ hg hi₁ _ => ⟨hg ▸ (hc G₁ m₁ hg hi₁).1, fun hf =>
      ⟨fun hs => join_of_valid (m := { m₁ with current := t }) ((hc G₁ m₁ hg hi₁).1 hs).2.2.2,
        fun m' hj => WP.pure' ((hc G₁ m₁ hg hi₁).2 hf m' hj)⟩⟩⟩
  · exact absurd hn (claim_some tid m)

/-- `WP.joinC_run_charged` without a turn cost. -/
theorem WP.joinC_run {tid : ThreadId} {s : σ} {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (herr : ∀ e, ((Thread.claim tid).run m).run = some (.error e) → P.ErrOk e)
    (h : ∀ rec, m.threads[tid]? = some rec → Thread.handleOpen m tid = true → tid ≠ m.current →
      ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) (m.claimed tid rec) ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      (P.strict = true → P.rank G₁ m₁ t < P.rank G₁ m₁ tid ∧ tid < m₁.threads.size ∧ P.joins g ∧
        Thread.joinValid m₁ t tid = true) ∧ (P.fin (G₁ tid) → ∀ m',
        ((Thread.join tid).run { m₁ with current := t }).run = some (.ok ((), m')) →
        Q ((), s) G₁ m' k))
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((joinC tid : CM Tgt σ Unit).run s) Q G m n :=
  WP.joinC_run_charged herr fun rec hr h0 hne => Charged.free hcost (h rec hr h0 hne)

/-- `WP.joinC_run_charged` for an open handle (`h0`; one that this thread spawned:
`handleOpen_own`): the join call throws nothing. -/
theorem WP.joinC_charged {tid : ThreadId} {rec : ThreadRec} {s : σ}
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (hr : m.threads[tid]? = some rec) (h0 : Thread.handleOpen m tid = true) (hne : tid ≠ m.current)
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) (m.claimed tid rec) ∧
      P.Charged t (.join tid) m.threads.size G g ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      (P.strict = true → P.rank G₁ m₁ t < P.rank G₁ m₁ tid ∧ tid < m₁.threads.size ∧ P.joins g ∧
        Thread.joinValid m₁ t tid = true) ∧ (P.fin (G₁ tid) → ∀ m',
        ((Thread.join tid).run { m₁ with current := t }).run = some (.ok ((), m')) →
        Q ((), s) G₁ m' k)) :
    P.WP t ((joinC tid : CM Tgt σ Unit).run s) Q G m n :=
  WP.joinC_run_charged (fun e he => by rw [claim_run hr h0 hne] at he; cases he)
    fun rec' hr' _ _ => by obtain rfl : rec' = rec := Option.some.inj (hr'.symm.trans hr); exact h

/-- `WP.joinC_charged` without a turn cost. -/
theorem WP.joinC {tid : ThreadId} {rec : ThreadRec} {s : σ}
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (hr : m.threads[tid]? = some rec) (h0 : Thread.handleOpen m tid = true) (hne : tid ≠ m.current)
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) (m.claimed tid rec) ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      (P.strict = true → P.rank G₁ m₁ t < P.rank G₁ m₁ tid ∧ tid < m₁.threads.size ∧ P.joins g ∧
        Thread.joinValid m₁ t tid = true) ∧ (P.fin (G₁ tid) → ∀ m',
        ((Thread.join tid).run { m₁ with current := t }).run = some (.ok ((), m')) →
        Q ((), s) G₁ m' k))
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((joinC tid : CM Tgt σ Unit).run s) Q G m n :=
  WP.joinC_charged hr h0 hne (Charged.free hcost h)

/-- A futex wait (`futexWaitC`, the bits `e'` of `e`): the thread stops with the ghost value
`g`. It begins not in the queue; if it sleeps, it keeps the invariant with `g`; when it goes on,
`Q` holds, also after a spurious return in place of the sleep (the memory before the wait). In strict
mode it keeps `Live` and does not throw. When it falls asleep, another thread is due (`Proto.StopOk`,
in `Proto.Charged`). -/
theorem WP.futexWaitC_charged {ε : Type} {w : Nat} [Packed ε w] {io : Io} {p : Ptr} {e : ε} {s : σ}
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧
      P.Charged t (.wait p ((Packed.toBits e).setWidth 32) false) m.threads.size G g ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      let e' := (Packed.toBits e).setWidth 32
      (P.strict = true → P.Live t G₁ m₁) ∧ (m₁.waiters.any (·.1 == t) = false →
        (P.strict = true → ∃ b m',
          ((Thread.futexWait p e' false).run { m₁ with current := t }).run = some (.ok (b, m'))) ∧
        (∀ e₁, ((Thread.futexWait p e' false).run { m₁ with current := t }).run = some (.error e₁) →
          e₁.nativeStops) ∧
        ∀ b m', ((Thread.futexWait p e' false).run { m₁ with current := t }).run =
            some (.ok (b, m')) →
          if b then P.inv G₁ m' ∧ Q ((), s) G₁ { m₁ with current := t } k
          else Q ((), s) G₁ m' k)) :
    P.WP t ((futexWaitC io p e : CM Tgt σ Unit).run s) Q G m n := by
  show P.WP t (((fun _ => ()) <$> ConcM.sync (Tgt := Tgt)
    (.wait p ((Packed.toBits e).setWidth 32) false)) >>= fun a => pure (a, s)) Q G m n
  refine WP.bind (WP.map (WP.syncC fun k hk => ?_))
  obtain ⟨g, hi, hch, hc⟩ := h k hk
  refine ⟨g, hi, hch, fun G₁ m₁ hg hi₁ _ => ⟨(hc G₁ m₁ hg hi₁).1, fun hq =>
    ⟨((hc G₁ m₁ hg hi₁).2 hq).1, ((hc G₁ m₁ hg hi₁).2 hq).2.1, fun b m' hr => ?_⟩⟩⟩
  have := ((hc G₁ m₁ hg hi₁).2 hq).2.2 b m' hr
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at this ⊢
  · exact WP.pure' this
  · exact ⟨this.1, WP.pure' this.2⟩

/-- `WP.futexWaitC_charged` without a turn cost. -/
theorem WP.futexWaitC {ε : Type} {w : Nat} [Packed ε w] {io : Io} {p : Ptr} {e : ε} {s : σ}
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      let e' := (Packed.toBits e).setWidth 32
      (P.strict = true → P.Live t G₁ m₁) ∧ (m₁.waiters.any (·.1 == t) = false →
        (P.strict = true → ∃ b m',
          ((Thread.futexWait p e' false).run { m₁ with current := t }).run = some (.ok (b, m'))) ∧
        (∀ e₁, ((Thread.futexWait p e' false).run { m₁ with current := t }).run = some (.error e₁) →
          e₁.nativeStops) ∧
        ∀ b m', ((Thread.futexWait p e' false).run { m₁ with current := t }).run =
            some (.ok (b, m')) →
          if b then P.inv G₁ m' ∧ Q ((), s) G₁ { m₁ with current := t } k
          else Q ((), s) G₁ m' k))
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((futexWaitC io p e : CM Tgt σ Unit).run s) Q G m n :=
  WP.futexWaitC_charged (Charged.free hcost h)

/-- A futex wake (`futexWakeC`) at `p`'s private key, resolved in the memory of the wake
(`Thread.futexWakePtr`): the thread stops with the ghost value `g`; `Q` holds after the wake. -/
theorem WP.futexWakeC_charged {io : Io} {p : Ptr} {c : BitVec 32} {s : σ}
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop} (hu : p.isUndef = false)
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧
      P.Charged t (.wake p c.toNat) m.threads.size G g ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      ∀ cs m', ((Thread.futexWakePtr p c.toNat cs).run { m₁ with current := t }).run =
        some (.ok ((), m')) → Q ((), s) G₁ m' k) :
    P.WP t ((futexWakeC io p c : CM Tgt σ Unit).run s) Q G m n := by
  rw [Zig.futexWakeC, futexWakeAt, hu]
  show P.WP t (((fun _ => ()) <$> ConcM.sync (Tgt := Tgt) (.wake p c.toNat)) >>= fun a =>
    pure (a, s)) Q G m n
  refine WP.bind (WP.map (WP.syncC fun k hk => ?_))
  obtain ⟨g, hi, hch, hc⟩ := h k hk
  exact ⟨g, hi, hch, fun G₁ m₁ hg hi₁ _ cs m' hw => WP.pure' (hc G₁ m₁ hg hi₁ cs m' hw)⟩

/-- `WP.futexWakeC_charged` without a turn cost. -/
theorem WP.futexWakeC {io : Io} {p : Ptr} {c : BitVec 32} {s : σ}
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop} (hu : p.isUndef = false)
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      ∀ cs m', ((Thread.futexWakePtr p c.toNat cs).run { m₁ with current := t }).run =
        some (.ok ((), m')) → Q ((), s) G₁ m' k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((futexWakeC io p c : CM Tgt σ Unit).run s) Q G m n :=
  WP.futexWakeC_charged hu (Charged.free hcost h)

/-- The sleep of `os_unfair_lock_lock` (`osUnfairWaitC`, `SyncOp.unfairWait`): as
`WP.futexWaitC_charged`, with the compare of the lock's handle bytes (`Thread.unfairWait`). -/
theorem WP.osUnfairWaitC_charged {p : Ptr} {s : σ}
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧
      P.Charged t (.unfairWait p) m.threads.size G g ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      (P.strict = true → P.Live t G₁ m₁) ∧ (m₁.waiters.any (·.1 == t) = false →
        (P.strict = true → ∃ b m',
          ((Thread.unfairWait p).run { m₁ with current := t }).run = some (.ok (b, m'))) ∧
        (∀ e₁, ((Thread.unfairWait p).run { m₁ with current := t }).run = some (.error e₁) →
          e₁.nativeStops) ∧
        ∀ b m', ((Thread.unfairWait p).run { m₁ with current := t }).run = some (.ok (b, m')) →
          if b then P.inv G₁ m' ∧ Q ((), s) G₁ { m₁ with current := t } k
          else Q ((), s) G₁ m' k)) :
    P.WP t ((osUnfairWaitC p : CM Tgt σ Unit).run s) Q G m n := by
  show P.WP t (((fun _ => ()) <$> ConcM.sync (Tgt := Tgt) (.unfairWait p)) >>= fun a =>
    pure (a, s)) Q G m n
  refine WP.bind (WP.map (WP.syncC fun k hk => ?_))
  obtain ⟨g, hi, hch, hc⟩ := h k hk
  refine ⟨g, hi, hch, fun G₁ m₁ hg hi₁ _ => ⟨(hc G₁ m₁ hg hi₁).1, fun hq =>
    ⟨((hc G₁ m₁ hg hi₁).2 hq).1, ((hc G₁ m₁ hg hi₁).2 hq).2.1, fun b m' hr => ?_⟩⟩⟩
  have := ((hc G₁ m₁ hg hi₁).2 hq).2.2 b m' hr
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at this ⊢
  · exact WP.pure' this
  · exact ⟨this.1, WP.pure' this.2⟩

/-- `WP.osUnfairWaitC_charged` without a turn cost. -/
theorem WP.osUnfairWaitC {p : Ptr} {s : σ} {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      (P.strict = true → P.Live t G₁ m₁) ∧ (m₁.waiters.any (·.1 == t) = false →
        (P.strict = true → ∃ b m',
          ((Thread.unfairWait p).run { m₁ with current := t }).run = some (.ok (b, m'))) ∧
        (∀ e₁, ((Thread.unfairWait p).run { m₁ with current := t }).run = some (.error e₁) →
          e₁.nativeStops) ∧
        ∀ b m', ((Thread.unfairWait p).run { m₁ with current := t }).run = some (.ok (b, m')) →
          if b then P.inv G₁ m' ∧ Q ((), s) G₁ { m₁ with current := t } k
          else Q ((), s) G₁ m' k))
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((osUnfairWaitC p : CM Tgt σ Unit).run s) Q G m n :=
  WP.osUnfairWaitC_charged (Charged.free hcost h)

/-- `Thread.isTask`: whether the current thread is an `Io` task; the memory stays. -/
theorem isTask_run (m : Mem) : (Thread.isTask.run m).run = some (.ok (m.current != 0, m)) := rfl

/-- An RMW on bits is the RMW `As` of `BitVec`, whose bits are always valid. -/
theorem atomicRmwC_eq {k : Nat} (op : RmwOp) (ord : AtomicOrder) (align : Nat) (p : Ptr)
    (v : BitVec k) : (atomicRmwC op false ord align p v : CM Tgt σ (BitVec k)) =
      atomicRmwAsC op ord align p v := by
  unfold atomicRmwC atomicRmwAsC atomicRmwAs
  congr 1; funext c; congr 1
  simp only [Packed.ofBits?, Packed.valid, ↓reduceIte, Packed.toBits, Packed.ofBits]
  show _ = (atomicRmwAt c op false ord align p v >>= fun b => (pure b : MemM _))
  rw [bind_pure]


/-- A result `(b, blk, o)` of `Mem.access` is `pure`. -/
theorem access_pure {m : Mem} {p : Ptr} {n a : Nat} {r : BlockId × Block × Nat}
    (h : (m.access p n a).run = some (.ok r)) : m.access p n a = pure r := h

theorem recordAccess_ok {m m' : Mem} {b o l : Nat} {k : AccessKind} {x : Unit}
    (h : ((recordAccess b o l k).run m).run = some (.ok (x, m'))) :
    NoRace m b o l k ∧ m' = m.recordAt b o l k := by
  unfold recordAccess at h
  obtain ⟨a, m₁, hg, h₁⟩ := MemM.bind_ok h
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  dsimp only at h₁
  split at h₁
  · exact (MemM.throw_ok h₁).elim
  · rename_i hr
    exact ⟨hr, MemM.set_ok h₁⟩

/-- A successful `recordAccessIn`: race-free unless the block is a `const` global (which records
nothing), and the memory after it is `Mem.readAt`. -/
theorem recordAccessIn_ok {m m' : Mem} {b : BlockId} {blk : Block} {o l : Nat} {k : AccessKind}
    {x : Unit} (h : ((recordAccessIn b blk o l k).run m).run = some (.ok (x, m'))) :
    (blk.kind ≠ .constGlobal → NoRace m b o l k) ∧ m' = m.readAt blk b o l k := by
  cases x; exact recordAccessIn_inv h

theorem loadBytes_ok {m m' : Mem} {p : Ptr} {n a : Nat} {kind : AccessKind} {bs : Array Byte}
    (h : ((loadBytes p n a kind).run m).run = some (.ok (bs, m'))) :
    ∃ b blk o, m.access p n a = pure (b, blk, o) ∧
      (blk.kind ≠ .constGlobal → NoRace m b o n kind) ∧
      bs = blk.bytes.extract o (o + n) ∧ m' = m.readAt blk b o n kind := by
  unfold loadBytes at h
  obtain ⟨a₁, m₁, hg, h₁⟩ := MemM.bind_ok h
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  dsimp only at h₁
  obtain ⟨⟨b, blk, o⟩, m₂, ha, h₂⟩ := MemM.bind_ok h₁
  obtain ⟨ha, rfl⟩ := MemM.lift_ok ha
  dsimp only at h₂
  obtain ⟨_, m₃, hr, h₃⟩ := MemM.bind_ok h₂
  obtain ⟨hnr, rfl⟩ := recordAccessIn_ok hr
  obtain ⟨rfl, rfl⟩ := MemM.pure_ok h₃
  exact ⟨b, blk, o, access_pure ha, hnr, rfl, rfl⟩

theorem load_ok {T : Type} [Enc T] {m m' : Mem} {p : Ptr} {a : Nat} {v : T}
    (h : ((load T a p).run m).run = some (.ok (v, m'))) :
    ∃ b blk o, m.access p (Enc.size T) a = pure (b, blk, o) ∧
      (blk.kind ≠ .constGlobal → NoRace m b o (Enc.size T) .read) ∧
      (decodeLoad m.blocks (blk.bytes.extract o (o + Enc.size T)) : Result T).run = some (.ok v) ∧
      m' = m.readAt blk b o (Enc.size T) .read := by
  unfold load at h
  obtain ⟨bs, m₁, hl, h₁⟩ := MemM.bind_ok h
  obtain ⟨b, blk, o, ha, hnr, rfl, rfl⟩ := loadBytes_ok hl
  obtain ⟨m₂, m₃, hg, h₂⟩ := MemM.bind_ok h₁
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  obtain ⟨hd, rfl⟩ := MemM.lift_ok h₂
  exact ⟨b, blk, o, ha, hnr, Mem.readAt_blocks ▸ hd, rfl⟩

theorem accessW_pure {m : Mem} {p : Ptr} {n a : Nat} {r : BlockId × Block × Nat}
    (h : (m.accessW p n a).run = some (.ok r)) :
    m.access p n a = pure r ∧ r.2.1.kind ≠ .constGlobal := by
  unfold Mem.accessW at h
  rw [ExceptT.run_bind] at h
  match hr : (m.access p n a).run, h with
  | none, h => simp at h
  | some (.error _), h => simp [pure] at h
  | some (.ok r'), h =>
    simp only [bind, Option.bind_some] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw, ExceptT.mk, ExceptT.run] at h
    · rename_i hk
      simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at h
      subst h
      exact ⟨hr, hk⟩

theorem storeBytes_ok {m m' : Mem} {p : Ptr} {a : Nat} {bs : Array Byte} {kind : AccessKind}
    {x : Unit} (h : ((storeBytes p a bs kind).run m).run = some (.ok (x, m'))) :
    ∃ b blk o, m.access p bs.size a = pure (b, blk, o) ∧ blk.kind ≠ .constGlobal ∧
      NoRace m b o bs.size kind ∧ m' = (m.recordAt b o bs.size kind).write b blk o bs := by
  unfold storeBytes at h
  obtain ⟨a₁, m₁, hg, h₁⟩ := MemM.bind_ok h
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  dsimp only at h₁
  obtain ⟨⟨b, blk, o⟩, m₂, ha, h₂⟩ := MemM.bind_ok h₁
  obtain ⟨ha, rfl⟩ := MemM.lift_ok ha
  obtain ⟨hacc, hk⟩ := accessW_pure ha
  dsimp only at h₂
  obtain ⟨_, m₃, hr, h₃⟩ := MemM.bind_ok h₂
  obtain ⟨hnr, rfl⟩ := recordAccess_ok hr
  obtain ⟨a₄, m₄, hg, h₄⟩ := MemM.bind_ok h₃
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  exact ⟨b, blk, o, hacc, hk, hnr, MemM.set_ok h₄⟩


theorem store_ok {T : Type} [Enc T] {m m' : Mem} {p : Ptr} {a : Nat} {v : T} {x : Unit}
    (h : ((store a p v).run m).run = some (.ok (x, m'))) :
    ∃ b blk o, m.access p (Enc.encode v).size a = pure (b, blk, o) ∧ blk.kind ≠ .constGlobal ∧
      m' = (m.recordAt b o (Enc.encode v).size .write).write b blk o (Enc.encode v) := by
  obtain ⟨b, blk, o, ha, hk, -, rfl⟩ := storeBytes_ok h
  exact ⟨b, blk, o, ha, hk, rfl⟩

/-- A store keeps the atomic locations (a step relation such as `FStepIn` may not say so). -/
theorem store_atomics {T : Type} [Enc T] {m m' : Mem} {p : Ptr} {a : Nat} {v : T} {x : Unit}
    (h : ((store a p v).run m).run = some (.ok (x, m'))) : m'.atomics = m.atomics := by
  obtain ⟨b, blk, o, -, -, rfl⟩ := store_ok h
  rfl

theorem storeUndef_ok {T : Type} [Enc T] {m m' : Mem} {p : Ptr} {a : Nat} {x : Unit}
    (h : ((storeUndef T a p).run m).run = some (.ok (x, m'))) :
    ∃ b blk o, m.access p (Enc.size T) a = pure (b, blk, o) ∧ blk.kind ≠ .constGlobal ∧
      m' = (m.recordAt b o (Enc.size T) .write).write b blk o
        (Array.replicate (Enc.size T) .undef) := by
  obtain ⟨b, blk, o, ha, hk, -, rfl⟩ := storeBytes_ok h
  simp only [Array.size_replicate] at ha ⊢
  exact ⟨b, blk, o, ha, hk, rfl⟩

/-- `alloc` under every placement: the new block id, and `Mem.afterAlloc`. -/
theorem alloc_ok {m m' : Mem} {kind : BlockKind} {size align : Nat} {q : Ptr}
    (h : ((alloc kind size align).run m).run = some (.ok (q, m'))) :
    q = ⟨some m.blocks.size, 0⟩ ∧ m' = m.afterAlloc kind size align := by
  unfold alloc at h
  obtain ⟨a₁, m₁, hg, h₁⟩ := MemM.bind_ok h
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  split at h₁
  case isFalse => cases h₁
  obtain ⟨_, m₂, hs, h₂⟩ := MemM.bind_ok h₁
  have := MemM.set_ok hs
  subst this
  obtain ⟨rfl, rfl⟩ := MemM.pure_ok h₂
  exact ⟨rfl, rfl⟩

theorem free_ok {m m' : Mem} {p : Ptr} {x : Unit}
    (h : ((free p).run m).run = some (.ok (x, m'))) :
    ∃ b blk, p.block = some b ∧ m.blocks[b]? = some blk ∧
      m' = m.afterFree b blk := by
  unfold free at h
  obtain ⟨a₁, m₁, hg, h₁⟩ := MemM.bind_ok h
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  split at h₁
  · exact (MemM.throw_ok h₁).elim
  · rename_i b hb
    split at h₁
    · rename_i blk hblk
      split at h₁
      · split at h₁
        · exact (MemM.throw_ok h₁).elim
        · exact ⟨b, blk, hb, hblk, MemM.set_ok h₁⟩
      · exact (MemM.throw_ok h₁).elim
    · exact (MemM.throw_ok h₁).elim

/-! ## RC11 options at an RMW chain

At a location where every message after the first is an RMW of the one before it
(`ALoc.Chain`), an RMW can read only the newest message; a read whose clock is `≥` the newest
message's clock also reads only it. -/

/-- Every message after the first is an RMW of the one before it. -/
def _root_.Zig.ALoc.Chain (l : ALoc) : Prop :=
  ∀ j (h : j + 1 < l.msgs.size), l.msgs[j + 1].rmwOf = some l.msgs[j].id

theorem _root_.Zig.ALoc.hasRmwAfter_chain {l : ALoc} (hc : l.Chain) {p : Nat}
    (hp : p + 1 < l.msgs.size) : l.hasRmwAfter p = true := by
  unfold ALoc.hasRmwAfter
  rw [Array.getElem?_eq_getElem hp, Array.getElem?_eq_getElem (by omega)]
  simp [hc p hp]

theorem _root_.Zig.ALoc.hasRmwAfter_last (l : ALoc) : l.hasRmwAfter (l.msgs.size - 1) = false := by
  unfold ALoc.hasRmwAfter
  by_cases h : l.msgs.size = 0
  · simp [h]
  · rw [Array.getElem?_eq_none (by omega)]

/-- An RMW of the newest message keeps a chain. -/
theorem _root_.Zig.ALoc.Chain.push {l : ALoc} {msg : Msg} (hc : l.Chain) (h0 : 0 < l.msgs.size)
    (hr : msg.rmwOf = some (l.msgs[l.msgs.size - 1]!).id) : ({ l with msgs := l.msgs.push msg }).Chain := by
  intro j hj
  simp only [Array.size_push] at hj
  simp only [Array.getElem_push]
  split
  · split
    · exact hc j (by assumption)
    · omega
  · have : j = l.msgs.size - 1 := by omega
    subst this
    simp only [show l.msgs.size - 1 < l.msgs.size by omega, dite_true]
    rw [hr, getElem!_pos l.msgs _ (by omega)]

theorem _root_.Zig.ALoc.pos_lt {l : ALoc} {id p : Nat} (h : l.pos id = some p) :
    p < l.msgs.size := by
  unfold ALoc.pos at h
  exact (Array.findIdx?_eq_some_iff_getElem.mp h).1

/-- The fold of `floorPos`: at least each index whose message satisfies `P`. -/
theorem foldl_max_ge {α : Type} (P : α → Bool) :
    ∀ (xs : List (α × Nat)) (a₀ j : Nat), (∃ x, (x, j) ∈ xs ∧ P x = true) ∨ j ≤ a₀ →
      j ≤ xs.foldl (fun a (x, i) => if P x then Nat.max a i else a) a₀
  | [], a₀, j, h => by
    rcases h with ⟨x, hx, -⟩ | h
    · simp at hx
    · exact h
  | (y, i) :: xs, a₀, j, h => by
    simp only [List.foldl_cons]
    apply foldl_max_ge P xs
    rcases h with ⟨x, hx, hp⟩ | h
    · rcases List.mem_cons.mp hx with he | hx
      · cases he; right; simp only [hp, ↓reduceIte]; exact Nat.le_max_right _ _
      · exact .inl ⟨x, hx, hp⟩
    · right; split
      · exact Nat.le_trans h (Nat.le_max_left _ _)
      · exact h

/-- The fold of `floorPos`: below a bound of every index. -/
theorem foldl_max_le {α : Type} (P : α → Bool) (N : Nat) :
    ∀ (xs : List (α × Nat)) (a₀ : Nat), a₀ ≤ N → (∀ x i, (x, i) ∈ xs → i ≤ N) →
      xs.foldl (fun a (x, i) => if P x then Nat.max a i else a) a₀ ≤ N
  | [], a₀, h, _ => h
  | (y, i) :: xs, a₀, h, hx => by
    simp only [List.foldl_cons]
    apply foldl_max_le P N xs
    · split
      · exact Nat.max_le.mpr ⟨h, hx y i (by simp)⟩
      · exact h
    · intro x j hj; exact hx x j (by simp [hj])

theorem floorPos_lt {m : Mem} {li : Nat} (h : 0 < (m.atomics[li]!).msgs.size) :
    floorPos m li < (m.atomics[li]!).msgs.size := by
  unfold floorPos
  refine Nat.max_lt.mpr ⟨?_, ?_⟩
  · rw [← Array.foldl_toList]
    have := foldl_max_le (fun x : Msg => VClock.le x.clock (m.clocks[m.current]!))
      ((m.atomics[li]!).msgs.size - 1) (m.atomics[li]!).msgs.zipIdx.toList 0 (Nat.zero_le _)
      (fun x i hx => by
        rw [Array.mem_toList_iff, Array.mem_zipIdx_iff_getElem?] at hx
        have := (Array.getElem?_eq_some_iff.mp hx).1
        omega)
    exact Nat.lt_of_le_of_lt this (Nat.sub_lt h Nat.one_pos)
  · cases hfind : m.seen.find? (fun (t, j, _) => t == m.current && j == li) with
    | none => simpa using h
    | some x =>
      cases hp : (m.atomics[li]!).pos x.2.2 with
      | none => simpa [hp] using h
      | some p => simpa [hp] using ALoc.pos_lt hp

/-- Message `j` happened before the reader: the floor is at least `j`. -/
theorem le_floorPos {m : Mem} {li j : Nat} (hj : j < (m.atomics[li]!).msgs.size)
    (hc : VClock.le ((m.atomics[li]!).msgs[j]).clock (m.clocks[m.current]!) = true) :
    j ≤ floorPos m li := by
  unfold floorPos
  refine Nat.le_trans ?_ (Nat.le_max_left _ _)
  rw [← Array.foldl_toList]
  refine foldl_max_ge (fun x : Msg => VClock.le x.clock (m.clocks[m.current]!)) _ 0 j
    (.inl ⟨(m.atomics[li]!).msgs[j], ?_, hc⟩)
  rw [Array.mem_toList_iff, Array.mem_zipIdx_iff_getElem?]
  exact Array.getElem?_eq_getElem hj


/-- An RMW at a chain reads the newest message only. -/
theorem readOpts_chain {m : Mem} {li : Nat} (h : 0 < (m.atomics[li]!).msgs.size)
    (hc : (m.atomics[li]!).Chain) :
    readOpts m li true = #[(m.atomics[li]!).msgs.size - 1] := by
  have hf := floorPos_lt h
  unfold readOpts
  generalize hk : (m.atomics[li]!).msgs.size - floorPos m li = k
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  apply Array.toList_inj.mp
  simp only [Array.toList_filter, Array.toList_map, Array.toList_range]
  rw [hk, List.range_succ_eq_map, List.map_cons, List.map_map, List.filter_cons]
  simp only [Nat.sub_zero, ALoc.hasRmwAfter_last, Bool.not_false, Bool.not_true, Bool.false_or,
    ↓reduceIte, List.cons.injEq, true_and]
  simp only [List.filter_eq_nil_iff, List.mem_map, List.mem_range,
    Function.comp, Bool.not_eq_true']
  rintro _ ⟨j, hj, rfl⟩
  rw [ALoc.hasRmwAfter_chain hc (p := (m.atomics[li]!).msgs.size - 1 - j.succ) (by omega)]
  simp

/-- A read whose floor is the newest message reads it only. -/
theorem readOpts_floor {m : Mem} {li : Nat} (h : 0 < (m.atomics[li]!).msgs.size)
    (hf : floorPos m li = (m.atomics[li]!).msgs.size - 1) :
    readOpts m li false = #[(m.atomics[li]!).msgs.size - 1] := by
  unfold readOpts
  simp only [hf, show (m.atomics[li]!).msgs.size - ((m.atomics[li]!).msgs.size - 1) = 1 by omega]
  apply Array.toList_inj.mp
  simp


/-! ## The atomic location of an access (`locIdx`) -/

/-- The bytes of block `b` at `o..o+len` (`locIdx`'s `cur`). -/
def curBytes (m : Mem) (b o len : Nat) : Array Byte :=
  ((m.blocks[b]?.map (·.bytes)).getD #[]).extract o (o + len)

/-- The bytes of the newest message of `l` (`locIdx`'s `last`). -/
def ALoc.lastBytes (l : ALoc) : Array Byte := (l.msgs.back?.map (·.bytes)).getD #[]

/-- Every plain write to the bytes `o..o+len` of block `b` happened before `c`: no plain write
event since a message with the clock `c` (`plainSince`). -/
def PlainLe (m : Mem) (b o len : Nat) (c : VClock) : Prop :=
  ∀ e ∈ m.footprint, plainHit b o len e = true → VClock.le e.clock c = true

theorem plainHit_kind {b o len : Nat} {e : FootprintEntry} (h : plainHit b o len e = true) :
    e.kind = .write := by
  unfold plainHit at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.2

theorem plainHit_block {b o len : Nat} {e : FootprintEntry} (h : plainHit b o len e = true) :
    e.block = b := by
  unfold plainHit at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1

/-- A plain write to a byte of `o..o+len` of block `b`: both ranges are nonempty and overlap. -/
theorem plainHit_range {b o len : Nat} {e : FootprintEntry} (h : plainHit b o len e = true) :
    0 < len ∧ 0 < e.len ∧ o < e.off + e.len ∧ e.off < o + len := by
  unfold plainHit at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- An atomic access is not a plain write. -/
theorem plainHit_atomic {b o len : Nat} {e : FootprintEntry} (h : e.kind.isAtomic = true) :
    plainHit b o len e = false := by
  cases hp : plainHit b o len e
  · rfl
  · rw [plainHit_kind hp] at h; cases h

/-- An access to block `b` that is not a write is not a plain write to it. -/
theorem plainHit_false_of {b o len : Nat} {e : FootprintEntry} (h : e.block = b → e.kind ≠ .write) :
    plainHit b o len e = false := by
  cases hp : plainHit b o len e
  · rfl
  · exact absurd (plainHit_kind hp) (h (plainHit_block hp))

theorem plainSince_false {m : Mem} {b o len : Nat} {c : VClock} (h : PlainLe m b o len c) :
    plainSince m b o len c = false := by
  unfold plainSince
  rw [Array.any_eq_false]
  intro i hi hp
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  rw [h _ (Array.getElem_mem hi) hp.1] at hp
  cases hp.2

theorem PlainLe.mono {m : Mem} {b o len : Nat} {c c' : VClock} (h : PlainLe m b o len c)
    (hc : VClock.le c c' = true) : PlainLe m b o len c' :=
  fun e he hh => VClock.le_trans (h e he hh) hc

/-- A memory whose footprint has no new plain write to the bytes keeps `PlainLe`. -/
theorem PlainLe.of_fp {m m' : Mem} {b o len : Nat} {c : VClock} (h : PlainLe m b o len c)
    (hf : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨ plainHit b o len e = false) :
    PlainLe m' b o len c := fun e he hh => by
  rcases hf e he with he | hn
  · exact h e he hh
  · rw [hn] at hh; cases hh

theorem foldl_merge_ge (xs : List FootprintEntry) (c₀ : VClock) :
    VClock.le c₀ (xs.foldl (fun c e => VClock.merge c e.clock) c₀) = true ∧
      ∀ e ∈ xs, VClock.le e.clock (xs.foldl (fun c e => VClock.merge c e.clock) c₀) = true := by
  induction xs generalizing c₀ with
  | nil => exact ⟨VClock.le_refl _, fun e he => by cases he⟩
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih (VClock.merge c₀ x.clock)
    refine ⟨VClock.le_trans (VClock.le_merge_left _ _) h1, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact VClock.le_trans (VClock.le_merge_right _ _) h1
    · exact h2 e he

theorem foldl_merge_le (xs : List FootprintEntry) {c₀ c : VClock} (h₀ : VClock.le c₀ c = true)
    (h : ∀ e ∈ xs, VClock.le e.clock c = true) :
    VClock.le (xs.foldl (fun c e => VClock.merge c e.clock) c₀) c = true := by
  induction xs generalizing c₀ with
  | nil => exact h₀
  | cons x xs ih =>
    exact ih (VClock.merge_le h₀ (h x (List.mem_cons_self ..)))
      (fun e he => h e (List.mem_cons_of_mem _ he))

/-- The clock of a message made from the plain writes is above each of them. -/
theorem plainLe_plainClock (m : Mem) (b o len : Nat) : PlainLe m b o len (plainClock m b o len) := by
  intro e he hh
  unfold plainClock
  rw [← Array.foldl_toList]
  exact (foldl_merge_ge _ _).2 e (Array.mem_toList_iff.mpr (Array.mem_filter.mpr ⟨he, hh⟩))

/-- The clock of the plain writes is below a clock above each of them. -/
theorem plainClock_le_of {m : Mem} {b o len : Nat} {c : VClock} (h : PlainLe m b o len c) :
    VClock.le (plainClock m b o len) c = true := by
  unfold plainClock
  rw [← Array.foldl_toList]
  refine foldl_merge_le _ (VClock.le_default c) fun e he => ?_
  obtain ⟨he, hh⟩ := Array.mem_filter.mp (Array.mem_toList_iff.mp he)
  exact h e he hh

/-- The location exists, its newest message has the block's bytes, and no plain write happened
since it: no change. -/
theorem locIdx_found {m m' : Mem} {b o len i r : Nat}
    (hi : m.atomics.findIdx? (fun l => l.block == b && l.off == o) = some i)
    (hlen : (m.atomics[i]!).len = len)
    (hlast : ALoc.lastBytes (m.atomics[i]!) = curBytes m b o len)
    (hpl : PlainLe m b o len (m.atomics[i]!).lastClock)
    (h : ((locIdx b o len).run m).run = some (.ok (r, m'))) : r = i ∧ m' = m := by
  have hi' := (Array.findIdx?_eq_some_iff_getElem.mp hi).1
  unfold locIdx at h
  obtain ⟨a₁, m₁, hg, h₁⟩ := MemM.bind_ok h
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  simp only [hi] at h₁
  split at h₁
  · rename_i hne; simp [hlen] at hne
  · unfold ALoc.lastBytes curBytes at hlast
    simp only [hlast, beq_self_eq_true, plainSince_false hpl, Bool.not_false, Bool.and_self,
      ↓reduceIte] at h₁
    obtain ⟨_, m₂, hs, h₂⟩ := MemM.bind_ok h₁
    have := MemM.set_ok hs
    subst this
    obtain ⟨rfl, rfl⟩ := MemM.pure_ok h₂
    refine ⟨rfl, ?_⟩
    have e : m₁.atomics.setIfInBounds r
        { block := m₁.atomics[r]!.block, off := m₁.atomics[r]!.off, len := m₁.atomics[r]!.len,
          msgs := m₁.atomics[r]!.msgs } = m₁.atomics := by
      apply Array.ext (by simp)
      intro j h1 h2
      rw [Array.getElem_setIfInBounds h2]
      split
      · subst_vars; rw [getElem!_pos m₁.atomics _ h2]
      · rfl
    simp only [Array.set!_eq_setIfInBounds, e]

/-- No location overlaps the bytes `o..o+len` of block `b`: every overlapping one would start at
`o`, and none does. -/
theorem noOverlap_of_only {m : Mem} {b o len : Nat}
    (hi : m.atomics.findIdx? (fun l => l.block == b && l.off == o) = none)
    (honly : ∀ l ∈ m.atomics, l.block = b → l.off < o + len → o < l.off + l.len → l.off = o) :
    ∀ l ∈ m.atomics, l.block = b → o < l.off + l.len → l.off < o + len → False := by
  intro l hl hb h1 h2
  have := Array.findIdx?_eq_none_iff.mp hi l hl
  simp [hb, honly l hl hb h2 h1] at this

/-- The first atomic op at `(b, o)`, where no location overlaps the bytes: a new location, with
the block's bytes as its first message. -/
theorem locIdx_new {m m' : Mem} {b o len r : Nat}
    (hi : m.atomics.findIdx? (fun l => l.block == b && l.off == o) = none)
    (hno : ∀ l ∈ m.atomics, l.block = b → o < l.off + l.len → l.off < o + len → False)
    (h : ((locIdx b o len).run m).run = some (.ok (r, m'))) :
    r = m.atomics.size ∧ m' = { m with
      atomics := m.atomics.push
        { block := b, off := o, len := len,
          msgs := #[{ id := m.nextMsg, bytes := curBytes m b o len,
                      clock := plainClock m b o len, relClock := #[] }] },
      nextMsg := m.nextMsg + 1 } := by
  unfold locIdx at h
  obtain ⟨a₁, m₁, hg, h₁⟩ := MemM.bind_ok h
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  simp only [hi] at h₁
  split at h₁
  · rename_i hc
    obtain ⟨l, hl, hc⟩ := Array.any_eq_true'.mp hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    exact (hno l hl hc.1.1 hc.1.2 hc.2).elim
  · obtain ⟨_, m₂, hs, h₂⟩ := MemM.bind_ok h₁
    have := MemM.set_ok hs
    subst this
    obtain ⟨rfl, rfl⟩ := MemM.pure_ok h₂
    exact ⟨rfl, rfl⟩


/-- The first message of a new location at `(b, o)`: the block's bytes (`locIdx`). -/
def firstMsg (m : Mem) (b o len : Nat) : Msg :=
  { id := m.nextMsg, bytes := curBytes m b o len, clock := plainClock m b o len, relClock := #[] }

/-- The location that the first atomic op at `(b, o)` makes (`locIdx`). -/
def firstLoc (m : Mem) (b o len : Nat) : ALoc :=
  { block := b, off := o, len, msgs := #[firstMsg m b o len] }

/-- An atomic op at `(b, o)`, when the memory has no atomic location, or only `l` at `(b, o)`
whose newest message has the block's bytes: location 0. The op changes only `atomics` (one
location: `l`, or `firstLoc`) and `nextMsg`. -/
theorem locIdx_single {m m₁ : Mem} {b o len li : Nat}
    (h0 : m.atomics = #[] ∨ ∃ l, m.atomics = #[l] ∧ l.block = b ∧ l.off = o ∧ l.len = len ∧
      ALoc.lastBytes l = curBytes m b o len ∧ PlainLe m b o len l.lastClock)
    (h : ((locIdx b o len).run m).run = some (.ok (li, m₁))) :
    li = 0 ∧ ∃ l k, m₁ = { m with atomics := #[l], nextMsg := k } ∧
      ((m.atomics = #[] ∧ l = firstLoc m b o len) ∨ m.atomics = #[l]) := by
  rcases h0 with ha | ⟨l, ha, hlb, hlo, hll, hlast, hpl⟩
  · obtain ⟨rfl, rfl⟩ := locIdx_new (by rw [ha]; simp) (by rw [ha]; simp) h
    exact ⟨by rw [ha]; rfl, firstLoc m b o len, m.nextMsg + 1, by rw [ha]; rfl, .inl ⟨ha, rfl⟩⟩
  · have hfind : m.atomics.findIdx? (fun l => l.block == b && l.off == o) = some 0 := by
      rw [ha]; simp [hlb, hlo]
    have hl0 : m.atomics[0]! = l := by rw [ha]; rfl
    obtain ⟨rfl, hm⟩ := locIdx_found hfind (by rw [hl0]; exact hll) (by rw [hl0]; exact hlast)
      (by rw [hl0]; exact hpl) h
    refine ⟨rfl, l, m.nextMsg, ?_, .inr ha⟩
    rw [hm]
    cases m
    simp only at ha
    subst ha
    rfl

/-! ## Atomic ops, from their result -/

/-- `acquireClock c` on `m`. -/
def acqM (m : Mem) (c : VClock) : Mem :=
  { m with clocks := m.clocks.set! m.current (VClock.merge (m.clocks[m.current]!) c) }

/-- `insertMsg li p msg` on `m`. -/
def insertM (m : Mem) (li p : Nat) (msg : Msg) : Mem :=
  let l := m.atomics[li]!
  let m' := { m with atomics := m.atomics.set! li { l with msgs := l.msgs.insertIdxIfInBounds p msg },
                     nextMsg := m.nextMsg + 1 }
  if p == l.msgs.size then
    match m'.blocks[l.block]? with
    | some blk => { m' with blocks := m'.blocks.set! l.block { blk with bytes := writeBytes blk.bytes l.off msg.bytes } }
    | none => m'
  else m'

/-- `observe li id` on `m`. -/
def observeM (m : Mem) (li id : Nat) : Mem :=
  { m with seen := (m.seen.filter fun (t, j, _) => !(t == m.current && j == li)).push (m.current, li, id) }

/-- The message that an RMW writes (`rmwWrite`). -/
def rmwMsg {n : Nat} (m : Mem) (ord : AtomicOrder) (rd : Msg) (new : BitVec n) : Msg :=
  let cl := m.clocks[m.current]!
  { id := m.nextMsg, bytes := padTo (intSize n) (intBytes new), clock := cl,
    relClock := (if ord.isRel then VClock.merge rd.relClock cl else rd.relClock), rmwOf := some rd.id,
    writer := some m.current, sc := ord.isSc, dirty := !m.onSc m.current }

/-- `rmwWrite li pos ord rd new` on `m`. -/
def rmwM {n : Nat} (m : Mem) (li pos : Nat) (ord : AtomicOrder) (rd : Msg) (new : BitVec n) : Mem :=
  let m₁ := m.leaveSc (m.weakRead ord rd)
  let m₂ := if ord.isAcq then acqM m₁ rd.relClock else m₁
  observeM (insertM m₂ li (pos + 1) (rmwMsg m₂ ord rd new)) li m₂.nextMsg

/-- The message that an RMW of the bytes `bs` writes (`rmwWriteOf`). -/
def rmwMsgB (m : Mem) (ord : AtomicOrder) (rd : Msg) (bs : Array Byte) : Msg :=
  let cl := m.clocks[m.current]!
  { id := m.nextMsg, bytes := bs, clock := cl,
    relClock := (if ord.isRel then VClock.merge rd.relClock cl else rd.relClock), rmwOf := some rd.id,
    writer := some m.current, sc := ord.isSc, dirty := !m.onSc m.current }

/-- `rmwWriteOf li pos ord rd bs` on `m`. -/
def rmwMB (m : Mem) (li pos : Nat) (ord : AtomicOrder) (rd : Msg) (bs : Array Byte) : Mem :=
  let m₁ := m.leaveSc (m.weakRead ord rd)
  let m₂ := if ord.isAcq then acqM m₁ rd.relClock else m₁
  observeM (insertM m₂ li (pos + 1) (rmwMsgB m₂ ord rd bs)) li m₂.nextMsg

theorem rmwMsg_eq_B {n : Nat} (m : Mem) (ord : AtomicOrder) (rd : Msg) (new : BitVec n) :
    rmwMsg m ord rd new = rmwMsgB m ord rd (padTo (intSize n) (intBytes new)) := rfl

theorem rmwM_eq_B {n : Nat} (m : Mem) (li pos : Nat) (ord : AtomicOrder) (rd : Msg)
    (new : BitVec n) : rmwM m li pos ord rd new = rmwMB m li pos ord rd (padTo (intSize n) (intBytes new)) :=
  rfl

/-- An atomic read of message `msg` of location `li` on `m` (`atomicLoadAt` after `loadPrep`). -/
def loadM (m : Mem) (li : Nat) (ord : AtomicOrder) (msg : Msg) : Mem :=
  let m₂ := (observeM m li msg.id).leaveSc (m.weakRead ord msg)
  if ord.isAcq then acqM m₂ msg.relClock else m₂

theorem insertIdxIfInBounds_size_self {α : Type} (xs : Array α) (v : α) :
    xs.insertIdxIfInBounds xs.size v = xs.push v := by
  simp [Array.insertIdxIfInBounds, Array.insertIdx_size_self]

/-- An RMW's bytes read back as its value. -/
theorem intOfBytes_rmw {n : Nat} [LawfulEnc (BitVec n)] (v : BitVec n) :
    (intOfBytes n (padTo (intSize n) (intBytes v))).run = some (.ok v) :=
  congrArg ExceptT.run (LawfulEnc.decode_encode (α := BitVec n) v)

/-- An insert at the end: the location has one more message, and the block has its bytes. -/
theorem insertM_last {m : Mem} {li : Nat} {msg : Msg} {blk : Block}
    (hb : m.blocks[(m.atomics[li]!).block]? = some blk) :
    insertM m li (m.atomics[li]!).msgs.size msg = { m with
      atomics := m.atomics.set! li
        { m.atomics[li]! with msgs := (m.atomics[li]!).msgs.push msg },
      nextMsg := m.nextMsg + 1,
      blocks := m.blocks.set! (m.atomics[li]!).block
        { blk with bytes := writeBytes blk.bytes (m.atomics[li]!).off msg.bytes } } := by
  unfold insertM
  simp [insertIdxIfInBounds_size_self, hb]

theorem modify_ok {f : Mem → Mem} {m m' : Mem} {x : PUnit}
    (h : ((modify f : MemM PUnit).run m).run = some (.ok (x, m'))) : m' = f m := by
  simp [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run, pure,
    ExceptT.pure, ExceptT.mk, ExceptT.run] at h
  exact h.symm

/-- A step that leaves the SC order if `g` of the memory, then `k`: `k` runs from the memory that
left it. -/
theorem MemM.leaveScIf_run {β : Type} {g : Mem → Bool} {k : MemM β} {m : Mem} :
    (do leaveScIf (g (← get)); k : MemM β).run m = k.run (m.leaveSc (g m)) := rfl

/-- A read of a message, then `k`: `k` runs from the memory after the read. -/
theorem MemM.readMsg_run {β : Type} {li : Nat} {ord : AtomicOrder} {rd : Msg} {k : MemM β}
    {m : Mem} : (do readMsg li ord rd; k : MemM β).run m = k.run (loadM m li ord rd) := by
  unfold loadM; cases h : ord.isAcq <;> simp only [readMsg, h] <;> rfl

theorem loadPrep_ok {n : Nat} {ord : AtomicOrder} {align : Nat} {p : Ptr} {rmw : Bool}
    {m m' : Mem} {li : Nat} {opts : Array Nat}
    (h : ((loadPrep n ord align p rmw).run m).run = some (.ok ((li, opts), m'))) :
    ∃ b blk o, (if rmw then m.accessW p (intSize n) align else m.access p (intSize n) align) =
        pure (b, blk, o) ∧
      NoRace m b o (intSize n) (if rmw then .atomicWrite else .atomicRead) ∧
      ((locIdx b o (intSize n)).run
        (m.recordAt b o (intSize n) (if rmw then .atomicWrite else .atomicRead))).run =
        some (.ok (li, m')) ∧
      opts = loadOpts m' li ord rmw := by
  unfold loadPrep at h
  cases rmw <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
  · obtain ⟨a₁, m₁, hg, h₁⟩ := MemM.bind_ok h
    obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
    try dsimp only at h₁
    obtain ⟨⟨b, blk, o⟩, m₂, ha, h₂⟩ := MemM.bind_ok h₁
    obtain ⟨ha, rfl⟩ := MemM.lift_ok ha
    try dsimp only at h₂
    obtain ⟨_, m₃, hr, h₃⟩ := MemM.bind_ok h₂
    obtain ⟨hnr, rfl⟩ := recordAccess_ok hr
    obtain ⟨li', m₄, hl, h₄⟩ := MemM.bind_ok h₃
    obtain ⟨a₅, m₅, hg, h₅⟩ := MemM.bind_ok h₄
    obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
    obtain ⟨he, rfl⟩ := MemM.pure_ok h₅
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨b, blk, o, ha, hnr, hl, rfl⟩



theorem rmwWriteOf_ok {li pos : Nat} {ord : AtomicOrder} {rd : Msg} {bs : Array Byte}
    {m m' : Mem} {x : Unit}
    (h : ((rmwWriteOf li pos ord rd bs).run m).run = some (.ok (x, m'))) :
    m' = rmwMB m li pos ord rd bs := by
  unfold rmwWriteOf at h
  unfold rmwMB
  rw [MemM.leaveScIf_run] at h
  cases hq : ord.isAcq <;> simp only [hq, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · obtain ⟨a₂, m₂, hg, h₂⟩ := MemM.bind_ok h
    obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
    obtain ⟨_, m₃, hi, h₃⟩ := MemM.bind_ok h₂
    have := modify_ok hi
    subst this
    exact modify_ok h₃
  · obtain ⟨_, m₁, ha, h₁⟩ := MemM.bind_ok h
    have := modify_ok ha
    subst this
    obtain ⟨a₂, m₂, hg, h₂⟩ := MemM.bind_ok h₁
    obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
    obtain ⟨_, m₃, hi, h₃⟩ := MemM.bind_ok h₂
    have := modify_ok hi
    subst this
    exact modify_ok h₃

theorem rmwWrite_ok {n : Nat} {li pos : Nat} {ord : AtomicOrder} {rd : Msg} {new : BitVec n}
    {m m' : Mem} {x : Unit}
    (h : ((rmwWrite li pos ord rd new).run m).run = some (.ok (x, m'))) :
    m' = rmwM m li pos ord rd new :=
  rmwWriteOf_ok h

theorem atomicRmwAt_ok {n c : Nat} {op : RmwOp} {signed : Bool} {ord : AtomicOrder} {align : Nat}
    {p : Ptr} {v old : BitVec n} {m m' : Mem}
    (h : ((atomicRmwAt c op signed ord align p v).run m).run = some (.ok (old, m'))) :
    ∃ b blk o li m₁ pos, m.accessW p (intSize n) align = pure (b, blk, o) ∧
      NoRace m b o (intSize n) .atomicWrite ∧
      ((locIdx b o (intSize n)).run (m.recordAt b o (intSize n) .atomicWrite)).run =
        some (.ok (li, m₁)) ∧
      (loadOpts m₁ li ord true)[c]? = some pos ∧
      (intOfBytes n ((m₁.atomics[li]!).msgs[pos]!).bytes).run = some (.ok old) ∧
      m' = rmwM m₁ li pos ord ((m₁.atomics[li]!).msgs[pos]!) (op.apply signed old v) := by
  unfold atomicRmwAt at h
  obtain ⟨⟨li, opts⟩, m₁, hp, h₁⟩ := MemM.bind_ok h
  obtain ⟨b, blk, o, ha, hnr, hl, rfl⟩ := loadPrep_ok hp
  simp only [↓reduceIte] at ha hnr hl
  refine ⟨b, blk, o, li, m₁, ?_⟩
  dsimp only at h₁
  split at h₁
  · rename_i pos hpos
    obtain ⟨a₂, m₂, hg, h₂⟩ := MemM.bind_ok h₁
    obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
    obtain ⟨old', m₃, hd, h₃⟩ := MemM.bind_ok h₂
    obtain ⟨hd, rfl⟩ := MemM.lift_ok hd
    obtain ⟨_, m₄, hw, h₄⟩ := MemM.bind_ok h₃
    obtain ⟨rfl, rfl⟩ := MemM.pure_ok h₄
    exact ⟨pos, ha, hnr, hl, hpos, hd, rmwWrite_ok hw⟩
  · exact (MemM.throw_ok h₁).elim

theorem atomicLoadAt_ok {n c : Nat} {ord : AtomicOrder} {align : Nat} {p : Ptr} {v : BitVec n}
    {m m' : Mem} (h : ((atomicLoadAt c ord align p).run m).run = some (.ok (v, m'))) :
    ∃ b blk o li m₁ pos, m.access p (intSize n) align = pure (b, blk, o) ∧
      NoRace m b o (intSize n) .atomicRead ∧
      ((locIdx b o (intSize n)).run (m.recordAt b o (intSize n) .atomicRead)).run =
        some (.ok (li, m₁)) ∧
      (loadOpts m₁ li ord false)[c]? = some pos ∧
      (intOfBytes n ((m₁.atomics[li]!).msgs[pos]!).bytes).run = some (.ok v) ∧
      m' = loadM m₁ li ord ((m₁.atomics[li]!).msgs[pos]!) := by
  unfold atomicLoadAt at h
  obtain ⟨⟨li, opts⟩, m₁, hp, h₁⟩ := MemM.bind_ok h
  obtain ⟨b, blk, o, ha, hnr, hl, rfl⟩ := loadPrep_ok hp
  simp only [Bool.false_eq_true, ↓reduceIte] at ha hnr hl
  refine ⟨b, blk, o, li, m₁, ?_⟩
  dsimp only at h₁
  split at h₁
  · rename_i pos hpos
    refine ⟨pos, ha, hnr, hl, hpos, ?_⟩
    obtain ⟨a₂, m₂, hg, h₂⟩ := MemM.bind_ok h₁
    obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
    rw [MemM.readMsg_run] at h₂
    obtain ⟨hd, rfl⟩ := MemM.lift_ok h₂
    exact ⟨hd, rfl⟩
  · exact (MemM.throw_ok h₁).elim


/-- The options of a `cmpxchg` (`casPrep`): the messages that a read can read, without one that
has the value `expected` and an RMW after it, within the read floor of the order that the read has
(the success order for the value `expected`). -/
def casOpts {n : Nat} (m : Mem) (li : Nat) (succ fail : AtomicOrder) (expected : BitVec n) :
    Array Nat :=
  casStrongOpts m li succ fail expected (readOpts m li false)

theorem casReadPrep_ok {n align : Nat} {p : Ptr} {m m' : Mem} {li : Nat}
    {opts : Array Nat}
    (h : ((casReadPrep n align p).run m).run = some (.ok ((li, opts), m'))) :
    ∃ b blk o, m.accessW p (intSize n) align = pure (b, blk, o) ∧
      NoRace m b o (intSize n) .atomicRead ∧
      ((locIdx b o (intSize n)).run (m.recordAt b o (intSize n) .atomicRead)).run =
        some (.ok (li, m')) ∧
      opts = readOpts m' li false := by
  unfold casReadPrep at h
  obtain ⟨a₁, m₁, hg, h₁⟩ := MemM.bind_ok h
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  obtain ⟨⟨b, blk, o⟩, m₂, ha, h₂⟩ := MemM.bind_ok h₁
  obtain ⟨ha, rfl⟩ := MemM.lift_ok ha
  dsimp only at h₂
  obtain ⟨_, m₃, hr, h₃⟩ := MemM.bind_ok h₂
  obtain ⟨hnr, rfl⟩ := recordAccess_ok hr
  obtain ⟨li', m₄, hl, h₄⟩ := MemM.bind_ok h₃
  obtain ⟨a₅, m₅, hg, h₅⟩ := MemM.bind_ok h₄
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  obtain ⟨he, rfl⟩ := MemM.pure_ok h₅
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨b, blk, o, ha, hnr, hl, rfl⟩

theorem casPrep_ok {n align : Nat} {succ fail : AtomicOrder} {p : Ptr} {expected : BitVec n} {m m' : Mem} {li : Nat}
    {opts : Array Nat}
    (h : ((casPrep n succ fail align p expected).run m).run = some (.ok ((li, opts), m'))) :
    ∃ b blk o, m.accessW p (intSize n) align = pure (b, blk, o) ∧
      NoRace m b o (intSize n) .atomicRead ∧
      ((locIdx b o (intSize n)).run (m.recordAt b o (intSize n) .atomicRead)).run =
        some (.ok (li, m')) ∧
      opts = casOpts m' li succ fail expected := by
  unfold casPrep at h
  obtain ⟨⟨li₁, readable⟩, m₁, hp, h₁⟩ := MemM.bind_ok h
  obtain ⟨b, blk, o, ha, hnr, hl, rfl⟩ := casReadPrep_ok hp
  obtain ⟨a, m₂, hg, h₂⟩ := MemM.bind_ok h₁
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  obtain ⟨he, rfl⟩ := MemM.pure_ok h₂
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨b, blk, o, ha, hnr, hl, rfl⟩

/-- A mixed-size access that retires locations changes only `atomics`, `seen` and `nextMsg`. -/
theorem retireAt_updates {m m' : Mem} {b o len li : Nat}
    (h : ((retireAt b o len).run m).run = some (.ok (li, m'))) :
    ∃ a s next, m' = { m with atomics := a, seen := s, nextMsg := next } := by
  unfold retireAt at h
  obtain ⟨_, _, hg, h1⟩ := MemM.bind_ok h
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  dsimp only at h1
  split at h1
  · exact (MemM.throw_ok h1).elim
  · obtain ⟨_, _, hs, h2⟩ := MemM.bind_ok h1
    have := MemM.set_ok hs
    subst this
    obtain ⟨rfl, rfl⟩ := MemM.pure_ok h2
    exact ⟨_, _, _, rfl⟩

theorem locIdx_updates {m m' : Mem} {b o len li : Nat}
    (h : ((locIdx b o len).run m).run = some (.ok (li, m'))) :
    ∃ a s next, m' = { m with atomics := a, seen := s, nextMsg := next } := by
  unfold locIdx at h
  obtain ⟨_, _, hg, h1⟩ := MemM.bind_ok h
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  split at h1
  · dsimp only at h1
    split at h1
    · exact retireAt_updates h1
    · obtain ⟨_, _, hs, h2⟩ := MemM.bind_ok h1
      have := MemM.set_ok hs
      subst this
      obtain ⟨rfl, rfl⟩ := MemM.pure_ok h2
      exact ⟨_, _, _, rfl⟩
  · dsimp only at h1
    split at h1
    · exact retireAt_updates h1
    · obtain ⟨_, _, hs, h2⟩ := MemM.bind_ok h1
      have := MemM.set_ok hs
      subst this
      obtain ⟨rfl, rfl⟩ := MemM.pure_ok h2
      exact ⟨_, _, _, rfl⟩

theorem casMarkWrite_ok {n align : Nat} {p : Ptr} {m m₁ m₂ : Mem} {b o li : Nat} {blk : Block}
    (ha : m.accessW p (intSize n) align = pure (b, blk, o))
    (hl : ((locIdx b o (intSize n)).run (m.recordAt b o (intSize n) .atomicRead)).run =
      some (.ok (li, m₁)))
    (h : ((casMarkWrite n align p).run m₁).run = some (.ok ((), m₂))) :
    NoRace m₁ b o (intSize n) .atomicWrite ∧ m₂ = m₁.recordAt b o (intSize n) .atomicWrite := by
  obtain ⟨a, sn, next, hmem⟩ := locIdx_updates hl
  have ha₁ : m₁.accessW p (intSize n) align = pure (b, blk, o) := by
    rw [hmem]; exact ha
  unfold casMarkWrite at h
  obtain ⟨_, _, hg, h1⟩ := MemM.bind_ok h
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  obtain ⟨r, _, hac, h2⟩ := MemM.bind_ok h1
  obtain ⟨hac, rfl⟩ := MemM.lift_ok hac
  rw [ha₁] at hac
  change some (Except.ok (ε := Error) (b, blk, o)) = some (Except.ok r) at hac
  cases Option.some.inj hac

  exact recordAccess_ok h2

/-- A `cmpxchg` that read message `pos` (with the value `old`) of location `li`: on success
(`old = expected`) an RMW, else a read with the failure order. -/
theorem cmpxchgAt_ok {n c : Nat} {succ fail : AtomicOrder} {align : Nat} {p : Ptr}
    {expected new : BitVec n} {r : Option (BitVec n)} {m m' : Mem}
    (h : ((cmpxchgAt c succ fail align p expected new).run m).run = some (.ok (r, m'))) :
    ∃ b blk o li m₁ pos old, m.accessW p (intSize n) align = pure (b, blk, o) ∧
      NoRace m b o (intSize n) .atomicRead ∧
      ((locIdx b o (intSize n)).run (m.recordAt b o (intSize n) .atomicRead)).run =
        some (.ok (li, m₁)) ∧
      (casOpts m₁ li succ fail expected)[c]? = some pos ∧
      (intOfBytes n ((m₁.atomics[li]!).msgs[pos]!).bytes).run = some (.ok old) ∧
      ((old = expected ∧ r = none ∧ NoRace m₁ b o (intSize n) .atomicWrite ∧
          m' = rmwM (m₁.recordAt b o (intSize n) .atomicWrite) li pos succ
            ((m₁.atomics[li]!).msgs[pos]!) new) ∨
       (old ≠ expected ∧ r = some old ∧ m' = loadM m₁ li fail ((m₁.atomics[li]!).msgs[pos]!))) := by
  unfold cmpxchgAt at h
  obtain ⟨⟨li, opts⟩, m₁, hp, h₁⟩ := MemM.bind_ok h
  obtain ⟨b, blk, o, ha, hnr, hl, rfl⟩ := casPrep_ok hp
  refine ⟨b, blk, o, li, m₁, ?_⟩
  dsimp only at h₁
  split at h₁
  · rename_i pos hpos
    obtain ⟨a₂, m₂, hg, h₂⟩ := MemM.bind_ok h₁
    obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
    obtain ⟨old, m₃, hd, h₃⟩ := MemM.bind_ok h₂
    obtain ⟨hd, rfl⟩ := MemM.lift_ok hd
    refine ⟨pos, old, ha, hnr, hl, hpos, hd, ?_⟩
    split at h₃
    · rename_i he
      obtain ⟨_, m₄, hm, h₄⟩ := MemM.bind_ok h₃
      obtain ⟨hnw, rfl⟩ := casMarkWrite_ok ha hl hm
      obtain ⟨_, m₅, hw, h₅⟩ := MemM.bind_ok h₄
      obtain ⟨rfl, rfl⟩ := MemM.pure_ok h₅
      exact .inl ⟨he, rfl, hnw, rmwWrite_ok hw⟩
    · rename_i he
      rw [MemM.readMsg_run] at h₃
      obtain ⟨rfl, rfl⟩ := MemM.pure_ok h₃
      exact .inr ⟨he, rfl, rfl⟩
  · exact (MemM.throw_ok h₁).elim

/-- One try of `os_unfair_lock` (`Thread.unfairTryAt`) that read message `pos` of location `li`:
on a free word (`word0`) an acquire RMW that writes the lock's handle bytes (`unfairHeld`), else
(the bytes are `unfairHeld`) a relaxed read. -/
theorem unfairTryAt_ok {c : Nat} {p : Ptr} {r : Bool} {m m' : Mem}
    (h : ((Thread.unfairTryAt c p).run m).run = some (.ok (r, m'))) :
    ∃ b blk o li m₁ pos, m.accessW p (intSize 32) 4 = pure (b, blk, o) ∧
      NoRace m b o (intSize 32) .atomicRead ∧
      ((locIdx b o (intSize 32)).run (m.recordAt b o (intSize 32) .atomicRead)).run =
        some (.ok (li, m₁)) ∧
      (casOpts m₁ li .acquire .relaxed (0 : BitVec 32))[c]? = some pos ∧
      ((word0 ((m₁.atomics[li]!).msgs[pos]!).bytes = true ∧ r = true ∧
          NoRace m₁ b o (intSize 32) .atomicWrite ∧
          m' = rmwMB (m₁.recordAt b o (intSize 32) .atomicWrite) li pos .acquire
            ((m₁.atomics[li]!).msgs[pos]!) unfairHeld) ∨
       (((m₁.atomics[li]!).msgs[pos]!).bytes = unfairHeld ∧ r = false ∧
          m' = loadM m₁ li .relaxed ((m₁.atomics[li]!).msgs[pos]!))) := by
  unfold Thread.unfairTryAt at h
  obtain ⟨⟨li, opts⟩, m₁, hp, h₁⟩ := MemM.bind_ok h
  obtain ⟨b, blk, o, ha, hnr, hl, rfl⟩ := casPrep_ok hp
  refine ⟨b, blk, o, li, m₁, ?_⟩
  dsimp only at h₁
  split at h₁
  · rename_i pos hpos
    obtain ⟨a₂, m₂, hg, h₂⟩ := MemM.bind_ok h₁
    obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
    refine ⟨pos, ha, hnr, hl, hpos, ?_⟩
    split at h₂
    · rename_i he
      obtain ⟨_, m₄, hm, h₄⟩ := MemM.bind_ok h₂
      obtain ⟨hnw, rfl⟩ := casMarkWrite_ok ha hl hm
      obtain ⟨_, m₅, hw, h₅⟩ := MemM.bind_ok h₄
      obtain ⟨rfl, rfl⟩ := MemM.pure_ok h₅
      exact .inl ⟨he, rfl, hnw, rmwWriteOf_ok hw⟩
    · split at h₂
      · rename_i he
        rw [MemM.readMsg_run] at h₂
        obtain ⟨rfl, rfl⟩ := MemM.pure_ok h₂
        exact .inr ⟨by simpa using he, rfl, rfl⟩
      · exact (MemM.throw_ok h₂).elim
  · exact (MemM.throw_ok h₁).elim

/-- The release of `os_unfair_lock_unlock` (`Thread.unfairReleaseAt`) that read message `pos` of
location `li`: its bytes are the lock's handle bytes, and it writes `0` with a release RMW. -/
theorem unfairReleaseAt_ok {c : Nat} {p : Ptr} {m m' : Mem} {x : Unit}
    (h : ((Thread.unfairReleaseAt c p).run m).run = some (.ok (x, m'))) :
    ∃ b blk o li m₁ pos, m.accessW p (intSize 32) 4 = pure (b, blk, o) ∧
      NoRace m b o (intSize 32) .atomicWrite ∧
      ((locIdx b o (intSize 32)).run (m.recordAt b o (intSize 32) .atomicWrite)).run =
        some (.ok (li, m₁)) ∧
      (loadOpts m₁ li .release true)[c]? = some pos ∧
      ((m₁.atomics[li]!).msgs[pos]!).bytes = unfairHeld ∧
      m' = rmwM m₁ li pos .release ((m₁.atomics[li]!).msgs[pos]!) (0 : BitVec 32) := by
  unfold Thread.unfairReleaseAt at h
  obtain ⟨⟨li, opts⟩, m₁, hp, h₁⟩ := MemM.bind_ok h
  obtain ⟨b, blk, o, ha, hnr, hl, rfl⟩ := loadPrep_ok hp
  simp only [↓reduceIte] at ha hnr hl
  refine ⟨b, blk, o, li, m₁, ?_⟩
  dsimp only at h₁
  split at h₁
  · rename_i pos hpos
    obtain ⟨a₂, m₂, hg, h₂⟩ := MemM.bind_ok h₁
    obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
    split at h₂
    · rename_i he
      exact ⟨pos, ha, hnr, hl, hpos, by simpa using he, rmwWrite_ok h₂⟩
    · obtain ⟨_, _, hth, _⟩ := MemM.bind_ok h₂
      exact (MemM.throw_ok hth).elim
  · exact (MemM.throw_ok h₁).elim

/-- A position that a read can read is a message. -/
theorem readOpts_lt {m : Mem} {li : Nat} {rmw : Bool} {c pos : Nat}
    (h : (readOpts m li rmw)[c]? = some pos) : pos < (m.atomics[li]!).msgs.size := by
  have hm := Array.mem_of_getElem? h
  unfold readOpts at hm
  simp only [Array.mem_filter, Array.mem_map, Array.mem_range] at hm
  obtain ⟨⟨k, hk, rfl⟩, -⟩ := hm
  omega

/-! ### The SC floors

A floor filters the options (`loadOpts`, `storeSlots`): every option is one without the floor, at
some index, and the newest one always stays. -/

theorem mem_filter_getElem? {α : Type} {P : α → Bool} {xs : Array α} {c : Nat} {x : α}
    (h : (xs.filter P)[c]? = some x) : ∃ j : Nat, xs[j]? = some x :=
  Array.mem_iff_getElem?.mp (Array.mem_filter.mp (Array.mem_of_getElem? h)).1

theorem filter_zero {α : Type} {P : α → Bool} {xs : Array α} {x : α} (h : xs[0]? = some x)
    (hx : P x = true) : (xs.filter P)[0]? = some x := by
  rw [← Array.getElem?_toList] at h ⊢
  rw [Array.toList_filter]
  cases hl : xs.toList with
  | nil => rw [hl] at h; cases h
  | cons y ys =>
    rw [hl] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [List.filter_cons, hx]

/-- The newest `seq_cst` message is a message of the location. -/
theorem _root_.Zig.ALoc.lastSc_lt {l : ALoc} {s : Nat} (h : l.lastSc = some s) :
    s < l.msgs.size := by
  have aux : ∀ (xs : List (Msg × Nat)) (a : Option Nat),
      xs.foldl (fun a (x, i) => if x.sc then some i else a) a = some s →
        a = some s ∨ ∃ x, (x, s) ∈ xs := by
    intro xs
    induction xs with
    | nil => exact fun a h => .inl h
    | cons y ys ih =>
      intro a h
      rcases ih _ h with h | ⟨x, hx⟩
      · dsimp only at h
        split at h
        · cases h; exact .inr ⟨y.1, List.mem_cons_self⟩
        · exact .inl h
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx⟩
  unfold ALoc.lastSc at h
  rw [← Array.foldl_toList] at h
  rcases aux _ _ h with h | ⟨x, hx⟩
  · cases h
  · rw [Array.mem_toList_iff, Array.mem_zipIdx_iff_getElem?] at hx
    exact (Array.getElem?_eq_some_iff.mp hx).1

/-- The newest message is within every read floor. -/
theorem scReadOk_newest {m : Mem} {li : Nat} {ord : AtomicOrder} :
    m.scReadOk li ord ((m.atomics[li]!).msgs.size - 1) = true := by
  unfold Mem.scReadOk
  cases hs : (m.atomics[li]!).lastSc with
  | none => simp [hs]
  | some s =>
    have := ALoc.lastSc_lt hs
    simp [hs, show s ≤ (m.atomics[li]!).msgs.size - 1 by omega]

/-- The end is within every write floor. -/
theorem scSlotOk_end {m : Mem} {li : Nat} {ord : AtomicOrder} :
    m.scSlotOk li ord (m.atomics[li]!).msgs.size = true := by
  unfold Mem.scSlotOk
  cases hs : (m.atomics[li]!).lastSc with
  | none => simp [hs]
  | some s => simp [hs, ALoc.lastSc_lt hs]

theorem loadOpts_read {m : Mem} {li : Nat} {ord : AtomicOrder} {rmw : Bool} {c pos : Nat}
    (h : (loadOpts m li ord rmw)[c]? = some pos) : ∃ j : Nat, (readOpts m li rmw)[j]? = some pos :=
  mem_filter_getElem? h

theorem loadOpts_lt {m : Mem} {li : Nat} {ord : AtomicOrder} {rmw : Bool} {c pos : Nat}
    (h : (loadOpts m li ord rmw)[c]? = some pos) : pos < (m.atomics[li]!).msgs.size :=
  let ⟨_, hj⟩ := loadOpts_read h
  readOpts_lt hj

theorem loadOpts_size_le {m : Mem} {li : Nat} {ord : AtomicOrder} {rmw : Bool} :
    (loadOpts m li ord rmw).size ≤ (readOpts m li rmw).size := Array.size_filter_le

theorem loadOpts_chain {m : Mem} {li : Nat} {ord : AtomicOrder}
    (h0 : 0 < (m.atomics[li]!).msgs.size) (hc : (m.atomics[li]!).Chain) :
    loadOpts m li ord true = #[(m.atomics[li]!).msgs.size - 1] := by
  unfold loadOpts
  rw [readOpts_chain h0 hc]
  simp [scReadOk_newest]

theorem storeSlots_write {m : Mem} {li : Nat} {ord : AtomicOrder} {c s : Nat}
    (h : (storeSlots m li ord)[c]? = some s) : ∃ j : Nat, (writeSlots m li)[j]? = some s :=
  mem_filter_getElem? h

theorem storeSlots_size_le {m : Mem} {li : Nat} {ord : AtomicOrder} :
    (storeSlots m li ord).size ≤ (writeSlots m li).size := Array.size_filter_le

/-- An RMW at a chain reads the newest message. -/
theorem rmw_chain_pos {m : Mem} {li c pos : Nat} {ord : AtomicOrder} (h0 : 0 < (m.atomics[li]!).msgs.size)
    (hc : (m.atomics[li]!).Chain) (h : (loadOpts m li ord true)[c]? = some pos) :
    pos = (m.atomics[li]!).msgs.size - 1 := by
  rw [loadOpts_chain h0 hc] at h
  cases c with
  | zero => simp at h; exact h.symm
  | succ c => simp at h

/-- A `cmpxchg` option is a message; one with the value `expected` has no RMW after it. -/
theorem casOpts_pos {n : Nat} {m : Mem} {li : Nat} {succ fail : AtomicOrder} {e : BitVec n} {c pos : Nat}
    (h : (casOpts m li succ fail e)[c]? = some pos) :
    pos < (m.atomics[li]!).msgs.size ∧
      ((intOfBytes n ((m.atomics[li]!).msgs[pos]!).bytes).run = some (.ok e) →
        (m.atomics[li]!).hasRmwAfter pos = false) := by
  have hm := Array.mem_of_getElem? h
  unfold casOpts casStrongOpts at hm
  rw [Array.mem_filter, Bool.and_eq_true] at hm
  obtain ⟨hr, hf, -⟩ := hm
  obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp hr
  refine ⟨readOpts_lt hi, fun hv => ?_⟩
  simpa [casMsgEq, hv] using hf

/-- At a chain, a `cmpxchg` that reads the value `expected` reads the newest message. -/
theorem cas_chain_pos {n : Nat} {m : Mem} {li : Nat} {succ fail : AtomicOrder} {e : BitVec n} {c pos : Nat}
    (hc : (m.atomics[li]!).Chain) (h : (casOpts m li succ fail e)[c]? = some pos)
    (hv : (intOfBytes n ((m.atomics[li]!).msgs[pos]!).bytes).run = some (.ok e)) :
    pos = (m.atomics[li]!).msgs.size - 1 := by
  obtain ⟨hlt, hr⟩ := casOpts_pos h
  have := hr hv
  by_cases hne : pos + 1 < (m.atomics[li]!).msgs.size
  · rw [ALoc.hasRmwAfter_chain hc hne] at this; cases this
  · omega

/-! ## Atomic store, from its result -/

/-- The message that an atomic store of `v` writes (`atomicStoreAt`). -/
def storeMsg {n : Nat} (m : Mem) (ord : AtomicOrder) (v : BitVec n) : Msg :=
  let cl := m.clocks[m.current]!
  { id := m.nextMsg, bytes := padTo (intSize n) (intBytes v), clock := cl,
    relClock := if ord.isRel then cl else #[], writer := some m.current, sc := ord.isSc,
    dirty := !m.onSc m.current }

/-- `atomicStoreAt` at place `slot` of location `li` on `m` (after `storePrep`). -/
def storeM {n : Nat} (m : Mem) (li slot : Nat) (ord : AtomicOrder) (v : BitVec n) : Mem :=
  observeM (insertM m li slot (storeMsg m ord v)) li m.nextMsg

theorem storePrep_ok {n align : Nat} {ord : AtomicOrder} {p : Ptr} {m m' : Mem} {li : Nat}
    {slots : Array Nat}
    (h : ((storePrep n ord align p).run m).run = some (.ok ((li, slots), m'))) :
    ∃ b blk o, m.accessW p (intSize n) align = pure (b, blk, o) ∧
      NoRace m b o (intSize n) .atomicWrite ∧
      ((locIdx b o (intSize n)).run (m.recordAt b o (intSize n) .atomicWrite)).run =
        some (.ok (li, m')) ∧
      slots = storeSlots m' li ord := by
  unfold storePrep at h
  obtain ⟨a₁, m₁, hg, h₁⟩ := MemM.bind_ok h
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  obtain ⟨⟨b, blk, o⟩, m₂, ha, h₂⟩ := MemM.bind_ok h₁
  obtain ⟨ha, rfl⟩ := MemM.lift_ok ha
  dsimp only at h₂
  obtain ⟨_, m₃, hr, h₃⟩ := MemM.bind_ok h₂
  obtain ⟨hnr, rfl⟩ := recordAccess_ok hr
  obtain ⟨li', m₄, hl, h₄⟩ := MemM.bind_ok h₃
  obtain ⟨a₅, m₅, hg, h₅⟩ := MemM.bind_ok h₄
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  obtain ⟨he, rfl⟩ := MemM.pure_ok h₅
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨b, blk, o, ha, hnr, hl, rfl⟩

/-- An atomic store that took place `slot` of location `li`. -/
theorem atomicStoreAt_ok {n c : Nat} {ord : AtomicOrder} {align : Nat} {p : Ptr} {v : BitVec n}
    {m m' : Mem} {x : Unit} (h : ((atomicStoreAt c ord align p v).run m).run = some (.ok (x, m'))) :
    ∃ b blk o li m₁ slot, m.accessW p (intSize n) align = pure (b, blk, o) ∧
      NoRace m b o (intSize n) .atomicWrite ∧
      ((locIdx b o (intSize n)).run (m.recordAt b o (intSize n) .atomicWrite)).run =
        some (.ok (li, m₁)) ∧
      (storeSlots m₁ li ord)[c]? = some slot ∧ m' = storeM m₁ li slot ord v := by
  unfold atomicStoreAt at h
  obtain ⟨⟨li, slots⟩, m₁, hp, h₁⟩ := MemM.bind_ok h
  obtain ⟨b, blk, o, ha, hnr, hl, rfl⟩ := storePrep_ok hp
  refine ⟨b, blk, o, li, m₁, ?_⟩
  dsimp only at h₁
  split at h₁
  · rename_i slot hslot
    refine ⟨slot, ha, hnr, hl, hslot, ?_⟩
    obtain ⟨a₂, m₂, hg, h₂⟩ := MemM.bind_ok h₁
    obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
    obtain ⟨_, m₃, hi, h₃⟩ := MemM.bind_ok h₂
    have := modify_ok hi
    subst this
    exact modify_ok h₃
  · exact (MemM.throw_ok h₁).elim

/-- A place that a store can take: after the floor, at most the end. -/
theorem writeSlots_bounds {m : Mem} {li c s : Nat} (h : (writeSlots m li)[c]? = some s) :
    floorPos m li < s ∧ s ≤ (m.atomics[li]!).msgs.size := by
  have hm := Array.mem_of_getElem? h
  unfold writeSlots at hm
  simp only [Array.mem_filter, Array.mem_map, Array.mem_range] at hm
  obtain ⟨⟨k, hk, rfl⟩, -⟩ := hm
  omega

/-- A store can always take the place at the end. -/
theorem writeSlots_ne {m : Mem} {li : Nat} (h0 : 0 < (m.atomics[li]!).msgs.size) :
    0 < (writeSlots m li).size := by
  have hf := floorPos_lt h0
  have hmem : (m.atomics[li]!).msgs.size ∈ writeSlots m li := by
    unfold writeSlots
    rw [Array.mem_filter]
    exact ⟨Array.mem_map.mpr ⟨0, Array.mem_range.mpr (by omega), by omega⟩, by simp⟩
  exact Array.size_pos_of_mem hmem

/-- A read can always read the newest message. -/
theorem readOpts_ne {m : Mem} {li : Nat} (h0 : 0 < (m.atomics[li]!).msgs.size) :
    0 < (readOpts m li false).size := by
  have hf := floorPos_lt h0
  have hmem : (m.atomics[li]!).msgs.size - 1 ∈ readOpts m li false := by
    unfold readOpts
    rw [Array.mem_filter]
    exact ⟨Array.mem_map.mpr ⟨0, Array.mem_range.mpr (by omega), by omega⟩, by simp⟩
  exact Array.size_pos_of_mem hmem

/-- Option 0 of a read (an RMW too) is the newest message. -/
theorem readOpts_newest {m : Mem} {li : Nat} {rmw : Bool} (h : 0 < (m.atomics[li]!).msgs.size) :
    (readOpts m li rmw)[0]? = some ((m.atomics[li]!).msgs.size - 1) := by
  have hf := floorPos_lt h
  obtain ⟨k, hk⟩ : ∃ k, (m.atomics[li]!).msgs.size - floorPos m li = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  unfold readOpts
  rw [← Array.getElem?_toList]
  simp [hk, List.range_succ_eq_map, List.filter_cons, ALoc.hasRmwAfter_last]

/-- Slot 0 of a write is the end. -/
theorem writeSlots_end {m : Mem} {li : Nat} (h : 0 < (m.atomics[li]!).msgs.size) :
    (writeSlots m li)[0]? = some (m.atomics[li]!).msgs.size := by
  have hf := floorPos_lt h
  obtain ⟨k, hk⟩ : ∃ k, (m.atomics[li]!).msgs.size - floorPos m li = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  unfold writeSlots
  rw [← Array.getElem?_toList]
  simp [hk, List.range_succ_eq_map, List.filter_cons]

/-- Option 0 of a read (an RMW too) is the newest message, under every read floor. -/
theorem loadOpts_newest {m : Mem} {li : Nat} {ord : AtomicOrder} {rmw : Bool}
    (h : 0 < (m.atomics[li]!).msgs.size) :
    (loadOpts m li ord rmw)[0]? = some ((m.atomics[li]!).msgs.size - 1) :=
  filter_zero (readOpts_newest h) scReadOk_newest

theorem loadOpts_ne {m : Mem} {li : Nat} {ord : AtomicOrder} {rmw : Bool}
    (h : 0 < (m.atomics[li]!).msgs.size) : 0 < (loadOpts m li ord rmw).size :=
  (Array.getElem?_eq_some_iff.mp (loadOpts_newest h)).1

/-- A thread that has seen the newest message has one option, at every order. -/
theorem loadOpts_floor {m : Mem} {li : Nat} {ord : AtomicOrder} (h : 0 < (m.atomics[li]!).msgs.size)
    (hf : floorPos m li = (m.atomics[li]!).msgs.size - 1) :
    loadOpts m li ord false = #[(m.atomics[li]!).msgs.size - 1] := by
  unfold loadOpts
  rw [readOpts_floor h hf]
  simp [scReadOk_newest]

/-- Slot 0 of a store is the end, under every write floor. -/
theorem storeSlots_end {m : Mem} {li : Nat} {ord : AtomicOrder}
    (h : 0 < (m.atomics[li]!).msgs.size) :
    (storeSlots m li ord)[0]? = some (m.atomics[li]!).msgs.size :=
  filter_zero (writeSlots_end h) scSlotOk_end

theorem storeSlots_ne {m : Mem} {li : Nat} {ord : AtomicOrder}
    (h : 0 < (m.atomics[li]!).msgs.size) : 0 < (storeSlots m li ord).size :=
  (Array.getElem?_eq_some_iff.mp (storeSlots_end h)).1

theorem storeSlots_bounds {m : Mem} {li : Nat} {ord : AtomicOrder} {c s : Nat}
    (h : (storeSlots m li ord)[c]? = some s) :
    floorPos m li < s ∧ s ≤ (m.atomics[li]!).msgs.size :=
  let ⟨_, hj⟩ := storeSlots_write h
  writeSlots_bounds hj

/-! ## No error: from a step's error back to its cause -/

namespace MemM

theorem bind_err {x : MemM α} {f : α → MemM β} {m : Mem} {e : Error}
    (h : ((x >>= f).run m).run = some (.error e)) :
    (x.run m).run = some (.error e) ∨
      ∃ a m', (x.run m).run = some (.ok (a, m')) ∧ ((f a).run m').run = some (.error e) := by
  rw [StateT.run_bind, ExceptT.run_bind] at h
  match hx : (x.run m).run, h with
  | none, h => simp at h
  | some (.error e'), h => simp [pure] at h; exact .inl (by rw [h])
  | some (.ok (a, m')), h => exact .inr ⟨a, m', rfl, by simpa [hx] using h⟩

theorem lift_err {r : Result α} {m : Mem} {e : Error}
    (h : ((StateT.lift r : MemM α).run m).run = some (.error e)) : r.run = some (.error e) := by
  simp only [StateT.run, StateT.lift, ExceptT.run_bind] at h
  match hr : r.run, h with
  | none, h => simp at h
  | some (.error _), h => simp [pure] at h; rw [h]
  | some (.ok _), h => simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at h

theorem get_err {m : Mem} {e : Error} (h : ((get : MemM Mem).run m).run = some (.error e)) :
    False := by
  simp [get, getThe, MonadStateOf.get, StateT.get, StateT.run, pure, ExceptT.pure,
    ExceptT.mk, ExceptT.run] at h

theorem pure_err {x : α} {m : Mem} {e : Error}
    (h : ((pure x : MemM α).run m).run = some (.error e)) : False := by
  simp [StateT.run, pure, StateT.pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at h

theorem set_err {x m : Mem} {e : Error}
    (h : ((set x : MemM PUnit).run m).run = some (.error e)) : False := by
  simp [set, StateT.set, StateT.run, pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at h

theorem modify_err {f : Mem → Mem} {m : Mem} {e : Error}
    (h : ((modify f : MemM PUnit).run m).run = some (.error e)) : False := by
  simp [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run, pure,
    ExceptT.pure, ExceptT.mk, ExceptT.run] at h

theorem map_ok {x : MemM α} {f : α → β} {m m' : Mem} {b : β}
    (h : ((f <$> x).run m).run = some (.ok (b, m'))) :
    ∃ a, (x.run m).run = some (.ok (a, m')) ∧ b = f a := by
  rw [map_eq_pure_bind] at h
  obtain ⟨a, m₁, hx, hp⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok hp
  exact ⟨a, hx, rfl⟩

/-- A step whose run is `pure r` gives no error. -/
theorem noErr_of_run {x : MemM α} {m : Mem} {r : α × Mem} (h : x.run m = pure r) (e : Error) :
    (x.run m).run ≠ some (.error e) := by
  rw [h]; simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run]

/-! ### Errors at which the native program stops

A partial-correctness step may throw, but only an error at which the native program stops
(`Error.nativeStops`; audit soundness-2026-10-14 S4): never `.unspecified` or
`.unsupportedTimer`, after which it goes on. The lemmas below state this of a step's outcomes
(`∀ e, (x.run m).run = some (.error e) → e.nativeStops`), and `Proto.ErrOk.of_run` turns it into
the error premise of the `WP` rules. Plain stores, frees, allocations, accesses and race checks
throw only `.illegal` or `.stackOverflow`; a load's error stops when its bytes decode
(`load_native`). -/

theorem native_of_noErr {x : MemM α} {m : Mem} (h : ∀ e, (x.run m).run ≠ some (.error e)) :
    ∀ e, (x.run m).run = some (.error e) → e.nativeStops := fun e he => (h e he).elim

theorem native_of_illegal {x : MemM α} {m : Mem}
    (h : ∀ e, (x.run m).run = some (.error e) → e = .illegal) :
    ∀ e, (x.run m).run = some (.error e) → e.nativeStops :=
  fun e he => by rw [h e he]; rfl

theorem native_bind {x : MemM α} {f : α → MemM β} {m : Mem}
    (hx : ∀ e, (x.run m).run = some (.error e) → e.nativeStops)
    (hf : ∀ a m', (x.run m).run = some (.ok (a, m')) →
      ∀ e, ((f a).run m').run = some (.error e) → e.nativeStops) :
    ∀ e, ((x >>= f).run m).run = some (.error e) → e.nativeStops :=
  fun e he => by
    rcases bind_err he with h | ⟨a, m', ha, h⟩
    · exact hx e h
    · exact hf a m' ha e h

theorem native_lift {r : Result α} {m : Mem} (h : ∀ e, r.run = some (.error e) → e.nativeStops) :
    ∀ e, ((StateT.lift r : MemM α).run m).run = some (.error e) → e.nativeStops :=
  fun e he => h e (lift_err he)

theorem native_get {m : Mem} :
    ∀ e, ((get : MemM Mem).run m).run = some (.error e) → e.nativeStops :=
  fun _ he => (get_err he).elim
theorem native_pure {x : α} {m : Mem} :
    ∀ e, ((pure x : MemM α).run m).run = some (.error e) → e.nativeStops :=
  fun _ he => (pure_err he).elim
theorem native_set {x m : Mem} :
    ∀ e, ((set x : MemM PUnit).run m).run = some (.error e) → e.nativeStops :=
  fun _ he => (set_err he).elim
theorem native_modify {f : Mem → Mem} {m : Mem} :
    ∀ e, ((modify f : MemM PUnit).run m).run = some (.error e) → e.nativeStops :=
  fun _ he => (modify_err he).elim

theorem native_throw {e : Error} {m : Mem} (h : e.nativeStops) :
    ∀ e', ((MonadExcept.throw e : MemM α).run m).run = some (.error e') → e'.nativeStops :=
  fun e' he => by
    have ht : ((MonadExcept.throw e : MemM α).run m).run = some (Except.error e) := rfl
    rw [ht] at he; cases he; exact h

end MemM

/-- `Mem.access` throws only `.illegal`. -/
theorem access_err {m : Mem} {p : Ptr} {n a : Nat} {e : Error}
    (h : (m.access p n a).run = some (.error e)) : e = .illegal := by
  unfold Mem.access at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · split at h
      · cases h
      · cases h; rfl

/-- `Mem.accessW` throws only `.illegal`. -/
theorem accessW_err {m : Mem} {p : Ptr} {n a : Nat} {e : Error}
    (h : (m.accessW p n a).run = some (.error e)) : e = .illegal := by
  unfold Mem.accessW at h
  rw [ExceptT.run_bind] at h
  match hr : (m.access p n a).run, h with
  | none, h => simp at h
  | some (.error e'), h => simp [pure] at h; rw [← h]; exact access_err hr
  | some (.ok r'), h =>
    simp only [bind, Option.bind_some] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw, ExceptT.mk, ExceptT.run] at h; exact h.symm
    · simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at h

/-- A race is `.illegal` (`racePair`). -/
theorem raceCheck_illegal {m : Mem} {c : VClock} {b o l : Nat} {k : AccessKind} {err : Error}
    (h : raceCheck m c b o l k = some err) : err = .illegal := by
  unfold raceCheck at h
  split at h
  · cases h
  · obtain ⟨x, -, hx⟩ := Array.exists_of_findSome?_eq_some h
    split at hx
    · unfold racePair at hx
      split at hx
      · cases hx; rfl
      · cases hx
    · cases hx

/-- A race check throws only `.illegal`. -/
theorem recordAccess_err {b o l : Nat} {k : AccessKind} {m : Mem} {e : Error}
    (he : ((recordAccess b o l k).run m).run = some (.error e)) : e = .illegal := by
  unfold recordAccess at he
  rcases MemM.bind_err he with h | ⟨a, m₁, hg, h₁⟩
  · exact (MemM.get_err h).elim
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  dsimp only at h₁
  split at h₁
  · rename_i err hr
    simp [throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift, ExceptT.mk, ExceptT.run,
      ExceptT.bind, ExceptT.bindCont, bind, pure, ExceptT.pure, Option.bind] at h₁
    rw [← h₁]; exact raceCheck_illegal hr
  · exact (MemM.set_err h₁).elim

theorem recordAccess_native {b o l : Nat} {k : AccessKind} {m : Mem} :
    ∀ e, ((recordAccess b o l k).run m).run = some (.error e) → e.nativeStops :=
  MemM.native_of_illegal fun _ => recordAccess_err

theorem recordAccessIn_native {b : BlockId} {blk : Block} {o l : Nat} {k : AccessKind} {m : Mem} :
    ∀ e, ((recordAccessIn b blk o l k).run m).run = some (.error e) → e.nativeStops := by
  unfold recordAccessIn
  split
  · split
    · intro e he
      simp [throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift, ExceptT.mk, ExceptT.run,
        ExceptT.bind, ExceptT.bindCont, bind, pure, ExceptT.pure, Option.bind] at he
      rw [← he]; rfl
    · exact MemM.native_pure
  · exact recordAccess_native

theorem loadBytes_native {p : Ptr} {n a : Nat} {kind : AccessKind} {m : Mem} :
    ∀ e, ((loadBytes p n a kind).run m).run = some (.error e) → e.nativeStops := by
  unfold loadBytes
  refine MemM.native_bind MemM.native_get fun m₁ _ _ => ?_
  refine MemM.native_bind (MemM.native_lift fun e he => by rw [access_err he]; rfl)
    fun _ _ _ => MemM.native_bind recordAccessIn_native fun _ _ _ => MemM.native_pure

theorem storeBytes_native {p : Ptr} {a : Nat} {bs : Array Byte} {kind : AccessKind} {m : Mem} :
    ∀ e, ((storeBytes p a bs kind).run m).run = some (.error e) → e.nativeStops := by
  unfold storeBytes
  refine MemM.native_bind MemM.native_get fun m₁ _ _ => ?_
  refine MemM.native_bind (MemM.native_lift fun e he => by rw [accessW_err he]; rfl)
    fun _ _ _ => MemM.native_bind recordAccess_native fun _ _ _ =>
      MemM.native_bind MemM.native_get fun _ _ _ => MemM.native_set

/-- A plain store throws only `.illegal`. -/
theorem store_native {T : Type} [Enc T] {a : Nat} {p : Ptr} {v : T} {m : Mem} :
    ∀ e, ((store a p v).run m).run = some (.error e) → e.nativeStops := storeBytes_native

theorem storeUndef_native {T : Type} [Enc T] {a : Nat} {p : Ptr} {m : Mem} :
    ∀ e, ((storeUndef T a p).run m).run = some (.error e) → e.nativeStops := storeBytes_native

/-- A load throws `.illegal` (a bad access, a race) or what decoding the bytes it read throws:
its error stops the native program when those bytes decode without `.unspecified` (`hd`, only
for a read that succeeds). -/
theorem load_native_of_read {T : Type} [Enc T] {a : Nat} {p : Ptr} {m : Mem}
    (hd : ∀ bs m₁, ((loadBytes p (Enc.size T) a).run m).run = some (.ok (bs, m₁)) →
      ∀ e, (decodeLoad m₁.blocks bs : Result T).run = some (.error e) → e.nativeStops) :
    ∀ e, ((load T a p).run m).run = some (.error e) → e.nativeStops := by
  unfold load
  refine MemM.native_bind loadBytes_native fun bs m₁ hl => ?_
  refine MemM.native_bind MemM.native_get fun m₂ m₃ hg => ?_
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  exact MemM.native_lift fun e he => hd bs _ hl e he

/-- A load's error stops the native program when the bytes that the access would read decode
without `.unspecified` (`hd`). -/
theorem load_native {T : Type} [Enc T] {a : Nat} {p : Ptr} {m : Mem}
    (hd : ∀ b blk o, m.access p (Enc.size T) a = pure (b, blk, o) →
      ∀ e, (decodeLoad m.blocks (blk.bytes.extract o (o + Enc.size T)) : Result T).run =
        some (.error e) → e.nativeStops) :
    ∀ e, ((load T a p).run m).run = some (.error e) → e.nativeStops :=
  load_native_of_read fun bs m₁ hl e he => by
    obtain ⟨b, blk, o, ha, -, rfl, rfl⟩ := loadBytes_ok hl
    exact hd b blk o ha e (Mem.readAt_blocks ▸ he)

/-- The bytes that a load of a `T` at `p` (alignment `a`) would read from `m` decode to a value.
It depends only on the blocks (`Decodes.of_blocks`), so it is about an access by any thread `t`. -/
def Decodes (T : Type) [Enc T] (a : Nat) (p : Ptr) (m : Mem) : Prop :=
  ∀ t b blk o, { m with current := t }.access p (Enc.size T) a = pure (b, blk, o) →
    ∃ v, (decodeLoad m.blocks (blk.bytes.extract o (o + Enc.size T)) : Result T).run =
      some (.ok v)

theorem Decodes.of_blocks {T : Type} [Enc T] {a : Nat} {p : Ptr} {m m' : Mem}
    (h : Decodes T a p m) (hb : m'.blocks = m.blocks) : Decodes T a p m' := by
  intro t b blk o ha
  have ha' : { m with current := t }.access p (Enc.size T) a = pure (b, blk, o) := by
    unfold Mem.access at ha ⊢; dsimp only at ha ⊢; rw [hb] at ha; exact ha
  rw [hb]; exact h t b blk o ha'

/-- A load of bytes that decode throws only `.illegal`. -/
theorem load_native_of_decode {T : Type} [Enc T] {a : Nat} {p : Ptr} {m : Mem}
    (hd : Decodes T a p m) : ∀ e, ((load T a p).run m).run = some (.error e) → e.nativeStops :=
  load_native fun b blk o ha e he => by obtain ⟨v, hv⟩ := hd _ b blk o ha; rw [hv] at he; cases he

/-- A free throws only `.illegal`. -/
theorem free_native {p : Ptr} {m : Mem} :
    ∀ e, ((free p).run m).run = some (.error e) → e.nativeStops := by
  unfold free
  refine MemM.native_bind MemM.native_get fun m₁ _ _ => ?_
  split
  · exact MemM.native_throw rfl
  · split
    · split
      · split
        · exact MemM.native_throw rfl
        · exact MemM.native_set
      · exact MemM.native_throw rfl
    · exact MemM.native_throw rfl

/-- A futex wait whose word at `p` decodes as a `u32` (`hd`) throws only `.illegal` (a bad access
or a race): the error premise of `Step.wait`. -/
theorem futexWait_native {p : Ptr} {e : BitVec 32} {sh : Bool} {m : Mem}
    (hd : ∀ b blk o, m.access p 4 4 = pure (b, blk, o) →
      ∃ v, (intOfBytes 32 (blk.bytes.extract o (o + 4))).run = some (.ok v)) :
    ∀ e', ((Thread.futexWait p e sh).run m).run = some (.error e') → e'.nativeStops := by
  intro e' he
  unfold Thread.futexWait at he
  rcases MemM.bind_err he with h | ⟨a, m₀, hg, h₁⟩
  · exact (MemM.get_err h).elim
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  split at h₁
  · rcases MemM.bind_err h₁ with h | ⟨_, _, _, h⟩
    · exact (MemM.set_err h).elim
    · exact (MemM.pure_err h).elim
  · rcases MemM.bind_err h₁ with h | ⟨⟨b, blk, o⟩, m₂, hx, h₂⟩
    · rw [access_err (MemM.lift_err h)]; rfl
    obtain ⟨hx', rfl⟩ := MemM.lift_ok (r := m₀.access p 4 4) hx
    rcases MemM.bind_err h₂ with h | ⟨_, m₁, hr, h₃⟩
    · rw [recordAccess_err h]; rfl
    rcases MemM.bind_err h₃ with h | ⟨a', m₃, hg', h₄⟩
    · exact (MemM.get_err h).elim
    obtain ⟨rfl, rfl⟩ := MemM.get_ok hg'
    rcases MemM.bind_err h₄ with h | ⟨_, _, _, h₄⟩
    · exact (MemM.set_err h).elim
    rcases MemM.bind_err h₄ with h | ⟨v, m₄, hv, h₅⟩
    · obtain ⟨v, hv⟩ := hd b blk o (access_pure hx')
      rw [MemM.lift_err (r := intOfBytes 32 (blk.bytes.extract o (o + 4))) h] at hv; cases hv
    split at h₅
    · rcases MemM.bind_err h₅ with h | ⟨_, _, _, h⟩
      · exact (MemM.set_err h).elim
      · exact (MemM.pure_err h).elim
    · exact (MemM.pure_err h₅).elim


/-- No footprint entry of positive length that overlaps an access races with it: each one
happened before the access (its clock is `≤` the thread's clock), or does not race by its kind.
(A zero-length entry touches no byte, `raceAt`.) -/
theorem noRace_of_pos {m : Mem} {b o len : Nat} {k : AccessKind}
    (h : ∀ e ∈ m.footprint, e.block = b → 0 < e.len → o < e.off + e.len → e.off < o + len →
      VClock.le e.clock (m.clocks[m.current]!) = true ∨ racePair e.kind k = none) :
    NoRace m b o len k := by
  apply noRace_of_raceAt
  unfold raceAt
  rw [Array.findSome?_eq_none_iff]
  intro e he
  by_cases hc : e.block = b ∧ 0 < len ∧ 0 < e.len ∧ o < e.off + e.len ∧ e.off < o + len
  · obtain ⟨hb, -, hel, h1, h2⟩ := hc
    rcases h e he hb hel h1 h2 with hl | hr
    · have hle : VClock.le e.clock (VClock.bump (m.clocks[m.current]!) m.current) = true :=
        VClock.le_trans hl (VClock.le_bump _ _)
      simp [VClock.concurrent, hle]
    · simp [hr]
  · rw [if_neg]
    intro hh
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
    exact hc ⟨hh.1.1.1.1.1, hh.1.1.1.1.2, hh.1.1.1.2, hh.1.1.2, hh.1.2⟩

/-- `noRace_of_pos` for every overlapping entry. -/
theorem noRace_of {m : Mem} {b o len : Nat} {k : AccessKind}
    (h : ∀ e ∈ m.footprint, e.block = b → o < e.off + e.len → e.off < o + len →
      VClock.le e.clock (m.clocks[m.current]!) = true ∨ racePair e.kind k = none) :
    NoRace m b o len k :=
  noRace_of_pos fun e he hb _ h1 h2 => h e he hb h1 h2

/-- A thread that is not joined yet: the race check runs (`Mem.solo` is false). -/
theorem solo_false_of {m : Mem} {t : ThreadId} {r : ThreadRec} (h : m.threads[t]? = some r)
    (hj : r.joined = false) : m.solo = false := by
  unfold Mem.solo
  have : (m.threads.all fun r => r.joined && !r.released) = false := by
    apply Bool.eq_false_iff.mpr
    intro hall
    obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp h
    have := (Array.all_eq_true.mp hall) t hlt
    simp only [heq, hj, Bool.false_and] at this
    exact Bool.false_ne_true this
  simp [this]

/-- An entry of block `b` that overlaps an access (both of positive length), whose clock is
concurrent with the thread's bumped clock, and that races with it by its kind: the access races
(unless `m.solo` or a thread's `errno` cell skips the check, which no reachable memory with a
concurrent entry does). -/
theorem race_of {m : Mem} {b o len : Nat} {k : AccessKind} {e : FootprintEntry}
    (he : e ∈ m.footprint) (hb : e.block = b) (h1 : o < e.off + e.len) (h2 : e.off < o + len)
    (hlen : 0 < len) (hel : 0 < e.len)
    (hc : VClock.concurrent e.clock (VClock.bump (m.clocks[m.current]!) m.current) = true)
    {err : Error} (hr : racePair e.kind k = some err) (hs : m.solo = false)
    (hE : m.isErrno b = false) : ¬ NoRace m b o len k := by
  unfold NoRace raceCheck raceAt
  rw [hs, hE, if_neg (by decide), Array.findSome?_eq_none_iff]
  intro h
  have := h e he
  simp [hb, h1, h2, hlen, hel, hc, hr] at this

/-- `Thread.join` of a handle that the current thread consumed (`Thread.claim`). -/
theorem join_run {m : Mem} {tid : ThreadId} (h : Thread.joinValid m m.current tid = true) :
    ∃ m', ((Thread.join tid).run m).run = some (.ok ((), m')) := join_of_valid h


/-- `locIdx` does not throw: a location at `(b, o)` has the length `len`, and if there is none, no
location overlaps the bytes. -/
theorem locIdx_noErr_of {m : Mem} {b o len : Nat}
    (hfound : ∀ i, m.atomics.findIdx? (fun l => l.block == b && l.off == o) = some i →
      (m.atomics[i]!).len = len)
    (hnew : m.atomics.findIdx? (fun l => l.block == b && l.off == o) = none →
      ∀ l ∈ m.atomics, l.block = b → o < l.off + l.len → l.off < o + len → False) (e : Error) :
    ((locIdx b o len).run m).run ≠ some (.error e) := by
  intro h
  unfold locIdx at h
  rcases MemM.bind_err h with h₀ | ⟨a₁, m₁, hg, h₁⟩
  · exact MemM.get_err h₀
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  cases hi : m₁.atomics.findIdx? (fun l => l.block == b && l.off == o) with
  | some i =>
    simp only [hi, hfound i hi, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h₁
    split at h₁
    all_goals
      rcases MemM.bind_err h₁ with h₂ | ⟨_, m₂, hs, h₂⟩
      · exact MemM.set_err h₂
      · exact MemM.pure_err h₂
  | none =>
    have hno : (m₁.atomics.any fun l => l.block == b && o < l.off + l.len && l.off < o + len) =
        false := by
      rw [Array.any_eq_false]
      intro j hj hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      exact hnew hi _ (Array.getElem_mem hj) hc.1.1 hc.1.2 hc.2
    simp only [hi, hno, Bool.false_eq_true, ↓reduceIte] at h₁
    rcases MemM.bind_err h₁ with h₂ | ⟨_, m₂, hs, h₂⟩
    · exact MemM.set_err h₂
    · exact MemM.pure_err h₂

theorem locIdx_noErr {m : Mem} {b o len : Nat}
    (hfound : ∀ i, m.atomics.findIdx? (fun l => l.block == b && l.off == o) = some i →
      (m.atomics[i]!).len = len)
    (hnew : m.atomics.findIdx? (fun l => l.block == b && l.off == o) = none →
      ∀ l ∈ m.atomics, l.block ≠ b) (e : Error) :
    ((locIdx b o len).run m).run ≠ some (.error e) :=
  locIdx_noErr_of hfound (fun hn l hl hb _ _ => hnew hn l hl hb) e

theorem loadPrep_noErr {n : Nat} {ord : AtomicOrder} {align : Nat} {p : Ptr} {rmw : Bool}
    {m : Mem} {b o : Nat} {blk : Block}
    (hacc : (if rmw then m.accessW p (intSize n) align else m.access p (intSize n) align) =
      pure (b, blk, o))
    (hnr : NoRace m b o (intSize n) (if rmw then .atomicWrite else .atomicRead))
    (hloc : ∀ e, ((locIdx b o (intSize n)).run
      (m.recordAt b o (intSize n) (if rmw then .atomicWrite else .atomicRead))).run ≠
        some (.error e)) (e : Error) :
    ((loadPrep n ord align p rmw).run m).run ≠ some (.error e) := by
  intro h
  unfold loadPrep at h
  cases rmw <;> simp only [Bool.false_eq_true, ↓reduceIte] at h hacc hnr hloc <;>
  · rcases MemM.bind_err h with he1 | ⟨a₁, m₁, hg, h1⟩
    · exact MemM.get_err he1
    obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
    rcases MemM.bind_err h1 with he2 | ⟨r, m₂, ha, h2⟩
    · have := MemM.lift_err he2; rw [hacc] at this; simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at this
    obtain ⟨ha, rfl⟩ := MemM.lift_ok ha
    rw [hacc] at ha; simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at ha; subst ha
    rcases MemM.bind_err h2 with he3 | ⟨_, m₃, hr, h3⟩
    · rw [recordAccess_run hnr] at he3; simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at he3
    obtain ⟨-, rfl⟩ := recordAccess_ok hr
    rcases MemM.bind_err h3 with he4 | ⟨li, m₄, hl, h4⟩
    · exact hloc e he4
    rcases MemM.bind_err h4 with he5 | ⟨a₅, m₅, hg, h5⟩
    · exact MemM.get_err he5
    obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
    exact MemM.pure_err h5

theorem rmwWriteOf_noErr {li pos : Nat} {ord : AtomicOrder} {rd : Msg} {bs : Array Byte}
    {m : Mem} (e : Error) : ((rmwWriteOf li pos ord rd bs).run m).run ≠ some (.error e) := by
  intro h
  unfold rmwWriteOf at h
  rw [MemM.leaveScIf_run] at h
  cases hq : ord.isAcq <;> simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
  · rcases MemM.bind_err h with he1 | ⟨a₂, m₂, hg, h1⟩
    · exact MemM.get_err he1
    obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
    rcases MemM.bind_err h1 with he2 | ⟨_, m₃, hi, h2⟩
    · exact MemM.modify_err he2
    · exact MemM.modify_err h2
  · rcases MemM.bind_err h with he3 | ⟨_, m₁, ha, h3⟩
    · exact MemM.modify_err he3
    rcases MemM.bind_err h3 with he4 | ⟨a₂, m₂, hg, h4⟩
    · exact MemM.get_err he4
    obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
    rcases MemM.bind_err h4 with he5 | ⟨_, m₃, hi, h5⟩
    · exact MemM.modify_err he5
    · exact MemM.modify_err h5

theorem rmwWrite_noErr {n : Nat} {li pos : Nat} {ord : AtomicOrder} {rd : Msg} {new : BitVec n}
    {m : Mem} (e : Error) : ((rmwWrite li pos ord rd new).run m).run ≠ some (.error e) :=
  rmwWriteOf_noErr e

theorem atomicRmwAt_noErr {n c : Nat} {op : RmwOp} {signed : Bool} {ord : AtomicOrder}
    {align : Nat} {p : Ptr} {v : BitVec n} {m : Mem}
    (hprep : ∀ e, ((loadPrep n ord align p true).run m).run ≠ some (.error e))
    (hpos : ∀ li opts m₁, ((loadPrep n ord align p true).run m).run =
        some (.ok ((li, opts), m₁)) →
      ∃ pos, opts[c]? = some pos ∧
        ∃ w, (intOfBytes n ((m₁.atomics[li]!).msgs[pos]!).bytes).run = some (.ok w))
    (e : Error) : ((atomicRmwAt c op signed ord align p v).run m).run ≠ some (.error e) := by
  intro h
  unfold atomicRmwAt at h
  rcases MemM.bind_err h with he1 | ⟨⟨li, opts⟩, m₁, hp, h1⟩
  · exact hprep e he1
  obtain ⟨pos, hpos, w, hw⟩ := hpos li opts m₁ hp
  simp only [hpos] at h1
  rcases MemM.bind_err h1 with he2 | ⟨a₂, m₂, hg, h2⟩
  · exact MemM.get_err he2
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  rcases MemM.bind_err h2 with he3 | ⟨old, m₃, hd, h3⟩
  · have := MemM.lift_err he3
    change ExceptT.run (intOfBytes n _) = _ at this
    rw [hw] at this; cases this
  obtain ⟨-, rfl⟩ := MemM.lift_ok hd
  rcases MemM.bind_err h3 with he4 | ⟨_, m₄, hr, h4⟩
  · exact rmwWrite_noErr e he4
  · exact MemM.pure_err h4

theorem atomicLoadAt_noErr {n c : Nat} {ord : AtomicOrder} {align : Nat} {p : Ptr} {m : Mem}
    (hprep : ∀ e, ((loadPrep n ord align p false).run m).run ≠ some (.error e))
    (hpos : ∀ li opts m₁, ((loadPrep n ord align p false).run m).run =
        some (.ok ((li, opts), m₁)) →
      ∃ pos, opts[c]? = some pos ∧
        ∃ w, (intOfBytes n ((m₁.atomics[li]!).msgs[pos]!).bytes).run = some (.ok w))
    (e : Error) : ((atomicLoadAt (n := n) c ord align p).run m).run ≠ some (.error e) := by
  intro h
  unfold atomicLoadAt at h
  rcases MemM.bind_err h with he1 | ⟨⟨li, opts⟩, m₁, hp, h1⟩
  · exact hprep e he1
  obtain ⟨pos, hpos, w, hw⟩ := hpos li opts m₁ hp
  simp only [hpos] at h1
  rcases MemM.bind_err h1 with he2 | ⟨a₂, m₂, hg, h2⟩
  · exact MemM.get_err he2
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  rw [MemM.readMsg_run] at h2
  have := MemM.lift_err h2
  change ExceptT.run (intOfBytes n _) = _ at this
  rw [hw] at this; cases this

/-- The number of options of an op is at most 1 if every result of its preparation has at most
1. -/
theorem optCount_le_one {α : Type} {x : MemM (Array α)} {m : Mem}
    (h : ∀ a m', (x.run m).run = some (.ok (a, m')) → a.size ≤ 1) : optCount x m ≤ 1 := by
  unfold optCount
  split
  · rename_i a m' hr; exact h a m' hr
  · exact Nat.le_refl _

/-- An RMW on an enum or a `bool` (`atomicRmwAs`): the integer RMW, then the decode. -/
theorem atomicRmwAs_ok {α : Type} {n : Nat} [Packed α n] {c : Nat} {op : RmwOp} {ord : AtomicOrder}
    {align : Nat} {p : Ptr} {v r : α} {m m' : Mem}
    (h : ((atomicRmwAs c op ord align p v).run m).run = some (.ok (r, m'))) :
    ∃ b, ((atomicRmwAt c op false ord align p (Packed.toBits v)).run m).run = some (.ok (b, m')) ∧
      (Packed.ofBits? (α := α) b).run = some (.ok r) := by
  unfold atomicRmwAs at h
  obtain ⟨b, m₁, hb, h₁⟩ := MemM.bind_ok h
  obtain ⟨hd, rfl⟩ := MemM.lift_ok h₁
  exact ⟨b, hb, hd⟩

/-- A load of an enum or a `bool` (`atomicLoadAs`): the integer load, then the decode. -/
theorem atomicLoadAs_ok {α : Type} {n : Nat} [Packed α n] {c : Nat} {ord : AtomicOrder}
    {align : Nat} {p : Ptr} {r : α} {m m' : Mem}
    (h : ((atomicLoadAs α c ord align p).run m).run = some (.ok (r, m'))) :
    ∃ b, ((atomicLoadAt (n := n) c ord align p).run m).run = some (.ok (b, m')) ∧
      (Packed.ofBits? (α := α) b).run = some (.ok r) := by
  unfold atomicLoadAs at h
  obtain ⟨b, m₁, hb, h₁⟩ := MemM.bind_ok h
  obtain ⟨hd, rfl⟩ := MemM.lift_ok h₁
  exact ⟨b, hb, hd⟩

theorem atomicLoadAs_noErr {α : Type} {n : Nat} [Packed α n] {c : Nat} {ord : AtomicOrder}
    {align : Nat} {p : Ptr} {m : Mem}
    (hld : ∀ e, ((atomicLoadAt (n := n) c ord align p).run m).run ≠ some (.error e))
    (hdec : ∀ b m', ((atomicLoadAt (n := n) c ord align p).run m).run = some (.ok (b, m')) →
      ∃ r, (Packed.ofBits? (α := α) b).run = some (.ok r))
    (e : Error) : ((atomicLoadAs α c ord align p).run m).run ≠ some (.error e) := by
  intro h
  unfold atomicLoadAs at h
  rcases MemM.bind_err h with he | ⟨b, m₁, hb, h₁⟩
  · exact hld e he
  obtain ⟨r, hr⟩ := hdec b m₁ hb
  have := MemM.lift_err h₁
  change ExceptT.run (Packed.ofBits? b) = _ at this
  rw [hr] at this; cases this

/-- A `cmpxchg` on an enum or a `bool` (`cmpxchgAs`): the integer `cmpxchg`, then the decode of
the value read on failure. -/
theorem cmpxchgAs_ok {α : Type} {n : Nat} [Packed α n] {c : Nat} {succ fail : AtomicOrder}
    {align : Nat} {p : Ptr} {expected new : α} {r : Option α} {m m' : Mem}
    (h : ((cmpxchgAs c succ fail align p expected new).run m).run = some (.ok (r, m'))) :
    (r = none ∧ ((cmpxchgAt c succ fail align p (Packed.toBits expected) (Packed.toBits new)).run
      m).run = some (.ok (none, m'))) ∨
    ∃ b v, r = some v ∧ ((cmpxchgAt c succ fail align p (Packed.toBits expected)
      (Packed.toBits new)).run m).run = some (.ok (some b, m')) ∧
      (Packed.ofBits? (α := α) b).run = some (.ok v) := by
  unfold cmpxchgAs at h
  obtain ⟨o, m₁, ho, h₁⟩ := MemM.bind_ok h
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := MemM.pure_ok h₁
    exact .inl ⟨rfl, ho⟩
  | some b =>
    obtain ⟨v, h₂, rfl⟩ := MemM.map_ok h₁
    obtain ⟨hd, rfl⟩ := MemM.lift_ok h₂
    exact .inr ⟨b, v, rfl, ho, hd⟩

/-- The memory after the kernel's compare of the futex word at offset `o` of block `b`: a recorded
atomic read, and the current thread leaves the SC order (`Mem.kernelCompare`). -/
def _root_.Zig.Mem.futexCompare (m : Mem) (b : BlockId) (o : Nat) : Mem :=
  (m.recordAt b o 4 .atomicRead).kernelCompare b o

/-- What a futex wait did (`futexWait_ok`), with the kernel's compare of the word spelled out: no
race, and the memory `m.futexCompare b o`. -/
theorem futexWait_eq {p : Ptr} {e : BitVec 32} {sh : Bool} {m m' : Mem} {b : Bool}
    (h : ((Thread.futexWait p e sh).run m).run = some (.ok (b, m'))) :
    (m.woken.contains m.current = true ∧ b = false ∧
      m' = { m with woken := m.woken.erase m.current }) ∨
    (m.woken.contains m.current = false ∧ ∃ bid blk o v, m.access p 4 4 = pure (bid, blk, o) ∧
      NoRace m bid o 4 .atomicRead ∧
      (intOfBytes 32 (blk.bytes.extract o (o + 4))).run = some (.ok v) ∧
      ((v = e ∧ b = true ∧ m' = { m.futexCompare bid o with
          waiters := m.waiters.push (m.current, blk.key o sh) }) ∨
       (v ≠ e ∧ b = false ∧ m' = m.futexCompare bid o))) := by
  rcases futexWait_ok h with hw | ⟨hw, bid, blk, o, v, m₁, ha, hr, hv, hc⟩
  · exact .inl hw
  obtain ⟨hnr, rfl⟩ := recordAccess_ok hr
  exact .inr ⟨hw, bid, blk, o, v, ha, hnr, hv, hc⟩

/-- A futex wait of a woken thread goes on; it leaves `woken`. -/
theorem futexWait_run_woken {p : Ptr} {e : BitVec 32} {sh : Bool} {m : Mem}
    (hw : m.woken.contains m.current = true) :
    ((Thread.futexWait p e sh).run m).run =
      some (.ok (false, { m with woken := m.woken.erase m.current })) := by
  unfold Thread.futexWait
  simp only [hw, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
  simp [StateT.run, set, StateT.set, pure, StateT.pure, bind, ExceptT.bind,
    ExceptT.mk, ExceptT.pure, ExceptT.bindCont, ExceptT.run]

/-- A futex wait of a thread that is not woken: the kernel reads `v` (a recorded atomic read
that does not race); the thread sleeps if `v = e`. -/
theorem futexWait_run_go {p : Ptr} {e : BitVec 32} {sh : Bool} {m : Mem} {bid : BlockId} {blk : Block}
    {o : Nat} {v : BitVec 32} (hw : m.woken.contains m.current = false)
    (ha : m.access p 4 4 = pure (bid, blk, o)) (hnr : NoRace m bid o 4 .atomicRead)
    (hv : intOfBytes 32 (blk.bytes.extract o (o + 4)) = pure v) :
    ((Thread.futexWait p e sh).run m).run = some (.ok (decide (v = e),
      if v = e then { m.futexCompare bid o with waiters := m.waiters.push (m.current, blk.key o sh) }
      else m.futexCompare bid o)) := by
  unfold Thread.futexWait
  have hrec := recordAccess_run hnr
  simp only [hw, ha, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
  split <;> simp_all [StateT.run, liftM, monadLift, MonadLift.monadLift, StateT.lift, set,
    StateT.set, pure, StateT.pure, bind, StateT.bind, ExceptT.bind, ExceptT.mk, ExceptT.pure,
    ExceptT.bindCont, ExceptT.run, Mem.recordAt, MonadStateOf.get, StateT.get, Mem.futexCompare, Mem.kernelCompare,
    Mem.scOffIf]

/-- What the sleep of `os_unfair_lock_lock` did (`unfairWait_ok`), with the recorded atomic read
of the word spelled out: no race, and the memory `m.recordAt b o 4 .atomicRead`. -/
theorem unfairWait_eq {p : Ptr} {m m' : Mem} {b : Bool}
    (h : ((Thread.unfairWait p).run m).run = some (.ok (b, m'))) :
    (m.woken.contains m.current = true ∧ b = false ∧
      m' = { m with woken := m.woken.erase m.current }) ∨
    (m.woken.contains m.current = false ∧ ∃ bid blk o, m.access p 4 4 = pure (bid, blk, o) ∧
      NoRace m bid o 4 .atomicRead ∧
      ((blk.bytes.extract o (o + 4) = unfairHeld ∧ b = true ∧ m' = { m.futexCompare bid o with
          waiters := m.waiters.push (m.current, blk.key o false) }) ∨
       (blk.bytes.extract o (o + 4) ≠ unfairHeld ∧ b = false ∧ m' = m.futexCompare bid o))) := by
  rcases unfairWait_ok h with hw | ⟨hw, bid, blk, o, m₁, ha, hr, hc⟩
  · exact .inl hw
  obtain ⟨hnr, rfl⟩ := recordAccess_ok hr
  exact .inr ⟨hw, bid, blk, o, ha, hnr, hc⟩

/-- The sleep of `os_unfair_lock_lock` of a woken thread goes on; it leaves `woken`. -/
theorem unfairWait_run_woken {p : Ptr} {m : Mem} (hw : m.woken.contains m.current = true) :
    ((Thread.unfairWait p).run m).run =
      some (.ok (false, { m with woken := m.woken.erase m.current })) := by
  unfold Thread.unfairWait
  simp only [hw, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
  simp [StateT.run, set, StateT.set, pure, StateT.pure, bind, ExceptT.bind,
    ExceptT.mk, ExceptT.pure, ExceptT.bindCont, ExceptT.run]

/-- The sleep of `os_unfair_lock_lock` of a thread that is not woken: the kernel reads the word's
bytes (a recorded atomic read that does not race); the thread sleeps if they are `unfairHeld`. -/
theorem unfairWait_run_go {p : Ptr} {m : Mem} {bid : BlockId} {blk : Block} {o : Nat}
    (hw : m.woken.contains m.current = false)
    (ha : m.access p 4 4 = pure (bid, blk, o)) (hnr : NoRace m bid o 4 .atomicRead) :
    ((Thread.unfairWait p).run m).run = some (.ok ((blk.bytes.extract o (o + 4) == unfairHeld),
      if (blk.bytes.extract o (o + 4) == unfairHeld) = true then
        { m.futexCompare bid o with waiters := m.waiters.push (m.current, blk.key o false) }
      else m.futexCompare bid o)) := by
  unfold Thread.unfairWait
  have hrec := recordAccess_run hnr
  simp only [hw, ha, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
  split <;> simp_all [StateT.run, liftM, monadLift, MonadLift.monadLift, StateT.lift, set,
    StateT.set, pure, StateT.pure, bind, StateT.bind, ExceptT.bind, ExceptT.mk, ExceptT.pure,
    ExceptT.bindCont, ExceptT.run, Mem.recordAt, MonadStateOf.get, StateT.get, Mem.futexCompare, Mem.kernelCompare,
    Mem.scOffIf]

/-- `Zig.add` of 1 that gave a result: no overflow, one more (`add_safe` and plain `add` alike). -/
theorem add_one_ok {w : Nat} {a r : BitVec w} {safe : Bool} (h : (add false a 1 safe).run = some (.ok r))
    (hlt : a.toNat + 1 < 2 ^ w) : r.toNat = a.toNat + 1 := by
  simp only [add, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, ExceptT.mk, ExceptT.run] at h
  · simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at h
    rw [← h, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 1) (by omega)]
    exact Nat.mod_eq_of_lt hlt

/-- `Zig.add` of 1 does not overflow below `2 ^ w - 1` (`add_safe` and plain `add` alike). -/
theorem add_one_noErr {w : Nat} {a : BitVec w} {safe : Bool} (hlt : a.toNat + 1 < 2 ^ w) (e : Error) :
    (add false a 1 safe).run ≠ some (.error e) := by
  have h1 : (1 : BitVec w).toNat = 1 % 2 ^ w := BitVec.toNat_ofNat 1 w
  have hno : a.uaddOverflow 1 = false := by
    simp only [BitVec.uaddOverflow, decide_eq_false_iff_not, h1]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [add, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h; rw [hno] at h; cases h
  · simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run]

/-- The number of options of an op is the size of the array that its preparation gives. -/
theorem optCount_eq {α : Type} {x : MemM (Nat × Array α)} {m m₁ : Mem} {li : Nat} {opts : Array α}
    (h : (x.run m).run = some (.ok ((li, opts), m₁))) : optCount ((·.2) <$> x) m = opts.size := by
  unfold optCount
  have : ((((·.2) <$> x) : MemM (Array α)).run m).run = some (.ok (opts, m₁)) := by
    rw [StateT.run_map, ExceptT.run_map, h]; rfl
  rw [this]

theorem casReadPrep_noErr {n align : Nat} {p : Ptr} {m : Mem} {b o : Nat}
    {blk : Block} (hacc : m.accessW p (intSize n) align = pure (b, blk, o))
    (hnr : NoRace m b o (intSize n) .atomicRead)
    (hloc : ∀ e, ((locIdx b o (intSize n)).run (m.recordAt b o (intSize n) .atomicRead)).run ≠
      some (.error e)) (e : Error) :
    ((casReadPrep n align p).run m).run ≠ some (.error e) := by
  intro h
  unfold casReadPrep at h
  rcases MemM.bind_err h with he1 | ⟨a₁, m₁, hg, h1⟩
  · exact MemM.get_err he1
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  rcases MemM.bind_err h1 with he2 | ⟨r, m₂, ha, h2⟩
  · have := MemM.lift_err he2; rw [hacc] at this; simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at this
  obtain ⟨ha, rfl⟩ := MemM.lift_ok ha
  rw [hacc] at ha; simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at ha; subst ha
  rcases MemM.bind_err h2 with he3 | ⟨_, m₃, hr, h3⟩
  · rw [recordAccess_run hnr] at he3; simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at he3
  obtain ⟨-, rfl⟩ := recordAccess_ok hr
  rcases MemM.bind_err h3 with he4 | ⟨li, m₄, hl, h4⟩
  · exact hloc e he4
  rcases MemM.bind_err h4 with he5 | ⟨a₅, m₅, hg, h5⟩
  · exact MemM.get_err he5
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  exact MemM.pure_err h5

theorem casPrep_noErr {n align : Nat} {succ fail : AtomicOrder} {p : Ptr} {expected : BitVec n} {m : Mem} {b o : Nat}
    {blk : Block} (hacc : m.accessW p (intSize n) align = pure (b, blk, o))
    (hnr : NoRace m b o (intSize n) .atomicRead)
    (hloc : ∀ e, ((locIdx b o (intSize n)).run (m.recordAt b o (intSize n) .atomicRead)).run ≠
      some (.error e)) (e : Error) :
    ((casPrep n succ fail align p expected).run m).run ≠ some (.error e) := by
  intro h
  unfold casPrep at h
  rcases MemM.bind_err h with he | ⟨⟨li, readable⟩, m₁, hp, h₁⟩
  · exact casReadPrep_noErr hacc hnr hloc e he
  rcases MemM.bind_err h₁ with he | ⟨a, m₂, hg, h₂⟩
  · exact MemM.get_err he
  exact MemM.pure_err h₂

theorem casMarkWrite_run {n align : Nat} {p : Ptr} {m : Mem} {b o : Nat} {blk : Block}
    (ha : m.accessW p (intSize n) align = pure (b, blk, o))
    (hnr : NoRace m b o (intSize n) .atomicWrite) :
    (casMarkWrite n align p).run m = pure ((), m.recordAt b o (intSize n) .atomicWrite) := by
  simp only [casMarkWrite, zig_unfold, ha, ExceptT.bindCont, Option.bind_some]
  exact recordAccess_run hnr

theorem cmpxchgAt_noErr {n c : Nat} {succ fail : AtomicOrder} {align : Nat} {p : Ptr}
    {expected new : BitVec n} {m : Mem}
    (hprep : ∀ e, ((casPrep n succ fail align p expected).run m).run ≠ some (.error e))
    (hpos : ∀ li opts m₁, ((casPrep n succ fail align p expected).run m).run =
        some (.ok ((li, opts), m₁)) →
      ∃ pos, opts[c]? = some pos ∧
        ∃ w, (intOfBytes n ((m₁.atomics[li]!).msgs[pos]!).bytes).run = some (.ok w))
    (hwrite : ∀ li opts m₁, ((casPrep n succ fail align p expected).run m).run =
        some (.ok ((li, opts), m₁)) →
      ∀ e, ((casMarkWrite n align p).run m₁).run ≠ some (.error e))
    (e : Error) : ((cmpxchgAt c succ fail align p expected new).run m).run ≠ some (.error e) := by
  intro h
  unfold cmpxchgAt at h
  rcases MemM.bind_err h with he1 | ⟨⟨li, opts⟩, m₁, hp, h1⟩
  · exact hprep e he1
  obtain ⟨pos, hpos, w, hw⟩ := hpos li opts m₁ hp
  simp only [hpos] at h1
  rcases MemM.bind_err h1 with he2 | ⟨a₂, m₂, hg, h2⟩
  · exact MemM.get_err he2
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  rcases MemM.bind_err h2 with he3 | ⟨old, m₃, hd, h3⟩
  · have := MemM.lift_err he3
    change ExceptT.run (intOfBytes n _) = _ at this
    rw [hw] at this; cases this
  obtain ⟨-, rfl⟩ := MemM.lift_ok hd
  split at h3
  · rcases MemM.bind_err h3 with he4 | ⟨_, m₄, hm, h4⟩
    · exact hwrite li opts _ hp e he4
    · rcases MemM.bind_err h4 with he5 | ⟨_, m₅, hr, h5⟩
      · exact rmwWrite_noErr e he5
      · exact MemM.pure_err h5
  · rw [MemM.readMsg_run] at h3
    exact MemM.pure_err h3

/-- One try of `os_unfair_lock` (`Thread.unfairTryAt`) does not throw if its preparation does not,
its choice is a message that holds `0` or the lock's handle bytes, and a success may write. -/
theorem unfairTryAt_noErr {c : Nat} {p : Ptr} {m : Mem}
    (hprep : ∀ e, ((casPrep 32 .acquire .relaxed 4 p (0 : BitVec 32)).run m).run ≠ some (.error e))
    (hpos : ∀ li opts m₁, ((casPrep 32 .acquire .relaxed 4 p (0 : BitVec 32)).run m).run =
        some (.ok ((li, opts), m₁)) →
      ∃ pos, opts[c]? = some pos ∧ (word0 ((m₁.atomics[li]!).msgs[pos]!).bytes = true ∨
        ((m₁.atomics[li]!).msgs[pos]!).bytes = unfairHeld))
    (hwrite : ∀ li opts m₁, ((casPrep 32 .acquire .relaxed 4 p (0 : BitVec 32)).run m).run =
        some (.ok ((li, opts), m₁)) →
      ∀ e, ((casMarkWrite 32 4 p).run m₁).run ≠ some (.error e))
    (e : Error) : ((Thread.unfairTryAt c p).run m).run ≠ some (.error e) := by
  intro h
  unfold Thread.unfairTryAt at h
  rcases MemM.bind_err h with he1 | ⟨⟨li, opts⟩, m₁, hp, h1⟩
  · exact hprep e he1
  obtain ⟨pos, hpos, hv⟩ := hpos li opts m₁ hp
  simp only [hpos] at h1
  rcases MemM.bind_err h1 with he2 | ⟨a₂, m₂, hg, h2⟩
  · exact MemM.get_err he2
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  split at h2
  · rcases MemM.bind_err h2 with he4 | ⟨_, m₄, hm, h4⟩
    · exact hwrite li opts _ hp e he4
    · rcases MemM.bind_err h4 with he5 | ⟨_, m₅, hr, h5⟩
      · exact rmwWriteOf_noErr e he5
      · exact MemM.pure_err h5
  · rename_i h0
    split at h2
    · rw [MemM.readMsg_run] at h2
      exact MemM.pure_err h2
    · rename_i hne
      rcases hv with hv | hv
      · exact h0 hv
      · exact hne (by simp [hv])

/-- The release of `os_unfair_lock_unlock` (`Thread.unfairReleaseAt`) does not throw if its
preparation does not and its choice is a message with the lock's handle bytes. -/
theorem unfairReleaseAt_noErr {c : Nat} {p : Ptr} {m : Mem}
    (hprep : ∀ e, ((loadPrep 32 .release 4 p true).run m).run ≠ some (.error e))
    (hpos : ∀ li opts m₁, ((loadPrep 32 .release 4 p true).run m).run =
        some (.ok ((li, opts), m₁)) →
      ∃ pos, opts[c]? = some pos ∧ ((m₁.atomics[li]!).msgs[pos]!).bytes = unfairHeld)
    (e : Error) : ((Thread.unfairReleaseAt c p).run m).run ≠ some (.error e) := by
  intro h
  unfold Thread.unfairReleaseAt at h
  rcases MemM.bind_err h with he1 | ⟨⟨li, opts⟩, m₁, hp, h1⟩
  · exact hprep e he1
  obtain ⟨pos, hpos, hv⟩ := hpos li opts m₁ hp
  simp only [hpos] at h1
  rcases MemM.bind_err h1 with he2 | ⟨a₂, m₂, hg, h2⟩
  · exact MemM.get_err he2
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  split at h2
  · exact rmwWrite_noErr e h2
  · rename_i hne; exact hne (by simp [hv])

/-- An RMW on an enum does not throw, if the integer RMW does not and its old value decodes. -/
theorem atomicRmwAs_noErr {α : Type} {n : Nat} [Packed α n] {c : Nat} {op : RmwOp}
    {ord : AtomicOrder} {align : Nat} {p : Ptr} {v : α} {m : Mem}
    (hrmw : ∀ e, ((atomicRmwAt c op false ord align p (Packed.toBits v)).run m).run ≠
      some (.error e))
    (hdec : ∀ b m', ((atomicRmwAt c op false ord align p (Packed.toBits v)).run m).run =
      some (.ok (b, m')) → ∃ r, (Packed.ofBits? (α := α) b).run = some (.ok r))
    (e : Error) : ((atomicRmwAs c op ord align p v).run m).run ≠ some (.error e) := by
  intro h
  unfold atomicRmwAs at h
  rcases MemM.bind_err h with he1 | ⟨b, m₁, hb, h1⟩
  · exact hrmw e he1
  obtain ⟨r, hr⟩ := hdec b m₁ hb
  have := MemM.lift_err h1
  rw [hr] at this; cases this

/-- A `cmpxchg` on an enum does not throw, if the integer one does not and a value read on
failure decodes. -/
theorem cmpxchgAs_noErr {α : Type} {n : Nat} [Packed α n] {c : Nat} {succ fail : AtomicOrder}
    {align : Nat} {p : Ptr} {expected new : α} {m : Mem}
    (hcas : ∀ e, ((cmpxchgAt c succ fail align p (Packed.toBits expected)
      (Packed.toBits new)).run m).run ≠ some (.error e))
    (hdec : ∀ b m', ((cmpxchgAt c succ fail align p (Packed.toBits expected)
      (Packed.toBits new)).run m).run = some (.ok (some b, m')) →
      ∃ r, (Packed.ofBits? (α := α) b).run = some (.ok r))
    (e : Error) : ((cmpxchgAs c succ fail align p expected new).run m).run ≠ some (.error e) := by
  intro h
  unfold cmpxchgAs at h
  rcases MemM.bind_err h with he1 | ⟨o, m₁, ho, h1⟩
  · exact hcas e he1
  cases o with
  | none => exact MemM.pure_err h1
  | some b =>
    obtain ⟨r, hr⟩ := hdec b m₁ ho
    dsimp only at h1
    rw [map_eq_pure_bind] at h1
    rcases MemM.bind_err h1 with he2 | ⟨_, m₂, hl, h2⟩
    · have := MemM.lift_err he2; rw [hr] at this; cases this
    · exact MemM.pure_err h2

/-- A `cmpxchg` can always read the newest message. -/
theorem casOpts_ne {n : Nat} {m : Mem} {li : Nat} {succ fail : AtomicOrder} {e : BitVec n}
    (h0 : 0 < (m.atomics[li]!).msgs.size) : 0 < (casOpts m li succ fail e).size := by
  have hf := floorPos_lt h0
  have hmem : (m.atomics[li]!).msgs.size - 1 ∈ casOpts m li succ fail e := by
    unfold casOpts casStrongOpts
    rw [Array.mem_filter]
    refine ⟨?_, by simp [ALoc.hasRmwAfter_last, scReadOk_newest]⟩
    unfold readOpts
    rw [Array.mem_filter]
    refine ⟨Array.mem_map.mpr ⟨0, Array.mem_range.mpr (by omega), by omega⟩, by simp⟩
  exact Array.size_pos_of_mem hmem

theorem storePrep_noErr {n align : Nat} {ord : AtomicOrder} {p : Ptr} {m : Mem} {b o : Nat}
    {blk : Block} (hacc : m.accessW p (intSize n) align = pure (b, blk, o))
    (hnr : NoRace m b o (intSize n) .atomicWrite)
    (hloc : ∀ e, ((locIdx b o (intSize n)).run (m.recordAt b o (intSize n) .atomicWrite)).run ≠
      some (.error e)) (e : Error) :
    ((storePrep n ord align p).run m).run ≠ some (.error e) := by
  intro h
  unfold storePrep at h
  rcases MemM.bind_err h with he1 | ⟨a₁, m₁, hg, h1⟩
  · exact MemM.get_err he1
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  rcases MemM.bind_err h1 with he2 | ⟨r, m₂, ha, h2⟩
  · have := MemM.lift_err he2; rw [hacc] at this; simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at this
  obtain ⟨ha, rfl⟩ := MemM.lift_ok ha
  rw [hacc] at ha; simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at ha; subst ha
  rcases MemM.bind_err h2 with he3 | ⟨_, m₃, hr, h3⟩
  · rw [recordAccess_run hnr] at he3; simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at he3
  obtain ⟨-, rfl⟩ := recordAccess_ok hr
  rcases MemM.bind_err h3 with he4 | ⟨li, m₄, hl, h4⟩
  · exact hloc e he4
  rcases MemM.bind_err h4 with he5 | ⟨a₅, m₅, hg, h5⟩
  · exact MemM.get_err he5
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  exact MemM.pure_err h5

theorem atomicStoreAt_noErr {n c : Nat} {ord : AtomicOrder} {align : Nat} {p : Ptr} {v : BitVec n}
    {m : Mem} (hprep : ∀ e, ((storePrep n ord align p).run m).run ≠ some (.error e))
    (hslot : ∀ li slots m₁, ((storePrep n ord align p).run m).run = some (.ok ((li, slots), m₁)) →
      c < slots.size)
    (e : Error) : ((atomicStoreAt c ord align p v).run m).run ≠ some (.error e) := by
  intro h
  unfold atomicStoreAt at h
  rcases MemM.bind_err h with he1 | ⟨⟨li, slots⟩, m₁, hp, h1⟩
  · exact hprep e he1
  have hc := hslot li slots m₁ hp
  dsimp only at h1
  rw [Array.getElem?_eq_getElem hc] at h1
  rcases MemM.bind_err h1 with he2 | ⟨a₂, m₂, hg, h2⟩
  · exact MemM.get_err he2
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  rcases MemM.bind_err h2 with he3 | ⟨_, m₃, hi, h3⟩
  · exact MemM.modify_err he3
  · exact MemM.modify_err h3

/-- What a join did (`Thread.join`). -/
theorem join_eq {m m' : Mem} {tid : ThreadId}
    (h : ((Thread.join tid).run m).run = some (.ok ((), m'))) :
    ∃ rec, m.threads[tid]? = some rec ∧ rec.joined = false ∧ m' = { m with
      clocks := m.clocks.set! m.current
        (VClock.merge (VClock.bump (m.clocks[m.current]!) m.current) (m.clocks[tid]!)),
      threads := m.threads.set! tid { rec with joined := true },
      scOff := m.scOffIf (!m.onSc tid) } := by
  have hv := join_valid h
  rw [join_run_eq] at h
  cases hr : m.threads[tid]? with
  | none => simp [hr] at h
  | some rec =>
    rw [hr] at h
    simp only [hv, ↓reduceIte, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
    refine ⟨rec, rfl, ?_, h.2.symm⟩
    simp only [Thread.joinValid, hr, Bool.and_eq_true, Bool.not_eq_true'] at hv
    exact hv.1.1.2

/-- An allocation gives no error but `.stackOverflow`: no room in the address space or the
stack budget (STK-01). -/
theorem alloc_err {m : Mem} {kind : BlockKind} {size align : Nat} {e : Error}
    (h : ((alloc kind size align).run m).run = some (.error e)) : e = .stackOverflow := by
  cases hroom : m.allocOk kind size align
  · rw [alloc_run_noRoom m hroom] at h; cases h; rfl
  · rw [alloc_run_eq m hroom] at h; cases h

/-- An allocation throws only `.stackOverflow` (`alloc_err`). -/
theorem alloc_native {kind : BlockKind} {size align : Nat} {m : Mem} :
    ∀ e, ((alloc kind size align).run m).run = some (.error e) → e.nativeStops :=
  fun _ he => by rw [alloc_err he]; rfl

/-- An allocation with room (`Mem.allocOk`) gives no error. -/
theorem alloc_noErr {m : Mem} {kind : BlockKind} {size align : Nat}
    (hroom : m.allocOk kind size align = true) (e : Error) :
    ((alloc kind size align).run m).run ≠ some (.error e) := by
  rw [alloc_run_eq m hroom]; intro h; cases h

/-- A free of a live block that is not a `const` global, whose end races with no access
(`Mem.freeRaces`), gives no error. -/
theorem free_noErr {m : Mem} {b : Nat} {blk : Block} (hb : m.blocks[b]? = some blk)
    (hl : blk.live = true) (hnr : m.freeRaces b blk.bytes.size = false)
    (hk : blk.kind ≠ .constGlobal) (e : Error) :
    ((free ⟨some b, 0⟩).run m).run ≠ some (.error e) := by
  intro h
  unfold free at h
  rcases MemM.bind_err h with h₀ | ⟨a₁, m₁, hg, h₁⟩
  · exact MemM.get_err h₀
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  simp only [hb, hl, hnr] at h₁
  simp [hk] at h₁

/-- What a fork does (`Thread.fork`): the new thread's id is the number of threads; the parent's
clock is bumped, and the child gets a copy. -/
theorem fork_run (m : Mem) :
    (Thread.fork.run m).run = some (.ok (m.threads.size, { m with
      clocks := (m.clocks.set! m.current (VClock.bump (m.clocks[m.current]!) m.current)).push
        (VClock.bump (m.clocks[m.current]!) m.current),
      threads := m.threads.push { spawner := m.current, joined := false },
      born := m.born.push (VClock.bump (m.clocks[m.current]!) m.current),
      scOff := if m.onSc m.current then m.scOff else m.scOff.push m.threads.size })) := rfl

/-- `fork_run` for a spawn or a deferred task (`Thread.forkWith`). -/
theorem forkWith_run (gt : Bool) (m : Mem) :
    ((Thread.forkWith gt).run m).run = some (.ok (m.threads.size, { m with
      clocks := (m.clocks.set! m.current (VClock.bump (m.clocks[m.current]!) m.current)).push
        (VClock.bump (m.clocks[m.current]!) m.current),
      threads := m.threads.push { spawner := m.current, joined := false, gated := gt },
      born := m.born.push (VClock.bump (m.clocks[m.current]!) m.current),
      scOff := if !gt && m.onSc m.current then m.scOff else m.scOff.push m.threads.size })) := rfl

/-! ## Frames: steps that change only clocks, `current` or `seen` -/

theorem getElem!_set!_ite {α : Type} [Inhabited α] (xs : Array α) (i u : Nat) (v : α) :
    (xs.set! i v)[u]! = if u = i ∧ i < xs.size then v else xs[u]! := by
  by_cases hu : u < xs.size
  · rw [getElem!_pos _ u (by simp [hu]), getElem!_pos xs u hu]
    simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds hu]
    by_cases h : i = u
    · subst h; simp [hu]
    · simp [h, Ne.symm h]
  · rw [getElem!_neg _ u (by simp [hu]), getElem!_neg xs u hu]
    split
    · rename_i h; exact absurd (h.1 ▸ h.2) hu
    · rfl

/-! ## The end of a block after the joins -/

/-- Every thread's clock is below the current thread's (each other thread joined into it):
the end of a block then races with no access (`Mem.freeRaces`). -/
def _root_.Zig.Mem.ClocksLe (m : Mem) : Prop :=
  ∀ u < m.clocks.size, VClock.le (m.clocks[u]!) (m.clocks[m.current]!) = true

theorem _root_.Zig.Mem.ClocksLe.freeRaces {m : Mem} (h : m.ClocksLe) (b n : Nat) : m.freeRaces b n = false :=
  freeRaces_of_le h

/-- A record by the current thread keeps `ClocksLe`. -/
theorem _root_.Zig.Mem.ClocksLe.recordAt {m : Mem} (h : m.ClocksLe) (b o n : Nat) (k : AccessKind) :
    (m.recordAt b o n k).ClocksLe := by
  intro u hu
  have hs : (m.recordAt b o n k).clocks.size = m.clocks.size := by simp [Mem.recordAt]
  rw [hs] at hu
  show VClock.le ((m.clocks.set! m.current (VClock.bump (m.clocks[m.current]!) m.current))[u]!)
    ((m.clocks.set! m.current (VClock.bump (m.clocks[m.current]!) m.current))[m.current]!) = true
  rw [getElem!_set!_ite, getElem!_set!_ite]
  by_cases hc : m.current < m.clocks.size
  · rw [if_pos (⟨rfl, hc⟩ : m.current = m.current ∧ m.current < m.clocks.size)]
    split
    · exact VClock.le_refl _
    · exact VClock.le_trans (h u hu) (VClock.le_bump _ _)
  · rw [if_neg (fun h' => hc h'.2), if_neg (fun h' => hc h'.2)]; exact h u hu

theorem _root_.Zig.Mem.ClocksLe.readAt {m : Mem} (h : m.ClocksLe) (blk : Block) (b o n : Nat)
    (k : AccessKind) : (m.readAt blk b o n k).ClocksLe :=
  Mem.readAt_cases (P := Mem.ClocksLe) h (h.recordAt b o n k)

/-- A join of `tid` by the current thread, whose clock was above every other thread's but
`tid`'s: after it, every clock is below the current thread's. -/
theorem _root_.Zig.Mem.ClocksLe.join {m m' : Mem} {tid : ThreadId}
    (h : ((Thread.join tid).run m).run = some (.ok ((), m'))) (hc : m.current < m.clocks.size)
    (hall : ∀ u < m.clocks.size, u ≠ tid → VClock.le (m.clocks[u]!) (m.clocks[m.current]!) = true) :
    m'.ClocksLe := by
  obtain ⟨rec, -, -, rfl⟩ := join_eq h
  intro u hu
  simp only [Array.size_set!] at hu
  show VClock.le ((m.clocks.set! m.current _)[u]!) ((m.clocks.set! m.current _)[m.current]!) = true
  rw [getElem!_set!_ite, getElem!_set!_ite,
    if_pos (⟨rfl, hc⟩ : m.current = m.current ∧ m.current < m.clocks.size)]
  split
  · exact VClock.le_refl _
  · rename_i hne
    by_cases ht : u = tid
    · subst ht; exact VClock.le_merge_right _ _
    · exact VClock.le_trans (hall u hu ht)
        (VClock.le_trans (VClock.le_bump _ _) (VClock.le_merge_left _ _))

/-- The join of the other thread of two (`main` is 0, the child 1). -/
theorem _root_.Zig.Mem.ClocksLe.join2 {m m' : Mem}
    (h : ((Thread.join 1).run { m with current := 0 }).run = some (.ok ((), m')))
    (hcs : m.clocks.size = 2) : m'.ClocksLe :=
  Zig.Mem.ClocksLe.join h (by show 0 < m.clocks.size; omega) fun u hu h1 => by
    have : u = 0 := by simp only at hu; omega
    subst this; exact VClock.le_refl _

/-- An acquire (`acqM`) by the current thread keeps `ClocksLe`. -/
theorem _root_.Zig.Mem.ClocksLe.acqM {m : Mem} (h : m.ClocksLe) (c : VClock) :
    (Proto.acqM m c).ClocksLe := by
  intro u hu
  have hs : (Proto.acqM m c).clocks.size = m.clocks.size := by simp [Proto.acqM]
  rw [hs] at hu
  show VClock.le ((m.clocks.set! m.current (VClock.merge (m.clocks[m.current]!) c))[u]!)
    ((m.clocks.set! m.current (VClock.merge (m.clocks[m.current]!) c))[m.current]!) = true
  rw [getElem!_set!_ite, getElem!_set!_ite]
  by_cases hc : m.current < m.clocks.size
  · rw [if_pos (⟨rfl, hc⟩ : m.current = m.current ∧ m.current < m.clocks.size)]
    split
    · exact VClock.le_refl _
    · exact VClock.le_trans (h u hu) (VClock.le_merge_left _ _)
  · rw [if_neg (fun h' => hc h'.2), if_neg (fun h' => hc h'.2)]; exact h u hu

/-- An atomic load (`loadM`) by the current thread keeps `ClocksLe`. -/
theorem _root_.Zig.Mem.ClocksLe.loadM {m : Mem} (h : m.ClocksLe) (li : Nat) (ord : AtomicOrder)
    (msg : Msg) : (Proto.loadM m li ord msg).ClocksLe := by
  unfold Proto.loadM
  split
  · exact Zig.Mem.ClocksLe.acqM (m := Proto.observeM m li msg.id) h _
  · exact h

/-- From the joins: each thread's clock below the current thread's, as many clocks as threads. -/
theorem _root_.Zig.Mem.ClocksLe.of_threads {m : Mem} (hcs : m.clocks.size = m.threads.size)
    (h : ∀ u < m.threads.size, VClock.le (m.clocks[u]!) (m.clocks[m.current]!) = true) :
    m.ClocksLe := fun u hu => h u (hcs ▸ hu)


theorem getElem!_push {α : Type} [Inhabited α] (xs : Array α) (v : α) (u : Nat) :
    (xs.push v)[u]! = if u < xs.size then xs[u]! else if u = xs.size then v else default := by
  by_cases hu : u < xs.size
  · rw [getElem!_pos _ u (by simp; omega), getElem!_pos xs u hu, Array.getElem_push_lt hu]
    simp [hu]
  · by_cases he : u = xs.size
    · subst he; rw [getElem!_pos _ _ (by simp)]; simp
    · rw [getElem!_neg _ u (by simp; omega)]; simp [hu, he]

/-- `m'` is `m` with clocks that are not smaller. -/
structure Grows (m m' : Mem) : Prop where
  threads : m'.threads = m.threads
  blocks : m'.blocks = m.blocks
  atomics : m'.atomics = m.atomics
  footprint : m'.footprint = m.footprint
  waiters : m'.waiters = m.waiters
  csize : m'.clocks.size = m.clocks.size
  cle : ∀ u : Nat, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true

theorem curBytes_congr {m m' : Mem} (h : m'.blocks = m.blocks) (b o len : Nat) :
    curBytes m' b o len = curBytes m b o len := by
  unfold curBytes; rw [h]

/-- The bytes do not depend on the running thread: a stop's facts name `m`, its steps run at
`{ m with current := t }`. -/
theorem curBytes_current (m : Mem) (t : ThreadId) (b o len : Nat) :
    curBytes { m with current := t } b o len = curBytes m b o len := rfl

theorem Grows.trans {m₁ m₂ m₃ : Mem} (h₁ : Grows m₁ m₂) (h₂ : Grows m₂ m₃) : Grows m₁ m₃ :=
  ⟨h₂.threads.trans h₁.threads, h₂.blocks.trans h₁.blocks, h₂.atomics.trans h₁.atomics,
    h₂.footprint.trans h₁.footprint, h₂.waiters.trans h₁.waiters, h₂.csize.trans h₁.csize,
    fun u => VClock.le_trans (h₁.cle u) (h₂.cle u)⟩

theorem grows_current (m : Mem) (u : ThreadId) : Grows m { m with current := u } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => VClock.le_refl _⟩

theorem grows_observe (m : Mem) (li id : Nat) : Grows m (observeM m li id) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => VClock.le_refl _⟩

theorem grows_acq (m : Mem) (c : VClock) : Grows m (acqM m c) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by simp [acqM], fun u => ?_⟩
  simp only [acqM]
  rw [getElem!_set!_ite]
  split
  · rename_i h; rw [h.1]; exact VClock.le_merge_left _ _
  · exact VClock.le_refl _

theorem grows_leaveSc (m : Mem) (b : Bool) : Grows m (m.leaveSc b) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => VClock.le_refl _⟩

theorem grows_loadM (m : Mem) (li : Nat) (ord : AtomicOrder) (msg : Msg) :
    Grows m (loadM m li ord msg) := by
  unfold loadM
  split
  · exact ((grows_observe _ _ _).trans (grows_leaveSc _ _)).trans (grows_acq _ _)
  · exact (grows_observe _ _ _).trans (grows_leaveSc _ _)

theorem loadM_current (m : Mem) (li : Nat) (ord : AtomicOrder) (msg : Msg) :
    (loadM m li ord msg).current = m.current := by
  unfold loadM; split <;> rfl

theorem acqM_clock (m : Mem) (c : VClock) (h : m.current < m.clocks.size) :
    (acqM m c).clocks[m.current]! = VClock.merge (m.clocks[m.current]!) c := by
  simp only [acqM]; rw [getElem!_set!_ite]; simp [h]

/-- After an acquire read of `msg`, the thread's clock is above the message's release clock. -/
theorem loadM_acq_le (m : Mem) (li : Nat) (msg : Msg) {t : ThreadId} (ht : m.current = t)
    (h : t < m.clocks.size) : VClock.le msg.relClock ((loadM m li .acquire msg).clocks[t]!) = true := by
  subst ht
  unfold loadM
  simp only [AtomicOrder.isAcq, ↓reduceIte]
  change VClock.le _ ((acqM (observeM m li msg.id) msg.relClock).clocks[(observeM m li msg.id).current]!) = true
  rw [acqM_clock (observeM m li msg.id) msg.relClock h]
  exact VClock.le_merge_right _ _

/-- The clock `c` happened before every thread. -/
def Before (m : Mem) (c : VClock) : Prop :=
  ∀ u < m.threads.size, VClock.le c (m.clocks[u]!) = true

theorem before_grow {m m' : Mem} (hg : Grows m m') {c : VClock} (h : Before m c) : Before m' c :=
  fun u hu => VClock.le_trans (h u (hg.threads ▸ hu)) (hg.cle u)

/-- Two block numbers that differ (`omega` does not see through `BlockId`). -/
theorem blk_ne {x : BlockId} {a b : Nat} (ha : x = a) (hb : x = b) (hab : a ≠ b) : False :=
  hab (ha.symm.trans hb)

/-! ## Blocks -/

/-- Block `b` is a live stack block of `size` bytes whose address is a multiple of `a`. -/
def BlkAt (m : Mem) (b size a : Nat) : Prop :=
  ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧ blk.bytes.size = size ∧
    blk.kind = .stack ∧ blk.addr % a = 0

/-- A pointer `k` bytes into a block of `size` bytes (one past the end included) is formed
(`ptrProject`, MM-3). -/
theorem BlkAt.ptrProject_run {b size a o k : Nat} (hb : BlkAt m b size a) (hk : o + k ≤ size) :
    (ptrProject ⟨some b, (o : Int)⟩ (·.add k)).run m = pure ((⟨some b, (o : Int)⟩ : Ptr).add k, m) := by
  obtain ⟨blk, hblk, -, hsz, -⟩ := hb
  exact ptrProject_block_run hblk rfl (by simp) (by simp; omega)

/-- A `BlkAt` block is no `const` global: a read of it is recorded (`Mem.readAt_of_ne`). -/
theorem BlkAt.kind_ne {b size a : Nat} {blk : Block} (h : BlkAt m b size a)
    (hb : m.blocks[b]? = some blk) : blk.kind ≠ .constGlobal := by
  obtain ⟨blk', hb', -, -, hk, -⟩ := h
  rw [hb] at hb'; cases hb'; rw [hk]; decide

theorem alignUp_mod (n a : Nat) (ha : 0 < a) : alignUp n a % a = 0 := by
  unfold alignUp
  rw [ite_eq_right (by omega)]
  exact Nat.mul_mod_left _ _

/-- An access inside a block of `BlkAt`, aligned. -/
theorem access_blk {m : Mem} {b size a' o len a : Nat} (h : BlkAt m b size a')
    (hfit : o + len ≤ size) (hal : ∀ A : Nat, A % a' = 0 → (A + o) % a = 0) {p : Ptr}
    (hp : p = ⟨some b, ((o : Nat) : Int)⟩) :
    ∃ blk, m.blocks[b]? = some blk ∧ blk.kind ≠ .constGlobal ∧ blk.bytes.size = size ∧
      m.access p len a = pure (b, blk, o) := by
  obtain ⟨blk, hb, hl, hs, hk, ha⟩ := h
  subst hp
  refine ⟨blk, hb, by rw [hk]; decide, hs, ?_⟩
  have := access_of (m := m) (p := ⟨some b, ((o : Nat) : Int)⟩) (n := len) (a := a) rfl hb hl
    (by simp) (by simp; omega) (by simpa using hal _ ha) (by simp [hk])
  simpa using this

/-- A write inside block `b` keeps `BlkAt` of every block. -/
theorem BlkAt.write {m : Mem} {b o : Nat} {blk : Block} {bs : Array Byte}
    (hb : m.blocks[b]? = some blk) (hfit : o + bs.size ≤ blk.bytes.size) {b' sz a : Nat}
    (h : BlkAt m b' sz a) : BlkAt (m.write b blk o bs) b' sz a := by
  obtain ⟨blk', hb', hl, hs, hkd, ha⟩ := h
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  simp only [BlkAt, Mem.write, Array.set!_eq_setIfInBounds]
  by_cases hbb : b = b'
  · subst hbb
    rw [hb] at hb'; cases hb'
    rw [Array.getElem?_setIfInBounds_self_of_lt hlt]
    exact ⟨_, rfl, hl, by rw [writeBytes_size _ _ _ hfit]; exact hs, hkd, ha⟩
  · rw [Array.getElem?_setIfInBounds_ne hbb]
    exact ⟨blk', hb', hl, hs, hkd, ha⟩

theorem BlkAt.congr {m m' : Mem} (h : m'.blocks = m.blocks) {b sz a : Nat} (hb : BlkAt m b sz a) :
    BlkAt m' b sz a := by
  unfold BlkAt; rw [h]; exact hb

/-- A new stack block is `BlkAt` its id, at an address aligned to its alignment: all that holds
for every placement (`Mem.allocAddr_mod`). -/
theorem BlkAt.alloc (m : Mem) (size a : Nat) (ha : 0 < a) :
    BlkAt (m.afterAlloc .stack size a) m.blocks.size size a :=
  ⟨{ bytes := Array.replicate size .undef, align := a, kind := .stack, live := true,
      addr := m.allocAddr .stack size a }, by simp [Mem.afterAlloc], rfl, by simp, rfl,
    m.allocAddr_mod .stack size a ha⟩

/-- An allocation keeps `BlkAt` of every existing block. -/
theorem BlkAt.afterAlloc {m : Mem} {b sz a : Nat} (h : BlkAt m b sz a) (kind : BlockKind)
    (size al : Nat) : BlkAt (m.afterAlloc kind size al) b sz a := by
  obtain ⟨blk, hb, hl, hs, hk, ha⟩ := h
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  exact ⟨blk, by simp [Mem.afterAlloc, Array.getElem?_push, Nat.ne_of_lt hlt, hb], hl, hs, hk, ha⟩

/-- After a write of `bs` at `o` of block `b`: `bs` there. -/
theorem curBytes_write_same {m : Mem} {b o : Nat} {blk : Block} {bs : Array Byte}
    (hb : m.blocks[b]? = some blk) (hfit : o + bs.size ≤ blk.bytes.size) :
    curBytes (m.write b blk o bs) b o bs.size = bs := by
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  unfold curBytes
  simp only [Mem.write, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt hlt,
    Option.map_some, Option.getD_some]
  exact extract_writeBytes _ _ _ hfit

/-- After a write of `bs` at `o` of block `b`: the same bytes in another block, or in a range of
`b` that does not overlap. -/
theorem curBytes_write_other {m : Mem} {b o : Nat} {blk : Block} {bs : Array Byte}
    (hb : m.blocks[b]? = some blk) (hfit : o + bs.size ≤ blk.bytes.size) {b' o' len : Nat}
    (hd : b ≠ b' ∨ b' = b ∧ o' + len ≤ blk.bytes.size ∧ (o + bs.size ≤ o' ∨ o' + len ≤ o)) :
    curBytes (m.write b blk o bs) b' o' len = curBytes m b' o' len := by
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  unfold curBytes
  rcases hd with hne | ⟨rfl, h', hd⟩
  · simp only [Mem.write, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne hne]
  · simp only [Mem.write, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt hlt,
      hb, Option.map_some, Option.getD_some]
    exact extract_writeBytes_disjoint _ _ _ _ _ hfit h' hd

/-! ## Before the first spawn -/

/-- `main` alone, before its first spawn: no atomic location; each access so far is `main`'s
write. -/
structure Solo (m : Mem) : Prop where
  at0 : m.atomics = #[]
  thr : m.threads = #[{ spawner := 0, joined := true }]
  clk : m.clocks.size = 1
  cur : m.current = 0
  fp : ∀ e ∈ m.footprint, e.kind = .write ∧ e.tid = 0 ∧ VClock.le e.clock (m.clocks[0]!) = true

theorem Solo.noRace {m : Mem} (h : Solo m) (b o n : Nat) : NoRace m b o n .write :=
  noRace_of fun e he _ _ _ => .inl (by rw [h.cur]; exact (h.fp e he).2.2)

/-- `main`'s store before its first spawn, inside block `b`: `Solo` and each `BlkAt` hold after
it, `main`'s clock is bumped, the bytes it wrote are the value's encoding, and other bytes
stay. -/
theorem solo_store {α : Type} [Enc α] {m m' : Mem} {b sz al o a : Nat} {v : α} (h : Solo m)
    (hb : BlkAt m b sz al) (hfit : o + (Enc.encode v).size ≤ sz)
    (hal : ∀ A : Nat, A % al = 0 → (A + o) % a = 0)
    (hs : ((store a ⟨some b, (o : Int)⟩ v).run m).run = some (.ok ((), m'))) :
    Solo m' ∧ (∀ b' sz' al', BlkAt m b' sz' al' → BlkAt m' b' sz' al') ∧
      m'.clocks[0]! = VClock.bump (m.clocks[0]!) 0 ∧
      curBytes m' b o (Enc.encode v).size = Enc.encode v ∧
      ∀ b' o' len, (b ≠ b' ∨ b' = b ∧ o' + len ≤ sz ∧ (o + (Enc.encode v).size ≤ o' ∨ o' + len ≤ o)) →
        curBytes m' b' o' len = curBytes m b' o' len := by
  obtain ⟨b₁, blk, o₁, hacc, -, rfl⟩ := store_ok hs
  obtain ⟨blk₀, hb₀, -, hs₀, hacc₀⟩ := access_blk (p := ⟨some b, (o : Int)⟩)
    (len := (Enc.encode v).size) (a := a) hb hfit hal rfl
  rw [hacc₀] at hacc
  cases hacc
  have hfit' : o + (Enc.encode v).size ≤ blk.bytes.size := by rw [hs₀]; exact hfit
  have hbr : (m.recordAt b o (Enc.encode v).size .write).blocks[b]? = some blk := hb₀
  have hc0 : ((m.recordAt b o (Enc.encode v).size .write).write b blk o (Enc.encode v)).clocks[0]! =
      VClock.bump (m.clocks[0]!) 0 := by
    simp only [Mem.write, Mem.recordAt, h.cur]; rw [getElem!_set!_ite]; simp [h.clk]
  refine ⟨?_, fun b' sz' al' hb' => BlkAt.write hbr hfit' hb', hc0, curBytes_write_same hbr hfit',
    fun b' o' len hd => ?_⟩
  · refine ⟨h.at0, h.thr, by simp [Mem.write, Mem.recordAt, h.clk], h.cur, fun e he => ?_⟩
    simp only [Mem.write, Mem.recordAt, Array.mem_push] at he
    rw [hc0]
    rcases he with he | rfl
    · obtain ⟨h1, h2, h3⟩ := h.fp e he
      exact ⟨h1, h2, VClock.le_trans h3 (VClock.le_bump _ _)⟩
    · exact ⟨rfl, h.cur, by rw [h.cur]; exact VClock.le_refl _⟩
  · rcases hd with hne | ⟨rfl, h1, h2⟩
    · exact curBytes_write_other hbr hfit' (.inl hne)
    · exact curBytes_write_other hbr hfit' (.inr ⟨rfl, by rw [hs₀]; exact h1, h2⟩)

theorem solo_store_noErr {α : Type} [Enc α] {m : Mem} {b sz al o a : Nat} {v : α} (h : Solo m)
    (hb : BlkAt m b sz al) (hfit : o + (Enc.encode v).size ≤ sz)
    (hal : ∀ A : Nat, A % al = 0 → (A + o) % a = 0) (e : Error) :
    ((store a ⟨some b, (o : Int)⟩ v).run m).run ≠ some (.error e) := by
  obtain ⟨blk₀, -, hk, -, hacc₀⟩ := access_blk (p := ⟨some b, (o : Int)⟩)
    (len := (Enc.encode v).size) (a := a) hb hfit hal rfl
  exact MemM.noErr_of_run (x := store a ⟨some b, (o : Int)⟩ v)
    (storeBytes_run hacc₀ hk (h.noRace _ _ _)) e

/-- The clocks after the first fork: both threads have the parent's bumped clock. -/
theorem fork_clocks_one {c : Array VClock} {b : VClock} (h : c.size = 1) (u : Nat) (hu : u < 2) :
    ((c.set! 0 b).push b)[u]! = b := by
  obtain ⟨c0, rfl⟩ : ∃ c0, c = #[c0] := by
    have : c.toList.length = 1 := by simpa using h
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp this
    exact ⟨x, Array.toList_inj.mp (by simp [hx])⟩
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rfl

/-! ## Errors of atomic ops (audit soundness-2026-10-14 S4)

An atomic op throws `.illegal` (a bad access, a race, an option out of range) or `.unspecified`:
a racing mixed-size access (`retireAt`), or message bytes that do not decode. In partial
correctness a proof must exclude the latter (`Error.nativeStops`). -/

/-- `locIdx` gives no error when there is no atomic location, or one at exactly these bytes. -/
theorem locIdx_noErr_single {m : Mem} {b o len : Nat}
    (h0 : m.atomics = #[] ∨ ∃ l, m.atomics = #[l] ∧ l.block = b ∧ l.off = o ∧ l.len = len)
    (e : Error) : ((locIdx b o len).run m).run ≠ some (.error e) := by
  refine locIdx_noErr (fun i hi => ?_) (fun hn l hl => ?_) e
  · rcases h0 with ha | ⟨l, ha, -, -, hll⟩
    · rw [ha] at hi; simp at hi
    · have := (Array.findIdx?_eq_some_iff_getElem.mp hi).1
      rw [ha] at this hi ⊢
      have : i = 0 := by simp at this; omega
      subst this; exact hll
  · rcases h0 with ha | ⟨l', ha, hlb, hlo, -⟩
    · rw [ha] at hl; simp at hl
    · rw [ha] at hl hn
      have : l = l' := by simpa using hl
      subst this
      simp [hlb, hlo] at hn

/-- An atomic store's preparation throws only `.illegal` if the location it finds raises no
mixed-size error (`hloc`). -/
theorem storePrep_native {n align : Nat} {ord : AtomicOrder} {p : Ptr} {m : Mem}
    (hloc : ∀ b blk o, m.accessW p (intSize n) align = pure (b, blk, o) →
      ∀ e, ((locIdx b o (intSize n)).run (m.recordAt b o (intSize n) .atomicWrite)).run ≠
        some (.error e)) :
    ∀ e, ((storePrep n ord align p).run m).run = some (.error e) → e.nativeStops := by
  unfold storePrep
  refine MemM.native_bind MemM.native_get fun m₁ _ hg => ?_
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  refine MemM.native_bind (MemM.native_lift fun e he => by rw [accessW_err he]; rfl)
    fun ⟨b, blk, o⟩ m₂ ha => ?_
  obtain ⟨ha, rfl⟩ := MemM.lift_ok ha
  refine MemM.native_bind recordAccess_native fun _ m₃ hr => ?_
  obtain ⟨-, rfl⟩ := recordAccess_ok hr
  exact MemM.native_bind (MemM.native_of_noErr (hloc b blk o ha)) fun _ _ _ =>
    MemM.native_bind MemM.native_get fun _ _ _ => MemM.native_pure

/-- An atomic store throws only `.illegal` if its preparation does. -/
theorem atomicStoreAt_native {n c : Nat} {ord : AtomicOrder} {align : Nat} {p : Ptr}
    {v : BitVec n} {m : Mem}
    (hprep : ∀ e, ((storePrep n ord align p).run m).run = some (.error e) → e.nativeStops) :
    ∀ e, ((atomicStoreAt c ord align p v).run m).run = some (.error e) → e.nativeStops := by
  unfold atomicStoreAt
  refine MemM.native_bind hprep fun ⟨li, slots⟩ _ _ => ?_
  dsimp only
  split
  · exact MemM.native_bind MemM.native_get fun _ _ _ =>
      MemM.native_bind MemM.native_modify fun _ _ _ => MemM.native_modify
  · exact MemM.native_throw rfl

/-- An atomic load's preparation throws only `.illegal` if the location it finds raises no
mixed-size error (`hloc`). -/
theorem loadPrep_native {n align : Nat} {ord : AtomicOrder} {p : Ptr} {m : Mem}
    (hloc : ∀ b blk o, m.access p (intSize n) align = pure (b, blk, o) →
      ∀ e, ((locIdx b o (intSize n)).run (m.recordAt b o (intSize n) .atomicRead)).run ≠
        some (.error e)) :
    ∀ e, ((loadPrep n ord align p false).run m).run = some (.error e) → e.nativeStops := by
  unfold loadPrep
  refine MemM.native_bind MemM.native_get fun m₁ _ hg => ?_
  obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine MemM.native_bind (MemM.native_lift fun e he => by rw [access_err he]; rfl)
    fun ⟨b, blk, o⟩ m₂ ha => ?_
  obtain ⟨ha, rfl⟩ := MemM.lift_ok ha
  refine MemM.native_bind recordAccess_native fun _ m₃ hr => ?_
  obtain ⟨-, rfl⟩ := recordAccess_ok hr
  exact MemM.native_bind (MemM.native_of_noErr (hloc b blk o ha)) fun _ _ _ =>
    MemM.native_bind MemM.native_get fun _ _ _ => MemM.native_pure

/-- An atomic load throws only `.illegal` if its preparation does and the message it reads
decodes (`hv`). -/
theorem atomicLoadAt_native {n c : Nat} {ord : AtomicOrder} {align : Nat} {p : Ptr} {m : Mem}
    (hprep : ∀ e, ((loadPrep n ord align p false).run m).run = some (.error e) → e.nativeStops)
    (hv : ∀ li opts m₁, ((loadPrep n ord align p false).run m).run = some (.ok ((li, opts), m₁)) →
      ∀ pos, opts[c]? = some pos →
        ∃ w, (intOfBytes n ((m₁.atomics[li]!).msgs[pos]!).bytes).run = some (.ok w)) :
    ∀ e, ((atomicLoadAt (n := n) c ord align p).run m).run = some (.error e) → e.nativeStops := by
  unfold atomicLoadAt
  refine MemM.native_bind hprep fun ⟨li, opts⟩ m₁ hp => ?_
  dsimp only
  split
  · rename_i pos hpos
    obtain ⟨w, hw⟩ := hv li opts m₁ hp pos hpos
    refine MemM.native_bind MemM.native_get fun a₂ m₂ hg => ?_
    obtain ⟨rfl, rfl⟩ := MemM.get_ok hg
    rw [MemM.readMsg_run]
    exact MemM.native_lift fun e he => by
      change ExceptT.run (intOfBytes n _) = _ at he; rw [hw] at he; cases he
  · exact MemM.native_throw rfl

/-! ### A word with one atomic location

The common case of an atomic word in a protocol: no atomic location yet, or one, at the word's
bytes, whose newest message has the block's bytes and no plain write since (`locIdx_single`). An
atomic op there finds its location without a mixed-size error, and an atomic load reads one of
the location's messages or the current bytes. A proof supplies `SingleLoc` and the decoding of
the messages from its invariant; the outcome facts below are general. -/

/-- At most one atomic location, at the bytes `o..o+len` of block `b`, coherent with them. -/
def SingleLoc (m : Mem) (b o len : Nat) : Prop :=
  m.atomics = #[] ∨ ∃ l, m.atomics = #[l] ∧ l.block = b ∧ l.off = o ∧ l.len = len ∧
    ALoc.lastBytes l = curBytes m b o len ∧ PlainLe m b o len l.lastClock

/-- An access that is not a plain write keeps `SingleLoc`. -/
theorem SingleLoc.recordAt {m : Mem} {b o len b' o' len' : Nat} {k : AccessKind}
    (h : SingleLoc m b o len) (hk : k ≠ .write) : SingleLoc (m.recordAt b' o' len' k) b o len := by
  rcases h with ha | ⟨l, ha, hlb, hlo, hll, hlast, hpl⟩
  · exact .inl ha
  refine .inr ⟨l, ha, hlb, hlo, hll, hlast, fun e he hh => ?_⟩
  simp only [Mem.recordAt, Array.mem_push] at he
  rcases he with he | rfl
  · exact hpl e he hh
  · exact absurd (plainHit_kind hh) hk

/-- With one atomic location, `locIdx` raises no error. -/
theorem SingleLoc.locIdx_noErr {m : Mem} {b o len : Nat} (h : SingleLoc m b o len) (e : Error) :
    ((locIdx b o len).run m).run ≠ some (.error e) :=
  locIdx_noErr_single (h.imp_right fun ⟨l, ha, hlb, hlo, hll, _⟩ => ⟨l, ha, hlb, hlo, hll⟩) e

/-- An atomic store to a word with one atomic location (`SingleLoc` at `p`) throws only errors
at which the native program stops. -/
theorem atomicStoreAt_native_single {n c : Nat} {ord : AtomicOrder} {align : Nat} {p : Ptr}
    {v : BitVec n} {m : Mem} (h : ∀ b, p.block = some b → SingleLoc m b p.off.toNat (intSize n)) :
    ∀ e, ((atomicStoreAt c ord align p v).run m).run = some (.error e) → e.nativeStops :=
  atomicStoreAt_native (storePrep_native fun b _ o ha => by
    obtain ⟨hpb, -, -, -, -, -, rfl⟩ := access_eq (accessW_pure ha).1
    exact ((h b hpb).recordAt (by decide)).locIdx_noErr)

/-- After `locIdx` at a word with one atomic location, each message of the location it returns
was a message of the location before, or is the first message, with the block's bytes. -/
theorem SingleLoc.locIdx_msgs {m m₁ : Mem} {b o len li : Nat} (h : SingleLoc m b o len)
    (hl : ((locIdx b o len).run m).run = some (.ok (li, m₁))) :
    ∀ k ∈ (m₁.atomics[li]!).msgs, (∃ l, m.atomics = #[l] ∧ k ∈ l.msgs) ∨
      (m.atomics = #[] ∧ k.bytes = curBytes m b o len) := by
  obtain ⟨rfl, l, k, rfl, ⟨h0, rfl⟩ | ha⟩ := locIdx_single h hl
  · intro x hx
    have : x = firstMsg m b o len := by simpa [firstLoc] using hx
    exact .inr ⟨h0, this ▸ rfl⟩
  · exact fun x hx => .inl ⟨l, ha, by simpa using hx⟩

/-- An atomic load of a word with one atomic location (`SingleLoc` at `p`) whose messages
decode (`hmsg`), and whose bytes decode if it has no location yet (`hcur`), throws only errors at which the native program stops. -/
theorem atomicLoadAt_native_single {n c : Nat} {ord : AtomicOrder} {align : Nat} {p : Ptr}
    {m : Mem} (h : ∀ b, p.block = some b → SingleLoc m b p.off.toNat (intSize n))
    (hmsg : ∀ l, m.atomics = #[l] → ∀ k ∈ l.msgs, ∃ w, (intOfBytes n k.bytes).run = some (.ok w))
    (hcur : m.atomics = #[] → ∀ b, p.block = some b →
      ∃ w, (intOfBytes n (curBytes m b p.off.toNat (intSize n))).run = some (.ok w)) :
    ∀ e, ((atomicLoadAt (n := n) c ord align p).run m).run = some (.error e) → e.nativeStops := by
  refine atomicLoadAt_native (loadPrep_native fun b _ o ha => by
    obtain ⟨hpb, -, -, -, -, -, rfl⟩ := access_eq ha
    exact ((h b hpb).recordAt (by decide)).locIdx_noErr) fun li opts m₁ hp pos hpos => ?_
  obtain ⟨b, blk, o, hacc, -, hl, rfl⟩ := loadPrep_ok hp
  simp only [Bool.false_eq_true, ↓reduceIte] at hacc hl
  obtain ⟨hpb, -, -, -, -, -, rfl⟩ := access_eq hacc
  have hlt := loadOpts_lt hpos
  have hmem : (m₁.atomics[li]!).msgs[pos]! ∈ (m₁.atomics[li]!).msgs := by
    rw [getElem!_pos (m₁.atomics[li]!).msgs pos hlt]; exact Array.getElem_mem hlt
  rcases ((h b hpb).recordAt (by decide)).locIdx_msgs hl _ hmem with ⟨l, ha, hk⟩ | hk
  · exact hmsg l ha _ hk
  · rw [hk.2]; exact hcur hk.1 b hpb

/-- The bytes that an access reads are the memory's current bytes there. -/
theorem curBytes_of_access {m : Mem} {p : Ptr} {n a b o : Nat} {blk : Block}
    (ha : m.access p n a = pure (b, blk, o)) :
    p.block = some b ∧ o = p.off.toNat ∧ curBytes m b o n = blk.bytes.extract o (o + n) := by
  obtain ⟨hpb, hblk, -, -, -, -, ho⟩ := access_eq ha
  exact ⟨hpb, ho, by unfold curBytes; rw [hblk]; rfl⟩

/-- A load of a `T` at `p` whose bytes in `m` are the encoding of a value decodes. -/
theorem Decodes.of_curBytes {T : Type} [Enc T] [LawfulEnc T] {a : Nat} {p : Ptr} {m : Mem} {v : T}
    (h : ∀ b, p.block = some b → curBytes m b p.off.toNat (Enc.size T) = Enc.encode v) :
    Decodes T a p m := by
  intro t b blk o ha
  obtain ⟨hpb, rfl, hc⟩ := curBytes_of_access ha
  rw [← hc, show curBytes { m with current := t } b p.off.toNat (Enc.size T) = _ from h b hpb, decodeLoad_of_decode (LawfulEnc.decode_encode _)]
  exact ⟨v, rfl⟩

/-- A futex wait on a word whose bytes in `m` encode a `u32` throws only errors at which the
native program stops. -/
theorem futexWait_native_of_curBytes {p : Ptr} {e : BitVec 32} {sh : Bool} {m : Mem} {v : BitVec 32}
    (h : ∀ b, p.block = some b → curBytes m b p.off.toNat 4 = Enc.encode v) :
    ∀ e', ((Thread.futexWait p e sh).run m).run = some (.error e') → e'.nativeStops :=
  futexWait_native fun b blk o ha => by
    obtain ⟨hpb, rfl, hc⟩ := curBytes_of_access ha
    rw [← hc, h b hpb]
    exact ⟨v, LawfulEnc.decode_encode v⟩

end Proto
end Conc
end Zig
