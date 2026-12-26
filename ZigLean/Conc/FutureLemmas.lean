import ZigLean.Conc.Lemmas
import ZigLean.Conc.Future

/-!
# Rules for `Io.Future` (`ZigLean/Conc/Future.lean`, C08)

Proof-only (it imports `ZigLean.Mem.Lemmas`), so it stays out of `ZigLean.lean`.

- **Result cells** (`Future.Holds slot r m`): every successful access of the result cells of the
  runtime record at `slot` reads bytes that decode to `r`. Only `blocks` matter
  (`Holds.of_blocks`): joins, forks, cancelation requests and reads keep it.
- **Completion** (`complete_holds`): the task's last step establishes `Holds` for the value it
  wrote; **take** (`take_eq`): a successful read of the result cells after the join returns it.
- **The future value**: a pending future reads back as itself (`decode_pending`), and so does a
  consumed one (`decode_consumed`), so a second `await` returns the stored result
  (`awaitC_consumed`) without a sync op.
- **The future protocol** (`futureProto`): a rely-guarantee protocol (`Zig.Conc.Proto`) for one
  task and its spawner. A task's ghost value records its runtime record and whether it has
  completed; the spawner's records the record and the task's thread. The invariant says that a
  completed task's record holds a result satisfying `R`. `task_wp` is the task side: a body
  whose results satisfy `R`, followed by `Future.complete`, ends with the protocol's `QKid`.
  The spawner's side is in the client proofs (`tests/roadmap/futures/Futures/Proofs.lean`).
-/

namespace Zig

namespace Future

variable {α : Type} [Enc α]

/-- Every successful access of the result cells of the runtime record at `slot`, by any thread
`t`, reads `r`. -/
def Holds (slot : Ptr) (r : α) (m : Mem) : Prop :=
  ∀ t b blk o,
    { m with current := t }.access (slot.add (resultOff α)) (Enc.size α) (Enc.align α) =
      pure (b, blk, o) →
    Enc.decode (blk.bytes.extract o (o + Enc.size α)) = pure r

theorem Holds.of_blocks {slot : Ptr} {r : α} {m m' : Mem} (h : Holds slot r m)
    (hb : m'.blocks = m.blocks) : Holds slot r m' := by
  intro t b blk o ha
  exact h t b blk o (by unfold Mem.access at ha ⊢; dsimp only at ha ⊢; rw [hb] at ha; exact ha)

/-- The value that a successful read of the result cells gives. -/
theorem load_eq {slot : Ptr} {r v : α} {m m' : Mem} (h : Holds slot r m)
    (hl : ((load α (Enc.align α) (slot.add (resultOff α))).run m).run = some (.ok (v, m'))) :
    v = r := by
  obtain ⟨b, blk, o, ha, -, hd, -⟩ := Conc.Proto.load_ok hl
  have := h _ b blk o ha
  rw [decodeLoad_of_decode this] at hd
  simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at hd
  exact hd.symm

/-- `take`: the value read is the one that the result cells hold. -/
theorem take_eq {slot : Ptr} {r v : α} {m m' : Mem} (h : Holds slot r m)
    (ht : ((take α slot).run m).run = some (.ok (v, m'))) : v = r := by
  unfold take at ht
  obtain ⟨v', m₁, hl, h₁⟩ := Conc.Proto.MemM.bind_ok ht
  obtain ⟨_, m₂, -, h₂⟩ := Conc.Proto.MemM.bind_ok h₁
  obtain ⟨rfl, -⟩ := Conc.Proto.MemM.pure_ok h₂
  exact load_eq h hl

/-- The run of a cancelation point. -/
theorem takeCancel_run (m : Mem) :
    (takeCancel.run m).run = some (.ok (if m.current ∈ m.cancels then
      (.error "Canceled",
        { m with scOff := m.scOffIf true, cancels := m.cancels.erase m.current }) else (.ok (), m))) := by
  unfold takeCancel
  by_cases hc : m.current ∈ m.cancels <;>
    simp [hc, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
      StateT.set, MonadStateOf.set, pure, StateT.pure, ExceptT.pure, ExceptT.mk, ExceptT.run,
      ExceptT.bind, ExceptT.bindCont]

theorem takeCancel_noErr {m : Mem} {e : Error}
    (h : (takeCancel.run m).run = some (.error e)) : False := by
  rw [takeCancel_run] at h; simp at h

/-- `take` of result cells that hold a value throws only errors at which the native program
stops. -/
theorem take_native {slot : Ptr} {r : α} {m : Mem} (h : Holds slot r m) :
    ∀ e, ((take α slot).run m).run = some (.error e) → e.nativeStops := by
  unfold take
  refine Conc.Proto.MemM.native_bind (Conc.Proto.load_native_of_decode fun t b blk o ha =>
    ⟨r, by rw [decodeLoad_of_decode (h t b blk o ha)]; rfl⟩) fun _ _ _ =>
    Conc.Proto.MemM.native_bind Conc.Proto.free_native fun _ _ _ => Conc.Proto.MemM.native_pure

/-- The task's last step: after `complete slot r`, the result cells hold `r`. `r` must read
back as itself (`LawfulEnc` at `r`; a finite error domain is lawful only on its names). -/
theorem complete_holds {slot : Ptr} {r : α} {m m' : Mem}
    (hs : (Enc.encode r).size = Enc.size α) (hd : Enc.decode (Enc.encode r) = (pure r : Result α))
    (h : ((complete slot r).run m).run = some (.ok ((), m'))) : Holds slot r m' := by
  obtain ⟨b, blk, o, ha, -, rfl⟩ := Conc.Proto.store_ok h
  intro t b' blk' o' ha'
  rw [hs] at ha ha'
  have hp : (m.recordAt b o (Enc.size α) .write).access (slot.add (resultOff α))
      (Enc.encode r).size (Enc.align α) = pure (b, blk, o) := by
    rw [access_recordAt, hs]; exact ha
  have hq : (m.recordAt b o (Enc.size α) .write).access (slot.add (resultOff α))
      (Enc.size α) (Enc.align α) = pure (b, blk, o) := by
    rw [access_recordAt]; exact ha
  cases access_unique (by rfl) (access_write_same hp hq) ha'
  obtain ⟨-, -, -, h0, hn, -, ho⟩ := access_eq ha
  have hx := extract_writeBytes blk.bytes o (Enc.encode r) (by omega)
  simp only
  rw [← hs, hx, hd]

/-- A successful load right after a successful store at the same pointer and alignment decodes
the stored bytes (`decodeLoad` over the memory's blocks, MM-11). -/
theorem load_after_store {β : Type} [Enc β] {q : Ptr} {a : Nat} {v w : β} {m m' m'' : Mem}
    {x : Unit} (hs : (Enc.encode v).size = Enc.size β)
    (h : ((store a q v).run m).run = some (.ok (x, m')))
    (hl : ((load β a q).run m').run = some (.ok (w, m''))) :
    (decodeLoad m'.blocks (Enc.encode v) : Result β).run = some (.ok w) := by
  obtain ⟨b, blk, o, ha, -, rfl⟩ := Conc.Proto.store_ok h
  obtain ⟨b', blk', o', ha', -, hd, -⟩ := Conc.Proto.load_ok hl
  rw [hs] at ha ha'
  have hp : (m.recordAt b o (Enc.size β) .write).access q (Enc.encode v).size a =
      pure (b, blk, o) := by
    rw [access_recordAt, hs]; exact ha
  have hq : (m.recordAt b o (Enc.size β) .write).access q (Enc.size β) a = pure (b, blk, o) := by
    rw [access_recordAt]; exact ha
  cases access_unique (by rfl) (access_write_same hp hq) ha'
  obtain ⟨-, -, -, h0, hn, -, ho⟩ := access_eq ha
  have hx := extract_writeBytes blk.bytes o (Enc.encode v) (by omega)
  simp only at hd
  rwa [← hs, hx] at hd

/-- Right after a successful store at the same pointer and alignment, a load's bytes are the
stored ones, so they decode when those do (`hd`). -/
theorem decodes_after_store {β : Type} [Enc β] {q : Ptr} {a : Nat} {v : β} {m m' : Mem}
    {x : Unit} (hs : (Enc.encode v).size = Enc.size β)
    (h : ((store a q v).run m).run = some (.ok (x, m')))
    (hd : ∃ w, (decodeLoad m'.blocks (Enc.encode v) : Result β).run = some (.ok w)) :
    Conc.Proto.Decodes β a q m' := by
  obtain ⟨b, blk, o, ha, -, rfl⟩ := Conc.Proto.store_ok h
  intro t b' blk' o' ha'
  rw [hs] at ha ha'
  have hp : (m.recordAt b o (Enc.size β) .write).access q (Enc.encode v).size a =
      pure (b, blk, o) := by
    rw [access_recordAt, hs]; exact ha
  have hq : (m.recordAt b o (Enc.size β) .write).access q (Enc.size β) a = pure (b, blk, o) := by
    rw [access_recordAt]; exact ha
  cases access_unique (by rfl) (access_write_same hp hq) ha'
  obtain ⟨-, -, -, h0, hn, -, ho⟩ := access_eq ha
  have hx := extract_writeBytes blk.bytes o (Enc.encode v) (by omega)
  simp only
  rw [← hs, hx]
  exact hd

/-- A load right after a successful store at the same pointer and alignment, of bytes that
decode (`hd`), throws only errors at which the native program stops (`Error.nativeStops`; audit
soundness-2026-10-14 S4). -/
theorem load_native_after_store {β : Type} [Enc β] {q : Ptr} {a : Nat} {v : β} {m m' : Mem}
    {x : Unit} (hs : (Enc.encode v).size = Enc.size β)
    (h : ((store a q v).run m).run = some (.ok (x, m')))
    (hd : ∃ w, (decodeLoad m'.blocks (Enc.encode v) : Result β).run = some (.ok w)) :
    ∀ e, ((load β a q).run m').run = some (.error e) → e.nativeStops :=
  Conc.Proto.load_native_of_decode (decodes_after_store hs h hd)

/-- A store keeps the number of blocks. -/
theorem store_blocks_size {β : Type} [Enc β] {q : Ptr} {a : Nat} {v : β} {m m' : Mem} {x : Unit}
    (h : ((store a q v).run m).run = some (.ok (x, m'))) : m'.blocks.size = m.blocks.size := by
  obtain ⟨b, blk, o, -, -, rfl⟩ := Conc.Proto.store_ok h
  simp [Mem.write, Mem.recordAt]

/-- A block whose bytes change keeps its address, so the exposure of pointer bytes
(`exposeBytes`) does not change. -/
theorem exposeBytes_set_bytes {blocks : Array Block} {b : BlockId} {blk : Block}
    {bs' : Array Byte} (hb : blocks[b]? = some blk) :
    exposeBytes (blocks.set! b { blk with bytes := bs' }) = exposeBytes blocks := by
  have ha : addrIn (blocks.set! b { blk with bytes := bs' }) = addrIn blocks := by
    funext q
    unfold addrIn
    cases hq : q.block with
    | none => rfl
    | some c =>
      by_cases hc : c = b
      · subst hc
        have hlt : c < blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
        simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt hlt, hb]
      · simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm hc)]
  funext bs
  unfold exposeBytes
  rw [ha]

/-- A store through a pointer into another block keeps what a load at `q` reads. -/
theorem decodes_store_other {T β : Type} [Enc T] [Enc β] {q p : Ptr} {a a' : Nat} {v : β}
    {m m' : Mem} {x : Unit} (hd : Conc.Proto.Decodes T a q m)
    (h : ((store a' p v).run m).run = some (.ok (x, m'))) (hne : p.block ≠ q.block) :
    Conc.Proto.Decodes T a q m' := by
  obtain ⟨b, blk, o, ha, -, rfl⟩ := Conc.Proto.store_ok h
  obtain ⟨hpb, hblk, -⟩ := access_eq ha
  have hq : q.block ≠ some b := fun hq => hne (by rw [hpb, hq])
  intro t b' blk' o' ha'
  obtain ⟨w, hw⟩ := hd t b' blk' o'
    (by rw [← access_write_ne (m := { m with current := t }) hq]; exact ha')
  refine ⟨w, ?_⟩
  -- `decodeLoad` reads the blocks only to expose pointer bytes, by their addresses, which a
  -- write keeps.
  have hbl : ((m.recordAt b o (Enc.encode v).size .write).write b blk o (Enc.encode v)).blocks =
      m.blocks.set! b { blk with bytes := writeBytes blk.bytes o (Enc.encode v) } := rfl
  rw [hbl]
  unfold decodeLoad at hw ⊢
  rw [exposeBytes_set_bytes hblk]
  exact hw
theorem complete_blocks_threads {slot : Ptr} {r : α} {m m' : Mem}
    (h : ((complete slot r).run m).run = some (.ok ((), m'))) : m'.threads = m.threads := by
  obtain ⟨b, blk, o, -, -, rfl⟩ := Conc.Proto.store_ok h
  rfl

theorem take_threads {slot : Ptr} {v : α} {m m' : Mem}
    (ht : ((take α slot).run m).run = some (.ok (v, m'))) : m'.threads = m.threads := by
  unfold take at ht
  obtain ⟨_, m₁, hl, h₁⟩ := Conc.Proto.MemM.bind_ok ht
  obtain ⟨_, m₂, hf, h₂⟩ := Conc.Proto.MemM.bind_ok h₁
  obtain ⟨-, rfl⟩ := Conc.Proto.MemM.pure_ok h₂
  obtain ⟨_, _, _, -, -, -, rfl⟩ := Conc.Proto.load_ok hl
  obtain ⟨_, _, -, -, rfl⟩ := Conc.Proto.free_ok hf
  exact Mem.readAt_threads

theorem requestCancel_eq {tid : ThreadId} {m m' : Mem} {x : Unit}
    (h : ((requestCancel tid).run m).run = some (.ok (x, m'))) :
    m'.blocks = m.blocks ∧ m'.threads = m.threads := by
  have := Conc.Proto.modify_ok h
  subst this
  split <;> exact ⟨rfl, rfl⟩

theorem dropCancel_eq {tid : ThreadId} {m m' : Mem} {x : Unit}
    (h : ((dropCancel tid).run m).run = some (.ok (x, m'))) :
    m'.blocks = m.blocks ∧ m'.threads = m.threads := by
  have := Conc.Proto.modify_ok h
  subst this
  exact ⟨rfl, rfl⟩

theorem takeCancel_eq {m m' : Mem} {c : Except ErrName Unit}
    (h : (takeCancel.run m).run = some (.ok (c, m'))) :
    m'.blocks = m.blocks ∧ m'.threads = m.threads ∧ (c = .ok () ∨ c = .error "Canceled") := by
  unfold takeCancel at h
  obtain ⟨a, m₁, hg, h₁⟩ := Conc.Proto.MemM.bind_ok h
  obtain ⟨rfl, rfl⟩ := Conc.Proto.MemM.get_ok hg
  split at h₁
  · obtain ⟨_, m₂, hs, h₂⟩ := Conc.Proto.MemM.bind_ok h₁
    have := Conc.Proto.MemM.set_ok hs
    subst this
    obtain ⟨rfl, rfl⟩ := Conc.Proto.MemM.pure_ok h₂
    exact ⟨rfl, rfl, .inr rfl⟩
  · obtain ⟨rfl, rfl⟩ := Conc.Proto.MemM.pure_ok h₁
    exact ⟨rfl, rfl, .inl rfl⟩

/-! ## The bytes of a future -/

theorem eight_le_resultOff : 8 ≤ resultOff α := le_alignUp 8 _

theorem taskBytes_size (task : Option Ptr) : (taskBytes task).size = 8 :=
  handleBytes_size _ (by decide)

/-- The `any_future` word reads back as the task it was written for. -/
theorem taskOfBytes_taskBytes (task : Option Ptr) : taskOfBytes (taskBytes task) = pure task := by
  unfold taskOfBytes taskBytes
  rw [handleOfBytes_handleBytes _ (by decide) (by decide)]; rfl

theorem resultOff_add_le_size : resultOff α + Enc.size α ≤ size α := le_alignUp _ _

theorem extract_replicate (n o k : Nat) (h : o + k ≤ n) :
    (Array.replicate n Byte.undef).extract o (o + k) = Array.replicate k Byte.undef := by
  apply Array.ext
  · simp; omega
  · intro i _ _; simp

theorem task_bytes (task : Option Ptr) :
    (writeBytes (Array.replicate (size α) .undef) 0 (taskBytes task)).size = size α ∧
      (writeBytes (Array.replicate (size α) .undef) 0 (taskBytes task)).extract 0 8 =
        taskBytes task := by
  have h8 : (taskBytes task).size = 8 := taskBytes_size task
  have hS : 8 ≤ size α := by
    have := eight_le_resultOff (α := α); have := resultOff_add_le_size (α := α); omega
  refine ⟨by rw [writeBytes_size _ _ _ (by rw [h8]; simp; omega)]; simp, ?_⟩
  have := extract_writeBytes (Array.replicate (size α) Byte.undef) 0 (taskBytes task)
    (by rw [h8]; simp; omega)
  rwa [h8, Nat.zero_add] at this

/-- A pending future reads back as itself (a nonempty result type: its undefined bytes are
`none`). -/
theorem decode_pending (slot : Ptr) (hs : Enc.size α ≠ 0) :
    (Enc.decode (Enc.encode ({ task := some slot, result := none } : Future α)) :
      Result (Future α)) = pure { task := some slot, result := none } := by
  show (do
    let task ← taskOfBytes ((bytes ({ task := some slot, result := none } : Future α)).extract 0 8)
    let result ← decodeResult ((bytes ({ task := some slot, result := none } : Future α)).extract
      (resultOff α) (resultOff α + Enc.size α))
    pure ({ task, result } : Future α)) = _
  obtain ⟨hsz, hx⟩ := task_bytes (α := α) (some slot)
  have h8 := eight_le_resultOff (α := α)
  have hle := resultOff_add_le_size (α := α)
  have hr : (writeBytes (Array.replicate (size α) .undef) 0 (taskBytes (some slot))).extract
      (resultOff α) (resultOff α + Enc.size α) = Array.replicate (Enc.size α) .undef := by
    rw [extract_writeBytes_disjoint _ _ _ _ _ (by rw [taskBytes_size]; simp; omega)
      (by simp; omega) (by rw [taskBytes_size]; omega)]
    exact extract_replicate _ _ _ hle
  simp only [bytes, hx, hr, taskOfBytes_taskBytes, decodeResult]
  have hall : (Array.replicate (Enc.size α) Byte.undef).all (· == .undef) = true := by
    rw [Array.all_eq_true]; intro i hi; simp
  simp only [bind, pure, ExceptT.bind, ExceptT.pure, ExceptT.mk, ExceptT.bindCont, hall, hs,
    ne_eq, not_false_eq_true, and_self, ↓reduceIte, Option.bind_some]

/-- A zero-size result has no undefined bytes to mark it pending. The decoder reads the
empty encoding even before completion. The task word still identifies the pending future. -/
theorem decode_pending_zero (slot : Ptr) {v : α} (hz : Enc.size α = 0)
    (hd : Enc.decode #[] = (pure v : Result α)) :
    (Enc.decode (Enc.encode ({ task := some slot, result := none } : Future α)) :
      Result (Future α)) = pure { task := some slot, result := some v } := by
  let bs := bytes ({ task := some slot, result := none } : Future α)
  have ht : bs.extract 0 8 = taskBytes (some slot) := (task_bytes (α := α) (some slot)).2
  have he : bs.extract (resultOff α) (resultOff α + Enc.size α) = #[] :=
    Array.eq_empty_of_size_eq_zero (by simp only [Array.size_extract]; omega)
  show (do
    let task ← taskOfBytes (bs.extract 0 8)
    let result ← decodeResult (bs.extract (resultOff α) (resultOff α + Enc.size α))
    pure ({ task, result } : Future α)) = _
  rw [ht, taskOfBytes_taskBytes, he]
  simp [decodeResult, hz, hd, bind, pure, ExceptT.bind, ExceptT.pure, ExceptT.mk,
    ExceptT.bindCont, Functor.map, ExceptT.map]

/-- A consumed future reads back as itself, for a result that reads back and whose bytes are not
all undefined. -/
theorem decode_consumed {r : α} (hs : (Enc.encode r).size = Enc.size α)
    (hd : Enc.decode (Enc.encode r) = (pure r : Result α))
    (hdef : (Enc.encode r).all (· == .undef) = false) :
    (Enc.decode (Enc.encode ({ task := none, result := some r } : Future α)) :
      Result (Future α)) = pure { task := none, result := some r } := by
  show (do
    let task ← taskOfBytes ((bytes ({ task := none, result := some r } : Future α)).extract 0 8)
    let result ← decodeResult ((bytes ({ task := none, result := some r } : Future α)).extract
      (resultOff α) (resultOff α + Enc.size α))
    pure ({ task, result } : Future α)) = _
  obtain ⟨hsz, hx⟩ := task_bytes (α := α) none
  have h8 := eight_le_resultOff (α := α)
  have hle := resultOff_add_le_size (α := α)
  have hn : (taskBytes none).size = 8 := taskBytes_size _
  have hw := extract_writeBytes (writeBytes (Array.replicate (size α) .undef) 0
    (taskBytes none)) (resultOff α) (Enc.encode r) (by rw [hsz, hs]; omega)
  have ht := extract_writeBytes_disjoint (writeBytes (Array.replicate (size α) .undef) 0
    (taskBytes none)) (resultOff α) (Enc.encode r) 0 8 (by rw [hsz, hs]; omega)
    (by rw [hsz]; omega) (by rw [hs]; omega)
  rw [hs] at hw
  simp only [Nat.zero_add] at ht
  simp only [bytes, ht, hx, hw, taskOfBytes_taskBytes, decodeResult, hdef, hd]
  simp [bind, pure, ExceptT.bind, ExceptT.pure, ExceptT.mk, ExceptT.bindCont, Functor.map,
    ExceptT.map]


/-- Only a nonempty result encoding can be confused with undefined storage. -/
theorem decode_consumed_cases {r : α} (hs : (Enc.encode r).size = Enc.size α)
    (hd : Enc.decode (Enc.encode r) = (pure r : Result α)) :
    (Enc.decode (Enc.encode ({ task := none, result := some r } : Future α)) :
      Result (Future α)) = pure { task := none, result := some r } ∨ Enc.size α ≠ 0 ∧
    (Enc.decode (Enc.encode ({ task := none, result := some r } : Future α)) :
      Result (Future α)) = pure { task := none, result := none } := by
  cases hdef : (Enc.encode r).all (· == .undef)
  · exact .inl (decode_consumed hs hd hdef)
  · have e : (Enc.decode (Enc.encode ({ task := none, result := some r } : Future α)) :
        Result (Future α)) = (if Enc.size α ≠ 0 then pure { task := none, result := none }
          else pure { task := none, result := some r }) := by
      show (do
        let task ← taskOfBytes ((bytes ({ task := none, result := some r } : Future α)).extract 0 8)
        let result ← decodeResult ((bytes ({ task := none, result := some r } : Future α)).extract
          (resultOff α) (resultOff α + Enc.size α))
        pure ({ task, result } : Future α)) = _
      obtain ⟨hsz, hx⟩ := task_bytes (α := α) none
      have h8 := eight_le_resultOff (α := α)
      have hle := resultOff_add_le_size (α := α)
      have hn : (taskBytes none).size = 8 := taskBytes_size _
      have hw := extract_writeBytes (writeBytes (Array.replicate (size α) .undef) 0
        (taskBytes none)) (resultOff α) (Enc.encode r) (by rw [hsz, hs]; omega)
      have ht := extract_writeBytes_disjoint (writeBytes (Array.replicate (size α) .undef) 0
        (taskBytes none)) (resultOff α) (Enc.encode r) 0 8 (by rw [hsz, hs]; omega)
        (by rw [hsz]; omega) (by rw [hs]; omega)
      rw [hs] at hw
      simp only [Nat.zero_add] at ht
      simp only [bytes, ht, hx, hw, taskOfBytes_taskBytes, decodeResult, hdef, hd]
      by_cases hz : Enc.size α = 0 <;> simp [hz, bind, pure, ExceptT.bind, ExceptT.pure,
        ExceptT.mk, ExceptT.bindCont, Functor.map, ExceptT.map]
    rw [e]
    by_cases hz : Enc.size α = 0 <;> simp [hz]

/-- A consumed future reads back as itself, or (when all the result's bytes are undefined) as a
consumed future without a result. -/
theorem decode_consumed_or {r : α} (hs : (Enc.encode r).size = Enc.size α)
    (hd : Enc.decode (Enc.encode r) = (pure r : Result α)) :
    (Enc.decode (Enc.encode ({ task := none, result := some r } : Future α)) :
      Result (Future α)) = pure { task := none, result := some r } ∨
    (Enc.decode (Enc.encode ({ task := none, result := some r } : Future α)) :
      Result (Future α)) = pure { task := none, result := none } :=
  (decode_consumed_cases hs hd).imp_right And.right

variable {Tgt σ : Type}

/-- **Idempotence.** `await` and `cancel` of a consumed future read it and return the stored
result: no sync op, no join, no change besides the read. -/
theorem awaitC_consumed {io : Io} {p : Ptr} {r : α} {s : σ} {m m' : Mem} (n : Nat)
    (hl : (load (Future α) (align α) p).run m = pure ({ task := none, result := some r }, m')) :
    ((awaitC io p : CM Tgt σ α).run s) n m = .leaf (some (.ok ((r, s), m'))) := by
  have e : (ConcM.liftMem (load (Future α) (align α) p) : ConcM Tgt (Future α)) n m =
      .leaf (some (.ok ({ task := none, result := some r }, m'))) := by
    simp only [ConcM.liftMem, hl]; rfl
  simp only [awaitC, callMC, callRC, StateT.run_bind, StateT.run_lift]
  simp only [bind, e, CoN.bind]
  rfl

theorem cancelC_consumed {io : Io} {p : Ptr} {r : α} {s : σ} {m m' : Mem} (n : Nat)
    (hl : (load (Future α) (align α) p).run m = pure ({ task := none, result := some r }, m')) :
    ((cancelC io p : CM Tgt σ α).run s) n m = .leaf (some (.ok ((r, s), m'))) := by
  have e : (ConcM.liftMem (load (Future α) (align α) p) : ConcM Tgt (Future α)) n m =
      .leaf (some (.ok ({ task := none, result := some r }, m'))) := by
    simp only [ConcM.liftMem, hl]; rfl
  simp only [cancelC, callMC, callRC, StateT.run_bind, StateT.run_lift]
  simp only [bind, e, CoN.bind]
  rfl

end Future

/-! ## The future protocol -/

namespace Conc

/-- Ghost values: the spawner knows the record and the task's thread; a task knows its record
and whether it has completed. -/
inductive FGh where
  | none
  | main (slot : Ptr) (task : ThreadId)
  | task (slot : Ptr) (done : Bool)

/-- The protocol of one `Io.async` task whose results satisfy `R`. `slotOf` reads the runtime
record out of a spawn target (the generated `Tgt.<worker>_future` constructors). `floor`: the
memory keeps at least that many blocks, so a block that the spawner made before its stops (the
future's storage) is not the runtime record that a later `Io.async` makes, and the record's
thread id stays readable (audit soundness-2026-10-14 S4: the read must not be `.unspecified`). -/
def futureProto {Tgt α : Type} [Enc α] (slotOf : Tgt → Option Ptr) (R : α → Prop)
    (floor : Nat := 0) : Proto Tgt FGh where
  inv G m := floor ≤ m.blocks.size ∧ ∀ u slot d, G u = .task slot d →
    G 0 = .main slot u ∧ (d = true → ∃ r, R r ∧ Future.Holds slot r m)
  init tgt g := ∃ slot, slotOf tgt = some slot ∧ g = .task slot false
  fin g := ∃ slot, g = .task slot true

namespace FutureProto

variable {Tgt α : Type} [Enc α] {slotOf : Tgt → Option Ptr} {R : α → Prop} {floor : Nat}

theorem strict_false : (futureProto slotOf R floor).strict = false := rfl

theorem not_strict {φ : Prop} : (futureProto slotOf R floor).strict = true → φ := fun h => by
  rw [strict_false] at h; cases h

theorem inv_of_blocks {G : ThreadId → FGh} {m m' : Mem}
    (hi : (futureProto slotOf R floor).inv G m)
    (hb : m'.blocks = m.blocks) : (futureProto slotOf R floor).inv G m' := by
  refine ⟨by rw [hb]; exact hi.1, fun u slot d hu => ?_⟩
  obtain ⟨h0, hd⟩ := hi.2 u slot d hu
  exact ⟨h0, fun e => let ⟨r, hr, hh⟩ := hd e; ⟨r, hr, hh.of_blocks hb⟩⟩

/-- The spawner's ghost value is not a task's. -/
theorem inv_main {G : ThreadId → FGh} {m : Mem} {slot : Ptr} {c : ThreadId}
    (hi : (futureProto slotOf R floor).inv G m) (h0 : G 0 = .main slot c) {u : ThreadId}
    {s : Ptr} {d : Bool} (hu : G u = .task s d) : s = slot ∧ u = c := by
  obtain ⟨h, -⟩ := hi.2 u s d hu
  rw [h0] at h; cases h; exact ⟨rfl, rfl⟩

/-- After the join of the task `c` (`fin`), the record of the spawner's ghost value holds a
result that satisfies `R`. -/
theorem joined_holds {G : ThreadId → FGh} {m : Mem} {slot : Ptr} {c : ThreadId}
    (hi : (futureProto slotOf R floor).inv G m) (h0 : G 0 = .main slot c)
    {tid : ThreadId} (hf : (futureProto slotOf R floor).fin (G tid)) :
    tid = c ∧ ∃ r, R r ∧ Future.Holds slot r m := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨rfl, rfl⟩ := inv_main hi h0 hs
  exact ⟨rfl, (hi.2 tid s true hs).2 rfl⟩

/-- The task side: a body whose every result satisfies `R` and that keeps the task's ghost
value and the invariant, followed by `Future.complete`, ends as the protocol requires
(`QKid`). -/
theorem task_wp {u : ThreadId} {slot : Ptr} {body : ConcM Tgt α} {G : ThreadId → FGh} {m : Mem}
    {n : Nat} (hu : 0 < u)
    (hlaw : ∀ r, R r → (Enc.encode r).size = Enc.size α ∧
      Enc.decode (Enc.encode r) = (pure r : Result α))
    (hbody : (futureProto slotOf R floor).WP u body (fun r G' m' _ => R r ∧ G' u = .task slot false ∧
      (futureProto slotOf R floor).inv G' m') G m n) :
    (futureProto slotOf R floor).WP u (body >>= fun r => ConcM.liftMem (Future.complete slot r))
      ((futureProto slotOf R floor).QKid u) G m n := by
  refine Proto.WP.bind (Proto.WP.mono (fun r G' m' d ⟨hr, hgu, hi⟩ => ?_) hbody)
  refine Proto.WP.liftMem (Proto.ErrOk.of_run rfl Proto.store_native) fun _ m'' hc => ?_
  obtain ⟨hs, hd⟩ := hlaw r hr
  refine ⟨by rw [Future.complete_blocks_threads hc], .task slot true, ⟨?_, ?_⟩, ⟨slot, rfl⟩⟩
  · obtain ⟨b, blk, o, -, -, rfl⟩ := Conc.Proto.store_ok hc
    simp only [Mem.write, Mem.recordAt, Array.size_set!]
    exact hi.1
  have h0 := (hi.2 u slot false hgu).1
  intro w s dd hw
  by_cases hwu : w = u
  · subst hwu
    rw [upd_self] at hw
    cases hw
    refine ⟨by rw [upd_ne _ _ (show (0 : ThreadId) ≠ w from Nat.ne_of_lt hu)]; exact h0, fun _ => ⟨r, hr, ?_⟩⟩
    exact Future.complete_holds hs hd hc
  · rw [upd_ne _ _ hwu] at hw
    obtain ⟨-, rfl⟩ := inv_main hi h0 hw
    exact absurd rfl hwu

variable {σ : Type}

theorem load_threads {β : Type} [Enc β] {a : Nat} {q : Ptr} {v : β} {m m' : Mem}
    (h : ((load β a q).run m).run = some (.ok (v, m'))) : m'.threads = m.threads := by
  obtain ⟨_, _, _, -, -, -, rfl⟩ := Proto.load_ok h
  exact Mem.readAt_threads

theorem load_blocks {β : Type} [Enc β] {a : Nat} {q : Ptr} {v : β} {m m' : Mem}
    (h : ((load β a q).run m).run = some (.ok (v, m'))) : m'.blocks = m.blocks := by
  obtain ⟨_, _, _, -, -, -, rfl⟩ := Proto.load_ok h
  exact Mem.readAt_blocks

theorem store_threads {β : Type} [Enc β] {a : Nat} {q : Ptr} {v : β} {m m' : Mem} {x : Unit}
    (h : ((store a q v).run m).run = some (.ok (x, m'))) : m'.threads = m.threads := by
  obtain ⟨_, _, _, -, -, rfl⟩ := Proto.store_ok h
  rfl

/-- `Io.async` in the spawner `t` when a thread is assigned, in a proof for `available`
environments (`Proto.spawnFails = false`): a runtime record, a stop at the spawn (the task starts
with a ghost value of `init`), then the spawner writes the task's id into the record. The errors of
the two memory steps must be admitted (`Proto.ErrOk`; a strict protocol shows that there are none). -/
theorem wp_asyncC_charged {γ : Type} {P : Proto Tgt γ} {t : ThreadId} {mk : Ptr → Tgt}
    {eager : ConcM Tgt α} {s : σ}
    {G : ThreadId → γ} {m : Mem} {n : Nat}
    {Q : Future α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (herr : ∀ e, ((Future.slotAlloc α).run m).run = some (.error e) → P.ErrOk e)
    (h : ∀ slot m₁, ((Future.slotAlloc α).run m).run = some (.ok (slot, m₁)) →
      ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m₁ ∧
        P.Charged t (.spawn (mk slot)) m₁.threads.size G g ∧ ∀ G₁ m₂, G₁ t = g → P.inv G₁ m₂ →
        ∃ g₀, P.init (mk slot) g₀ ∧ ∀ child m₃,
          (Thread.fork.run { m₂ with current := t }).run = some (.ok (child, m₃)) →
          (∀ e, ((store 8 slot child).run m₃).run = some (.error e) → P.ErrOk e) ∧
          ∀ m₄, ((store 8 slot child).run m₃).run = some (.ok ((), m₄)) →
            Q ({ task := some slot, result := none }, s) (upd G₁ child g₀) m₄ k)
    (hsf : P.spawnFails = false := by rfl) :
    P.WP t ((asyncC mk eager : CM Tgt σ (Future α)).run s) Q G m n := by
  unfold asyncC
  simp only [StateT.run_bind]
  refine Proto.WP.bind (Proto.WP.callMC herr (fun slot m₁ ha => ⟨?_, ?_⟩)
    fun hn => (alloc_run_ne_none _ _ _ m hn).elim)
  · obtain ⟨-, rfl⟩ := Proto.alloc_ok ha; rfl
  refine Proto.WP.bind (Proto.WP.bind (Proto.WP.syncC fun k hk => ?_))
  obtain ⟨g, hi, hch, hc⟩ := h slot m₁ ha k hk
  refine ⟨g, hi, hch, fun G₁ m₂ hg hi₂ _ => ?_⟩
  obtain ⟨g₀, hg₀, hk'⟩ := hc G₁ m₂ hg hi₂
  refine ⟨(fun hp => by rw [hsf] at hp; cases hp), g₀, hg₀, fun child m₃ hf => Proto.WP.pure' ?_⟩
  obtain ⟨hse, hk'⟩ := hk' child m₃ hf
  simp only [StateT.run_bind]
  refine Proto.WP.bind (Proto.WP.callMC hse (fun x m₄ hs => ⟨?_, ?_⟩)
    fun hn => (storeBytes_run_ne_none _ _ _ _ m₃ hn).elim)
  · rw [store_threads hs]
  · exact Proto.WP.pure' (hk' m₄ hs)

/-- `wp_asyncC_charged` in partial correctness, without a turn cost. -/
theorem wp_asyncC {γ : Type} {P : Proto Tgt γ} {t : ThreadId} {mk : Ptr → Tgt}
    {eager : ConcM Tgt α} {s : σ}
    {G : ThreadId → γ} {m : Mem} {n : Nat}
    {Q : Future α × σ → (ThreadId → γ) → Mem → Nat → Prop} (hns : P.strict = false)
    (h : ∀ slot m₁, ((Future.slotAlloc α).run m).run = some (.ok (slot, m₁)) →
      ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m₁ ∧ ∀ G₁ m₂, G₁ t = g → P.inv G₁ m₂ →
        ∃ g₀, P.init (mk slot) g₀ ∧ ∀ child m₃,
          (Thread.fork.run { m₂ with current := t }).run = some (.ok (child, m₃)) →
          ∀ m₄, ((store 8 slot child).run m₃).run = some (.ok ((), m₄)) →
            Q ({ task := some slot, result := none }, s) (upd G₁ child g₀) m₄ k)
    (hsf : P.spawnFails = false := by rfl)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((asyncC mk eager : CM Tgt σ (Future α)).run s) Q G m n :=
  wp_asyncC_charged (Proto.ErrOk.of_run hns Proto.alloc_native) (fun slot m₁ ha =>
    Proto.Charged.free hcost fun k hk =>
      let ⟨g, hi, hc⟩ := h slot m₁ ha k hk
      ⟨g, hi, fun G₁ m₂ hg hi₂ =>
        let ⟨g₀, hg₀, hk'⟩ := hc G₁ m₂ hg hi₂
        ⟨g₀, hg₀, fun child m₃ hf =>
          ⟨Proto.ErrOk.of_run hns Proto.store_native, hk' child m₃ hf⟩⟩⟩) hsf

/-- `Io.async`'s eager outcome: the caller runs the task (`eager`) and gets a consumed future
holding its result. -/
theorem wp_asyncEagerC {γ : Type} {P : Proto Tgt γ} {t : ThreadId} {eager : ConcM Tgt α} {s : σ}
    {G : ThreadId → γ} {m : Mem} {n : Nat}
    {Q : Future α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : P.WP t eager (fun r G' m' d => Q ({ task := none, result := some r }, s) G' m' d) G m n) :
    P.WP t ((asyncEagerC eager : CM Tgt σ (Future α)).run s) Q G m n := by
  unfold asyncEagerC
  simp only [StateT.run_bind]
  exact Proto.WP.bind (Proto.WP.callC (Proto.WP.mono (fun _ _ _ _ hq => Proto.WP.pure' hq) h))

/-- The settled result of a consumed future that holds one (`Future.settled`): it, with no
error. (A consumed future without a result settles to `.unspecified`, after which the native
program goes on, so no rule admits it: audit soundness-2026-10-14 S4.) -/
theorem settled_wp {γ : Type} {P : Proto Tgt γ} {t : ThreadId} {r : α}
    {s : σ} {G : ThreadId → γ} {m : Mem} {n : Nat}
    {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (hQ : Q (r, s) G m n) :
    P.WP t ((callRC ({ task := none, result := some r } : Future α).settled : CM Tgt σ α).run s)
      Q G m n :=
  Proto.WP.callRC (fun _ he => by cases he) (fun a ha => by
    simp only [Future.settled, pure, ExceptT.pure, ExceptT.mk, ExceptT.run, Option.some.injEq,
      Except.ok.injEq] at ha
    subst ha
    exact hQ) fun hn => by cases hn

/-- `await` of a consumed future (`Io.async` ran the task in the caller): it reads the future and
returns the stored result, with no stop. -/
theorem await_consumed_wp {γ : Type} {P : Proto Tgt γ} {t : ThreadId} {io : Io} {p : Ptr}
    {r : α} {s : σ} {G : ThreadId → γ} {m : Mem} {n : Nat}
    {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop} (hns : P.strict = false)
    (hp : (∀ e, ((load (Future α) (Future.align α) p).run m).run = some (.error e) →
        e.nativeStops) ∧
      ∀ f m', ((load (Future α) (Future.align α) p).run m).run = some (.ok (f, m')) →
      f = { task := none, result := some r })
    (hQ : ∀ m', m'.threads = m.threads → Q (r, s) G m' n) :
    P.WP t ((awaitC io p : CM Tgt σ α).run s) Q G m n := by
  unfold awaitC
  simp only [StateT.run_bind]
  refine Proto.WP.bind (Proto.WP.callMC (Proto.ErrOk.of_run hns hp.1)
    fun f m₁ hl => ⟨by rw [load_threads hl], ?_⟩)
  obtain rfl := hp.2 f m₁ hl
  exact settled_wp (hQ m₁ (load_threads hl))

/-- `cancel` of a consumed future: as `await_consumed_wp`. -/
theorem cancel_consumed_wp {γ : Type} {P : Proto Tgt γ} {t : ThreadId} {io : Io} {p : Ptr}
    {r : α} {s : σ} {G : ThreadId → γ} {m : Mem} {n : Nat}
    {Q : α × σ → (ThreadId → γ) → Mem → Nat → Prop} (hns : P.strict = false)
    (hp : (∀ e, ((load (Future α) (Future.align α) p).run m).run = some (.error e) →
        e.nativeStops) ∧
      ∀ f m', ((load (Future α) (Future.align α) p).run m).run = some (.ok (f, m')) →
      f = { task := none, result := some r })
    (hQ : ∀ m', m'.threads = m.threads → Q (r, s) G m' n) :
    P.WP t ((cancelC io p : CM Tgt σ α).run s) Q G m n := by
  unfold cancelC
  simp only [StateT.run_bind]
  refine Proto.WP.bind (Proto.WP.callMC (Proto.ErrOk.of_run hns hp.1)
    fun f m₁ hl => ⟨by rw [load_threads hl], ?_⟩)
  obtain rfl := hp.2 f m₁ hl
  exact settled_wp (hQ m₁ (load_threads hl))

/-- The bytes of a consumed future have the future's size. -/
theorem consumed_size {r : α} (hs : (Enc.encode r).size = Enc.size α) :
    (Enc.encode ({ task := none, result := some r } : Future α)).size = Enc.size (Future α) := by
  show (writeBytes (writeBytes (Array.replicate (Future.size α) .undef) 0 (Future.taskBytes none))
    (Future.resultOff α) (Enc.encode r)).size = Future.size α
  have ht := (Future.task_bytes (α := α) none).1
  have hle : Future.resultOff α + (Enc.encode r).size ≤
      (writeBytes (Array.replicate (Future.size α) .undef) 0 (Future.taskBytes none)).size := by
    rw [ht, hs]; exact Future.resultOff_add_le_size
  rw [writeBytes_size _ _ _ hle, ht]

/-- A consumed future stored at `p` reads back as itself (or without its result, when all its
bytes are undefined). -/
theorem reads_consumed {p : Ptr} {r : α} {m m' : Mem} {x : Unit}
    (hs : (Enc.encode r).size = Enc.size α) (hd : Enc.decode (Enc.encode r) = (pure r : Result α))
    (hst : ((store (Future.align α) p ({ task := none, result := some r } : Future α)).run m).run =
      some (.ok (x, m'))) :
    ∀ f m'', ((load (Future α) (Future.align α) p).run m').run = some (.ok (f, m'')) →
      f = { task := none, result := some r } ∨ f = { task := none, result := none } := by
  intro f m'' hl
  have := Future.load_after_store (consumed_size hs) hst hl
  rcases Future.decode_consumed_or hs hd with e | e
  · rw [decodeLoad_of_decode e] at this; cases this; exact .inl rfl
  · rw [decodeLoad_of_decode e] at this; cases this; exact .inr rfl

/-- A consumed future round-trips if decoding undefined bytes can never give a value. -/
theorem decode_consumed_def {r : α}
    (hs : (Enc.encode r).size = Enc.size α) (hd : Enc.decode (Enc.encode r) = (pure r : Result α))
    (hund : ∀ v, Enc.decode (Array.replicate (Enc.size α) Byte.undef) ≠ (pure v : Result α)) :
    (Enc.decode (Enc.encode ({ task := none, result := some r } : Future α)) :
      Result (Future α)) = pure { task := none, result := some r } := by
  have hdef : (Enc.encode r).all (· == .undef) = false := by
    cases h : (Enc.encode r).all (· == .undef)
    · rfl
    · exfalso
      have he : Enc.encode r = Array.replicate (Enc.size α) Byte.undef := by
        refine Array.ext (by simp [hs]) fun i h1 h2 => ?_
        have := Array.all_eq_true.mp h i h1
        simp only [beq_iff_eq] at this
        simp [this]
      exact hund r (he ▸ hd)
  exact Future.decode_consumed hs hd hdef

/-- A consumed future stored at `p` reads back as itself, and the read throws only errors at
which the native program stops, when no value of `α` is all undefined bytes (`hund`; true of
every integer and error union, whose decode of undefined bytes throws). -/
theorem reads_consumed_def {p : Ptr} {r : α} {m m' : Mem} {x : Unit}
    (hs : (Enc.encode r).size = Enc.size α) (hd : Enc.decode (Enc.encode r) = (pure r : Result α))
    (hund : ∀ v, Enc.decode (Array.replicate (Enc.size α) Byte.undef) ≠ (pure v : Result α))
    (hst : ((store (Future.align α) p ({ task := none, result := some r } : Future α)).run m).run =
      some (.ok (x, m'))) :
    (∀ e, ((load (Future α) (Future.align α) p).run m').run = some (.error e) → e.nativeStops) ∧
    ∀ f m'', ((load (Future α) (Future.align α) p).run m').run = some (.ok (f, m'')) →
      f = { task := none, result := some r } := by
  have e := decode_consumed_def hs hd hund
  refine ⟨Future.load_native_after_store (consumed_size hs) hst
    ⟨_, by rw [decodeLoad_of_decode e]; rfl⟩, fun f m'' hl => ?_⟩
  have := Future.load_after_store (consumed_size hs) hst hl
  rw [decodeLoad_of_decode e] at this; cases this; rfl

/-- `Io.async` under either policy: the environment picks the execution
(`SyncOp.asyncChoice`), so the caller's eager run (`c = 1`) and the thread (`c ≠ 1`) must each
keep the protocol. -/
theorem wp_asyncWithPolicyC_charged {γ : Type} {P : Proto Tgt γ} {t : ThreadId} {policy : SpawnPolicy}
    {mk : Ptr → Tgt} {eager : ConcM Tgt α} {s : σ} {G : ThreadId → γ} {m : Mem} {n : Nat}
    {Q : Future α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧
      P.Charged t .asyncChoice m.threads.size G g ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → ∀ c, c < 3 →
        P.WP t ((asyncOutcomeC c mk eager : CM Tgt σ (Future α)).run s)
          Q G₁ { m₁ with current := t } k) :
    P.WP t ((asyncWithPolicyC policy mk eager : CM Tgt σ (Future α)).run s) Q G m n := by
  unfold asyncWithPolicyC
  simp only [StateT.run_bind, StateT.run_lift]
  refine Proto.WP.bind (Proto.WP.bind (Proto.WP.syncC fun k hk => ?_))
  obtain ⟨g, hi, hch, hb⟩ := h k hk
  exact ⟨g, hi, hch, fun G₁ m₁ hg hi₁ _ c hc => Proto.WP.pure' (hb G₁ m₁ hg hi₁ c hc)⟩

/-- `wp_asyncWithPolicyC_charged` without a turn cost. -/
theorem wp_asyncWithPolicyC {γ : Type} {P : Proto Tgt γ} {t : ThreadId} {policy : SpawnPolicy}
    {mk : Ptr → Tgt} {eager : ConcM Tgt α} {s : σ} {G : ThreadId → γ} {m : Mem} {n : Nat}
    {Q : Future α × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧
      ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ → ∀ c, c < 3 →
        P.WP t ((asyncOutcomeC c mk eager : CM Tgt σ (Future α)).run s)
          Q G₁ { m₁ with current := t } k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((asyncWithPolicyC policy mk eager : CM Tgt σ (Future α)).run s) Q G m n :=
  wp_asyncWithPolicyC_charged (Proto.Charged.free hcost h)

/-- `Io.checkCancel` in thread `t`: a stop, then the cancelation point, which throws nothing. -/
theorem wp_checkCancelC_charged {γ : Type} {P : Proto Tgt γ} {t : ThreadId} {io : Io} {s : σ}
    {G : ThreadId → γ} {m : Mem} {n : Nat}
    {Q : Except ErrName Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧
      P.Charged t .yield m.threads.size G g ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      ∀ c m₂, (Future.takeCancel.run { m₁ with current := t }).run = some (.ok (c, m₂)) →
        Q (c, s) G₁ m₂ k) :
    P.WP t ((checkCancelC io : CM Tgt σ (Except ErrName Unit)).run s) Q G m n := by
  unfold checkCancelC
  simp only [StateT.run_bind, StateT.run_lift]
  refine Proto.WP.bind (Proto.WP.bind (Proto.WP.map (Proto.WP.syncC fun k hk => ?_)))
  obtain ⟨g, hi, hch, hc⟩ := h k hk
  refine ⟨g, hi, hch, fun G₁ m₁ hg hi₁ _ => Proto.WP.pure' ?_⟩
  refine Proto.WP.callMC (fun e he => (Future.takeCancel_noErr he).elim)
    (fun c m₂ ht => ⟨?_, hc G₁ m₁ hg hi₁ c m₂ ht⟩) fun hn => by
      rw [Future.takeCancel_run] at hn; cases hn
  rw [(Future.takeCancel_eq ht).2.1]

/-- `wp_checkCancelC_charged` without a turn cost. -/
theorem wp_checkCancelC {γ : Type} {P : Proto Tgt γ} {t : ThreadId} {io : Io} {s : σ}
    {G : ThreadId → γ} {m : Mem} {n : Nat}
    {Q : Except ErrName Unit × σ → (ThreadId → γ) → Mem → Nat → Prop} (_hns : P.strict = false)
    (h : ∀ k, n = k + 1 → ∃ g, P.inv (upd G t g) m ∧ ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      ∀ c m₂, (Future.takeCancel.run { m₁ with current := t }).run = some (.ok (c, m₂)) →
        Q (c, s) G₁ m₂ k)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((checkCancelC io : CM Tgt σ (Except ErrName Unit)).run s) Q G m n :=
  wp_checkCancelC_charged (Proto.Charged.free hcost h)

/-- The spawner's `await` of its pending future at `p`, with record `slot` and task `child`, in
the future protocol. Before the join the task has not run (`htasks`); after it, the record
holds a result satisfying `R`, which `await` returns. -/
theorem await_wp {io : Io} {p slot : Ptr} {child : ThreadId} {s : σ} {G : ThreadId → FGh}
    {m : Mem} {n : Nat} {Q : α × σ → (ThreadId → FGh) → Mem → Nat → Prop}
    (hp : Proto.Decodes (Future α) (Future.align α) p m ∧
      ∀ f m', ((load (Future α) (Future.align α) p).run m).run = some (.ok (f, m')) →
      f = { task := some slot, result := none })
    (htid : Proto.Decodes ThreadId 8 slot m) (hfl : floor ≤ m.blocks.size)
    (htasks : ∀ u sl d, G u = .task sl d → u = child ∧ sl = slot ∧ d = false)
    (hQ : ∀ r G' m' d, R r → Q (r, s) G' m' d) :
    (futureProto slotOf R floor).WP 0 ((awaitC io p : CM Tgt σ α).run s) Q G m n := by
  unfold awaitC consumeC
  simp only [StateT.run_bind]
  refine Proto.WP.bind (Proto.WP.callMC (Proto.ErrOk.of_run rfl (Proto.load_native_of_decode hp.1))
    fun f m₁ hl => ⟨by rw [load_threads hl], ?_⟩)
  obtain rfl := hp.2 f m₁ hl
  simp only [StateT.run_bind]
  refine Proto.WP.bind (Proto.WP.callMC
    (Proto.ErrOk.of_run rfl (Proto.load_native_of_decode (htid.of_blocks (load_blocks hl))))
    fun tid m₂ ht => ⟨by rw [load_threads ht], ?_⟩)
  dsimp only
  refine Proto.WP.bind ?_
  refine Proto.WP.joinC_run (Proto.ErrOk.of_run rfl Proto.claim_native) fun rec _ _ _ k _ => ?_
  refine ⟨.main slot child, ⟨?_, ?_⟩, fun G₁ m₃ hg hi₃ =>
    ⟨not_strict, fun hf m₄ hj => ?_⟩⟩
  · rw [load_blocks ht, load_blocks hl]; exact hfl
  · intro u sl d hu
    by_cases hu0 : u = 0
    · subst hu0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ hu0] at hu
      obtain ⟨rfl, rfl, rfl⟩ := htasks u sl d hu
      exact ⟨upd_self _ _ _, fun h => by cases h⟩
  obtain ⟨-, r, hr, hh⟩ := joined_holds hi₃ hg hf
  have hh₄ : Future.Holds slot r m₄ := by
    obtain ⟨_, -, -, rfl⟩ := Proto.join_eq hj
    exact hh.of_blocks rfl
  dsimp only
  refine Proto.WP.bind (Proto.WP.callMC (Proto.ErrOk.of_run rfl (Future.take_native hh₄))
    fun v m₅ htk => ⟨by rw [Future.take_threads htk], ?_⟩)
  obtain rfl := Future.take_eq hh₄ htk
  dsimp only
  refine Proto.WP.bind (Proto.WP.callMC (Proto.ErrOk.of_run rfl Proto.store_native)
    fun _ m₆ hs => ⟨by rw [store_threads hs], ?_⟩)
  exact Proto.WP.pure' (hQ v _ _ _ hr)

/-- The spawner's `cancel` of its pending future: as `await_wp`, with a stop before the
cancelation request, after which the task may already have completed. -/
theorem cancel_wp {io : Io} {p slot : Ptr} {child : ThreadId} {s : σ} {G : ThreadId → FGh}
    {m : Mem} {n : Nat} {Q : α × σ → (ThreadId → FGh) → Mem → Nat → Prop}
    (hp : Proto.Decodes (Future α) (Future.align α) p m ∧
      ∀ f m', ((load (Future α) (Future.align α) p).run m).run = some (.ok (f, m')) →
      f = { task := some slot, result := none })
    (htid : Proto.Decodes ThreadId 8 slot m) (hfl : floor ≤ m.blocks.size)
    (htasks : ∀ u sl d, G u = .task sl d → u = child ∧ sl = slot ∧ d = false)
    (hQ : ∀ r G' m' d, R r → Q (r, s) G' m' d) :
    (futureProto slotOf R floor).WP 0 ((cancelC io p : CM Tgt σ α).run s) Q G m n := by
  unfold cancelC consumeC
  simp only [StateT.run_bind]
  refine Proto.WP.bind (Proto.WP.callMC (Proto.ErrOk.of_run rfl (Proto.load_native_of_decode hp.1))
    fun f m₁ hl => ⟨by rw [load_threads hl], ?_⟩)
  obtain rfl := hp.2 f m₁ hl
  simp only [StateT.run_bind]
  refine Proto.WP.bind (Proto.WP.callMC
    (Proto.ErrOk.of_run rfl (Proto.load_native_of_decode (htid.of_blocks (load_blocks hl))))
    fun tid m₂ ht => ⟨by rw [load_threads ht], ?_⟩)
  simp only [StateT.run_lift]
  have hstop : (futureProto slotOf R floor).inv (upd G 0 (.main slot child)) m₂ := by
    refine ⟨by rw [load_blocks ht, load_blocks hl]; exact hfl, fun u sl d hu => ?_⟩
    by_cases hu0 : u = 0
    · subst hu0; rw [upd_self] at hu; cases hu
    · rw [upd_ne _ _ hu0] at hu
      obtain ⟨rfl, rfl, rfl⟩ := htasks u sl d hu
      exact ⟨upd_self _ _ _, fun h => by cases h⟩
  refine Proto.WP.bind (Proto.WP.bind (Proto.WP.map (Proto.WP.sync fun k _ =>
    ⟨.main slot child, hstop, fun G₁ m₃ hg hi₃ _ => ?_⟩)))
  refine Proto.WP.pure' (Proto.WP.bind (Proto.WP.callMC
    (Proto.ErrOk.of_run rfl (by unfold Future.requestCancel; exact Proto.MemM.native_modify))
    fun _ m₄ hc => ?_))
  obtain ⟨hb₄, ht₄⟩ := Future.requestCancel_eq hc
  refine ⟨by rw [ht₄], ?_⟩
  have hi₄ := inv_of_blocks hi₃ hb₄
  dsimp only
  refine Proto.WP.bind (Proto.WP.bind ?_)
  refine Proto.WP.joinC_run (Proto.ErrOk.of_run rfl Proto.claim_native) fun rec _ _ _ k' _ => ?_
  refine ⟨.main slot child, ?_,
    fun G₂ m₅ hg₂ hi₅ => ⟨not_strict, fun hf m₆ hj => ?_⟩⟩
  · rw [show upd G₁ 0 (.main slot child) = G₁ by rw [← hg]; exact Proto.upd_same _ _]
    exact inv_of_blocks hi₄ rfl
  obtain ⟨-, r, hr, hh⟩ := joined_holds hi₅ hg₂ hf
  have hh₆ : Future.Holds slot r m₆ := by
    obtain ⟨_, -, -, rfl⟩ := Proto.join_eq hj
    exact hh.of_blocks rfl
  dsimp only
  refine Proto.WP.bind (Proto.WP.callMC (Proto.ErrOk.of_run rfl (Future.take_native hh₆))
    fun v m₇ htk => ⟨by rw [Future.take_threads htk], ?_⟩)
  obtain rfl := Future.take_eq hh₆ htk
  dsimp only
  refine Proto.WP.bind (Proto.WP.callMC (Proto.ErrOk.of_run rfl Proto.store_native)
    fun _ m₈ hs => ⟨by rw [store_threads hs], ?_⟩)
  refine Proto.WP.pure' ?_
  refine Proto.WP.bind (Proto.WP.callMC
    (Proto.ErrOk.of_run rfl (by unfold Future.dropCancel; exact Proto.MemM.native_modify))
    fun _ m₉ hd => ⟨?_, ?_⟩)
  · rw [(Future.dropCancel_eq hd).2]
  · exact Proto.WP.pure' (hQ v _ _ _ hr)

end FutureProto

end Conc

end Zig
