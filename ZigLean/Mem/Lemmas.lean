import ZigLean.Mem.Enc
import ZigLean.Mem.Tls
import ZigLean.Union
import ZigLean.Simp

/-!
# Lemmas about memory

The run of `loadBytes`/`storeBytes` when the access succeeds, what a store does to other
accesses, and that a store to a `const` global throws `.illegal`. The round trips
(`LawfulEnc`) of some integer widths and of error unions, and a field read of an `extern` union.
`M17` builds separation logic on these.
-/

namespace Zig

attribute [zig_unfold] callM callR

/-! ## Pointer bytes as integers (MM-11) -/

/-- A load's decode is the plain decode whenever that succeeds. -/
theorem decodeLoad_of_decode {α : Type} [Enc α] {blocks : Array Block} {bs : Array Byte} {v : α}
    (h : Enc.decode bs = pure v) : decodeLoad blocks bs = pure v := by
  unfold decodeLoad; rw [h]; rfl

/-- `decodeLoad_of_decode` in `ExceptT.run` form. -/
theorem decodeLoad_run_of_decode {α : Type} [Enc α] {blocks : Array Block} {bs : Array Byte}
    {v : α} (h : (Enc.decode bs : Result α).run = some (.ok v)) :
    (decodeLoad blocks bs : Result α).run = some (.ok v) :=
  decodeLoad_of_decode h

/-- A successful load decode: the plain decode, or (pointer bytes read as an integer) the decode
of the bytes with the pointer bytes exposed as addresses. -/
theorem decodeLoad_ok {α : Type} [Enc α] {blocks : Array Block} {bs : Array Byte} {v : α}
    (h : (decodeLoad blocks bs).run = some (.ok v)) :
    (Enc.decode bs : Result α).run = some (.ok v) ∨
      ((Enc.decode bs : Result α).run = some (.error .unspecified) ∧
        (Enc.decode (exposeBytes blocks bs) : Result α).run = some (.ok v)) := by
  unfold decodeLoad at h
  simp only [ExceptT.run_mk] at h
  split at h
  · rename_i heq
    split at h
    · exact .inr ⟨heq, h⟩
    · cases h
  · exact .inl h

/-- Decoding `α` from any bytes ends, and fails only with `.illegal` or `.unspecified`. -/
def DecodeErrors (α : Type) [Enc α] : Prop :=
  ∀ bs, (Enc.decode bs : Result α).run ≠ none ∧
    ∀ e, (Enc.decode bs : Result α).run = some (.error e) → e = .illegal ∨ e = .unspecified

theorem decodeErrors_ptr : DecodeErrors Ptr := by
  intro bs
  simp only [Enc.decode]
  split
  · split <;> simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run, throw, throwThe,
      MonadExceptOf.throw]
  all_goals simp [throw, throwThe, MonadExceptOf.throw, ExceptT.mk, ExceptT.run]

theorem decodeErrors_int (n : Nat) : DecodeErrors (BitVec n) := by
  refine fun bs => ⟨intOfBytes_run_ne_none n bs false, fun e => ?_⟩
  show (intOfBytes n bs false).run = some (.error e) → _
  unfold intOfBytes
  rw [← Array.foldr_toList]
  generalize (bs.extract 0 ((n + 7) / 8)).zipIdx.toList = l
  induction l with
  | nil => intro h; cases h
  | cons x xs ih =>
    obtain ⟨b, i⟩ := x
    simp only [List.foldr_cons]
    intro h
    rcases Result.bind_run_error h with h | ⟨hi, -, h⟩
    · exact ih h
    · revert h
      split
      · intro h; cases h
      · intro h; cases h; exact .inr rfl

/-- A load's decode ends, and fails only as its type's decode can (`DecodeErrors`). -/
theorem decodeLoad_errors {α : Type} [Enc α] (hd : DecodeErrors α) (blocks : Array Block)
    (bs : Array Byte) :
    (decodeLoad blocks bs : Result α).run ≠ none ∧
      ∀ e, (decodeLoad blocks bs : Result α).run = some (.error e) →
        e = .illegal ∨ e = .unspecified := by
  simp only [decodeLoad, ExceptT.run, ExceptT.mk]
  have h1 := hd bs
  have h2 := hd (exposeBytes blocks bs)
  simp only [ExceptT.run] at h1 h2
  split
  · split
    · exact h2
    · exact ⟨by simp, fun e h => by cases h; exact .inr rfl⟩
  · exact h1

/-! ## Stack budget (MM-5, MM-18) -/

/-- Without a stack budget (every generated `mem0`), a frame charges nothing and never
overflows. A statement over such a memory carries premise STK-01. -/
theorem enterFrame_run_none {m : Mem} (h : (m.stackOf m.current).budget = none) :
    enterFrame.run m = pure ((), m) := by
  simp [enterFrame, h, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, ExceptT.pure, ExceptT.mk, ExceptT.bind, ExceptT.bindCont]

/-- A frame that fits in the budget pushes its entry. -/
theorem enterFrame_run_fits {m : Mem} {S : Nat} (h : (m.stackOf m.current).budget = some S)
    (hfit : m.stackDepth m.current + frameBase ≤ S) :
    enterFrame.run m = pure ((), { m with stacks := m.pushEntry none frameBase }) := by
  have : ¬ S < m.stackDepth m.current + frameBase := by omega
  simp [enterFrame, h, this, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, set, StateT.set, MonadStateOf.set, pure, StateT.pure, ExceptT.pure, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont]

/-- A frame that does not fit in the budget overflows the stack. -/
theorem enterFrame_overflow {m : Mem} {S : Nat} (h : (m.stackOf m.current).budget = some S)
    (hover : S < m.stackDepth m.current + frameBase) :
    (enterFrame.run m).run = some (.error .stackOverflow) := by
  simp [enterFrame, h, hover, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
    StateT.get, throw, throwThe, MonadExceptOf.throw, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    pure, ExceptT.pure, StateT.lift, ExceptT.run]

/-- A step only counts (`Mem.ticks`). -/
@[zig_unfold] theorem tick_run (m : Mem) : tick.run m = pure ((), { m with ticks := m.ticks + 1 }) := rfl

/-- `alloc` with room (`Mem.allocOk`) makes the block `m.blocks.size`. -/
theorem alloc_run_eq (m : Mem) {kind : BlockKind} {size align : Nat}
    (hroom : m.allocOk kind size align = true) :
    (alloc kind size align).run m = pure (⟨some m.blocks.size, 0⟩, m.afterAlloc kind size align) := by
  show (if m.allocOk kind size align = true then
      (do set (m.afterAlloc kind size align); pure (⟨some m.blocks.size, 0⟩ : Ptr))
      else throw .stackOverflow : MemM Ptr).run m = _
  rw [if_pos hroom]; rfl

/-- Without room (`Mem.allocOk`) `alloc` throws `.stackOverflow` (STK-01). -/
theorem alloc_run_noRoom (m : Mem) {kind : BlockKind} {size align : Nat}
    (hroom : m.allocOk kind size align = false) :
    ((alloc kind size align).run m).run = some (.error .stackOverflow) := by
  show ((if m.allocOk kind size align = true then
      (do set (m.afterAlloc kind size align); pure (⟨some m.blocks.size, 0⟩ : Ptr))
      else throw .stackOverflow : MemM Ptr).run m).run = _
  rw [if_neg (by simp [hroom])]; rfl

/-- A stack block whose charge does not fit in its thread's budget overflows the stack (MM-18),
whatever the placement and the address space. -/
theorem alloc_stack_overflow {m : Mem} {S size align : Nat}
    (h : (m.stackOf m.current).budget = some S)
    (hover : S < m.stackDepth m.current + stackCharge size align) :
    ((alloc .stack size align).run m).run = some (.error .stackOverflow) :=
  alloc_run_noRoom m (by simp [Mem.allocOk, Mem.stackBudget?, h, Nat.not_le.mpr hover])

/-- Without a budget, `leaveFrame` changes nothing. -/
theorem leaveFrame_run_none {m : Mem} (h : (m.stackOf m.current).budget = none) :
    leaveFrame.run m = pure ((), m) := by
  simp [leaveFrame, h, StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    pure, ExceptT.pure, ExceptT.mk]

/-- An access that succeeds: its block is live, the bytes are in the block, and the address is
aligned. -/
theorem access_eq {m : Mem} {p : Ptr} {n a : Nat} {b : BlockId} {blk : Block} {o : Nat}
    (h : m.access p n a = pure (b, blk, o)) :
    p.block = some b ∧ m.blocks[b]? = some blk ∧ blk.live ∧ 0 ≤ p.off ∧
      p.off + n ≤ blk.bytes.size ∧ (blk.addr + p.off.toNat) % a = 0 ∧ o = p.off.toNat := by
  unfold Mem.access at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, ExceptT.mk, pure, ExceptT.pure] at h; cases h
  · rename_i b' hb
    split at h
    · simp only [throw, throwThe, MonadExceptOf.throw, ExceptT.mk, pure, ExceptT.pure] at h; cases h
    · rename_i blk' hblk
      split at h
      · rename_i hc
        simp [pure, ExceptT.pure, ExceptT.mk] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hb, hblk, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, rfl⟩
      · simp only [throw, throwThe, MonadExceptOf.throw, ExceptT.mk, pure, ExceptT.pure] at h
        cases h

/-! ### Futex keys (`FutexKey`, `Mem.keyAt`)

The generic facts that a protocol needs about the key of its word: the key of a pointer into an
existing block, its stability while the block keeps its address, the key of a word that an
access resolves (`Block.key`), and when two addresses give different keys (`futexAddr_inj`; for
two live words, `Mem.keyAt_ne` in `ZigLean/Sep/Core/Disjoint.lean`). -/

/-- The key of a pointer into block `b`. -/
theorem Mem.keyAt_block {m : Mem} {b : BlockId} {blk : Block} (h : m.blocks[b]? = some blk)
    (o : Int) (sh : Bool) : m.keyAt ⟨some b, o⟩ sh = some ⟨sh, futexAddr (blk.addr + o)⟩ := by
  simp [Mem.keyAt, addrIn, h]

/-- The key reads only the blocks' addresses. -/
theorem Mem.keyAt_of_blocks {m m' : Mem} (h : m'.blocks = m.blocks) (p : Ptr) (sh : Bool) :
    m'.keyAt p sh = m.keyAt p sh := by
  rw [Mem.keyAt, h, ← Mem.keyAt]

/-- A block that keeps its address keeps the keys into it. -/
theorem Mem.keyAt_of_addr {m m' : Mem} {b : BlockId} {blk blk' : Block}
    (h : m.blocks[b]? = some blk) (h' : m'.blocks[b]? = some blk') (ha : blk'.addr = blk.addr)
    (o : Int) (sh : Bool) : m'.keyAt ⟨some b, o⟩ sh = m.keyAt ⟨some b, o⟩ sh := by
  rw [Mem.keyAt_block h, Mem.keyAt_block h', ha]

/-- The key of a word that `Mem.access` resolves is its block's `Block.key`. -/
theorem Mem.keyAt_of_access {m : Mem} {p : Ptr} {n al : Nat} {b : BlockId} {blk : Block}
    {o : Nat} (h : m.access p n al = pure (b, blk, o)) (sh : Bool) :
    m.keyAt p sh = some (blk.key o sh) := by
  obtain ⟨hp, hb, -, h0, -, -, rfl⟩ := access_eq h
  obtain ⟨pb, po⟩ := p
  simp only at hp h0; subst hp
  rw [Mem.keyAt_block hb, Block.key, Int.toNat_of_nonneg h0]

/-- `futexKeyOf` reads the key and keeps the memory. -/
theorem futexKeyOf_run {m : Mem} {p : Ptr} {sh : Bool} {k : FutexKey}
    (h : m.keyAt p sh = some k) : (futexKeyOf p sh).run m = pure (k, m) := by
  have hu : p.isUndef = false := by
    obtain ⟨pb, po⟩ := p
    cases pb with
    | some b => rfl
    | none =>
      by_cases h0 : 0 ≤ po
      · exact Ptr.isUndef_of_off h0
      · simp [Mem.keyAt, addrIn, h0] at h
  simp [futexKeyOf, ptrObserve, hu, h, zig_unfold, get, getThe, MonadStateOf.get, StateT.get, ExceptT.pure,
    ExceptT.mk, ExceptT.bind, ExceptT.bindCont]

/-- The error of an operation that needs the address of a pointer without one: `.unspecified` for an
`undefined` pointer, `.illegal` for one into a block that does not exist. -/
def Ptr.addrError (p : Ptr) : Error := if p.isUndef then .unspecified else .illegal

/-- `ptrAddr` is `addrIn` in the state monad: the address and the same memory, or an error
(`Ptr.addrError`). -/
theorem ptrAddr_run_addrIn (p : Ptr) (m : Mem) : (ptrAddr p).run m = match addrIn m.blocks p with
    | some v => pure (v, m) | none => throw p.addrError := by
  obtain ⟨pb, po⟩ := p
  cases pb with
  | none =>
    by_cases h0 : 0 ≤ po
    · simp [ptrAddr, addrIn, h0]
    · have hu : (⟨none, po⟩ : Ptr).isUndef = true := by simp [Ptr.isUndef]; omega
      simp [ptrAddr, addrIn, h0, Ptr.addrError, hu]; rfl
  | some b =>
    cases hb : m.blocks[b]? <;>
      simp [ptrAddr, addrIn, Ptr.addrError, hb, zig_unfold, get, getThe, MonadStateOf.get, StateT.get,
        ExceptT.pure, ExceptT.mk, ExceptT.bind, ExceptT.bindCont, throw, throwThe,
        MonadExceptOf.throw]

/-- The key that an OS row forms from the address `a` that `ptrAddr` gave is `Mem.keyAt`. -/
theorem Mem.keyAt_of_ptrAddr {m m' : Mem} {p : Ptr} {a : Int}
    (h : (ptrAddr p).run m = pure (a, m')) (sh : Bool) : m.keyAt p sh = some ⟨sh, futexAddr a⟩ := by
  unfold Mem.keyAt
  rw [ptrAddr_run_addrIn] at h
  split at h
  · rename_i v hv
    rw [hv]
    have := congrArg ExceptT.run h
    simp [zig_unfold, ExceptT.run] at this
    rw [this.1]; rfl
  · have := congrArg ExceptT.run h
    simp [zig_unfold, ExceptT.run, throw, throwThe, MonadExceptOf.throw, ExceptT.mk,
      ExceptT.pure] at this

/-- Two addresses in `[0, 2 ^ 64)` with the same `usize` are equal. -/
theorem futexAddr_inj {a a' : Int} (h0 : 0 ≤ a) (h1 : a < 2 ^ 64) (h0' : 0 ≤ a')
    (h1' : a' < 2 ^ 64) (h : futexAddr a = futexAddr a') : a = a' := by
  unfold futexAddr at h
  rw [Int.emod_eq_of_lt h0 h1, Int.emod_eq_of_lt h0' h1'] at h
  omega

/-- The total key of an existing block's word is its `Block.key`. -/
theorem Mem.wordKey_of {m : Mem} {b : BlockId} {blk : Block} (h : m.blocks[b]? = some blk)
    (o : Nat) (sh : Bool) : m.wordKey b o sh = blk.key o sh := by
  simp [Mem.wordKey, Block.key, h]

/-- The key of a pointer into an existing block is its word's total key. -/
theorem Mem.keyAt_wordKey {m : Mem} {b : BlockId} {blk : Block} (h : m.blocks[b]? = some blk)
    (o : Nat) (sh : Bool) : m.keyAt ⟨some b, (o : Int)⟩ sh = some (m.wordKey b o sh) := by
  rw [Mem.keyAt_block h, Mem.wordKey_of h, Block.key]

/-- The total key reads only the block's address. -/
theorem Mem.wordKey_of_addr {m m' : Mem} {b : BlockId}
    (h : (m'.blocks[b]?).map (·.addr) = (m.blocks[b]?).map (·.addr)) (o : Nat) (sh : Bool) :
    m'.wordKey b o sh = m.wordKey b o sh := by
  simp only [Mem.wordKey, h]

theorem Mem.wordKey_of_blocks {m m' : Mem} (h : m'.blocks = m.blocks) (b : BlockId) (o : Nat)
    (sh : Bool) : m'.wordKey b o sh = m.wordKey b o sh :=
  Mem.wordKey_of_addr (by rw [h]) o sh

/-- Two words of one block at different offsets less than `2 ^ 64` apart have different keys:
their addresses differ by less than `2 ^ 64`, so their `usize`s differ. -/
theorem Mem.wordKey_ne_off {m : Mem} {b : BlockId} {o o' : Nat} (h : o ≠ o') (ho : o < o' + 2 ^ 64)
    (ho' : o' < o + 2 ^ 64) (sh sh' : Bool) : m.wordKey b o sh ≠ m.wordKey b o' sh' := by
  simp only [Mem.wordKey, futexAddr, ne_eq, FutexKey.mk.injEq, not_and]
  intro _ e
  generalize ((m.blocks[b]?).map (·.addr)).getD 0 = A at e
  have h1 := Int.toNat_of_nonneg (Int.emod_nonneg (A + o) (by omega : (2 : Int) ^ 64 ≠ 0))
  have h2 := Int.toNat_of_nonneg (Int.emod_nonneg (A + o') (by omega : (2 : Int) ^ 64 ≠ 0))
  rw [e] at h1
  omega

/-- A pointer into block `b` at another offset than a word of `b` has another key
(`Mem.wordKey_ne_off`), or none. -/
theorem Mem.keyAt_ne_off {m : Mem} {b : BlockId} {o o' : Nat} (h : o ≠ o') (ho : o < o' + 2 ^ 64)
    (ho' : o' < o + 2 ^ 64) (sh sh' : Bool) :
    m.keyAt ⟨some b, (o : Int)⟩ sh ≠ some (m.wordKey b o' sh') := by
  cases hb : m.blocks[b]? with
  | none => simp [Mem.keyAt, addrIn, hb]
  | some blk =>
    rw [Mem.keyAt_wordKey hb]
    exact fun e => Mem.wordKey_ne_off h ho ho' sh sh' (Option.some.inj e)

/-- A successful access starts at or above the first offset that the thread may access. -/
theorem access_lo {m : Mem} {p : Ptr} {n a : Nat} {b : BlockId} {blk : Block} {o : Nat}
    (h : m.access p n a = pure (b, blk, o)) : blk.kind.accessLo m.current ≤ o := by
  unfold Mem.access at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, ExceptT.mk, pure, ExceptT.pure] at h; cases h
  · split at h
    · simp only [throw, throwThe, MonadExceptOf.throw, ExceptT.mk, pure, ExceptT.pure] at h; cases h
    · split at h
      · rename_i hc
        simp [pure, ExceptT.pure, ExceptT.mk] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact hc.2.2.2.2
      · simp only [throw, throwThe, MonadExceptOf.throw, ExceptT.mk, pure, ExceptT.pure] at h
        cases h

/-- Two accesses at one pointer find the same block and offset, by whichever threads. -/
theorem access_unique {m m' : Mem} {p : Ptr} {n a n' a' : Nat} {r r' : BlockId × Block × Nat}
    (hb : m'.blocks = m.blocks) (h : m.access p n a = pure r) (h' : m'.access p n' a' = pure r') :
    r' = r := by
  obtain ⟨b, blk, o⟩ := r
  obtain ⟨b', blk', o'⟩ := r'
  obtain ⟨hp, hblk, -, -, -, -, rfl⟩ := access_eq h
  obtain ⟨hp', hblk', -, -, -, -, rfl⟩ := access_eq h'
  rw [hp] at hp'; cases hp'
  rw [hb, hblk] at hblk'; cases hblk'
  rfl

/-- An access of live bytes that the thread may access succeeds. -/
theorem access_of_live {m : Mem} {p : Ptr} {n a : Nat} {b : BlockId} {blk : Block}
    (hb : p.block = some b) (hblk : m.blocks[b]? = some blk) (hl : blk.live) (h0 : 0 ≤ p.off)
    (hn : p.off + n ≤ blk.bytes.size) (ha : (blk.addr + p.off.toNat) % a = 0)
    (hlo : blk.kind.accessLo m.current ≤ p.off.toNat) : m.access p n a = pure (b, blk, p.off.toNat) := by
  simp [Mem.access, hb, hblk, hl, h0, hn, ha, hlo]

/-- `access_of_live` for bytes that a resource can own (`BlockKind.mappedLo`). -/
theorem access_of {m : Mem} {p : Ptr} {n a : Nat} {b : BlockId} {blk : Block}
    (hb : p.block = some b) (hblk : m.blocks[b]? = some blk) (hl : blk.live) (h0 : 0 ≤ p.off)
    (hn : p.off + n ≤ blk.bytes.size) (ha : (blk.addr + p.off.toNat) % a = 0)
    (hlo : blk.kind.mappedLo ≤ p.off.toNat := by first | simp_all [BlockKind.mappedLo] | omega) :
    m.access p n a = pure (b, blk, p.off.toNat) :=
  access_of_live hb hblk hl h0 hn ha (Nat.le_trans (blk.kind.accessLo_le _) hlo)

/-! ### Pointer formation (`ptrProject`, MM-3) -/

@[simp] theorem Ptr.add_zero (p : Ptr) : p.add 0 = p := by cases p; simp [Ptr.add]

@[simp] theorem Ptr.add_block (p : Ptr) (n : Int) : (p.add n).block = p.block := rfl

theorem Ptr.add_off (p : Ptr) (n : Int) : (p.add n).off = p.off + n := rfl

@[simp] theorem Ptr.elem_block (p : Ptr) (size : Nat) (i : BitVec 64) :
    (p.elem size i).block = p.block := rfl

@[simp] theorem Ptr.elemSub_block (p : Ptr) (size : Nat) (i : BitVec 64) :
    (p.elemSub size i).block = p.block := rfl

theorem Ptr.add_add (p : Ptr) (x y : Int) : (p.add x).add y = p.add (x + y) := by
  simp [Ptr.add, Int.add_assoc]

theorem inBounds_iff {m : Mem} {p : Ptr} : m.inBounds p = true ↔
    ∃ b blk, p.block = some b ∧ m.blocks[b]? = some blk ∧ 0 ≤ p.off ∧ p.off ≤ blk.bytes.size := by
  unfold Mem.inBounds
  split
  · rename_i h; simp [h]
  · rename_i b h
    split
    · rename_i hk; simp [h, hk]
    · rename_i blk hk; simp [h, hk]

theorem inBounds_of {m : Mem} {p : Ptr} {b : BlockId} {blk : Block} (hb : p.block = some b)
    (hblk : m.blocks[b]? = some blk) (h0 : 0 ≤ p.off) (hn : p.off ≤ blk.bytes.size) :
    m.inBounds p = true :=
  inBounds_iff.mpr ⟨b, blk, hb, hblk, h0, hn⟩

/-- A pointer that an access of `n` bytes succeeds at is in bounds (so is `n` bytes later). -/
theorem inBounds_of_access {m : Mem} {p : Ptr} {n a : Nat} {b : BlockId} {blk : Block} {o : Nat}
    (h : m.access p n a = pure (b, blk, o)) (k : Nat) (hk : k ≤ n) :
    m.inBounds (p.add k) = true := by
  obtain ⟨hb, hblk, -, h0, hn, -⟩ := access_eq h
  exact inBounds_of (b := b) (blk := blk) hb hblk (by simp [Ptr.add]; omega) (by simp [Ptr.add]; omega)

/-- A derived pointer equal to its base is the base, in every memory (no instruction natively). -/
theorem ptrProject_same {m : Mem} {p : Ptr} (project : Ptr → Ptr) (h : project p = p) :
    (ptrProject p project).run m = pure (p, m) := by
  simp [ptrProject, StateT.run, h]

/-- A derived pointer in bounds of its base's block (base included) is formed; memory is
unchanged. -/
theorem ptrProject_run {m : Mem} {p : Ptr} (project : Ptr → Ptr)
    (hb : (project p).block = p.block) (hp : m.inBounds p = true)
    (hq : m.inBounds (project p) = true) :
    (ptrProject p project).run m = pure (project p, m) := by
  simp [ptrProject, StateT.run, hb, hp, hq]

/-- The identity projection (a zero offset after simplification) is the base. -/
@[simp] theorem ptrProject_id (p : Ptr) (m : Mem) : ptrProject p (fun x => x) m = pure (p, m) := by
  simp [ptrProject]

/-- `ptrProject_run` for a byte offset. -/
theorem ptrProject_add_run {m : Mem} {p : Ptr} {off : Int} (hp : m.inBounds p = true)
    (hq : m.inBounds (p.add off) = true) :
    (ptrProject p (·.add off)).run m = pure (p.add off, m) :=
  ptrProject_run (·.add off) rfl hp hq

/-- A byte offset of a pointer into block `b` that stays within its bytes is formed. -/
theorem ptrProject_block_run {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks[b]? = some blk)
    {p : Ptr} {k : Nat} (hp : p.block = some b) (h0 : 0 ≤ p.off) (hk : p.off + k ≤ blk.bytes.size) :
    (ptrProject p (·.add k)).run m = pure (p.add k, m) :=
  ptrProject_add_run (inBounds_of hp hb h0 (by omega))
    (inBounds_of hp hb (by simp [Ptr.add]; omega) (by simp [Ptr.add]; omega))

/-- A pointer that has an address is not `undefined`. -/
theorem Ptr.isUndef_of_ptrAddr {p : Ptr} {m m' : Mem} {a : Int}
    (h : (ptrAddr p).run m = pure (a, m')) : p.isUndef = false := by
  cases hu : p.isUndef with
  | false => rfl
  | true =>
    obtain ⟨_ | b, po⟩ := p
    · have h0 : ¬ 0 ≤ po := by simpa [Ptr.isUndef] using hu
      rw [ptrAddr_run_addrIn] at h; simp only [addrIn, h0, ↓reduceIte] at h; cases h
    · cases hu

/-- An offset of an `undefined` pointer is the `undefined` pointer. -/
theorem ptrProject_undef {m : Mem} {p : Ptr} (project : Ptr → Ptr) (hu : p.isUndef = true) :
    (ptrProject p project).run m = pure (p, m) := by
  have hb : m.inBounds p = false := by
    obtain ⟨_ | b, po⟩ := p
    · rfl
    · cases hu
  by_cases hs : project p = p
  · exact ptrProject_same project hs
  · simp [ptrProject, StateT.run, hs, hb, hu]

/-- Any other derived pointer is illegal behaviour (`getelementptr inbounds` poison). -/
theorem ptrProject_illegal {m : Mem} {p : Ptr} (project : Ptr → Ptr) (h : project p ≠ p)
    (hu : p.isUndef = false)
    (hout : ¬ ((project p).block = p.block ∧ m.inBounds p = true ∧ m.inBounds (project p) = true)) :
    (ptrProject p project).run m = throw .illegal := by
  simp only [ptrProject, StateT.run]
  rw [if_neg (by simp only [not_or]; exact ⟨h, hout⟩), hu]; rfl

/-- An address without a block (an `@ptrFromInt` address, the provenance-free result of an ambiguous
`ptrFromAddr`) has no bounds: any nonzero offset from it is `.illegal` (MM-3), only the same pointer
is formed. -/
theorem ptrProject_blockless_add_illegal (m : Mem) {a : Int} (h0 : 0 ≤ a) {k : Int} (hk : k ≠ 0) :
    (ptrProject ⟨none, a⟩ (·.add k)).run m = throw .illegal :=
  ptrProject_illegal _ (by simp [Ptr.add]; omega) (Ptr.isUndef_of_off h0) (by simp [Mem.inBounds])

/-- Pointer formation never changes memory and keeps the base's block. -/
theorem ptrProject_block {m m' : Mem} {p q : Ptr} {project : Ptr → Ptr}
    (h : (ptrProject p project).run m = pure (q, m')) : q.block = p.block ∧ m' = m := by
  by_cases hs : project p = p
  · rw [ptrProject_same project hs] at h
    simp [pure, StateT.pure, ExceptT.pure, ExceptT.mk] at h; obtain ⟨rfl, rfl⟩ := h; simp
  · by_cases hc : (project p).block = p.block ∧ m.inBounds p = true ∧ m.inBounds (project p) = true
    · rw [ptrProject_run project hc.1 hc.2.1 hc.2.2] at h
      simp [pure, StateT.pure, ExceptT.pure, ExceptT.mk] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨hc.1, rfl⟩
    · cases hu : p.isUndef with
      | true => rw [ptrProject_undef project hu] at h; cases h; exact ⟨rfl, rfl⟩
      | false => rw [ptrProject_illegal project hs hu hc] at h; cases h

/-- Pointer formation succeeds without a change to memory, with the projection or (an `undefined`
base) the base itself, or is illegal behaviour. -/
theorem ptrProject_cases (p : Ptr) (project : Ptr → Ptr) (m : Mem) :
    (∃ q, (q = project p ∨ p.isUndef = true ∧ q = p) ∧
      (ptrProject p project).run m = pure (q, m)) ∨
      (ptrProject p project).run m = throw .illegal := by
  cases hu : p.isUndef with
  | true => exact .inl ⟨p, .inr ⟨rfl, rfl⟩, ptrProject_undef project hu⟩
  | false =>
    simp only [ptrProject, StateT.run, hu]
    split
    · exact .inl ⟨_, .inl rfl, rfl⟩
    · exact .inr rfl

/-- A pointer that formation returned is the projection, or the base itself if that is `undefined`;
memory is unchanged. -/
theorem ptrProject_ok {m m' : Mem} {p q : Ptr} {project : Ptr → Ptr}
    (h : (ptrProject p project).run m = pure (q, m')) :
    (q = project p ∨ p.isUndef = true ∧ q = p) ∧ m' = m := by
  rcases ptrProject_cases p project m with ⟨r, hr, e⟩ | e
  · rw [e] at h; cases h; exact ⟨hr, rfl⟩
  · rw [e] at h; cases h

/-- **Pointer formation neither gives an `undefined` pointer an address nor takes one away**: the
result is `undefined` exactly if the base is. So the sign convention behind `Ptr.isUndef` cannot be
left or entered by an offset. -/
theorem ptrProject_isUndef {m m' : Mem} {p q : Ptr} {project : Ptr → Ptr}
    (h : (ptrProject p project).run m = pure (q, m')) : q.isUndef = p.isUndef := by
  cases hu : p.isUndef with
  | true => rw [ptrProject_undef project hu] at h; cases h; exact hu
  | false =>
    have hb := (ptrProject_block h).1
    by_cases hs : project p = p
    · rw [ptrProject_same project hs] at h; cases h; exact hu
    · obtain ⟨_ | b, po⟩ := p
      · rw [ptrProject_illegal project hs hu (by simp [Mem.inBounds])] at h; cases h
      · exact Ptr.isUndef_of_block hb

/-- The smallest case: the `undefined` pointer of the oracle word 0 is at offset -1. A step of 4 bytes
would land on offset 3, a pointer with an address; formation returns the `undefined` pointer. -/
example (m : Mem) : (ptrProject ⟨none, -1⟩ (·.add 4)).run m = pure (⟨none, -1⟩, m) :=
  ptrProject_undef _ rfl

/-- The other direction: `@fieldParentPtr`'s step of -8 from the integer address 4 would land on the
negative offset -4; formation is `.illegal`. -/
example (m : Mem) : (ptrProject ⟨none, 4⟩ (·.add (-8))).run m = throw .illegal :=
  ptrProject_blockless_add_illegal m (by decide) (by decide)

/-- An error union's payload is first (offset 0) or follows the 2-byte error code at offset 0. -/
theorem errUnionOffsets_payload (size align : Nat) :
    (errUnionOffsets size align).2 = 0 ∨ errUnionOffsets size align = (0, 2) := by
  unfold errUnionOffsets
  split
  · simp
  · split
    · simp
    · have : align = 0 ∨ align = 1 := by omega
      rcases this with h | h <;> simp [h, alignUp]

/-- Once an access reached the error code of the error union at `p`, its payload pointer is
formed (`tryPayloadPtr`, `errSetOk`): it is the base, or one past the 2-byte code at the base,
so it lies in bounds of the code's block. -/
theorem errPayloadPtr_formed {α : Type} [Enc α] {m : Mem} {p : Ptr} {a : Nat}
    {r : BlockId × Block × Nat}
    (h : m.access (p.add (errUnionOffsets (Enc.size α) (Enc.align α)).1) 2 a = pure r) :
    (ptrProject p (errPayloadPtr α)).run m = pure (errPayloadPtr α p, m) := by
  rcases errUnionOffsets_payload (Enc.size α) (Enc.align α) with h0 | he
  · have hp : errPayloadPtr α p = p := by simp [errPayloadPtr, h0]
    rw [hp]; exact ptrProject_same _ hp
  · obtain ⟨b, blk, o⟩ := r
    have h' : m.access p 2 a = pure (b, blk, o) := by simpa [he] using h
    exact ptrProject_run _ rfl (by simpa using inBounds_of_access h' 0 (by omega))
      (by simpa [errPayloadPtr, he] using inBounds_of_access h' 2 (by omega))

theorem writeBytes_size (a : Array Byte) (o : Nat) (bs : Array Byte) (h : o + bs.size ≤ a.size) :
    (writeBytes a o bs).size = a.size := by
  simp [writeBytes_eq]; omega

/-- A read of the written range gives the written bytes. -/
theorem extract_writeBytes (a : Array Byte) (o : Nat) (bs : Array Byte) (h : o + bs.size ≤ a.size) :
    (writeBytes a o bs).extract o (o + bs.size) = bs := by
  apply Array.ext
  · simp [writeBytes_eq]; omega
  · intro i _ _
    have ho : Min.min o a.size = o := Nat.min_eq_left (by omega)
    simp [writeBytes_eq, ho]

/-- A read of a range that does not overlap the written one is unchanged. -/
theorem extract_writeBytes_disjoint (a : Array Byte) (o : Nat) (bs : Array Byte) (o' n : Nat)
    (h : o + bs.size ≤ a.size) (h' : o' + n ≤ a.size) (hd : o + bs.size ≤ o' ∨ o' + n ≤ o) :
    (writeBytes a o bs).extract o' (o' + n) = a.extract o' (o' + n) := by
  apply Array.ext
  · simp [writeBytes_eq]; omega
  · intro i h1 _
    have ho : Min.min o a.size = o := Nat.min_eq_left (by omega)
    simp only [Array.size_extract, writeBytes_size a o bs h] at h1
    simp only [writeBytes_eq, Array.getElem_extract, Array.getElem_append, Array.size_append,
      Array.size_extract, ho]
    split
    · split
      · simp
      · omega
    · congr 1; omega

/-- `recordAccess` at `block`/`off`/`len`/`kind` succeeds (does not race) on `m`, and its effect:
bumps the current thread's clock and appends the footprint entry, leaving `blocks` untouched. A
`NoRace` hypothesis is a precondition on every lemma below that composes a load or a store, the
same way `Mem.access`'s own success is (`access_eq`/`access_of`) — it is not derived from an
invariant on `Mem` (an arbitrary `Mem` value has no such invariant), so a caller composing several
accesses in one thread (no concurrent access to the same bytes, the common case for the example
proofs) discharges it directly at each step. -/
def NoRace (m : Mem) (block : BlockId) (off len : Nat) (kind : AccessKind) : Prop :=
  raceCheck m (VClock.bump (m.clocks[m.current]!) m.current) block off len kind = none

/-- No footprint entry races with the access: `NoRace`, whether or not `m.solo` skips the scan. -/
theorem noRace_of_raceAt {m : Mem} {block : BlockId} {off len : Nat} {kind : AccessKind}
    (h : raceAt m.footprint (VClock.bump (m.clocks[m.current]!) m.current) block off len kind = none) :
    NoRace m block off len kind := by
  unfold NoRace raceCheck; split <;> simp_all

/-- **A zero-length access races with nothing**: it touches no byte. -/
theorem noRace_zero (m : Mem) (block : BlockId) (off : Nat) (kind : AccessKind) :
    NoRace m block off 0 kind := by
  apply noRace_of_raceAt
  unfold raceAt
  rw [Array.findSome?_eq_none_iff]
  intro e _
  simp

theorem recordAccess_run {m : Mem} {block : BlockId} {off len : Nat} {kind : AccessKind}
    (hnr : NoRace m block off len kind) :
    (recordAccess block off len kind).run m = pure ((), { m with
      clocks := m.clocks.set! m.current (VClock.bump (m.clocks[m.current]!) m.current),
      footprint := m.footprint.push
        { tid := m.current, clock := VClock.bump (m.clocks[m.current]!) m.current,
          block, off, len, kind },
      scOff := m.scOffIf (m.writesCompared block off len kind) }) := by
  unfold recordAccess NoRace at *
  simp only [get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, set, StateT.set,
    MonadStateOf.set, pure, StateT.run, ExceptT.pure, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, Option.bind_some, hnr]

/-- The memory after a race-free `recordAccess` at `block`/`off`/`len`/`kind` on `m`
(`recordAccess_run`). -/
def Mem.recordAt (m : Mem) (block : BlockId) (off len : Nat) (kind : AccessKind) : Mem :=
  { m with
    clocks := m.clocks.set! m.current (VClock.bump (m.clocks[m.current]!) m.current),
    footprint := m.footprint.push
      { tid := m.current, clock := VClock.bump (m.clocks[m.current]!) m.current,
        block, off, len, kind },
    scOff := m.scOffIf (m.writesCompared block off len kind) }

/-- The memory after a successful `recordAccessIn` for the block `blk`: unchanged for a `const`
global (a read of one records nothing), `recordAt` otherwise. -/
def Mem.readAt (m : Mem) (blk : Block) (block : BlockId) (off len : Nat) (kind : AccessKind) :
    Mem :=
  if blk.kind = .constGlobal then m else m.recordAt block off len kind

@[simp] theorem Mem.readAt_of_ne {m : Mem} {blk : Block} {block : BlockId} {off len : Nat}
    {kind : AccessKind} (hK : blk.kind ≠ .constGlobal) :
    m.readAt blk block off len kind = m.recordAt block off len kind := by
  simp [Mem.readAt, hK]

@[simp] theorem Mem.readAt_const {m : Mem} {blk : Block} {block : BlockId} {off len : Nat}
    {kind : AccessKind} (hK : blk.kind = .constGlobal) :
    m.readAt blk block off len kind = m := by
  simp [Mem.readAt, hK]

/-- `Mem.readAt` is `m` or `m.recordAt`: a property of both is one of `readAt`. -/
theorem Mem.readAt_cases {m : Mem} {blk : Block} {block : BlockId} {off len : Nat}
    {kind : AccessKind} {P : Mem → Prop} (h0 : P m) (h1 : P (m.recordAt block off len kind)) :
    P (m.readAt blk block off len kind) := by
  unfold Mem.readAt; split
  · exact h0
  · exact h1

@[simp] theorem Mem.readAt_blocks {m : Mem} {blk : Block} {block : BlockId} {off len : Nat}
    {kind : AccessKind} : (m.readAt blk block off len kind).blocks = m.blocks :=
  Mem.readAt_cases (P := fun x => x.blocks = m.blocks) rfl rfl

@[simp] theorem Mem.readAt_threads {m : Mem} {blk : Block} {block : BlockId} {off len : Nat}
    {kind : AccessKind} : (m.readAt blk block off len kind).threads = m.threads :=
  Mem.readAt_cases (P := fun x => x.threads = m.threads) rfl rfl

@[simp] theorem Mem.readAt_current {m : Mem} {blk : Block} {block : BlockId} {off len : Nat}
    {kind : AccessKind} : (m.readAt blk block off len kind).current = m.current :=
  Mem.readAt_cases (P := fun x => x.current = m.current) rfl rfl

@[simp] theorem Mem.readAt_atomics {m : Mem} {blk : Block} {block : BlockId} {off len : Nat}
    {kind : AccessKind} : (m.readAt blk block off len kind).atomics = m.atomics :=
  Mem.readAt_cases (P := fun x => x.atomics = m.atomics) rfl rfl

@[simp] theorem Mem.readAt_host {m : Mem} {blk : Block} {block : BlockId} {off len : Nat}
    {kind : AccessKind} : (m.readAt blk block off len kind).host = m.host :=
  Mem.readAt_cases (P := fun x => x.host = m.host) rfl rfl

/-! ## The thread records' `threadlocal` instances (`ZigLean/Mem/Tls.lean`) -/

@[simp] theorem Mem.setTls_blocks (m : Mem) (t : ThreadId) (ids : Array (BlockId × BlockId)) :
    (m.setTls t ids).blocks = m.blocks := rfl

@[simp] theorem Mem.setTls_current (m : Mem) (t : ThreadId) (ids : Array (BlockId × BlockId)) :
    (m.setTls t ids).current = m.current := rfl

@[simp] theorem Mem.setTls_clocks (m : Mem) (t : ThreadId) (ids : Array (BlockId × BlockId)) :
    (m.setTls t ids).clocks = m.clocks := rfl

@[simp] theorem Mem.setTls_footprint (m : Mem) (t : ThreadId) (ids : Array (BlockId × BlockId)) :
    (m.setTls t ids).footprint = m.footprint := rfl

@[simp] theorem Mem.setTls_threads_size (m : Mem) (t : ThreadId)
    (ids : Array (BlockId × BlockId)) : (m.setTls t ids).threads.size = m.threads.size := by
  simp [Mem.setTls]

theorem Mem.tlsOf_setTls (m : Mem) (t u : ThreadId) (ids : Array (BlockId × BlockId))
    (ht : t < m.threads.size) :
    (m.setTls t ids).tlsOf u = if u = t then ids else m.tlsOf u := by
  unfold Mem.tlsOf Mem.setTls
  simp only [Array.getElem?_modify]
  by_cases hu : u = t
  · subst hu; simp [Array.getElem?_eq_getElem ht]
  · simp [Ne.symm hu, hu]

theorem Mem.tlsOf_setTls_ne (m : Mem) {t u : ThreadId} (ids : Array (BlockId × BlockId)) (h : u ≠ t) :
    (m.setTls t ids).tlsOf u = m.tlsOf u := by
  unfold Mem.tlsOf Mem.setTls
  simp [Array.getElem?_modify, Ne.symm h]

/-- A thread that does not exist gets no instances. -/
theorem Mem.setTls_of_size_le {m : Mem} {t : ThreadId} (ids : Array (BlockId × BlockId))
    (h : m.threads.size ≤ t) : m.setTls t ids = m := by
  have e : (m.threads.modify t fun r => { r with tls := ids }) = m.threads :=
    Array.ext_getElem? fun i => by
      rw [Array.getElem?_modify]
      split
      · rename_i h'; subst h'; simp [Array.getElem?_eq_none h]
      · rfl
  unfold Mem.setTls; rw [e]

theorem Mem.tlsOf_of_threads {m m' : Mem} (h : m'.threads = m.threads) (t : ThreadId) :
    m'.tlsOf t = m.tlsOf t := by
  unfold Mem.tlsOf; rw [h]

/-! ## The environment components

The parts of a memory that only the environment's own primitives change: the device state
(`Mem.dev`, L13: `vload`, `vstore`, `vasm`, `vasmEffect`), the installed host (`Mem.host`, ENV-01/03:
`Env.Linux.read`/`write`/`close`), the clock-read count (`Mem.os.clockReads`, OSK-01:
`Os.readClock`), and which blocks are the `threadlocal` instances of thread `t` (`Mem.tlsOf`, one
component per thread: `Mem.setTls`, the thread's start). The full-state logic speaks of each by the
fragments of one cell (`ZigLean/Sep/Core/MemAuth.lean`, `docs/sep-full-state.md` §Environment
fragments); every other primitive keeps all of them at once (`Mem.env`). -/

/-- An environment component (module section above). -/
inductive EnvKey where
  | dev
  | host
  | clock
  | tls (t : ThreadId)
  deriving DecidableEq, Repr

/-- The value of an environment component. -/
abbrev EnvKey.Val : EnvKey → Type
  | .dev => DevState
  | .host => Env.Host
  | .clock => Nat
  | .tls _ => Array (BlockId × BlockId)

/-- The memory's environment: the value of each component. -/
def Mem.env (m : Mem) : (k : EnvKey) → k.Val
  | .dev => m.dev
  | .host => m.host
  | .clock => m.os.clockReads
  | .tls t => m.tlsOf t

/-- The memory with the component `k` replaced by `v`: the step of `k`'s own primitive. -/
def Mem.putEnv (m : Mem) : (k : EnvKey) → k.Val → Mem
  | .dev, D => { m with dev := D }
  | .host, H => { m with host := H }
  | .clock, n => { m with os := { m.os with clockReads := n } }
  | .tls t, ids => m.setTls t ids

/-- `m` has the component `k`: a thread that does not exist has no instances. -/
def EnvKey.In (m : Mem) : EnvKey → Prop
  | .tls t => t < m.threads.size
  | _ => True

/-- Two memories have the same environment iff each component agrees: `simp` reduces a step's
`m'.env = m.env` to its components, which a record update leaves by projection. -/
@[simp] theorem Mem.env_eq_iff {m m' : Mem} :
    m'.env = m.env ↔ m'.dev = m.dev ∧ m'.host = m.host ∧ m'.os.clockReads = m.os.clockReads ∧
      ∀ t : ThreadId, ((m'.threads[t]?).map (·.tls)).getD #[] = ((m.threads[t]?).map (·.tls)).getD #[] := by
  constructor
  · intro h
    exact ⟨congrFun h .dev, congrFun h .host, congrFun h .clock, fun t => congrFun h (.tls t)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    funext k; cases k with
    | dev => exact h1
    | host => exact h2
    | clock => exact h3
    | tls t => exact h4 t

/-- A step that changes only the thread records, and no thread's instances, keeps the environment. -/
theorem Mem.env_of_threads {m : Mem} {ts : Array ThreadRec}
    (h : ∀ t : ThreadId, ((ts[t]?).map (·.tls)).getD #[] = m.tlsOf t) :
    ({ m with threads := ts } : Mem).env = m.env :=
  Mem.env_eq_iff.mpr ⟨rfl, rfl, rfl, h⟩

/-- A new thread has no instances yet. -/
theorem Mem.env_push (m : Mem) {rec : ThreadRec} (h : rec.tls = #[]) :
    ({ m with threads := m.threads.push rec } : Mem).env = m.env :=
  Mem.env_of_threads fun t => by
    unfold Mem.tlsOf
    rw [Array.getElem?_push]
    split
    · rename_i e; subst e; simp [h]
    · rfl

/-- A new record of a thread (a join, a detach) with the instances of the old one. -/
theorem Mem.env_setThread (m : Mem) {u : ThreadId} {rec : ThreadRec}
    (h : u < m.threads.size → rec.tls = m.tlsOf u) :
    ({ m with threads := m.threads.set! u rec } : Mem).env = m.env :=
  Mem.env_of_threads fun t => by
    by_cases e : u = t
    · subst e
      by_cases hu : u < m.threads.size
      · simp [Array.set!_eq_setIfInBounds, hu, h hu]
      · simp [Mem.tlsOf, Array.set!_eq_setIfInBounds, hu]
    · simp [Mem.tlsOf, Array.set!_eq_setIfInBounds, e]

theorem Mem.env_putEnv_self (m : Mem) (k : EnvKey) (v : k.Val) (hk : k.In m) :
    (m.putEnv k v).env k = v := by
  cases k with
  | tls t => exact (Mem.tlsOf_setTls m t t v hk).trans (if_pos rfl)
  | _ => rfl

/-- Setting a component to its own value changes nothing. -/
@[simp] theorem Mem.putEnv_env (m : Mem) (k : EnvKey) : m.putEnv k (m.env k) = m := by
  cases k with
  | tls t =>
    show m.setTls t (m.tlsOf t) = m
    have e : (m.threads.modify t fun r => { r with tls := m.tlsOf t }) = m.threads := by
      refine Array.ext_getElem? fun i => ?_
      rw [Array.getElem?_modify]
      split
      · rename_i h; subst h
        cases hr : m.threads[t]? with
        | none => rfl
        | some r => simp [Mem.tlsOf, hr]
      · rfl
    unfold Mem.setTls
    rw [e]
  | _ => rfl

theorem Mem.env_putEnv_ne (m : Mem) {k k' : EnvKey} (v : k.Val) (h : k' ≠ k) :
    (m.putEnv k v).env k' = m.env k' := by
  cases k <;> cases k' <;> first
    | rfl
    | exact absurd rfl h
    | exact Mem.tlsOf_setTls_ne m v fun e => h (by rw [e])

@[simp] theorem Mem.putEnv_blocks (m : Mem) (k : EnvKey) (v : k.Val) : (m.putEnv k v).blocks = m.blocks := by
  cases k <;> rfl

@[simp] theorem Mem.putEnv_stacks (m : Mem) (k : EnvKey) (v : k.Val) : (m.putEnv k v).stacks = m.stacks := by
  cases k <;> rfl

@[simp] theorem Mem.putEnv_place (m : Mem) (k : EnvKey) (v : k.Val) : (m.putEnv k v).place = m.place := by
  cases k <;> rfl

@[simp] theorem Mem.putEnv_ticks (m : Mem) (k : EnvKey) (v : k.Val) : (m.putEnv k v).ticks = m.ticks := by
  cases k <;> rfl

@[simp] theorem Mem.putEnv_current (m : Mem) (k : EnvKey) (v : k.Val) :
    (m.putEnv k v).current = m.current := by
  cases k <;> rfl

@[simp] theorem Mem.putEnv_footprint (m : Mem) (k : EnvKey) (v : k.Val) :
    (m.putEnv k v).footprint = m.footprint := by
  cases k <;> rfl

@[simp] theorem Mem.putEnv_threads_size (m : Mem) (k : EnvKey) (v : k.Val) :
    (m.putEnv k v).threads.size = m.threads.size := by
  cases k <;> first | rfl | exact Mem.setTls_threads_size ..

/-- `m'` has `m`'s stack states, placement, step count and environment (`Mem.env`): a step that
only records accesses, reads, writes bytes, or changes the threads' vector clocks (`Mem.clocks`,
not the clock-read count `Mem.os.clockReads`), threads' views or atomic locations.
(The stack tokens, the step meter and the environment fragments of the full-state logic read only
these and the blocks: `ZigLean/Sep/Core/MemAuth.lean`.) -/
def Mem.Aux (m m' : Mem) : Prop :=
  m'.stacks = m.stacks ∧ m'.place = m.place ∧ m'.ticks = m.ticks ∧ m'.env = m.env

theorem Mem.Aux.refl (m : Mem) : m.Aux m := ⟨rfl, rfl, rfl, rfl⟩

/-- Changing only the OS state preserves the environment when the clock cursor stays put. -/
theorem Mem.Aux.osState {m : Mem} {o : OsState} (hc : o.clockReads = m.os.clockReads) :
    m.Aux { m with os := o } :=
  ⟨rfl, rfl, rfl, Mem.env_eq_iff.mpr ⟨rfl, rfl, hc, fun _ => rfl⟩⟩

theorem Mem.Aux.trans {m₁ m₂ m₃ : Mem} (h₁ : m₁.Aux m₂) (h₂ : m₂.Aux m₃) : m₁.Aux m₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.trans h₁.2.2.2⟩

/-- The step count of an `Aux` step. -/
theorem Mem.Aux.ticks {m m' : Mem} (h : m.Aux m') : m'.ticks = m.ticks := h.2.2.1

/-- The environment of an `Aux` step. -/
theorem Mem.Aux.env {m m' : Mem} (h : m.Aux m') : m'.env = m.env := h.2.2.2

@[simp] theorem Mem.readAt_stacks {m : Mem} {blk : Block} {block : BlockId} {off len : Nat}
    {kind : AccessKind} : (m.readAt blk block off len kind).stacks = m.stacks :=
  Mem.readAt_cases (P := fun x => x.stacks = m.stacks) rfl rfl

@[simp] theorem Mem.readAt_place {m : Mem} {blk : Block} {block : BlockId} {off len : Nat}
    {kind : AccessKind} : (m.readAt blk block off len kind).place = m.place :=
  Mem.readAt_cases (P := fun x => x.place = m.place) rfl rfl

@[simp] theorem Mem.readAt_ticks {m : Mem} {blk : Block} {block : BlockId} {off len : Nat}
    {kind : AccessKind} : (m.readAt blk block off len kind).ticks = m.ticks :=
  Mem.readAt_cases (P := fun x => x.ticks = m.ticks) rfl rfl

@[simp] theorem Mem.readAt_dev {m : Mem} {blk : Block} {block : BlockId} {off len : Nat}
    {kind : AccessKind} : (m.readAt blk block off len kind).dev = m.dev :=
  Mem.readAt_cases (P := fun x => x.dev = m.dev) rfl rfl

@[simp] theorem Mem.readAt_os {m : Mem} {blk : Block} {block : BlockId} {off len : Nat}
    {kind : AccessKind} : (m.readAt blk block off len kind).os = m.os :=
  Mem.readAt_cases (P := fun x => x.os = m.os) rfl rfl

/-- `recordAccessIn` of a block that is not a `const` global is `recordAccess`. -/
theorem recordAccessIn_of_ne {b : BlockId} {blk : Block} {o n : Nat} {kind : AccessKind}
    (hK : blk.kind ≠ .constGlobal) : recordAccessIn b blk o n kind = recordAccess b o n kind := by
  simp [recordAccessIn, hK]

/-- **A read of a `const` global records nothing.** -/
theorem recordAccessIn_const {b : BlockId} {blk : Block} {o n : Nat} {kind : AccessKind}
    (hK : blk.kind = .constGlobal) (hk : kind.isWrite = false) :
    recordAccessIn b blk o n kind = pure () := by
  simp [recordAccessIn, hK, hk]

theorem recordAccessIn_run {m : Mem} {b : BlockId} {blk : Block} {o n : Nat} {kind : AccessKind}
    (hk : blk.kind = .constGlobal → kind.isWrite = false) (hnr : NoRace m b o n kind) :
    (recordAccessIn b blk o n kind).run m = pure ((), m.readAt blk b o n kind) := by
  by_cases hK : blk.kind = .constGlobal
  · rw [recordAccessIn_const hK (hk hK), Mem.readAt_const hK]; rfl
  · rw [recordAccessIn_of_ne hK, Mem.readAt_of_ne hK, recordAccess_run hnr]; rfl

/-! ## Single-thread executions

A per-call-site `NoRace` hypothesis is the general obligation (`NoRace`'s own doc comment), but a
program that never spawns a thread (all of `M17`'s example proofs) discharges it uniformly: no
other thread ever runs, so no footprint entry can be concurrent with the current access. -/

theorem VClock.le_iff {a b : VClock} : VClock.le a b = true ↔ ∀ i, a.get i ≤ b.get i := by
  unfold VClock.le
  constructor
  · intro h i
    by_cases hi : i < Nat.max a.size b.size
    · have h' := (Array.all_eq_true.mp h) i (by simpa using hi)
      rw [Array.getElem_range (by simpa using hi)] at h'
      exact Nat.ble_eq.mp h'
    · have hmax : Nat.max a.size b.size ≤ i := Nat.not_lt.mp hi
      have ha : a.size ≤ i := Nat.le_trans (Nat.le_max_left _ _) hmax
      have hb : b.size ≤ i := Nat.le_trans (Nat.le_max_right _ _) hmax
      simp [VClock.get, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none ha,
        Array.getElem?_eq_none hb]
  · intro h
    apply Array.all_eq_true.mpr
    intro i hi
    rw [Array.getElem_range (by simpa using hi)]
    exact Nat.ble_eq.mpr (h i)

theorem VClock.le_refl (c : VClock) : VClock.le c c = true := VClock.le_iff.mpr fun _ => Nat.le_refl _

theorem VClock.le_trans {a b c : VClock} (hab : VClock.le a b = true) (hbc : VClock.le b c = true) :
    VClock.le a c = true :=
  VClock.le_iff.mpr fun i => Nat.le_trans (VClock.le_iff.mp hab i) (VClock.le_iff.mp hbc i)

/-- The empty clock (`default`, a thread with no access yet) is below every clock. -/
theorem VClock.le_default (c : VClock) : VClock.le default c = true :=
  VClock.le_iff.mpr fun i => by
    show (#[] : Array Nat).getD i 0 ≤ _
    simp

/-- A clock with one component above `b`'s is not below `b`. -/
theorem VClock.le_eq_false {a b : VClock} {i : ThreadId} (h : b.get i < a.get i) :
    VClock.le a b = false := by
  cases hl : VClock.le a b
  · rfl
  · have := VClock.le_iff.mp hl i; omega

/-- `VClock.merge` is a genuine upper bound: `a`'s own component is never lost. -/
theorem VClock.get_merge (a b : VClock) (i : ThreadId) :
    (VClock.merge a b).get i = Nat.max (a.get i) (b.get i) := by
  unfold VClock.merge VClock.get
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range]
  by_cases hi : i < Nat.max a.size b.size
  · simp only [hi, ite_true, Option.map_some, Option.getD_some]
  · simp only [hi, ite_false, Option.map_none, Option.getD_none]
    have hmax : Nat.max a.size b.size ≤ i := Nat.not_lt.mp hi
    have ha : a.size ≤ i := Nat.le_trans (Nat.le_max_left _ _) hmax
    have hb : b.size ≤ i := Nat.le_trans (Nat.le_max_right _ _) hmax
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none ha, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none hb]
    rfl

theorem VClock.le_merge_left (a b : VClock) : VClock.le a (VClock.merge a b) = true :=
  VClock.le_iff.mpr fun i => by rw [VClock.get_merge]; exact Nat.le_max_left _ _

theorem VClock.le_merge_right (a b : VClock) : VClock.le b (VClock.merge a b) = true :=
  VClock.le_iff.mpr fun i => by rw [VClock.get_merge]; exact Nat.le_max_right _ _

theorem VClock.merge_le {a b c : VClock} (ha : VClock.le a c = true) (hb : VClock.le b c = true) :
    VClock.le (VClock.merge a b) c = true :=
  VClock.le_iff.mpr fun i => by
    rw [VClock.get_merge]
    exact Nat.max_le.mpr ⟨VClock.le_iff.mp ha i, VClock.le_iff.mp hb i⟩

/-- The padding a bump to `t` may append does not change any component already in `c`, and (if it
extends the array) leaves every new component but `t` itself at `0`. -/
theorem VClock.get_pad (c : VClock) (t i : ThreadId) (_h : i ≠ t) :
    ((if t < c.size then c else c ++ Array.replicate (t + 1 - c.size) 0) : VClock).get i =
      c.get i := by
  unfold VClock.get
  by_cases ht : t < c.size
  · simp [ht]
  · simp only [ht, ↓reduceIte, Array.getD_eq_getD_getElem?, Array.getElem?_append]
    by_cases hi : i < c.size
    · simp [hi]
    · simp only [hi, ↓reduceIte, Array.getElem?_replicate]
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hi)]
      split <;> rfl

/-- Bumping `t`'s own component leaves every other component as-is. -/
theorem VClock.get_bump_ne (c : VClock) (t i : ThreadId) (h : i ≠ t) :
    (VClock.bump c t).get i = c.get i := by
  unfold VClock.bump VClock.get
  rw [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds_ne (Ne.symm h), ← Array.getD_eq_getD_getElem?]
  exact VClock.get_pad c t i h

/-- Bumping `t`'s own component increases it by one.

`t : Nat`, not `ThreadId`: mixing the `ThreadId` abbrev into arithmetic on `c.size` (a bare `Nat`)
makes Lean's binop elaborator pick inconsistent (though defeq) instance paths across the
expression, so `omega` fails to relate the hypotheses to the goal — see the sibling helper
`have`s below, which hit exactly this if stated over `ThreadId`. -/
theorem VClock.get_bump_self (c : VClock) (t : Nat) :
    (VClock.bump c t).get t = c.get t + 1 := by
  unfold VClock.bump VClock.get
  rw [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds]
  by_cases ht : t < c.size
  · simp only [ht, ↓reduceIte]
    rw [Array.getElem?_setIfInBounds_self_of_lt ht, Option.getD_some]
  · have hge : c.size ≤ t := Nat.le_of_not_lt ht
    have hpad : (c ++ Array.replicate (t + 1 - c.size) 0 : VClock).size = t + 1 := by
      simp only [Array.size_append, Array.size_replicate]; omega
    have hsize : t < (c ++ Array.replicate (t + 1 - c.size) 0 : VClock).size := by omega
    simp only [ht, ↓reduceIte]
    rw [Array.getElem?_setIfInBounds_self_of_lt hsize, Option.getD_some]
    congr 1
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_append]
    simp only [ht, ↓reduceIte, Array.getElem?_replicate]
    have hlt : t - c.size < t + 1 - c.size := by omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge]
    simp [hlt]

/-- Bumping only ever increases (or leaves unchanged) every component. -/
theorem VClock.le_bump (c : VClock) (t : ThreadId) : VClock.le c (VClock.bump c t) = true := by
  apply VClock.le_iff.mpr
  intro i
  by_cases hi : i = t
  · subst hi; rw [VClock.get_bump_self]; omega
  · rw [VClock.get_bump_ne c t i hi]; exact Nat.le_refl _

/-- Every recorded access was made by `m`'s current thread, and its clock is dominated by the
current thread's own (present) clock. True of the initial memory (empty footprint), and preserved
by every race-free access on the same thread (`singleThread_recordAt`) — so a program that never
spawns another thread carries this as a standing invariant, discharging `NoRace` for free at every
step (`noRace_of_singleThread`) instead of a bespoke hypothesis per call site. The bound on
`current` is carried alongside so `recordAt`'s `set!` provably lands on a real slot. -/
def Mem.SingleThread (m : Mem) : Prop :=
  m.current < m.clocks.size ∧
    ∀ e ∈ m.footprint, e.tid = m.current ∧ VClock.le e.clock (m.clocks[m.current]!) = true

theorem singleThread_empty {m : Mem} (hf : m.footprint = #[]) (hc : m.current < m.clocks.size) :
    m.SingleThread := ⟨hc, by simp [hf]⟩

theorem noRace_of_singleThread {m : Mem} (h : m.SingleThread) (block off len : Nat)
    (kind : AccessKind) : NoRace m block off len kind := by
  apply noRace_of_raceAt
  unfold raceAt
  rw [Array.findSome?_eq_none_iff]
  intro e he
  have ⟨_, hle⟩ := h.2 e he
  have hle' := VClock.le_trans hle (VClock.le_bump m.clocks[m.current]! m.current)
  simp [VClock.concurrent, hle']

/-- MM-14: on a single-thread memory, `raceCheck`'s skip changes nothing — the scan it skips
finds no race either. -/
theorem raceCheck_eq_raceAt {m : Mem} (h : m.SingleThread) (block off len : Nat)
    (kind : AccessKind) :
    raceCheck m (VClock.bump (m.clocks[m.current]!) m.current) block off len kind =
      raceAt m.footprint (VClock.bump (m.clocks[m.current]!) m.current) block off len kind := by
  have hr : raceAt m.footprint (VClock.bump (m.clocks[m.current]!) m.current) block off len kind
      = none := by
    unfold raceAt
    rw [Array.findSome?_eq_none_iff]
    intro e he
    have ⟨_, hle⟩ := h.2 e he
    have hle' := VClock.le_trans hle (VClock.le_bump m.clocks[m.current]! m.current)
    simp [VClock.concurrent, hle']
  unfold raceCheck; split <;> simp [hr]

/-- The end of a block does not race if every thread's clock is below the current thread's
(each thread joined into it, or no other thread). -/
theorem freeRaces_of_le {m : Mem} {b n : Nat}
    (h : ∀ u < m.clocks.size, VClock.le (m.clocks[u]!) (m.clocks[m.current]!) = true) :
    m.freeRaces b n = false := by
  apply Bool.eq_false_iff.mpr
  intro hany
  obtain ⟨i, hi, he⟩ := Array.any_eq_true.mp hany
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at he
  have hle : VClock.le (m.clocks[m.footprint[i].tid]!)
      (VClock.bump (m.clocks[m.current]!) m.current) = true := by
    by_cases hu : m.footprint[i].tid < m.clocks.size
    · exact VClock.le_trans (h _ hu) (VClock.le_bump _ _)
    · rw [getElem!_neg m.clocks _ hu]; exact VClock.le_default _
  rw [he.1.2] at hle; cases hle

/-- The end of a block does not race if each access to its bytes (of positive length: a
zero-length one touches none) happened before the current thread. -/
theorem freeRaces_of_clock {m : Mem} {b n : Nat}
    (h : ∀ e ∈ m.footprint, e.block = b → 0 < e.len → e.off < n →
      VClock.le e.clock (m.clocks[m.current]!) = true) :
    m.freeRaces b n = false := by
  apply Bool.eq_false_iff.mpr
  intro hany
  obtain ⟨i, hi, he⟩ := Array.any_eq_true.mp hany
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨hb, hl⟩, ho⟩, -⟩, hcl⟩, -⟩, -⟩ := he
  have hle := VClock.le_trans (h _ (Array.getElem_mem hi) hb hl ho)
    (VClock.le_bump (m.clocks[m.current]!) m.current)
  rw [hcl] at hle; cases hle

/-- The end of a block does not race if the current thread joined each other thread (and there are
as many clocks as threads). -/
theorem freeRaces_of_joined {m : Mem} {b n : Nat} (hcs : m.clocks.size = m.threads.size)
    (h : ∀ u < m.threads.size, u = m.current ∨
      ∃ r, m.threads[u]? = some r ∧ r.joiner = some m.current ∧ r.joined = true ∧ r.released = false) :
    m.freeRaces b n = false := by
  apply Bool.eq_false_iff.mpr
  intro hany
  obtain ⟨i, hi, he⟩ := Array.any_eq_true.mp hany
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at he
  obtain ⟨⟨⟨⟨-, htc⟩, -⟩, hcl⟩, hj⟩ := he
  by_cases hu : m.footprint[i].tid < m.threads.size
  · rcases h _ hu with h' | ⟨r, hr, hs, hjr, hrel⟩
    · exact htc h'
    · rw [hr] at hj; simp [hs, hjr, hrel] at hj
  · rw [getElem!_neg m.clocks m.footprint[i].tid (by rw [hcs]; exact hu)] at hcl
    rw [VClock.le_default] at hcl; cases hcl

/-- In a single thread, the end of a block does not race. -/
theorem freeRaces_of_singleThread {m : Mem} (h : m.SingleThread) (b n : Nat) :
    m.freeRaces b n = false := by
  apply Bool.eq_false_iff.mpr
  intro hany
  obtain ⟨i, hi, he⟩ := Array.any_eq_true.mp hany
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at he
  obtain ⟨⟨⟨⟨-, htc⟩, -⟩, -⟩, -⟩ := he
  exact htc (h.2 _ (Array.getElem_mem hi)).1

theorem singleThread_recordAt {m : Mem} (h : m.SingleThread) (block off len : Nat)
    (kind : AccessKind) : (m.recordAt block off len kind).SingleThread := by
  have hbump : (m.recordAt block off len kind).clocks[(m.recordAt block off len kind).current]! =
      VClock.bump (m.clocks[m.current]!) m.current := by
    show (m.clocks.set! m.current (VClock.bump (m.clocks[m.current]!) m.current))[m.current]! = _
    exact Array.getElem!_set!_self m.clocks m.current _ h.1
  refine ⟨?_, ?_⟩
  · show m.current < (m.clocks.set! m.current _).size
    rw [Array.size_set!]; exact h.1
  · intro e he
    unfold Mem.recordAt at he
    simp only [Array.mem_push] at he
    rcases he with he | rfl
    · have ⟨htid, hle⟩ := h.2 e he
      refine ⟨htid, ?_⟩
      rw [hbump]
      exact VClock.le_trans hle (VClock.le_bump m.clocks[m.current]! m.current)
    · refine ⟨rfl, ?_⟩
      rw [hbump]
      exact VClock.le_refl _

theorem singleThread_readAt {m : Mem} (h : m.SingleThread) (blk : Block) (block off len : Nat)
    (kind : AccessKind) : (m.readAt blk block off len kind).SingleThread :=
  Mem.readAt_cases (P := Mem.SingleThread) h (singleThread_recordAt h block off len kind)

/-! ### Forgetting the history of dead offsets (`Mem.forgetFrom`) -/

theorem FootprintEntry.forgetFrom_tid (b : BlockId) (S : Nat) (e : FootprintEntry) :
    (e.forgetFrom b S).tid = e.tid := by
  unfold FootprintEntry.forgetFrom; split <;> (try split) <;> rfl

theorem FootprintEntry.forgetFrom_block (b : BlockId) (S : Nat) (e : FootprintEntry) :
    (e.forgetFrom b S).block = e.block := by
  unfold FootprintEntry.forgetFrom; split <;> (try split) <;> rfl

/-- A clock that covers an entry covers it without its forgotten offsets. -/
theorem FootprintEntry.forgetFrom_le {b : BlockId} {S : Nat} {e : FootprintEntry} {c : VClock}
    (h : VClock.le e.clock c = true) : VClock.le (e.forgetFrom b S).clock c = true := by
  unfold FootprintEntry.forgetFrom
  split
  · exact VClock.le_default c
  · split <;> exact h

/-- **No history past `S`**: after `Mem.forgetFrom b S`, an entry of block `b` either has the empty
clock (it races with no access, and every clock covers it) or ends at or before `S`. -/
theorem Mem.forgetFrom_entry {m : Mem} {b : BlockId} {S : Nat} {e : FootprintEntry}
    (he : e ∈ (m.forgetFrom b S).footprint) (hb : e.block = b) :
    e.clock = #[] ∨ (e.off < S ∧ e.off + e.len ≤ S) := by
  obtain ⟨e₀, -, rfl⟩ := Array.mem_map.mp he
  rw [FootprintEntry.forgetFrom_block] at hb
  unfold FootprintEntry.forgetFrom
  by_cases h1 : e₀.block = b ∧ S ≤ e₀.off
  · rw [if_pos h1]; exact .inl rfl
  · rw [if_neg h1]
    simp only [hb, true_and, Nat.not_le] at h1
    by_cases h2 : e₀.block = b ∧ S < e₀.off + e₀.len
    · rw [if_pos h2]; exact .inr ⟨h1, by simp only; omega⟩
    · rw [if_neg h2]
      simp only [hb, true_and, Nat.not_lt] at h2
      exact .inr ⟨h1, h2⟩

theorem Mem.SingleThread.forgetFrom {m : Mem} (h : m.SingleThread) (b : BlockId) (S : Nat) :
    (m.forgetFrom b S).SingleThread := by
  refine ⟨h.1, fun e he => ?_⟩
  obtain ⟨e₀, he₀, rfl⟩ := Array.mem_map.mp he
  obtain ⟨ht, hle⟩ := h.2 e₀ he₀
  exact ⟨(FootprintEntry.forgetFrom_tid b S e₀).trans ht, FootprintEntry.forgetFrom_le hle⟩

/-- A read of `n` bytes, from any block: it records the access unless the block is a `const`
global (`recordAccessIn`). -/
theorem loadBytes_read {m : Mem} {p : Ptr} {n a : Nat} {b : BlockId} {blk : Block} {o : Nat}
    {kind : AccessKind} (h : m.access p n a = pure (b, blk, o))
    (hk : blk.kind = .constGlobal → kind.isWrite = false) (hnr : NoRace m b o n kind) :
    (loadBytes p n a kind).run m =
      pure (blk.bytes.extract o (o + n), m.readAt blk b o n kind) := by
  have hr := recordAccessIn_run (blk := blk) hk hnr
  unfold loadBytes
  simp only [h, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, pure, StateT.pure,
    StateT.run, liftM, monadLift, MonadLift.monadLift, StateT.lift, ExceptT.pure, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, Option.bind_some] at hr ⊢
  rw [hr]; rfl

theorem loadBytes_run {m : Mem} {p : Ptr} {n a : Nat} {b : BlockId} {blk : Block} {o : Nat}
    {kind : AccessKind} (h : m.access p n a = pure (b, blk, o)) (hK : blk.kind ≠ .constGlobal)
    (hnr : NoRace m b o n kind) :
    (loadBytes p n a kind).run m =
      pure (blk.bytes.extract o (o + n), m.recordAt b o n kind) := by
  rw [loadBytes_read h (fun e => absurd e hK) hnr, Mem.readAt_of_ne hK]

/-- **A read of a `const` global changes nothing** and needs no race-freedom. -/
theorem loadBytes_const {m : Mem} {p : Ptr} {n a : Nat} {b : BlockId} {blk : Block} {o : Nat}
    {kind : AccessKind} (h : m.access p n a = pure (b, blk, o)) (hK : blk.kind = .constGlobal)
    (hk : kind.isWrite = false := by decide) :
    (loadBytes p n a kind).run m = pure (blk.bytes.extract o (o + n), m) := by
  unfold loadBytes
  simp only [h, recordAccessIn_const hK hk, get, getThe, MonadStateOf.get, StateT.get, bind,
    StateT.bind, pure, StateT.pure, StateT.run, liftM, monadLift, MonadLift.monadLift,
    StateT.lift, ExceptT.pure, ExceptT.mk, ExceptT.bind, ExceptT.bindCont, Option.bind_some]

/-- Direct discarded access is equivalent for every state to the former full read and
unused result, including access errors, race errors, clock changes and read footprints. -/
theorem loadDiscardBytes_eq (n a : Nat) (p : Ptr) :
    loadDiscardBytes n a p = (do let _ ← loadBytes p n a; pure ()) := by
  simp only [loadDiscardBytes, loadBytes, bind_assoc, pure_bind]

/-- A discarded load validates and records the full raw read without extracting bytes (nothing
for a `const` global). -/
theorem loadDiscardBytes_read {m : Mem} {p : Ptr} {n a : Nat} {b : BlockId} {blk : Block}
    {o : Nat} (h : m.access p n a = pure (b, blk, o)) (hnr : NoRace m b o n .read) :
    (loadDiscardBytes n a p).run m = pure ((), m.readAt blk b o n .read) := by
  rw [loadDiscardBytes_eq]
  simp only [StateT.run_bind, loadBytes_read h (fun _ => rfl) hnr]
  simp [StateT.run, pure, StateT.pure, bind, ExceptT.pure, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont]

theorem loadDiscardBytes_run {m : Mem} {p : Ptr} {n a : Nat} {b : BlockId} {blk : Block} {o : Nat}
    (h : m.access p n a = pure (b, blk, o)) (hK : blk.kind ≠ .constGlobal)
    (hnr : NoRace m b o n .read) :
    (loadDiscardBytes n a p).run m = pure ((), m.recordAt b o n .read) := by
  rw [loadDiscardBytes_read h hnr, Mem.readAt_of_ne hK]

/-- The memory after writing `bs` at offset `o` of block `b` (`storeBytes`). -/
def Mem.write (m : Mem) (b : BlockId) (blk : Block) (o : Nat) (bs : Array Byte) : Mem :=
  { m with blocks := m.blocks.set! b { blk with bytes := writeBytes blk.bytes o bs } }

/-- `.write` only touches `blocks`, never `current`/`clocks`/`footprint`, so it preserves
`SingleThread`. -/
theorem singleThread_write {m : Mem} (h : m.SingleThread) (b : BlockId) (blk : Block) (o : Nat)
    (bs : Array Byte) : (m.write b blk o bs).SingleThread := h

/-- A write keeps every block's address, so every futex key (`Mem.wordKey`). -/
theorem Mem.wordKey_write {m : Mem} {b : BlockId} {blk : Block} {o : Nat} {bs : Array Byte}
    (hb : m.blocks[b]? = some blk) (b' : BlockId) (o' : Nat) (sh : Bool) :
    (m.write b blk o bs).wordKey b' o' sh = m.wordKey b' o' sh := by
  refine Mem.wordKey_of_addr ?_ o' sh
  simp only [Mem.write, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  split
  · subst b'; rw [hb]; simp [(Array.getElem?_eq_some_iff.mp hb).1]
  · rfl

/-! ### Block addresses stay

A block never moves: a write, a `free`, an unmap or an in-place resize changes only its bytes,
`live` flag or `kind`, and every `addr :=` of the model makes a new block (`Mem.afterAlloc`, a
mapping, a moving `mremap`). So every thread step (`FStepIn.addrs`) keeps the address of every
block that exists (`Mem.SameAddrs`), and everything computed from addresses (`addrIn`, a futex
key) stays across it. -/

/-- Every block of `m` exists in `m'` at the same address (`m'` may have more blocks). -/
def Mem.SameAddrs (m m' : Mem) : Prop :=
  ∀ (b : BlockId) (blk : Block), m.blocks[b]? = some blk →
    ∃ blk' : Block, m'.blocks[b]? = some blk' ∧ blk'.addr = blk.addr

theorem Mem.SameAddrs.refl (m : Mem) : m.SameAddrs m := fun _ blk hb => ⟨blk, hb, rfl⟩

theorem Mem.SameAddrs.trans {m m' m'' : Mem} (h : m.SameAddrs m') (h' : m'.SameAddrs m'') :
    m.SameAddrs m'' := fun b blk hb => by
  obtain ⟨blk₁, hb₁, e₁⟩ := h b blk hb
  obtain ⟨blk₂, hb₂, e₂⟩ := h' b blk₁ hb₁
  exact ⟨blk₂, hb₂, e₂.trans e₁⟩

theorem Mem.SameAddrs.of_blocks {m m' : Mem} (h : m'.blocks = m.blocks) : m.SameAddrs m' :=
  fun _ blk hb => ⟨blk, h ▸ hb, rfl⟩

/-- No block disappears. -/
theorem Mem.SameAddrs.size {m m' : Mem} (h : m.SameAddrs m') : m.blocks.size ≤ m'.blocks.size := by
  rcases Nat.eq_zero_or_pos m.blocks.size with h0 | hpos
  · omega
  · obtain ⟨_, hb', -⟩ := h _ _ (Array.getElem?_eq_getElem (Nat.sub_lt hpos Nat.one_pos))
    have := (Array.getElem?_eq_some_iff.mp hb').1
    omega

/-- A new block at the end. -/
theorem Mem.SameAddrs.of_push {m m' : Mem} {x : Block} (h : m'.blocks = m.blocks.push x) :
    m.SameAddrs m' := fun b blk hb => by
  refine ⟨blk, ?_, rfl⟩
  rw [h, Array.getElem?_push_lt (Array.getElem?_eq_some_iff.mp hb).1]
  exact (Array.getElem?_eq_getElem _).symm.trans hb

/-- Block `b` replaced by one at its address (a write, a `free`, an in-place resize). -/
theorem Mem.SameAddrs.of_set {m m' : Mem} {b : BlockId} {nb : Block}
    (h : m'.blocks = m.blocks.set! b nb) (ha : ∀ blk, m.blocks[b]? = some blk → nb.addr = blk.addr) :
    m.SameAddrs m' := fun b' blk hb => by
  rw [h, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  split
  · subst b'
    exact ⟨nb, by simp [(Array.getElem?_eq_some_iff.mp hb).1], ha blk hb⟩
  · exact ⟨blk, hb, rfl⟩

/-- A write keeps every block's address. -/
theorem Mem.sameAddrs_write {m : Mem} {b : BlockId} {blk : Block} {o : Nat} {bs : Array Byte}
    (hb : m.blocks[b]? = some blk) : m.SameAddrs (m.write b blk o bs) :=
  .of_set rfl fun _ h => by rw [hb] at h; cases h; rfl

/-- An address computed in `m` is the same in `m'`. -/
theorem Mem.SameAddrs.addrIn_eq {m m' : Mem} (h : m.SameAddrs m') {p : Ptr} {a : Int}
    (ha : addrIn m.blocks p = some a) : addrIn m'.blocks p = some a := by
  obtain ⟨_ | b, po⟩ := p
  · exact ha
  · simp only [addrIn, Option.map_eq_some_iff] at ha ⊢
    obtain ⟨blk, hb, rfl⟩ := ha
    obtain ⟨blk', hb', e⟩ := h b blk hb
    exact ⟨blk', hb', by rw [e]⟩

/-- A futex key read in `m` is the same in `m'` (it reads only the blocks' addresses). -/
theorem Mem.keyAt_of_addrs {m m' : Mem} (h : m.SameAddrs m') {p : Ptr} {sh : Bool}
    {k : FutexKey} (hk : m.keyAt p sh = some k) : m'.keyAt p sh = some k := by
  simp only [Mem.keyAt, Option.map_eq_some_iff] at hk ⊢
  obtain ⟨a, ha, rfl⟩ := hk
  exact ⟨a, h.addrIn_eq ha, rfl⟩

/-- The key of a word of a block of `m` is the same in `m'`. -/
theorem Mem.SameAddrs.wordKey {m m' : Mem} (h : m.SameAddrs m') {b : BlockId} {blk : Block}
    (hb : m.blocks[b]? = some blk) (o : Nat) (sh : Bool) : m'.wordKey b o sh = m.wordKey b o sh := by
  obtain ⟨blk', hb', e⟩ := h b blk hb
  exact Mem.wordKey_of_addr (by rw [hb, hb']; simp [e]) o sh

/-- `.access` only looks at `blocks` and `current`, never at `clocks`/`threads`/`footprint`, so a
race-free `recordAccess` (`Mem.recordAt`) never changes what a further access sees. -/
theorem access_recordAt {m : Mem} {block off len : Nat} {kind : AccessKind} {q : Ptr}
    {n' a' : Nat} : (m.recordAt block off len kind).access q n' a' = m.access q n' a' := rfl

theorem access_readAt {m : Mem} {blk : Block} {block off len : Nat} {kind : AccessKind} {q : Ptr}
    {n' a' : Nat} : (m.readAt blk block off len kind).access q n' a' = m.access q n' a' :=
  Mem.readAt_cases (P := fun x => x.access q n' a' = m.access q n' a') rfl access_recordAt

theorem storeBytes_run {m : Mem} {p : Ptr} {a : Nat} {bs : Array Byte} {b : BlockId}
    {blk : Block} {o : Nat} {kind : AccessKind} (h : m.access p bs.size a = pure (b, blk, o))
    (hK : blk.kind ≠ .constGlobal) (hnr : NoRace m b o bs.size kind) :
    (storeBytes p a bs kind).run m = pure ((), (m.recordAt b o bs.size kind).write b blk o bs) := by
  have hw : m.accessW p bs.size a = pure (b, blk, o) := by simp [Mem.accessW, h, hK]
  unfold storeBytes recordAccess NoRace at *
  simp only [hw, Mem.write, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind, set,
    StateT.set, MonadStateOf.set, pure, StateT.run, liftM, monadLift,
    MonadLift.monadLift, StateT.lift, ExceptT.pure, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    Option.bind_some, hnr, Mem.recordAt]

/-- After a write to block `b`, an access to `b` sees the new bytes, at the same offset. -/
theorem access_write_same {m : Mem} {p q : Ptr} {a n' a' : Nat} {bs : Array Byte} {b : BlockId}
    {blk : Block} {o o' : Nat} (hw : m.access p bs.size a = pure (b, blk, o))
    (hq : m.access q n' a' = pure (b, blk, o')) :
    (m.write b blk o bs).access q n' a' =
      pure (b, { blk with bytes := writeBytes blk.bytes o bs }, o') := by
  obtain ⟨hpb, hblk, hl, h0, hn, _, rfl⟩ := access_eq hw
  have hlo' := access_lo hq
  obtain ⟨hqb, -, -, h0', hn', ha', rfl⟩ := access_eq hq
  have hlt : b < m.blocks.size := by
    rcases Array.getElem?_eq_some_iff.mp hblk with ⟨h, _⟩; exact h
  refine access_of_live hqb ?_ ?_ ?_ ?_ ?_ hlo'
  · simp [Mem.write, hlt]
  · exact hl
  · exact h0'
  · rw [writeBytes_size _ _ _ (by omega)]; exact hn'
  · exact ha'

/-- A write to block `b` does not change an access to another block. -/
theorem access_write_other {m : Mem} {q : Ptr} {n' a' : Nat} {bs : Array Byte}
    {b c : BlockId} {blk blk' : Block} {o o' : Nat}
    (hq : m.access q n' a' = pure (c, blk', o')) (hbc : b ≠ c) :
    (m.write b blk o bs).access q n' a' = pure (c, blk', o') := by
  have hlo := access_lo hq
  obtain ⟨hqb, hblk', hl, h0, hn, ha, rfl⟩ := access_eq hq
  exact access_of_live hqb (by simp [Mem.write, Array.getElem?_setIfInBounds_ne hbc, hblk']) hl h0 hn ha
    hlo

/-- A write to block `b` does not change an access through a pointer into another block. -/
theorem access_write_ne {m : Mem} {q : Ptr} {n' a' : Nat} {bs : Array Byte} {b : BlockId}
    {blk : Block} {o : Nat} (hq : q.block ≠ some b) :
    (m.write b blk o bs).access q n' a' = m.access q n' a' := by
  unfold Mem.access
  cases hc : q.block with
  | none => rfl
  | some c =>
    have hbc : b ≠ c := fun h => hq (by rw [hc, h])
    have hb : (m.write b blk o bs).blocks[c]? = m.blocks[c]? := by
      simp [Mem.write, Array.getElem?_setIfInBounds_ne hbc]
    simp only [hb]; rfl

/-! ## Typed access -/

/-- An encoding that reads back what it writes. -/
class LawfulEnc (α : Type) [Enc α] : Prop where
  size_encode : ∀ v : α, (Enc.encode v).size = Enc.size α
  decode_encode : ∀ v : α, Enc.decode (Enc.encode v) = pure v

/-- **A type stored as an integer is lawful when the integer is.** The translator's `Enc` of an
enum or a packed struct (`Air2Lean/Emit.lean`) writes the bits `toBits v` (the tag, the backing
integer) with the integer's encoding `tagEnc` and reads them with it, then names the value through
the continuation `k` (an exhaustive enum's `ofInt?` of the tag, `.illegal` for a tag that names no
value; a non-exhaustive enum's bits; `Packed.ofBits?`). If the integer's encoding reads back and
each value's bits name that value, the type reads back. `fsym` instantiates it for every such type
(`ZigLean/Sep/Fsym/Auto.lean`, `bitsLawfulEnc?`). -/
theorem LawfulEnc.ofTag {α : Type} {n : Nat} (tagEnc : Enc (BitVec n)) (htag : @LawfulEnc _ tagEnc)
    [Enc α] (toBits : α → BitVec n) (k : BitVec n → Result α)
    (hsize : Enc.size α = tagEnc.size)
    (henc : ∀ v : α, Enc.encode v = tagEnc.encode (toBits v))
    (hdec : ∀ bs, (Enc.decode bs : Result α) = tagEnc.decode bs >>= k)
    (hk : ∀ v, k (toBits v) = pure v) : LawfulEnc α where
  size_encode v := by rw [henc, hsize]; exact @LawfulEnc.size_encode _ tagEnc htag _
  decode_encode v := by
    rw [hdec, henc, @LawfulEnc.decode_encode _ tagEnc htag]
    exact hk v

/-- A write keeps every block's kind, so it changes no race check. -/
theorem noRace_write {m : Mem} {b : BlockId} {blk : Block} {o : Nat} {bs : Array Byte}
    (hb : m.blocks[b]? = some blk) {block : BlockId} {off len : Nat} {kind : AccessKind} :
    NoRace (m.write b blk o bs) block off len kind ↔ NoRace m block off len kind := by
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have he : (m.write b blk o bs).isErrno block = m.isErrno block := by
    unfold Mem.isErrno Mem.write
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases h : b = block
    · subst h; cases blk; simp [hlt, hb]; split <;> simp_all
    · simp [h]
  unfold NoRace raceCheck
  rw [he]
  rfl

/-- A load from any block: it records the read unless the block is a `const` global. -/
theorem load_read {α : Type} [Enc α] {m : Mem} {p : Ptr} {a : Nat} {b : BlockId} {blk : Block}
    {o : Nat} {v : α} (h : m.access p (Enc.size α) a = pure (b, blk, o))
    (hv : Enc.decode (blk.bytes.extract o (o + Enc.size α)) = pure v)
    (hnr : NoRace m b o (Enc.size α) .read) :
    (load α a p).run m = pure (v, m.readAt blk b o (Enc.size α) .read) := by
  simp only [load, StateT.run_bind, loadBytes_read h (fun _ => rfl) hnr]
  unfold Mem.readAt; split <;>
  simp [decodeLoad_of_decode hv, pure, ExceptT.pure, ExceptT.mk, bind, ExceptT.bind,
    ExceptT.bindCont, StateT.run, liftM, monadLift, MonadLift.monadLift, StateT.lift, get, getThe,
    MonadStateOf.get, StateT.get]

theorem load_run {α : Type} [Enc α] {m : Mem} {p : Ptr} {a : Nat} {b : BlockId} {blk : Block}
    {o : Nat} {v : α} (h : m.access p (Enc.size α) a = pure (b, blk, o))
    (hv : Enc.decode (blk.bytes.extract o (o + Enc.size α)) = pure v)
    (hK : blk.kind ≠ .constGlobal) (hnr : NoRace m b o (Enc.size α) .read) :
    (load α a p).run m = pure (v, m.recordAt b o (Enc.size α) .read) := by
  rw [load_read h hv hnr, Mem.readAt_of_ne hK]

/-- **A load of a `const` global changes nothing** and needs no race-freedom. -/
theorem load_const {α : Type} [Enc α] {m : Mem} {p : Ptr} {a : Nat} {b : BlockId} {blk : Block}
    {o : Nat} {v : α} (h : m.access p (Enc.size α) a = pure (b, blk, o))
    (hv : Enc.decode (blk.bytes.extract o (o + Enc.size α)) = pure v)
    (hK : blk.kind = .constGlobal) : (load α a p).run m = pure (v, m) := by
  simp only [load, StateT.run_bind, loadBytes_const (kind := .read) h hK]
  simp [decodeLoad_of_decode hv, pure, ExceptT.pure, ExceptT.mk, bind, ExceptT.bind,
    ExceptT.bindCont, StateT.run, liftM, monadLift, MonadLift.monadLift, StateT.lift, get, getThe,
    MonadStateOf.get, StateT.get]

theorem store_run {α : Type} [Enc α] [LawfulEnc α] {m : Mem} {p : Ptr} {a : Nat} {b : BlockId}
    {blk : Block} {o : Nat} (v : α) (h : m.access p (Enc.size α) a = pure (b, blk, o))
    (hK : blk.kind ≠ .constGlobal) (hnr : NoRace m b o (Enc.size α) .write) :
    (store a p v).run m = pure ((), (m.recordAt b o (Enc.size α) .write).write b blk o (Enc.encode v)) := by
  rw [show Enc.size α = (Enc.encode v).size from (LawfulEnc.size_encode v).symm] at h hnr ⊢
  exact storeBytes_run h hK hnr

/-- A store to a `const` global throws `.illegal` (`Mem.accessW`). -/
theorem store_constGlobal {α : Type} [Enc α] [LawfulEnc α] {m : Mem} {p : Ptr} {a : Nat}
    {b : BlockId} {blk : Block} {o : Nat} (v : α) (h : m.access p (Enc.size α) a = pure (b, blk, o))
    (hK : blk.kind = .constGlobal) : (store a p v).run m = throw .illegal := by
  rw [show Enc.size α = (Enc.encode v).size from (LawfulEnc.size_encode v).symm] at h
  simp [store, storeBytes, Mem.accessW, h, hK, StateT.run, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, StateT.lift, pure,
    ExceptT.pure, ExceptT.mk, ExceptT.bind, ExceptT.bindCont, throw, throwThe,
    MonadExceptOf.throw]

/-- After `store_run`, an access to the same block sees the new bytes, at its own offset (which
may differ from the store's, e.g. two disjoint fields of one struct). Composes `access_recordAt`
(the `recordAt` layer is invisible to `.access`) with `access_write_same`, matching `store_run`'s
conclusion memory exactly. -/
theorem access_store_same {α : Type} [Enc α] [LawfulEnc α] {m : Mem} {p q : Ptr} {a n' a' : Nat}
    {b : BlockId} {blk : Block} {o o' : Nat} (v : α)
    (hp : m.access p (Enc.size α) a = pure (b, blk, o))
    (hq : m.access q n' a' = pure (b, blk, o')) :
    ((m.recordAt b o (Enc.size α) .write).write b blk o (Enc.encode v)).access q n' a' =
      pure (b, { blk with bytes := writeBytes blk.bytes o (Enc.encode v) }, o') := by
  have hp' := hp
  rw [show Enc.size α = (Enc.encode v).size from (LawfulEnc.size_encode v).symm] at hp'
  exact access_write_same (access_recordAt.trans hp') (access_recordAt.trans hq)

/-- After `store_run`, an access to another block is unaffected. -/
theorem access_store_other {α : Type} [Enc α] {m : Mem} {p q : Ptr} {a n' a' : Nat}
    {b c : BlockId} {blk blk' : Block} {o o' : Nat} (v : α)
    (_hp : m.access p (Enc.size α) a = pure (b, blk, o))
    (hq : m.access q n' a' = pure (c, blk', o')) (hbc : b ≠ c) :
    ((m.recordAt b o (Enc.size α) .write).write b blk o (Enc.encode v)).access q n' a' =
      pure (c, blk', o') :=
  access_write_other (access_recordAt.trans hq) hbc

/-- After a store at `p`, a load of the same type at `p` gives the stored value. `hnr`: the load,
on the memory after the store, does not race (a caller composing accesses in one thread discharges
it, `NoRace`; the store's own race-freedom, if any, is the caller's `store_run`). -/
theorem load_store_same {α : Type} [Enc α] [LawfulEnc α] {m : Mem} {p : Ptr} {a a' : Nat}
    {b : BlockId} {blk : Block} {o : Nat} (v : α)
    (h : m.access p (Enc.size α) a = pure (b, blk, o))
    (h' : m.access p (Enc.size α) a' = pure (b, blk, o)) (hK : blk.kind ≠ .constGlobal)
    (hnr : NoRace (m.write b blk o (Enc.encode v)) b o (Enc.size α) .read) :
    (load α a' p).run (m.write b blk o (Enc.encode v)) =
      pure (v, (m.write b blk o (Enc.encode v)).recordAt b o (Enc.size α) .read) := by
  have hw := h
  rw [← LawfulEnc.size_encode v] at hw
  have h0 := (access_eq h).2.2.2.1
  have hn := (access_eq h).2.2.2.2.1
  have ho := (access_eq h).2.2.2.2.2.2
  have hx := extract_writeBytes blk.bytes o (Enc.encode v) (by rw [LawfulEnc.size_encode v]; omega)
  rw [LawfulEnc.size_encode v] at hx
  exact load_run (access_write_same hw h') (by simp only [hx, LawfulEnc.decode_encode]) hK hnr

/-- A store at `p` does not change a load at `q` in another block, or at a range of the same
block that does not overlap. `hnr`: the load does not race (as in `load_store_same`). -/
theorem load_store_other {α β : Type} [Enc α] [LawfulEnc α] [Enc β] {m : Mem} {p q : Ptr}
    {a a' : Nat} {b c : BlockId} {blk blk' : Block} {o o' : Nat} (v : α) {w : β}
    (hp : m.access p (Enc.size α) a = pure (b, blk, o))
    (hq : m.access q (Enc.size β) a' = pure (c, blk', o'))
    (hd : b ≠ c ∨ o + Enc.size α ≤ o' ∨ o' + Enc.size β ≤ o)
    (hw : Enc.decode (blk'.bytes.extract o' (o' + Enc.size β)) = pure w)
    (hK : blk'.kind ≠ .constGlobal)
    (hnr : NoRace (m.write b blk o (Enc.encode v)) c o' (Enc.size β) .read) :
    (load β a' q).run (m.write b blk o (Enc.encode v)) =
      pure (w, (m.write b blk o (Enc.encode v)).recordAt c o' (Enc.size β) .read) := by
  by_cases hbc : b = c
  · subst hbc
    have hd' : o + Enc.size α ≤ o' ∨ o' + Enc.size β ≤ o := hd.resolve_left (· rfl)
    have hblk : blk' = blk := by
      have := (access_eq hp).2.1; have := (access_eq hq).2.1; simp_all
    subst hblk
    have hpw := hp
    rw [← LawfulEnc.size_encode v] at hpw
    apply load_run (access_write_same hpw hq) _ hK hnr
    have h0 := (access_eq hp).2.2.2.1
    have h0' := (access_eq hq).2.2.2.1
    have hn := (access_eq hp).2.2.2.2.1
    have hn' := (access_eq hq).2.2.2.2.1
    have ho := (access_eq hp).2.2.2.2.2.2
    have ho' := (access_eq hq).2.2.2.2.2.2
    rw [extract_writeBytes_disjoint _ _ _ _ _ (by rw [LawfulEnc.size_encode v]; omega) (by omega)
      (by rw [LawfulEnc.size_encode v]; omega)]
    exact hw
  · exact load_run (access_write_other hq hbc) hw hK hnr

/-! ## Pointer-level form -/

-- `Mem.writeAt`/`store_run'`/`load_writeAt_same`/`load_writeAt_other` (the "load unchanges
-- memory" idiom) were dropped with M22: a load now also records a footprint entry, so callers
-- (`Proofs/Pointers/Proofs.lean`) compose `load_run`/`store_run`/`load_store_same`/
-- `load_store_other` directly, threading each step's own `NoRace` hypothesis and output memory.

/-- Inverts a successful `recordAccessIn`: race-free unless the block is a `const` global (which
records nothing), and the memory after it is `Mem.readAt`. -/
theorem recordAccessIn_inv {m m' : Mem} {b : BlockId} {blk : Block} {o n : Nat}
    {kind : AccessKind} (h : (recordAccessIn b blk o n kind).run m = pure ((), m')) :
    (blk.kind ≠ .constGlobal → NoRace m b o n kind) ∧ m' = m.readAt blk b o n kind := by
  by_cases hK : blk.kind = .constGlobal
  · refine ⟨fun h' => absurd hK h', ?_⟩
    simp only [recordAccessIn, hK, ↓reduceIte] at h
    rw [Mem.readAt_const hK]
    split at h
    · cases h
    · cases h; rfl
  · rw [recordAccessIn_of_ne hK] at h
    rw [Mem.readAt_of_ne hK]
    simp only [recordAccess, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get,
      StateT.get, ExceptT.bind, ExceptT.mk, pure, ExceptT.pure, Option.bind_some, ExceptT.bindCont,
      set, MonadStateOf.set, throw, throwThe, MonadExceptOf.throw] at h
    generalize hr : raceCheck m (VClock.bump (m.clocks[m.current]!) m.current) b o n kind = r at h
    match r, hr, h with
    | some _, _, h => cases h
    | none, hr, h =>
      simp only [Option.bind_some] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨fun _ => hr, rfl⟩

/-- Inverts a successful `loadBytes`: the access succeeds, races with nothing, and only the read
is recorded (nothing for a `const` global). -/
theorem loadBytes_inv {m m' : Mem} {p : Ptr} {n a : Nat} {kind : AccessKind} {bs : Array Byte}
    (h : (loadBytes p n a kind).run m = pure (bs, m')) :
    ∃ b blk o, m.access p n a = pure (b, blk, o) ∧
      (blk.kind ≠ .constGlobal → NoRace m b o n kind) ∧ bs = blk.bytes.extract o (o + n) ∧
      m' = m.readAt blk b o n kind := by
  simp only [loadBytes, StateT.run, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, StateT.lift, ExceptT.bind,
    ExceptT.mk, pure, StateT.pure, ExceptT.pure, Option.bind_some, ExceptT.bindCont,
    Function.comp] at h
  generalize hacc : m.access p n a = r at h
  match r, hacc, h with
  | none, _, h => simp at h
  | some (.error _), _, h =>
    simp only [ExceptT.bindCont, Option.bind_some] at h; cases h
  | some (.ok (b, blk, o)), hacc, h =>
    simp only [ExceptT.bindCont, Option.bind_some] at h
    generalize hr : recordAccessIn b blk o n kind m = r at h
    match r, hr, h with
    | none, _, h => simp at h
    | some (.error _), _, h => cases h
    | some (.ok ((), m₁)), hr, h =>
      simp only [ExceptT.bindCont, Option.bind_some, pure, ExceptT.pure, ExceptT.mk] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hnr, rfl⟩ := recordAccessIn_inv hr
      exact ⟨b, blk, o, rfl, hnr, rfl, rfl⟩

/-- Inverts a successful `load`: the access succeeds, the decode gives `v`, and the resulting
memory is the input with the read recorded (`Mem.readAt`: nothing for a `const` global). -/
theorem load_inv {α : Type} [Enc α] {m m' : Mem} {p : Ptr} {a : Nat} {v : α}
    (h : (load α a p).run m = pure (v, m')) :
    ∃ b blk o, m.access p (Enc.size α) a = pure (b, blk, o) ∧
      decodeLoad m.blocks (blk.bytes.extract o (o + Enc.size α)) = pure v ∧
      m' = m.readAt blk b o (Enc.size α) .read := by
  simp only [load, StateT.run_bind] at h
  generalize hl : (loadBytes p (Enc.size α) a).run m = r at h
  match r, hl, h with
  | none, _, h => cases h
  | some (.error _), _, h => cases h
  | some (.ok (bs, m₁)), hl, h =>
    obtain ⟨b, blk, o, hacc, -, rfl, rfl⟩ := loadBytes_inv hl
    simp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, Option.bind_some, StateT.run,
      get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift,
      MonadLift.monadLift, StateT.lift, pure, ExceptT.pure, Mem.readAt_blocks] at h
    generalize hd2 : (decodeLoad m.blocks (blk.bytes.extract o (o + Enc.size α)) : Result α) = d
      at h
    match d, hd2, h with
    | none, _, h => simp at h
    | some (.error _), _, h => cases h
    | some (.ok w), hd2, h =>
      simp only [ExceptT.bindCont, Option.bind_some, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨b, blk, o, hacc, hd2, rfl⟩

/-- A load of the bytes of a value of a lawful encoding decodes the value. -/
@[simp] theorem decodeLoad_encode {α : Type} [Enc α] [LawfulEnc α] (blocks : Array Block) (v : α) :
    decodeLoad blocks (Enc.encode v) = pure v :=
  decodeLoad_of_decode (LawfulEnc.decode_encode v)

instance : LawfulEnc Bool where
  size_encode _ := rfl
  decode_encode v := by cases v <;> rfl

/-- `noreturn` has no values: the laws hold vacuously. -/
instance : LawfulEnc Empty where
  size_encode v := v.elim
  decode_encode v := v.elim

/-- `?noreturn`: its one value `null` reads back from no bytes. -/
instance : LawfulEnc (Option Empty) where
  size_encode _ := rfl
  decode_encode
    | none => rfl
    | some e => e.elim

instance : LawfulEnc (BitVec 32) where
  size_encode v := by simp [Enc.encode, Enc.size, padTo, intBytes, intSize, intAlign, alignUp]
  decode_encode v := by
    have hr : Array.range 4 = #[0, 1, 2, 3] := by decide
    simp [Enc.encode, Enc.decode, intSize, intAlign, alignUp, padTo, intBytes, intOfBytes, byteBits,
      hr, bind, pure, ExceptT.bind, ExceptT.pure, ExceptT.mk, ExceptT.bindCont]
    congr 2
    apply BitVec.eq_of_toNat_eq
    have := v.isLt
    simp only [Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega

instance : LawfulEnc (BitVec 64) where
  size_encode v := by simp [Enc.encode, Enc.size, padTo, intBytes, intSize, intAlign, alignUp]
  decode_encode v := by
    have hr : Array.range 8 = #[0, 1, 2, 3, 4, 5, 6, 7] := by decide
    simp [Enc.encode, Enc.decode, intSize, intAlign, alignUp, padTo, intBytes, intOfBytes, byteBits,
      hr, bind, pure, ExceptT.bind, ExceptT.pure, ExceptT.mk, ExceptT.bindCont]
    congr 2
    apply BitVec.eq_of_toNat_eq
    have := v.isLt
    simp only [Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega

instance : LawfulEnc (BitVec 8) where
  size_encode v := by simp [Enc.encode, Enc.size, padTo, intBytes, intSize, intAlign, alignUp]
  decode_encode v := by
    have hr : Array.range 1 = #[0] := by decide
    simp [Enc.encode, Enc.decode, intSize, intAlign, alignUp, padTo, intBytes, intOfBytes, byteBits,
      hr, bind, pure, ExceptT.bind, ExceptT.pure, ExceptT.mk, ExceptT.bindCont]
    congr 2
    apply BitVec.eq_of_toNat_eq
    have := v.isLt
    simp only [BitVec.toNat_ofNat]
    omega

instance : LawfulEnc (BitVec 16) where
  size_encode v := by simp [Enc.encode, Enc.size, padTo, intBytes, intSize, intAlign, alignUp]
  decode_encode v := by
    have hr : Array.range 2 = #[0, 1] := by decide
    simp [Enc.encode, Enc.decode, intSize, intAlign, alignUp, padTo, intBytes, intOfBytes, byteBits,
      hr, bind, pure, ExceptT.bind, ExceptT.pure, ExceptT.mk, ExceptT.bindCont]
    congr 2
    apply BitVec.eq_of_toNat_eq
    have := v.isLt
    simp only [Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega

instance : LawfulEnc (BitVec 2) where
  size_encode v := by simp [Enc.encode, Enc.size, padTo, intBytes, intSize, intAlign, alignUp]
  decode_encode v := by
    have hr : Array.range 1 = #[0] := by decide
    have hl : v.toNat % 256 < 4 := by have := v.isLt; simp at this; omega
    simp [Enc.encode, Enc.decode, intSize, intAlign, alignUp, padTo, intBytes, intOfBytes, byteBits,
      hr, hl, bind, pure, ExceptT.bind, ExceptT.pure, ExceptT.mk, ExceptT.bindCont]
    congr 2
    apply BitVec.eq_of_toNat_eq
    have := v.isLt
    simp only [BitVec.toNat_ofNat]
    omega

instance : LawfulEnc (BitVec 1) where
  size_encode v := by simp [Enc.encode, Enc.size, padTo, intBytes, intSize, intAlign, alignUp]
  decode_encode v := by
    have hr : Array.range 1 = #[0] := by decide
    have hl : v.toNat % 256 < 2 := by have := v.isLt; simp at this; omega
    simp [Enc.encode, Enc.decode, intSize, intAlign, alignUp, padTo, intBytes, intOfBytes, byteBits,
      hr, hl, bind, pure, ExceptT.bind, ExceptT.pure, ExceptT.mk, ExceptT.bindCont]
    congr 2
    apply BitVec.eq_of_toNat_eq
    have := v.isLt
    simp only [BitVec.toNat_ofNat]
    omega

/-- `?*T`: `null` is 8 zero bytes, and pointer bytes are never zero bytes. -/
instance : LawfulEnc (Option Ptr) where
  size_encode v := by cases v <;> simp [Enc.encode, Enc.size]
  decode_encode v := by
    have hr : Array.finRange 8 = #[0, 1, 2, 3, 4, 5, 6, 7] := by decide
    cases v with
    | none => simp [Enc.encode, Enc.decode, pure, ExceptT.pure, ExceptT.mk]
    | some p =>
      simp [Enc.encode, Enc.decode, hr, pure, ExceptT.pure, ExceptT.mk, Functor.map, ExceptT.map]
      intro h
      have := congrArg (·[0]?) h
      simp at this

instance : LawfulEnc Ptr where
  size_encode p := by simp [Enc.encode, Enc.size]
  decode_encode p := by
    have hr : Array.finRange 8 = #[0, 1, 2, 3, 4, 5, 6, 7] := by decide
    simp [Enc.encode, Enc.decode, hr, pure, ExceptT.pure, ExceptT.mk]

/-- A slice: its pointer's and its length's lawful encodings, one after the other (a field of
generated structs such as `std.heap.FixedBufferAllocator`). -/
instance : LawfulEnc Slice where
  size_encode s := by
    show (Enc.encode s.ptr ++ Enc.encode s.len).size = 16
    rw [Array.size_append, LawfulEnc.size_encode, LawfulEnc.size_encode]; rfl
  decode_encode s := by
    have hp : (Enc.encode s.ptr).size = 8 := LawfulEnc.size_encode _
    have hl : (Enc.encode s.len).size = 8 := LawfulEnc.size_encode _
    have e1 : (Enc.encode s.ptr ++ Enc.encode s.len).extract 0 8 = Enc.encode s.ptr := by
      rw [← hp]; simp
    have e2 : (Enc.encode s.ptr ++ Enc.encode s.len).extract 8 16 = Enc.encode s.len := by
      have e0 : (Enc.encode s.ptr).extract 8 16 = #[] := by apply Array.ext <;> simp [hp]
      rw [Array.extract_append, e0, Array.empty_append, hp, show 16 - 8 = 8 from rfl, ← hl]
      simp
    show (do pure ⟨← Enc.decode ((Enc.encode s.ptr ++ Enc.encode s.len).extract 0 8),
      ← Enc.decode ((Enc.encode s.ptr ++ Enc.encode s.len).extract 8 16)⟩ : Result Slice) = pure s
    rw [e1, e2, LawfulEnc.decode_encode, LawfulEnc.decode_encode]; rfl

/-! ## Finite error storage -/

@[simp] theorem errOfBytes_errBytes (e : Option ErrName) :
    errOfBytes (errBytes e) = pure e := by
  cases e <;> simp [errOfBytes, errBytes, pure, ExceptT.pure, ExceptT.mk]

theorem errorEnc_size_encode (d : ErrorDomain) (e : ErrName) :
    ((errorEnc d).encode e).size = 2 := by
  change (if d.names.contains e then errBytes (some e) else #[.undef, .undef]).size = 2
  split <;> rfl

/-- The string API is lawful only on the declared finite domain. -/
theorem errorEnc_roundtrip (d : ErrorDomain) (e : ErrName) (h : d.names.contains e = true) :
    (errorEnc d).decode ((errorEnc d).encode e) = pure e := by
  change (errOfBytes (if d.names.contains e then errBytes (some e) else #[.undef, .undef]) >>= fun code =>
    match code with
    | some name => if d.names.contains name then pure name else throw .unspecified
    | none => throw .unspecified) = pure e
  have hm : e ∈ d.names := Array.contains_iff_mem.mp h
  simp [h, hm, errOfBytes_errBytes, bind, pure, ExceptT.bind, ExceptT.pure,
    ExceptT.mk, ExceptT.bindCont]

theorem optionalErrorEnc_roundtrip (d : ErrorDomain) (e : Option ErrName)
    (h : ∀ x, e = some x → d.names.contains x = true) :
    (optionalErrorEnc d).decode ((optionalErrorEnc d).encode e) = pure e := by
  cases e with
  | none =>
    change (errOfBytes (errBytes none) >>= fun code =>
      match code with
      | none => pure none
      | some name => if d.names.contains name then pure (some name) else throw .unspecified) = pure none
    simp [errOfBytes_errBytes, bind, pure, ExceptT.bind, ExceptT.pure,
      ExceptT.mk, ExceptT.bindCont]
  | some x =>
    change (errOfBytes (if d.names.contains x then errBytes (some x) else #[.undef, .undef]) >>= fun code =>
      match code with
      | none => pure none
      | some name => if d.names.contains name then pure (some name) else throw .unspecified) = pure (some x)
    have hm : x ∈ d.names := Array.contains_iff_mem.mp (h x rfl)
    simp [h x rfl, hm, errOfBytes_errBytes, bind,
      pure, ExceptT.bind, ExceptT.pure, ExceptT.mk, ExceptT.bindCont]

instance (d : ErrorDomain) : LawfulEnc (FiniteError d) where
  size_encode _ := rfl
  decode_encode e := by
    have hm : e.val ∈ d.names := Array.contains_iff_mem.mp e.property
    simp [Enc.encode, Enc.decode, errOfBytes_errBytes, e.property, hm, bind, pure,
      ExceptT.bind, ExceptT.pure, ExceptT.mk, ExceptT.bindCont]

instance (d : ErrorDomain) : LawfulEnc (Option (FiniteError d)) where
  size_encode e := by cases e <;> rfl
  decode_encode e := by
    cases e with
    | none => simp [Enc.encode, Enc.decode, errOfBytes_errBytes, bind, pure,
        ExceptT.bind, ExceptT.pure, ExceptT.mk, ExceptT.bindCont]
    | some x =>
      have hm : x.val ∈ d.names := Array.contains_iff_mem.mp x.property
      simp [Enc.encode, Enc.decode, errOfBytes_errBytes, x.property, hm,
        bind, pure, ExceptT.bind, ExceptT.pure, ExceptT.mk, ExceptT.bindCont]

theorem finiteError_encode_injective (d : ErrorDomain) :
    Function.Injective (Enc.encode : FiniteError d → Array Byte) := by
  intro x y h
  have := congrArg (Enc.decode : Array Byte → Result (FiniteError d)) h
  simp only [LawfulEnc.decode_encode] at this
  exact Except.ok.inj (Option.some.inj this)

theorem optionalFiniteError_encode_injective (d : ErrorDomain) :
    Function.Injective (Enc.encode : Option (FiniteError d) → Array Byte) := by
  intro x y h
  have := congrArg (Enc.decode : Array Byte → Result (Option (FiniteError d))) h
  simp only [LawfulEnc.decode_encode] at this
  exact Except.ok.inj (Option.some.inj this)

@[simp] theorem errorEnc_reject_zero (d : ErrorDomain) :
    (errorEnc d).decode #[.int 0, .int 0] = throw .unspecified := by
  change (errOfBytes #[.int 0, .int 0] >>= fun code =>
    match code with
    | some name => if d.names.contains name then pure name else throw .unspecified
    | none => throw .unspecified) = throw .unspecified
  simp [errOfBytes, bind, pure, ExceptT.bind, ExceptT.pure, ExceptT.mk,
    ExceptT.bindCont, throw, throwThe, MonadExceptOf.throw]

theorem le_alignUp (n a : Nat) : n ≤ alignUp n a := by
  unfold alignUp
  split
  · omega
  · have h1 := Nat.div_add_mod (n + a - 1) a
    have h2 := Nat.mod_lt (n + a - 1) (by omega : a > 0)
    rw [Nat.mul_comm] at h1
    omega

/-! ## Block addresses (MM-1)

What holds for every placement (`Mem.place`): the address of a new block is a multiple of its
alignment (`Mem.newAddr_mod`) and not 0 (`Mem.newAddr_pos`, `Mem.allocAddr_pos`), and the fallback
`Mem.top` is past every block. The memory at program start (`Mem.ofGlobals σ gs`) holds global `k`
as block `k`, with its bytes, alignment and kind, at a nonzero aligned address, and nothing else
(`Mem.ofGlobals_block`, `Mem.ofGlobals_eq`). -/

theorem Mem.placed?_ok {m : Mem} {size align A : Nat} (h : m.placed? size align = some A) :
    0 < A ∧ A % align = 0 ∧ A + size ≤ m.place.addrLimit ∧ m.addrFree A size = true := by
  unfold Mem.placed? at h
  split at h
  · split at h
    · cases h
      have := ‹m.placeOk _ size align = true›
      simp only [Mem.placeOk, Mem.fitOk, Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2⟩
    · cases h
  · cases h

/-- A placed address is outside every stack reserve. -/
theorem Mem.placed?_reservesFree {m : Mem} {size align A : Nat} (h : m.placed? size align = some A) :
    m.reservesFree A size = true := by
  unfold Mem.placed? at h
  split at h
  · split at h
    · cases h
      have := ‹m.placeOk _ size align = true›
      simp only [Mem.placeOk, Bool.and_eq_true] at this
      exact this.2
    · cases h
  · cases h

private theorem foldl_max {β : Type} (f : β → Nat) (l : List β) (t : Nat) :
    t ≤ l.foldl (fun t x => Nat.max t (f x)) t ∧
      ∀ x ∈ l, f x ≤ l.foldl (fun t x => Nat.max t (f x)) t := by
  induction l generalizing t with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih (Nat.max t (f x))
    simp only [List.foldl_cons, List.mem_cons]
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun y hy => ?_⟩
    rcases hy with rfl | hy
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 y hy

/-- `Mem.top` is past the blocks' part of it. -/
private theorem Mem.blocksTop_le_top (m : Mem) :
    m.blocks.foldl (fun t blk => Nat.max t (blk.addr + blk.bytes.size + 1)) 4096 ≤ m.top := by
  unfold Mem.top
  rw [← Array.foldl_toList (xs := m.stacks)]
  exact (foldl_max StackState.reserveEnd m.stacks.toList _).1

/-- `Mem.top` is at least 4096. -/
theorem Mem.four_le_top (m : Mem) : 4096 ≤ m.top := by
  refine Nat.le_trans ?_ m.blocksTop_le_top
  rw [← Array.foldl_toList]
  exact (foldl_max (fun blk : Block => blk.addr + blk.bytes.size + 1) m.blocks.toList 4096).1

/-- The fallback address after `Mem.top` is not 0. -/
theorem Mem.alignUp_top_pos (m : Mem) (align : Nat) : 0 < alignUp m.top align :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) m.four_le_top) (le_alignUp m.top align)

/-- Every block, dead or live, ends below `Mem.top`. -/
theorem Mem.lt_top {m : Mem} {b : BlockId} {blk : Block} (h : m.blocks[b]? = some blk) :
    blk.addr + blk.bytes.size < m.top := by
  refine Nat.lt_of_lt_of_le ?_ m.blocksTop_le_top
  rw [← Array.foldl_toList]
  exact (foldl_max (fun blk : Block => blk.addr + blk.bytes.size + 1) m.blocks.toList 4096).2 blk
    (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h))

/-- Every stack reserve ends below `Mem.top`. -/
theorem Mem.reserveEnd_le_top {m : Mem} {t : Nat} {s : StackState} (h : m.stacks[t]? = some s) :
    s.reserveEnd ≤ m.top := by
  unfold Mem.top
  rw [← Array.foldl_toList (xs := m.stacks)]
  exact (foldl_max StackState.reserveEnd m.stacks.toList _).2 s
    (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h))

/-- A placed address always fits (`Mem.placeOk`), so `Mem.roomFor` only rejects a fallback. -/
theorem Mem.roomFor_iff {m : Mem} {size align : Nat} :
    m.roomFor size align = true ↔ m.newAddr size align + size ≤ m.place.addrLimit := by
  simp [Mem.roomFor]

/-- A block that `alloc` makes ends inside the address space, so below `2 ^ 63` (O-H). -/
theorem Mem.roomFor_le {m : Mem} {size align : Nat} (h : m.roomFor size align = true) :
    m.newAddr size align + size ≤ 2 ^ 63 :=
  Nat.le_trans (Mem.roomFor_iff.mp h) m.place.addrLimit_le

/-- The address of a new block depends only on the blocks and the placement. -/
@[simp] theorem Mem.newAddr_allocs (m : Mem) (k : Nat) :
    ({ m with allocs := k } : Mem).newAddr = m.newAddr := rfl

@[simp] theorem Mem.newAddr_recordAt (m : Mem) (b o n : Nat) (k : AccessKind) :
    (m.recordAt b o n k).newAddr = m.newAddr := rfl

@[simp] theorem Mem.roomFor_allocs (m : Mem) (k : Nat) :
    ({ m with allocs := k } : Mem).roomFor = m.roomFor := rfl

@[simp] theorem Mem.roomFor_recordAt (m : Mem) (b o n : Nat) (k : AccessKind) :
    (m.recordAt b o n k).roomFor = m.roomFor := rfl

theorem Mem.newAddr_mod (m : Mem) (size align : Nat) (ha : 0 < align) :
    m.newAddr size align % align = 0 := by
  unfold Mem.newAddr
  split
  · exact (Mem.placed?_ok ‹_›).2.1
  · simp only [alignUp, Nat.ne_of_gt ha, ↓reduceIte, Nat.mul_mod_left]

/-! ### The address of a block that `alloc` makes (`Mem.allocAddr`, MM-18)

Every block but a stack block of a thread with a budget gets `Mem.newAddr` and needs
`Mem.roomFor`; a stack block of a thread with a budget gets the placement's address or the LIFO
fallback, and `Mem.allocOk` checks that it is valid. Either way the address is aligned, clear of
every live block and inside the address space. -/

/-- A placed address for a block of any kind is valid apart from the reserves (`Mem.fitOk`). -/
theorem Mem.placedFor?_ok {m : Mem} {kind : BlockKind} {size align A : Nat}
    (h : m.placedFor? kind size align = some A) :
    0 < A ∧ A % align = 0 ∧ A + size ≤ m.place.addrLimit ∧ m.addrFree A size = true := by
  unfold Mem.placedFor? at h
  split at h
  · split at h
    · cases h
      have hf : m.fitOk A size align = true := by
        rcases Bool.or_eq_true_iff.mp ‹_› with h | h
        · unfold Mem.homeOk at h
          split at h
          · simp only [Bool.and_eq_true] at h; exact h.1.1
          · cases h
        · simp only [Mem.placeOk, Bool.and_eq_true] at h; exact h.1
      simp only [Mem.fitOk, Bool.and_eq_true, decide_eq_true_eq] at hf
      exact ⟨hf.1.1.1, hf.1.1.2, hf.1.2, hf.2⟩
    · cases h
  · cases h

/-- Every kind but `.stack`: the placement of `Mem.newAddr`. -/
theorem Mem.placedFor?_of_ne_stack {m : Mem} {kind : BlockKind} (hk : kind ≠ .stack)
    (size align : Nat) : m.placedFor? kind size align = m.placed? size align := by
  have : ∀ A, m.homeOk kind A size align = false := by
    intro A; cases kind <;> first | exact absurd rfl hk | rfl
  simp only [Mem.placedFor?, Mem.placed?, this, Bool.false_or]

theorem Mem.allocAddr_of_none {m : Mem} {kind : BlockKind} (h : m.stackBudget? kind = none)
    (size align : Nat) : m.allocAddr kind size align =
      (m.placedFor? kind size align).getD (alignUp m.top align) := by
  simp only [Mem.allocAddr, h]; split <;> simp_all

theorem Mem.allocOk_of_none {m : Mem} {kind : BlockKind} (h : m.stackBudget? kind = none)
    (size align : Nat) : m.allocOk kind size align =
      decide (m.allocAddr kind size align + size ≤ m.place.addrLimit) := by
  simp [Mem.allocOk, h]

/-! Every kind but `.stack`: today's room and address. -/
section
variable (m : Mem) (n a : Nat)
@[simp] theorem Mem.allocOk_heap : m.allocOk .heap n a = m.roomFor n a := rfl
@[simp] theorem Mem.allocOk_global : m.allocOk .global n a = m.roomFor n a := rfl
@[simp] theorem Mem.allocOk_constGlobal : m.allocOk .constGlobal n a = m.roomFor n a := rfl
@[simp] theorem Mem.allocOk_mapped (lo : Nat) : m.allocOk (.mapped lo) n a = m.roomFor n a := rfl
@[simp] theorem Mem.allocAddr_heap : m.allocAddr .heap n a = m.newAddr n a := rfl
@[simp] theorem Mem.allocAddr_global : m.allocAddr .global n a = m.newAddr n a := rfl
@[simp] theorem Mem.allocAddr_constGlobal : m.allocAddr .constGlobal n a = m.newAddr n a := rfl
@[simp] theorem Mem.allocAddr_mapped (lo : Nat) : m.allocAddr (.mapped lo) n a = m.newAddr n a := rfl
@[simp] theorem Mem.stacksAfterAlloc_heap : m.stacksAfterAlloc .heap n a = m.stacks := rfl
@[simp] theorem Mem.stacksAfterAlloc_global : m.stacksAfterAlloc .global n a = m.stacks := rfl
@[simp] theorem Mem.stacksAfterAlloc_constGlobal : m.stacksAfterAlloc .constGlobal n a = m.stacks := rfl
@[simp] theorem Mem.stacksAfterAlloc_mapped (lo : Nat) : m.stacksAfterAlloc (.mapped lo) n a = m.stacks := rfl
end

/-- With room the new block's address is valid: not 0 for a stack block of a thread with a
budget, a multiple of `align` there, inside the address space and clear of every live block. -/
theorem Mem.allocOk_fit {m : Mem} {kind : BlockKind} {size align : Nat}
    (h : m.allocOk kind size align = true) :
    m.allocAddr kind size align + size ≤ m.place.addrLimit ∧
      m.addrFree (m.allocAddr kind size align) size = true := by
  cases hb : m.stackBudget? kind with
  | none =>
    rw [Mem.allocOk_of_none hb, decide_eq_true_eq] at h
    refine ⟨h, ?_⟩
    rw [Mem.allocAddr_of_none hb]
    cases hp : m.placedFor? kind size align with
    | some A => exact (Mem.placedFor?_ok hp).2.2.2
    | none =>
      unfold Mem.addrFree
      rw [Array.all_eq_true]
      intro i hi
      have := Mem.lt_top (m := m) (b := i) (Array.getElem?_eq_getElem hi)
      have := le_alignUp m.top align
      simp [Block.clearOf]; omega
  | some S =>
    simp only [Mem.allocOk, hb, Mem.fitOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.2.1.2, h.2.2⟩

/-- A block that `alloc` makes ends inside the address space, so below `2 ^ 63` (O-H). -/
theorem Mem.allocOk_le {m : Mem} {kind : BlockKind} {size align : Nat}
    (h : m.allocOk kind size align = true) : m.allocAddr kind size align + size ≤ 2 ^ 63 :=
  Nat.le_trans (Mem.allocOk_fit h).1 m.place.addrLimit_le

theorem alignDown_mod {n a : Nat} : alignDown n a % a = 0 := by
  simp [alignDown, Nat.mul_mod_left]

theorem Mem.allocAddr_mod (m : Mem) (kind : BlockKind) (size align : Nat) (ha : 0 < align) :
    m.allocAddr kind size align % align = 0 := by
  cases hb : m.stackBudget? kind with
  | none =>
    rw [Mem.allocAddr_of_none hb]
    cases hp : m.placedFor? kind size align with
    | some A => exact (Mem.placedFor?_ok hp).2.1
    | none => simp only [Option.getD_none, alignUp, Nat.ne_of_gt ha, ↓reduceIte, Nat.mul_mod_left]
  | some S =>
    simp only [Mem.allocAddr, hb]
    cases hp : m.placedFor? kind size align with
    | some A => exact (Mem.placedFor?_ok hp).2.1
    | none =>
      have e : Nat.max align 1 = align := by simp [Nat.max_def]; omega
      simp only [Option.getD_none, Mem.stackFallback, e]
      exact alignDown_mod

/-- **A block that `alloc` makes is never at address 0**: the placement's address is valid
(`Mem.fitOk`), the fallback after `Mem.top` is at least 4096, and the LIFO fallback of a stack
block under a budget is valid when `Mem.allocOk` admits it. -/
theorem Mem.allocAddr_pos {m : Mem} {kind : BlockKind} {size align : Nat}
    (h : m.allocOk kind size align = true) : 0 < m.allocAddr kind size align := by
  cases hb : m.stackBudget? kind with
  | none =>
    rw [Mem.allocAddr_of_none hb]
    cases hp : m.placedFor? kind size align with
    | some A => exact (Mem.placedFor?_ok hp).1
    | none => exact m.alignUp_top_pos align
  | some S =>
    simp only [Mem.allocOk, hb, Mem.fitOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2.1.1.1

/-- The placement's address of a new global or mapping (`Mem.newAddr`) is not 0 either. -/
theorem Mem.newAddr_pos (m : Mem) (size align : Nat) : 0 < m.newAddr size align := by
  unfold Mem.newAddr
  split
  · exact (Mem.placed?_ok ‹_›).1
  · exact m.alignUp_top_pos align

@[simp] theorem Mem.allocAddr_allocs (m : Mem) (k : Nat) :
    ({ m with allocs := k } : Mem).allocAddr = m.allocAddr := rfl

@[simp] theorem Mem.allocAddr_recordAt (m : Mem) (b o n : Nat) (k : AccessKind) :
    (m.recordAt b o n k).allocAddr = m.allocAddr := rfl

@[simp] theorem Mem.allocOk_allocs (m : Mem) (k : Nat) :
    ({ m with allocs := k } : Mem).allocOk = m.allocOk := rfl

@[simp] theorem Mem.allocOk_recordAt (m : Mem) (b o n : Nat) (k : AccessKind) :
    (m.recordAt b o n k).allocOk = m.allocOk := rfl

/-! ### First fit (globals at program start)

The walk `Mem.fitFrom` moves past one overlapping live block per step and never comes back to it,
so `blocks.size + 1` steps reach a clear address. Its cost is bounded by the potential
`A + Σ c(b)` over the live blocks that still end above `A`. -/

/-- The blocks that still end above `A`, weighted by `w`. -/
def Mem.fitWeight (m : Mem) (w : Block → Nat) (A : Nat) : Nat :=
  (m.blocks.toList.map fun b =>
    if b.live = true ∧ 0 < b.bytes.size ∧ A < b.addr + b.bytes.size then w b else 0).sum

private theorem sum_map_le {l : List Block} {f g : Block → Nat} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h x (by simp); have := ih fun y hy => h y (by simp [hy]); omega

private theorem sum_map_drop {l : List Block} {f g : Block → Nat} {x₀ : Block} {c : Nat}
    (h : ∀ x ∈ l, f x ≤ g x) (hx : x₀ ∈ l) (h₀ : f x₀ + c ≤ g x₀) :
    (l.map f).sum + c ≤ (l.map g).sum := by
  induction l with
  | nil => cases hx
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · have := sum_map_le (l := l) fun y hy => h y (by simp [hy]); omega
    · have := h x (by simp); have := ih (fun y hy => h y (by simp [hy])) hx; omega

private theorem fitWeight_drop {m : Mem} {w : Block → Nat} {A A' : Nat} {b : Block}
    (hb : b ∈ m.blocks) (hA : A ≤ A') (hin : b.live = true ∧ 0 < b.bytes.size ∧ A < b.addr + b.bytes.size)
    (hout : b.addr + b.bytes.size ≤ A') : m.fitWeight w A' + w b ≤ m.fitWeight w A := by
  unfold Mem.fitWeight
  refine sum_map_drop (x₀ := b) (fun x _ => ?_) (Array.mem_toList_iff.mpr hb) ?_
  · by_cases h : x.live = true ∧ 0 < x.bytes.size ∧ A' < x.addr + x.bytes.size
    · rw [if_pos h, if_pos ⟨h.1, h.2.1, by omega⟩]; exact Nat.le_refl _
    · rw [if_neg h]; exact Nat.zero_le _
  · rw [if_neg (by omega), if_pos hin]; omega

private theorem fitWeight_le_length (m : Mem) (A : Nat) :
    m.fitWeight (fun _ => 1) A ≤ m.blocks.size := by
  simp only [Mem.fitWeight]
  rw [← Array.length_toList]
  generalize m.blocks.toList = l
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; split <;> omega

private theorem fitWeight_le_sum (m : Mem) (w : Block → Nat) (A : Nat) :
    m.fitWeight w A ≤ (m.blocks.toList.map w).sum :=
  sum_map_le fun x _ => by split <;> omega

theorem alignUp_le_add (n a : Nat) : alignUp n a ≤ n + a := by
  unfold alignUp
  split
  · omega
  · have := Nat.div_mul_le_self (n + a - 1) a; omega

theorem alignUp_mod' {n a : Nat} (ha : 0 < a) : alignUp n a % a = 0 := by
  simp [alignUp, Nat.ne_of_gt ha, Nat.mul_mod_left]

/-- The first-fit walk from an aligned `A` with more steps than the live blocks that end above
`A`: a clear, aligned address at or above `A`, within the potential. -/
theorem Mem.fitFrom_spec (m : Mem) (size align : Nat) : ∀ (fuel A : Nat),
    m.fitWeight (fun _ => 1) A < fuel → (0 < align → A % align = 0) →
    m.addrFree (m.fitFrom size align fuel A) size = true ∧
      (0 < align → m.fitFrom size align fuel A % align = 0) ∧ A ≤ m.fitFrom size align fuel A ∧
      m.fitFrom size align fuel A ≤ A + m.fitWeight (fun b => size + b.bytes.size + align) A
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, A, hf, hA => by
    unfold Mem.fitFrom
    split
    · rename_i hn
      refine ⟨?_, hA, Nat.le_refl _, Nat.le_add_right _ _⟩
      unfold Mem.addrFree
      rw [Array.all_eq_true']
      intro x hx
      simpa using (Array.find?_eq_none.mp hn) x hx
    · rename_i b hb
      have hmem := Array.mem_of_find?_eq_some hb
      have hp := Array.find?_some hb
      simp only [Block.clearOf, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true,
        beq_eq_false_iff_ne, decide_eq_false_iff_not, Nat.not_le] at hp
      obtain ⟨⟨⟨⟨hl', -⟩, hs0⟩, hlt1⟩, hlt2⟩ := hp
      generalize hA' : alignUp (b.addr + b.bytes.size) align = A'
      have h1 := le_alignUp (b.addr + b.bytes.size) align
      have h2 := alignUp_le_add (b.addr + b.bytes.size) align
      rw [hA'] at h1 h2
      have hin : b.live = true ∧ 0 < b.bytes.size ∧ A < b.addr + b.bytes.size :=
        ⟨by simpa using hl', by omega, hlt2⟩
      have d1 := fitWeight_drop (w := fun _ => 1) hmem (by omega) hin h1
      have d2 := fitWeight_drop (w := fun b => size + b.bytes.size + align) hmem (by omega) hin h1
      obtain ⟨hfree, hmod, hge, hle⟩ := Mem.fitFrom_spec m size align fuel A' (by omega)
        (fun ha => by rw [← hA']; exact alignUp_mod' ha)
      refine ⟨hfree, hmod, by omega, ?_⟩
      omega

/-- The first fit is a clear, aligned address from 4096 up, at most `4096 + align` plus one
`size + len + align` per live block. -/
theorem Mem.firstFit_spec (m : Mem) (size align : Nat) :
    m.addrFree (m.firstFit size align) size = true ∧
      (0 < align → m.firstFit size align % align = 0) ∧ 4096 ≤ m.firstFit size align ∧
      m.firstFit size align ≤
        4096 + align + (m.blocks.toList.map fun b => size + b.bytes.size + align).sum := by
  obtain ⟨h1, h2, h3, h4⟩ := m.fitFrom_spec size align (m.blocks.size + 1) (alignUp 4096 align)
    (Nat.lt_succ_of_le (fitWeight_le_length m _)) alignUp_mod'
  have := le_alignUp 4096 align
  have := alignUp_le_add 4096 align
  have := fitWeight_le_sum m (fun b => size + b.bytes.size + align) (alignUp 4096 align)
  exact ⟨h1, h2, by unfold Mem.firstFit; omega, by unfold Mem.firstFit; omega⟩

/-- The address of a read-only global that the placement chose, possibly on others (`Mem.sharedPlace?`). -/
theorem Mem.sharedPlace?_ok {m : Mem} {bs : Array Byte} {align : Nat} {k : BlockKind} {A : Nat}
    (h : m.sharedPlace? bs align k = some A) : k = .constGlobal ∧ 0 < A ∧ A % align = 0 ∧
      A + bs.size ≤ m.place.addrLimit ∧ m.blocks.all (·.admitsConst A bs) = true ∧
      m.reservesFree A bs.size = true := by
  cases k <;> simp only [Mem.sharedPlace?, reduceCtorEq] at h
  split at h
  · split at h
    · cases h
      have := ‹(_ && _) = true›
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨rfl, this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
    · cases h
  · cases h

/-- A block that admits a read-only global at `A` does not constrain the range, or is read-only itself. -/
theorem Block.clearOf_of_admitsConst {blk : Block} {A : Nat} {bs : Array Byte} (h : blk.admitsConst A bs = true) :
    blk.kind = .constGlobal ∨ blk.clearOf A bs.size = true := by
  simp only [Block.admitsConst, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.elim .inr fun h => .inl h.1

/-- **A global's address is clear of every live block**, but that two read-only globals may share addresses. -/
theorem Mem.globalPlace_clear (m : Mem) (bs : Array Byte) (align : Nat) (k : BlockKind) {b : Nat} {blk : Block}
    (hb : m.blocks[b]? = some blk) :
    (blk.kind = .constGlobal ∧ k = .constGlobal) ∨ blk.clearOf (m.globalPlace bs align k) bs.size = true := by
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
  unfold Mem.globalPlace; split
  · obtain ⟨hk, -, -, -, h, -⟩ := Mem.sharedPlace?_ok ‹_›
    exact (Block.clearOf_of_admitsConst (Array.all_eq_true.mp h b hi)).imp (⟨·, hk⟩) id
  right
  suffices h : m.addrFree (if m.roomFor bs.size align then m.newAddr bs.size align else m.firstFit bs.size align)
      bs.size = true from Array.all_eq_true.mp h b hi
  split
  · unfold Mem.newAddr; split
    · exact (Mem.placed?_ok ‹_›).2.2.2
    · unfold Mem.addrFree
      rw [Array.all_eq_true]
      intro i hi
      have := Mem.lt_top (m := m) (b := i) (Array.getElem?_eq_getElem hi)
      have := le_alignUp m.top align
      simp [Block.clearOf]; omega
  · exact (m.firstFit_spec bs.size align).1

theorem Mem.globalPlace_mod (m : Mem) (bs : Array Byte) (align : Nat) (k : BlockKind) (ha : 0 < align) :
    m.globalPlace bs align k % align = 0 := by
  unfold Mem.globalPlace; split
  · exact (Mem.sharedPlace?_ok ‹_›).2.2.1
  split
  · exact m.newAddr_mod bs.size align ha
  · exact (m.firstFit_spec bs.size align).2.1 ha

/-- A global is never at address 0 (`Mem.newAddr_pos`; the first fit starts at 4096). -/
theorem Mem.globalPlace_pos (m : Mem) (bs : Array Byte) (align : Nat) (k : BlockKind) :
    0 < m.globalPlace bs align k := by
  unfold Mem.globalPlace; split
  · exact (Mem.sharedPlace?_ok ‹_›).2.1
  split
  · exact m.newAddr_pos bs.size align
  · have := (m.firstFit_spec bs.size align).2.2.1; omega

theorem Mem.addGlobal_blocks (m : Mem) (bs : Array Byte) (a : Nat) (k : BlockKind) :
    (m.addGlobal bs a k).blocks =
      m.blocks.push { bytes := bs, align := a, kind := k, live := true, addr := m.globalPlace bs a k } :=
  rfl

private theorem foldl_addGlobal (gs : List (Array Byte × Nat × BlockKind)) (m : Mem) :
    let m' := gs.foldl (fun m (bs, a, k) => m.addGlobal bs a k) m
    m' = { m with blocks := m'.blocks } ∧ m'.blocks.size = m.blocks.size + gs.length ∧
      (∀ i < m.blocks.size, m'.blocks[i]? = m.blocks[i]?) ∧
      ∀ j (hj : j < gs.length), ∃ A, 0 < A ∧ (0 < gs[j].2.1 → A % gs[j].2.1 = 0) ∧
        m'.blocks[m.blocks.size + j]? =
          some { bytes := gs[j].1, align := gs[j].2.1, kind := gs[j].2.2, live := true, addr := A } := by
  induction gs generalizing m with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨bs, a, k⟩ := g
    obtain ⟨he, hs, hold, hnew⟩ := ih (m.addGlobal bs a k)
    simp only [List.foldl_cons] at he hs hold hnew ⊢
    have hsz : (m.addGlobal bs a k).blocks.size = m.blocks.size + 1 := by
      simp [Mem.addGlobal_blocks]
    refine ⟨?_, by rw [hs, hsz]; simp; omega, fun i hi => ?_, fun j hj => ?_⟩
    · rw [he]; rfl
    · rw [hold i (by omega)]; simp [Mem.addGlobal_blocks, Array.getElem?_push, Nat.ne_of_lt hi]
    · cases j with
      | zero =>
        refine ⟨m.globalPlace bs a k, m.globalPlace_pos bs a k,
          fun ha => m.globalPlace_mod bs a k ha, ?_⟩
        rw [Nat.add_zero, hold m.blocks.size (by omega)]
        simp [Mem.addGlobal_blocks]
      | succ j =>
        obtain ⟨A, hA0, hA, hb⟩ := hnew j (by simp at hj; omega)
        refine ⟨A, hA0, hA, ?_⟩
        rw [hsz, show m.blocks.size + 1 + j = m.blocks.size + (j + 1) by omega] at hb
        simpa using hb

/-- The memory at program start is its blocks under the placement `σ`, every other field the
default. -/
theorem Mem.ofGlobals_eq (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    Mem.ofGlobals σ gs = { blocks := (Mem.ofGlobals σ gs).blocks, place := σ } :=
  (foldl_addGlobal gs { place := σ }).1

/-! Every field of the memory at program start except `blocks` is the default. -/

@[simp] theorem Mem.ofGlobals_place (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    (Mem.ofGlobals σ gs).place = σ := by
  rw [Mem.ofGlobals_eq]

@[simp] theorem Mem.ofGlobals_allocs (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    (Mem.ofGlobals σ gs).allocs = 0 := by
  rw [Mem.ofGlobals_eq]

@[simp] theorem Mem.ofGlobals_failAt (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    (Mem.ofGlobals σ gs).failAt = none := by
  rw [Mem.ofGlobals_eq]

@[simp] theorem Mem.ofGlobals_allocPolicy (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    (Mem.ofGlobals σ gs).allocPolicy = {} := by
  rw [Mem.ofGlobals_eq]

@[simp] theorem Mem.ofGlobals_current (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    (Mem.ofGlobals σ gs).current = 0 := by
  rw [Mem.ofGlobals_eq]

@[simp] theorem Mem.ofGlobals_clocks (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    (Mem.ofGlobals σ gs).clocks = #[#[]] := by
  rw [Mem.ofGlobals_eq]

@[simp] theorem Mem.ofGlobals_threads (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    (Mem.ofGlobals σ gs).threads = #[{ spawner := 0, joined := true }] := by
  rw [Mem.ofGlobals_eq]

@[simp] theorem Mem.ofGlobals_footprint (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    (Mem.ofGlobals σ gs).footprint = #[] := by
  rw [Mem.ofGlobals_eq]

@[simp] theorem Mem.ofGlobals_atomics (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    (Mem.ofGlobals σ gs).atomics = #[] := by
  rw [Mem.ofGlobals_eq]

@[simp] theorem Mem.ofGlobals_seen (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    (Mem.ofGlobals σ gs).seen = #[] := by
  rw [Mem.ofGlobals_eq]

@[simp] theorem Mem.ofGlobals_nextMsg (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    (Mem.ofGlobals σ gs).nextMsg = 0 := by
  rw [Mem.ofGlobals_eq]

@[simp] theorem Mem.ofGlobals_waiters (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    (Mem.ofGlobals σ gs).waiters = #[] := by
  rw [Mem.ofGlobals_eq]

@[simp] theorem Mem.ofGlobals_woken (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    (Mem.ofGlobals σ gs).woken = #[] := by
  rw [Mem.ofGlobals_eq]

@[simp] theorem Mem.ofGlobals_groups (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    (Mem.ofGlobals σ gs).groups = #[] := by
  rw [Mem.ofGlobals_eq]

theorem Mem.ofGlobals_size (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    (Mem.ofGlobals σ gs).blocks.size = gs.length := by
  have := (foldl_addGlobal gs { place := σ }).2.1
  simpa [Mem.ofGlobals] using this

/-- At program start no thread has a stack budget, and no step has run. -/
theorem Mem.ofGlobals_stacks (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) :
    (Mem.ofGlobals σ gs).stacks = #[] ∧ (Mem.ofGlobals σ gs).ticks = 0 := by
  have h := (foldl_addGlobal gs { place := σ }).1
  exact ⟨by simpa [Mem.ofGlobals] using congrArg Mem.stacks h,
    by simpa [Mem.ofGlobals] using congrArg Mem.ticks h⟩

/-- Block `j` at program start is global `j`: its bytes, alignment and kind, live, at a nonzero
address that is a multiple of its alignment, under every placement. Nothing else is known about
the address. -/
theorem Mem.ofGlobals_block (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) (j : Nat)
    (hj : j < gs.length) :
    ∃ A, 0 < A ∧ (0 < gs[j].2.1 → A % gs[j].2.1 = 0) ∧ (Mem.ofGlobals σ gs).blocks[j]? =
      some { bytes := gs[j].1, align := gs[j].2.1, kind := gs[j].2.2, live := true, addr := A } := by
  have := (foldl_addGlobal gs { place := σ }).2.2.2 j hj
  simpa [Mem.ofGlobals] using this

/-- The address of global `j` at program start under the placement `σ` (0 if there is no global
`j`). A theorem that holds for every `σ` can use only `Mem.globalAddr_mod` about it. -/
def Mem.globalAddr (σ : Placement) (gs : List (Array Byte × Nat × BlockKind)) (j : Nat) : Nat :=
  ((Mem.ofGlobals σ gs).blocks[j]?.map (·.addr)).getD 0

/-- Block `j` at program start, in a form for `simp`: global `j` at `Mem.globalAddr σ gs j`. -/
theorem Mem.ofGlobals_getElem? (σ : Placement) (gs : List (Array Byte × Nat × BlockKind))
    (j : Nat) : (Mem.ofGlobals σ gs).blocks[j]? = gs[j]?.map fun g =>
      { bytes := g.1, align := g.2.1, kind := g.2.2, live := true, addr := Mem.globalAddr σ gs j } := by
  by_cases hj : j < gs.length
  · obtain ⟨A, -, -, h⟩ := Mem.ofGlobals_block σ gs j hj
    simp [Mem.globalAddr, h, List.getElem?_eq_getElem hj]
  · have : (Mem.ofGlobals σ gs).blocks.size ≤ j := by rw [Mem.ofGlobals_size]; omega
    simp [Array.getElem?_eq_none this, List.getElem?_eq_none (Nat.le_of_not_lt hj)]

/-- External storage at program start (L12): after the program's globals `gs`, block
`gs.length + i` is the external block `ext[i]`, live, with its bytes and alignment, read-only
unless it is writable. -/
theorem Mem.ofGlobals_extern (σ : Placement) (gs : List (Array Byte × Nat × BlockKind))
    (ext : List ExternBlock) (i : Nat) :
    (Mem.ofGlobals σ (gs ++ ext.map ExternBlock.global)).blocks[gs.length + i]? = ext[i]?.map fun b =>
      { bytes := b.bytes, align := b.align, kind := if b.writable then .global else .constGlobal,
        live := true, addr := Mem.globalAddr σ (gs ++ ext.map ExternBlock.global) (gs.length + i) } := by
  rw [Mem.ofGlobals_getElem?, List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left, List.getElem?_map, Option.map_map]
  rfl

/-- A block at program start is aligned: its address is a multiple of its alignment, under every
placement. -/
theorem Mem.ofGlobals_addr_mod {σ : Placement} {gs : List (Array Byte × Nat × BlockKind)} {j : Nat}
    {blk : Block} (h : (Mem.ofGlobals σ gs).blocks[j]? = some blk) (ha : 0 < blk.align) :
    blk.addr % blk.align = 0 := by
  by_cases hj : j < gs.length
  · obtain ⟨A, -, hA, h'⟩ := Mem.ofGlobals_block σ gs j hj
    rw [h'] at h; cases h; exact hA ha
  · have : (Mem.ofGlobals σ gs).blocks.size ≤ j := by rw [Mem.ofGlobals_size]; omega
    rw [Array.getElem?_eq_none this] at h; cases h

/-! ## Error unions -/

/-- The error code and the payload of `E!T` do not overlap, and both are inside it. -/
theorem errUnion_bounds (s a : Nat) :
    (errUnionOffsets s a).1 + 2 ≤ errUnionSize s a ∧
      (errUnionOffsets s a).2 + s ≤ errUnionSize s a ∧
      ((errUnionOffsets s a).1 + 2 ≤ (errUnionOffsets s a).2 ∨
        (errUnionOffsets s a).2 + s ≤ (errUnionOffsets s a).1) := by
  have hd : (errUnionOffsets s a).1 + 2 ≤ (errUnionOffsets s a).2 ∨
      (errUnionOffsets s a).2 + s ≤ (errUnionOffsets s a).1 := by
    unfold errUnionOffsets
    split
    · right; simp_all
    · split
      · right; simpa using le_alignUp s 2
      · left; simpa using le_alignUp 2 a
  have hsz : errUnionSize s a =
      alignUp (Max.max ((errUnionOffsets s a).1 + 2) ((errUnionOffsets s a).2 + s)) (Nat.max a 2) := by
    unfold errUnionSize
    generalize errUnionOffsets s a = r
    obtain ⟨eo, po⟩ := r
    rfl
  rw [hsz]
  have hS := le_alignUp (Max.max ((errUnionOffsets s a).1 + 2) ((errUnionOffsets s a).2 + s))
    (Nat.max a 2)
  have := Nat.le_max_left ((errUnionOffsets s a).1 + 2) ((errUnionOffsets s a).2 + s)
  have := Nat.le_max_right ((errUnionOffsets s a).1 + 2) ((errUnionOffsets s a).2 + s)
  exact ⟨by omega, by omega, hd⟩

/-- `E!T` in memory: an error union reads back as itself. -/
instance {α : Type} [Enc α] [LawfulEnc α] : LawfulEnc (Except ErrName α) where
  size_encode v := by
    obtain ⟨h1, h2, -⟩ := errUnion_bounds (Enc.size α) (Enc.align α)
    have hx : ∀ x : α, (Enc.encode x).size = Enc.size α := LawfulEnc.size_encode
    simp only [Enc.encode, Enc.size]
    generalize errUnionSize (Enc.size α) (Enc.align α) = S at h1 h2 ⊢
    generalize errUnionOffsets (Enc.size α) (Enc.align α) = r at h1 h2 ⊢
    obtain ⟨eo, po⟩ := r
    have he : ∀ e, (errBytes e).size = 2 := by intro e; cases e <;> rfl
    cases v with
    | error e => simp only; rw [writeBytes_size _ _ _ (by simp [he]; omega)]; simp
    | ok x =>
      simp only
      rw [writeBytes_size _ _ _ (by rw [writeBytes_size _ _ _ (by simp [he]; omega), hx]; simp; omega),
        writeBytes_size _ _ _ (by simp [he]; omega)]
      simp
  decode_encode v := by
    obtain ⟨h1, h2, hd⟩ := errUnion_bounds (Enc.size α) (Enc.align α)
    have hxs : ∀ x : α, (Enc.encode x).size = Enc.size α := LawfulEnc.size_encode
    simp only [Enc.encode, Enc.decode]
    generalize errUnionSize (Enc.size α) (Enc.align α) = S at h1 h2 ⊢
    generalize errUnionOffsets (Enc.size α) (Enc.align α) = r at h1 h2 hd ⊢
    obtain ⟨eo, po⟩ := r
    simp only at h1 h2 hd ⊢
    have he : ∀ e, (errBytes e).size = 2 := by intro e; cases e <;> rfl
    cases v with
    | error e =>
      have hx := extract_writeBytes (Array.replicate S .undef) eo (errBytes (some e))
        (by simp [he]; omega)
      rw [he] at hx
      simp only [hx]
      simp [errOfBytes, errBytes, bind, pure, ExceptT.bind, ExceptT.pure, ExceptT.mk,
        ExceptT.bindCont]
    | ok x =>
      have ha1 : (writeBytes (Array.replicate S Byte.undef) eo (errBytes none)).size = S := by
        rw [writeBytes_size _ _ _ (by simp [he]; omega)]; simp
      have hw := extract_writeBytes (writeBytes (Array.replicate S Byte.undef) eo (errBytes none))
        po (Enc.encode x) (by rw [ha1, hxs]; omega)
      rw [hxs] at hw
      have hc := extract_writeBytes_disjoint
        (writeBytes (Array.replicate S Byte.undef) eo (errBytes none)) po (Enc.encode x) eo 2
        (by rw [ha1, hxs]; omega) (by omega) (by rw [hxs]; omega)
      have hc' := extract_writeBytes (Array.replicate S Byte.undef) eo (errBytes none)
        (by simp [he]; omega)
      rw [he] at hc'
      simp only [hw, hc, hc', LawfulEnc.decode_encode x]
      simp [errOfBytes, errBytes, bind, pure, ExceptT.bind, ExceptT.pure, ExceptT.mk,
        ExceptT.bindCont, Functor.map, ExceptT.map]

/-- The bytes of an error union that holds a payload: the error code is 0, and the payload
bytes decode to the payload. -/
theorem errUnion_decode_ok {α : Type} [Enc α] {bs : Array Byte} {x : α}
    (h : (Enc.decode bs : Result (Except ErrName α)) = pure (.ok x)) :
    errOfBytes (bs.extract (errUnionOffsets (Enc.size α) (Enc.align α)).1
        ((errUnionOffsets (Enc.size α) (Enc.align α)).1 + 2)) = pure none ∧
      (Enc.decode (bs.extract (errUnionOffsets (Enc.size α) (Enc.align α)).2
        ((errUnionOffsets (Enc.size α) (Enc.align α)).2 + Enc.size α)) : Result α) = pure x := by
  simp only [Enc.decode] at h
  generalize errUnionOffsets (Enc.size α) (Enc.align α) = r at h ⊢
  obtain ⟨eo, po⟩ := r
  simp only at h ⊢
  generalize errOfBytes (bs.extract eo (eo + 2)) = re at h ⊢
  generalize (Enc.decode (bs.extract po (po + Enc.size α)) : Result α) = rd at h ⊢
  match re, rd, h with
  | some (.ok none), some (.ok y), h =>
    simp [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure, Functor.map,
      ExceptT.map] at h
    cases h; exact ⟨rfl, rfl⟩
  | some (.ok none), some (.error _), h =>
    simp [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure, Functor.map,
      ExceptT.map] at h <;> cases h
  | some (.ok none), none, h =>
    simp [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure, Functor.map,
      ExceptT.map] at h <;> cases h
  | some (.ok (some _)), _, h =>
    simp [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure] at h <;> cases h
  | some (.error _), _, h =>
    simp [bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, ExceptT.pure] at h <;> cases h
  | none, _, h =>
    simp [bind, ExceptT.bind, ExceptT.mk, pure, ExceptT.pure] at h <;> cases h

/-- A payload write to an error union that holds a payload: it then holds the new payload. -/
theorem errUnion_decode_setPayload {α : Type} [Enc α] [LawfulEnc α] {bs : Array Byte} (y : α)
    (hs : bs.size = errUnionSize (Enc.size α) (Enc.align α))
    (h : errOfBytes (bs.extract (errUnionOffsets (Enc.size α) (Enc.align α)).1
        ((errUnionOffsets (Enc.size α) (Enc.align α)).1 + 2)) = pure none) :
    (Enc.decode (writeBytes bs (errUnionOffsets (Enc.size α) (Enc.align α)).2 (Enc.encode y)) :
      Result (Except ErrName α)) = pure (.ok y) := by
  obtain ⟨h1, h2, hd⟩ := errUnion_bounds (Enc.size α) (Enc.align α)
  have hy := LawfulEnc.size_encode y
  simp only [Enc.decode]
  generalize errUnionSize (Enc.size α) (Enc.align α) = S at hs h1 h2
  generalize errUnionOffsets (Enc.size α) (Enc.align α) = r at h h1 h2 hd ⊢
  obtain ⟨eo, po⟩ := r
  simp only at h h1 h2 hd ⊢
  have hw := extract_writeBytes bs po (Enc.encode y) (by omega)
  rw [hy] at hw
  rw [extract_writeBytes_disjoint _ _ _ _ _ (by omega) (by omega) (by omega), h, hw,
    LawfulEnc.decode_encode y]
  rfl

/-! ## `extern` unions (`ZigLean/Union.lean`) -/

/-- The first `k` bytes of `Raw.ofArray n bs` are the first `k` bytes of `bs`, if `bs` has them. -/
theorem Raw.extract_ofArray {n k : Nat} {bs : Array Byte} (hk : k ≤ n) (hb : k ≤ bs.size) :
    (Raw.ofArray n bs).toArray.extract 0 k = bs.extract 0 k := by
  apply Array.ext
  · simp; omega
  · intro i h1 h2
    simp only [Array.size_extract, Vector.size_toArray] at h1
    simp only [Array.getElem_extract, Raw.ofArray, Vector.toArray_ofFn, Array.getElem_ofFn,
      Nat.zero_add, Array.getD, dite_eq_left (show i < bs.size by omega)]
    rfl

/-- An `extern` union: a read of the field that `union_init` wrote gives its value. -/
theorem Raw.get_init {α : Type} [Enc α] [LawfulEnc α] (n : Nat) (v : α) (h : Enc.size α ≤ n) :
    Raw.get α (Raw.init n v) = pure v := by
  have hs := LawfulEnc.size_encode v
  simp only [Raw.get, Raw.init]
  rw [Raw.extract_ofArray h (by omega), ← hs, Array.extract_size]
  exact LawfulEnc.decode_encode v

/-- An `extern` union: a read of the field that a field write wrote gives its value. -/
theorem Raw.get_set {α : Type} [Enc α] [LawfulEnc α] {n : Nat} (u : Vector Byte n) (v : α)
    (h : Enc.size α ≤ n) : Raw.get α (Raw.set u v) = pure v := by
  have hs := LawfulEnc.size_encode v
  have hw : (writeBytes u.toArray 0 (Enc.encode v)).extract 0 (0 + (Enc.encode v).size) = Enc.encode v :=
    extract_writeBytes _ 0 _ (by simp; omega)
  simp only [Raw.get, Raw.set]
  rw [Raw.extract_ofArray h (by rw [writeBytes_size _ _ _ (by simp; omega)]; simp; omega), ← hs]
  simp only [Nat.zero_add] at hw
  rw [hw]
  exact LawfulEnc.decode_encode v

/-! ## Loops in a memory function

`Zig.loop` over `MM` (locals over `MemM`): the same rules as `loop_run`/`loop_spec`
(`ZigLean/Loop.lean`), with the memory as a second state. -/

/-- One unfolding of a loop over `MM`. -/
theorem loop_run_mm {σ ε : Type} (body : MM σ ε) (again : ε → Bool) (s : σ) (m : Mem) :
    ((loop body again).run s).run m =
      (do let ((e, s'), m') ← (body.run s).run m
          if again e then ((loop body again).run s').run m' else pure ((e, s'), m')) := by
  conv => lhs; rw [loop]
  simp only [StateT.run, bind, StateT.bind]
  congr 1
  funext p
  rcases p with ⟨⟨e, s'⟩, m'⟩
  cases again e <;> rfl

/-- `loop_spec` over `MM`: an invariant on the locals and the memory, a measure that each
repeating iteration makes smaller, and a post-condition on the exit that ends the loop. -/
theorem loop_spec_mm {σ ε : Type} (body : MM σ ε) (again : ε → Bool)
    (inv : σ → Mem → Prop) (meas : σ → Mem → Nat) (post : ε → σ → Mem → Prop)
    (step : ∀ s m, inv s m → ∃ e s' m', (body.run s).run m = pure ((e, s'), m') ∧
      (if again e then inv s' m' ∧ meas s' m' < meas s m else post e s' m')) :
    ∀ s m, inv s m → ∃ e s' m', ((loop body again).run s).run m = pure ((e, s'), m') ∧
      post e s' m' := by
  intro s m
  induction h : meas s m using Nat.strongRecOn generalizing s m with
  | _ n ih =>
    intro hs
    obtain ⟨e, s', m', hrun, hnext⟩ := step s m hs
    rw [loop_run_mm, hrun]
    cases ha : again e
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hnext
      exact ⟨e, s', m', by simp [ha], hnext⟩
    · simp only [ha, ↓reduceIte] at hnext
      obtain ⟨hinv, hlt⟩ := hnext
      obtain ⟨e', s'', m'', hr, hpost⟩ := ih (meas s' m') (h ▸ hlt) s' m' rfl hinv
      exact ⟨e', s'', m'', by simp [ha, hr], hpost⟩

/-- Two atomic accesses never race: the scheduler orders them. -/
theorem racePair_atomic {a b : AccessKind} (ha : a.isAtomic = true) (hb : b.isAtomic = true) :
    racePair a b = none := by
  simp [racePair, ha, hb]

theorem size_encode_u32 (v : BitVec 32) : (Enc.encode v).size = 4 := LawfulEnc.size_encode v

theorem size_encode_ptr (p : Ptr) : (Enc.encode p).size = 8 := LawfulEnc.size_encode p

/-- `@memcpy` with equal counts between different blocks, or of no bytes, is `@memmove`: its
illegal-behaviour checks pass. -/
theorem memcpy_eq_memmove {size da sa : Nat} {dst src : Ptr} {n m : BitVec 64} (hm : n = m)
    (h : dst.block ≠ src.block ∨ n.toNat * size = 0) :
    memcpy size da sa dst src n m = memmove size da sa dst src n := by
  subst hm
  unfold memcpy Ptr.overlaps
  rcases h with h | h <;> simp [h]

/-- An index below the length passes the bounds check of `slice_elem_val`, `slice_elem_ptr`,
`ptr_elem_val` and `ptr_elem_ptr`. -/
theorem checkIndex_of_lt {n : Nat} {len i : BitVec n} (h : i.toNat < len.toNat) :
    checkIndex len i = pure () := by
  simp [checkIndex, h]

theorem checkIndex_bind_of_lt {α : Type} {n : Nat} {len i : BitVec n} (h : i.toNat < len.toNat)
    (x : MemM α) : (checkIndex len i >>= fun _ => x) = x := by
  simp [checkIndex_of_lt h]

end Zig
