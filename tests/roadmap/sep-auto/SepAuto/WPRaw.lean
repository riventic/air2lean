import ZigLean.Sep.Fsym.AutoWP

/-!
# Raw memory steps of a `WP` walk: the caller's lemmas and the library's facts

A step over memory that a protocol's invariant describes directly (`WP.liftMem_native`), for every
protocol: side goals by the caller's lemmas that conclude an equation or an `∃`, run lemmas matched
up to the walk's normal form, the value of a field pointer, the memory after an allocation by its
name, and the atomic stores of every width, order and value type (engine ledger wp-eq-chain,
wp-raw-walk-facts). Each has cases that must stay open.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

namespace SepAuto.WPRaw

/-- An invariant whose word the walk does not read by itself (its witness `k` is a number below 1,
the walk's facts name the block `k + 2`). -/
def WordInv (m : Mem) : Prop :=
  ∃ k : Nat, k < 1 ∧ curBytes m (k + 2) 0 4 = Enc.encode (7 : BitVec 32)

/-- The word of the invariant: a lemma that concludes an equation. -/
theorem word_bytes {m : Mem} (h : WordInv m) : curBytes m 2 0 4 = Enc.encode (7 : BitVec 32) := by
  obtain ⟨k, hk, h⟩ := h
  obtain rfl : k = 0 := by omega
  exact h

/-- The word's bytes decode: a lemma that concludes an `∃`. -/
theorem word_decodes {m : Mem} (h : WordInv m) :
    ∃ w, (intOfBytes 32 (curBytes m 2 0 4)).run = some (.ok w) :=
  ⟨7, by rw [word_bytes h]; exact intOfBytes_rmw 7⟩

/-- A change of the running thread keeps the invariant. -/
theorem word_turn {m : Mem} {u : ThreadId} (h : WordInv m) : WordInv { m with current := u } := h

/-- **An equation from the invariant in a side goal** (`isChainEq`, ledger wp-eq-chain): the
premise of `load_native_of_decode` at `{ m with current := t }` by `word_bytes`, whose premise is
the invariant there (`word_turn`). -/
theorem eq_chain {Tgt γ : Type} (P : Proto Tgt γ) (hs : P.strict = false) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (hi : WordInv m) :
    P.WP t (ConcM.liftMem (load (BitVec 32) 4 ⟨some 2, 0⟩))
      (fun _ _ m' _ => m'.current = t) G { m with current := t } n := by
  fsym [@Decodes.of_curBytes, Auto.enc_size_bv32, word_bytes, word_turn]

/-- The same for a premise with an unknown value, `curBytes … = Enc.encode ?v`: the futex wait's
error outcome (`futexWait_native_of_curBytes`). -/
theorem eq_chain_unknown {Tgt γ : Type} (P : Proto Tgt γ) (hs : P.strict = false) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (v : BitVec 32) (hi : WordInv m)
    (hr : ∀ m₁ b m', ((Thread.futexWait ⟨some 2, 0⟩ v false).run m₁).run = some (.ok (b, m')) →
      m'.threads = m₁.threads) :
    P.WP t (ConcM.liftMem (Thread.futexWait ⟨some 2, 0⟩ v false))
      (fun _ _ _ _ => True) G { m with current := t } n := by
  fsym [word_bytes, word_turn, hr]

/-- **Fails closed**: the word of another block is not the invariant's. -/
theorem eq_chain_other_block {Tgt γ : Type} (P : Proto Tgt γ) (hs : P.strict = false)
    (t : ThreadId) (G : ThreadId → γ) (m : Mem) (n : Nat) (hi : WordInv m) : True := by
  fail_if_success
    have : P.WP t (ConcM.liftMem (load (BitVec 32) 4 ⟨some 3, 0⟩))
        (fun _ _ m' _ => m'.current = t) G { m with current := t } n := by
      fsym [@Decodes.of_curBytes, Auto.enc_size_bv32, word_bytes, word_turn]
  trivial

/-- **Fails closed**: without the invariant the lemma's premise is not proved. -/
theorem eq_chain_no_invariant {Tgt γ : Type} (P : Proto Tgt γ) (hs : P.strict = false)
    (t : ThreadId) (G : ThreadId → γ) (m : Mem) (n : Nat) : True := by
  fail_if_success
    have : P.WP t (ConcM.liftMem (load (BitVec 32) 4 ⟨some 2, 0⟩))
        (fun _ _ m' _ => m'.current = t) G { m with current := t } n := by
      fsym [@Decodes.of_curBytes, Auto.enc_size_bv32, word_bytes, word_turn]
  trivial

/-- **An `∃` side goal by a lemma that concludes one** (`wpChain`). -/
theorem ex_chain {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ) (m : Mem)
    (n : Nat) (hi : WordInv m) :
    P.WP t (pure ()) (fun _ _ m' _ =>
      ∃ w, (intOfBytes 32 (curBytes m' 2 0 4)).run = some (.ok w)) G { m with current := t } n := by
  fsym [word_decodes, word_turn]

/-- **Fails closed**: the `∃` about another block's word. -/
theorem ex_chain_other_block {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ)
    (m : Mem) (n : Nat) (hi : WordInv m) : True := by
  fail_if_success
    have : P.WP t (pure ()) (fun _ _ m' _ =>
        ∃ w, (intOfBytes 32 (curBytes m' 3 0 4)).run = some (.ok w)) G
        { m with current := t } n := by
      fsym [word_decodes, word_turn]
  trivial

/-- A fact of a memory that only a run lemma gives. -/
inductive Marked (m : Mem) : Prop where
  | intro : Marked m

/-- The protocol's pointer, by its name. -/
def wordPtr : Ptr := ⟨some 2, 0⟩

/-- A fact about a place, by the protocol's name for it. -/
inductive At (m : Mem) (b o : Nat) : Prop where
  | intro : At m b o

theorem word_at {m : Mem} (_ : WordInv m) : At m 2 wordPtr.off.toNat := .intro

/-- **A side goal by a lemma that names the place** (`wpChain`, `matchNormal`): the walk has the
offset `0`, the lemma `wordPtr.off.toNat`. -/
theorem chain_closed {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ) (m : Mem)
    (n : Nat) (hi : WordInv m) :
    P.WP t (pure ()) (fun _ _ m' _ => At m' 2 0) G { m with current := t } n := by
  fsym [word_at, word_turn]

/-- The word's bytes decode, at the place's name. -/
theorem word_decodes_at {m : Mem} (h : WordInv m) :
    ∃ w, (intOfBytes 32 (curBytes m 2 wordPtr.off.toNat 4)).run = some (.ok w) := word_decodes h

/-- The same under an `∃`. -/
theorem ex_chain_closed {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ)
    (m : Mem) (n : Nat) (hi : WordInv m) :
    P.WP t (pure ()) (fun _ _ m' _ =>
      ∃ w, (intOfBytes 32 (curBytes m' 2 0 4)).run = some (.ok w)) G { m with current := t } n := by
  fsym [word_decodes_at, word_turn]

/-- **Fails closed**: another offset is not the place. -/
theorem chain_closed_other {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ)
    (m : Mem) (n : Nat) (hi : WordInv m) : True := by
  fail_if_success
    have : P.WP t (pure ()) (fun _ _ m' _ => At m' 2 4) G { m with current := t } n := by
      fsym [word_at, word_turn]
  trivial

/-- A protocol's store lemma as its author states it: the premise about decoded bytes first (it
names a run too), the pointer by its name, the literal in its instance form; its conclusion names a
decode. -/
theorem store_marks {m m' : Mem} {x : Unit} (_ : WordInv m)
    (_ : (intOfBytes 32 (curBytes m 1 0 4)).run = some (.ok (0 : BitVec 32)))
    (h : ((store (α := BitVec 32) 4 wordPtr (1 : BitVec 32)).run m).run = some (.ok (x, m'))) :
    (intOfBytes 32 (Enc.encode (1 : BitVec 32))).run = some (.ok (1 : BitVec 32)) ∧
      Marked m' :=
  ⟨intOfBytes_rmw 1, .intro⟩

/-- **A run lemma up to the walk's normal form** (`assignPremise`, `matchNormal`, `forwardSides?`):
the run is not the first premise with a run, the store is at `⟨some 2, 0⟩` with `1#32`, the
invariant is at `{ m with current := t }` (`word_turn`), and the conjunction that names a decode is
split. -/
theorem run_normal_form {Tgt γ : Type} (P : Proto Tgt γ) (hs : P.strict = false) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (hi : WordInv m)
    (hu : (intOfBytes 32 (curBytes m 1 0 4)).run = some (.ok 0#32)) :
    P.WP t (ConcM.liftMem (store (α := BitVec 32) 4 ⟨some 2, 0⟩ 1#32))
      (fun _ _ m' _ => Marked m') G { m with current := t } n := by
  fsym [store_marks, word_turn]

/-- **Fails closed**: a store at another pointer, of another value, or without the invariant is
not the lemma's step. -/
theorem run_other_step {Tgt γ : Type} (P : Proto Tgt γ) (hs : P.strict = false) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat)
    (hu : (intOfBytes 32 (curBytes m 1 0 4)).run = some (.ok 0#32)) : True := by
  fail_if_success
    have (hi : WordInv m) : P.WP t (ConcM.liftMem (store (α := BitVec 32) 4 ⟨some 3, 0⟩ 1#32))
        (fun _ _ m' _ => Marked m') G { m with current := t } n := by
      fsym [store_marks, word_turn]
  fail_if_success
    have (hi : WordInv m) : P.WP t (ConcM.liftMem (store (α := BitVec 32) 4 ⟨some 2, 0⟩ 2#32))
        (fun _ _ m' _ => Marked m') G { m with current := t } n := by
      fsym [store_marks, word_turn]
  fail_if_success
    have : P.WP t (ConcM.liftMem (store (α := BitVec 32) 4 ⟨some 2, 0⟩ 1#32))
        (fun _ _ m' _ => Marked m') G { m with current := t } n := by
      fsym [store_marks, word_turn]
  trivial

/-- A caller's simp term with a word literal in its instance form rewrites the program, whose
literal the walk writes `0#32` (`addLiteralForms`). -/
theorem literal_form {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ) (m : Mem)
    (n : Nat) (f : BitVec 32 → Result Nat) (hf : f (0 : BitVec 32) = pure 3) :
    P.WP t (ConcM.liftMem (StateT.lift (f (0 : BitVec 32))))
      (fun v _ _ _ => v = 3) G m n := by
  fsym [hf]

/-- **The value of a field pointer** (`ptrProject_runFacts`), and the memory as it was: the pointer is
not `undefined`, as it has a block. -/
theorem project_value {Tgt γ : Type} (P : Proto Tgt γ) (hs : P.strict = false) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (p : Ptr) (b : BlockId) (hb : p.block = some b) (k : Int) :
    P.WP t (ConcM.liftMem (ptrProject p (·.add k)))
      (fun q _ m' _ => q = p.add k ∧ m' = m) G m n := by
  fsym

/-- … of a pointer given by a definition, whose block the walk computes. -/
def atBlock : Ptr := ⟨some 2, 0⟩

theorem project_def {Tgt γ : Type} (P : Proto Tgt γ) (hs : P.strict = false) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) :
    P.WP t (ConcM.liftMem (ptrProject atBlock (·.add 8)))
      (fun q _ m' _ => q = atBlock.add 8 ∧ m' = m) G m n := by
  fsym

/-- A pointer that may be `undefined`: the memory is as it was, … -/
theorem project_mem {Tgt γ : Type} (P : Proto Tgt γ) (hs : P.strict = false) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (p : Ptr) (k : Int) :
    P.WP t (ConcM.liftMem (ptrProject p (·.add k))) (fun _ _ m' _ => m' = m) G m n := by
  fsym

/-- … but its field's address is not known (an `undefined` pointer is its own field pointer). -/
theorem project_undef {Tgt γ : Type} (P : Proto Tgt γ) (hs : P.strict = false) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (p : Ptr) : True := by
  fail_if_success
    have : P.WP t (ConcM.liftMem (ptrProject p (·.add 8)))
        (fun q _ _ _ => q = p.add 8) G m n := by
      fsym
  trivial

/-- … and no other one. -/
theorem project_wrong {Tgt γ : Type} (P : Proto Tgt γ) (hs : P.strict = false) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (p : Ptr) : True := by
  fail_if_success
    have : P.WP t (ConcM.liftMem (ptrProject p (·.add 8)))
        (fun q _ _ _ => q = p.add 4) G m n := by
      fsym
  trivial

/-- **The memory after an allocation by its name** (`afterAlloc_threads`, …): the thread count of a
step from it, and the block of the next allocation. -/
theorem after_alloc {Tgt γ : Type} (P : Proto Tgt γ) (hs : P.strict = false) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (hb : m.blocks.size = 1) (h1 : m.threads.size = 1) :
    P.WP t (ConcM.liftMem (allocStack 8 8))
      (fun q _ m' _ => q = ⟨some 2, 0⟩ ∧ m'.threads.size = 1 ∧ m'.clocks.size = m.clocks.size) G
      (m.afterAlloc .stack 4 4) n := by
  fsym

/-- **An atomic store of any width, order and value** (`WP.atomicStoreC`): the pick is a stop at
the thread's ghost value, the store a raw step whose errors stop the native program
(`atomicStoreAt_native_single`). -/
theorem atomic_store {Tgt γ σ : Type} {bits : Nat} (P : Proto Tgt γ) (hs : P.strict = false)
    (hc : P.cost = none) (t : ThreadId) (G : ThreadId → γ) (m : Mem) (n : Nat) (g : γ)
    (ord : AtomicOrder) (a : Nat) (p : Ptr) (v : BitVec bits) (s : σ) (hi : P.inv (upd G t g) m)
    (hl : ∀ G₁ m₁ u b, P.inv G₁ m₁ → p.block = some b →
      SingleLoc { m₁ with current := u } b p.off.toNat (intSize bits))
    (hr : ∀ G₁ m₁ m' c x, P.inv G₁ m₁ →
      ((atomicStoreAt c ord a p v).run { m₁ with current := t }).run = some (.ok (x, m')) →
      m'.threads = m₁.threads ∧ P.inv G₁ m') :
    P.WP t ((atomicStoreC ord a p v : CM Tgt σ Unit).run s) (fun _ G' m' _ => P.inv G' m') G m n := by
  fsym [hl, hr]

/-- The same for a packed value (`WP.atomicStoreAsC`): the store of its bits. -/
theorem atomic_store_packed {Tgt γ σ α : Type} {bits : Nat} [Packed α bits] (P : Proto Tgt γ)
    (hs : P.strict = false) (hc : P.cost = none) (t : ThreadId) (G : ThreadId → γ) (m : Mem)
    (n : Nat) (g : γ) (ord : AtomicOrder) (a : Nat) (p : Ptr) (v : α) (s : σ)
    (hi : P.inv (upd G t g) m)
    (hl : ∀ G₁ m₁ u b, P.inv G₁ m₁ → p.block = some b →
      SingleLoc { m₁ with current := u } b p.off.toNat (intSize bits))
    (hr : ∀ G₁ m₁ m' c x, P.inv G₁ m₁ →
      ((atomicStoreAt c ord a p (Packed.toBits v)).run { m₁ with current := t }).run =
        some (.ok (x, m')) → m'.threads = m₁.threads ∧ P.inv G₁ m') :
    P.WP t ((atomicStoreAsC ord a p v : CM Tgt σ Unit).run s) (fun _ G' m' _ => P.inv G' m')
      G m n := by
  fsym [hl, hr]

/-- **Fails closed**: a store to a word whose location the invariant does not describe may be a
mixed-size access (`.unspecified`); the walk stops. -/
theorem atomic_store_unknown_word {Tgt γ σ : Type} {bits : Nat} (P : Proto Tgt γ)
    (hs : P.strict = false) (hc : P.cost = none) (t : ThreadId) (G : ThreadId → γ) (m : Mem)
    (n : Nat) (g : γ) (ord : AtomicOrder) (a : Nat) (p : Ptr) (v : BitVec bits) (s : σ)
    (hi : P.inv (upd G t g) m)
    (hr : ∀ G₁ m₁ m' c x, P.inv G₁ m₁ →
      ((atomicStoreAt c ord a p v).run { m₁ with current := t }).run = some (.ok (x, m')) →
      m'.threads = m₁.threads ∧ P.inv G₁ m') : True := by
  fail_if_success
    have : P.WP t ((atomicStoreC ord a p v : CM Tgt σ Unit).run s) (fun _ _ _ _ => True) G m n := by
      fsym [hr]
  trivial

/-- **Fails closed**: the stop needs the thread's ghost value: without the invariant no pick. -/
theorem atomic_store_no_invariant {Tgt γ σ : Type} {bits : Nat} (P : Proto Tgt γ)
    (hs : P.strict = false) (hc : P.cost = none) (t : ThreadId) (G : ThreadId → γ) (m : Mem)
    (n : Nat) (ord : AtomicOrder) (a : Nat) (p : Ptr) (v : BitVec bits) (s : σ)
    (hl : ∀ G₁ m₁ u b, P.inv G₁ m₁ → p.block = some b →
      SingleLoc { m₁ with current := u } b p.off.toNat (intSize bits)) : True := by
  fail_if_success
    have : P.WP t ((atomicStoreC ord a p v : CM Tgt σ Unit).run s) (fun _ _ _ _ => True) G m n := by
      fsym [hl]
  trivial

/-- A protocol with the word's invariant (partial correctness, no turn cost). -/
def wordProto (Tgt : Type) : Proto Tgt Unit where
  inv _ m := WordInv m
  init _ _ := True
  fin _ := True

/-- **A stop's invariant as a field of the protocol** (`hypIs`): after the stop of the store the
context has `(wordProto Tgt).inv G₁ m₁`, the caller's lemmas ask for `WordInv m₁`; the place and
the value by the protocol's names (`matchNormal`). -/
theorem stop_inv {Tgt σ : Type} (t : ThreadId) (G : ThreadId → Unit) (m : Mem) (n : Nat) (s : σ)
    (hi : WordInv m)
    (hl : ∀ {m : Mem}, WordInv m → SingleLoc m 2 wordPtr.off.toNat (intSize 32))
    (hr : ∀ {m m' : Mem} {c : Nat} {x : Unit}, WordInv m →
      ((atomicStoreAt c .relaxed 4 wordPtr (1 : BitVec 32)).run m).run = some (.ok (x, m')) →
      m'.threads = m.threads ∧ WordInv m') :
    (wordProto Tgt).WP t ((atomicStoreC .relaxed 4 ⟨some 2, 0⟩ 1#32 : CM Tgt σ Unit).run s)
      (fun _ _ m' _ => WordInv m') G m n := by
  fsym [@hl, @hr, word_turn]

/-- **Fails closed**: without the lemma that the place has one atomic location. -/
theorem stop_inv_unknown {Tgt σ : Type} (t : ThreadId) (G : ThreadId → Unit) (m : Mem) (n : Nat)
    (s : σ) (hi : WordInv m) : True := by
  fail_if_success
    have : (wordProto Tgt).WP t ((atomicStoreC .relaxed 4 ⟨some 2, 0⟩ 1#32 : CM Tgt σ Unit).run s)
        (fun _ _ _ _ => True) G m n := by
      fsym [word_turn]
  trivial

/-- **A pure step of a program's own `Result`** (`WP.liftMem_liftR`): no error, its value, by the
caller's lemma of its run. -/
theorem pure_step {Tgt γ : Type} (P : Proto Tgt γ) (hpart : P.Partial) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (f : Nat → Result Nat)
    (hf : ∀ x, (f x).run = some (.ok (x + 1))) :
    P.WP t (ConcM.liftMem (StateT.lift (f 2))) (fun v _ _ _ => v = 3) G m n := by
  fsym [hf]

/-- … and an error the protocol does not allow is not walked. -/
theorem pure_step_error {Tgt γ : Type} (P : Proto Tgt γ) (hpart : P.Partial) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (f : Nat → Result Nat)
    (hf : ∀ x, (f x).run = some (.error .unspecified)) : True := by
  fail_if_success
    have : P.WP t (ConcM.liftMem (StateT.lift (f 2))) (fun _ _ _ _ => True) G m n := by
      fsym [hf]
  trivial

end SepAuto.WPRaw
