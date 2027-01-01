import ZigLean.Sep.Fsym.AutoWP
import ZigLean.Sep.Thread.ThreadCall
import ZigLean.Sep.Mem.Local
import ZigLean.Sep.Thread.ThreadFacts
import ZigLean.Sep.Sync.ForkJoin

/-!
# `fsym` on a thread's run in a protocol (`Proto.WP`, the `WP` backend)

A run of thread `t` of any protocol `P`, from a context where `t` owns its part (`FOwned`):
`MemM` segments walked by the thread backend with their posts inferred (each segment's
precondition is the context's assertion about the part, the next one's is the previous post),
the final post from the segments' facts. A call of a concurrent function known only by its
contract (`CTriple`) is the caller's rule `WP.call_fowned` (`Thread/ThreadCall.lean`). A spawn that
splits the part (`Sync/ForkJoin.lean`), the split found by the planner. `main`'s
start: its own stack block, the protocol's start at its spawn (backwards or forwards) and the
spawn's facts from the fork's run.
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.FAssn

namespace SepAuto.WP

/-- **Two segments**: a store, then a load of the word the thread owns; the load reads the
store's value (the first segment's inferred post is the second's precondition). -/
theorem two_segments {Tgt γ : Type} (P : Proto Tgt γ) (hpart : P.Partial) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (own : ThreadId → Res) (rO : Res) (q : Ptr)
    (v : BitVec 32) (ho : FOwned own rO m) (hc : m.current = t) (htl : t < m.threads.size)
    (hp : up (pts q 4 v) (own t)) :
    P.WP t (ConcM.liftMem (store (α := BitVec 32) 4 q 7) >>= fun _ =>
        ConcM.liftMem (load (BitVec 32) 4 q))
      (fun w _ _ _ => w = 7) G m n := by
  fsym

/-- The partial memory wrapper retains protocol fields across a load, for arbitrary fields. -/
theorem wrapper_load_fields {Tgt γ : Type} (P : Proto Tgt γ) (hpart : P.Partial) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (own : ThreadId → Res) (rO : Res) (q : Ptr)
    (v : BitVec 32) (ho : FOwned own rO m) (hc : m.current = t) (htl : t < m.threads.size)
    (hp : up (pts q 4 v) (own t)) :
    P.WP t (ConcM.liftMem (load (BitVec 32) 4 q))
      (fun w _ m' _ => w = v ∧ m'.waiters = m.waiters ∧ m'.woken = m.woken ∧
        m'.groups = m.groups ∧ m'.clocks.size = m.clocks.size) G m n := by
  fsym [WP.liftMem_fowned]

/-- The total wrapper retains the same fields without assuming a partial protocol. -/
theorem wrapper_store_load_fields {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (own : ThreadId → Res) (rO : Res) (q : Ptr)
    (v : BitVec 32) (ho : FOwned own rO m) (hc : m.current = t) (htl : t < m.threads.size)
    (hp : up (pts q 4 v) (own t)) :
    P.WP t (ConcM.liftMem (store (α := BitVec 32) 4 q 7) >>= fun _ =>
        ConcM.liftMem (load (BitVec 32) 4 q))
      (fun w _ m' _ => w = 7 ∧ m'.waiters = m.waiters ∧ m'.woken = m.woken ∧
        m'.groups = m.groups ∧ m'.clocks.size = m.clocks.size) G m n := by
  fsym [WP.liftMem_fownedT (x := store (α := BitVec 32) 4 q 7),
    WP.liftMem_fownedT (x := load (BitVec 32) 4 q)]

/-- A final load must not lose the protocol fields retained by allocation and store. -/
theorem wrapper_alloc_store_load_fields {Tgt γ : Type} (P : Proto Tgt γ) (hpart : P.Partial)
    (t : ThreadId) (G : ThreadId → γ) (m : Mem) (n : Nat) (own : ThreadId → Res) (rO : Res)
    (ho : FOwned own rO m) (hc : m.current = t) (htl : t < m.threads.size)
    (hp : plain (own t)) :
    P.WP t (ConcM.liftMem (allocStack 8 8) >>= fun q =>
        ConcM.liftMem (store (α := BitVec 64) 8 q 7) >>= fun _ =>
        ConcM.liftMem (load (BitVec 64) 8 q))
      (fun w _ m' _ => w = 7 ∧ m'.waiters = m.waiters ∧ m'.woken = m.woken ∧
        m'.groups = m.groups ∧ m'.clocks.size = m.clocks.size) G m n := by
  fsym [FTriple.allocStackDrop]

/-- The wrapper passes the actual step frame, its ownership and its atomic map together.
This is a generic API control for every memory segment, not an atomic-array equality. -/
theorem wrapper_frame_relation {Tgt γ α : Type} (P : Proto Tgt γ) (hpart : P.Partial)
    (t : ThreadId) (G : ThreadId → γ) (m : Mem) (n : Nat) (own : ThreadId → Res) (rO : Res)
    (x : MemM α) (Pa : FAssn) (Qa : α → FAssn) (ht : FTTriple Pa x Qa)
    (ho : FOwned own rO m) (hc : m.current = t) (htl : t < m.threads.size) (hp : Pa (own t)) :
    P.WP t (ConcM.liftMem x)
      (fun a _ m' _ => ∃ r' hF, FOwned (upd own t r') rO m' ∧ Qa a r' ∧
        FStepIn hF m m' ∧ ∃ σ, AMap hF m m' σ) G m n := by
  exact WP.liftMem_fowned ht ho hc htl hp
    (fun _ _ r' _ _ ho' hq _ _ _ _ _ _ hs => ⟨r', _, ho', hq, hs, hs.atomics⟩)
    (.inl hpart)

/-- **Steps of a concurrent body** (`callMC`, `callRC`: one rule form, `ConcM.liftMem`): a field
pointer whose run the caller's lemma gives (`WP.liftMem_pure`), then a pure step
(`WP.liftMem_liftR`). -/
theorem body_steps {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (p : Ptr)
    (hproj : (ptrProject p (·.add 8)).run m = pure (p.add 8, m)) :
    P.WP t (((do
        let q ← callMC (ptrProject p (·.add 8))
        let k ← callRC (Zig.add false (1 : BitVec 32) 2)
        pure (q, k)) : CM Tgt Unit (Ptr × BitVec 32)).run ())
      (fun r _ m' _ => r.1.1 = p.add 8 ∧ m' = m) G m n := by
  fsym [WP.liftMem_pure hproj rfl]

/-- **Checked arithmetic on a symbolic word** (`WP.liftMem_add`, `WP.liftMem_sub`): the bound
from the context, the value as a fact (no overflow branch, also in strict mode). -/
theorem checked_steps {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (a : BitVec 32) (ha : a.toNat < 10) :
    P.WP t (ConcM.liftMem (StateT.lift (Zig.add false a 1)) >>= fun b =>
        ConcM.liftMem (StateT.lift (Zig.sub false b 1)))
      (fun r _ _ _ => r.toNat = a.toNat) G m n := by
  fsym

/-- **Branches of a run** (`if` between segments): each branch's segments, the post a disjunction
proved by one of its sides. -/
theorem branch_runs {Tgt γ : Type} (P : Proto Tgt γ) (hpart : P.Partial) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (own : ThreadId → Res) (rO : Res) (q : Ptr)
    (v : BitVec 32) (b : Bool) (ho : FOwned own rO m) (hc : m.current = t)
    (htl : t < m.threads.size) (hp : up (pts q 4 v) (own t)) :
    P.WP t (ConcM.liftMem (if b then store (α := BitVec 32) 4 q 7 else pure ()) >>= fun _ =>
        ConcM.liftMem (load (BitVec 32) 4 q))
      (fun w _ _ _ => w = 7 ∨ w = v) G m n := by
  fsym

/-- **A join point of a run** (`have k := …`, the rest after an `if` without `else`): each branch goes on
to it. -/
theorem branch_rest {Tgt γ : Type} (P : Proto Tgt γ) (hpart : P.Partial) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (own : ThreadId → Res) (rO : Res) (q : Ptr)
    (v : BitVec 32) (b : Bool) (ho : FOwned own rO m) (hc : m.current = t)
    (htl : t < m.threads.size) (hp : up (pts q 4 v) (own t)) :
    P.WP t (do
        if b then ConcM.liftMem (store (α := BitVec 32) 4 q 7)
        ConcM.liftMem (load (BitVec 32) 4 q))
      (fun w _ _ _ => w = 7 ∨ w = v) G m n := by
  fsym

/-- A function of the thread whose branches end in different states. -/
def setIfZero (q : Ptr) : MemM Unit := do
  let w ← load (BitVec 32) 4 q
  if w = 0 then store (α := BitVec 32) 4 q 7 else pure ()

/-- **A segment whose branches end in different states** (`joinPosts`): its post is the join of
the branches' (`∃ b, if b then … else …`); the next segment starts from each. -/
theorem branch_states {Tgt γ : Type} (P : Proto Tgt γ) (hpart : P.Partial) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (own : ThreadId → Res) (rO : Res) (q : Ptr)
    (v : BitVec 32) (ho : FOwned own rO m) (hc : m.current = t) (htl : t < m.threads.size)
    (hp : up (pts q 4 v) (own t)) :
    P.WP t (ConcM.liftMem (setIfZero q) >>= fun _ => ConcM.liftMem (load (BitVec 32) 4 q))
      (fun w _ _ _ => w = 7 ∨ w ≠ 0) G m n := by
  fsym

/-- **A call of a concurrent function by its contract** (`WP.call_fowned`): a function `f` known
only by a `CTriple` on the thread's part, called by thread `t` of every protocol whose invariant
keeps the parts (`hinv`) and is local to them (`hloc`) and that counts no turns. The contract is
the caller's rule; the call's precondition is the context's assertion about the part. -/
theorem call_contract {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId)
    (res : γ → Res) (set : γ → Res → γ) (hres : ∀ g r, res (set g r) = r) (hcost : P.cost = none)
    (hinv : ∀ G m, P.inv G m → t < m.threads.size ∧ ∃ rO, FOwned (fun u => res (G u)) rO m)
    (hloc : ∀ G m m' rO rR r', P.inv G m →
      sepN m.threads.size (partsBut (fun u => res (G u)) t) rR →
      FOwned (upd (fun u => res (G u)) t r') rO m' →
      FStepIn (rsum rR rO).owned { m with current := t } m'
        ((rsum rR rO).shared.inter (res (G t)).shared) →
      P.inv (upd G t (set (G t) r')) m')
    (q : Ptr) (f : ConcM Tgt Unit)
    (hf : CTriple (up (pts q 4 (0 : BitVec 32))) f (fun _ => up (pts q 4 (1 : BitVec 32))))
    (G : ThreadId → γ) (m : Mem) (n : Nat) (hi : P.inv G m) (hc : m.current = t)
    (hp : up (pts q 4 (0 : BitVec 32)) (res (G t))) :
    P.WP t f (fun _ _ m' _ => m'.current = t) G m n := by
  fsym [WP.call_fowned (Q := fun _ _ m' _ => m'.current = t) hf hcost hres hinv hloc
    (fun _ _ _ _ _ _ _ _ _ _ _ hs _ => hs.current)]

/-- **A thread's own stack block and its fields** (`main` before its spawn): the allocation in the
plain mode (`FTriple.allocStackDrop`), then field pointers (`ptrProject`, the block's size from
its extent: `Reaches.bauth`) and stores at byte offsets of the block's bytes (`storeBytesAt`, the
offsets as generated code writes them; the closed sizes of the bytes written evaluated). Each
command is a segment of the thread's part (`WP.liftMem_fowned`), the next one's precondition the
previous one's inferred post. -/
theorem block_fields {Tgt γ : Type} (P : Proto Tgt γ) (hpart : P.Partial) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (own : ThreadId → Res) (rO : Res)
    (ho : FOwned own rO m) (hc : m.current = t) (htl : t < m.threads.size) (hp : plain (own t)) :
    P.WP t (ConcM.liftMem (allocStack 16 8) >>= fun p =>
        ConcM.liftMem (store 8 p (⟨⟩ : Io)) >>= fun _ =>
        ConcM.liftMem (ptrProject p (·.add 8)) >>= fun q =>
        ConcM.liftMem (store (α := BitVec 32) 4 q 5) >>= fun _ =>
        ConcM.liftMem (ptrProject p (·.add 12)) >>= fun q' =>
        ConcM.liftMem (store (α := BitVec 32) 4 q' 6))
      (fun _ _ m' _ => m'.current = t) G m n := by
  fsym [FTriple.allocStackDrop]

/-- **The facts of the steps' runs** (`@[fsym_run]`, `wpRunFacts`): the new block's pointer and
count, and the protocol fields the allocation, a field pointer and the stores keep. The initial
fields are arbitrary, so this also covers nonempty queues and groups. -/
theorem run_facts {Tgt γ : Type} (P : Proto Tgt γ) (hpart : P.Partial) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (own : ThreadId → Res) (rO : Res)
    (ho : FOwned own rO m) (hc : m.current = t) (htl : t < m.threads.size) (hp : plain (own t)) :
    P.WP t (ConcM.liftMem (allocStack 16 8) >>= fun p =>
        ConcM.liftMem (store 8 p (⟨⟩ : Io)) >>= fun _ =>
        ConcM.liftMem (ptrProject p (·.add 8)) >>= fun q =>
        ConcM.liftMem (store (α := BitVec 32) 4 q 5) >>= fun _ => pure p)
      (fun p _ m' _ => p = ⟨some m.blocks.size, 0⟩ ∧ m'.atomics = m.atomics ∧
        m'.waiters = m.waiters ∧ m'.current = m.current ∧ m'.threads = m.threads ∧
        m'.woken = m.woken ∧ m'.groups = m.groups ∧ m'.clocks.size = m.clocks.size ∧
        m'.blocks.size = m.blocks.size + 1) G m n := by
  fsym [FTriple.allocStackDrop]

/-- Two allocations separated by stores: the next pointer uses the first allocation's count,
which the stores keep. The field pointers use the owned block's authority, without a separate
memory-description rule. Only the final allocation consumes the plain mode. -/
theorem two_blocks {Tgt γ : Type} (P : Proto Tgt γ) (hpart : P.Partial) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (own : ThreadId → Res) (rO : Res)
    (ho : FOwned own rO m) (hc : m.current = t) (htl : t < m.threads.size) (hp : plain (own t)) :
    P.WP t (ConcM.liftMem (allocStack 24 8) >>= fun p =>
        ConcM.liftMem (store (α := BitVec 64) 8 p 1) >>= fun _ =>
        ConcM.liftMem (ptrProject p (·.add 16)) >>= fun p16 =>
        ConcM.liftMem (store (α := BitVec 32) 4 p16 2) >>= fun _ =>
        ConcM.liftMem (ptrProject p (·.add 20)) >>= fun p20 =>
        ConcM.liftMem (store (α := BitVec 32) 4 p20 3) >>= fun _ =>
        ConcM.liftMem (allocStack 16 8) >>= fun q =>
        ConcM.liftMem (store (α := BitVec 32) 4 q 4) >>= fun _ => pure (p, q))
      (fun r _ m' _ => r.1 = ⟨some m.blocks.size, 0⟩ ∧
        r.2 = ⟨some (m.blocks.size + 1), 0⟩ ∧ m'.blocks.size = m.blocks.size + 2 ∧
        m'.atomics = m.atomics ∧ m'.waiters = m.waiters ∧ m'.current = m.current ∧
        m'.threads = m.threads ∧ m'.woken = m.woken ∧ m'.groups = m.groups ∧
        m'.clocks.size = m.clocks.size) G m n := by
  fsym [FTriple.allocStackDrop 16 8]

/-- A loop body that returns the two pointers it was given. -/
def pointerBody {Tgt : Type} (p q : Ptr) : CM Tgt Unit (Ptr × Ptr) := pure (p, q)

/-- The loop rule infers its body from the current command. The walk proves the body's step
from the allocation-count facts and the groups preserved by the initial memory steps. -/
theorem two_blocks_loop {Tgt γ : Type} (P : Proto Tgt γ) (hpart : P.Partial) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (own : ThreadId → Res) (rO : Res)
    (ho : FOwned own rO m) (hc : m.current = t) (htl : t < m.threads.size) (hp : plain (own t)) :
    P.WP t (ConcM.liftMem (allocStack 24 8) >>= fun p =>
        ConcM.liftMem (store (α := BitVec 64) 8 p 1) >>= fun _ =>
        ConcM.liftMem (allocStack 16 8) >>= fun q =>
        (loop (pointerBody p q) (fun _ => false)).run ())
      (fun r _ m' _ => r.1 = (⟨some m.blocks.size, 0⟩, ⟨some (m.blocks.size + 1), 0⟩) ∧
        m'.groups = m.groups) G m n := by
  fsym [FTriple.allocStackDrop 16 8,
    WP.loop (P := P) (t := t) (σ := Unit) (ε := Ptr × Ptr) _
      (fun _ => false) (fun _ _ m' _ => m'.groups = m.groups) (fun _ => 0)
      (fun r _ m' _ => r.1 = (⟨some m.blocks.size, 0⟩, ⟨some (m.blocks.size + 1), 0⟩) ∧
        m'.groups = m.groups)]

/-- **A thread's bound by the arithmetic** (`numAliases`): `t < m.threads.size` of a
`t : ThreadId` (the segment rule's side goal) from a fact about `t + 1`; `omega` reads an order
only at `Nat` itself. -/
theorem thread_bound {Tgt γ : Type} (P : Proto Tgt γ) (hpart : P.Partial) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (own : ThreadId → Res) (rO : Res) (q : Ptr)
    (v : BitVec 32) (ho : FOwned own rO m) (hc : m.current = t)
    (ht : t + 1 < m.threads.size) (hp : up (pts q 4 v) (own t)) :
    P.WP t (ConcM.liftMem (store (α := BitVec 32) 4 q 7)) (fun _ _ _ _ => True) G m n := by
  fsym

/-- A spawned thread's ghost value. -/
def gKid : Nat × Bool := (1, false)

/-- **A hypothesis of the same predicate up to unfolding** (`wpAssumptionArgs`): the post's
ghost value `gKid` and the hypothesis's `(1, false)` (a value a protocol's `init` fixed), each
argument compared on its own, the predicate not unfolded. -/
theorem same_pred {Tgt : Type} (P : Proto Tgt (Nat × Bool)) (t : ThreadId)
    (G : ThreadId → Nat × Bool) (m : Mem) (n : Nat) (hi : P.inv (upd G 1 (1, false)) m) :
    P.WP t (pure ()) (fun _ G' m' _ => P.inv (upd G' 1 gKid) m') G m n := by
  fsym

/-- **A Boolean fact selects a case** (`fieldEqs`): the flag `f (G 1)` of the post's `if` (a
ghost value's flag) is `false` by a hypothesis. -/
theorem bool_case {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ) (m : Mem)
    (n : Nat) (f : γ → Bool) (R S : Prop) (hb : f (G 1) = false) (hR : R) :
    P.WP t (pure ()) (fun _ G' _ _ => if f (G' 1) = true then S else R) G m n := by
  fsym

/-- An even number. -/
def Even2 (v : Nat) : Prop := v % 2 = 0

/-- **A conjunction's first part with an unknown that its second part fixes** (`wpGoal`): the
first part again once the second one took the hypothesis's value. -/
theorem and_retry {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ) (m : Mem)
    (n : Nat) (R : Nat → Prop) (hR : R 2) :
    P.WP t (pure ()) (fun _ _ _ _ => ∃ v, Even2 v ∧ R v) G m n := by
  fsym

/-- Solving the equality first picks the numeral, but the only fact about `R` uses the
symbolic witness. The same post must work in either order. -/
theorem and_witness {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ) (m : Mem)
    (n : Nat) (R : Nat → Prop) (hR : R n) (lo : 2 ≤ n) (hi : n ≤ 2) :
    P.WP t (pure ()) (fun _ _ _ _ => ∃ v, v = 2 ∧ R v) G m n := by
  fsym

/-- The first disjunct chooses `a`, but only `b` satisfies the available fact about `R`. -/
theorem or_witness {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ)
    (m : Mem) (n : Nat) (R : Nat → Prop) (a b : Nat) (hR : R b) :
    P.WP t (pure ()) (fun _ _ _ _ => ∃ x, (x = a ∨ x = b) ∧ R x) G m n := by
  fsym

/-- The first conjunct fixes the constructor. Only the continuation fixes its payload,
as when a protocol chooses a child's resource at a spawn. -/
theorem nested_witness {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n k : Nat) (p : Ptr)
    (hp : (ptrProject p (·.add 8)).run m = pure (p.add 8, m)) :
    P.WP t (pure ()) (fun _ G' m' d => ∃ v, (∃ i : Nat, v = some i) ∧
      P.WP t (ConcM.liftMem (ptrProject p (·.add 8))) (fun _ _ _ _ => v = some k) G' m' d) G m n := by
  fsym [WP.liftMem_pure hp rfl]

-- A consumed payload may still be defaulted once the continuation is done.
example {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) :
    P.WP t (pure ()) (fun _ G' m' d => ∃ v, (∃ i : Nat, v = some i) ∧
      P.WP t (pure ()) (fun _ _ _ _ => True) G' m' d) G m n := by
  fsym

example {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) : True := by
  fail_if_success
    have : P.WP t (pure ()) (fun _ G' m' d => ∃ v, (∃ i : Nat, v = some i) ∧
        P.WP t (pure ()) (fun _ _ _ _ => v = some 1 ∧ v = some 2) G' m' d) G m n := by
      fsym
  trivial

/-! ### A protocol's start at `main`'s spawn

A program's start as generated code and a client's protocol name it: the start memory `mem0`,
the threads' ghost values `G0`, `main`'s ghost value before the spawn `gPre` and a spawned
thread's `gKid` (above). The protocol's invariant needs `main`'s ghost value, which the walk does
not know: the protocol's start gives it, backwards (a client's `inv_start`) or forwards
(`inv_of_box`). -/

/-- The start memory of a program with no globals. -/
def mem0 (σ : Placement) : Mem := Mem.ofGlobals σ []

/-- The threads' start ghost values. -/
def G0 : ThreadId → Nat × Bool := fun _ => (0, false)

/-- `main`'s ghost value before its spawn. -/
def gPre : Nat × Bool := (1, true)

/-- `main` alone with a ghost value of a positive count; a spawned thread starts at `gKid` (the
`init` a field of a structure value). -/
def startProto : Proto Unit (Nat × Bool) :=
  { inv := fun G m => m.threads.size = 1 ∧ 0 < (G 0).1, init := fun _ g => g = gKid,
    fin := fun _ => True }

instance : startProto.ErrnoStable where
  keeps t G m _ hi := by
    show ({ m with current := t } : Mem).changeErrno.threads.size = 1 ∧ 0 < (G 0).1
    rw [Mem.changeErrno_threads]
    exact hi

/-- The protocol's start from what `main` owns (a client's `inv_start`: the thread's part, its
block's bytes and extent, the start facts). -/
theorem start_inv {m : Mem} {r : Res} {A : Nat} {bs : Array Byte}
    (_ho : FOwned (upd (fun _ => rnil) 0 r) rnil m)
    (_hF : (up (bytesAt ⟨some 0, 0⟩ A 8 .stack bs) ⋆ bext 0 8 .stack) r) (_hs : bs.size = 8)
    (_hb : bs.extract 0 4 = Enc.encode (5 : BitVec 32))
    (hth : m.threads = #[{ spawner := 0, joined := true }]) (_hat : m.atomics = #[])
    (_hq : m.waiters = #[]) :
    startProto.inv (upd G0 0 gPre) m := by
  show m.threads.size = 1 ∧ 0 < (upd G0 0 gPre 0).1
  rw [upd_self, hth]
  exact ⟨rfl, by decide⟩

/-- `start_inv` with `main`'s ghost value a witness (a client's `inv_of_box`: the part `main`
keeps). -/
theorem start_ex {m : Mem} {r : Res} {A : Nat} {bs : Array Byte}
    (_ho : FOwned (upd (fun _ => rnil) 0 r) rnil m)
    (_hF : (up (bytesAt ⟨some 0, 0⟩ A 8 .stack bs) ⋆ bext 0 8 .stack) r) (_hs : bs.size = 8)
    (hth : m.threads = #[{ spawner := 0, joined := true }]) (_hat : m.atomics = #[]) :
    ∃ k : Nat, 0 < k ∧ startProto.inv (upd G0 0 (k, true)) m := by
  refine ⟨1, Nat.one_pos, ?_⟩
  show m.threads.size = 1 ∧ 0 < (upd G0 0 (1, true) 0).1
  rw [upd_self, hth]
  exact ⟨rfl, Nat.one_pos⟩

/-- The protocol's spawn (a client's `inv_spawn`): the child and the threads after the fork,
from the fork's run. -/
theorem spawn_threads {G : ThreadId → Nat × Bool} {m m' : Mem} {c : ThreadId}
    (hi : startProto.inv G m)
    (hf : (Thread.fork.run { m with current := 0 }).run = some (.ok (c, m'))) :
    c = 1 ∧ m'.current = 0 ∧ m'.threads.size = 2 := by
  rw [fork_run] at hf
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  have h1 : m.threads.size = 1 := hi.1
  exact ⟨h1, rfl, by simp [h1]⟩

/-- **The protocol's start backwards** at `main`'s spawn, from the start facts
(`FOwned.start0_facts`), after the thread's own stack block and its store: `start_inv` proves the
spawn's invariant; its premise about the thread's part has unknowns (`assnByHyp`), and the facts
of the steps' runs give the block's pointer, no atomic location and no waiter (`@[fsym_run]`).
The child's ghost value is the protocol's `init`'s (a field of a structure value: its equation
fixes the unknown); the spawn's facts are the caller's run lemma's (`spawn_threads`). -/
theorem main_start (σ : Placement) (n : Nat) :
    startProto.WP 0 (ConcM.liftMem (allocStack 8 4) >>= fun p =>
        ConcM.liftMem (store (α := BitVec 32) 4 p 5) >>= fun _ =>
        (spawnC () : CM Unit Unit (Except ErrName ThreadId)).run ())
      (fun r _ m' _ => r.1 = .ok 1 ∧ m'.current = 0 ∧ m'.threads.size = 2) G0
      { mem0 σ with current := 0 } n := by
  have := FOwned.start0_facts (σ := σ) (m := mem0 σ) rfl
  fsym [FTriple.allocStackDrop, start_inv, spawn_threads]

/-- **The protocol's start forwards** (`wpForwardEx`): `start_ex`, whose conclusion is an `∃`,
on the thread's part after its store, before the spawn; its witness (`main`'s ghost value) is a
local that the spawn's ghost value takes. -/
theorem main_start_ex (σ : Placement) (n : Nat) :
    startProto.WP 0 (ConcM.liftMem (allocStack 8 4) >>= fun p =>
        ConcM.liftMem (store (α := BitVec 32) 4 p 5) >>= fun _ =>
        (spawnC () : CM Unit Unit (Except ErrName ThreadId)).run ())
      (fun r _ m' _ => r.1 = .ok 1 ∧ m'.current = 0 ∧ m'.threads.size = 2) G0
      { mem0 σ with current := 0 } n := by
  have := FOwned.start0_facts (σ := σ) (m := mem0 σ) rfl
  fsym [FTriple.allocStackDrop, start_ex, spawn_threads]

/-! ### A spawn that splits the thread's part (ledger wp-part-split) -/

/-- The child of `split_spawn`: it gets a word and gives it back. -/
inductive KidWord : Ptr → FAssn → FAssn → Prop
  | word (p : Ptr) (v : BitVec 32) : KidWord p (up (pts p 4 v)) (up (pts p 4 v))

/-- **The part's update `EUpd P (B ⋆ ?A)` of a spawn**: the planner finds the child's word in the
thread's part, between two others, and what it leaves is the unknown `?A`, which the next command
reads. The words lie in the thread's own new blocks, whose indices (`m.blocks.size`, the size after
the first allocation) are values (`unifyBlocks`). -/
theorem split_spawn {K : FAssn} {ks : List (ThreadId × FAssn)} (G : ThreadId → Res × FJ) (m : Mem)
    (r : Res) (n : Nat) (hc : m.current = 0) (hpl : plain r)
    (hi : (ForkJoin.proto KidWord).inv (upd G 0 (r, .run K ks)) m) :
    (ForkJoin.proto KidWord).WP 0 (ConcM.liftMem (allocStack 4 4) >>= fun p =>
        ConcM.liftMem (allocStack 4 4) >>= fun q =>
        ConcM.liftMem (store (α := BitVec 32) 4 p 1) >>= fun _ =>
        ConcM.liftMem (store (α := BitVec 32) 4 q 2) >>= fun _ =>
        (spawnC p : CM Ptr Unit (Except ErrName ThreadId)).run () >>= fun _ =>
        ConcM.liftMem (load (BitVec 32) 4 q))
      (fun v _ _ _ => v = 2) G m n := by
  fsym [ForkJoin.wp_step (C := KidWord), ForkJoin.wp_spawn (C := KidWord) (.word _ 1)]

/-- The child's word given away is in no part: the thread does not read it after the spawn. -/
theorem split_spawn_gone {K : FAssn} {ks : List (ThreadId × FAssn)} (G : ThreadId → Res × FJ)
    (m : Mem) (r : Res) (n : Nat) (p : Ptr) (_hc : m.current = 0) (_hp : up (pts p 4 (1 : BitVec 32)) r)
    (_hi : (ForkJoin.proto KidWord).inv (upd G 0 (r, .run K ks)) m) : True := by
  fail_if_success
    have : (ForkJoin.proto KidWord).WP 0
        ((spawnC p : CM Ptr Unit (Except ErrName ThreadId)).run () >>= fun _ =>
          ConcM.liftMem (load (BitVec 32) 4 p)) (fun v _ _ _ => v = 1) G m n := by
      fsym [ForkJoin.wp_step (C := KidWord), ForkJoin.wp_spawn (C := KidWord) (.word _ 1)]
  trivial

/-- A word that the thread does not own is not given to a child. -/
theorem split_spawn_missing {K : FAssn} {ks : List (ThreadId × FAssn)} (G : ThreadId → Res × FJ)
    (m : Mem) (r : Res) (n : Nat) (p q : Ptr) (_hc : m.current = 0)
    (_hp : up (pts q 4 (1 : BitVec 32)) r)
    (_hi : (ForkJoin.proto KidWord).inv (upd G 0 (r, .run K ks)) m) : True := by
  fail_if_success
    have : (ForkJoin.proto KidWord).WP 0
        ((spawnC p : CM Ptr Unit (Except ErrName ThreadId)).run ()) (fun _ _ _ _ => True) G m n := by
      fsym [ForkJoin.wp_spawn (C := KidWord) (.word _ 1)]
  trivial

end SepAuto.WP

namespace SepAuto.WP

open Lean Meta Elab Tactic Zig.Auto

/-- An unrelated polymorphic definition unfolds by name without instantiating its class. -/
theorem global_definition_hint :
    FTotalTriple emp (pure (7 : Nat) : MemM Nat) (fun _ => emp) := by
  fsym [Functor.discard]

/-- A definition hint supplies no proof of an opaque postcondition. -/
theorem global_definition_missing_fact (R : Prop) : True := by
  fail_if_success
    have : FTotalTriple emp (pure (7 : Nat) : MemM Nat) (fun _ => ⟪R⟫) := by
      fsym [Functor.discard]
  trivial

/-- A wrapper keeps an unknown inner head as a wildcard; concrete mismatches still prune
before unfolding, including when the inner commands or assertions contain metavariables. -/
def wrapper_keys : MetaM Unit := do
  let a ← mkFreshExprMVar (mkApp (mkConst ``BitVec) (mkNatLit 32))
  let add ← mkAppM ``Zig.add #[mkConst ``Bool.false, a, a, mkConst ``Bool.true]
  let actual ← mkAppOptM ``StateT.lift #[some (mkConst ``Mem), none, none, none, some add]
  let x ← mkFreshExprMVar (← inferType add)
  let pattern ← mkAppOptM ``StateT.lift #[some (mkConst ``Mem), none, none, none, some x]
  unless headKey pattern == .anonymous && headKey actual == `lift ++ ``Zig.add do
    throwError "wrapper_keys: StateT.lift lost its wildcard or concrete head"
  unless ← unifyKeyed pattern actual do
    throwError "wrapper_keys: StateT.lift wildcard did not unify"
  unless ← x.mvarId!.isAssigned do
    throwError "wrapper_keys: StateT.lift left its inner command unassigned"
  unless ← isDefEq x add do
    throwError "wrapper_keys: StateT.lift did not determine the inner command"
  let sub ← mkAppM ``Zig.sub #[mkConst ``Bool.false, a, a, mkConst ``Bool.true]
  let other ← mkAppOptM ``StateT.lift #[some (mkConst ``Mem), none, none, none, some sub]
  if ← unifyKeyed actual other then
    throwError "wrapper_keys: StateT.lift unfolded different concrete heads"
  let emp := mkConst ``Zig.Assn.emp
  let actual ← mkAppM ``FAssn.up #[emp]
  let x ← mkFreshExprMVar (← inferType emp)
  let pattern ← mkAppM ``FAssn.up #[x]
  unless headKey pattern == .anonymous && headKey actual == `lift ++ ``Zig.Assn.emp do
    throwError "wrapper_keys: up lost its wildcard or concrete head"
  unless ← unifyAtom pattern actual do
    throwError "wrapper_keys: up wildcard did not unify"
  unless ← x.mvarId!.isAssigned do
    throwError "wrapper_keys: up left its inner assertion unassigned"
  unless ← isDefEq x emp do
    throwError "wrapper_keys: up did not determine the inner assertion"
  let prop ← mkFreshExprMVar (mkSort .zero)
  let lifted ← mkAppM ``Zig.Assn.lift #[prop]
  let other ← mkAppM ``FAssn.up #[lifted]
  if ← unifyKeyed actual other then
    throwError "wrapper_keys: up unfolded different concrete heads"

run_meta wrapper_keys

/-- Generic memory/result rules remain behind specific caller and registered commands. -/
theorem generic_rule_priority : True := by
  run_tac withRunCaches do
    let memory ← mkConstWithFreshMVarLevels ``WP.liftMem_fownedT
    let result ← mkConstWithFreshMVarLevels ``WP.liftMem_liftR
    let add ← mkConstWithFreshMVarLevels ``WP.liftMem_add
    let sub ← mkConstWithFreshMVarLevels ``WP.liftMem_sub
    unless (← wpGenericRule memory) && (← wpGenericRule result) do
      throwError "generic_rule_priority: a wildcard rule was classified as concrete"
    if (← wpGenericRule add) || (← wpGenericRule sub) then
      throwError "generic_rule_priority: a concrete rule was classified as generic"
    let (_, _, concl) ← forallMetaTelescope (← inferType add)
    let some args := wpArgs? concl | throwError "generic_rule_priority: not a WP rule"
    let ordered ← rules #[result, add] args[5]! (wp := true)
    unless ordered[0]? == some add && ordered.back? == some result do
      throwError "generic_rule_priority: a supplied wildcard preceded a concrete rule"
  trivial

/-- A pure forward fact can substitute its result, renaming the dependent premise. -/
theorem forward_to_one {r : BitVec 32} (hr : r.toNat = 1) : r = 1 :=
  BitVec.eq_of_toNat_eq hr

/-- Re-read the current premise after forwarding; its old free variable was replaced. -/
theorem forward_substitution {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) :
    P.WP t (pure ()) (fun _ _ _ _ => ∀ r : BitVec 32, r.toNat = 1 → r = 1) G m n := by
  fsym [forward_to_one]

/-- **Both branches of a disjunction substitute one local** (`wpEntry` splits both before walking
either): `a` by `b` in the first, by `c` in the second. Each branch is walked with its own
substitutions (`eachBranch`): the caller's `hk a` is `hk b` in the first branch, not the second
branch's `hk c`. -/
theorem sibling_values {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (s : Nat → Nat → Nat) (a b c : Nat)
    (hab : b = a ∨ c = a) (hk : ∀ x, s x 0 = 0) (R : Nat → Prop) (hR : R 0) :
    P.WP t (pure ()) (fun _ _ _ _ => R (s a 0)) G m n := by
  fsym [hk a]

/-- Normalize an incoming fact with an earlier opaque Boolean equation before splitting. -/
theorem incoming_boolean_fact {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (flag : Nat → Bool) (k : Nat)
    (hf : flag k = false) (R : Prop) :
    P.WP t (pure ()) (fun _ _ _ _ => (flag k = true ∨ R) → R) G m n := by
  fsym

/-- A newly introduced equation stays available instead of simplifying itself to True. -/
theorem incoming_boolean_equation {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (flag : Nat → Bool) (k : Nat) :
    P.WP t (pure ()) (fun _ _ _ _ => flag k = true → flag k = true) G m n := by
  fsym

/-- Without the earlier equation the opaque Boolean branch must not be discarded. -/
theorem incoming_boolean_missing {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (flag : Nat → Bool) (k : Nat) (R : Prop) : True := by
  fail_if_success
    have : P.WP t (pure ()) (fun _ _ _ _ => (flag k = true ∨ R) → R) G m n := by
      fsym
  trivial

/-- A bare projection equation in the context is not a projection applied to an object. -/
theorem incoming_projection_function {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (hp : Mem.current = Mem.current) :
    P.WP t (pure ()) (fun _ _ _ _ => True → True) G m n := by
  fsym

/-- A global forward lemma may retain the unnormalized form of its first premise. -/
theorem incoming_raw_or_bound (flag : Nat → Bool) (k j : Nat)
    (h : flag k = true ∨ Nonempty (Fin (1 - j))) (hf : flag k = false) : j - 1 = 0 := by
  cases h with
  | inl ht =>
    rw [hf] at ht
    cases ht
  | inr hn =>
    cases hn with
    | intro i =>
      have hi := i.isLt
      omega

/-- Forwarding sees the raw premise before context normalization, fixing its remaining index. -/
theorem incoming_forward_compatibility {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (flag : Nat → Bool) (k j : Nat)
    (hf : flag k = false) :
    P.WP t (pure ())
      (fun _ _ _ _ => (flag k = true ∨ Nonempty (Fin (1 - j))) → j - 1 = 0) G m n := by
  fsym [incoming_raw_or_bound flag k]

/-- A nested leaf still supplies the data argument of its original forward premise. -/
theorem incoming_nested_bound (flag : Nat → Bool) (k j : Nat)
    (h : Nonempty (Fin (if flag k then 0 else 1 - j))) : j - 1 = 0 := by
  rcases h with ⟨i⟩
  have hi := i.isLt
  split at hi <;> omega

theorem incoming_nested_sanity (R : Prop) (flag : Nat → Bool) (k j : Nat)
    (h : R ∧ Nonempty (Fin (if flag k then 0 else 1 - j))) : j - 1 = 0 :=
  incoming_nested_bound flag k j h.2

theorem incoming_nested_forward {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (R : Prop) (flag : Nat → Bool) (k j : Nat)
    (hf : flag k = false) :
    P.WP t (pure ())
      (fun _ _ _ _ => (R ∧ Nonempty (Fin (if flag k then 0 else 1 - j))) → j - 1 = 0)
      G m n := by
  fsym [incoming_nested_bound flag k]

/-- The normalized whole conditional remains available while its original fact is split. -/
theorem incoming_conditional_whole {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (A B : Prop) (flag : Nat → Bool) (k : Nat)
    (hf : flag k = false) :
    P.WP t (pure ()) (fun _ _ _ _ => (if flag k then A else B) → B) G m n := by
  fsym

structure IncomingTagged (b : Bool) (R : Prop) : Prop where
  holds : R

/-- Normalization retains the whole indexed structure, in addition to its projected fields. -/
theorem incoming_tagged_whole {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (R : Prop) (flag : Nat → Bool) (k : Nat)
    (hf : flag k = false) :
    P.WP t (pure ()) (fun _ _ _ _ => IncomingTagged (flag k) R → IncomingTagged false R)
      G m n := by
  fsym

/-- Each raw branch substitutes its own data in the retained normalized evidence. -/
theorem incoming_normalized_branch_lifetime {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (x : Nat) (R : Nat → Prop)
    (flag : Nat → Bool) (k : Nat) (hf : flag k = false) :
    P.WP t (pure ())
      (fun _ _ _ _ =>
        ((x = 0 ∧ flag k = false ∧ R x) ∨ (x = 1 ∧ flag k = false ∧ R x)) → R x)
      G m n := by
  fsym

/-- A normalized whole equation may simplify a raw leaf to True; its data substitution
still runs before the caller continues. This inspects the goal, not just eventual solvability. -/
theorem incoming_normalized_equation_substitution (flag y : Bool) (hf : flag = false)
    (h : if flag then True else y = false) (R : Bool → Prop) (hr : R false) : R y := by
  run_tac withRunCaches do
    let g ← getMainGoal
    let h := (← getLocalDeclFromUserName `h).fvarId
    let gs ← wpHyp g h #[]
    if gs.isEmpty then
      throwError "incoming_normalized_equation_substitution: no surviving goal"
    for g in gs do
      g.withContext do
        -- Raw conditional replacement reintroduces later locals, including R.
        let r := (← getLocalDeclFromUserName `R).toExpr
        let expected := mkApp r (mkConst ``Bool.false)
        let actual ← instantiateMVars (← g.getType)
        unless actual == expected do
          throwError "incoming_normalized_equation_substitution: expected {expected}, got {actual}"
    replaceMainGoal gs
  all_goals assumption

/-- Duplicate raw equations cannot erase one another before their existing substitution. -/
theorem incoming_sibling_equation_substitution (y : Bool) (h : y = false ∧ y = false)
    (R : Bool → Prop) (hr : R false) : R y := by
  run_tac withRunCaches do
    let g ← getMainGoal
    let h := (← getLocalDeclFromUserName `h).fvarId
    let r := (← getLocalDeclFromUserName `R).toExpr
    let expected := mkApp r (mkConst ``Bool.false)
    let gs ← wpHyp g h #[]
    if gs.isEmpty then
      throwError "incoming_sibling_equation_substitution: no surviving goal"
    for g in gs do
      unless (← g.withContext (instantiateMVars (← g.getType))) == expected do
        throwError "incoming_sibling_equation_substitution: the data was not substituted"
    replaceMainGoal gs
  all_goals assumption

/-- Context equations normalize a blocked left side before data substitution; duplicate
evidence of the raw equation cannot erase that normalization. -/
theorem incoming_blocked_sibling_equation_substitution (flag y : Bool) (hf : flag = false)
    (h : (if flag then true else y) = false ∧ (if flag then true else y) = false)
    (R : Bool → Prop) (hr : R false) : R y := by
  run_tac withRunCaches do
    let g ← getMainGoal
    let h := (← getLocalDeclFromUserName `h).fvarId
    let r := (← getLocalDeclFromUserName `R).toExpr
    let expected := mkApp r (mkConst ``Bool.false)
    let gs ← wpHyp g h #[]
    if gs.isEmpty then
      throwError "incoming_blocked_sibling_equation_substitution: no surviving goal"
    for g in gs do
      unless (← g.withContext (instantiateMVars (← g.getType))) == expected do
        throwError "incoming_blocked_sibling_equation_substitution: the data was not substituted"
    replaceMainGoal gs
  all_goals assumption

/-- Inspect the simplifier result and require that the existing normalization API closes
the goal when a closed bit-vector comparison makes an incoming fact impossible. -/
theorem incoming_false_result (R : Prop) (flag : Bool)
    (h : (1 : BitVec 32) = 0 ∨ false = true ∧ flag = true) : R := by
  run_tac withRunCaches do
    let g ← getMainGoal
    let h := (← getLocalDeclFromUserName `h).fvarId
    let ty ← instantiateMVars (← h.getType)
    let (r, _) ← simp ty (← wpHypCtx #[]) (simprocs := #[← Simp.getSimprocs])
    unless r.expr.isFalse do
      throwError "incoming_false_result: the incoming fact did not simplify to False"
    if (← wpNorm g h #[]).isSome then
      throwError "incoming_false_result: False was retained as an open hypothesis"
    unless ← g.isAssigned do
      throwError "incoming_false_result: the goal was not closed"
    replaceMainGoal []

/-- An already-False premise follows the same closed-goal result, including the no-rewrite path. -/
theorem incoming_false_unchanged (R : Prop) (h : False) : R := by
  run_tac withRunCaches do
    let g ← getMainGoal
    let h := (← getLocalDeclFromUserName `h).fvarId
    if (← wpNorm g h #[]).isSome then
      throwError "incoming_false_unchanged: False was retained as an open hypothesis"
    unless ← g.isAssigned do
      throwError "incoming_false_unchanged: the goal was not closed"
    replaceMainGoal []

/-- An opaque Boolean premise cannot close an unrelated opaque proposition; it also cannot
rewrite itself to True through the context-equation set. -/
theorem incoming_unknown_stays (R : Prop) (flag : Bool) (h : flag = true) : True := by
  run_tac withRunCaches do
    let g ← mkFreshExprSyntheticOpaqueMVar (← getLocalDeclFromUserName `R).toExpr
    let h := (← getLocalDeclFromUserName `h).fvarId
    let some (h', g', _) ← wpNorm g.mvarId! h #[] (fields := true)
      | throwError "incoming_unknown_stays: an unknown Boolean closed the goal"
    if ← g'.isAssigned then
      throwError "incoming_unknown_stays: an unknown Boolean assigned the goal"
    unless (← instantiateMVars (← h'.getType)) == (← h.getType) do
      throwError "incoming_unknown_stays: the premise erased its own equation"
  trivial

/-- A closed nonzero unsigned divisor needs no caller-provided nonzero fact. This is the
same pure-result rule as the symbolic all-width control and the actual translated client. -/
theorem division_unsigned_literal {Tgt γ : Type} (P : Proto Tgt γ) (hpart : P.Partial)
    (t : ThreadId) (G : ThreadId → γ) (m : Mem) (n : Nat) (a : BitVec 32) :
    P.WP t (ConcM.liftMem (StateT.lift (Zig.divTrunc false a 1)))
      (fun r _ _ _ => r = a.udiv 1) G m n := by
  fsym

/-- The generic pure-result rule learns the quotient from a symbolic unsigned run. -/
theorem division_unsigned {Tgt γ : Type} (P : Proto Tgt γ) (hpart : P.Partial)
    (t : ThreadId) (G : ThreadId → γ) (m : Mem) (n : Nat)
    {w : Nat} (a b : BitVec w) (hb : b ≠ 0) :
    P.WP t (ConcM.liftMem (StateT.lift (Zig.divTrunc false a b)))
      (fun r _ _ _ => r = a.udiv b) G m n := by
  fsym

/-- Signed division uses the existing overflow predicate, with no width restriction. -/
theorem division_signed {Tgt γ : Type} (P : Proto Tgt γ) (hpart : P.Partial)
    (t : ThreadId) (G : ThreadId → γ) (m : Mem) (n : Nat)
    {w : Nat} (a b : BitVec w) (hb : b ≠ 0) (ho : a.sdivOverflow b = false) :
    P.WP t (ConcM.liftMem (StateT.lift (Zig.divTrunc true a b)))
      (fun r _ _ _ => r = a.sdiv b) G m n := by
  fsym

/-- The negative controls retain actual illegal outcomes, independently of automation. -/
theorem division_error_outcomes :
    (Zig.divTrunc false (7 : BitVec 32) 0).run = some (.error .illegal) ∧
    (Zig.divTrunc false (0 : BitVec 0) 1).run = some (.error .illegal) ∧
    (Zig.divTrunc true (128 : BitVec 8) 255).run = some (.error .illegal) := by
  decide +kernel

theorem division_unsafe_rejected (G : ThreadId → Nat × Bool) (m : Mem) (n : Nat) : True := by
  fail_if_success
    have : ({ startProto with strict := true }).WP 0
        (ConcM.liftMem (StateT.lift (Zig.divTrunc false (7 : BitVec 32) 0)))
        (fun _ _ _ _ => True) G m n := by fsym
  fail_if_success
    have : ({ startProto with strict := true }).WP 0
        (ConcM.liftMem (StateT.lift (Zig.divTrunc false (0 : BitVec 0) 1)))
        (fun _ _ _ _ => True) G m n := by fsym
  fail_if_success
    have : ({ startProto with strict := true }).WP 0
        (ConcM.liftMem (StateT.lift (Zig.divTrunc true (128 : BitVec 8) 255)))
        (fun _ _ _ _ => True) G m n := by fsym
  trivial

end SepAuto.WP

namespace SepAuto.WP

variable {Tgt γ α : Type} {P : Proto Tgt γ} {t : ThreadId}
  {G : ThreadId → γ} {m : Mem} {n : Nat}

/-- A current local function supplies a quantified post, after its opaque antecedent. -/
theorem local_pi_imp (R B C : Prop) (A : α → Prop)
    (_wrongHead : ∀ u, A u → C) (h : R → ∀ u, A u → B) (hr : R) :
    P.WP t (pure ()) (fun _ _ _ _ => ∀ u, A u → B) G m n := by
  fsym

theorem local_pi_true (B : Prop) (A : α → Prop) (h : True → ∀ u, A u → B) :
    P.WP t (pure ()) (fun _ _ _ _ => ∀ u, A u → B) G m n := by
  fsym

theorem local_pi (B : Prop) (A : α → Prop) (h : ∀ u, A u → B) :
    P.WP t (pure ()) (fun _ _ _ _ => ∀ u, A u → B) G m n := by
  fsym

-- The direct post must not introduce the missing opaque argument itself.
include P t G m n in
theorem local_pi_missing_arg (R B : Prop) (A : α → Prop) (u : α)
    (h : R → ∀ u, A u → B) (hr : R) : True := by
  fail_if_success
    have : P.WP t (pure ()) (fun _ _ _ _ => B) G m n := by fsym
  trivial

include P t G m n in
theorem local_pi_missing_antecedent (R B : Prop) (A : α → Prop) (u : α)
    (h : R → ∀ u, A u → B) (ha : A u) : True := by
  fail_if_success
    have : P.WP t (pure ()) (fun _ _ _ _ => B) G m n := by fsym
  trivial

include P t G m n in
theorem local_self_cycle (B : Prop) (self : B → B) : True := by
  fail_if_success
    have : P.WP t (pure ()) (fun _ _ _ _ => B) G m n := by fsym
  trivial

include P t G m n in
theorem local_mutual_cycle (A B : Prop) (ab : A → B) (ba : B → A) : True := by
  fail_if_success
    have : P.WP t (pure ()) (fun _ _ _ _ => B) G m n := by fsym
  trivial

/-- Failed cyclic candidates leave a later usable function available. -/
theorem local_cycle_then_function (A R B : Prop) (self : B → B)
    (ab : A → B) (ba : B → A) (later : R → B) (hr : R) :
    P.WP t (pure ()) (fun _ _ _ _ => B) G m n := by
  fsym

/-- Equal predicate heads do not authorize unequal conclusion arguments. -/
theorem local_indexed_args (R : Prop) (D : Nat → Prop) (i j : Nat) (hne : i ≠ j)
    (wrong : R → D j) (right : R → D i) (hr : R) :
    P.WP t (pure ()) (fun _ _ _ _ => D i) G m n := by
  fsym

/-- This is logically provable, independently of the deliberately bounded search below. -/
theorem no_cases_kernel (A C R B : Prop) (h : ((A ∨ C) → R) → B)
    (ha : A → R) (hc : C → R) : B :=
  h (fun ac => ac.elim ha hc)

-- Do not supply no_cases_kernel to fsym: a local attempt may not split its new premise.
include P t G m n in
theorem local_no_cases (A C R B : Prop) (h : ((A ∨ C) → R) → B)
    (ha : A → R) (hc : C → R) : True := by
  fail_if_success
    have : P.WP t (pure ()) (fun _ _ _ _ => B) G m n := by fsym
  trivial

/-- The arithmetic version is also provable, but needs the newly introduced case fact. -/
theorem no_arithmetic_cases_kernel (B : Prop) (x y z M c : Nat)
    (h : ((x = y ∨ x = z) → x % M = c) → B) (hzy : z = y) (hmod : y % M = c) : B :=
  h (fun hx => (congrArg (fun v => v % M) (hx.elim id (fun hxz => hxz.trans hzy))).trans hmod)

-- Keep the disjunction inside the attempted function premise, outside the ordinary splitter.
include P t G m n in
theorem local_no_arithmetic_cases (B : Prop) (x y z M c : Nat)
    (h : ((x = y ∨ x = z) → x % M = c) → B) (hzy : z = y) (hmod : y % M = c) : True := by
  fail_if_success
    have : P.WP t (pure ()) (fun _ _ _ _ => B) G m n := by fsym
  trivial

/-- A failed witness choice must not retain normalization of a hypothesis at that choice. -/
theorem local_witness_retry (B Missing : Prop) (D : Nat → Prop) (x : Nat)
    (outer : (∃ i : Nat, (if i = 0 then x = 0 else x = 1) → D i) → B)
    (bad : x + 1 = 1 → Missing → D 0) (good : x + 1 = 2 → D 1) :
    P.WP t (pure ()) (fun _ _ _ _ => B) G m n := by
  fsym

/-- The usable second witness in the rollback control has a direct kernel derivation. -/
theorem witness_retry_kernel (B Missing : Prop) (D : Nat → Prop) (x : Nat)
    (outer : (∃ i : Nat, (if i = 0 then x = 0 else x = 1) → D i) → B)
    (_bad : x + 1 = 1 → Missing → D 0) (good : x + 1 = 2 → D 1) : B := by
  apply outer
  refine ⟨1, ?_⟩
  intro hx
  have hx : x = 1 := by simpa using hx
  exact good (by omega)

/-- Both shared outer constructors must retain a contradiction in the nested sum. -/
theorem nested_ctor_refutation {Tgt γ α β ε : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (Q : Prop) (x : α) (y : β)
    (h : (some (.ok (Sum.inl x)) : Option (Except ε (Sum α β))) =
      some (.ok (Sum.inr y))) :
    P.WP t (pure ()) (fun _ _ _ _ => Q) G m n := by
  fsym

/-- A consistent equality in the same nested branch must not prove an unrelated post. -/
theorem nested_ctor_consistent {Tgt γ α β ε : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (Q : Prop) (x y : α)
    (h : (some (.ok (Sum.inl x)) : Option (Except ε (Sum α β))) =
      some (.ok (Sum.inl y))) : True := by
  fail_if_success
    have : P.WP t (pure ()) (fun _ _ _ _ => Q) G m n := by
      fsym
  trivial

universe u

/-- The applied term has trailing implicit arguments that must be fresh at every rewrite. -/
private theorem applied_reverse_twice (_ : Unit) {α : Type u} {xs : List α} :
    xs.reverse.reverse = xs := List.reverse_reverse xs

/-- One applied simp term rewrites two independent values in the same cached WP context. -/
theorem applied_simp_repeated {Tgt γ α : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (xs ys : List α) :
    P.WP t (pure (xs, ys))
      (fun v _ _ _ => v.1.reverse.reverse = xs ∧ v.2.reverse.reverse = ys) G m n := by
  fsym [applied_reverse_twice ()]

/-- The named-constant simp path continues to generalize its existing binders. -/
theorem named_simp_repeated {Tgt γ α : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (xs ys : List α) :
    P.WP t (pure (xs, ys))
      (fun v _ _ _ => v.1.reverse.reverse = xs ∧ v.2.reverse.reverse = ys) G m n := by
  fsym [List.reverse_reverse]

/-- Generalizing implicit arguments does not establish a different requested result. -/
theorem applied_simp_rejects_wrong_result {Tgt γ α : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (xs ys : List α) (_hne : xs ≠ ys) : True := by
  fail_if_success
    have : P.WP t (pure xs) (fun v _ _ _ => v.reverse.reverse = ys) G m n := by
      fsym [applied_reverse_twice ()]
  trivial

private theorem applied_conditional {Gate Inv : Nat → Prop}
    (hP : ∀ k, Gate k → Inv k) {k : Nat} (hk : Gate k) : Inv k := hP k hk

/-- The same applied conditional proposition is used below two fresh continuation binders. -/
theorem applied_conditional_repeated {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (Gate Inv : Nat → Prop)
    (hP : ∀ k, Gate k → Inv k) :
    P.WP t (pure ()) (fun _ _ _ _ =>
      ∀ i, Gate i → Inv i ∧ ∀ j, Gate j → Inv j) G m n := by
  fsym [applied_conditional hP]

/-- The conditional helper never supplies its missing admission premise. -/
theorem applied_conditional_missing {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (Gate Inv : Nat → Prop)
    (hP : ∀ k, Gate k → Inv k) : True := by
  fail_if_success
    have : P.WP t (pure ()) (fun _ _ _ _ => ∀ k, Inv k) G m n := by
      fsym [applied_conditional hP]
  trivial

/-- Prepared applied proofs follow a substitution even when their data type names its witness. -/
theorem applied_simp_after_substitution {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n k : Nat) (heq : k = m.current)
    (A : (j : Nat) → j = m.current → Type) (xs : List (A k heq)) :
    P.WP t (pure xs) (fun v _ _ _ => v.reverse.reverse = xs) G m n := by
  fsym [applied_reverse_twice (xs := xs) ()]

end SepAuto.WP

/-!
## Mixed assertion witnesses (`assnByHyp`)

Finite matcher controls: per-occurrence equalities, the original whole-context priority, mixed
unknown witnesses by `matchArgs` and a checked `proveEq`, and rollback of refused candidates.
-/

open Zig Zig.FAssn
open Lean Meta Elab Tactic Zig.Auto

namespace SepAuto.WP

/-- The same source term occurs twice, but only the second occurrence changes.
The matcher constructs the assertion equality; no fvar equation normalization runs first. -/
theorem matcher_one_occurrence (tok : Ptr → Nat → FAssn) (p q : Ptr)
    (hpq : p = q) (r : Res) (h : (tok p 1 ⋆ tok p 1) r) :
    (tok p 1 ⋆ tok q 1) r := by
  run_tac withRunCaches do
    let g ← getMainGoal
    let some (X, r) ← assnAt? (← g.getType) | throwError "matcher: not an assertion"
    unless ← assnByHyp g X r do throwError "matcher: lost the second source occurrence"
    unless ← g.isAssigned do throwError "matcher: no assertion proof was constructed"
    replaceMainGoal []

/-- Unknown value witnesses are inferred while two independent pointer equalities are
checked. The identical source occurrences remain distinct resources throughout transport. -/
theorem matcher_duplicate_mixed (tok : Ptr → Nat → FAssn) (s p q : Ptr)
    (hsp : s = p) (hsq : s = q) (r : Res) (h : (tok s 1 ⋆ tok s 1) r) :
    ∃ a b, (tok p a ⋆ tok q b) r := by
  run_tac withRunCaches do
    let tok := (← getLocalDeclFromUserName `tok).toExpr
    let p := (← getLocalDeclFromUserName `p).toExpr
    let q := (← getLocalDeclFromUserName `q).toExpr
    let r := (← getLocalDeclFromUserName `r).toExpr
    let a ← mkFreshExprMVar (mkConst ``Nat)
    let b ← mkFreshExprMVar (mkConst ``Nat)
    let X := mkSep (mkApp2 tok p a) (mkApp2 tok q b)
    let g ← mkFreshExprSyntheticOpaqueMVar (mkApp X r)
    unless ← assnByHyp g.mvarId! X r do throwError "matcher: mixed duplicate atoms refused"
    unless (← instantiateMVars a) == mkNatLit 1 && (← instantiateMVars b) == mkNatLit 1 do
      throwError "matcher: source witnesses were not inferred"
    let target ← (← getMainGoal).getType
    let a ← instantiateMVars a
    let b ← instantiateMVars b
    let innerType := (mkApp target.appArg! a).headBeta
    let inner ← mkAppOptM ``Exists.intro
      #[innerType.getArg! 0, innerType.getArg! 1, b, ← instantiateMVars g]
    let proof ← mkAppOptM ``Exists.intro #[target.getArg! 0, target.getArg! 1, a, inner]
    (← getMainGoal).assign proof
    replaceMainGoal []

/-- A mixed-only earlier local premise must not take the witness from a later old match. -/
theorem matcher_original_context_priority (tok : Ptr → Nat → FAssn) (p q : Ptr)
    (hpq : p = q) (r : Res) (early : tok p 1 r) (later : tok q 2 r) :
    ∃ a, tok q a r := by
  run_tac withRunCaches do
    let tok := (← getLocalDeclFromUserName `tok).toExpr
    let q := (← getLocalDeclFromUserName `q).toExpr
    let r := (← getLocalDeclFromUserName `r).toExpr
    let a ← mkFreshExprMVar (mkConst ``Nat)
    let X := mkApp2 tok q a
    let g ← mkFreshExprSyntheticOpaqueMVar (mkApp X r)
    unless ← assnByHyp g.mvarId! X r do throwError "matcher: original context match refused"
    unless (← instantiateMVars a) == mkNatLit 2 do
      throwError "matcher: mixed hypothesis preempted an old match"
    let target ← (← getMainGoal).getType
    let proof ← mkAppOptM ``Exists.intro
      #[target.getArg! 0, target.getArg! 1, ← instantiateMVars a, ← instantiateMVars g]
    (← getMainGoal).assign proof
    replaceMainGoal []

/-- The original atom search precedes the mixed fallback within a local assertion too. -/
theorem matcher_original_atom_priority (tok : Ptr → Nat → FAssn) (p q : Ptr)
    (hpq : p = q) (r : Res) (h : (tok p 1 ⋆ tok q 2) r) :
    ∃ a b, (tok q a ⋆ tok p b) r := by
  run_tac withRunCaches do
    let tok := (← getLocalDeclFromUserName `tok).toExpr
    let p := (← getLocalDeclFromUserName `p).toExpr
    let q := (← getLocalDeclFromUserName `q).toExpr
    let r := (← getLocalDeclFromUserName `r).toExpr
    let a ← mkFreshExprMVar (mkConst ``Nat)
    let b ← mkFreshExprMVar (mkConst ``Nat)
    let X := mkSep (mkApp2 tok q a) (mkApp2 tok p b)
    let g ← mkFreshExprSyntheticOpaqueMVar (mkApp X r)
    unless ← assnByHyp g.mvarId! X r do throwError "matcher: original atom match refused"
    unless (← instantiateMVars a) == mkNatLit 2 && (← instantiateMVars b) == mkNatLit 1 do
      throwError "matcher: mixed atom preempted an old match"
    let target ← (← getMainGoal).getType
    let a ← instantiateMVars a
    let b ← instantiateMVars b
    let innerType := (mkApp target.appArg! a).headBeta
    let inner ← mkAppOptM ``Exists.intro
      #[innerType.getArg! 0, innerType.getArg! 1, b, ← instantiateMVars g]
    let proof ← mkAppOptM ``Exists.intro #[target.getArg! 0, target.getArg! 1, a, inner]
    (← getMainGoal).assign proof
    replaceMainGoal []

/-- Counter's second index is k+1 for arbitrary initial k; the equality to1 uses hk.
In the real client hk comes from start0_facts, never from an invented memory seed. -/
theorem matcher_counter_initial_index (tok : Ptr → Nat → Array Byte → FAssn)
    (k A : Nat) (bs : Array Byte) (hk : k = 0) (r : Res)
    (h : tok ⟨some (k + 1), 0⟩ A bs r) :
    ∃ A' bs', tok ⟨some 1, 0⟩ A' bs' r := by
  run_tac withRunCaches do
    let tok := (← getLocalDeclFromUserName `tok).toExpr
    let r := (← getLocalDeclFromUserName `r).toExpr
    let bs := (← getLocalDeclFromUserName `bs).toExpr
    let A := (← getLocalDeclFromUserName `A).toExpr
    let p ← Term.elabTerm (← `(term| (⟨some 1, 0⟩ : Ptr))) none
    let addr ← mkFreshExprMVar (mkConst ``Nat)
    let bytes ← mkFreshExprMVar (← inferType bs)
    let X := mkAppN tok #[p, addr, bytes]
    let g ← mkFreshExprSyntheticOpaqueMVar (mkApp X r)
    unless ← assnByHyp g.mvarId! X r do throwError "matcher: initial index equation not used"
    unless (← instantiateMVars addr) == A && (← instantiateMVars bytes) == bs do
      throwError "matcher: address/byte witnesses were changed"
    let target ← (← getMainGoal).getType
    let addr ← instantiateMVars addr
    let bytes ← instantiateMVars bytes
    let innerType := (mkApp target.appArg! addr).headBeta
    let inner ← mkAppOptM ``Exists.intro
      #[innerType.getArg! 0, innerType.getArg! 1, bytes, ← instantiateMVars g]
    let proof ← mkAppOptM ``Exists.intro #[target.getArg! 0, target.getArg! 1, addr, inner]
    (← getMainGoal).assign proof
    replaceMainGoal []

/-- A failed pointer equality must not retain inferred address/byte witnesses or a proof.
The second call checks that refusal did not poison the same run's later assertion match. -/
theorem matcher_unknown_pointer_rollback (tok : Ptr → Nat → Array Byte → FAssn)
    (p q : Ptr) (A : Nat) (bs : Array Byte) (r : Res) (h : tok p A bs r) : True := by
  run_tac withRunCaches do
    let tok := (← getLocalDeclFromUserName `tok).toExpr
    let p := (← getLocalDeclFromUserName `p).toExpr
    let q := (← getLocalDeclFromUserName `q).toExpr
    let r := (← getLocalDeclFromUserName `r).toExpr
    let bs := (← getLocalDeclFromUserName `bs).toExpr
    let addr ← mkFreshExprMVar (mkConst ``Nat)
    let bytes ← mkFreshExprMVar (← inferType bs)
    let X := mkAppN tok #[q, addr, bytes]
    let g ← mkFreshExprSyntheticOpaqueMVar (mkApp X r)
    if ← assnByHyp g.mvarId! X r then throwError "matcher: unknown pointer accepted"
    if (← addr.mvarId!.isAssigned) || (← bytes.mvarId!.isAssigned) ||
        (← g.mvarId!.isAssigned) then
      throwError "matcher: refused atom retained an assignment"
    let c ← caches
    unless (← c.hyp.get).isEmpty && (← c.disch.get).isEmpty &&
        (← c.facts.get).isEmpty && (← c.probe.get).isEmpty && (← c.detFail.get).isEmpty &&
        (← c.dischFail.get).isEmpty do
      throwError "matcher: refused atom retained speculative arithmetic state"
    let Y := mkAppN tok #[p, addr, bytes]
    let next ← mkFreshExprSyntheticOpaqueMVar (mkApp Y r)
    unless ← assnByHyp next.mvarId! Y r do throwError "matcher: refusal poisoned a later match"
    unless ← next.mvarId!.isAssigned do throwError "matcher: later assertion has no proof"
  trivial

/-- A failed first mixed candidate must not fix the witnesses of the later valid candidate. -/
theorem matcher_candidate_rollback (tok : Ptr → Nat → Array Byte → FAssn)
    (bad good q : Ptr) (hgood : good = q) (badBytes goodBytes : Array Byte) (r : Res)
    (h : (tok bad 1 badBytes ⋆ tok good 2 goodBytes) r) :
    ∃ A bs, (tok q A bs ⋆ tok bad 1 badBytes) r := by
  run_tac withRunCaches do
    let tok := (← getLocalDeclFromUserName `tok).toExpr
    let bad := (← getLocalDeclFromUserName `bad).toExpr
    let q := (← getLocalDeclFromUserName `q).toExpr
    let badBytes := (← getLocalDeclFromUserName `badBytes).toExpr
    let goodBytes := (← getLocalDeclFromUserName `goodBytes).toExpr
    let r := (← getLocalDeclFromUserName `r).toExpr
    let addr ← mkFreshExprMVar (mkConst ``Nat)
    let bytes ← mkFreshExprMVar (← inferType goodBytes)
    let X := mkSep (mkAppN tok #[q, addr, bytes])
      (mkAppN tok #[bad, mkNatLit 1, badBytes])
    let g ← mkFreshExprSyntheticOpaqueMVar (mkApp X r)
    unless ← assnByHyp g.mvarId! X r do throwError "matcher: later mixed candidate refused"
    unless (← instantiateMVars addr) == mkNatLit 2 &&
        (← instantiateMVars bytes) == goodBytes do
      throwError "matcher: refused candidate's witnesses escaped rollback"
    let target ← (← getMainGoal).getType
    let addr ← instantiateMVars addr
    let bytes ← instantiateMVars bytes
    let innerType := (mkApp target.appArg! addr).headBeta
    let inner ← mkAppOptM ``Exists.intro
      #[innerType.getArg! 0, innerType.getArg! 1, bytes, ← instantiateMVars g]
    let proof ← mkAppOptM ``Exists.intro #[target.getArg! 0, target.getArg! 1, addr, inner]
    (← getMainGoal).assign proof
    replaceMainGoal []

/-- A known wrong byte payload is not replaced by inferred witnesses or pointer equalities. -/
theorem matcher_wrong_bytes_refusal (tok : Ptr → Nat → Array Byte → FAssn)
    (p : Ptr) (A : Nat) (bs cs : Array Byte) (hne : bs ≠ cs) (r : Res)
    (h : tok p A bs r) : True := by
  run_tac withRunCaches do
    let tok := (← getLocalDeclFromUserName `tok).toExpr
    let p := (← getLocalDeclFromUserName `p).toExpr
    let cs := (← getLocalDeclFromUserName `cs).toExpr
    let r := (← getLocalDeclFromUserName `r).toExpr
    let addr ← mkFreshExprMVar (mkConst ``Nat)
    let X := mkAppN tok #[p, addr, cs]
    let g ← mkFreshExprSyntheticOpaqueMVar (mkApp X r)
    if ← assnByHyp g.mvarId! X r then throwError "matcher: known wrong bytes accepted"
    if (← addr.mvarId!.isAssigned) || (← g.mvarId!.isAssigned) then
      throwError "matcher: wrong-byte refusal retained an assignment"
  trivial

/-- A known address argument cannot be changed merely because other arguments match. -/
theorem matcher_wrong_address_refusal (tok : Ptr → Nat → Array Byte → FAssn)
    (p : Ptr) (A : Nat) (bs : Array Byte) (r : Res) (h : tok p A bs r) : True := by
  run_tac withRunCaches do
    let tok := (← getLocalDeclFromUserName `tok).toExpr
    let p := (← getLocalDeclFromUserName `p).toExpr
    let A := (← getLocalDeclFromUserName `A).toExpr
    let bs := (← getLocalDeclFromUserName `bs).toExpr
    let r := (← getLocalDeclFromUserName `r).toExpr
    let wrong := mkApp2 (mkConst ``Nat.add) A (mkNatLit 1)
    let X := mkAppN tok #[p, wrong, bs]
    let g ← mkFreshExprSyntheticOpaqueMVar (mkApp X r)
    if ← assnByHyp g.mvarId! X r then throwError "matcher: wrong known address accepted"
    if ← g.mvarId!.isAssigned then throwError "matcher: wrong-address refusal assigned a proof"
  trivial

/-- A proof about one resource is never transported to an unrelated resource. -/
theorem matcher_resource_refusal (tok : Ptr → Nat → FAssn) (p : Ptr)
    (r other : Res) (h : tok p 1 r) : True := by
  run_tac withRunCaches do
    let tok := (← getLocalDeclFromUserName `tok).toExpr
    let p := (← getLocalDeclFromUserName `p).toExpr
    let other := (← getLocalDeclFromUserName `other).toExpr
    let X := mkApp2 tok p (mkNatLit 1)
    let g ← mkFreshExprSyntheticOpaqueMVar (mkApp X other)
    if ← assnByHyp g.mvarId! X other then throwError "matcher: unrelated resource accepted"
    if ← g.mvarId!.isAssigned then throwError "matcher: wrong-resource refusal assigned a proof"
  trivial

/-- Two source occurrences cannot discharge three target occurrences. -/
theorem matcher_multiplicity_refusal (tok : Ptr → Nat → FAssn) (p : Ptr)
    (r : Res) (h : (tok p 1 ⋆ tok p 1) r) : True := by
  run_tac withRunCaches do
    let tok := (← getLocalDeclFromUserName `tok).toExpr
    let p := (← getLocalDeclFromUserName `p).toExpr
    let r := (← getLocalDeclFromUserName `r).toExpr
    let atom := mkApp2 tok p (mkNatLit 1)
    let X := mkSep atom (mkSep atom atom)
    let g ← mkFreshExprSyntheticOpaqueMVar (mkApp X r)
    if ← assnByHyp g.mvarId! X r then throwError "matcher: source occurrence was duplicated"
    if ← g.mvarId!.isAssigned then throwError "matcher: multiplicity refusal assigned a proof"
  trivial

end SepAuto.WP

namespace SepAuto.WP

open Lean Meta Elab Tactic Zig.Auto

/-- Positive equations may determine fields inside an application, rather than a bare
unknown endpoint. Inspect the existing atomic path before any broader side search. -/
theorem atomic_equation_fields (α β : Type) (a : α) (b : β) : True := by
  run_tac withRunCaches do
    let a := (← getLocalDeclFromUserName `a).toExpr
    let b := (← getLocalDeclFromUserName `b).toExpr
    let x ← mkFreshExprMVar (← inferType a)
    let y ← mkFreshExprMVar (← inferType b)
    let left ← mkAppM ``Prod.mk #[a, b]
    let right ← mkAppM ``Prod.mk #[x, y]
    let target ← mkEq left right
    let proof ← mkFreshExprSyntheticOpaqueMVar target
    unless (← wpAtom proof.mvarId! #[] #[] 4 (noCases := true)).isEmpty do
      throwError "atomic_equation_fields: constructor fields remained unresolved"
    unless (← instantiateMVars x) == a && (← instantiateMVars y) == b do
      throwError "atomic_equation_fields: fields did not take the exact values"
    let proof ← instantiateMVars proof
    if proof.hasExprMVar then throwError "atomic_equation_fields: proof has unknowns"
    checkWithKernel (← mkExpectedTypeHint proof (← instantiateMVars target))
  trivial

/-- A later disagreement must undo an earlier field assignment, so a subsequent positive
equation can choose the actual value. No opaque proposition or False is discharged. -/
theorem atomic_equation_field_rollback : True := by
  run_tac withRunCaches do
    let x ← mkFreshExprMVar (mkConst ``Nat)
    let left ← mkAppM ``Prod.mk #[x, mkNatLit 0]
    let wrong ← mkAppM ``Prod.mk #[mkNatLit 7, mkNatLit 1]
    let target ← mkEq left wrong
    let proof ← mkFreshExprSyntheticOpaqueMVar target
    let rest ← wpAtom proof.mvarId! #[] #[] 4 (noCases := true)
    unless rest == [proof.mvarId!] && !(← proof.mvarId!.isAssigned) &&
        !(← x.mvarId!.isAssigned) do
      throwError "atomic_equation_field_rollback: failed equality changed its inputs"
    let right ← mkAppM ``Prod.mk #[mkNatLit 9, mkNatLit 0]
    let target ← mkEq left right
    let proof ← mkFreshExprSyntheticOpaqueMVar target
    unless (← wpAtom proof.mvarId! #[] #[] 4 (noCases := true)).isEmpty do
      throwError "atomic_equation_field_rollback: later valid equality did not close"
    unless (← instantiateMVars x) == mkNatLit 9 do
      throwError "atomic_equation_field_rollback: failed choice contaminated the retry"
    let proof ← instantiateMVars proof
    if proof.hasExprMVar then throwError "atomic_equation_field_rollback: proof has unknowns"
    checkWithKernel (← mkExpectedTypeHint proof (← instantiateMVars target))
  trivial

/-- The public WP post uses the same constructor equation with fresh fields. -/
theorem equation_fields_post {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n a b : Nat) :
    P.WP t (pure ()) (fun _ _ _ _ => ∃ x y : Nat, (x, y) = (a, b)) G m n := by
  fsym

/-- A non-injective function. -/
def parity (n : Nat) : Nat := n % 2

/-- Unification fixes unknowns through constructors only: `parity ?v = parity a` does not commit
`?v := a` (a later fact may fix another value), nor does a constructor field under it. -/
theorem equation_fields_constructors_only (a b : Nat) : True := by
  run_tac do
    let a := (← getLocalDeclFromUserName `a).toExpr
    let b := (← getLocalDeclFromUserName `b).toExpr
    let v ← mkFreshExprMVar (mkConst ``Nat)
    let pair (x y : Expr) := mkAppM ``Prod.mk #[x, y]
    unless ← eqFixesUnknowns (← pair v b) (← pair a b) do
      throwError "equation_fields_constructors_only: constructor fields refused"
    let par (x : Expr) := mkApp (mkConst ``SepAuto.WP.parity) x
    if ← eqFixesUnknowns (par v) (par a) then
      throwError "equation_fields_constructors_only: a non-injective function accepted"
    if ← eqFixesUnknowns (← pair (par v) b) (← pair (par a) b) then
      throwError "equation_fields_constructors_only: a function under a constructor accepted"
  trivial

/-- A ghost value with a field (a thread's part at its join, `gJoin rp`). -/
def tagged (n : Nat) : Nat × Nat := (n, 0)

/-- A ghost value whose field goes through a non-injective function. -/
def taggedPar (n : Nat) : Nat × Nat := (parity n, 0)

/-- A ghost value whose value drops a parameter (`q`). -/
def taggedDrop (n _q : Nat) : Nat × Nat := (n, 0)

/-- A definition whose value is a constructor's application is compared by that value:
`tagged ?v = tagged a` fixes `?v := a` (`wpAtom` closes it), but not through a function inside
the value (`taggedPar ?v = taggedPar a`), nor an argument the value drops
(`taggedDrop a ?q = taggedDrop a b` leaves `?q` open). -/
theorem equation_fields_definition (a b : Nat) : True := by
  run_tac withRunCaches do
    let a := (← getLocalDeclFromUserName `a).toExpr
    let b := (← getLocalDeclFromUserName `b).toExpr
    let v ← mkFreshExprMVar (mkConst ``Nat)
    let tag (x : Expr) := mkApp (mkConst ``SepAuto.WP.tagged) x
    let tagPar (x : Expr) := mkApp (mkConst ``SepAuto.WP.taggedPar) x
    if ← eqFixesUnknowns (tagPar v) (tagPar a) then
      throwError "equation_fields_definition: a function inside a definition's value accepted"
    let drop (x y : Expr) := mkApp2 (mkConst ``SepAuto.WP.taggedDrop) x y
    let q ← mkFreshExprMVar (mkConst ``Nat)
    if ← eqFixesUnknowns (drop a q) (drop a b) then
      throwError "equation_fields_definition: an argument the value drops accepted"
    let target ← mkEq (tag v) (tag a)
    let proof ← mkFreshExprSyntheticOpaqueMVar target
    unless (← wpAtom proof.mvarId! #[] #[] 4 (noCases := true)).isEmpty do
      throwError "equation_fields_definition: the definition's field remained unresolved"
    unless (← instantiateMVars v) == a do
      throwError "equation_fields_definition: the field did not get the value"
    let proof ← instantiateMVars proof
    if proof.hasExprMVar then throwError "equation_fields_definition: proof unknowns"
    checkWithKernel (← mkExpectedTypeHint proof (← instantiateMVars target))
  trivial

end SepAuto.WP

namespace SepAuto.WP

/-- **Two rules on one command, told apart by a closed premise** (`wpWalk`, ledger
wp-rule-first-match): the first unifies, but its premise `A` is not provable; the second applies
completely and is taken. The first is not applied with `A` left. -/
theorem rule_complete_first {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId) (x : ConcM Tgt Nat)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (A B : Prop) (hB : B)
    (r1 : ∀ Q G m n, A → Q 1 G m n → P.WP t x Q G m n)
    (r2 : ∀ Q G m n, B → Q 2 G m n → P.WP t x Q G m n) :
    P.WP t x (fun v _ _ _ => v = 2) G m n := by
  fsym [r1, r2]

/-- A fact that `fsym` does not prove: no hypothesis has it. -/
structure Hidden : Prop where
  intro ::

/-- … and with no rule that applies completely, the first one that failed only at its side
goals is applied with them left (`Hidden`), not a later one (whose `A` nothing proves). -/
theorem rule_partial_last {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId) (x : ConcM Tgt Nat)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (A : Prop)
    (r1 : ∀ Q G m n, Hidden → Q 1 G m n → P.WP t x Q G m n)
    (r2 : ∀ Q G m n, A → Q 1 G m n → P.WP t x Q G m n) :
    P.WP t x (fun v _ _ _ => v = 1) G m n := by
  fsym [r1, r2]
  guard_target =ₛ Hidden
  exact .intro

/-- **A fact that an earlier substitution renamed** (`wpEntry`, ledger wp-entry-renamed-hyp):
`hc` substitutes `u` and reintroduces `hu` under a new local; `hu` is still split, and each case
walks with its literal thread. -/
theorem entry_renamed_hyp {Tgt γ : Type} (P : Proto Tgt γ) (x : ConcM Tgt Nat)
    (Q : Nat → (ThreadId → γ) → Mem → Nat → Prop) (G : ThreadId → γ) (m : Mem) (n : Nat)
    (u : ThreadId) (hc : m.current = u) (hu : u = 1 ∨ u = 2)
    (r1 : P.WP 1 x Q G m n) (r2 : P.WP 2 x Q G m n) :
    P.WP u x Q G m n := by
  fsym [r1, r2]

/-- A thread's end state: a flag and a fact. -/
def Ended (f : Nat → Nat) (S : Nat → Prop) (g : Nat) : Prop := f g = 0 ∧ S g

/-- **A conjunction's first part fixed wrongly by a fact** (`wpGoal`): `Ended f S ?g` takes `hb`
(the newest fact `f _ = 0`, another thread's) and leaves `S b` and `I b`; the second part first
takes `I a`, and `Ended f S a` follows (`Threadsync.WG.ThreadWaitGroupCode.finish_wp`'s `K.P.fin ?g ∧ K.P.inv …`
once its invariant is split at entry). -/
theorem and_second_first {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ)
    (m : Mem) (n : Nat) (f : Nat → Nat) (S I : Nat → Prop) (a b : Nat) (hI : I a) (hS : S a)
    (ha : f a = 0) (hb : f b = 0) :
    P.WP t (pure ()) (fun _ _ _ _ => ∃ g, Ended f S g ∧ I g) G m n := by
  fsym

end SepAuto.WP

namespace SepAuto.WP

/-- A value that a user definition computes (a decode of bytes, `U32At` of
`Proofs/Atomics/StackInv.lean`). -/
def decoded (x : Nat) : Option Nat := (none : Option Nat).map (· + x)

open Lean Meta Elab Tactic Zig.Auto in
/-- **The unreachable-case check reads hypotheses reducibly** (`refute`, ledger
wp-contradiction-whnf): a clash of constructors that only unfolding `decoded` shows is not
looked for (Lean's `contradiction` reduces each hypothesis and each side of an equation with
`whnfD`: 3 to 5 s per decoded fact of a symbolic memory); the same clash stated is found. -/
theorem refute_reducible (x : Nat) (h : decoded x = some 0) (h' : (none : Option Nat) = some x) :
    True := by
  run_tac do
    let goal := fun (drop : Name) => do
      let g ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
      g.mvarId!.clear (← getLocalDeclFromUserName drop).fvarId
    if ← refute (← goal `h') then throwError "refute_reducible: `decoded` unfolded"
    unless ← refute (← goal `h) do throwError "refute_reducible: the stated clash not found"
  trivial

/-- In a walk: the `∃` of the post and its side goal `False` (`2 = 1` simplified) with the fact
about `decoded x` in the context (the walk of a pusher of `StackCode`). -/
theorem refute_walk {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ)
    (m : Mem) (n x : Nat) (R : Nat → Prop) (h : decoded x = some 0) (hR : R 2) :
    P.WP t (pure ()) (fun _ _ _ _ => ∃ v, (v = 1 ∨ v = 2) ∧ R v) G m n := by
  fsym

/-- … and still closes a case whose hypotheses clash (`False`, constructors, `p` and `¬p`). -/
theorem refute_cases {Tgt γ : Type} (P : Proto Tgt γ) (t : ThreadId) (G : ThreadId → γ)
    (m : Mem) (n : Nat) (R : Nat → Prop) (o : Option Nat) :
    (o = none → o = some 1 → P.WP t (pure ()) (fun _ _ _ _ => ∃ v, R v) G m n) ∧
    (R 0 → ¬R 0 → P.WP t (pure ()) (fun _ _ _ _ => ∃ v, R v ∧ v = 1) G m n) := by
  constructor <;> intros <;> fsym

end SepAuto.WP

namespace SepAuto.WP

/-! ### Raw memory steps in partial correctness (`WP.liftMem_native`, ledger errok-native)

A step over memory that the invariant describes directly (no `FOwned`) may throw only an error at
which the native program stops (`Proto.ErrOk`, audit soundness-2026-10-14 S4). The walk proves it
from the library's outcome facts (`alloc_native`, `store_native`, `load_native_of_decode`, …),
their premises from the context's facts; a step whose error may be `.unspecified` is not walked. -/

/-- An allocation, a store, a free: their errors stop the native program (`alloc_native`,
`store_native`, `free_native`), and their runs keep the threads. -/
theorem raw_steps {Tgt γ : Type} (P : Proto Tgt γ) (hs : P.strict = false) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) :
    P.WP t (ConcM.liftMem (alloc .heap 4 4) >>= fun q =>
        ConcM.liftMem (store (α := BitVec 32) 4 q 7) >>= fun _ =>
        ConcM.liftMem (free q))
      (fun _ _ m' _ => m'.current = m.current ∧ m'.threads = m.threads) G m n := by
  fsym

/-- A load of bytes that the context says encode a word: `load_native_of_decode`, whose `Decodes`
premise follows from them (`Decodes.of_curBytes`, the word's size `enc_size_bv32`). -/
theorem raw_load {Tgt γ : Type} (P : Proto Tgt γ) (hs : P.strict = false) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat)
    (hb : curBytes m 2 0 4 = Enc.encode (7 : BitVec 32)) :
    P.WP t (ConcM.liftMem (load (BitVec 32) 4 ⟨some 2, 0⟩))
      (fun _ _ m' _ => m'.current = m.current) G m n := by
  fsym [@Decodes.of_curBytes, Auto.enc_size_bv32]

/-- **Fails closed**: a step that throws `.unspecified` (the native program goes on with some
value) is not walked; no rule approves its error. -/
theorem raw_unspecified {Tgt γ : Type} (P : Proto Tgt γ) (hs : P.strict = false) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) : True := by
  fail_if_success
    have : P.WP t (ConcM.liftMem (throw .unspecified : MemM Unit)) (fun _ _ _ _ => True) G m n := by
      fsym
  trivial

/-- **Fails closed**: a load whose bytes the context does not describe may throw `.unspecified`
(bytes that do not decode): `load_native_of_decode`'s premise is not met, so the walk stops. -/
theorem raw_load_unknown {Tgt γ : Type} (P : Proto Tgt γ) (hs : P.strict = false) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) (hb : curBytes m 3 0 4 = Enc.encode (7 : BitVec 32)) :
    True := by
  fail_if_success
    have : P.WP t (ConcM.liftMem (load (BitVec 32) 4 ⟨some 2, 0⟩)) (fun _ _ _ _ => True) G m n := by
      fsym [@Decodes.of_curBytes, Auto.enc_size_bv32]
  trivial

/-- **Fails closed**: in a strict protocol (total correctness) no error is allowed, so the
partial rule does not apply. -/
theorem raw_strict {Tgt γ : Type} (P : Proto Tgt γ) (hs : P.strict = true) (t : ThreadId)
    (G : ThreadId → γ) (m : Mem) (n : Nat) : True := by
  fail_if_success
    have : P.WP t (ConcM.liftMem (store (α := BitVec 32) 4 ⟨some 2, 0⟩ 7))
        (fun _ _ _ _ => True) G m n := by
      fsym
  trivial

end SepAuto.WP
