import ZigLean.Sep.Sync.WordPtr
import ZigLean.Sep.Sync.Words
import ZigLean.Sep.Thread.ThreadCall

/-!
# Programs whose threads pass resources through atomic words

A thread writes a word and leaves a resource with the write; a thread that knows the write takes the
resource: a release store publishes a pointer and what it points to, and the acquire load that reads
the pointer gives them to its thread. The rules are stated once, for every word of 4 or 8 bytes and
every type of its values (an integer; a pointer or an optional pointer in a word of 8 bytes), every
resource, every number of threads and words, and every order of the loads and stores.

- `Views`: what the threads know of the words. `H i` are the writes of word `i`, oldest first, each with
  the view that it **released**; `vw t i` is how many of them are known to have happened before thread
  `t`; `P` names the writes `(i, j)` whose resource nobody took yet (they are **pending**).
- `ViewWords ι X`: the words, the types of their values, a thread's client state `X`, the client's
  relation `R` between the threads' states, the views and the thread table, the resource `Q i a` of a
  write of `a` at word `i`, and the fixed rest `Y` (e.g. an extent that pins the words' block).
- `ViewWords.Inv`: the invariant. The parts are `Words.Rest`; the views are true of the words' writes
  (`Fits`): a write that a thread, or a write's released view, knows is below the thread's clock, or
  the write's release clock.
- **The ops**: `loadPtr_wp`, `load_wp`: a load reads some write that is not older than what the thread
  knows, and an acquire load learns the view that the write released. `storePtr_wp`, `store_wp`: a
  store by a thread that knows every write of the word appends its write and leaves `Q i a`; a release
  store releases the thread's view, a weaker one releases nothing.
- **Take** (`take`, no step): a thread that knows a pending write takes its resource.
- **A thread's own code**: `step_wp`, a thread triple on its part; `call_wp`, a call of a concurrent
  function by its `CTriple` on the part (an allocator's entry: `CAllocSpec`); `eupd`, `move`.
- **The threads**: `spawn` (the child knows what its parent knows), `join_wp` (the parent learns what the
  child knew), `start`, and `finish`, by which thread 0 takes the words back as plain memory.

A relaxed store releases nothing, so a load that reads it gives no resource. Not covered: RMWs, a store
by a thread that does not know every write of its word, and that two relaxed loads of one thread read
the writes in order (`vw` counts what happened before the thread, not what it read). The words may hold
any value type, but a program accesses each word as one kind only.

The rules hold of every protocol `P` with the invariant (`hP`) and no turn cost.
-/

namespace Zig

open FAssn Conc Conc.Proto

/-! ## The native facts of a load and a store, at a word of any discipline -/

namespace Conc.Word

variable {n nb : Nat} {W : Word n nb} {α : Type} [Enc α] {m : Mem} {t c : Nat} {ord : AtomicOrder}

/-- A weaker value clause. -/
theorem Ok.val_mono {A : ThreadId → Prop} {D : (VClock → Prop) → ALoc → Prop}
    {DV DV' : Array Byte → Prop} (hw : W.Ok m A D DV) (h : ∀ bs, DV bs → DV' bs) : W.Ok m A D DV' :=
  ⟨hw.blk, hw.only, fun i l hl =>
    let ⟨h1, h2, h3, h4, h5⟩ := hw.loc i l hl
    ⟨h1, h2, h3, h4, fun j hj => h _ (h5 j hj)⟩, hw.wfp, h _ hw.val, hw.plain⟩

private theorem Ok.loadPtr_facts (hw : W.Ok m (fun _ => True) ALoc.Any (EncVal α)) (hn : n = 64)
    (hc : m.current = t) (ht : t < m.threads.size) (hcs : m.clocks.size = m.threads.size)
    (hcr : c < loadCount 64 ord 8 W.ptr m ∨ loadCount 64 ord 8 W.ptr m = 0 ∧ c = 0) :
    (∀ e, ((atomicLoadPtrAt α c ord 8 W.ptr).run m).run ≠ some (.error e)) ∧
      ∀ v m', ((atomicLoadPtrAt α c ord 8 W.ptr).run m).run = some (.ok (v, m')) →
        (∃ j, j < (W.hist m).size ∧ (W.hist m)[j]!.Dec v ∧ Floor (W.hist m) (m.clocks[t]!) j ∧
          (ord.isAcq = true → VClock.le (W.hist m)[j]!.relClock (m'.clocks[t]!) = true)) ∧
        W.hist m' = W.hist m ∧ W.Ok m' (fun _ => True) ALoc.Any (EncVal α) ∧ RestStep W.In m m' ∧
        ∀ hF : Heap, (∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none) → FStepIn hF m m' := by
  obtain rfl : nb = 8 := by rcases W.n_ok with ⟨h, -⟩ | ⟨-, h⟩ <;> omega
  subst hn
  have hlt : m.current < m.threads.size := by rw [hc]; exact ht
  refine ⟨hw.loadPtr_noErr hlt trivial hcs hcr, fun v m' hr => ?_⟩
  obtain ⟨j, h1, h2, h3, h4, h5, h6⟩ := hw.loadPtr_native hc ht hcs hr
  exact ⟨⟨j, h1, h2, h3, h4⟩, h5, h6, loadPtr_rest hw (by rw [hcs]; exact hlt) hr,
    fun _ hF => loadPtr_fstep hw (by rw [hcs]; exact hlt) hF hr⟩

private theorem Ok.storePtr_facts [LawfulEnc α] {a : α}
    (hw : W.Ok m (fun _ => True) ALoc.Any (EncVal α)) (hn : n = 64) (hsz : (Enc.encode a).size = 8)
    (hc : m.current = t) (ht : t < m.threads.size) (hcs : m.clocks.size = m.threads.size)
    (hl : W.Last m)
    (hcr : c < storeCount 64 ord 8 W.ptr m ∨ storeCount 64 ord 8 W.ptr m = 0 ∧ c = 0) :
    (∀ e, ((atomicStorePtrAt c ord 8 W.ptr a).run m).run ≠ some (.error e)) ∧
      ∀ x m', ((atomicStorePtrAt c ord 8 W.ptr a).run m).run = some (.ok (x, m')) →
        (∃ e : Entry, W.hist m' = (W.hist m).push e ∧ e.Dec a ∧ e.clock = m'.clocks[t]! ∧
          e.relClock = if ord.isRel then m'.clocks[t]! else #[]) ∧
        W.Ok m' (fun _ => True) ALoc.Any (EncVal α) ∧ RestStep W.In m m' ∧
        ∀ hF : Heap, (∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none) → FStepIn hF m m' := by
  obtain rfl : nb = 8 := by rcases W.n_ok with ⟨h, -⟩ | ⟨-, h⟩ <;> omega
  subst hn
  have hlt : m.current < m.threads.size := by rw [hc]; exact ht
  refine ⟨hw.storePtr_noErr hlt trivial hcs hcr, fun x m' hr => ?_⟩
  obtain ⟨h1, h2, -⟩ := hw.storePtr_native hsz hc ht trivial hcs hl (fun _ _ _ _ => trivial) hr
  exact ⟨⟨_, h2, storePtrEnt_enc, rfl, rfl⟩, h1, storePtr_rest hsz hw (by rw [hcs]; exact hlt) hl hr,
    fun _ hF => storePtr_fstep hw (by rw [hcs]; exact hlt) hl hF hr⟩

private theorem Ok.load_facts {toV : BitVec n → α}
    (hw : W.Ok m (fun _ => True) ALoc.Any (EncVal α)) (h1 : ∀ a, ∃ v, toV v = a)
    (h2 : ∀ bs v, (intOfBytes n bs).run = some (.ok v) ↔
      (Enc.decode bs : Result α).run = some (.ok (toV v)))
    (hc : m.current = t) (ht : t < m.threads.size) (hcs : m.clocks.size = m.threads.size)
    (hcr : c < loadCount n ord nb W.ptr m ∨ loadCount n ord nb W.ptr m = 0 ∧ c = 0) :
    (∀ e, ((atomicLoadAt c ord nb W.ptr : MemM (BitVec n)).run m).run ≠ some (.error e)) ∧
      ∀ v m', ((atomicLoadAt c ord nb W.ptr : MemM (BitVec n)).run m).run = some (.ok (v, m')) →
        (∃ j, j < (W.hist m).size ∧ (W.hist m)[j]!.Dec (toV v) ∧
          Floor (W.hist m) (m.clocks[t]!) j ∧
          (ord.isAcq = true → VClock.le (W.hist m)[j]!.relClock (m'.clocks[t]!) = true)) ∧
        W.hist m' = W.hist m ∧ W.Ok m' (fun _ => True) ALoc.Any (EncVal α) ∧ RestStep W.In m m' ∧
        ∀ hF : Heap, (∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none) → FStepIn hF m m' := by
  have hlt : m.current < m.threads.size := by rw [hc]; exact ht
  have hw' : W.Ok m (fun _ => True) ALoc.Any := hw.val_mono fun bs ⟨a, ha⟩ =>
    let ⟨v, hv⟩ := h1 a; ⟨v, (h2 bs v).mpr (by rw [hv]; exact ha)⟩
  refine ⟨hw'.load_noErr_native hlt trivial hcs hcr, fun v m' hr => ?_⟩
  obtain ⟨j, h3, h4, h5, h6, h7, h8⟩ := hw.load_native hc ht hcs hr
  exact ⟨⟨j, h3, (h2 _ v).mp h4, h5, h6⟩, h7, h8, atomicLoad_rest hw (by rw [hcs]; exact hlt) hr,
    fun _ hF => atomicLoad_fstep hw (by rw [hcs]; exact hlt) hF hr⟩

private theorem Ok.store_facts {toV : BitVec n → α} {b : BitVec n}
    (hw : W.Ok m (fun _ => True) ALoc.Any (EncVal α))
    (h2 : ∀ bs v, (intOfBytes n bs).run = some (.ok v) ↔
      (Enc.decode bs : Result α).run = some (.ok (toV v)))
    (hc : m.current = t) (ht : t < m.threads.size) (hcs : m.clocks.size = m.threads.size)
    (hl : W.Last m)
    (hcr : c < storeCount n ord nb W.ptr m ∨ storeCount n ord nb W.ptr m = 0 ∧ c = 0) :
    (∀ e, ((atomicStoreAt c ord nb W.ptr b).run m).run ≠ some (.error e)) ∧
      ∀ x m', ((atomicStoreAt c ord nb W.ptr b).run m).run = some (.ok (x, m')) →
        (∃ e : Entry, W.hist m' = (W.hist m).push e ∧ e.Dec (toV b) ∧ e.clock = m'.clocks[t]! ∧
          e.relClock = if ord.isRel then m'.clocks[t]! else #[]) ∧
        W.Ok m' (fun _ => True) ALoc.Any (EncVal α) ∧ RestStep W.In m m' ∧
        ∀ hF : Heap, (∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none) → FStepIn hF m m' := by
  have hlt : m.current < m.threads.size := by rw [hc]; exact ht
  have hdec := (h2 _ b).mp (W.enc_val b)
  refine ⟨hw.store_noErr_native hlt trivial hcs hcr, fun x m' hr => ?_⟩
  obtain ⟨-, h3, h4⟩ := hw.storeD_native hc ht trivial hcs hl (fun _ _ _ _ => trivial) ⟨_, hdec⟩ hr
  have hend := hw.storeEnd (ord := ord) hl
  exact ⟨⟨_, h4, hdec, rfl, rfl⟩, h3, atomicStoreD_rest hw (by rw [hcs]; exact hlt) hend hr,
    fun _ hF => atomicStoreD_fstep hw (by rw [hcs]; exact hlt) hend hF hr⟩

end Conc.Word

/-! ## The views -/

/-- **What the threads know of the words** (module doc). -/
structure Views (ι : Type) (α : ι → Type) where
  /-- The writes of a word, oldest first: the value, and the view that the write released. -/
  H : (i : ι) → List (α i × (ι → Nat))
  /-- How many writes of a word are known to have happened before a thread. -/
  vw : ThreadId → ι → Nat
  /-- The writes whose resource nobody took yet. -/
  P : List (ι × Nat)

namespace Views

variable {ι : Type} {α : ι → Type}

/-- At the start each word has one write, which everybody knows. -/
def start (a : (i : ι) → α i) : Views ι α := ⟨fun i => [(a i, fun _ => 0)], fun _ _ => 1, []⟩

/-- Thread `t` learns the view `v`. -/
def learn (z : Views ι α) (t : ThreadId) (v : ι → Nat) : Views ι α :=
  { z with vw := upd z.vw t fun i => Nat.max (z.vw t i) (v i) }

/-- The child `c` of `t` knows what `t` knows. -/
def fork (z : Views ι α) (t c : ThreadId) : Views ι α := { z with vw := upd z.vw c (z.vw t) }

variable [DecidableEq ι]

/-- `t`'s view after its store at `i`: it knows its own write too. -/
def after (z : Views ι α) (t : ThreadId) (i : ι) : ι → Nat :=
  fun j => if j = i then (z.H i).length + 1 else z.vw t j

/-- The writes with one more at word `i`. -/
def pushH (H : (i : ι) → List (α i × (ι → Nat))) (i : ι) (e : α i × (ι → Nat)) :
    (i : ι) → List (α i × (ι → Nat)) :=
  Words.setV H i (H i ++ [e])

@[simp] theorem pushH_self {H : (i : ι) → List (α i × (ι → Nat))} {i : ι} {e : α i × (ι → Nat)} :
    pushH H i e i = H i ++ [e] := Words.setV_self _

theorem pushH_ne {H : (i : ι) → List (α i × (ι → Nat))} {i j : ι} {e : α i × (ι → Nat)}
    (h : j ≠ i) : pushH H i e j = H j := Words.setV_ne _ h

/-- `t` stores `a` at word `i` and leaves a resource with the write; `rel`: a release store, which
releases `t`'s view. -/
def store (z : Views ι α) (t : ThreadId) (i : ι) (a : α i) (rel : Bool) : Views ι α where
  H := pushH z.H i (a, if rel then z.after t i else fun _ => 0)
  vw := upd z.vw t (z.after t i)
  P := (i, (z.H i).length) :: z.P

/-- The resource of the write `p` was taken. -/
def took (z : Views ι α) (p : ι × Nat) : Views ι α := { z with P := z.P.erase p }

end Views

/-! ## The protocol -/

/-- **A program's shared words of any type** (module doc). -/
structure ViewWords (ι X : Type) extends Words ι where
  /-- The type of a word's values. -/
  α : ι → Type
  enc : (i : ι) → Enc (α i)
  /-- The client's relation: the threads' states, the views, the thread table. -/
  R : (ThreadId → X) → Views ι α → Array ThreadRec → Prop
  /-- The states of a thread that runs. -/
  live : X → Prop
  /-- A thread that runs exists, and no joiner has its part (`Conc.joinedB`). -/
  live_ok : ∀ {Y z T u}, R Y z T → live (Y u) →
    u < T.size ∧ (u ≠ 0 → (T[u]?).map (fun r => r.joined && !r.released) = some false)
  /-- The resource that a write of a value leaves at a word. -/
  Q : (i : ι) → α i → FAssn
  /-- The rest beside the words, e.g. an extent that pins the words' block. -/
  Y : FAssn

namespace ViewWords

variable {ι X : Type} (S : ViewWords ι X)

instance (i : ι) : Enc (S.α i) := S.enc i

/-- A word's bytes, and each of its writes, decode at its type. -/
abbrev DV (i : ι) : Array Byte → Prop := Conc.Word.EncVal (S.α i)

/-- **The views are true of the words' writes** (module doc). -/
structure Fits (z : Views ι S.α) (m : Mem) : Prop where
  size : ∀ i, ((S.W i).hist m).size = (z.H i).length
  dec : ∀ (i : ι) (j : Nat) (a : S.α i) (v : ι → Nat), (z.H i)[j]? = some (a, v) →
    ((S.W i).hist m)[j]!.Dec a
  rel : ∀ (i : ι) (j : Nat) (a : S.α i) (v : ι → Nat), (z.H i)[j]? = some (a, v) →
    ∀ (i' : ι) (k : Nat), k < v i' → k < (z.H i').length ∧
      VClock.le ((S.W i').hist m)[k]!.clock ((S.W i).hist m)[j]!.relClock = true
  view : ∀ (t : ThreadId) (i : ι) (k : Nat), k < z.vw t i → k < (z.H i).length ∧
    VClock.le ((S.W i).hist m)[k]!.clock (m.clocks[t]!) = true

/-- The pending resources, each with the clock of its write. -/
def pend (m : Mem) (L : List ((ι × Nat) × Res)) : List (Res × VClock) :=
  L.map fun q => (q.2, ((S.W q.1.1).hist m)[q.1.2]!.clock)

/-- **The invariant** (module doc). -/
def Inv (G : ThreadId → Res × X) (m : Mem) : Prop :=
  ∃ (rY : Res) (z : Views ι S.α) (L : List ((ι × Nat) × Res)), S.Y rY ∧
    S.Rest ALoc.Any S.DV rY (S.pend m L) (Words.own G m) m ∧ S.Fits z m ∧ z.P = L.map (·.1) ∧
    (∀ q ∈ L, ∃ a v, (z.H q.1.1)[q.1.2]? = some (a, v) ∧ S.Q q.1.1 a q.2) ∧
    S.R (fun u => (G u).2) z m.threads

variable {S}

/-! ### The views' facts through a step -/

namespace Fits

variable {z : Views ι S.α} {m m' : Mem} {t c : ThreadId}

/-- The writes stay and no clock goes down. -/
theorem mono (h : S.Fits z m) (hh : ∀ i, (S.W i).hist m' = (S.W i).hist m)
    (hcl : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true) : S.Fits z m' where
  size i := by rw [hh]; exact h.size i
  dec i j a v hj := by rw [hh]; exact h.dec i j a v hj
  rel i j a v hj i' k hk := by rw [hh, hh]; exact h.rel i j a v hj i' k hk
  view u i k hk := by
    rw [hh]; exact ⟨(h.view u i k hk).1, VClock.le_trans (h.view u i k hk).2 (hcl u)⟩

/-- `t` learns a view that is true of its clock. -/
theorem learn {v : ι → Nat} (h : S.Fits z m) (hv : ∀ i k, k < v i → k < (z.H i).length ∧
    VClock.le ((S.W i).hist m)[k]!.clock (m.clocks[t]!) = true) : S.Fits (z.learn t v) m where
  size := h.size
  dec := h.dec
  rel := h.rel
  view u i k hk := by
    by_cases e : u = t
    · subst e
      simp only [Views.learn, upd_self] at hk
      unfold Nat.max at hk
      rcases Nat.lt_or_ge k (z.vw u i) with h' | h'
      · exact h.view u i k h'
      · exact hv i k (by omega)
    · simp only [Views.learn, upd_ne _ _ e] at hk
      exact h.view u i k hk

/-- The child `c` of `t`, whose clock is above `t`'s. -/
theorem fork (h : S.Fits z m) (hh : ∀ i, (S.W i).hist m' = (S.W i).hist m)
    (hcl : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hc : VClock.le (m.clocks[t]!) (m'.clocks[c]!) = true) : S.Fits (z.fork t c) m' where
  size := (h.mono hh hcl).size
  dec := (h.mono hh hcl).dec
  rel := (h.mono hh hcl).rel
  view u i k hk := by
    by_cases e : u = c
    · subst e
      simp only [Views.fork, upd_self] at hk
      rw [hh]; exact ⟨(h.view t i k hk).1, VClock.le_trans (h.view t i k hk).2 hc⟩
    · simp only [Views.fork, upd_ne _ _ e] at hk
      exact (h.mono hh hcl).view u i k hk

variable [DecidableEq ι]

/-- `t`, which knows every write of word `i`, appends its write. -/
theorem store {i : ι} {a : S.α i} {rel : Bool} {e : Conc.Word.Entry} (h : S.Fits z m)
    (hi : (S.W i).hist m' = ((S.W i).hist m).push e)
    (hoth : ∀ j, j ≠ i → (S.W j).hist m' = (S.W j).hist m)
    (hcl : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hall : z.vw t i = (z.H i).length) (hd : e.Dec a) (hck : e.clock = m'.clocks[t]!)
    (hrk : e.relClock = if rel then m'.clocks[t]! else #[]) :
    S.Fits (z.store t i a rel) m' ∧ ((S.W i).hist m')[(z.H i).length]! = e ∧
      ∀ i' k, k < (z.H i').length → ((S.W i').hist m')[k]! = ((S.W i').hist m)[k]! := by
  have hnew : ((S.W i).hist m')[(z.H i).length]! = e := by
    rw [hi, ← h.size i]; exact Conc.Word.get_push_eq
  -- the old writes stay where they are
  have hold : ∀ i' k, k < (z.H i').length → ((S.W i').hist m')[k]! = ((S.W i').hist m)[k]! :=
    fun i' k hk => by
      by_cases e' : i' = i
      · subst e'; rw [hi]; exact Conc.Word.get_push_lt (by rw [h.size]; exact hk)
      · rw [hoth i' e']
  have hlen : ∀ i' k, k < (z.H i').length →
      k < (Views.pushH z.H i (a, if rel then z.after t i else fun _ => 0) i').length :=
    fun i' k hk => by
      by_cases e' : i' = i
      · subst e'; rw [Views.pushH_self, List.length_append]; exact Nat.lt_add_right _ hk
      · rw [Views.pushH_ne e']; exact hk
  -- `t` knows its write and what it knew before
  have hview : ∀ i' k, k < z.after t i i' →
      k < (Views.pushH z.H i (a, if rel then z.after t i else fun _ => 0) i').length ∧
        VClock.le ((S.W i').hist m')[k]!.clock (m'.clocks[t]!) = true := fun i' k hk => by
    have old : k < z.vw t i' → _ := fun hk =>
      have h1 := h.view t i' k hk
      (⟨hlen i' k h1.1, by rw [hold i' k h1.1]; exact VClock.le_trans h1.2 (hcl t)⟩ :
        k < (Views.pushH z.H i (a, if rel then z.after t i else fun _ => 0) i').length ∧
          VClock.le ((S.W i').hist m')[k]!.clock (m'.clocks[t]!) = true)
    unfold Views.after at hk
    split at hk
    · rename_i e'; subst e'
      rcases Nat.lt_or_ge k (z.H i').length with hk' | hk'
      · exact old (by rw [hall]; exact hk')
      · obtain rfl : k = (z.H i').length := by omega
        refine ⟨by rw [Views.pushH_self, List.length_append]; exact Nat.lt_succ_self _, ?_⟩
        rw [hnew, hck]; exact VClock.le_refl _
    · exact old hk
  -- an entry is an old one or the new one
  have hent : ∀ i' j b v, (Views.pushH z.H i (a, if rel then z.after t i else fun _ => 0) i')[j]? =
      some (b, v) → (z.H i')[j]? = some (b, v) ∨ ∃ e' : i = i', j = (z.H i).length ∧
        b = e' ▸ a ∧ v = if rel then z.after t i else fun _ => 0 := fun i' j b v hj => by
    by_cases e' : i' = i
    · subst e'
      rw [Views.pushH_self] at hj
      rcases Nat.lt_or_ge j (z.H i').length with hk | hk
      · rw [List.getElem?_append_left hk] at hj; exact .inl hj
      · rw [List.getElem?_append_right hk] at hj
        obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hj
        have : j - (z.H i').length = 0 := by simpa using h1
        simp only [this, List.getElem_cons_zero, Prod.mk.injEq] at h2
        exact .inr ⟨rfl, by omega, h2.1.symm, h2.2.symm⟩
    · rw [Views.pushH_ne e'] at hj; exact .inl hj
  refine ⟨⟨fun i' => ?_, fun i' j b v hj => ?_, fun i' j b v hj i₂ k hk => ?_, fun u i' k hk => ?_⟩,
    hnew, hold⟩
  · by_cases e' : i' = i
    · subst e'
      simp only [Views.store, Views.pushH_self, hi, Array.size_push, List.length_append, h.size]; rfl
    · simp only [Views.store, Views.pushH_ne e']; rw [hoth i' e']; exact h.size i'
  · rcases hent i' j b v hj with hj | ⟨rfl, rfl, rfl, -⟩
    · rw [hold i' j (List.getElem?_eq_some_iff.mp hj).1]; exact h.dec i' j b v hj
    · rw [hnew]; exact hd
  · rcases hent i' j b v hj with hj | ⟨rfl, rfl, -, rfl⟩
    · have h1 := h.rel i' j b v hj i₂ k hk
      rw [hold i' j (List.getElem?_eq_some_iff.mp hj).1, hold i₂ k h1.1]
      exact ⟨hlen i₂ k h1.1, h1.2⟩
    · rw [hnew, hrk]
      cases rel
      · exact absurd hk (Nat.not_lt_zero _)
      · exact hview i₂ k hk
  · by_cases e' : u = t
    · subst e'
      simp only [Views.store, upd_self] at hk
      exact hview i' k hk
    · simp only [Views.store, upd_ne _ _ e'] at hk
      have h1 := h.view u i' k hk
      rw [hold i' k h1.1]
      exact ⟨hlen i' k h1.1, VClock.le_trans h1.2 (hcl u)⟩

end Fits

/-- The pending resources' clocks are those of writes that stay. -/
theorem pend_congr {m m' : Mem} {L : List ((ι × Nat) × Res)}
    (h : ∀ q ∈ L, ((S.W q.1.1).hist m')[q.1.2]! = ((S.W q.1.1).hist m)[q.1.2]!) :
    S.pend m' L = S.pend m L :=
  List.map_congr_left fun q hq => by rw [h q hq]

variable {G : ThreadId → Res × X} {m m' : Mem} {t : ThreadId} {r : Res} {x : X}

namespace Inv

/-- A thread that runs exists and was not joined. -/
theorem live (hi : S.Inv G m) {u : ThreadId} (hl : S.live (G u).2) :
    u < m.threads.size ∧ joinedB m u = false := by
  obtain ⟨_, _, _, -, -, -, -, -, hR⟩ := hi
  exact Words.live_of (S.live_ok hR hl)

/-- The client's relation, at the views. -/
theorem rel (hi : S.Inv G m) : ∃ z, S.R (fun u => (G u).2) z m.threads :=
  let ⟨_, z, _, _, _, _, _, _, hR⟩ := hi; ⟨z, hR⟩

theorem csize (hi : S.Inv G m) : m.clocks.size = m.threads.size :=
  let ⟨_, _, _, _, hr, _⟩ := hi; hr.csize

/-- The invariant reads no current thread. -/
theorem stop (hi : S.Inv G m) (t : ThreadId) : S.Inv G { m with current := t } := by
  obtain ⟨rY, z, L, hY, hr, hf, h⟩ := hi
  exact ⟨rY, z, L, hY, hr.stop t, hf.mono (fun _ => rfl) fun _ => VClock.le_refl _, h⟩

/-- The invariant reads no `errno` cell. -/
theorem changeErrnoOf (hi : S.Inv G m) (t : ThreadId) : S.Inv G (m.changeErrnoOf t) := by
  obtain ⟨rY, z, L, hY, hr, hf, h⟩ := hi
  obtain ⟨hr', hh⟩ := hr.changeErrnoOf t
  have hp : S.pend (m.changeErrnoOf t) L = S.pend m L := pend_congr fun q _ => by rw [hh]
  obtain ⟨_, _, e⟩ := m.changeErrnoOf_eq t
  rw [e] at hr' hh hp ⊢
  exact ⟨rY, z, L, hY, by rw [hp]; exact hr', hf.mono hh fun _ => VClock.le_refl _, h⟩

/-- **A step of `t` on its part**, which keeps the words' writes: what the steps of `Words.Rest` give,
put together. -/
private theorem of_step {r' rY : Res} {z : Views ι S.α} {L : List ((ι × Nat) × Res)}
    (ht : t < m.threads.size ∧ joinedB m t = false) (hth : m'.threads = m.threads)
    (hcl : ∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true)
    (hh : ∀ i, (S.W i).hist m' = (S.W i).hist m) (hY : S.Y rY)
    (hr : S.Rest ALoc.Any S.DV rY (S.pend m L) (upd (Words.own (upd G t (r, x)) m) t r') m')
    (hf : S.Fits z m) (h : z.P = L.map (·.1) ∧
      (∀ q ∈ L, ∃ a v, (z.H q.1.1)[q.1.2]? = some (a, v) ∧ S.Q q.1.1 a q.2) ∧
      S.R (fun u => (upd G t (r, x) u).2) z m.threads) : S.Inv (upd G t (r', x)) m' := by
  refine ⟨rY, z, L, hY, ?_, hf.mono hh hcl, h.1, h.2.1, ?_⟩
  · rw [Words.own_congr hth, Words.own_upd ht, pend_congr (m := m) fun q _ => by rw [hh]]
    rwa [Words.own_upd ht, upd_upd] at hr
  · have := h.2.2
    rw [upd_snd] at this ⊢; rw [hth]; exact this

end Inv

/-- A spawn in the protocol may change the spawner's `errno`. -/
theorem errnoStable {Tgt : Type} {P : Proto Tgt (Res × X)} (hP : P.inv = S.Inv) : P.ErrnoStable where
  keeps t G m _ hi := by
    rw [hP] at hi ⊢
    rw [← Mem.changeErrnoOf_self]
    exact (hi.stop t).changeErrnoOf t

/-! ## The ops -/

section Ops

variable {Tgt σ β : Type} {P : Proto Tgt (Res × X)} {s : σ} {n : Nat} [DecidableEq ι]

/-- **A load at word `i`**, of any kind: `hop` is what its memory step does at a valid word (the native
facts of a load), `val` reads its result at the word's type. -/
private theorem load_op (hP : P.inv = S.Inv) (hcost : P.cost = none) (i : ι) (ord : AtomicOrder)
    {count : Mem → Nat} {f : Nat → MemM β} (val : β → S.α i) (x' : S.α i → Nat → X) (hl : S.live x)
    (hi : P.inv (upd G t (r, x)) m)
    (hop : ∀ m₁, m₁.current = t → t < m₁.threads.size → m₁.clocks.size = m₁.threads.size →
      (S.W i).Ok m₁ (fun _ => True) ALoc.Any (S.DV i) →
      ∀ c, (c < count m₁ ∨ count m₁ = 0 ∧ c = 0) →
        (∀ e, ((f c).run m₁).run ≠ some (.error e)) ∧
        ∀ b m', ((f c).run m₁).run = some (.ok (b, m')) →
          (∃ j, j < ((S.W i).hist m₁).size ∧ ((S.W i).hist m₁)[j]!.Dec (val b) ∧
            Conc.Word.Floor ((S.W i).hist m₁) (m₁.clocks[t]!) j ∧
            (ord.isAcq = true → VClock.le ((S.W i).hist m₁)[j]!.relClock (m'.clocks[t]!) = true)) ∧
          (S.W i).hist m' = (S.W i).hist m₁ ∧ (S.W i).Ok m' (fun _ => True) ALoc.Any (S.DV i) ∧
          RestStep (S.W i).In m₁ m' ∧
          ∀ hF : Heap, (∀ x, (S.W i).o ≤ x → x < (S.W i).o + S.bytes i → hF ((S.W i).b, x) = none) →
            FStepIn hF m₁ m')
    (hR : ∀ Y z T j a v, Y t = x → S.R Y z T → (z.H i)[j]? = some (a, v) → z.vw t i ≤ j + 1 →
      S.R (upd Y t (x' a j)) (if ord.isAcq then z.learn t v else z) T)
    {Q' : β × σ → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' b j, n = k + 1 → m'.current = t → P.inv (upd G₁ t (r, x' (val b) j)) m' →
      Q' (b, s) G₁ m' k) :
    P.WP t ((Zig.pickC count >>= fun c => Zig.callMC (f c) : CM Tgt σ β).run s) Q' G m n := by
  refine WP.pickC_callMC (fun k hk => ⟨_, hi, fun G₁ m₁ hg hi₁ ht c hc => ?_⟩) hcost
  rw [hP] at hi₁
  have hi₂ : S.Inv (upd G₁ t (r, x)) { m₁ with current := t } := by
    rw [← hg, upd_same]; exact hi₁.stop t
  have htl := hi₂.live (u := t) (by rw [upd_self]; exact hl)
  obtain ⟨rY, z, L, hY, hr, hf, hLP, hQ, hRz⟩ := hi₂
  obtain ⟨herr, hok⟩ := hop { m₁ with current := t } rfl ht hr.csize (hr.ok i) c hc
  refine WP.callMC (fun e he => (herr e he).elim) (fun b m' hrun => ?_) fun _ => .inr hcost
  obtain ⟨⟨j, hj, hd, hfl, hacq⟩, hhist, hokw, hrest, hfr⟩ := hok b m' hrun
  have hfs := hfr (fun _ => none) fun _ _ _ => rfl
  obtain ⟨hr', hoth⟩ := hr.wordStep htl.2 hokw hrest hfr
  have hh : ∀ i', (S.W i').hist m' = (S.W i').hist { m₁ with current := t } := fun i' => by
    by_cases e : i' = i
    · subst e; exact hhist
    · exact hoth i' e
  -- the write that it read, with the value that it returns
  have hjl : j < (z.H i).length := by rw [← hf.size]; exact hj
  obtain ⟨⟨a, v⟩, hav⟩ : ∃ q, (z.H i)[j]? = some q := ⟨_, List.getElem?_eq_getElem hjl⟩
  obtain rfl : a = val b := (hf.dec i j a v hav).inj hd
  have hvw : z.vw t i ≤ j + 1 := by
    rcases Nat.eq_zero_or_pos (z.vw t i) with e | e
    · omega
    · have h1 := hf.view t i (z.vw t i - 1) (by omega)
      have := hfl _ (by rw [hf.size]; exact h1.1) h1.2
      omega
  have hf' := hf.mono hh hrest.clocks
  refine ⟨by rw [hrest.threads], h k G₁ m' b j hk hfs.current ?_⟩
  rw [hP]
  refine ⟨rY, if ord.isAcq then z.learn t v else z, L, hY, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Words.own_congr hrest.threads, Words.own_state (x := x),
      pend_congr (m := { m₁ with current := t }) fun q _ => by rw [hh]]
    exact hr'
  · split
    · rename_i hac
      refine hf'.learn fun i' k hk => ?_
      have h1 := hf'.rel i j _ v hav i' k hk
      refine ⟨h1.1, VClock.le_trans h1.2 ?_⟩
      rw [hhist]; exact hacq hac
    · exact hf'
  · split <;> exact hLP
  · split <;> exact hQ
  · rw [upd_snd, hrest.threads]
    rw [upd_snd] at hRz
    have := hR _ z _ j _ v (upd_self _ _ _) hRz hav hvw
    rwa [upd_upd] at this

/-- **A store at word `i`**, of any kind, by a thread that knows each of its writes. -/
private theorem store_op (hP : P.inv = S.Inv) (hcost : P.cost = none) (i : ι) (ord : AtomicOrder)
    {count : Mem → Nat} {f : Nat → MemM Unit} (a : S.α i) (x' : X) {Pa A : FAssn} (hl : S.live x)
    (hi : P.inv (upd G t (r, x)) m) (hpa : Pa r) (hu : EUpd Pa (A ⋆ S.Q i a))
    (hop : ∀ m₁, m₁.current = t → t < m₁.threads.size → m₁.clocks.size = m₁.threads.size →
      (S.W i).Ok m₁ (fun _ => True) ALoc.Any (S.DV i) → (S.W i).Last m₁ →
      ∀ c, (c < count m₁ ∨ count m₁ = 0 ∧ c = 0) →
        (∀ e, ((f c).run m₁).run ≠ some (.error e)) ∧
        ∀ b m', ((f c).run m₁).run = some (.ok (b, m')) →
          (∃ e : Conc.Word.Entry, (S.W i).hist m' = ((S.W i).hist m₁).push e ∧ e.Dec a ∧
            e.clock = m'.clocks[t]! ∧ e.relClock = if ord.isRel then m'.clocks[t]! else #[]) ∧
          (S.W i).Ok m' (fun _ => True) ALoc.Any (S.DV i) ∧ RestStep (S.W i).In m₁ m' ∧
          ∀ hF : Heap, (∀ x, (S.W i).o ≤ x → x < (S.W i).o + S.bytes i → hF ((S.W i).b, x) = none) →
            FStepIn hF m₁ m')
    (hR : ∀ Y z T, Y t = x → S.R Y z T → z.vw t i = (z.H i).length ∧
      S.R (upd Y t x') (z.store t i a ord.isRel) T)
    {Q' : Unit × σ → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' r', n = k + 1 → m'.current = t → A r' → P.inv (upd G₁ t (r', x')) m' →
      Q' ((), s) G₁ m' k) :
    P.WP t ((Zig.pickC count >>= fun c => Zig.callMC (f c) : CM Tgt σ Unit).run s) Q' G m n := by
  refine WP.pickC_callMC (fun k hk => ⟨_, hi, fun G₁ m₁ hg hi₁ ht c hc => ?_⟩) hcost
  rw [hP] at hi₁
  have hi₂ : S.Inv (upd G₁ t (r, x)) { m₁ with current := t } := by
    rw [← hg, upd_same]; exact hi₁.stop t
  have htl := hi₂.live (u := t) (by rw [upd_self]; exact hl)
  obtain ⟨rY, z, L, hY, hr, hf, hLP, hQ, hRz⟩ := hi₂
  rw [upd_snd] at hRz
  obtain ⟨hall, hR'⟩ := hR _ z _ (upd_self _ _ _) hRz
  rw [upd_upd] at hR'
  -- the thread knows the newest write
  have hlast : (S.W i).Last { m₁ with current := t } := by
    unfold Conc.Word.Last
    rcases Nat.eq_zero_or_pos (z.H i).length with e | e
    · rw [getElem!_neg _ _ (by rw [hf.size, e]; omega)]; exact VClock.le_default _
    · rw [hf.size]; exact (hf.view t i _ (by rw [hall]; omega)).2
  -- the resource is split off before the op, and left in the rest after it
  obtain ⟨_, ⟨rA, rQ, hd, rfl, hA, hQa⟩, hr₁⟩ :=
    hr.eupd rfl htl (show Pa _ by rw [Words.own_live htl, upd_self]; exact hpa) hu
  obtain ⟨herr, hok⟩ := hop { m₁ with current := t } rfl ht hr.csize (hr.ok i) hlast c hc
  refine WP.callMC (fun e he => (herr e he).elim) (fun b m' hrun => ?_) fun _ => .inr hcost
  obtain ⟨⟨e, hhist, hed, hck, hrk⟩, hokw, hrest, hfr⟩ := hok b m' hrun
  have hfs := hfr (fun _ => none) fun _ _ _ => rfl
  obtain ⟨hr₂, hoth⟩ := hr₁.wordStep htl.2 hokw hrest hfr
  have hr₃ := hr₂.give (by rw [hrest.threads]; exact ht) (upd_self _ _ _) hd
  rw [upd_upd] at hr₃
  obtain ⟨hf', hnew, hold⟩ := hf.store hhist hoth hrest.clocks hall hed hck hrk
  have hQlt : ∀ q ∈ L, q.1.2 < (z.H q.1.1).length := fun q hq =>
    let ⟨_, _, h1, _⟩ := hQ q hq; (List.getElem?_eq_some_iff.mp h1).1
  refine ⟨by rw [hrest.threads], h k G₁ m' rA hk hfs.current hA ?_⟩
  rw [hP]
  refine ⟨rY, z.store t i a ord.isRel, ((i, (z.H i).length), rQ) :: L, hY, ?_, hf', ?_, ?_, ?_⟩
  · have e₁ : Words.own (upd G₁ t (rA, x')) m' =
        upd (Words.own (upd G₁ t (r, x)) { m₁ with current := t }) t rA := by
      rw [Words.own_congr hrest.threads, Words.own_upd htl, Words.own_upd htl, upd_upd]
    have e₂ : S.pend m' (((i, (z.H i).length), rQ) :: L) =
        (rQ, m'.clocks[t]!) :: S.pend { m₁ with current := t } L := by
      show (rQ, _) :: S.pend m' L = _
      rw [hnew, hck, pend_congr fun q hq => hold _ _ (hQlt q hq)]
    rw [e₁, e₂]; exact hr₃
  · show _ :: z.P = _
    rw [hLP]; rfl
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨a, _, by
        show (Views.pushH z.H i _ i)[(z.H i).length]? = _
        rw [Views.pushH_self, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl, hQa⟩
    · obtain ⟨b, v, h1, h2⟩ := hQ q hq
      refine ⟨b, v, ?_, h2⟩
      show (Views.pushH z.H i _ q.1.1)[q.1.2]? = _
      by_cases e' : q.1.1 = i
      · have hlt := hQlt q hq
        obtain ⟨⟨i', j'⟩, rq⟩ := q
        obtain rfl : i' = i := e'
        rw [Views.pushH_self, List.getElem?_append_left hlt]; exact h1
      · rw [Views.pushH_ne e']; exact h1
  · rw [upd_snd, hrest.threads]; exact hR'

/-! ### A pointer word -/

/-- **A pointer load** at word `i`, of any order (`S.α i` is `Ptr` or `Option Ptr`): it reads a write `j`
that is not older than what `t` knows, and an acquire load learns the view `v` that it released. -/
theorem loadPtr_wp (hP : P.inv = S.Inv) (hcost : P.cost = none) (i : ι) (hn : S.bits i = 64)
    {p : Ptr} (hp : p = (S.W i).ptr) {ord : AtomicOrder} (x' : S.α i → Nat → X) (hl : S.live x)
    (hi : P.inv (upd G t (r, x)) m)
    (hR : ∀ Y z T j a v, Y t = x → S.R Y z T → (z.H i)[j]? = some (a, v) → z.vw t i ≤ j + 1 →
      S.R (upd Y t (x' a j)) (if ord.isAcq then z.learn t v else z) T)
    {Q' : S.α i × σ → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' a j, n = k + 1 → m'.current = t → P.inv (upd G₁ t (r, x' a j)) m' →
      Q' (a, s) G₁ m' k) :
    P.WP t ((atomicLoadPtrC (S.α i) ord 8 p : CM Tgt σ (S.α i)).run s) Q' G m n := by
  subst hp
  exact load_op hP hcost i ord (val := id) x' hl hi
    (fun m₁ hc ht hcs hw c hcr => hw.loadPtr_facts hn hc ht hcs hcr) hR h

/-- **A pointer store** at word `i`, of any order, by a thread that knows every write of the word: it
leaves `Q i a`, split off its part (`hu`, a view shift). -/
theorem storePtr_wp (hP : P.inv = S.Inv) (hcost : P.cost = none) (i : ι) (hn : S.bits i = 64)
    [LawfulEnc (S.α i)] {p : Ptr} (hp : p = (S.W i).ptr) {ord : AtomicOrder} {a : S.α i}
    (hsz : (Enc.encode a).size = 8) (x' : X) {Pa A : FAssn} (hl : S.live x)
    (hi : P.inv (upd G t (r, x)) m) (hpa : Pa r) (hu : EUpd Pa (A ⋆ S.Q i a))
    (hR : ∀ Y z T, Y t = x → S.R Y z T → z.vw t i = (z.H i).length ∧
      S.R (upd Y t x') (z.store t i a ord.isRel) T)
    {Q' : Unit × σ → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' r', n = k + 1 → m'.current = t → A r' → P.inv (upd G₁ t (r', x')) m' →
      Q' ((), s) G₁ m' k) :
    P.WP t ((atomicStorePtrC ord 8 p a : CM Tgt σ Unit).run s) Q' G m n := by
  subst hp
  exact store_op hP hcost i ord a x' hl hi hpa hu
    (fun m₁ hc ht hcs hw hlast c hcr => hw.storePtr_facts hn hsz hc ht hcs hlast hcr) hR h

/-! ### An integer word -/

/-- The word `i` holds integers: `toV` reads one at the word's type, which has no other value. At
`S.α i = BitVec (S.bits i)` it is the identity. -/
def Int (i : ι) (toV : BitVec (S.bits i) → S.α i) : Prop :=
  (∀ a, ∃ v, toV v = a) ∧ ∀ bs v, (intOfBytes (S.bits i) bs).run = some (.ok v) ↔
    (Enc.decode bs : Result (S.α i)).run = some (.ok (toV v))

/-- **An integer load** at word `i`, of any order (as `loadPtr_wp`). -/
theorem load_wp (hP : P.inv = S.Inv) (hcost : P.cost = none) (i : ι)
    {toV : BitVec (S.bits i) → S.α i} (hV : Int i toV)
    {p : Ptr} (hp : p = (S.W i).ptr) {ord : AtomicOrder} (x' : S.α i → Nat → X) (hl : S.live x)
    (hi : P.inv (upd G t (r, x)) m)
    (hR : ∀ Y z T j a v, Y t = x → S.R Y z T → (z.H i)[j]? = some (a, v) → z.vw t i ≤ j + 1 →
      S.R (upd Y t (x' a j)) (if ord.isAcq then z.learn t v else z) T)
    {Q' : BitVec (S.bits i) × σ → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' b j, n = k + 1 → m'.current = t → P.inv (upd G₁ t (r, x' (toV b) j)) m' →
      Q' (b, s) G₁ m' k) :
    P.WP t ((atomicLoadC ord (S.bytes i) p : CM Tgt σ (BitVec (S.bits i))).run s) Q' G m n := by
  subst hp
  exact load_op hP hcost i ord (val := toV) x' hl hi
    (fun m₁ hc ht hcs hw c hcr => hw.load_facts hV.1 hV.2 hc ht hcs hcr) hR h

/-- **An integer store** at word `i`, of any order (as `storePtr_wp`). -/
theorem store_wp (hP : P.inv = S.Inv) (hcost : P.cost = none) (i : ι)
    {toV : BitVec (S.bits i) → S.α i} (hV : Int i toV) {p : Ptr} (hp : p = (S.W i).ptr)
    {ord : AtomicOrder} {b : BitVec (S.bits i)} (x' : X) {Pa A : FAssn} (hl : S.live x)
    (hi : P.inv (upd G t (r, x)) m) (hpa : Pa r) (hu : EUpd Pa (A ⋆ S.Q i (toV b)))
    (hR : ∀ Y z T, Y t = x → S.R Y z T → z.vw t i = (z.H i).length ∧
      S.R (upd Y t x') (z.store t i (toV b) ord.isRel) T)
    {Q' : Unit × σ → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' r', n = k + 1 → m'.current = t → A r' → P.inv (upd G₁ t (r', x')) m' →
      Q' ((), s) G₁ m' k) :
    P.WP t ((atomicStoreC ord (S.bytes i) p b : CM Tgt σ Unit).run s) Q' G m n := by
  subst hp
  exact store_op hP hcost i ord (toV b) x' hl hi hpa hu
    (fun m₁ hc ht hcs hw hlast c hcr => hw.store_facts hV.2 hc ht hcs hlast hcr) hR h

/-! ## Take -/

/-- A pending write, picked out of the list of the resources. -/
private theorem pick {L : List ((ι × Nat) × Res)} {p : ι × Nat} (h : p ∈ L.map (·.1)) :
    ∃ L₁ rA L₂, L = L₁ ++ (p, rA) :: L₂ ∧ (L.map (·.1)).erase p = (L₁ ++ L₂).map (·.1) := by
  induction L with
  | nil => cases h
  | cons q L ih =>
    by_cases e : q.1 = p
    · exact ⟨[], q.2, L, by rw [← e]; rfl, by simp [e]⟩
    · obtain ⟨L₁, rA, L₂, rfl, h2⟩ := ih (by simpa [Ne.symm e] using h)
      exact ⟨q :: L₁, rA, L₂, rfl, by
        rw [List.map_cons, List.erase_cons_tail (by simpa using e), h2]; rfl⟩

/-- **Take** (module doc), without a step: `t` knows the pending write `j` of `a` at word `i` (`hz`), and
gets its resource. -/
theorem take (hP : P.inv = S.Inv) (i : ι) (j : Nat) (a : S.α i) (x' : X) (hl : S.live x)
    (hi : P.inv (upd G t (r, x)) m)
    (hz : ∀ Y z T, Y t = x → S.R Y z T → (i, j) ∈ z.P ∧ j < z.vw t i ∧ ∃ v, (z.H i)[j]? = some (a, v))
    (hR : ∀ Y z T, Y t = x → S.R Y z T → S.R (upd Y t x') (z.took (i, j)) T) :
    ∃ rA, S.Q i a rA ∧ FHeap.Disjoint r.heap rA.heap ∧ P.inv (upd G t (rsum r rA, x')) m := by
  rw [hP] at hi ⊢
  have ht := hi.live (u := t) (by rw [upd_self]; exact hl)
  obtain ⟨rY, z, L, hY, hr, hf, hLP, hQ, hRz⟩ := hi
  rw [upd_snd] at hRz
  obtain ⟨hmem, hj, v, hav⟩ := hz _ z _ (upd_self _ _ _) hRz
  have hR' := hR _ z _ (upd_self _ _ _) hRz
  rw [upd_upd] at hR'
  obtain ⟨L₁, rA, L₂, rfl, he⟩ := pick (hLP ▸ hmem)
  obtain ⟨b, w, hbw, hQb⟩ := hQ _ (List.mem_append_right _ (List.mem_cons_self ..))
  obtain rfl : b = a := by
    have := hbw.symm.trans hav
    simpa using congrArg (Option.map Prod.fst) this
  have hr' : S.Rest ALoc.Any S.DV rY ((rA, ((S.W i).hist m)[j]!.clock) :: S.pend m (L₁ ++ L₂))
      (Words.own (upd G t (r, x)) m) m := by
    unfold pend at hr ⊢
    rw [List.map_append] at hr ⊢
    exact hr.perm
  obtain ⟨hd, hr''⟩ := hr'.take ht.1 (hf.view t i j hj).2
  rw [show Words.own (upd G t (r, x)) m t = r by rw [Words.own_live ht, upd_self]] at hd hr''
  refine ⟨rA, hQb, hd, rY, z.took (i, j), L₁ ++ L₂, hY, ?_, ⟨hf.size, hf.dec, hf.rel, hf.view⟩, ?_,
    fun q hq => hQ q ?_, by rw [upd_snd]; exact hR'⟩
  · rw [Words.own_upd ht]; rwa [Words.own_upd ht, upd_upd] at hr''
  · show z.P.erase (i, j) = _
    rw [hLP]; exact he
  · rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_append_left _ hq
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)

end Ops

/-! ## A thread's own code -/

section Threads

variable {Tgt σ α : Type} {P : Proto Tgt (Res × X)} {s : σ} {n : Nat}

/-- **A step of a thread's own code**: a thread triple on its part and the token `cur t`. -/
theorem step_wpCur (hP : P.inv = S.Inv) (hcost : P.cost = none) {e : MemM α} {Pa : FAssn}
    {Qa : α → FAssn} (hl : S.live x) (hi : P.inv (upd G t (r, x)) m) (hc : m.current = t)
    (htt : FTTriple (Pa ⋆ cur t) e (fun a => Qa a ⋆ cur t)) (hpa : Pa r)
    {Q' : α → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ a m' r', (e.run m).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
      m'.threads = m.threads → P.inv (upd G t (r', x)) m' → Q' a G m' n) :
    P.WP t (ConcM.liftMem e : ConcM Tgt α) Q' G m n := by
  rw [hP] at hi h
  have ht := hi.live (u := t) (by rw [upd_self]; exact hl)
  obtain ⟨rY, z, L, hY, hr, hf, h'⟩ := hi
  exact hr.step_wpCur hc ht htt (by rw [Words.own_live ht, upd_self]; exact hpa)
    (fun a m' r' hrun hq hc' hth _ hcl hr' hh => h a m' r' hrun hq hc' hth
      (.of_step ht hth hcl hh hY hr' hf h')) (.inl (.inr hcost))

/-- `step_wpCur` of a thread triple that does not name the running thread. -/
theorem step_wp (hP : P.inv = S.Inv) (hcost : P.cost = none) {e : MemM α} {Pa : FAssn}
    {Qa : α → FAssn} (hl : S.live x) (hi : P.inv (upd G t (r, x)) m) (hc : m.current = t)
    (htt : FTTriple Pa e Qa) (hpa : Pa r) {Q' : α → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ a m' r', (e.run m).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
      m'.threads = m.threads → P.inv (upd G t (r', x)) m' → Q' a G m' n) :
    P.WP t (ConcM.liftMem e : ConcM Tgt α) Q' G m n :=
  step_wpCur hP hcost hl hi hc htt.frame hpa h

/-- **A view shift on `t`'s part** (`EUpd`), without a step. -/
theorem eupd (hP : P.inv = S.Inv) {Pa Qa : FAssn} (hl : S.live x)
    (hi : P.inv (upd G t (r, x)) m) (hc : m.current = t) (hpa : Pa r) (hu : EUpd Pa Qa) :
    ∃ r', Qa r' ∧ P.inv (upd G t (r', x)) m := by
  rw [hP] at hi ⊢
  have ht := hi.live (u := t) (by rw [upd_self]; exact hl)
  obtain ⟨rY, z, L, hY, hr, hf, h'⟩ := hi
  obtain ⟨r', hq, hr'⟩ := hr.eupd hc ht (by rw [Words.own_live ht, upd_self]; exact hpa) hu
  exact ⟨r', hq, .of_step ht rfl (fun _ => VClock.le_refl _) (fun _ => rfl) hY hr' hf h'⟩

/-- **A change of `t`'s state alone** (e.g. its end): the part stays. -/
theorem move (hP : P.inv = S.Inv) (x' : X) (hi : P.inv (upd G t (r, x)) m)
    (hR : ∀ Y z, Y t = x → S.R Y z m.threads → S.R (upd Y t x') z m.threads) :
    P.inv (upd G t (r, x')) m := by
  rw [hP] at hi ⊢
  obtain ⟨rY, z, L, hY, hr, hf, hLP, hQ, hRz⟩ := hi
  refine ⟨rY, z, L, hY, by rw [Words.own_state (x := x)]; exact hr, hf, hLP, hQ, ?_⟩
  have := hR _ z (by simp only [upd_self]) hRz
  rwa [upd_snd, upd_upd, ← upd_snd G t (r, x')] at this

/-- **A call of a concurrent function by `t`**, by its `CTriple` on `t`'s part and the token `cur t`. The call may stop, and
other threads run then: `h` is for every ghost value and memory of the invariant in which `t` is at
`x` with the part of the call's post. -/
theorem call_wpCur (hP : P.inv = S.Inv) (hcost : P.cost = none) {f : ConcM Tgt α} {Pa : FAssn}
    {Qa : α → FAssn} (hx : CTriple (Pa ⋆ cur t) f (fun a => Qa a ⋆ cur t)) (hl : S.live x)
    (hi : P.inv (upd G t (r, x)) m)
    (hc : m.current = t) (hpa : Pa r) {Q' : α → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ a G₁ m₁ r' d, d ≤ n → Qa a r' → m₁.current = t → P.inv (upd G₁ t (r', x)) m₁ →
      Q' a G₁ m₁ d) : P.WP t f Q' G m n :=
  Words.call_wpCur hcost
    (fun G m hi hx =>
      have hi : S.Inv G m := hP ▸ hi
      let ⟨_, _, _, _, hr, _⟩ := hi
      ⟨hi.live (by rw [hx]; exact hl), _, _, _, _, _, hr⟩)
    (fun G m hi => by rw [hP] at hi ⊢; exact hi.stop t)
    (fun htt _ _ _ hi hc hp => step_wpCur hP hcost hl hi hc htt hp
      fun _ _ r' _ hq hc' _ hi' => ⟨r', hq, hc', hi'⟩) hx hi hc hpa h

/-- `call_wpCur` of a contract that does not name the running thread. -/
theorem call_wp (hP : P.inv = S.Inv) (hcost : P.cost = none) {f : ConcM Tgt α} {Pa : FAssn}
    {Qa : α → FAssn} (hx : CTriple Pa f Qa) (hl : S.live x) (hi : P.inv (upd G t (r, x)) m)
    (hc : m.current = t) (hpa : Pa r) {Q' : α → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ a G₁ m₁ r' d, d ≤ n → Qa a r' → m₁.current = t → P.inv (upd G₁ t (r', x)) m₁ →
      Q' a G₁ m₁ d) : P.WP t f Q' G m n :=
  call_wpCur hP hcost hx.frame hl hi hc hpa h

/-! ## The threads -/

/-- **A spawn by `t`**, which runs: it splits its part (`hu`: `A` stays, `B` is the child's) and goes to the
state `x₁`; the child starts at `x₀` and knows what `t` knows. -/
theorem spawn (hP : P.inv = S.Inv) {c : ThreadId} {Pa A B : FAssn} (x₀ x₁ : X) (hl : S.live x)
    (hi : P.inv G m) (hg : G t = (r, x)) (hp : Pa r) (hu : EUpd Pa (A ⋆ B))
    (hf : (Thread.fork.run { m with current := t }).run = some (.ok (c, m')))
    (hR : ∀ Y z, Y t = x → S.R Y z m.threads → S.R (upd (upd Y m.threads.size x₀) t x₁)
      (z.fork t m.threads.size) (m.threads.push { spawner := t, joined := false })) :
    c = m.threads.size ∧ m'.current = t ∧ ∃ r₁ r₂, A r₁ ∧ B r₂ ∧
      P.inv (upd (upd G c (r₂, x₀)) t (r₁, x₁)) m' := by
  rw [hP] at hi ⊢
  have hi := hi.stop t
  have ht := hi.live (u := t) (by rw [hg]; exact hl)
  obtain ⟨rY, z, L, hY, hr, hfi, hLP, hQ, hRz⟩ := hi
  obtain ⟨_, ⟨r₁, r₂, hd, rfl, h1, h2⟩, hr₁⟩ :=
    hr.eupd rfl ht (show Pa _ by rw [Words.own_live ht, hg]; exact hp) hu
  obtain ⟨hr', hh⟩ := hr₁.fork ht (upd_self _ _ _) hd hf
  obtain ⟨hcl, hcc⟩ := fork_mem_clocks (gt := false) ht.1 hr.csize hf
  obtain ⟨hc, hm⟩ := fork_eq hf
  have hth : m'.threads = m.threads.push { spawner := t, joined := false } := by rw [hm]
  refine ⟨hc, by rw [hm], r₁, r₂, h1, h2, rY, z.fork t c, L, hY, ?_,
    hfi.fork hh hcl (by rw [hc]; exact hcc), hLP, hQ, ?_⟩
  · rw [Words.own_fork (o := upd (Words.own G { m with current := t }) t (rsum r₁ r₂))
      (fun u h => upd_ne _ _ h) ht hf,
      pend_congr (m := { m with current := t }) fun q _ => by rw [hh]]
    exact hr'
  · rw [upd_snd, upd_snd, hth, hc]
    exact hR _ z (by simp only [hg]) hRz

/-- **A change of `u`'s record that moves no part** (`ScWords.Inv.setRec`): a join call or a detach. The
views stay; the client's relation follows at the new states (`hR`). -/
theorem Inv.setRec {x' : X} (hi : S.Inv (upd G t (r, x)) m) {u : ThreadId} {rec rec' : ThreadRec}
    (hr : m.threads[u]? = some rec)
    (hgone : (rec'.joined && !rec'.released) = (rec.joined && !rec.released))
    (hj : rec'.joined = false ∨ rec'.released = true)
    (hR : ∀ z, S.R (upd (fun v => (G v).2) t x) z m.threads →
      S.R (upd (fun v => (G v).2) t x') z (m.threads.set! u rec'))
    (htl : rec'.tls = rec.tls := by rfl) :
    S.Inv (upd G t (r, x')) { m with threads := m.threads.set! u rec' } := by
  obtain ⟨rY, z, L, hY, hrs, hf, hLP, hQ, hRz⟩ := hi
  refine ⟨rY, z, L, hY, ?_, hf.mono (fun _ => rfl) fun _ => VClock.le_refl _, hLP, hQ, ?_⟩
  · rw [Words.own_set hr hgone, Words.own_state (x := x)]; 
    exact hrs.setRec hj fun _ => by simp [Mem.tlsOf, hr, htl]
  · rw [upd_snd] at hRz ⊢; exact hR z hRz

/-- **The end of a join of `u` by `t`**, which consumed the handle and waited, from the invariant: `t`
gets `u`'s part, learns what `u` knew, and goes to the state `x'`. -/
theorem Inv.join {u : ThreadId} {rec : ThreadRec} (x' : X) (hi : S.Inv G m)
    (hl : S.live (G t).2) (hut : u ≠ t) (hu0 : u ≠ 0) (hr : m.threads[u]? = some rec)
    (hj0 : rec.joined = false) (hwt : rec.joiner = some t)
    (hjn : ((Thread.join u).run { m with current := t }).run = some (.ok ((), m')))
    (hR : ∀ z, S.R (fun v => (G v).2) z m.threads → S.R (upd (fun v => (G v).2) t x')
      (z.learn t (z.vw u)) (m.threads.set! u { rec with joined := true })) :
    FHeap.Disjoint (G t).1.heap (G u).1.heap ∧ m'.current = t ∧
      S.Inv (upd G t (rsum (G t).1 (G u).1, x')) m' := by
  replace hi := hi.stop t
  have ht := hi.live (u := t) hl
  obtain ⟨rY, z, L, hY, hrs, hf, hLP, hQ, hRz⟩ := hi
  have hlu : u < m.threads.size ∧ joinedB m u = false :=
    ⟨(Array.getElem?_eq_some_iff.mp hr).1, by simp [joinedB, hr, hj0]⟩
  have hot : Words.own G { m with current := t } t = (G t).1 := Words.own_live ht
  have hou : Words.own G { m with current := t } u = (G u).1 := Words.own_live hlu
  obtain ⟨hr', hh⟩ := hrs.join ht hut hr hwt hjn
  obtain ⟨hcur, hth⟩ := join_threads (m := { m with current := t }) hr hjn
  rw [← Array.set!_eq_setIfInBounds] at hth
  have hcl : ∀ v : ThreadId, VClock.le (m.clocks[v]!) (m'.clocks[v]!) = true := fun v => by
    obtain ⟨_, _, _, hm, -, hcl, -⟩ := join_mem hjn
    rw [hm]; exact hcl v
  have hcu : VClock.le (m.clocks[u]!) (m'.clocks[t]!) = true := by
    obtain ⟨_, -, -, hm⟩ := join_eq hjn
    rw [hm]
    show VClock.le _ ((m.clocks.set! t _)[t]!) = true
    rw [getElem!_set!_ite, if_pos ⟨rfl, by
      rw [show m.clocks.size = m.threads.size from hrs.csize]; exact ht.1⟩]
    exact VClock.le_merge_right _ _
  refine ⟨by rw [← hot, ← hou]; exact hrs.disj ht.1 hlu.1 (Ne.symm hut), hcur, rY,
    z.learn t (z.vw u), L, hY, ?_, (hf.mono hh hcl).learn fun i k hk => ?_, hLP, hQ, ?_⟩
  · have e := Words.own_join (G := G) (m := { m with current := t }) (x' := x') ht hut hu0 hjn
    rw [hot, hou] at e hr'
    rw [e, pend_congr (m := { m with current := t }) fun q _ => by rw [hh]]
    exact hr'
  · have h1 := hf.view u i k hk
    rw [hh]; exact ⟨h1.1, VClock.le_trans h1.2 hcu⟩
  · rw [upd_snd, hth]; exact hR z hRz

/-- **A join of `u` by `t`**, which runs: `R` gives that `u` is a child of `t` whose handle nobody
consumed (`hrec`). While `t` waits it is at the state `xw`, where `R` holds of the consumed handle
(`hw`), gives `u`'s record (`hrecw`) and excludes a circle of joins (`hcyc`). After the join `R` holds
(`hR`) at `t`'s state `x'`, which can depend on the child's last one. `t` gets `u`'s part and learns
what `u` knew. `h` also has `R` as it was before the end of the join. -/
theorem join_wp (hP : P.inv = S.Inv) (hcost : P.cost = none) {u : ThreadId}
    (xw : X) (x' : X → X) (hl : S.live xw) (hut : u ≠ t) (hu0 : u ≠ 0)
    (hrk : ∀ G m, P.rank G m t < P.rank G m u)
    (hj : P.joins (r, xw)) (hi : P.inv (upd G t (r, x)) m) (hcur : m.current = t)
    (hrec : ∀ Y z T, S.R Y z T → Y t = x → T[u]? = some { spawner := t, joined := false })
    (hw : ∀ Y z T, S.R Y z T → Y t = x →
      S.R (upd Y t xw) z (T.set! u { spawner := t, joined := false, joiner := some t }))
    (hrecw : ∀ Y z T, S.R Y z T → Y t = xw →
      T[u]? = some { spawner := t, joined := false, joiner := some t })
    (hcyc : ∀ Y z (m : Mem), S.R Y z m.threads → Y t = xw → Thread.joinCycle m t = false)
    (hR : ∀ Y z T g, P.fin g → Y u = g.2 → Y t = xw → S.R Y z T → S.R (upd Y t (x' g.2))
      (z.learn t (z.vw u)) (T.set! u { spawner := t, joined := true, joiner := some t }))
    {Q' : Unit × σ → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ k G₁ m', n = k + 1 → P.fin (G₁ u) →
      ((G₁ t).2 = xw ∧ ∃ z T, S.R (fun v => (G₁ v).2) z T) → FHeap.Disjoint r.heap (G₁ u).1.heap →
      m'.current = t → P.inv (upd G₁ t (rsum r (G₁ u).1, x' (G₁ u).2)) m' → Q' ((), s) G₁ m' k) :
    P.WP t ((joinC u : CM Tgt σ Unit).run s) Q' G m n := by
  have hi0 : S.Inv (upd G t (r, x)) m := hP ▸ hi
  obtain ⟨z₀, hRz₀⟩ := hi0.rel
  have hr₀ := hrec _ _ _ hRz₀ (by simp only [upd_self])
  refine WP.joinC hr₀ (handleOpen_own hr₀ hcur.symm rfl) (by rw [hcur]; exact hut)
    (fun k hk => ⟨(r, xw), by
      rw [hP]
      exact hi0.setRec hr₀ (by simp) (.inl rfl) fun z hRy => by
        have := hw _ z _ hRy (upd_self _ _ _)
        rw [upd_upd] at this; rw [hcur]; exact this, fun G₁ m₁ hg hi₁ => ?_⟩) hcost
  have hi : S.Inv G₁ { m₁ with current := t } := (hP ▸ hi₁ : S.Inv G₁ m₁).stop t
  obtain ⟨z, hRz⟩ := hi.rel
  have hxt : (fun v => (G₁ v).2) t = xw := by simp only [hg]
  have hr : ({ m₁ with current := t } : Mem).threads[u]? =
    some { spawner := t, joined := false, joiner := some t } := hrecw _ _ _ hRz hxt
  refine ⟨fun _ => ⟨hrk _ _, (Array.getElem?_eq_some_iff.mp hr).1, hj,
    joinValid_of hr rfl rfl rfl (hcyc _ _ m₁ hRz hxt)⟩, fun hfin m' hjn => ?_⟩
  obtain ⟨hd, hcur, hi'⟩ := hi.join (x' (G₁ u).2) (by rw [hg]; exact hl) hut hu0 hr rfl rfl hjn
    fun z hRz => hR _ z _ _ hfin rfl hxt hRz
  rw [hg] at hd hi'
  exact h k G₁ m' hk hfin ⟨hxt, z, _, hRz⟩ hd hcur (by rw [hP]; exact hi')

end Threads

/-! ## The start and the end -/

/-- **The start**: the one thread `0` has the words' bytes (`is` names every word), aligned in writable
blocks, beside `Y` and what it keeps (`Q₀`); word `i` holds `a i`, and no atomic location is in its
block yet. The invariant holds with thread `0` at the state `x`, and a thread that does not exist at
`xn`. -/
theorem start {Q₀ : FAssn} {xn : X} {A Sz : ι → Nat} {K : ι → BlockKind} {a : (i : ι) → S.α i}
    {is : List ι} (ho : FOwned (upd (fun _ => rnil) 0 r) rnil m)
    (hF : (Q₀ ⋆ (S.words A Sz K (fun i => Enc.encode (a i)) is ⋆ S.Y)) r) (his : ∀ i, i ∈ is)
    (hsz : ∀ i, (Enc.encode (a i)).size = S.bytes i)
    (hdec : ∀ i, (Enc.decode (Enc.encode (a i)) : Result (S.α i)).run = some (.ok (a i)))
    (hal : ∀ i, (A i + (S.W i).o) % S.bytes i = 0) (hK : ∀ i, K i ≠ .constGlobal)
    (h1 : m.threads.size = 1) (hat : ∀ l ∈ m.atomics, ∀ i, l.block ≠ (S.W i).b)
    (hR : S.R (upd (fun _ => xn) 0 x) (.start a) m.threads) :
    ∃ rM, Q₀ rM ∧ S.Inv (upd (fun _ => (rnil, xn)) 0 (rM, x)) m := by
  obtain ⟨rM, rY, hQ, hY, hr, hb⟩ := Words.Rest.start (D := ALoc.Any) (DV := S.DV) ho hF his hsz
    (fun i => ⟨_, hdec i⟩) hal hK h1 hat
  refine ⟨rM, hQ, rY, .start a, [], hY, ?_, ⟨fun i => ?_, fun i j b v hj => ?_,
    fun i j b v hj i' k hk => ?_, fun t i k hk => ?_⟩, rfl, nofun, by rw [upd_snd]; exact hR⟩
  · rw [Words.own_one (by rw [h1]; decide)]; exact hr
  · rw [(hb i).2]; rfl
  · obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hj
    obtain rfl : j = 0 := Nat.lt_one_iff.mp h1
    cases h2
    rw [(hb i).2]; exact hdec i
  · obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hj
    obtain rfl : j = 0 := Nat.lt_one_iff.mp h1
    cases h2
    exact absurd hk (Nat.not_lt_zero _)
  · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    exact ⟨Nat.zero_lt_one, by rw [(hb i).2]; exact VClock.le_default _⟩

/-- **The end**: thread 0 joined every other thread and nothing is pending (`hall`, facts of `R` at its
state `x`). It takes the words' cells and `Y`, which holds no byte (`hYo`): the rest of the program
is one thread's code on its own memory. A word's bytes hold its newest write. -/
theorem finish {Tgt : Type} {P : Proto Tgt (Res × X)} (hP : P.inv = S.Inv)
    (hYo : ∀ r, S.Y r → ∀ l, r.owned l = none) (hl : S.live x) (hi : P.inv (upd G 0 (r, x)) m)
    (hc : m.current = 0)
    (hall : ∀ Y z, Y 0 = x → S.R Y z m.threads → z.P = [] ∧ ∀ u < m.threads.size, u ≠ 0 →
      ∃ rec, m.threads[u]? = some rec ∧ rec.joined = true ∧ rec.released = false ∧
        rec.joiner = some 0) :
    m.ClocksLe ∧ ∃ z rE, S.R (upd (fun u => (G u).2) 0 x) z m.threads ∧
      (∀ i a v, (z.H i).getLast? = some (a, v) →
        (Enc.decode (curBytes m (S.W i).b (S.W i).o (S.bytes i)) : Result (S.α i)).run =
          some (.ok a)) ∧
      ((fun r' => r' = r) ⋆ ((fun r' => r' = cellsAt S.In m) ⋆ S.Y)) rE ∧
      FOwned (upd (fun _ => rnil) 0 rE) rnil m := by
  rw [hP] at hi
  have ht := hi.live (u := 0) (by rw [upd_self]; exact hl)
  obtain ⟨rY, z, L, hY, hr, hf, hLP, -, hRz⟩ := hi
  rw [upd_snd] at hRz
  obtain ⟨hz, hj⟩ := hall _ z (upd_self _ _ _) hRz
  obtain rfl : L = [] := List.map_eq_nil_iff.mp (hLP.symm.trans hz)
  obtain ⟨hcl, hd, hdY, hm⟩ := Words.Rest.finish hr hc ht.1 (hYo _ hY) (fun _ => Words.own_alone hj) hj
  rw [show Words.own (upd G 0 (r, x)) m 0 = r by rw [Words.own_live ht, upd_self]] at hd hm
  refine ⟨hcl, z, _, hRz, fun i a v hav => ?_, ⟨_, _, hd, rfl, rfl, _, _, hdY, rfl, rfl, hY⟩, hm⟩
  rw [List.getLast?_eq_getElem?] at hav
  have := hf.dec i _ a v hav
  rw [← hf.size] at this
  unfold Conc.Word.Entry.Dec at this
  rwa [(hr.ok i).last_bytes] at this

end ViewWords
end Zig
