import ZigLean.Sep.Sync.Words
import ZigLean.Sep.Sync.WordSc
import ZigLean.Sep.Thread.AllOnSc
import ZigLean.Sep.Thread.ThreadCall

/-!
# Programs whose threads share `seq_cst` words

A program with no lock: its threads own their parts and share a family of atomic words, which every
access uses with `seq_cst`. Such a program is proved by interleaving reasoning, as if each op were one
step on one memory. The rules are stated once, for every program, every number of threads and words,
and each word of 32 or 64 bits.

- `ScWords ι X`: the words (`ι` names them), a thread's client state `X`, and the client's relation
  `R` between the threads' states, **the words' current values** and the thread table. A thread's
  ghost value is `(r, x)`: its part `r` and its state `x`.
- `ScWords.Inv`: the parts are owned (`FOwned`), the words' cells are in the protocol's rest beside
  `Y`, every access to a part's byte happened before a holder (`Mem.Held`: a join gathers read
  shares), each word has only `seq_cst` writes (`Word.Ok` with `ALoc.ScOnly`), **every thread is on the
  SC order** (`Mem.AllOnSc`; without a word, `ForkJoin`, nothing is asked), and `R` holds of the
  current values. `Of P`: the protocol `P` has it.
- **The ops** (`Of.load_wp`, `Of.store_wp`, `Of.rmw_wp`, `Of.cas_wp`, `Of.weakCas_wp`, and
  `Of.loadAs_wp`, … at a packed value's type): the op reads and writes the word's current value. The
  client proves one step of `R`: from the value the word has to the value it gets, with the thread's
  next state.
- **A thread's own code** (`Of.step_wp`; `Of.call_wp` for a call of a concurrent function, in a program
  without a word): a triple on its part. `R` stays. The step's run keeps
  every thread on the SC order; the run facts of `ZigLean/Sep/Thread/AllOnSc.lean` show it. `Of.eupd`
  is a view shift on the part, without a step.
- **The threads**: `Of.spawn` (the parent splits its part), `Of.move` (a change of the state alone),
  `Of.join_wp`, `ScWords.start` from the one thread's part that holds the words' bytes, and
  `Of.finish`, by which thread 0 takes the words back as plain memory after it joined every other
  thread (`Mem.JoinedLe`: what a joined thread did happened before). A detached thread keeps its part
  (`Conc.joinedB`). `Inv.setRec` is a join call or a detach.
- **For a protocol that adds to the invariant** (`ForkJoin`: the ledger of the join rights), each rule on
  a part is stated for `Inv` too (`Inv.step_wp`, `Inv.eupd`, `Inv.spawn`, `Inv.join`).

There is no rule for a weaker order, a futex op or a host call: a thread that takes another thread's
message by one of them can leave the SC order, and `seq_cst` ops off the order may read an older value.
-/

namespace Zig

open FAssn Conc Conc.Proto

/-! ## One `seq_cst` op at a word -/

namespace Conc.Word

variable {n nb : Nat} {W : Word n nb}

/-- The state in which thread `t` runs an op at the word: every thread is on the SC order, and the
word has only `seq_cst` writes. -/
structure ScAt (W : Word n nb) (m : Mem) (t : ThreadId) : Prop where
  cur : m.current = t
  lt : t < m.threads.size
  csize : m.clocks.size = m.threads.size
  ok : W.Ok m (fun _ => True) ALoc.ScOnly
  on : m.AllOnSc

/-- **What a `seq_cst` op did**: the word holds `new`; the op is a step at the word's bytes, which every
other resource survives; every thread is still on the SC order. -/
structure ScStep (W : Word n nb) (m m' : Mem) (new : BitVec n) : Prop where
  new : W.Holds m' new
  ok : W.Ok m' (fun _ => True) ALoc.ScOnly
  rest : RestStep W.In m m'
  frame : ∀ hF, (∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none) → FStepIn hF m m'
  on : m'.AllOnSc

/-- A word has one value. -/
theorem Holds.inj {m : Mem} {v v' : BitVec n} (h : W.Holds m v) (h' : W.Holds m v') : v = v' := by
  unfold Holds at h h'; rw [h] at h'; cases h'; rfl

/-- The word's value stays when its writes do. -/
theorem Ok.holds_hist {A : ThreadId → Prop} {D : (VClock → Prop) → ALoc → Prop} {m m' : Mem}
    {v : BitVec n} (hw : W.Ok m A D) (hw' : W.Ok m' A D) (hh : W.hist m' = W.hist m) (hv : W.Holds m v) :
    W.Holds m' v := by
  rw [hw'.holds_last, hh]; exact hw.holds_last.mp hv

namespace ScAt

variable {m m' : Mem} {t c : Nat}

theorem lt_clocks (h : ScAt W m t) : m.current < m.clocks.size := by
  rw [h.cur, h.csize]; exact h.lt

theorem uncompared (h : ScAt W m t) : W.Uncompared m := h.on.writesCompared ..

theorem on' (h : ScAt W m t) (h1 : m'.scOff = m.scOff) (h2 : KeepsSc m m') : m'.AllOnSc :=
  h.on.of_eq h1 h2.1 h2.2

/-- A `seq_cst` load returns the word's value. -/
theorem load {ord : AtomicOrder} {v : BitVec n} (h : ScAt W m t) (ho : ord.isSc = true)
    (hr : ((atomicLoadAt c ord nb W.ptr).run m).run = some (.ok (v, m'))) :
    W.Holds m v ∧ ScStep W m m' v :=
  have ⟨h1, h2, h3, h4, _⟩ := h.ok.scLoad_native h.cur h.lt h.csize ho (h.on.onSc t) hr
  ⟨h1, h.ok.holds_hist h2 h3 h1, h2, atomicLoad_rest h.ok h.lt_clocks hr,
    fun _ hF => atomicLoad_fstep h.ok h.lt_clocks hF hr, h.on' h4 (atomicLoad_keepsSc hr)⟩

/-- A `seq_cst` store writes the word's value. -/
theorem store {ord : AtomicOrder} {v : BitVec n} {x : Unit} (h : ScAt W m t) (ho : ord.isSc = true)
    (hr : ((atomicStoreAt c ord nb W.ptr v).run m).run = some (.ok (x, m'))) :
    ScStep W m m' v :=
  have hs := h.on.onSc t
  have ⟨h1, h2, h3, _⟩ :=
    h.ok.scStore_native h.cur h.lt trivial h.csize ho hs h.uncompared hr
  ⟨h1, h2, scStore_rest h.ok h.cur h.lt h.csize ho hs h.uncompared hr,
    fun _ hF => scStore_fstep h.ok h.cur h.lt h.csize ho hs h.uncompared hF hr,
    h.on' h3 (atomicStore_keepsSc hr)⟩

/-- A `seq_cst` RMW reads the word's value and writes the result. -/
theorem rmw {op : RmwOp} {signed : Bool} {ord : AtomicOrder} {v old : BitVec n} (h : ScAt W m t)
    (ho : ord.isSc = true)
    (hr : ((atomicRmwAt c op signed ord nb W.ptr v).run m).run = some (.ok (old, m'))) :
    W.Holds m old ∧ ScStep W m m' (op.apply signed old v) :=
  have hs := h.on.onSc t
  have ⟨h1, h2, h3, h4, _⟩ :=
    h.ok.scRmw_native h.cur h.lt trivial h.csize ho hs h.uncompared hr
  have hn := h.ok.scRmwNew h.cur h.lt h.csize ho hs h.uncompared
  ⟨h1, h2, h3, atomicRmwD_rest h.ok hn h.lt_clocks hr,
    fun _ hF => atomicRmwD_fstep h.ok hn h.lt_clocks hF hr, h.on' h4 (atomicRmw_keepsSc hr)⟩

/-- What a compare-exchange of `exp` by `new` did at a word that held `old`: a success found `exp`, a
failure returned the word's value (`strong`: it is not `exp`). -/
def CasDid (exp new : BitVec n) (strong : Prop) (r : Option (BitVec n)) (old new' : BitVec n) :
    Prop :=
  (r = none ∧ old = exp ∧ new' = new) ∨ (r = some old ∧ (strong → old ≠ exp) ∧ new' = old)

private theorem casDid {succ : AtomicOrder} {exp new : BitVec n} {strong : Prop}
    {r : Option (BitVec n)} (h : ScAt W m t) (hd : W.ScCas m m' t succ exp new strong r)
    (hw : W.Ok m' (fun _ => True) ALoc.ScOnly) (hrest : RestStep W.In m m')
    (hf : ∀ hF, (∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none) → FStepIn hF m m')
    (hon : m'.AllOnSc) :
    ∃ old new', W.Holds m old ∧ ScStep W m m' new' ∧ CasDid exp new strong r old new' := by
  rcases hd with ⟨rfl, h1, h2, -⟩ | ⟨old, rfl, hne, h1, h2⟩
  · exact ⟨_, _, h1, ⟨h2, hw, hrest, hf, hon⟩, .inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨_, _, h1, ⟨h.ok.holds_hist hw h2 h1, hw, hrest, hf, hon⟩, .inr ⟨rfl, hne, rfl⟩⟩

/-- A strong `seq_cst` compare-exchange compares the word's value. -/
theorem cas {succ fail : AtomicOrder} {exp new : BitVec n} {r : Option (BitVec n)}
    (h : ScAt W m t) (h1 : succ.isSc = true) (h2 : fail.isSc = true)
    (hr : ((cmpxchgAt c succ fail nb W.ptr exp new).run m).run = some (.ok (r, m'))) :
    ∃ old new', W.Holds m old ∧ ScStep W m m' new' ∧ CasDid exp new True r old new' :=
  have hs := h.on.onSc t
  have ⟨hd, hw, hsc, _⟩ :=
    h.ok.scCas_native h.cur h.lt trivial h.csize h1 h2 hs h.uncompared hr
  have hn := h.ok.scCasNew h.cur h.lt h.csize h1 h2 hs
  h.casDid hd hw (cmpxchgD_rest h.ok hn h.lt_clocks hr)
    (fun _ hF => cmpxchgD_fstep h.ok hn h.lt_clocks hF hr) (h.on' hsc (cmpxchg_keepsSc hr))

/-- A weak `seq_cst` compare-exchange compares the word's value, and may fail at `exp` too. -/
theorem weakCas {succ fail : AtomicOrder} {exp new : BitVec n} {r : Option (BitVec n)}
    (h : ScAt W m t) (h1 : succ.isSc = true) (h2 : fail.isSc = true)
    (hr : ((cmpxchgWeakAt c succ fail nb W.ptr exp new).run m).run = some (.ok (r, m'))) :
    ∃ old new', W.Holds m old ∧ ScStep W m m' new' ∧ CasDid exp new False r old new' :=
  have hs := h.on.onSc t
  have ⟨hd, hw, hsc, _⟩ :=
    h.ok.scWeakCas_native h.cur h.lt trivial h.csize h1 h2 hs h.uncompared hr
  have hn := h.ok.scCasNew h.cur h.lt h.csize h1 h2 hs
  h.casDid hd hw (cmpxchgWeakD_rest h.ok hn h.lt_clocks hr)
    (fun _ hF => cmpxchgWeakD_fstep h.ok hn h.lt_clocks hF hr)
    (h.on' hsc (cmpxchgWeak_keepsSc hr))

end ScAt

end Conc.Word

/-! ## The protocol -/

/-- **A program's shared `seq_cst` words** (module doc). -/
structure ScWords (ι X : Type) extends Words ι where
  /-- The client's relation: the threads' states, the words' current values, the thread table. -/
  R : (ThreadId → X) → ((i : ι) → BitVec (bits i)) → Array ThreadRec → Prop
  /-- The states of a thread that runs. -/
  live : X → Prop
  /-- A thread that runs exists, and no joiner has its part (`Conc.joinedB`). -/
  live_ok : ∀ {Y V T u}, R Y V T → live (Y u) →
    u < T.size ∧ (u ≠ 0 → (T[u]?).map (fun r => r.joined && !r.released) = some false)
  /-- The rest beside the words, e.g. an extent that pins the words' block. -/
  Y : FAssn

namespace ScWords

variable {ι X : Type}

export Words (own own_live own_congr own_upd own_state setV setV_self setV_ne setV_same)

variable (S : ScWords ι X)

/-- **The invariant** (module doc). Its parts are `Words.Rest` with nothing pending (`Inv.rest`). -/
structure Inv (G : ThreadId → Res × X) (m : Mem) : Prop where
  parts : ∃ rY, S.Y rY ∧ (∀ l, S.In l → rY.heap l = none) ∧
    FOwned (own G m) (rsum (cellsAt S.In m) rY) m ∧
    m.Held (own G m) (rsum (cellsAt S.In m) rY)
  ok : ∀ i, (S.W i).Ok m (fun _ => True) ALoc.ScOnly
  on : ι → m.AllOnSc
  joined : m.JoinedLe
  rel : ∃ V, (∀ i, (S.W i).Holds m (V i)) ∧ S.R (fun u => (G u).2) V m.threads

/-- **The protocol `P` is the program's** (module doc). -/
structure Of {Tgt : Type} (P : Proto Tgt (Res × X)) : Prop where
  inv : ∀ G m, P.inv G m ↔ S.Inv G m
  cost : P.cost = none

variable {S} {G : ThreadId → Res × X} {m m' : Mem} {t : ThreadId} {r : Res} {x : X}

/-- A thread that runs exists and was not joined. -/
theorem Inv.live (hi : S.Inv G m) {u : ThreadId} (hl : S.live (G u).2) :
    u < m.threads.size ∧ joinedB m u = false := by
  obtain ⟨V, -, hR⟩ := hi.rel
  exact Words.live_of (S.live_ok hR hl)

/-- The parts of the invariant, for the steps of `Words.Rest`. -/
theorem Inv.rest (hi : S.Inv G m) : ∃ rY, S.Y rY ∧
    S.Rest ALoc.ScOnly (fun i => Conc.Word.IntVal (S.bits i)) rY [] (own G m) m :=
  let ⟨rY, hY, hoff, ho, hh⟩ := hi.parts
  ⟨rY, hY, .of_nil hoff ho hh hi.ok hi.joined⟩

/-- The invariant, from its parts, the words' writes (`hw`: they are those of a memory where `V` are
the values) and the relation. -/
theorem Inv.of_rest {rY : Res} {ow : ThreadId → Res} {V : (i : ι) → BitVec (S.bits i)} (hY : S.Y rY)
    (hr : S.Rest ALoc.ScOnly (fun i => Conc.Word.IntVal (S.bits i)) rY [] ow m')
    (e : ow = own G m') (hon : ι → m'.AllOnSc) (hV : ∀ i, (S.W i).Holds m' (V i))
    (hR : S.R (fun u => (G u).2) V m'.threads) : S.Inv G m' := by
  subst e
  obtain ⟨hoff, ho, hh⟩ := hr.nil
  exact ⟨⟨rY, hY, hoff, ho, hh⟩, hr.ok, hon, hr.joined, V, hV, hR⟩

theorem Inv.csize (hi : S.Inv G m) : m.clocks.size = m.threads.size :=
  let ⟨_, _, hr⟩ := hi.rest
  hr.csize

/-- The invariant reads no current thread. -/
theorem Inv.stop (hi : S.Inv G m) (t : ThreadId) : S.Inv G { m with current := t } := by
  obtain ⟨rY, hY, hr⟩ := hi.rest
  obtain ⟨V, hV, hR⟩ := hi.rel
  exact .of_rest hY (hr.stop t) rfl (fun i => (hi.on i).of_eq rfl rfl rfl) hV hR

/-- **A change of `u`'s record that moves no part** (`hgone`) and leaves `u` without a joiner that is
done (`hj`): a join call (`Thread.claim`: the record gets its joiner), or a detach. The parts and the words
stay; the client's relation follows at the new states (`hR`). -/
theorem Inv.setRec {x' : X} (hi : S.Inv (upd G t (r, x)) m) {u : ThreadId} {rec rec' : ThreadRec}
    (hr : m.threads[u]? = some rec)
    (hgone : (rec'.joined && !rec'.released) = (rec.joined && !rec.released))
    (hj : rec'.joined = false ∨ rec'.released = true)
    (hR : ∀ V, S.R (upd (fun v => (G v).2) t x) V m.threads →
      S.R (upd (fun v => (G v).2) t x') V (m.threads.set! u rec'))
    (htl : rec'.tls = rec.tls := by rfl) :
    S.Inv (upd G t (r, x')) { m with threads := m.threads.set! u rec' } := by
  obtain ⟨rY, hY, hrs⟩ := hi.rest
  obtain ⟨V, hV, hRV⟩ := hi.rel
  refine .of_rest hY (hrs.setRec hj fun _ => by simp [Mem.tlsOf, hr, htl])
    ((Words.own_set hr hgone).trans own_state).symm
    (fun i => (hi.on i).of_eq rfl rfl rfl) hV ?_
  rw [upd_snd] at hRV ⊢; exact hR V hRV

/-- The invariant reads no `errno` cell. -/
theorem Inv.changeErrnoOf (hi : S.Inv G m) (t : ThreadId) : S.Inv G (m.changeErrnoOf t) := by
  obtain ⟨rY, hY, hoff, ho, hh⟩ := hi.parts
  obtain ⟨V, hV, hR⟩ := hi.rel
  have ho' := ho.changeErrnoOf t
  have hok := fun i => (hi.ok i).changeErrnoOf t
  have hV' := fun i => (hi.ok i).holds_hist (hok i).1 (hok i).2 (hV i)
  have hc : cellsAt S.In (m.changeErrnoOf t) = cellsAt S.In m := by
    unfold cellsAt; rw [Mem.heap_changeErrnoOf]
  obtain ⟨_, _, e⟩ := m.changeErrnoOf_eq t
  rw [e] at ho' hok hV' hc ⊢
  exact ⟨⟨rY, hY, hoff, hc ▸ ho', hc ▸ ⟨hh.holder, hh.writes⟩⟩, fun i => (hok i).1, fun i => (hi.on i).of_eq rfl rfl rfl,
    hi.joined, V, hV', hR⟩

/-- A spawn in the protocol may change the spawner's `errno`. -/
theorem Of.errnoStable {Tgt : Type} {P : Proto Tgt (Res × X)} (hP : S.Of P) : P.ErrnoStable where
  keeps t G m _ hi := by
    rw [← Mem.changeErrnoOf_self]
    exact (hP.inv _ _).mpr ((((hP.inv _ _).mp hi).stop t).changeErrnoOf t)

/-- Thread `t`, which runs, is at an op of word `i`. -/
theorem Inv.scAt (hi : S.Inv G m) (hc : m.current = t) (ht : t < m.threads.size) (i : ι) :
    (S.W i).ScAt m t :=
  ⟨hc, ht, hi.csize, hi.ok i, hi.on i⟩

/-- **A `seq_cst` op at word `i`** by `t`, which goes to the state `x'`. -/
theorem Inv.wordStep [DecidableEq ι] {x' : X} {i : ι} {v new : BitVec (S.bits i)}
    (hi : S.Inv (upd G t (r, x)) m) (ht : joinedB m m.current = false) (hv : (S.W i).Holds m v)
    (hs : (S.W i).ScStep m m' new)
    (hR : ∀ V, V i = v → S.R (upd (fun u => (G u).2) t x) V m.threads →
      S.R (upd (fun u => (G u).2) t x') (setV V i new) m.threads) :
    S.Inv (upd G t (r, x')) m' := by
  obtain ⟨rY, hY, hr⟩ := hi.rest
  obtain ⟨V, hV, hRV⟩ := hi.rel
  rw [upd_snd] at hRV
  obtain ⟨hr', hoth⟩ := hr.wordStep ht hs.ok hs.rest hs.frame
  refine .of_rest (V := setV V i new) hY hr' (by rw [own_congr hs.rest.threads, own_state])
    (fun _ => hs.on) (fun j => ?_) ?_
  · by_cases h : j = i
    · subst h; rw [setV_self]; exact hs.new
    · rw [setV_ne _ h]; exact (hi.ok j).holds_hist (hr'.ok j) (hoth j h) (hV j)
  · rw [upd_snd, hs.rest.threads]
    exact hR V ((hV i).inj hv) hRV

/-! ## The ops -/

section Ops

variable {Tgt σ α : Type} {P : Proto Tgt (Res × X)} {s : σ} {n : Nat} [DecidableEq ι]

/-- **An op at word `i`** (module doc), of any kind: `count` options, the memory step `f c` of the
option `c`. `hop`: at the word's value `v`, which `R` admits, the op gives no error, and a result `a`
goes with a new value `new` (`Did a v new`). The rules below are its instances. -/
theorem Of.op_wp (hP : S.Of P) (i : ι) {count : Mem → Nat} {f : Nat → MemM α}
    {Did : α → BitVec (S.bits i) → BitVec (S.bits i) → Prop} (x' : α → X) (hl : S.live x)
    (hi : P.inv (upd G t (r, x)) m)
    (hop : ∀ m₁ v, (S.W i).ScAt m₁ t → (S.W i).Holds m₁ v →
      (∃ Y V, Y t = x ∧ V i = v ∧ S.R Y V m₁.threads) →
      ∀ c, (c < count m₁ ∨ count m₁ = 0 ∧ c = 0) →
        (∀ e, ((f c).run m₁).run ≠ some (.error e)) ∧
        ∀ a m', ((f c).run m₁).run = some (.ok (a, m')) →
          ∃ new, (S.W i).ScStep m₁ m' new ∧ Did a v new)
    (hR : ∀ Y V T a new, Y t = x → Did a (V i) new → S.R Y V T →
      S.R (upd Y t (x' a)) (setV V i new) T)
    {Q : α × σ → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' a, n = k + 1 → m'.current = t → P.inv (upd G₁ t (r, x' a)) m' →
      Q (a, s) G₁ m' k) :
    P.WP t ((Zig.pickC count >>= fun c => Zig.callMC (f c) : CM Tgt σ α).run s) Q G m n := by
  refine WP.pickC_callMC (fun k hk => ⟨_, hi, fun G₁ m₁ hg hi₁ ht c hc => ?_⟩) hP.cost
  have hi₂ : S.Inv (upd G₁ t (r, x)) { m₁ with current := t } := by
    rw [← hg, upd_same]; exact ((hP.inv _ _).mp hi₁).stop t
  have hat := hi₂.scAt rfl ht i
  obtain ⟨V, hV, hRV⟩ := hi₂.rel
  obtain ⟨herr, hok⟩ := hop _ _ hat (hV i)
    ⟨_, V, by simp only [upd_self], rfl, hRV⟩ c hc
  refine WP.callMC (fun e he => (herr e he).elim) (fun a m' hr => ?_) fun _ => .inr hP.cost
  obtain ⟨new, hs, hd⟩ := hok a m' hr
  have hcur : m'.current = t := (hs.frame (fun _ => none) fun _ _ _ => rfl).current
  refine ⟨by rw [hs.rest.threads], h k G₁ m' a hk hcur ((hP.inv _ _).mpr
    (hi₂.wordStep (hi₂.live (u := t) (by rw [upd_self]; exact hl)).2 (hV i) hs fun V' hv hR' => ?_))⟩
  have := hR _ V' _ a new (upd_self _ _ _) (by rw [hv]; exact hd) hR'
  rwa [upd_upd] at this

variable {ord succ fail : AtomicOrder}

/-- **A `seq_cst` load**: the word's current value. -/
theorem Of.load_wp (hP : S.Of P) (i : ι) {p : Ptr} (hp : p = (S.W i).ptr) (ho : ord.isSc = true)
    (x' : BitVec (S.bits i) → X) (hl : S.live x) (hi : P.inv (upd G t (r, x)) m)
    (hR : ∀ Y V T, Y t = x → S.R Y V T → S.R (upd Y t (x' (V i))) V T)
    {Q : BitVec (S.bits i) × σ → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' v, n = k + 1 → m'.current = t → P.inv (upd G₁ t (r, x' v)) m' →
      Q (v, s) G₁ m' k) :
    P.WP t ((atomicLoadC ord (S.bytes i) p : CM Tgt σ (BitVec (S.bits i))).run s) Q G m n := by
  subst hp
  refine hP.op_wp i (Did := fun a v new => a = v ∧ new = v) x' hl hi
    (fun m₁ v ha hv _ c hc => ⟨ha.ok.load_noErr_native (by rw [ha.cur]; exact ha.lt) trivial
      ha.csize hc, fun a m' hr => ?_⟩) (fun Y V T a new hY ⟨h1, h2⟩ hRV => ?_) h
  · obtain ⟨h1, h2⟩ := ha.load ho hr
    cases h1.inj hv; exact ⟨_, h2, rfl, rfl⟩
  · subst h1 h2; rw [setV_same]; exact hR Y V T hY hRV

/-- **A `seq_cst` store**: its value is the word's. -/
theorem Of.store_wp (hP : S.Of P) (i : ι) {p : Ptr} (hp : p = (S.W i).ptr) (ho : ord.isSc = true)
    {v : BitVec (S.bits i)} (x' : X) (hl : S.live x) (hi : P.inv (upd G t (r, x)) m)
    (hR : ∀ Y V T, Y t = x → S.R Y V T → S.R (upd Y t x') (setV V i v) T)
    {Q : Unit × σ → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ k G₁ m', n = k + 1 → m'.current = t → P.inv (upd G₁ t (r, x')) m' →
      Q ((), s) G₁ m' k) :
    P.WP t ((atomicStoreC ord (S.bytes i) p v : CM Tgt σ Unit).run s) Q G m n := by
  subst hp
  refine hP.op_wp i (Did := fun _ _ new => new = v) (fun _ => x') hl hi
    (fun m₁ _ ha _ _ c hc => ⟨ha.ok.store_noErr_native (by rw [ha.cur]; exact ha.lt) trivial
      ha.csize hc, fun a m' hr => ⟨_, ha.store ho hr, rfl⟩⟩)
    (fun Y V T _ new hY hn hRV => ?_) fun k G₁ m' _ => h k G₁ m'
  subst hn; exact hR Y V T hY hRV

/-- **A `seq_cst` RMW**: it returns the word's current value and writes the result. -/
theorem Of.rmw_wp (hP : S.Of P) (i : ι) {p : Ptr} (hp : p = (S.W i).ptr) (ho : ord.isSc = true)
    {op : RmwOp} {signed : Bool} {v : BitVec (S.bits i)} (x' : BitVec (S.bits i) → X)
    (hl : S.live x) (hi : P.inv (upd G t (r, x)) m)
    (hR : ∀ Y V T, Y t = x → S.R Y V T →
      S.R (upd Y t (x' (V i))) (setV V i (op.apply signed (V i) v)) T)
    {Q : BitVec (S.bits i) × σ → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' v, n = k + 1 → m'.current = t → P.inv (upd G₁ t (r, x' v)) m' →
      Q (v, s) G₁ m' k) :
    P.WP t ((atomicRmwC op signed ord (S.bytes i) p v : CM Tgt σ (BitVec (S.bits i))).run s)
      Q G m n := by
  subst hp
  refine hP.op_wp i (Did := fun a old new => a = old ∧ new = op.apply signed old v) x' hl hi
    (fun m₁ _ ha hv _ c hc => ⟨ha.ok.rmw_noErr_native (by rw [ha.cur]; exact ha.lt) trivial
      ha.csize hc, fun a m' hr => ?_⟩) (fun Y V T a new hY ⟨h1, h2⟩ hRV => ?_) h
  · obtain ⟨h1, h2⟩ := ha.rmw ho hr
    cases h1.inj hv; exact ⟨_, h2, rfl, rfl⟩
  · subst h1 h2; exact hR Y V T hY hRV

/-- **A strong `seq_cst` compare-exchange**: it succeeds (`none`) exactly when the word's current value
is `exp`, and else returns that value. -/
theorem Of.cas_wp (hP : S.Of P) (i : ι) {p : Ptr} (hp : p = (S.W i).ptr) (h1 : succ.isSc = true)
    (h2 : fail.isSc = true) {exp new : BitVec (S.bits i)} (x' : Option (BitVec (S.bits i)) → X)
    (hl : S.live x) (hi : P.inv (upd G t (r, x)) m)
    (hR : ∀ Y V T, Y t = x → S.R Y V T →
      (V i = exp → S.R (upd Y t (x' none)) (setV V i new) T) ∧
      (V i ≠ exp → S.R (upd Y t (x' (some (V i)))) V T))
    {Q : Option (BitVec (S.bits i)) × σ → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' o, n = k + 1 → m'.current = t → P.inv (upd G₁ t (r, x' o)) m' →
      Q (o, s) G₁ m' k) :
    P.WP t ((cmpxchgC succ fail (S.bytes i) p exp new :
      CM Tgt σ (Option (BitVec (S.bits i)))).run s) Q G m n := by
  subst hp
  refine hP.op_wp i (Did := Conc.Word.ScAt.CasDid exp new True) x' hl hi
    (fun m₁ _ ha hv _ c hc => ⟨ha.ok.cas_noErr_native (by rw [ha.cur]; exact ha.lt) trivial
      ha.csize hc, fun a m' hr => ?_⟩) (fun Y V T a new' hY hd hRV => ?_) h
  · obtain ⟨_, _, h3, h4, h5⟩ := ha.cas h1 h2 hr
    cases h3.inj hv; exact ⟨_, h4, h5⟩
  · rcases hd with ⟨rfl, he, rfl⟩ | ⟨rfl, he, rfl⟩
    · exact (hR Y V T hY hRV).1 he
    · rw [setV_same]; exact (hR Y V T hY hRV).2 (he trivial)

/-- **A weak `seq_cst` compare-exchange**: as `Of.cas_wp`, but it may also fail at `exp`. -/
theorem Of.weakCas_wp (hP : S.Of P) (i : ι) {p : Ptr} (hp : p = (S.W i).ptr)
    (h1 : succ.isSc = true) (h2 : fail.isSc = true) {exp new : BitVec (S.bits i)}
    (x' : Option (BitVec (S.bits i)) → X) (hl : S.live x) (hi : P.inv (upd G t (r, x)) m)
    (hR : ∀ Y V T, Y t = x → S.R Y V T →
      (V i = exp → S.R (upd Y t (x' none)) (setV V i new) T) ∧
      S.R (upd Y t (x' (some (V i)))) V T)
    {Q : Option (BitVec (S.bits i)) × σ → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' o, n = k + 1 → m'.current = t → P.inv (upd G₁ t (r, x' o)) m' →
      Q (o, s) G₁ m' k) :
    P.WP t ((cmpxchgWeakC succ fail (S.bytes i) p exp new :
      CM Tgt σ (Option (BitVec (S.bits i)))).run s) Q G m n := by
  subst hp
  refine hP.op_wp i (Did := Conc.Word.ScAt.CasDid exp new False) x' hl hi
    (fun m₁ _ ha hv _ c hc => ⟨ha.ok.weakCas_noErr_native (by rw [ha.cur]; exact ha.lt) trivial
      ha.csize hc, fun a m' hr => ?_⟩) (fun Y V T a new' hY hd hRV => ?_) h
  · obtain ⟨_, _, h3, h4, h5⟩ := ha.weakCas h1 h2 hr
    cases h3.inj hv; exact ⟨_, h4, h5⟩
  · rcases hd with ⟨rfl, he, rfl⟩ | ⟨rfl, -, rfl⟩
    · exact (hR Y V T hY hRV).1 he
    · rw [setV_same]; exact (hR Y V T hY hRV).2

/-! ### At a packed value's type -/

variable {β : Type}

/-- `Of.load_wp` at a packed type (`atomicLoadAsC`): the client shows that the word's current value
decodes (`hdec`). -/
theorem Of.loadAs_wp (hP : S.Of P) (i : ι) [Packed β (S.bits i)] {p : Ptr} (hp : p = (S.W i).ptr)
    (ho : ord.isSc = true) (x' : β → X) (hl : S.live x) (hi : P.inv (upd G t (r, x)) m)
    (hdec : ∀ Y V T, Y t = x → S.R Y V T →
      ∃ a, (Packed.ofBits? (α := β) (V i)).run = some (.ok a))
    (hR : ∀ Y V T a, Y t = x → (Packed.ofBits? (α := β) (V i)).run = some (.ok a) → S.R Y V T →
      S.R (upd Y t (x' a)) V T)
    {Q : β × σ → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' a, n = k + 1 → m'.current = t → P.inv (upd G₁ t (r, x' a)) m' →
      Q (a, s) G₁ m' k) :
    P.WP t ((atomicLoadAsC β ord (S.bytes i) p : CM Tgt σ β).run s) Q G m n := by
  subst hp
  refine hP.op_wp i (Did := fun a v new => (Packed.ofBits? (α := β) v).run = some (.ok a) ∧ new = v)
    x' hl hi (fun m₁ v ha hv ⟨Y, V, hY, hVi, hRV⟩ c hc => ⟨fun e he => ?_, fun a m' hr => ?_⟩)
    (fun Y V T a new hY ⟨h1, h2⟩ hRV => ?_) h
  · refine atomicLoadAs_noErr (ha.ok.load_noErr_native (by rw [ha.cur]; exact ha.lt) trivial
      ha.csize hc) (fun b m' hb => ?_) e he
    rw [(ha.load ho hb).1.inj hv, ← hVi]; exact hdec Y V _ hY hRV
  · obtain ⟨b, hb, hd⟩ := atomicLoadAs_ok hr
    obtain ⟨h1, h2⟩ := ha.load ho hb
    cases h1.inj hv; exact ⟨_, h2, hd, rfl⟩
  · subst h2; rw [setV_same]; exact hR Y V T a hY h1 hRV

/-- `Of.store_wp` at a packed type (`atomicStoreAsC`). -/
theorem Of.storeAs_wp (hP : S.Of P) (i : ι) [Packed β (S.bits i)] {p : Ptr}
    (hp : p = (S.W i).ptr) (ho : ord.isSc = true) {v : β} (x' : X) (hl : S.live x)
    (hi : P.inv (upd G t (r, x)) m)
    (hR : ∀ Y V T, Y t = x → S.R Y V T → S.R (upd Y t x') (setV V i (Packed.toBits v)) T)
    {Q : Unit × σ → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ k G₁ m', n = k + 1 → m'.current = t → P.inv (upd G₁ t (r, x')) m' →
      Q ((), s) G₁ m' k) :
    P.WP t ((atomicStoreAsC ord (S.bytes i) p v : CM Tgt σ Unit).run s) Q G m n :=
  hP.store_wp i hp ho x' hl hi hR h

/-- `Of.rmw_wp` at a packed type (`atomicRmwAsC`). -/
theorem Of.rmwAs_wp (hP : S.Of P) (i : ι) [Packed β (S.bits i)] {p : Ptr} (hp : p = (S.W i).ptr)
    (ho : ord.isSc = true) {op : RmwOp} {v : β} (x' : β → X) (hl : S.live x)
    (hi : P.inv (upd G t (r, x)) m)
    (hdec : ∀ Y V T, Y t = x → S.R Y V T →
      ∃ a, (Packed.ofBits? (α := β) (V i)).run = some (.ok a))
    (hR : ∀ Y V T a, Y t = x → (Packed.ofBits? (α := β) (V i)).run = some (.ok a) → S.R Y V T →
      S.R (upd Y t (x' a)) (setV V i (op.apply false (V i) (Packed.toBits v))) T)
    {Q : β × σ → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' a, n = k + 1 → m'.current = t → P.inv (upd G₁ t (r, x' a)) m' →
      Q (a, s) G₁ m' k) :
    P.WP t ((atomicRmwAsC op ord (S.bytes i) p v : CM Tgt σ β).run s) Q G m n := by
  subst hp
  refine hP.op_wp i (Did := fun a old new => (Packed.ofBits? (α := β) old).run = some (.ok a) ∧
      new = op.apply false old (Packed.toBits v))
    x' hl hi (fun m₁ w ha hv ⟨Y, V, hY, hVi, hRV⟩ c hc => ⟨fun e he => ?_, fun a m' hr => ?_⟩)
    (fun Y V T a new hY ⟨h1, h2⟩ hRV => ?_) h
  · refine atomicRmwAs_noErr (ha.ok.rmw_noErr_native (by rw [ha.cur]; exact ha.lt) trivial
      ha.csize hc) (fun b m' hb => ?_) e he
    rw [(ha.rmw ho hb).1.inj hv, ← hVi]; exact hdec Y V _ hY hRV
  · obtain ⟨b, hb, hd⟩ := atomicRmwAs_ok hr
    obtain ⟨h1, h2⟩ := ha.rmw ho hb
    cases h1.inj hv; exact ⟨_, h2, hd, rfl⟩
  · subst h2; exact hR Y V T a hY h1 hRV

/-- What a compare-exchange at a packed type did (`Conc.Word.ScAt.CasDid` with the decoded
result). -/
def CasDidAs {b : Nat} [Packed β b] (exp new : β) (strong : Prop) (o : Option β)
    (old new' : BitVec b) : Prop :=
  (o = none ∧ old = Packed.toBits exp ∧ new' = Packed.toBits new) ∨
  (∃ a, o = some a ∧ (Packed.ofBits? (α := β) old).run = some (.ok a) ∧
    (strong → old ≠ Packed.toBits exp) ∧ new' = old)

/-- `Of.cas_wp` at a packed type (`cmpxchgAsC`). -/
theorem Of.casAs_wp (hP : S.Of P) (i : ι) [Packed β (S.bits i)] {p : Ptr} (hp : p = (S.W i).ptr)
    (h1 : succ.isSc = true) (h2 : fail.isSc = true) {exp new : β} (x' : Option β → X)
    (hl : S.live x) (hi : P.inv (upd G t (r, x)) m)
    (hdec : ∀ Y V T, Y t = x → S.R Y V T →
      ∃ a, (Packed.ofBits? (α := β) (V i)).run = some (.ok a))
    (hR : ∀ Y V T a, Y t = x → (Packed.ofBits? (α := β) (V i)).run = some (.ok a) → S.R Y V T →
      (V i = Packed.toBits exp → S.R (upd Y t (x' none)) (setV V i (Packed.toBits new)) T) ∧
      (V i ≠ Packed.toBits exp → S.R (upd Y t (x' (some a))) V T))
    {Q : Option β × σ → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' o, n = k + 1 → m'.current = t → P.inv (upd G₁ t (r, x' o)) m' →
      Q (o, s) G₁ m' k) :
    P.WP t ((cmpxchgAsC succ fail (S.bytes i) p exp new : CM Tgt σ (Option β)).run s) Q G m n := by
  subst hp
  refine hP.op_wp i (Did := CasDidAs exp new True)
    x' hl hi (fun m₁ w ha hv ⟨Y, V, hY, hVi, hRV⟩ c hc => ⟨fun e he => ?_, fun a m' hr => ?_⟩)
    (fun Y V T o new' hY hd hRV => ?_) h
  · refine cmpxchgAs_noErr (ha.ok.cas_noErr_native (by rw [ha.cur]; exact ha.lt) trivial
      ha.csize hc) (fun b m' hb => ?_) e he
    obtain ⟨old, _, h3, -, ⟨h4, -⟩ | ⟨h4, -⟩⟩ := ha.cas h1 h2 hb <;> cases h4
    rw [h3.inj hv, ← hVi]; exact hdec Y V _ hY hRV
  · rcases cmpxchgAs_ok hr with ⟨rfl, hb⟩ | ⟨b, v, rfl, hb, hd⟩
    · obtain ⟨old, _, h3, h4, ⟨-, h5, h6⟩ | ⟨h5, -⟩⟩ := ha.cas h1 h2 hb
      · cases h3.inj hv; exact ⟨_, h4, .inl ⟨rfl, h5, h6⟩⟩
      · cases h5
    · obtain ⟨old, _, h3, h4, ⟨h5, -⟩ | ⟨h5, h6, h7⟩⟩ := ha.cas h1 h2 hb <;> cases h5
      cases h3.inj hv; exact ⟨_, h4, .inr ⟨v, rfl, hd, h6, h7⟩⟩
  · obtain ⟨a₀, ha₀⟩ := hdec Y V T hY hRV
    rcases hd with ⟨rfl, he, rfl⟩ | ⟨a, rfl, ha, he, rfl⟩
    · exact (hR Y V T a₀ hY ha₀ hRV).1 he
    · rw [setV_same]; exact (hR Y V T a hY ha hRV).2 (he trivial)

/-- `Of.weakCas_wp` at a packed type (`cmpxchgWeakAsC`). -/
theorem Of.weakCasAs_wp (hP : S.Of P) (i : ι) [Packed β (S.bits i)] {p : Ptr}
    (hp : p = (S.W i).ptr) (h1 : succ.isSc = true) (h2 : fail.isSc = true) {exp new : β}
    (x' : Option β → X) (hl : S.live x) (hi : P.inv (upd G t (r, x)) m)
    (hdec : ∀ Y V T, Y t = x → S.R Y V T →
      ∃ a, (Packed.ofBits? (α := β) (V i)).run = some (.ok a))
    (hR : ∀ Y V T a, Y t = x → (Packed.ofBits? (α := β) (V i)).run = some (.ok a) → S.R Y V T →
      (V i = Packed.toBits exp → S.R (upd Y t (x' none)) (setV V i (Packed.toBits new)) T) ∧
      S.R (upd Y t (x' (some a))) V T)
    {Q : Option β × σ → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ k G₁ m' o, n = k + 1 → m'.current = t → P.inv (upd G₁ t (r, x' o)) m' →
      Q (o, s) G₁ m' k) :
    P.WP t ((cmpxchgWeakAsC succ fail (S.bytes i) p exp new : CM Tgt σ (Option β)).run s)
      Q G m n := by
  subst hp
  refine hP.op_wp i (Did := CasDidAs exp new False)
    x' hl hi (fun m₁ w ha hv ⟨Y, V, hY, hVi, hRV⟩ c hc => ⟨fun e he => ?_, fun a m' hr => ?_⟩)
    (fun Y V T o new' hY hd hRV => ?_) h
  · refine cmpxchgWeakAs_noErr (ha.ok.weakCas_noErr_native (by rw [ha.cur]; exact ha.lt) trivial
      ha.csize hc) (fun b m' hb => ?_) e he
    obtain ⟨old, _, h3, -, ⟨h4, -⟩ | ⟨h4, -⟩⟩ := ha.weakCas h1 h2 hb <;> cases h4
    rw [h3.inj hv, ← hVi]; exact hdec Y V _ hY hRV
  · rcases cmpxchgWeakAs_ok hr with ⟨rfl, hb⟩ | ⟨b, v, rfl, hb, hd⟩
    · obtain ⟨old, _, h3, h4, ⟨-, h5, h6⟩ | ⟨h5, -⟩⟩ := ha.weakCas h1 h2 hb
      · cases h3.inj hv; exact ⟨_, h4, .inl ⟨rfl, h5, h6⟩⟩
      · cases h5
    · obtain ⟨old, _, h3, h4, ⟨h5, -⟩ | ⟨h5, h6, h7⟩⟩ := ha.weakCas h1 h2 hb <;> cases h5
      cases h3.inj hv; exact ⟨_, h4, .inr ⟨v, rfl, hd, h6, h7⟩⟩
  · obtain ⟨a₀, ha₀⟩ := hdec Y V T hY hRV
    rcases hd with ⟨rfl, he, rfl⟩ | ⟨a, rfl, ha, -, rfl⟩
    · exact (hR Y V T a₀ hY ha₀ hRV).1 he
    · rw [setV_same]; exact (hR Y V T a hY ha hRV).2

end Ops

/-! ## A thread's own code -/

/-- **A step of `t` on its part**, which keeps the words' writes: `R` stays. -/
theorem Inv.partStep {r' rY : Res} (hi : S.Inv (upd G t (r, x)) m)
    (ht : t < m.threads.size ∧ joinedB m t = false) (hY : S.Y rY) (hth : m'.threads = m.threads)
    (hr : S.Rest ALoc.ScOnly (fun i => Conc.Word.IntVal (S.bits i)) rY []
      (upd (own (upd G t (r, x)) m) t r') m')
    (hh : ∀ i, (S.W i).hist m' = (S.W i).hist m) (hon : ι → m'.AllOnSc) :
    S.Inv (upd G t (r', x)) m' := by
  obtain ⟨V, hV, hR⟩ := hi.rel
  refine .of_rest hY hr (by rw [own_congr hth, own_upd ht, own_upd ht, upd_upd]) hon
    (fun i => (hi.ok i).holds_hist (hr.ok i) (hh i) (hV i)) ?_
  rw [upd_snd] at hR ⊢; rw [hth]; exact hR

section Threads

variable {Tgt σ α : Type} {P : Proto Tgt (Res × X)} {s : σ} {n : Nat}

/-- **A step of a thread's own code**, from the invariant, for any protocol without a turn cost: a
thread triple on its part and the token `cur t`, whose run keeps every thread on the SC order (`hsc`). The threads and the
clocks of the spawns stay, and no clock goes down. -/
theorem Inv.step_wpCur (hcost : P.cost = none) {e : MemM α} {Pa : FAssn} {Qa : α → FAssn}
    (hl : S.live x) (hi : S.Inv (upd G t (r, x)) m) (hc : m.current = t)
    (htt : FTTriple (Pa ⋆ cur t) e (fun a => Qa a ⋆ cur t)) (hpa : Pa r)
    (hsc : ι → ∀ a m', (e.run m).run = some (.ok (a, m')) → m.AllOnSc → m'.AllOnSc)
    {Q : α → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ a m' r', (e.run m).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
      m'.threads = m.threads → m'.born = m.born →
      (∀ v : Nat, VClock.le (m.clocks[v]!) (m'.clocks[v]!) = true) →
      S.Inv (upd G t (r', x)) m' → Q a G m' n) :
    P.WP t (ConcM.liftMem e : ConcM Tgt α) Q G m n := by
  have ht := hi.live (u := t) (by rw [upd_self]; exact hl)
  obtain ⟨rY, hY, hr⟩ := hi.rest
  exact hr.step_wpCur hc ht htt (by rw [own_live ht, upd_self]; exact hpa)
    (fun a m' r' hrun hq hc' hth hb hcl hr' hh => h a m' r' hrun hq hc' hth hb hcl
      (hi.partStep ht hY hth hr' hh fun i => hsc i a m' hrun (hi.on i)))
    (.inl (.inr hcost))

/-- **A step of a thread's own code** (module doc): a thread triple on its part and the token `cur t`,
whose run keeps every thread on the SC order (`hsc`, by the run facts of `ZigLean/Sep/Thread/AllOnSc.lean`; nothing to show
without a word). -/
theorem Of.step_wpCur (hP : S.Of P) {e : MemM α} {Pa : FAssn} {Qa : α → FAssn} (hl : S.live x)
    (hi : P.inv (upd G t (r, x)) m) (hc : m.current = t)
    (htt : FTTriple (Pa ⋆ cur t) e (fun a => Qa a ⋆ cur t)) (hpa : Pa r)
    (hsc : ι → ∀ a m', (e.run m).run = some (.ok (a, m')) → m.AllOnSc → m'.AllOnSc)
    {Q : α → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ a m' r', (e.run m).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
      m'.threads = m.threads → P.inv (upd G t (r', x)) m' → Q a G m' n) :
    P.WP t (ConcM.liftMem e : ConcM Tgt α) Q G m n :=
  ((hP.inv _ _).mp hi).step_wpCur hP.cost hl hc htt hpa hsc fun a m' r' hr hq hc' hth _ _ hi' =>
    h a m' r' hr hq hc' hth ((hP.inv _ _).mpr hi')

/-- `Of.step_wpCur` of a thread triple that does not name the running thread. -/
theorem Of.step_wp (hP : S.Of P) {e : MemM α} {Pa : FAssn} {Qa : α → FAssn} (hl : S.live x)
    (hi : P.inv (upd G t (r, x)) m) (hc : m.current = t) (htt : FTTriple Pa e Qa) (hpa : Pa r)
    (hsc : ι → ∀ a m', (e.run m).run = some (.ok (a, m')) → m.AllOnSc → m'.AllOnSc)
    {Q : α → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ a m' r', (e.run m).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
      m'.threads = m.threads → P.inv (upd G t (r', x)) m' → Q a G m' n) :
    P.WP t (ConcM.liftMem e : ConcM Tgt α) Q G m n :=
  hP.step_wpCur hl hi hc htt.frame hpa hsc h

/-- `Words.call_wpCur` of the program's protocol, without a word (`hι`: the call's steps need not keep the threads on
the SC order; a clock read or a futex wait leaves it). -/
theorem Of.call_wpCur (hP : S.Of P) (hι : ι → False) {e : ConcM Tgt α} {Pa : FAssn} {Qa : α → FAssn}
    (hx : CTriple (Pa ⋆ cur t) e (fun a => Qa a ⋆ cur t)) (hl : S.live x)
    (hi : P.inv (upd G t (r, x)) m) (hc : m.current = t)
    (hpa : Pa r) {Q : α → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ a G₁ m' r' k, k ≤ n → Qa a r' → m'.current = t → P.inv (upd G₁ t (r', x)) m' → Q a G₁ m' k) :
    P.WP t e Q G m n :=
  Words.call_wpCur hP.cost
    (fun G m hi hx =>
      have hi := (hP.inv G m).mp hi
      let ⟨_, _, hr⟩ := hi.rest
      ⟨hi.live (by rw [hx]; exact hl), _, _, _, _, _, hr⟩)
    (fun G m hi => (hP.inv G _).mpr (((hP.inv G m).mp hi).stop t))
    (fun htt _ _ _ hi hc hp => hP.step_wpCur hl hi hc htt hp (fun i => (hι i).elim)
      fun _ _ r' _ hq hc' _ hi' => ⟨r', hq, hc', hi'⟩) hx hi hc hpa h

/-- `Of.call_wpCur` of a contract that does not name the running thread. -/
theorem Of.call_wp (hP : S.Of P) (hι : ι → False) {e : ConcM Tgt α} {Pa : FAssn} {Qa : α → FAssn}
    (hx : CTriple Pa e Qa) (hl : S.live x) (hi : P.inv (upd G t (r, x)) m) (hc : m.current = t)
    (hpa : Pa r) {Q : α → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ a G₁ m' r' k, k ≤ n → Qa a r' → m'.current = t → P.inv (upd G₁ t (r', x)) m' → Q a G₁ m' k) :
    P.WP t e Q G m n :=
  hP.call_wpCur hι hx.frame hl hi hc hpa h

/-! ## The threads -/

/-- **A view shift on `t`'s part** (`EUpd`), without a step, from the invariant. -/
theorem Inv.eupd {Pa Qa : FAssn} (hl : S.live x) (hi : S.Inv (upd G t (r, x)) m)
    (hc : m.current = t) (hpa : Pa r) (hu : EUpd Pa Qa) :
    ∃ r', Qa r' ∧ S.Inv (upd G t (r', x)) m := by
  have ht := hi.live (u := t) (by rw [upd_self]; exact hl)
  obtain ⟨rY, hY, hr⟩ := hi.rest
  obtain ⟨r', hq, hr'⟩ := hr.eupd hc ht (by rw [own_live ht, upd_self]; exact hpa) hu
  exact ⟨r', hq, hi.partStep ht hY rfl hr' (fun _ => rfl) hi.on⟩

/-- **A view shift on `t`'s part** (`EUpd`), without a step: e.g. the read shares that a join gave
back put together. -/
theorem Of.eupd (hP : S.Of P) {Pa Qa : FAssn} (hl : S.live x) (hi : P.inv (upd G t (r, x)) m)
    (hc : m.current = t) (hpa : Pa r) (hu : EUpd Pa Qa) :
    ∃ r', Qa r' ∧ P.inv (upd G t (r', x)) m :=
  let ⟨r', hq, hi'⟩ := ((hP.inv _ _).mp hi).eupd hl hc hpa hu
  ⟨r', hq, (hP.inv _ _).mpr hi'⟩

/-- **A change of `t`'s state alone** (e.g. its end): the part stays. -/
theorem Of.move (hP : S.Of P) (x' : X) (hi : P.inv (upd G t (r, x)) m)
    (hR : ∀ Y V, Y t = x → S.R Y V m.threads → S.R (upd Y t x') V m.threads) :
    P.inv (upd G t (r, x')) m := by
  have hi := (hP.inv _ _).mp hi
  obtain ⟨V, hV, hRV⟩ := hi.rel
  refine (hP.inv _ _).mpr
    ⟨by rw [own_state (x := x)]; exact hi.parts, hi.ok, hi.on, hi.joined, V, hV, ?_⟩
  have := hR _ V (by simp only [upd_self]) hRV
  rwa [upd_snd, upd_upd, ← upd_snd G t (r, x')] at this

/-- **A spawn by `t`**, which runs, from the invariant: `t` keeps `r₁` of its part `r₁ ⋆ r₂` and goes to
the state `x₁`; the child starts with `r₂` at `x₀`. -/
theorem Inv.spawn {c : ThreadId} {r₁ r₂ : Res} (x₀ x₁ : X) (hl : S.live x) (hi : S.Inv G m)
    (hg : G t = (rsum r₁ r₂, x)) (hd : FHeap.Disjoint r₁.heap r₂.heap)
    (hf : (Thread.fork.run { m with current := t }).run = some (.ok (c, m')))
    (hR : ∀ V, S.R (fun v => (G v).2) V m.threads →
      S.R (upd (upd (fun v => (G v).2) m.threads.size x₀) t x₁) V
        (m.threads.push { spawner := t, joined := false })) :
    S.Inv (upd (upd G c (r₂, x₀)) t (r₁, x₁)) m' := by
  replace hi := hi.stop t
  have ht := hi.live (u := t) (by rw [hg]; exact hl)
  obtain ⟨rY, hY, hr⟩ := hi.rest
  obtain ⟨V, hV, hRV⟩ := hi.rel
  obtain ⟨hr', hw⟩ := hr.fork ht (by rw [own_live ht, hg]) hd hf
  obtain ⟨hc, hm⟩ := fork_eq hf
  have hth : m'.threads = m.threads.push { spawner := t, joined := false } := by rw [hm]
  refine .of_rest hY hr' (Words.own_fork (fun _ _ => rfl) ht hf).symm
    (fun i => fork_allOnSc hf ((hi.on i).of_eq rfl rfl rfl))
    (fun i => (hi.ok i).holds_hist (hr'.ok i) (hw i) (hV i)) ?_
  rw [upd_snd, upd_snd, hth, hc]
  exact hR V hRV

/-- **A spawn by `t`**, which runs: it splits its part (`hu`: `A` stays, `B` is the child's; a view
shift, so a plain part can be copied, `EUpd.plain_split`) and goes to the state `x₁`; the child
starts at `x₀`. -/
theorem Of.spawn (hP : S.Of P) {c : ThreadId} {Pa A B : FAssn} (x₀ x₁ : X) (hl : S.live x)
    (hi : P.inv G m) (hg : G t = (r, x)) (hp : Pa r) (hu : EUpd Pa (A ⋆ B))
    (hf : (Thread.fork.run { m with current := t }).run = some (.ok (c, m')))
    (hR : ∀ Y V, Y t = x → S.R Y V m.threads → S.R (upd (upd Y m.threads.size x₀) t x₁) V
      (m.threads.push { spawner := t, joined := false })) :
    c = m.threads.size ∧ m'.current = t ∧ ∃ r₁ r₂, A r₁ ∧ B r₂ ∧
      P.inv (upd (upd G c (r₂, x₀)) t (r₁, x₁)) m' := by
  have hi : S.Inv (upd G t (r, x)) { m with current := t } := by
    rw [← hg, upd_same]; exact ((hP.inv _ _).mp hi).stop t
  obtain ⟨_, ⟨r₁, r₂, hd, rfl, h1, h2⟩, hi⟩ := hi.eupd hl rfl hp hu
  obtain ⟨hc, hm⟩ := fork_eq hf
  have hct : t ≠ c := by
    rw [hc]; exact Nat.ne_of_lt (hi.live (u := t) (by rw [upd_self]; exact hl)).1
  refine ⟨hc, by rw [hm], r₁, r₂, h1, h2, (hP.inv _ _).mpr ?_⟩
  have := hi.spawn x₀ x₁ hl (upd_self _ _ _) hd hf fun V h => hR _ V (by simp only [upd_self]) h
  rwa [upd_comm _ _ _ hct.symm, upd_upd, upd_comm _ _ _ hct] at this

/-- **The end of a join of `u` by `t`**, which consumed the handle and waited, from the invariant: `t`
gets `u`'s part, with the read shares that the two parts gather (`FOwned.gather_of_held`), and goes to
the state `x'`. -/
theorem Inv.join {u : ThreadId} {rec : ThreadRec} (x' : X) (hi : S.Inv G m)
    (hl : S.live (G t).2) (hut : u ≠ t) (hu0 : u ≠ 0) (hr : m.threads[u]? = some rec)
    (hj0 : rec.joined = false) (hwt : rec.joiner = some t)
    (hjn : ((Thread.join u).run { m with current := t }).run = some (.ok ((), m')))
    (hR : ∀ V, S.R (fun v => (G v).2) V m.threads →
      S.R (upd (fun v => (G v).2) t x') V (m.threads.set! u { rec with joined := true })) :
    FHeap.Disjoint (G t).1.heap (G u).1.heap ∧ m'.current = t ∧
      S.Inv (upd G t (rsum (G t).1 (G u).1, x')) m' := by
  replace hi := hi.stop t
  obtain ⟨V, hV, hRV⟩ := hi.rel
  have ht := hi.live (u := t) hl
  have hlu : u < m.threads.size ∧ joinedB m u = false :=
    ⟨(Array.getElem?_eq_some_iff.mp hr).1, by simp [joinedB, hr, hj0]⟩
  obtain ⟨rY, hY, hrs⟩ := hi.rest
  have hot : own G { m with current := t } t = (G t).1 := own_live ht
  have hou : own G { m with current := t } u = (G u).1 := own_live hlu
  obtain ⟨hr', hw⟩ := hrs.join ht hut hr hwt hjn
  obtain ⟨hcur, hth⟩ := join_threads (m := { m with current := t }) hr hjn
  rw [← Array.set!_eq_setIfInBounds] at hth
  refine ⟨?_, hcur, .of_rest hY hr' ?_
    (fun i => join_allOnSc hjn ((hi.on i).of_eq rfl rfl rfl))
    (fun i => (hi.ok i).holds_hist (hr'.ok i) (hw i) (hV i)) ?_⟩
  · rw [← hot, ← hou]; exact hrs.disj ht.1 hlu.1 (Ne.symm hut)
  · rw [← Words.own_join (m := { m with current := t }) ht hut hu0 hjn, hot, hou]
  · rw [upd_snd, hth]; exact hR V hRV

/-- **A join of `u` by `t`**, which runs: `R` gives that `u` is a child of `t` whose handle nobody
consumed (`hrec`). While `t` waits it is at the state `xw`, where `R` holds of the consumed handle
(`hw`), gives `u`'s record (`hrecw`) and excludes a circle of joins (`hcyc`). After the join `R` holds
at `t`'s state `x'` (`hR`). `t` gets `u`'s part, whose ghost value is final, with the read shares that
the two parts gather (`FOwned.gather_of_held`). `h` also has `R` as it was before the end of the
join. -/
theorem Of.join_wp (hP : S.Of P) {u : ThreadId}
    (xw x' : X) (hl : S.live xw) (hut : u ≠ t) (hu0 : u ≠ 0)
    (hrk : ∀ G m, P.rank G m t < P.rank G m u)
    (hj : P.joins (r, xw)) (hi : P.inv (upd G t (r, x)) m) (hcur : m.current = t)
    (hrec : ∀ Y V T, S.R Y V T → Y t = x → T[u]? = some { spawner := t, joined := false })
    (hw : ∀ Y V T, S.R Y V T → Y t = x →
      S.R (upd Y t xw) V (T.set! u { spawner := t, joined := false, joiner := some t }))
    (hrecw : ∀ Y V T, S.R Y V T → Y t = xw →
      T[u]? = some { spawner := t, joined := false, joiner := some t })
    (hcyc : ∀ Y V (m : Mem), S.R Y V m.threads → Y t = xw → Thread.joinCycle m t = false)
    (hR : ∀ Y V T g, P.fin g → Y u = g.2 → Y t = xw → S.R Y V T →
      S.R (upd Y t x') V (T.set! u { spawner := t, joined := true, joiner := some t }))
    {Q : Unit × σ → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ k G₁ m', n = k + 1 → P.fin (G₁ u) →
      ((G₁ t).2 = xw ∧ ∃ V T, S.R (fun v => (G₁ v).2) V T) → FHeap.Disjoint r.heap (G₁ u).1.heap →
      m'.current = t → P.inv (upd G₁ t (rsum r (G₁ u).1, x')) m' → Q ((), s) G₁ m' k) :
    P.WP t ((joinC u : CM Tgt σ Unit).run s) Q G m n := by
  have hi0 := (hP.inv _ _).mp hi
  obtain ⟨V₀, -, hRV₀⟩ := hi0.rel
  have hr₀ := hrec _ _ _ hRV₀ (by simp only [upd_self])
  refine WP.joinC hr₀ (handleOpen_own hr₀ hcur.symm rfl) (by rw [hcur]; exact hut)
    (fun k hk => ⟨(r, xw), (hP.inv _ _).mpr (hi0.setRec hr₀ (by simp) (.inl rfl)
      fun V hRy => by
        have := hw _ V _ hRy (upd_self _ _ _)
        rw [upd_upd] at this; rw [hcur]; exact this), fun G₁ m₁ hg hi₁ => ?_⟩) hP.cost
  have hi := ((hP.inv _ _).mp hi₁).stop t
  obtain ⟨V, hV, hRV⟩ := hi.rel
  have hxt : (fun v => (G₁ v).2) t = xw := by simp only [hg]
  have hr : ({ m₁ with current := t } : Mem).threads[u]? =
    some { spawner := t, joined := false, joiner := some t } := hrecw _ _ _ hRV hxt
  refine ⟨fun _ => ⟨hrk _ _, (Array.getElem?_eq_some_iff.mp hr).1, hj,
    joinValid_of hr rfl rfl rfl (hcyc _ _ m₁ hRV hxt)⟩, fun hfin m' hjn => ?_⟩
  obtain ⟨hd, hcur, hi'⟩ := hi.join (rec := { spawner := t, joined := false, joiner := some t }) x'
    (by rw [hg]; exact hl) hut hu0 hr rfl rfl hjn fun V hRV => hR _ V _ _ hfin rfl hxt hRV
  rw [hg] at hd hi'
  exact h k G₁ m' hk hfin ⟨hxt, V, _, hRV⟩ hd hcur ((hP.inv _ _).mpr hi')

/-! ## The invariant's facts -/

/-- The client's relation, at the words' current values. -/
theorem Of.rel (hP : S.Of P) (hi : P.inv G m) :
    ∃ V, (∀ i, (S.W i).Holds m (V i)) ∧ S.R (fun u => (G u).2) V m.threads :=
  ((hP.inv _ _).mp hi).rel

/-- There is one clock per thread. -/
theorem Of.csize (hP : S.Of P) (hi : P.inv G m) : m.clocks.size = m.threads.size :=
  ((hP.inv _ _).mp hi).csize

/-- A block that `Y` pins is live, with its size and kind. -/
theorem Of.blk (hP : S.Of P) {b : BlockId} {Sz : Nat} {K : BlockKind}
    (hpin : ∀ r, S.Y r → r.Pins b Sz K) (hi : P.inv G m) :
    ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧ blk.bytes.size = Sz ∧ blk.kind = K := by
  obtain ⟨rY, hY, -, ho, -⟩ := ((hP.inv _ _).mp hi).parts
  obtain ⟨blk, h1, h2, h3, h4, -⟩ := ho.pinned (hpin rY hY).right
  exact ⟨blk, h1, h2, h3, h4⟩

end Threads

/-! ## The start -/

/-- The bytes of the words `is`, which hold the values `V`: word `i` in a block of `Sz i` bytes and
kind `K i` at the address `A i`. -/
abbrev words (S : ScWords ι X) (A Sz : ι → Nat) (K : ι → BlockKind)
    (V : (i : ι) → BitVec (S.bits i)) : List ι → FAssn :=
  S.toWords.words A Sz K fun i => Enc.encode (V i)

/-- **The start**: the one thread `0` has the words' bytes (`is` names every word), aligned in
writable blocks, beside `Y` and what it keeps (`Q`); there is no atomic location yet, and every
thread is on the SC order (`Mem.AllOnSc.start`). The invariant holds with thread `0` at the state
`x`, and a thread that does not exist at `xn`. -/
theorem start {Q : FAssn} {xn : X} {A Sz : ι → Nat} {K : ι → BlockKind}
    {V : (i : ι) → BitVec (S.bits i)} {is : List ι}
    (ho : FOwned (upd (fun _ => rnil) 0 r) rnil m) (hF : (Q ⋆ (words S A Sz K V is ⋆ S.Y)) r)
    (his : ∀ i, i ∈ is) (hal : ∀ i, (A i + (S.W i).o) % S.bytes i = 0)
    (hK : ∀ i, K i ≠ .constGlobal)
    (hth : m.threads = #[{ spawner := 0, joined := true }]) (hat : m.atomics = #[])
    (hon : m.AllOnSc) (hR : S.R (upd (fun _ => xn) 0 x) V m.threads) :
    ∃ rM, Q rM ∧ S.Inv (upd (fun _ => (rnil, xn)) 0 (rM, x)) m := by
  have h1 : m.threads.size = 1 := by rw [hth]; rfl
  obtain ⟨rM, rY, hQ, hY, hr, hb⟩ := Words.Rest.start (D := ALoc.ScOnly)
    (DV := fun i => Conc.Word.IntVal (S.bits i)) ho hF his (fun i => (S.W i).enc_size _)
    (fun i => ⟨V i, (S.W i).enc_val _⟩) hal hK h1 (by simp [hat])
  refine ⟨rM, hQ, .of_rest hY hr (Words.own_one (by rw [h1]; decide)).symm (fun _ => hon)
    (fun i => ?_) (by rw [upd_snd]; exact hR)⟩
  unfold Conc.Word.Holds
  rw [(hb i).1]; exact (S.W i).enc_val _

/-! ## The end -/

/-- **The end**: thread 0 joined every other thread (`hall`, a fact of `R` at its state `x`). It takes
the words' cells and `Y`, which holds no byte (`hYo`): the rest of the program is one thread's code
on its own memory, by plain accesses too. The words hold the values `V`, of which `R` tells. -/
theorem Of.finish {Tgt : Type} {P : Proto Tgt (Res × X)} (hP : S.Of P)
    (hYo : ∀ r, S.Y r → ∀ l, r.owned l = none) (hl : S.live x)
    (hi : P.inv (upd G 0 (r, x)) m) (hc : m.current = 0)
    (hall : ∀ Y V, Y 0 = x → S.R Y V m.threads → ∀ u < m.threads.size, u ≠ 0 →
      ∃ rec, m.threads[u]? = some rec ∧ rec.joined = true ∧ rec.released = false ∧
        rec.joiner = some 0) :
    m.ClocksLe ∧ ∃ V rE, (∀ i, (S.W i).Holds m (V i)) ∧
      S.R (upd (fun u => (G u).2) 0 x) V m.threads ∧
      ((fun r' => r' = r) ⋆ ((fun r' => r' = cellsAt S.In m) ⋆ S.Y)) rE ∧
      FOwned (upd (fun _ => rnil) 0 rE) rnil m := by
  have hi := (hP.inv _ _).mp hi
  obtain ⟨V, hV, hR⟩ := hi.rel
  rw [upd_snd] at hR
  have hj := hall _ V (upd_self _ _ _) hR
  have ht := hi.live (u := 0) (by rw [upd_self]; exact hl)
  obtain ⟨rY, hY, hr⟩ := hi.rest
  obtain ⟨hcl, hd, hdY, hm⟩ := hr.finish hc ht.1 (hYo _ hY) (fun _ => Words.own_alone hj) hj
  rw [show own (upd G 0 (r, x)) m 0 = r by rw [own_live ht, upd_self]] at hd hm
  exact ⟨hcl, V, _, hV, hR, ⟨_, _, hd, rfl, rfl, _, _, hdY, rfl, rfl, hY⟩, hm⟩

end ScWords
end Zig
