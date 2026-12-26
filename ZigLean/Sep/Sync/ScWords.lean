import ZigLean.Sep.Sync.LockRest
import ZigLean.Sep.Sync.WordSc
import ZigLean.Sep.Thread.AllOnSc
import ZigLean.Sep.Thread.Held
import ZigLean.Sep.Thread.ThreadCall
import ZigLean.Sep.Thread.ThreadFacts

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
  (`Mem.goneB`). `Inv.setRec` is a join call or a detach.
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

/-- A step at the shared bytes `W` is one at more shared bytes, all live. -/
theorem RestStep.mono {W W' : Loc → Prop} {m m' : Mem} (h : RestStep W m m') (hs : ∀ l, W l → W' l)
    (hl : ∀ l, W' l → m.heap l ≠ none) : RestStep W' m m' where
  threads := h.threads
  csize := h.csize
  clocks := h.clocks
  bsize := h.bsize
  heap l hn := h.heap l fun hw => hn (hs l hw)
  live l hw := by
    by_cases hw' : W l
    · exact h.live l hw'
    · rw [h.heap l hw']; exact hl l hw
  kn := h.kn
  ext := h.ext
  layout := h.layout
  tag b x hn := h.tag b x fun hw => hn (hs _ hw)
  wf := h.wf
  fp e he := (h.fp e he).imp_right fun ⟨h1, h2⟩ => ⟨fun x a b => hs _ (h1 x a b), h2⟩
  auth := h.auth
  cov := h.cov

/-- **Thread `u`'s joiner has its part.** A detached thread (`ThreadRec.released`) has no joiner: it keeps
its part, also after its end (C07). (Thread 0 is nobody's child.) -/
def Mem.goneB (m : Mem) (u : ThreadId) : Bool :=
  u != 0 && ((m.threads[u]?).map fun r => r.joined && !r.released).getD false

namespace Mem

variable {m m' : Mem} {t u : ThreadId}

theorem goneB_congr (h : m'.threads = m.threads) : m'.goneB = m.goneB := by
  funext v; unfold goneB; rw [h]

/-- A record that changes neither flag moves no part. -/
theorem goneB_set {rec rec' : ThreadRec} (hr : m.threads[u]? = some rec)
    (h : (rec'.joined && !rec'.released) = (rec.joined && !rec.released)) :
    ({ m with threads := m.threads.set! u rec' } : Mem).goneB = m.goneB := by
  funext v
  unfold goneB
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  split
  · rename_i e; subst e
    rw [hr, ite_eq_left (Array.getElem?_eq_some_iff.mp hr).1]
    simp only [Option.map_some, Option.getD_some, h]
  · rfl

theorem goneB_fork {c : ThreadId} (hf : (Thread.fork.run { m with current := t }).run = some (.ok (c, m'))) :
    m'.goneB = m.goneB := by
  obtain ⟨-, hth⟩ := fork_threads (gt := false) hf
  funext v
  unfold goneB
  rw [hth, Array.getElem?_push]
  split
  · rename_i h; subst h; simp
  · rfl

/-- After a join of `u`, which nobody detached: `u`'s part is gone, too. -/
theorem goneB_join {rec : ThreadRec} (hu0 : u ≠ 0) (hr : m.threads[u]? = some rec)
    (hrl : rec.released = false)
    (hj : ((Thread.join u).run { m with current := t }).run = some (.ok ((), m'))) (v : ThreadId) :
    m'.goneB v = if v = u then true else m.goneB v := by
  have hth := (join_threads hr hj).2
  have hul : u < m.threads.size := (Array.getElem?_eq_some_iff.mp hr).1
  unfold goneB
  rw [hth]
  simp only [Array.getElem?_setIfInBounds]
  by_cases hv : v = u
  · subst hv; simp [hu0, hul, hrl]
  · simp [hv, Ne.symm hv]

end Mem

/-- **A joined thread's clock is below its joiner's**: what it did happened before the joiner's next
step. -/
def Mem.JoinedLe (m : Mem) : Prop :=
  ∀ (u : ThreadId) (r : ThreadRec), m.threads[u]? = some r → u ≠ 0 → r.joined = true →
    r.released = false → ∃ j, r.joiner = some j ∧ VClock.le (m.clocks[u]!) (m.clocks[j]!) = true

namespace Mem.JoinedLe

variable {m m' : Mem} {t : ThreadId}

/-- No step of a thread `t` that is not joined changes a joined thread's clock, and no clock goes
down. -/
theorem grow (h : m.JoinedLe) (hth : m'.threads = m.threads) (ht : m.goneB t = false)
    (hs : ∀ u, u ≠ t → m'.clocks[u]! = m.clocks[u]!)
    (hg : ∀ u : Nat, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true) : m'.JoinedLe :=
  fun u r hr hu hj hl => by
    rw [hth] at hr
    have hut : u ≠ t := fun e => by subst e; simp [Mem.goneB, hu, hr, hj, hl] at ht
    obtain ⟨j, hjn, hle⟩ := h u r hr hu hj hl
    rw [hs u hut]
    exact ⟨j, hjn, VClock.le_trans hle (hg _)⟩

/-- A step of the current thread, which is not joined. -/
theorem fstep {hF hR : Heap} (h : m.JoinedLe) (ht : m.goneB m.current = false)
    (hs : FStepIn hF m m' hR) : m'.JoinedLe :=
  h.grow hs.threads ht hs.others hs.clock

/-- A record that is not joined, or that is detached, says nothing. -/
theorem set {u : ThreadId} {rec' : ThreadRec} (h : m.JoinedLe)
    (hj : rec'.joined = false ∨ rec'.released = true) :
    ({ m with threads := m.threads.set! u rec' } : Mem).JoinedLe := fun v r hr hv hjn hl => by
  have hr : (m.threads.set! u rec')[v]? = some r := hr
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hr
  split at hr
  · split at hr
    · cases hr; rcases hj with e | e
      · rw [e] at hjn; cases hjn
      · rw [e] at hl; cases hl
    · cases hr
  · exact h v r hr hv hjn hl

/-- A fork: the child is not joined. -/
theorem fork {c : ThreadId} (h : m.JoinedLe) (hcs : m.clocks.size = m.threads.size)
    (htl : t < m.threads.size) (ht : m.goneB t = false)
    (hf : (Thread.fork.run { m with current := t }).run = some (.ok (c, m'))) : m'.JoinedLe := by
  obtain ⟨-, hm⟩ := fork_eq hf
  have hg := (fork_mem_clocks (gt := false) htl hcs hf).1
  intro u r hr hu hj hl
  have hr' : (m.threads.push { spawner := t, joined := false })[u]? = some r := by rw [hm] at hr; exact hr
  rw [Array.getElem?_push] at hr'
  split at hr'
  · cases hr'; cases hj
  · have hut : u ≠ t := fun e => by subst e; simp [Mem.goneB, hu, hr', hj, hl] at ht
    have hul : u < m.threads.size := (Array.getElem?_eq_some_iff.mp hr').1
    have e : m'.clocks[u]! = m.clocks[u]! := by
      rw [hm]
      show ((m.clocks.set! t _).push _)[u]! = _
      rw [getElem!_push, if_pos (by simpa [hcs] using hul), getElem!_set!_ite,
        if_neg fun h => hut h.1]
    obtain ⟨j, hjn, hle⟩ := h u r hr' hu hj hl
    exact ⟨j, hjn, by rw [e]; exact VClock.le_trans hle (hg _)⟩

/-- A join of `u` by `t`, which consumed the handle. -/
theorem join {u : ThreadId} (h : m.JoinedLe) (hcs : m.clocks.size = m.threads.size)
    (htl : t < m.threads.size) (ht : m.goneB t = false) {rec : ThreadRec}
    (hrec : m.threads[u]? = some rec) (hsp : rec.joiner = some t) (hut : u ≠ t)
    (hj : ((Thread.join u).run { m with current := t }).run = some (.ok ((), m'))) :
    m'.JoinedLe := by
  obtain ⟨_, _, _, -, -, hg, -⟩ := join_mem hj
  obtain ⟨rec', hr', -, hm⟩ := join_eq hj
  obtain rfl : rec = rec' := Option.some.inj (hrec.symm.trans hr')
  have hother : ∀ v, v ≠ t → m'.clocks[v]! = m.clocks[v]! := fun v hv => by
    rw [hm]
    show (m.clocks.set! t _)[v]! = _
    rw [getElem!_set!_ite, if_neg fun h => hv h.1]
  have hgr : ∀ v : Nat, VClock.le (m.clocks[v]!) (m'.clocks[v]!) = true := fun v => by
    obtain ⟨_, _, _, e, -, hg, -⟩ := join_mem hj
    rw [e]; exact hg v
  intro v r hr hv hjn hl
  have hr₁ : (m.threads.set! u { rec with joined := true })[v]? = some r := by rw [hm] at hr; exact hr
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hr₁
  by_cases e : u = v
  · subst e
    rw [if_pos rfl, if_pos (Array.getElem?_eq_some_iff.mp hrec).1] at hr₁
    cases hr₁
    refine ⟨t, hsp, ?_⟩
    rw [hother u hut, hm]
    show VClock.le _ ((m.clocks.set! t _)[t]!) = true
    rw [getElem!_set!_ite, if_pos ⟨rfl, by rw [hcs]; exact htl⟩]
    exact VClock.le_merge_right _ _
  · rw [if_neg e] at hr₁
    have hvt : v ≠ t := fun e => by subst e; simp [Mem.goneB, hv, hr₁, hjn, hl] at ht
    obtain ⟨j, hj', hle⟩ := h v r hr₁ hv hjn hl
    exact ⟨j, hj', by rw [hother v hvt]; exact VClock.le_trans hle (hgr _)⟩

/-- Once thread 0 joined every other thread, every clock is below its clock. -/
theorem clocksLe (h : m.JoinedLe) (hcs : m.clocks.size = m.threads.size) (hc : m.current = 0)
    (hall : ∀ u < m.threads.size, u ≠ 0 → ∃ r, m.threads[u]? = some r ∧ r.joined = true ∧
      r.released = false ∧ r.joiner = some 0) : m.ClocksLe :=
  .of_threads hcs fun u hu => by
    rw [hc]
    by_cases e : u = 0
    · subst e; exact VClock.le_refl _
    · obtain ⟨r, hr, hj, hl, hn⟩ := hall u hu e
      obtain ⟨j, hj', hle⟩ := h u r hr e hj hl
      rw [hn] at hj'; cases hj'; exact hle

end Mem.JoinedLe

/-- `FOwned.eupd` with the frame and the step (of no effect) that the parts' invariants need
(`Mem.Held.step`, `ScWords.Inv.partStep`). -/
theorem FOwned.eupd_step {own : ThreadId → Res} {rO : Res} {m : Mem} {t : ThreadId} {Pa Qa : FAssn}
    (ho : FOwned own rO m) (hc : m.current = t) (ht : t < m.threads.size) (hp : Pa (own t))
    (hu : EUpd Pa Qa) : ∃ r, Qa r ∧ FOwned (upd own t r) rO m ∧
      ∃ rR, sepN m.threads.size (partsBut own t) rR ∧
        FStepIn (rsum rR rO).owned m m ((rsum rR rO).shared.inter (own t).shared) := by
  have htt : FTTotalTriple Pa (pure () : MemM Unit) (fun _ => Qa) :=
    .ofSeq (FTotalTriple.eupd hu (FTotalTriple.ret (Q := fun _ : Unit => Qa) ()))
      (ThreadLocal.pure ())
  obtain ⟨rR, hR, hRO, hh⟩ := ho.part ht
  have hx := htt.1 m (own t) _ (hh.addCurF (ho.part_noCur hR)) hp
    ⟨by rw [hc, ho.csize]; exact ht, ho.conc.1, ho.conc.2.1⟩ (hc ▸ ho.owns t ht)
  obtain ⟨r', hh', hq, hc', ho', hs⟩ := hx
  obtain ⟨hnc, hh'⟩ := hh'.dropCurF
  rw [Res.owned_addGh, Res.shared_addGh] at hs
  exact ⟨r', hq, ho.step hc ht hR hRO hh' hc' ho' hs.interL hnc, rR, hR, hs⟩

/-- **A view shift on the current thread's part** (`EUpd`), from the thread rule of `pure`. -/
theorem FOwned.eupd {own : ThreadId → Res} {rO : Res} {m : Mem} {t : ThreadId} {Pa Qa : FAssn}
    (ho : FOwned own rO m) (hc : m.current = t) (ht : t < m.threads.size) (hp : Pa (own t))
    (hu : EUpd Pa Qa) : ∃ r, Qa r ∧ FOwned (upd own t r) rO m :=
  let ⟨r, hq, ho', _⟩ := ho.eupd_step hc ht hp hu
  ⟨r, hq, ho'⟩

/-! ## The protocol -/

/-- **A program's shared `seq_cst` words** (module doc). -/
structure ScWords (ι X : Type) where
  bits : ι → Nat
  bytes : ι → Nat
  W : (i : ι) → Conc.Word (bits i) (bytes i)
  /-- The words are apart. -/
  apart : ∀ i j, i ≠ j →
    (W i).b ≠ (W j).b ∨ (W i).o + bytes i ≤ (W j).o ∨ (W j).o + bytes j ≤ (W i).o
  /-- The client's relation: the threads' states, the words' current values, the thread table. -/
  R : (ThreadId → X) → ((i : ι) → BitVec (bits i)) → Array ThreadRec → Prop
  /-- The states of a thread that runs. -/
  live : X → Prop
  /-- A thread that runs exists, and no joiner has its part (`Mem.goneB`). -/
  live_ok : ∀ {Y V T u}, R Y V T → live (Y u) →
    u < T.size ∧ (u ≠ 0 → (T[u]?).map (fun r => r.joined && !r.released) = some false)
  /-- The rest beside the words, e.g. an extent that pins the words' block. -/
  Y : FAssn

namespace ScWords

variable {ι X : Type}

section Val

variable [DecidableEq ι] {bits : ι → Nat} {V : (i : ι) → BitVec (bits i)} {i j : ι}

/-- The values `V` with `v` at word `i`. -/
def setV (V : (i : ι) → BitVec (bits i)) (i : ι) (v : BitVec (bits i)) : (i : ι) → BitVec (bits i) :=
  fun j => if h : i = j then h ▸ v else V j

@[simp] theorem setV_self (v : BitVec (bits i)) : setV V i v i = v := by simp [setV]

theorem setV_ne (v : BitVec (bits i)) (h : j ≠ i) : setV V i v j = V j := by
  simp [setV, Ne.symm h]

@[simp] theorem setV_same : setV V i (V i) = V := by
  funext j
  by_cases h : j = i
  · subst h; exact setV_self _
  · exact setV_ne _ h

end Val

variable (S : ScWords ι X)

/-- A byte of one of the words. -/
def In (l : Loc) : Prop := ∃ i, (S.W i).In l

noncomputable instance (l : Loc) : Decidable (S.In l) := Classical.propDecidable _

/-- Thread `u`'s part: a thread that does not exist or was joined has none. A detached one keeps its
part. -/
def own (G : ThreadId → Res × X) (m : Mem) (u : ThreadId) : Res :=
  if u < m.threads.size ∧ m.goneB u = false then (G u).1 else rnil

/-- **The invariant** (module doc). -/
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
    u < m.threads.size ∧ m.goneB u = false := by
  obtain ⟨V, -, hR⟩ := hi.rel
  obtain ⟨h1, h2⟩ := S.live_ok (u := u) hR hl
  refine ⟨h1, ?_⟩
  unfold Mem.goneB
  by_cases h : u = 0
  · simp [h]
  · rw [h2 h]; simp

theorem own_live {u : ThreadId} (h : u < m.threads.size ∧ m.goneB u = false) :
    own G m u = (G u).1 := if_pos h

theorem own_congr (h : m'.threads = m.threads) : own G m' = own G m := by
  funext u; unfold own; rw [h, Mem.goneB_congr h]

theorem own_upd (h : t < m.threads.size ∧ m.goneB t = false) (g : Res × X) :
    own (upd G t g) m = upd (own G m) t g.1 := by
  funext u
  by_cases e : u = t
  · subst e; rw [own_live h, upd_self, upd_self]
  · rw [upd_ne _ _ e]; unfold own; rw [upd_ne _ _ e]

/-- A change of a thread's state alone keeps the parts. -/
theorem own_state {x' : X} : own (upd G t (r, x')) m = own (upd G t (r, x)) m := by
  funext u
  unfold own
  by_cases e : u = t
  · subst e; rw [upd_self, upd_self]
  · rw [upd_ne _ _ e, upd_ne _ _ e]

theorem Inv.csize (hi : S.Inv G m) : m.clocks.size = m.threads.size := by
  obtain ⟨_, -, -, ho, -⟩ := hi.parts
  exact ho.csize

theorem Inv.cellIn (hi : S.Inv G m) {l : Loc} (hl : S.In l) : m.heap l ≠ none :=
  let ⟨i, hi'⟩ := hl
  (hi.ok i).cellIn hi'

/-- A byte of one word is not one of another's. -/
theorem notIn {i j : ι} (h : i ≠ j) {l : Loc} (hl : (S.W j).In l) : ¬ (S.W i).In l :=
  Conc.Word.notIn_apart (S.apart i j h) hl

/-- The invariant reads no current thread. -/
theorem Inv.stop (hi : S.Inv G m) (t : ThreadId) : S.Inv G { m with current := t } := by
  obtain ⟨rY, hY, hoff, ho, hh⟩ := hi.parts
  exact ⟨⟨rY, hY, hoff, ho.current t, hh⟩,
    fun i => ((hi.ok i).fields_size (m' := { m with current := t }) rfl rfl rfl rfl
      fun _ => VClock.le_refl _).1,
    fun i => (hi.on i).of_eq rfl rfl rfl, hi.joined, hi.rel⟩

/-- **A change of `u`'s record that moves no part** (`hgone`) and leaves `u` without a joiner that is
done (`hj`): a join call (`Thread.claim`: the record gets a joiner), or a detach. The parts and the words
stay; the client's relation follows at the new states (`hR`). -/
theorem Inv.setRec {x' : X} (hi : S.Inv (upd G t (r, x)) m) {u : ThreadId} {rec rec' : ThreadRec}
    (hr : m.threads[u]? = some rec)
    (hgone : (rec'.joined && !rec'.released) = (rec.joined && !rec.released))
    (hj : rec'.joined = false ∨ rec'.released = true)
    (hR : ∀ V, S.R (upd (fun v => (G v).2) t x) V m.threads →
      S.R (upd (fun v => (G v).2) t x') V (m.threads.set! u rec')) :
    S.Inv (upd G t (r, x')) { m with threads := m.threads.set! u rec' } := by
  have hsz : (m.threads.set! u rec').size = m.threads.size := by simp
  obtain ⟨rY, hY, hoff, ho, hh⟩ := hi.parts
  obtain ⟨V, hV, hRV⟩ := hi.rel
  have e : own (upd G t (r, x')) { m with threads := m.threads.set! u rec' } =
      own (upd G t (r, x)) m := by
    rw [own_state (x := x)]; funext v; unfold own; rw [Mem.goneB_set hr hgone]; simp only [hsz]
  refine ⟨⟨rY, hY, hoff, ?_, ?_⟩,
    fun i => ((hi.ok i).fields_size (m' := { m with threads := m.threads.set! u rec' }) rfl rfl rfl hsz
      fun _ => VClock.le_refl _).1,
    fun i => (hi.on i).of_eq rfl rfl rfl, hi.joined.set hj, V, hV, ?_⟩
  · rw [e]; exact ho.setThread u _
  · rw [e]; exact hh
  · rw [upd_snd] at hRV ⊢; exact hR V hRV

/-- Thread `t`, which runs, is at an op of word `i`. -/
theorem Inv.scAt (hi : S.Inv G m) (hc : m.current = t) (ht : t < m.threads.size) (i : ι) :
    (S.W i).ScAt m t :=
  ⟨hc, ht, hi.csize, hi.ok i, hi.on i⟩

/-- **A `seq_cst` op at word `i`** by `t`, which goes to the state `x'`. -/
theorem Inv.wordStep [DecidableEq ι] {x' : X} {i : ι} {v new : BitVec (S.bits i)}
    (hi : S.Inv (upd G t (r, x)) m) (ht : m.goneB m.current = false) (hv : (S.W i).Holds m v)
    (hs : (S.W i).ScStep m m' new)
    (hR : ∀ V, V i = v → S.R (upd (fun u => (G u).2) t x) V m.threads →
      S.R (upd (fun u => (G u).2) t x') (setV V i new) m.threads) :
    S.Inv (upd G t (r, x')) m' := by
  obtain ⟨rY, hY, hoff, ho, hh⟩ := hi.parts
  obtain ⟨V, hV, hRV⟩ := hi.rel
  rw [upd_snd] at hRV
  -- another word is in the frame of the op
  have hoth : ∀ j, j ≠ i → (S.W j).Ok m' (fun _ => True) ALoc.ScOnly ∧
      (S.W j).hist m' = (S.W j).hist m := fun j hj => by
    have hf := hs.frame (fun l => if (S.W j).In l then m.heap l else none) fun y h1 h2 =>
      if_neg (notIn hj ⟨rfl, h1, h2⟩)
    have hwF : ∀ l, (S.W j).In l →
        (fun l => if (S.W j).In l then m.heap l else none) l ≠ none := fun l hl => by
      simp only [if_pos hl]; exact (hi.ok j).cellIn hl
    have hc : ∀ l, (S.W j).In l → (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm :=
      fun l hl => by rw [hs.rest.heap l (notIn (Ne.symm hj) hl)]
    exact ⟨(hi.ok j).fstep hf hwF hc, Conc.Word.hist_fstep (hi.ok j) hf hwF hc⟩
  refine ⟨⟨rY, hY, hoff, ?_, ?_⟩, fun j => ?_, fun _ => hs.on,
    hi.joined.fstep ht (hs.frame (fun _ => none) fun _ _ _ => rfl), setV V i new, fun j => ?_, ?_⟩
  · rw [own_congr hs.rest.threads, own_state (x := x)]
    exact ho.restStep (hs.rest.mono (fun l hl => ⟨i, hl⟩) fun l hl => hi.cellIn hl)
      (fun l hl => hi.cellIn hl) hoff
  · rw [own_congr hs.rest.threads, own_state (x := x)]
    -- the op touches only bytes of the rest
    refine hh.frame (hs.frame (fun l => if (S.W i).In l then none else m.heap l)
      fun y h1 h2 => if_pos ⟨rfl, h1, h2⟩) (fun l hl => ?_) fun v l hv hl => ?_
    · refine Classical.byContradiction fun hn => ?_
      rcases (Res.owned_sep rfl rfl).mp hn with h | h
      · refine (Res.owned_sep rfl rfl).mpr (.inl (Res.owned_of_heap ?_)) hl
        have hin : S.In l := Classical.byContradiction fun hn => h (cellsAt_owned_none hn)
        refine cellsAt_some hin fun e => ?_
        by_cases hw : (S.W i).In l
        · exact hs.ok.cellIn hw e
        · rw [hs.rest.heap l hw] at e; exact hi.cellIn hin e
      · exact (Res.owned_sep rfl rfl).mpr (.inr h) hl
    · rw [if_neg fun hw => (Res.owned_sep rfl rfl).mpr (.inl (Res.owned_of_heap
        (cellsAt_some ⟨i, hw⟩ (hi.cellIn ⟨i, hw⟩)))) hl]
      exact ho.live_of_owned hv
  · by_cases h : j = i
    · subst h; exact hs.ok
    · exact (hoth j h).1
  · by_cases h : j = i
    · subst h; rw [setV_self]; exact hs.new
    · rw [setV_ne _ h]; exact (hi.ok j).holds_hist (hoth j h).1 (hoth j h).2 (hV j)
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

/-- **A step of `t` on its part** (the other parts and the rest framed): the words keep their values,
so `R` stays. -/
theorem Inv.partStep {r' rR rY : Res} {hO : Heap} (hi : S.Inv (upd G t (r, x)) m) (hcu : m.current = t)
    (ht : t < m.threads.size ∧ m.goneB t = false) (hY : S.Y rY)
    (hoff : ∀ l, S.In l → rY.heap l = none)
    (ho' : FOwned (upd (own (upd G t (r, x)) m) t r') (rsum (cellsAt S.In m) rY) m')
    (hh' : m'.Held (upd (own (upd G t (r, x)) m) t r') (rsum (cellsAt S.In m) rY))
    (hf : FStepIn (rsum rR (rsum (cellsAt S.In m) rY)).owned m m'
      ((rsum rR (rsum (cellsAt S.In m) rY)).shared.inter hO))
    (hon : ι → m'.AllOnSc) : S.Inv (upd G t (r', x)) m' := by
  obtain ⟨V, hV, hR⟩ := hi.rel
  -- the words' cells are the rest's, so in the frame, and no share
  have hcell : ∀ l, S.In l → ∃ c, m.heap l = some c ∧
      (rsum (cellsAt S.In m) rY).heap l = some ⟨c, none⟩ := fun l hl => by
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (hi.cellIn hl)
    exact ⟨c, hc, by simp [FHeap.union_apply, cellsAt_of hl, hc]⟩
  have hwF : ∀ l, S.In l →
      ((rsum rR (rsum (cellsAt S.In m) rY)).owned.diff
        ((rsum rR (rsum (cellsAt S.In m) rY)).shared.inter hO)) l ≠ none := fun l hl => by
    obtain ⟨c, -, hc⟩ := hcell l hl
    have hh : (rsum rR (rsum (cellsAt S.In m) rY)).heap l ≠ none :=
      rsum_heap_ne_r (by rw [hc]; nofun)
    unfold Heap.diff
    rw [if_pos (Classical.byContradiction fun hn =>
      hh (Res.shared_ne.mp (Heap.inter_ne.mp hn).1).1)]
    exact Res.owned_of_heap hh
  have hc : ∀ l, S.In l → (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm := fun l hl => by
    obtain ⟨c, hc, hr⟩ := hcell l hl
    rw [ho'.rest_cell hr, hc]; rfl
  have hw : ∀ i, (S.W i).Ok m' (fun _ => True) ALoc.ScOnly ∧ (S.W i).hist m' = (S.W i).hist m :=
    fun i => ⟨(hi.ok i).fstep hf.unread (fun l hl => hwF l ⟨i, hl⟩) fun l hl => hc l ⟨i, hl⟩,
      Conc.Word.hist_fstep (hi.ok i) hf.unread (fun l hl => hwF l ⟨i, hl⟩)
        fun l hl => hc l ⟨i, hl⟩⟩
  have e : own (upd G t (r', x)) m' = upd (own (upd G t (r, x)) m) t r' := by
    rw [own_congr hf.threads, own_upd ht, own_upd ht, upd_upd]
  refine ⟨⟨rY, hY, hoff, ?_, ?_⟩, fun i => (hw i).1, hon,
    hi.joined.fstep (by rw [hcu]; exact ht.2) hf, V,
    fun i => (hi.ok i).holds_hist (hw i).1 (hw i).2 (hV i), ?_⟩
  · rw [e]
    refine ho'.restCells (fun l => ⟨fun h => Classical.byContradiction fun hn => h (cellsAt_none hn),
      fun h => cellsAt_some h (hi.cellIn h)⟩) rfl rfl fun l => ?_
    by_cases h : S.In l
    · exact .inr (hoff l h)
    · exact .inl (cellsAt_none h)
  · rw [e]
    exact hh'.rest fun l hl => (Res.owned_sep rfl rfl).mpr <| ((Res.owned_sep rfl rfl).mp hl).imp_left
      fun h => by
        have hin : S.In l := Classical.byContradiction fun hn => h (cellsAt_owned_none hn)
        refine Res.owned_of_heap (cellsAt_some hin fun e' => ?_)
        have := hc l hin
        rw [e'] at this
        exact hi.cellIn hin (Option.map_eq_none_iff.mp this.symm)
  · rw [upd_snd] at hR ⊢; rw [hf.threads]; exact hR

section Threads

variable {Tgt σ α : Type} {P : Proto Tgt (Res × X)} {s : σ} {n : Nat}

/-- **A step of a thread's own code**, from the invariant, for any protocol without a turn cost: a
thread triple on its part, whose run keeps every thread on the SC order (`hsc`). The threads and the
clocks of the spawns stay, and no clock goes down. -/
theorem Inv.step_wp (hcost : P.cost = none) {e : MemM α} {Pa : FAssn} {Qa : α → FAssn}
    (hl : S.live x) (hi : S.Inv (upd G t (r, x)) m) (hc : m.current = t) (htt : FTTriple Pa e Qa)
    (hpa : Pa r) (hsc : ι → ∀ a m', (e.run m).run = some (.ok (a, m')) → m.AllOnSc → m'.AllOnSc)
    {Q : α → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ a m' r', (e.run m).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
      m'.threads = m.threads → m'.born = m.born →
      (∀ v : Nat, VClock.le (m.clocks[v]!) (m'.clocks[v]!) = true) →
      S.Inv (upd G t (r', x)) m' → Q a G m' n) :
    P.WP t (ConcM.liftMem e : ConcM Tgt α) Q G m n := by
  have ht := hi.live (u := t) (by rw [upd_self]; exact hl)
  obtain ⟨rY, hY, hoff, ho, hh⟩ := hi.parts
  have hot : own (upd G t (r, x)) m t = r := by rw [own_live ht, upd_self]
  refine WP.liftMem_fownedR htt ho hc ht.1 (by rw [hot]; exact hpa)
    (fun a m' r' hr ho' hq ⟨_, hR, hs⟩ => h a m' r' hr hq (hs.current.trans hc) hs.threads hs.born
      hs.clock (hi.partStep hc ht hY hoff ho' (hh.step ho hc ht.1 ho' ⟨_, hR, hs⟩) hs
        fun i => hsc i a m' hr (hi.on i)))
    (.inl (.inr hcost))

/-- **A step of a thread's own code** (module doc): a thread triple on its part, whose run keeps every
thread on the SC order (`hsc`, by the run facts of `ZigLean/Sep/Thread/AllOnSc.lean`; nothing to show
without a word). -/
theorem Of.step_wp (hP : S.Of P) {e : MemM α} {Pa : FAssn} {Qa : α → FAssn} (hl : S.live x)
    (hi : P.inv (upd G t (r, x)) m) (hc : m.current = t) (htt : FTTriple Pa e Qa) (hpa : Pa r)
    (hsc : ι → ∀ a m', (e.run m).run = some (.ok (a, m')) → m.AllOnSc → m'.AllOnSc)
    {Q : α → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ a m' r', (e.run m).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
      m'.threads = m.threads → P.inv (upd G t (r', x)) m' → Q a G m' n) :
    P.WP t (ConcM.liftMem e : ConcM Tgt α) Q G m n :=
  ((hP.inv _ _).mp hi).step_wp hP.cost hl hc htt hpa hsc fun a m' r' hr hq hc' hth _ _ hi' =>
    h a m' r' hr hq hc' hth ((hP.inv _ _).mpr hi')

/-- **A call of a concurrent function on `t`'s own part** (`WP.call_steps`), for a protocol whose invariant
gives this one, with some words and some rest (`hinv`), and whose rule for a thread's own code is `hstep`.
The call may stop, and other threads run then: the caller's postcondition is for every ghost value and memory
of the invariant in which `t` has the part of the call's post. -/
theorem call_wp (hcost : P.cost = none) (hinv : ∀ G m, P.inv G m → ∃ S : ScWords ι X, S.live x ∧ S.Inv G m)
    (hstop : ∀ G m, P.inv G m → P.inv G { m with current := t })
    (hstep : ∀ {β : Type} {y : MemM β} {Pb : FAssn} {Qb : β → FAssn}, FTTriple Pb y Qb → ∀ G m r,
      P.inv (upd G t (r, x)) m → m.current = t → Pb r →
      P.WP t (ConcM.liftMem y : ConcM Tgt β)
        (fun v _ m' _ => ∃ r', Qb v r' ∧ m'.current = t ∧ P.inv (upd G t (r', x)) m') G m 0)
    {e : ConcM Tgt α} {Pa : FAssn} {Qa : α → FAssn} (hx : CTriple Pa e Qa)
    (hi : P.inv (upd G t (r, x)) m) (hc : m.current = t)
    (hpa : Pa r) {Q : α → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ a G₁ m' r' k, k ≤ n → Qa a r' → m'.current = t → P.inv (upd G₁ t (r', x)) m' → Q a G₁ m' k) :
    P.WP t e Q G m n := by
  refine WP.of_upd (g := (r, x)) hcost (WP.mono (fun a G₁ m₁ d₁ ⟨hd, r', hq, hc₁, hi₁⟩ g' =>
      h a _ m₁ r' d₁ hd hq hc₁ (by rwa [upd_upd]))
    (WP.depth (WP.call_steps (S := fun g' r => g' = (r, x)) (D := fun _ _ _ _ => True)
      (Q := fun a G₁ m₁ _ => ∃ r', Qa a r' ∧ m₁.current = t ∧ P.inv (upd G₁ t (r', x)) m₁)
      hx hcost ?_ ?_ ?_ hi hc (r := r) (by rw [upd_self]) hpa)))
  · intro G m r hi hs
    obtain ⟨S, hl, hi⟩ := hinv _ _ hi
    have hi' := hi.stop t
    have ht := hi'.live (u := t) (by rw [hs]; exact hl)
    obtain ⟨rY, -, -, ho, -⟩ := hi'.parts
    have hot : own G { m with current := t } t = r := by rw [own_live ht, hs]
    obtain ⟨rR, -, -, hh⟩ := ho.part ht.1
    have how := ho.owns t ht.1
    rw [hot] at hh how
    exact ⟨⟨_, hh⟩, ⟨ho.csize ▸ ht.1, ho.conc.1, ho.conc.2.1⟩, how, ho.conc.2.2⟩
  · intro β y Pb Qb htt G m m' r v hi hs hp hr
    have hi' : P.inv (upd G t (r, x)) { m with current := t } := by
      rw [← hs, upd_same]; exact hstop _ _ hi
    obtain ⟨hsz, r', hq, hc', hi''⟩ := (hstep htt G _ r hi' rfl hp).liftMem_ok hr
    exact ⟨_, r', hq, rfl, hsz, hc', hi'', trivial⟩
  · rintro G m m' _ r' v d - - hi' hc' rfl hq
    exact ⟨r', hq, hc', hi'⟩

/-- `call_wp` of the program's protocol, without a word (`hι`: the call's steps need not keep the threads on
the SC order; a clock read or a futex wait leaves it). -/
theorem Of.call_wp (hP : S.Of P) (hι : ι → False) {e : ConcM Tgt α} {Pa : FAssn} {Qa : α → FAssn}
    (hx : CTriple Pa e Qa) (hl : S.live x) (hi : P.inv (upd G t (r, x)) m) (hc : m.current = t)
    (hpa : Pa r) {Q : α → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ a G₁ m' r' k, k ≤ n → Qa a r' → m'.current = t → P.inv (upd G₁ t (r', x)) m' → Q a G₁ m' k) :
    P.WP t e Q G m n :=
  ScWords.call_wp hP.cost (fun G m hi => ⟨S, hl, (hP.inv G m).mp hi⟩)
    (fun G m hi => (hP.inv G _).mpr (((hP.inv G m).mp hi).stop t))
    (fun htt _ _ _ hi hc hp => hP.step_wp hl hi hc htt hp (fun i => (hι i).elim)
      fun _ _ r' _ hq hc' _ hi' => ⟨r', hq, hc', hi'⟩) hx hi hc hpa h

/-! ## The threads -/

/-- **A view shift on `t`'s part** (`EUpd`), without a step, from the invariant. -/
theorem Inv.eupd {Pa Qa : FAssn} (hl : S.live x) (hi : S.Inv (upd G t (r, x)) m)
    (hc : m.current = t) (hpa : Pa r) (hu : EUpd Pa Qa) :
    ∃ r', Qa r' ∧ S.Inv (upd G t (r', x)) m := by
  have ht := hi.live (u := t) (by rw [upd_self]; exact hl)
  obtain ⟨rY, hY, hoff, ho, hh⟩ := hi.parts
  obtain ⟨r', hq, ho', hs⟩ := ho.eupd_step hc ht.1
    (by rw [show own (upd G t (r, x)) m t = r by rw [own_live ht, upd_self]]; exact hpa) hu
  have ⟨_, _, hs'⟩ := hs
  exact ⟨r', hq, hi.partStep hc ht hY hoff ho' (hh.step ho hc ht.1 ho' hs) hs' hi.on⟩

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
  obtain ⟨rY, hY, hoff, ho, hh⟩ := hi.parts
  obtain ⟨V, hV, hRV⟩ := hi.rel
  have hot : own G { m with current := t } t = rsum r₁ r₂ := by rw [own_live ht, hg]
  have hof := ho.fork (r₁ := r₁) (r₂ := r₂) ht.1 hot hd hf
  have hhf := hh.fork ho ht.1 hot hf
  obtain ⟨hc, hm⟩ := fork_eq hf
  have hth : m'.threads = m.threads.push { spawner := t, joined := false } := by rw [hm]
  have hbl : m'.heap = m.heap := by rw [hm]; rfl
  have hct : t ≠ c := by rw [hc]; exact Nat.ne_of_lt ht.1
  have hw : ∀ i, (S.W i).Ok m' (fun _ => True) ALoc.ScOnly ∧ (S.W i).hist m' = (S.W i).hist m :=
    fun i => (hi.ok i).fork_native ht.1 hi.csize hf
  have hce : cellsAt S.In m' = cellsAt S.In m := by simp only [cellsAt, hbl]
  refine ⟨⟨rY, hY, hoff, ?_⟩,
    fun i => (hw i).1, fun i => fork_allOnSc hf ((hi.on i).of_eq rfl rfl rfl),
    hi.joined.fork (m := m) hi.csize ht.1 ht.2 hf, V,
    fun i => (hi.ok i).holds_hist (hw i).1 (hw i).2 (hV i), ?_⟩
  · have e : own (upd (upd G c (r₂, x₀)) t (r₁, x₁)) m' =
        upd (upd (own G m) t r₁) c r₂ := by
      funext u
      have hj := congrFun (Mem.goneB_fork hf) u
      have hsz : m'.threads.size = m.threads.size + 1 := by rw [hth]; simp
      by_cases h : u = t
      · subst h
        rw [own_live ⟨by rw [hsz]; exact Nat.lt_succ_of_lt ht.1, by rw [hj]; exact ht.2⟩,
          upd_self, upd_ne _ _ hct, upd_self]
      · by_cases h' : u = c
        · subst h'
          have hjc : m.goneB u = false := by
            rw [hc]; simp [Mem.goneB, Array.getElem?_eq_none (Nat.le_refl _)]
          rw [own_live ⟨by rw [hsz, hc]; exact Nat.lt_succ_self _, by rw [hj]; exact hjc⟩,
            upd_ne _ _ h, upd_self, upd_self]
        · rw [upd_ne _ _ h', upd_ne _ _ h]
          unfold own
          rw [hj, hsz, upd_ne _ _ h, upd_ne _ _ h']
          have : u < m.threads.size + 1 ↔ u < m.threads.size := by
            rw [hc] at h'; unfold ThreadId at *; omega
          simp only [this]
    rw [e, hce]
    exact ⟨hof, hhf⟩
  · rw [upd_snd, upd_snd, hth, hc]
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
    (hj0 : rec.joined = false) (hrl : rec.released = false) (hwt : rec.joiner = some t)
    (hjn : ((Thread.join u).run { m with current := t }).run = some (.ok ((), m')))
    (hR : ∀ V, S.R (fun v => (G v).2) V m.threads →
      S.R (upd (fun v => (G v).2) t x') V (m.threads.set! u { rec with joined := true })) :
    FHeap.Disjoint (G t).1.heap (G u).1.heap ∧ m'.current = t ∧
      S.Inv (upd G t (rsum (G t).1 (G u).1, x')) m' := by
  replace hi := hi.stop t
  obtain ⟨V, hV, hRV⟩ := hi.rel
  have ht := hi.live (u := t) hl
  have hlu : u < m.threads.size ∧ m.goneB u = false :=
    ⟨(Array.getElem?_eq_some_iff.mp hr).1, by simp [Mem.goneB, hr, hj0]⟩
  obtain ⟨rY, hY, hoff, ho, hh⟩ := hi.parts
  have hot : own G { m with current := t } t = (G t).1 := own_live ht
  have hou : own G { m with current := t } u = (G u).1 := own_live hlu
  have hoj := ho.join ht.1 hut hjn (ho.gather_of_held hh ht.1 hut hjn)
  have hhj := hh.join (by rw [ho.csize]; exact ht.1) hut hjn
  obtain ⟨cs, ts, so, hm, hsz, hcl, -⟩ := join_mem hjn
  obtain ⟨hcur, hth⟩ := join_threads (m := { m with current := t }) hr hjn
  rw [← Array.set!_eq_setIfInBounds] at hth
  have hbl : m'.heap = ({ m with current := t } : Mem).heap := by rw [hm]; rfl
  have hw : ∀ i, (S.W i).Ok m' (fun _ => True) ALoc.ScOnly ∧
      (S.W i).hist m' = (S.W i).hist { m with current := t } := fun i =>
    (hi.ok i).fields_size (by rw [hm]) (by rw [hm]) (by rw [hm]) (by rw [hm]; exact hsz)
      fun v => by rw [hm]; exact hcl v
  refine ⟨?_, hcur, ⟨rY, hY, hoff, ?_⟩,
    fun i => (hw i).1, fun i => join_allOnSc hjn ((hi.on i).of_eq rfl rfl rfl),
    hi.joined.join (m := m) hi.csize ht.1 ht.2 hr hwt hut hjn, V,
    fun i => (hi.ok i).holds_hist (hw i).1 (hw i).2 (hV i), ?_⟩
  · rw [← hot, ← hou]; exact ho.disj ht.1 hlu.1 (Ne.symm hut)
  · have e : own (upd G t (rsum (G t).1 (G u).1, x')) m' =
        upd (upd (own G { m with current := t }) u rnil) t
          (rsum (own G { m with current := t } t) (own G { m with current := t } u)) := by
      have hsz' : m'.threads.size = m.threads.size := by rw [hm]; exact hsz
      funext v
      have hjv := Mem.goneB_join (m := m) hu0 hr hrl hjn v
      by_cases h : v = t
      · subst h
        rw [own_live ⟨by rw [hsz']; exact ht.1, by
          rw [hjv, if_neg (Ne.symm hut)]; exact ht.2⟩, upd_self, upd_self, hot, hou]
      · rw [upd_ne _ _ h]
        by_cases h' : v = u
        · subst h'
          rw [upd_self]; unfold own
          rw [hjv, if_pos rfl]; simp
        · rw [upd_ne _ _ h']; unfold own
          rw [hjv, if_neg h', hsz', upd_ne _ _ h]
          rfl
    rw [e, show cellsAt S.In m' = cellsAt S.In { m with current := t } by
      simp only [cellsAt, hbl]]
    exact ⟨hoj, hhj⟩
  · rw [upd_snd, hth]; exact hR V hRV

/-- **A join of `u` by `t`**, which runs: `R` gives that `u` is a child of `t` whose handle nobody
consumed (`hrec`). While `t` waits it is at the state `xw`, where `R` holds of the consumed handle
(`hw`), gives `u`'s record (`hrecw`) and excludes a circle of joins (`hcyc`). After the join `R` holds
at `t`'s state `x'` (`hR`). `t` gets `u`'s part, whose ghost value is final, with the read shares that
the two parts gather (`FOwned.gather_of_held`). `h` also has `R` as it was before the end of the
join. -/
theorem Of.join_wp (hP : S.Of P) {u : ThreadId}
    (xw x' : X) (hl : S.live x) (hlw : S.live xw) (hut : u ≠ t) (hu0 : u ≠ 0)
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
    (by rw [hg]; exact hlw) hut hu0 hr rfl rfl rfl hjn fun V hRV => hR _ V _ _ hfin rfl hxt hRV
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
def words (S : ScWords ι X) (A Sz : ι → Nat) (K : ι → BlockKind)
    (V : (i : ι) → BitVec (S.bits i)) : List ι → FAssn
  | [] => emp
  | i :: is => up (bytesAt (S.W i).ptr (A i) (Sz i) (K i) (Enc.encode (V i))) ⋆ words S A Sz K V is

theorem words_mem {A Sz : ι → Nat} {K : ι → BlockKind} {V : (i : ι) → BitVec (S.bits i)} {i : ι} :
    ∀ {is : List ι} {r rF : Res}, Holds m r rF → words S A Sz K V is r → i ∈ is →
      ∃ r' rF', Holds m r' rF' ∧
        up (bytesAt (S.W i).ptr (A i) (Sz i) (K i) (Enc.encode (V i))) r'
  | j :: is, _, rF, hh, hw, hi => by
    obtain ⟨r₁, r₂, hd, rfl, h1, h2⟩ := hw
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨_, _, Holds.split hd hh, h1⟩
    · have hh' : Holds m (rsum r₂ r₁) rF := by rw [rsum_comm hd.symm]; exact hh
      exact words_mem (Holds.split hd.symm hh') h2 hi

theorem words_heap {A Sz : ι → Nat} {K : ι → BlockKind} {V : (i : ι) → BitVec (S.bits i)} :
    ∀ {is : List ι} {r : Res}, words S A Sz K V is r →
      (∀ l, r.heap l ≠ none ↔ ∃ i ∈ is, (S.W i).In l) ∧ r.know = Know.none ∧ r.gh = Ghost.unit
  | [], _, ⟨h1, h2, h3⟩ => ⟨fun l => by simp [h1, FHeap.empty], h2, h3⟩
  | i :: is, _, ⟨r₁, r₂, _, rfl, h1, h2⟩ => by
    obtain ⟨a, b, c⟩ := words_heap h2
    refine ⟨fun l => ?_, by simp [h1.2.1, b, Know.union_none], by simp [h1.2.2, c]⟩
    have e : r₁.heap l ≠ none ↔ (S.W i).In l := by
      rw [up_bytesAt_some h1 (rfl : (S.W i).ptr.block = some (S.W i).b) l,
        show (S.W i).ptr.off.toNat = (S.W i).o by simp [Conc.Word.ptr],
        show (Enc.encode (V i)).size = S.bytes i from (S.W i).enc_size _]
      exact Iff.rfl
    rw [rsum_heap_ne, e, a l]
    simp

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
  have ht : 0 < m.threads.size := by rw [h1]; decide
  obtain ⟨rM, _, hd, rfl, hQ, rW, rY, hdW, rfl, hW, hY⟩ := hF
  obtain ⟨hWl, hWk, hWg⟩ := words_heap hW
  have hWI : ∀ l, rW.heap l ≠ none ↔ S.In l := fun l => by
    rw [hWl]; exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, his i, h⟩⟩
  have hoff : ∀ l, S.In l → rY.heap l = none := fun l hl =>
    (hdW l).resolve_left ((hWI l).mpr hl)
  -- the words hold their values in live blocks, and every access to them was thread `0`'s
  have hw : ∀ i, (S.W i).Ok m (fun _ => True) ALoc.ScOnly ∧ (S.W i).Holds m (V i) := fun i => by
    obtain ⟨rR, -, -, hh⟩ := ho.part ht
    rw [upd_self] at hh
    have hh' : Holds m (rsum (rsum rW rY) rM) (rsum rR rnil) := by rw [rsum_comm hd.symm]; exact hh
    obtain ⟨r', rF', hh₁, hb⟩ :=
      words_mem (Holds.split hdW (Holds.split (r₁ := rsum rW rY) (r₂ := rM) hd.symm hh')) hW
        (his i)
    have hs : (Enc.encode (V i)).size = S.bytes i := (S.W i).enc_size _
    obtain ⟨b, blk, hpb, hblk, hlv, -, hlo, hsz, hA, hk, hx⟩ :=
      hh₁.bytesAt_block hb (by rw [hs]; exact (S.W i).sz_pos)
    cases hpb
    have ho' : (S.W i).ptr.off.toNat = (S.W i).o := by simp [Conc.Word.ptr]
    rw [ho', hs] at hsz hx
    rw [ho'] at hlo
    have hv : (S.W i).Holds m (V i) := by
      rw [Conc.Word.holds_bytes hblk, hx]; exact (S.W i).enc_val _
    refine ⟨Conc.Word.Ok.disc (Conc.Word.Ok.init (v := V i) ⟨blk, hblk, hlv, hsz,
      by rw [hA]; exact hal i, fun e => hK i ?_, hlo⟩ (by simp [hat]) hv fun e he hh => ?_).1
      fun j l hl => ?_, hv⟩
    · rw [e] at hk
      cases h : K i <;> rw [h] at hk <;> first | rfl | cases hk
    · refine (allLe_of_one h1 ?_).on _
      refine (ho.owns 0 ht).1 e he (.inl ?_)
      obtain ⟨hb', y, h2, h3, h4, h5⟩ := hh
      refine ⟨y, h2, h3, ?_⟩
      rw [upd_self, hb']
      exact Res.excl_of_heap (rsum_heap_ne_r (rsum_heap_ne_l
        ((hWI _).mpr ⟨i, rfl, h4, h5⟩)))
    · obtain ⟨h, -⟩ := Conc.Word.loc_get hl
      rw [hat] at h; exact absurd h (Nat.not_lt_zero _)
  refine ⟨rM, hQ, ⟨rY, hY, hoff, ?_⟩, fun i => (hw i).1, fun _ => hon, ?_, V,
    fun i => (hw i).2, ?_⟩
  · have hg := ho.give (a := rM) (rA := rsum rW rY) ht (upd_self _ _ _) hd
    rw [upd_upd, rsum_rnil] at hg
    have e : own (upd (fun _ => (rnil, xn)) 0 (rM, x)) m = upd (fun _ => rnil) 0 rM := by
      rw [own_upd ⟨ht, by simp [Mem.goneB]⟩]
      congr 1; funext u; unfold own; split <;> rfl
    rw [e]
    have hgo := hg.restCells hWI hWk hWg hdW
    exact ⟨hgo, .of_alone (t := 0) hgo fun u hu => upd_ne _ _ hu⟩
  · intro u r hr hu _ _
    have := (Array.getElem?_eq_some_iff.mp hr).1
    rw [h1] at this; exact absurd (Nat.lt_one_iff.mp this) hu
  · rw [upd_snd]; exact hR

/-! ## The end -/

/-- **The end**: thread 0 joined every other thread (`hall`, a fact of `R` at its state `x`). It takes
the words' cells and `Y`, which holds no byte (`hYo`): the rest of the program is one thread's code
on its own memory, by plain accesses too. The words hold the values `V`, of which `R` tells. -/
theorem Of.finish {Tgt : Type} {P : Proto Tgt (Res × X)} (hP : S.Of P)
    (hYo : ∀ r, S.Y r → ∀ l, r.owned l = none) (hl : S.live x)
    (hi : P.inv (upd G 0 (r, x)) m) (hc : m.current = 0)
    (hall : ∀ Y V, Y 0 = x → S.R Y V m.threads → ∀ u < m.threads.size, u ≠ 0 →
      ∃ rec, m.threads[u]? = some rec ∧ rec.joined = true ∧ rec.released = false ∧ rec.joiner = some 0) :
    m.ClocksLe ∧ ∃ V rE, (∀ i, (S.W i).Holds m (V i)) ∧
      S.R (upd (fun u => (G u).2) 0 x) V m.threads ∧
      ((fun r' => r' = r) ⋆ ((fun r' => r' = cellsAt S.In m) ⋆ S.Y)) rE ∧
      FOwned (upd (fun _ => rnil) 0 rE) rnil m := by
  have hi := (hP.inv _ _).mp hi
  obtain ⟨V, hV, hR⟩ := hi.rel
  rw [upd_snd] at hR
  have hj := hall _ V (upd_self _ _ _) hR
  have ht := hi.live (u := 0) (by rw [upd_self]; exact hl)
  have hcl : m.ClocksLe := hi.joined.clocksLe hi.csize hc hj
  obtain ⟨rY, hY, hoff, ho, -⟩ := hi.parts
  have hot : own (upd G 0 (r, x)) m 0 = r := by rw [own_live ht, upd_self]
  have hbyte : ∀ l, (rsum (cellsAt S.In m) rY).owned l ≠ none → S.In l := fun l hl =>
    Classical.byContradiction fun hn => by
      rcases Res.owned_ne.mp hl with h | h
      · rcases rsum_heap_ne.mp h with h | h
        · exact h (cellsAt_none hn)
        · exact Res.owned_of_heap h (hYo _ hY l)
      · refine (Res.owned_ne.mpr (.inr ?_)) (hYo _ hY l)
        simpa [rsum, cellsAt] using h
  have hw : m.Owns 0 (rsum (cellsAt S.In m) rY).owned := fun e he hh => by
    rcases hh with ⟨y, h1, h2, h3⟩ | hb
    · obtain ⟨i, hib, h4, h5⟩ := hbyte _ h3
      have hle : ∀ u < m.threads.size, VClock.le (m.clocks[u]!) (m.clocks[0]!) = true := fun u hu => by
        have := hcl u (by rw [hi.csize]; exact hu); rwa [hc] at this
      rcases (hi.ok i).wfp e he ⟨hib, y, h1, h2, h4, h5⟩ with ⟨-, u, hu, h⟩ | h
      · exact VClock.le_trans h (hle u hu)
      · exact h 0 ht.1 trivial
    · exact (ho.owns 0 ht.1).1 e he (.inr hb)
  have hd := (ho.part ht.1).elim fun _ h => (FHeap.disjoint_union_right.mp h.2.2.disj).2
  rw [hot] at hd
  have hm := ho.move (o' := rsum r (rsum (cellsAt S.In m) rY)) (rO' := rnil) ht.1
    (FHeap.disjoint_empty _) (by rw [rsum_rnil, hot])
    ((hot ▸ ho.owns 0 ht.1 : m.OwnsRes 0 r).addOwns hw)
  have e : upd (own (upd G 0 (r, x)) m) 0 (rsum r (rsum (cellsAt S.In m) rY)) =
      upd (fun _ => rnil) 0 (rsum r (rsum (cellsAt S.In m) rY)) := by
    funext u
    by_cases h : u = 0
    · subst h; rw [upd_self, upd_self]
    · rw [upd_ne _ _ h, upd_ne _ _ h]
      unfold own
      rw [if_neg]
      rintro ⟨hu, hn⟩
      obtain ⟨rec, hr, hjn, hl, -⟩ := hj u hu h
      simp [Mem.goneB, h, hr, hjn, hl] at hn
  rw [e] at hm
  refine ⟨hcl, V, _, hV, hR, ⟨_, _, hd, rfl, rfl, _, _, fun l => ?_, rfl, rfl, hY⟩, hm⟩
  by_cases hl : S.In l
  · exact .inr (hoff l hl)
  · exact .inl (cellsAt_none hl)

end ScWords
end Zig
