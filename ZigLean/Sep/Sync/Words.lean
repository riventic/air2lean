import ZigLean.Sep.Sync.LockRest
import ZigLean.Sep.Sync.Word
import ZigLean.Sep.Thread.Held
import ZigLean.Sep.Thread.ThreadCall
import ZigLean.Sep.Thread.ThreadFacts

/-!
# The parts of threads that share a family of atomic words

What the protocols of a program without a lock have in common, whatever the order of the accesses:
the threads own their parts, and the rest has the cells of a family of atomic words, the resources
that a thread left for another one, and a fixed `rY` (e.g. an extent that pins the words' block).

- `Words ι`: the words, which are apart (`ι` names them).
- `Words.own`: a thread's part, by its ghost value and the thread table.
- `Words.Rest`: the invariant of the parts. It is one fact for every discipline `D` and every value
  clause `DV` of the words: `seq_cst` integers (`ZigLean/Sep/Sync/ScWords.lean`), and words of any
  type at any order (`ZigLean/Sep/Sync/ViewWords.lean`). `pn` lists the **pending** resources: each was a
  part's until its thread left it, with that thread's clock then (`Mem.Held`).
- What each step does to it, and that it keeps the words' writes (`Word.hist`): a thread's own code
  (`Rest.step_wp`), a view shift (`Rest.eupd`), an op at one word (`Rest.wordStep`), a spawn
  (`Rest.fork`), a join call or a detach (`Rest.setRec`), a join (`Rest.join`), a resource left (`Rest.give`) and taken (`Rest.take`), the start
  (`Rest.start`) and the end (`Rest.finish`).
- `Mem.goneB`: the joiner of a thread has its part. A detached thread keeps its part.
- `Words.call_wpCur`: a call of a concurrent function on a thread's own part.

The client's relation between the threads' states and the words' values is not here: it is what the
two protocols differ in.
-/

namespace Zig

open FAssn Conc Conc.Proto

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

/-- One thread has no child. -/
theorem of_one (h1 : m.threads.size = 1) : m.JoinedLe := fun u _ hr hu _ _ => by
  have := (Array.getElem?_eq_some_iff.mp hr).1
  rw [h1] at this; exact absurd (Nat.lt_one_iff.mp this) hu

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
(`Mem.Held.step`, `Words.Rest.partStep`). -/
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

/-! ## The pending resources -/

/-- The pending resources, apart from each other. -/
def psep : List (Res × VClock) → FAssn
  | [] => emp
  | q :: L => (fun r => r = q.1) ⋆ psep L

theorem psep_nil {r : Res} (h : psep [] r) : r = rnil := by
  rw [res_eta r, h.1, h.2.1, h.2.2]

/-- A byte of a pending resource is one of their sum's. -/
theorem psep_owned {q : Res × VClock} {l : Loc} (hl : q.1.owned l ≠ none) :
    ∀ {pn : List (Res × VClock)} {rP : Res}, psep pn rP → q ∈ pn → rP.owned l ≠ none
  | _ :: _, _, ⟨_, _, _, rfl, h1, h2⟩, hq => (Res.owned_sep rfl rfl).mpr <| by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact .inl (h1 ▸ hl)
    · exact .inr (psep_owned hl h2 hq)

/-- A pending resource, picked out of the others. -/
theorem psep_pick {q : Res × VClock} : ∀ {L₁ L₂ : List (Res × VClock)} {rP : Res},
    psep (L₁ ++ q :: L₂) rP → psep (q :: (L₁ ++ L₂)) rP
  | [], _, _, h => h
  | p :: L₁, L₂, rP, h => by
    have h : ((fun r => r = p.1) ⋆ psep (L₁ ++ q :: L₂)) rP := h
    have h := sep_mono_right (fun _ => psep_pick) h
    show ((fun r => r = q.1) ⋆ ((fun r => r = p.1) ⋆ psep (L₁ ++ L₂))) rP
    have e : ((fun r => r = q.1) ⋆ ((fun r => r = p.1) ⋆ psep (L₁ ++ L₂))) =
        ((fun r => r = p.1) ⋆ ((fun r => r = q.1) ⋆ psep (L₁ ++ L₂))) := by ac_rfl
    rw [e]; exact h

/-- The rest `C ⋆ rP ⋆ rY` has the bytes of `C ⋆ rY` and of the pending resources. -/
theorem Res.Covers.of_psep {pn : List (Res × VClock)} {rP : Res} (hp : psep pn rP) (C rY : Res) :
    (rsum C (rsum rP rY)).Covers (rsum C rY) pn where
  rest _ h := (Res.owned_sep rfl rfl).mpr <| ((Res.owned_sep rfl rfl).mp h).imp_right
    fun h => (Res.owned_sep rfl rfl).mpr (.inr h)
  pend _ hq _ hl := (Res.owned_sep rfl rfl).mpr
    (.inr ((Res.owned_sep rfl rfl).mpr (.inl (psep_owned hl hp hq))))

/-! ## The words -/

/-- **A family of atomic words** (module doc). -/
structure Words (ι : Type) where
  bits : ι → Nat
  bytes : ι → Nat
  W : (i : ι) → Conc.Word (bits i) (bytes i)
  /-- The words are apart. -/
  apart : ∀ i j, i ≠ j →
    (W i).b ≠ (W j).b ∨ (W i).o + bytes i ≤ (W j).o ∨ (W j).o + bytes j ≤ (W i).o

namespace Words

variable {ι X : Type}

section Val

variable [DecidableEq ι] {α : ι → Type} {V : (i : ι) → α i} {i j : ι}

/-- `V`, which gives something for each word, with `v` at word `i`. -/
def setV (V : (i : ι) → α i) (i : ι) (v : α i) : (i : ι) → α i :=
  fun j => if h : i = j then h ▸ v else V j

@[simp] theorem setV_self (v : α i) : setV V i v i = v := by simp [setV]

theorem setV_ne (v : α i) (h : j ≠ i) : setV V i v j = V j := by simp [setV, Ne.symm h]

@[simp] theorem setV_same : setV V i (V i) = V := by
  funext j
  by_cases h : j = i
  · subst h; exact setV_self _
  · exact setV_ne _ h

end Val

/-- A thread that a protocol's relation says is live (`ScWords.live_ok`, `ViewWords.live_ok`) exists
and no joiner has its part. -/
theorem live_of {m : Mem} {u : ThreadId}
    (h : u < m.threads.size ∧ (u ≠ 0 →
      (m.threads[u]?).map (fun r => r.joined && !r.released) = some false)) :
    u < m.threads.size ∧ m.goneB u = false := by
  refine ⟨h.1, ?_⟩
  unfold Mem.goneB
  by_cases h0 : u = 0
  · simp [h0]
  · rw [h.2 h0]; simp

section Own

/-- Thread `u`'s part: a thread that does not exist or was joined has none. A detached one keeps its
part. -/
def own (G : ThreadId → Res × X) (m : Mem) (u : ThreadId) : Res :=
  if u < m.threads.size ∧ m.goneB u = false then (G u).1 else rnil

variable {G : ThreadId → Res × X} {m m' : Mem} {t : ThreadId} {r : Res} {x : X}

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

/-- The one thread's part. -/
theorem own_one (ht : 0 < m.threads.size) {xn : X} :
    own (upd (fun _ => (rnil, xn)) 0 (r, x)) m = upd (fun _ => rnil) 0 r := by
  rw [own_upd ⟨ht, by simp [Mem.goneB]⟩]
  congr 1; funext u; unfold own; split <;> rfl

/-- The parts after a spawn of `c` by `t`. -/
theorem own_fork {c : ThreadId} {r₁ r₂ : Res} {x₀ x₁ : X} {o : ThreadId → Res}
    (ho : ∀ u, u ≠ t → o u = own G m u) (ht : t < m.threads.size ∧ m.goneB t = false)
    (hf : (Thread.fork.run { m with current := t }).run = some (.ok (c, m'))) :
    own (upd (upd G c (r₂, x₀)) t (r₁, x₁)) m' = upd (upd o t r₁) c r₂ := by
  obtain ⟨hc, hm⟩ := fork_eq hf
  have hct : t ≠ c := by rw [hc]; exact Nat.ne_of_lt ht.1
  funext u
  have hj := congrFun (Mem.goneB_fork hf) u
  have hsz : m'.threads.size = m.threads.size + 1 := by rw [hm]; simp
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
    · rw [upd_ne _ _ h', upd_ne _ _ h, ho u h]
      unfold own
      rw [hj, hsz, upd_ne _ _ h, upd_ne _ _ h']
      have : u < m.threads.size + 1 ↔ u < m.threads.size := by
        rw [hc] at h'; unfold ThreadId at *; omega
      simp only [this]

/-- The parts after a join of `u` by `t`, which takes its part. -/
theorem own_join {u : ThreadId} {x' : X} (ht : t < m.threads.size ∧ m.goneB t = false)
    (hut : u ≠ t) (hu0 : u ≠ 0) {rec : ThreadRec} (hr : m.threads[u]? = some rec)
    (hrl : rec.released = false)
    (hj : ((Thread.join u).run { m with current := t }).run = some (.ok ((), m'))) :
    own (upd G t (rsum (own G m t) (own G m u), x')) m' =
      upd (upd (own G m) u rnil) t (rsum (own G m t) (own G m u)) := by
  have hsz : m'.threads.size = m.threads.size := by
    obtain ⟨_, _, _, hm, hsz, -⟩ := join_mem hj; rw [hm]; exact hsz
  funext v
  have hjv := Mem.goneB_join (m := m) hu0 hr hrl hj v
  by_cases h : v = t
  · subst h
    rw [own_live ⟨by rw [hsz]; exact ht.1, by rw [hjv, if_neg (Ne.symm hut)]; exact ht.2⟩,
      upd_self, upd_self]
  · rw [upd_ne _ _ h]
    by_cases h' : v = u
    · subst h'
      rw [upd_self]; unfold own
      rw [hjv, if_pos rfl]; simp
    · rw [upd_ne _ _ h']; unfold own
      rw [hjv, if_neg h', hsz, upd_ne _ _ h]

/-- A change of `u`'s record that keeps whether a joiner has `u`'s part (`Mem.goneB`) keeps the
parts. -/
theorem own_set {u : ThreadId} {rec rec' : ThreadRec} (hr : m.threads[u]? = some rec)
    (h : (rec'.joined && !rec'.released) = (rec.joined && !rec.released)) :
    own G { m with threads := m.threads.set! u rec' } = own G m := by
  have hsz : (m.threads.set! u rec').size = m.threads.size := by simp
  funext v; unfold own; rw [Mem.goneB_set hr h]; simp only [hsz]

/-- Once thread 0 joined every other thread, it has the one part. -/
theorem own_alone (hall : ∀ u < m.threads.size, u ≠ 0 →
    ∃ rec, m.threads[u]? = some rec ∧ rec.joined = true ∧ rec.released = false ∧
      rec.joiner = some 0) {u : ThreadId}
    (h : u ≠ 0) : own G m u = rnil := by
  unfold own
  rw [if_neg]
  rintro ⟨hu, hn⟩
  obtain ⟨rec, hr, hjn, hl, -⟩ := hall u hu h
  simp [Mem.goneB, h, hr, hjn, hl] at hn

end Own

variable (S : Words ι)

/-- A byte of one of the words. -/
def In (l : Loc) : Prop := ∃ i, (S.W i).In l

noncomputable instance (l : Loc) : Decidable (S.In l) := Classical.propDecidable _

/-- **The parts and the rest** (module doc): the parts `ow`, the pending resources `pn` (`rP` is their
sum) and the fixed rest `rY`. -/
structure Rest (D : (VClock → Prop) → ALoc → Prop) (DV : ι → Array Byte → Prop) (rY : Res)
    (pn : List (Res × VClock)) (ow : ThreadId → Res) (m : Mem) : Prop where
  parts : ∃ rP, psep pn rP ∧ FHeap.Disjoint rP.heap rY.heap ∧
    (∀ l, S.In l → (rsum rP rY).heap l = none) ∧
    FOwned ow (rsum (cellsAt S.In m) (rsum rP rY)) m ∧ m.Held ow (rsum (cellsAt S.In m) rY) pn
  ok : ∀ i, (S.W i).Ok m (fun _ => True) D (DV i)
  joined : m.JoinedLe

variable {S} {D : (VClock → Prop) → ALoc → Prop} {DV : ι → Array Byte → Prop} {rY : Res}
  {pn : List (Res × VClock)} {ow : ThreadId → Res} {m m' : Mem} {t : ThreadId}

/-- A byte of one word is not one of another's. -/
theorem notIn {i j : ι} (h : i ≠ j) {l : Loc} (hl : (S.W j).In l) : ¬ (S.W i).In l :=
  Conc.Word.notIn_apart (S.apart i j h) hl

namespace Rest

/-- With nothing pending the rest is the words' cells and `rY`. -/
theorem of_nil (hoff : ∀ l, S.In l → rY.heap l = none)
    (ho : FOwned ow (rsum (cellsAt S.In m) rY) m) (hh : m.Held ow (rsum (cellsAt S.In m) rY))
    (hok : ∀ i, (S.W i).Ok m (fun _ => True) D (DV i)) (hj : m.JoinedLe) :
    S.Rest D DV rY [] ow m :=
  ⟨⟨rnil, ⟨rfl, rfl, rfl⟩, fun _ => .inl rfl, by rw [rnil_rsum]; exact hoff,
    by rw [rnil_rsum]; exact ho, hh⟩, hok, hj⟩

theorem nil (hr : S.Rest D DV rY [] ow m) : (∀ l, S.In l → rY.heap l = none) ∧
    FOwned ow (rsum (cellsAt S.In m) rY) m ∧ m.Held ow (rsum (cellsAt S.In m) rY) := by
  obtain ⟨rP, hp, -, hoff, ho, hh⟩ := hr.parts
  obtain rfl := psep_nil hp
  rw [rnil_rsum] at hoff ho
  exact ⟨hoff, ho, hh⟩

theorem csize (hr : S.Rest D DV rY pn ow m) : m.clocks.size = m.threads.size := by
  obtain ⟨_, -, -, -, ho, -⟩ := hr.parts
  exact ho.csize

theorem cellIn (hr : S.Rest D DV rY pn ow m) {l : Loc} (hl : S.In l) : m.heap l ≠ none :=
  let ⟨i, hi'⟩ := hl
  (hr.ok i).cellIn hi'

/-- The pending resources in another order. -/
theorem perm {q : Res × VClock} {L₁ L₂ : List (Res × VClock)}
    (hr : S.Rest D DV rY (L₁ ++ q :: L₂) ow m) : S.Rest D DV rY (q :: (L₁ ++ L₂)) ow m := by
  obtain ⟨rP, hp, hd, hoff, ho, hh⟩ := hr.parts
  have hm : ∀ q', q' ∈ L₁ ++ q :: L₂ ↔ q' ∈ q :: (L₁ ++ L₂) := fun q' => by simp [or_left_comm]
  refine ⟨⟨rP, psep_pick hp, hd, hoff, ho, fun e he x h1 h2 hx hv => ?_, fun q' hq' =>
    hh.writes q' ((hm q').mpr hq')⟩, hr.ok, hr.joined⟩
  exact (hh.holder e he x h1 h2 hx (hv.imp_right fun ⟨q', hq', h⟩ => ⟨q', (hm q').mpr hq', h⟩)).imp_right
    fun ⟨q', hq', h⟩ => ⟨q', (hm q').mp hq', h⟩

/-- Two threads' parts are apart. -/
theorem disj (hr : S.Rest D DV rY pn ow m) {u v : ThreadId} (hu : u < m.threads.size)
    (hv : v < m.threads.size) (huv : u ≠ v) : FHeap.Disjoint (ow u).heap (ow v).heap := by
  obtain ⟨_, -, -, -, ho, -⟩ := hr.parts
  exact ho.disj hu hv huv

/-- The current thread owns its part, in a memory whose messages are covered: what a call on the part
starts and goes on with (`WP.call_steps`). -/
theorem part (hr : S.Rest D DV rY pn ow m) (hc : m.current = t) (ht : t < m.threads.size) :
    (∃ rF, Holds m ⟨(ow t).heap, (ow t).know, (ow t).gh.add (Ghost.cur t)⟩ rF) ∧ m.FConc ∧
      m.OwnsRes t (ow t) ∧ m.MsgCov := by
  obtain ⟨_, -, -, -, ho, -⟩ := hr.parts
  obtain ⟨_, hR, -, hh⟩ := ho.part ht
  exact ⟨⟨_, by have := hh.addCur (ho.part_noCur hR); rwa [hc] at this⟩,
    ⟨by rw [hc, ho.csize]; exact ht, ho.conc.1, ho.conc.2.1⟩, ho.owns t ht,
    ho.conc.2.2⟩

variable [Conc.Word.LocDisc D]

/-- It reads no current thread. -/
theorem stop (hr : S.Rest D DV rY pn ow m) (t : ThreadId) :
    S.Rest D DV rY pn ow { m with current := t } := by
  obtain ⟨rP, hp, hd, hoff, ho, hh⟩ := hr.parts
  exact ⟨⟨rP, hp, hd, hoff, ho.current t, ⟨hh.holder, hh.writes⟩⟩,
    fun i => ((hr.ok i).fields_size (m' := { m with current := t }) rfl rfl rfl rfl
      fun _ => VClock.le_refl _).1, hr.joined⟩

/-! ### An op at one word -/

/-- **An op at word `i`**, which stays valid (`hok`): the parts, the pending resources and the other
words' writes stay. -/
theorem wordStep {i : ι} (hr : S.Rest D DV rY pn ow m) (ht : m.goneB m.current = false)
    (hok : (S.W i).Ok m' (fun _ => True) D (DV i)) (hs : RestStep (S.W i).In m m')
    (hf : ∀ hF : Heap, (∀ x, (S.W i).o ≤ x → x < (S.W i).o + S.bytes i → hF ((S.W i).b, x) = none) →
      FStepIn hF m m') :
    S.Rest D DV rY pn ow m' ∧ ∀ j, j ≠ i → (S.W j).hist m' = (S.W j).hist m := by
  obtain ⟨rP, hp, hd, hoff, ho, hh⟩ := hr.parts
  -- another word is in the frame of the op
  have hoth : ∀ j, j ≠ i → (S.W j).Ok m' (fun _ => True) D (DV j) ∧
      (S.W j).hist m' = (S.W j).hist m := fun j hj => by
    have hf := hf (fun l => if (S.W j).In l then m.heap l else none) fun y h1 h2 =>
      if_neg (notIn hj ⟨rfl, h1, h2⟩)
    have hwF : ∀ l, (S.W j).In l →
        (fun l => if (S.W j).In l then m.heap l else none) l ≠ none := fun l hl => by
      simp only [if_pos hl]; exact (hr.ok j).cellIn hl
    have hc : ∀ l, (S.W j).In l → (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm :=
      fun l hl => by rw [hs.heap l (notIn (Ne.symm hj) hl)]
    exact ⟨(hr.ok j).fstep hf hwF hc, Conc.Word.hist_fstep (hr.ok j) hf hwF hc⟩
  -- the rest has a word's byte as a cell, so nobody has a share of it
  have hcell : ∀ l, S.In l → (rsum (cellsAt S.In m) (rsum rP rY)).heap l ≠ none := fun l hl =>
    rsum_heap_ne_l (cellsAt_some hl (hr.cellIn hl))
  refine ⟨⟨⟨rP, hp, hd, hoff, ho.restStep (hs.mono (fun l hl => ⟨i, hl⟩) fun l hl => hr.cellIn hl)
    (fun l hl => hr.cellIn hl) hoff, ?_⟩, fun j => ?_,
    hr.joined.fstep ht (hf (fun _ => none) fun _ _ _ => rfl)⟩, fun j hj => (hoth j hj).2⟩
  · -- the op touches only bytes of the rest
    refine hh.frame (hf (fun l => if (S.W i).In l then none else m.heap l)
      fun y h1 h2 => if_pos ⟨rfl, h1, h2⟩) (fun l hl => ?_) (fun v l hv hl => ?_) fun q hq l hl => ?_
    · refine Classical.byContradiction fun hn => ?_
      rcases (Res.owned_sep rfl rfl).mp hn with h | h
      · refine (Res.owned_sep rfl rfl).mpr (.inl (Res.owned_of_heap ?_)) hl
        have hin : S.In l := Classical.byContradiction fun hn => h (cellsAt_owned_none hn)
        exact cellsAt_some hin fun e => (by
          by_cases hw : (S.W i).In l
          · exact hok.cellIn hw e
          · rw [hs.heap l hw] at e; exact hr.cellIn hin e)
      · exact (Res.owned_sep rfl rfl).mpr (.inr h) hl
    · rw [if_neg fun hw => (Res.owned_sep rfl rfl).mpr (.inl (Res.owned_of_heap
        (cellsAt_some ⟨i, hw⟩ (hr.cellIn ⟨i, hw⟩)))) hl]
      exact ho.live_of_owned hv
    · have hP := psep_owned hl hp hq
      have hR : (rsum (cellsAt S.In m) (rsum rP rY)).owned l ≠ none :=
        (Res.Covers.of_psep hp _ _).pend q hq l hl
      rw [if_neg fun hw => ?_]
      · exact ho.rest_live hR
      · have hns := ho.rest_noShare (hcell l ⟨i, hw⟩)
        rcases Res.owned_ne.mp hP with h | h
        · exact rsum_heap_ne_l h (hoff l ⟨i, hw⟩)
        · refine hns ?_
          simp only [Ghost.add_share]
          exact SCell.pos_add_iff.mpr (.inr (SCell.pos_add_iff.mpr (.inl h)))
  · by_cases h : j = i
    · subst h; exact hok
    · exact (hoth j h).1

/-! ### A thread's own code -/

/-- **A step of `t` on its part** (the other parts and the rest framed). -/
theorem partStep {r' rP rR : Res} {hO : Heap} (hr : S.Rest D DV rY pn ow m) (hcu : m.current = t)
    (ht : m.goneB t = false) (hp : psep pn rP) (hd : FHeap.Disjoint rP.heap rY.heap)
    (hoff : ∀ l, S.In l → (rsum rP rY).heap l = none)
    (ho' : FOwned (upd ow t r') (rsum (cellsAt S.In m) (rsum rP rY)) m')
    (hh' : m'.Held (upd ow t r') (rsum (cellsAt S.In m) rY) pn)
    (hf : FStepIn (rsum rR (rsum (cellsAt S.In m) (rsum rP rY))).owned m m'
      ((rsum rR (rsum (cellsAt S.In m) (rsum rP rY))).shared.inter hO)) :
    S.Rest D DV rY pn (upd ow t r') m' ∧ ∀ i, (S.W i).hist m' = (S.W i).hist m := by
  -- the words' cells are the rest's, so in the frame, and no share
  have hcell : ∀ l, S.In l → ∃ c, m.heap l = some c ∧
      (rsum (cellsAt S.In m) (rsum rP rY)).heap l = some ⟨c, none⟩ := fun l hl => by
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (hr.cellIn hl)
    exact ⟨c, hc, by simp only [FHeap.union_apply, cellsAt_of hl, hc]; rfl⟩
  have hwF : ∀ l, S.In l →
      ((rsum rR (rsum (cellsAt S.In m) (rsum rP rY))).owned.diff
        ((rsum rR (rsum (cellsAt S.In m) (rsum rP rY))).shared.inter hO)) l ≠ none := fun l hl => by
    obtain ⟨c, -, hc⟩ := hcell l hl
    have hh : (rsum rR (rsum (cellsAt S.In m) (rsum rP rY))).heap l ≠ none :=
      rsum_heap_ne_r (by rw [hc]; nofun)
    unfold Heap.diff
    rw [if_pos (Classical.byContradiction fun hn =>
      hh (Res.shared_ne.mp (Heap.inter_ne.mp hn).1).1)]
    exact Res.owned_of_heap hh
  have hc : ∀ l, S.In l → (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm := fun l hl => by
    obtain ⟨c, hc, hr⟩ := hcell l hl
    rw [ho'.rest_cell hr, hc]; rfl
  refine ⟨⟨⟨rP, hp, hd, hoff, ?_, ?_⟩,
    fun i => (hr.ok i).fstep hf.unread (fun l hl => hwF l ⟨i, hl⟩) fun l hl => hc l ⟨i, hl⟩,
    hr.joined.fstep (by rw [hcu]; exact ht) hf⟩,
    fun i => Conc.Word.hist_fstep (hr.ok i) hf.unread (fun l hl => hwF l ⟨i, hl⟩)
      fun l hl => hc l ⟨i, hl⟩⟩
  · refine ho'.restCells (fun l => ⟨fun h => Classical.byContradiction fun hn => h (cellsAt_none hn),
      fun h => cellsAt_some h (hr.cellIn h)⟩) rfl rfl fun l => ?_
    by_cases h : S.In l
    · exact .inr (hoff l h)
    · exact .inl (cellsAt_none h)
  · exact hh'.rest fun l hl => (Res.owned_sep rfl rfl).mpr <| ((Res.owned_sep rfl rfl).mp hl).imp_left
      fun h => by
        have hin : S.In l := Classical.byContradiction fun hn => h (cellsAt_owned_none hn)
        refine Res.owned_of_heap (cellsAt_some hin fun e' => ?_)
        have := hc l hin
        rw [e'] at this
        exact hr.cellIn hin (Option.map_eq_none_iff.mp this.symm)

/-- **A step of a thread's own code**: a thread triple on its part and the token `cur t`. -/
theorem step_wpCur {Tgt α γ : Type} {P : Proto Tgt γ} {G : ThreadId → γ} {n : Nat} {e : MemM α}
    {Pa : FAssn} {Qa : α → FAssn} (hr : S.Rest D DV rY pn ow m) (hc : m.current = t)
    (ht : t < m.threads.size ∧ m.goneB t = false)
    (htt : FTTriple (Pa ⋆ cur t) e (fun a => Qa a ⋆ cur t)) (hpa : Pa (ow t))
    {Q : α → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ a m' r', (e.run m).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
      m'.threads = m.threads → m'.born = m.born →
      (∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true) →
      S.Rest D DV rY pn (upd ow t r') m' → (∀ i, (S.W i).hist m' = (S.W i).hist m) → Q a G m' n)
    (hret : P.Partial ∨ FTTReturns (Pa ⋆ cur t) e) :
    P.WP t (ConcM.liftMem e : ConcM Tgt α) Q G m n := by
  obtain ⟨rP, hp, hd, hoff, ho, hh⟩ := hr.parts
  refine WP.liftMem_fownedCurR htt ho hc ht.1 hpa (fun a m' r' hrun ho' hq ⟨rR, hR, hs⟩ => ?_) hret
  have ⟨h1, h2⟩ := hr.partStep hc ht.2 hp hd hoff ho'
    (hh.step ho (.of_psep hp _ _) hc ht.1 ho' ⟨rR, hR, hs⟩) hs
  exact h a m' r' hrun hq (hs.current.trans hc) hs.threads hs.born hs.clock h1 h2

/-- `step_wpCur` of a thread triple that does not name the running thread. -/
theorem step_wp {Tgt α γ : Type} {P : Proto Tgt γ} {G : ThreadId → γ} {n : Nat} {e : MemM α}
    {Pa : FAssn} {Qa : α → FAssn} (hr : S.Rest D DV rY pn ow m) (hc : m.current = t)
    (ht : t < m.threads.size ∧ m.goneB t = false) (htt : FTTriple Pa e Qa) (hpa : Pa (ow t))
    {Q : α → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ a m' r', (e.run m).run = some (.ok (a, m')) → Qa a r' → m'.current = t →
      m'.threads = m.threads → m'.born = m.born →
      (∀ u : ThreadId, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true) →
      S.Rest D DV rY pn (upd ow t r') m' → (∀ i, (S.W i).hist m' = (S.W i).hist m) → Q a G m' n)
    (hret : P.Partial ∨ FTTReturns Pa e) :
    P.WP t (ConcM.liftMem e : ConcM Tgt α) Q G m n :=
  hr.step_wpCur hc ht htt.frame hpa h (hret.imp_right fun hx m _ _ hh ⟨_, _, hd, e, hp, _⟩ hcm ho => by
    subst e; exact hx m _ _ (Holds.split hd hh) hp hcm (ho.sepL rfl rfl))

/-- **A view shift on `t`'s part** (`EUpd`), without a step. -/
theorem eupd {Pa Qa : FAssn} (hr : S.Rest D DV rY pn ow m) (hc : m.current = t)
    (ht : t < m.threads.size ∧ m.goneB t = false) (hpa : Pa (ow t)) (hu : EUpd Pa Qa) :
    ∃ r', Qa r' ∧ S.Rest D DV rY pn (upd ow t r') m := by
  obtain ⟨rP, hp, hd, hoff, ho, hh⟩ := hr.parts
  obtain ⟨r', hq, ho', hs⟩ := ho.eupd_step hc ht.1 hpa hu
  have ⟨_, _, hs'⟩ := hs
  exact ⟨r', hq, (hr.partStep hc ht.2 hp hd hoff ho'
    (hh.step ho (.of_psep hp _ _) hc ht.1 ho' hs) hs').1⟩

/-! ### The threads -/

/-- **A spawn of `c` by `t`**, which gives it `r₂` of its part `r₁ ⋆ r₂`. -/
theorem fork {c : ThreadId} {r₁ r₂ : Res} (hr : S.Rest D DV rY pn ow m)
    (ht : t < m.threads.size ∧ m.goneB t = false) (hsplit : ow t = rsum r₁ r₂)
    (hd : FHeap.Disjoint r₁.heap r₂.heap)
    (hf : (Thread.fork.run { m with current := t }).run = some (.ok (c, m'))) :
    S.Rest D DV rY pn (upd (upd ow t r₁) c r₂) m' ∧ ∀ i, (S.W i).hist m' = (S.W i).hist m := by
  obtain ⟨rP, hp, hdP, hoff, ho, hh⟩ := hr.parts
  have hw := fun i => (hr.ok i).fork_native ht.1 hr.csize hf
  have hbl : m'.heap = m.heap := by rw [(fork_eq hf).2]; rfl
  have hce : cellsAt S.In m' = cellsAt S.In m := by simp only [cellsAt, hbl]
  exact ⟨⟨⟨rP, hp, hdP, hoff, by rw [hce]; exact ho.fork ht.1 hsplit hd hf,
    by rw [hce]; exact hh.fork ho ht.1 hsplit hf⟩, fun i => (hw i).1,
    hr.joined.fork hr.csize ht.1 ht.2 hf⟩, fun i => (hw i).2⟩

/-- **A change of `u`'s record** that leaves `u` without a joiner that is done (`hj`): a join call
(`Thread.claim`: the record gets its joiner), or a detach. The parts follow by `own_set`. -/
theorem setRec {u : ThreadId} {rec' : ThreadRec} (hr : S.Rest D DV rY pn ow m)
    (hj : rec'.joined = false ∨ rec'.released = true)
    (htls : u < m.threads.size → rec'.tls = m.tlsOf u) :
    S.Rest D DV rY pn ow { m with threads := m.threads.set! u rec' } := by
  obtain ⟨rP, hp, hdP, hoff, ho, hh⟩ := hr.parts
  exact ⟨⟨rP, hp, hdP, hoff, ho.setThread u _ htls, ⟨hh.holder, hh.writes⟩⟩, fun i =>
    ((hr.ok i).fields_size (m' := { m with threads := m.threads.set! u rec' }) rfl rfl rfl (by simp)
      fun _ => VClock.le_refl _).1, hr.joined.set hj⟩

/-- **The end of a join of `u` by `t`**, which consumed the handle; it gets `u`'s part, with the read shares that the two parts
gather (`FOwned.gather_of_held`). -/
theorem join {u : ThreadId} {rec : ThreadRec} (hr : S.Rest D DV rY pn ow m)
    (ht : t < m.threads.size ∧ m.goneB t = false) (hut : u ≠ t) (hrec : m.threads[u]? = some rec)
    (hwt : rec.joiner = some t)
    (hjn : ((Thread.join u).run { m with current := t }).run = some (.ok ((), m'))) :
    S.Rest D DV rY pn (upd (upd ow u rnil) t (rsum (ow t) (ow u))) m' ∧
      ∀ i, (S.W i).hist m' = (S.W i).hist m := by
  obtain ⟨rP, hp, hdP, hoff, ho, hh⟩ := hr.parts
  obtain ⟨cs, ts, so, hm, hsz, hcl, -⟩ := join_mem hjn
  have hbl : m'.heap = m.heap := by rw [hm]; rfl
  have hce : cellsAt S.In m' = cellsAt S.In m := by simp only [cellsAt, hbl]
  have hw := fun i => (hr.ok i).fields_size (m' := m') (by rw [hm]) (by rw [hm]) (by rw [hm])
    (by rw [hm]; exact hsz) fun v => by rw [hm]; exact hcl v
  exact ⟨⟨⟨rP, hp, hdP, hoff, by
      rw [hce]; exact ho.join ht.1 hut hjn (ho.gather_of_held hh (.of_psep hp _ _) ht.1 hut hjn),
    by rw [hce]; exact hh.join (by rw [ho.csize]; exact ht.1) hut hjn⟩, fun i => (hw i).1,
    hr.joined.join hr.csize ht.1 ht.2 hrec hwt hut hjn⟩, fun i => (hw i).2⟩

/-! ### A resource left in the rest -/

omit [Conc.Word.LocDisc D] in
/-- **Give**: `t` leaves `rA` of its part `a ⋆ rA`; it is pending at `t`'s clock. -/
theorem give {a rA : Res} (hr : S.Rest D DV rY pn ow m) (ht : t < m.threads.size)
    (hsplit : ow t = rsum a rA) (hd : FHeap.Disjoint a.heap rA.heap) :
    S.Rest D DV rY ((rA, m.clocks[t]!) :: pn) (upd ow t a) m := by
  obtain ⟨rP, hp, hdP, hoff, ho, hh⟩ := hr.parts
  -- `rA` is apart from the rest
  have hAO : FHeap.Disjoint rA.heap (rsum (cellsAt S.In m) (rsum rP rY)).heap := by
    obtain ⟨_, -, -, hp'⟩ := ho.part ht
    have := (FHeap.disjoint_union_right.mp hp'.disj).2
    rw [hsplit] at this
    exact (FHeap.disjoint_union_left.mp this).2
  obtain ⟨hAC, hAZ⟩ := FHeap.disjoint_union_right.mp hAO
  obtain ⟨hAP, hAY⟩ := FHeap.disjoint_union_right.mp hAZ
  have e : rsum rA (rsum (cellsAt S.In m) (rsum rP rY)) =
      rsum (cellsAt S.In m) (rsum (rsum rA rP) rY) := by
    rw [rsum_left_comm hAC, rsum_assoc]
  refine ⟨⟨rsum rA rP, ⟨rA, rP, hAP, rfl, rfl, hp⟩, FHeap.disjoint_union_left.mpr ⟨hAY, hdP⟩,
    fun l hl => ?_, e ▸ ho.give ht hsplit hd, hh.give ho ht hsplit⟩, hr.ok, hr.joined⟩
  rw [rsum_assoc]
  refine rsum_heap_none.mpr ⟨(hAO l).resolve_right ?_, hoff l hl⟩
  exact rsum_heap_ne_l (cellsAt_some hl (hr.cellIn hl))

omit [Conc.Word.LocDisc D] in
/-- **Take**: `t`, whose clock is above that of the pending `rA`, takes it. -/
theorem take {rA : Res} {cl : VClock} (hr : S.Rest D DV rY ((rA, cl) :: pn) ow m)
    (ht : t < m.threads.size) (hle : VClock.le cl (m.clocks[t]!) = true) :
    FHeap.Disjoint (ow t).heap rA.heap ∧ S.Rest D DV rY pn (upd ow t (rsum (ow t) rA)) m := by
  obtain ⟨_, ⟨rA', rP, hAP, rfl, h1, hp⟩, hdP, hoff, ho, hh⟩ := hr.parts
  obtain rfl : rA' = rA := h1
  obtain ⟨hAY, hPY⟩ := FHeap.disjoint_union_left.mp hdP
  have hAin : ∀ l, S.In l → rA'.heap l = none ∧ (rsum rP rY).heap l = none := fun l hl => by
    have := hoff l hl; rw [rsum_assoc] at this; exact rsum_heap_none.mp this
  have hAC : FHeap.Disjoint rA'.heap (cellsAt S.In m).heap := fun l => by
    by_cases hl : S.In l
    · exact .inl (hAin l hl).1
    · exact .inr (cellsAt_none hl)
  have hAO : FHeap.Disjoint rA'.heap (rsum (cellsAt S.In m) (rsum rP rY)).heap :=
    FHeap.disjoint_union_right.mpr ⟨hAC, FHeap.disjoint_union_right.mpr ⟨hAP, hAY⟩⟩
  have e : rsum (cellsAt S.In m) (rsum (rsum rA' rP) rY) =
      rsum rA' (rsum (cellsAt S.In m) (rsum rP rY)) := by
    rw [rsum_assoc, rsum_left_comm hAC]
  rw [e] at ho
  have hown := hh.owns_take ho (.of_psep hp _ _) hAO ht hle
  obtain ⟨_, -, -, hpt⟩ := ho.part ht
  exact ⟨(FHeap.disjoint_union_right.mp (FHeap.disjoint_union_right.mp hpt.disj).2).1,
    ⟨rP, hp, hPY, fun l hl => (hAin l hl).2, ho.take ht hAO hown, hh.take hle⟩, hr.ok, hr.joined⟩

end Rest

/-! ## The start and the end -/

/-- The bytes `B` of the words `is`: word `i` in a block of `Sz i` bytes and kind `K i` at the address
`A i`. -/
def words (S : Words ι) (A Sz : ι → Nat) (K : ι → BlockKind) (B : ι → Array Byte) : List ι → FAssn
  | [] => emp
  | i :: is => up (bytesAt (S.W i).ptr (A i) (Sz i) (K i) (B i)) ⋆ words S A Sz K B is

theorem words_mem {A Sz : ι → Nat} {K : ι → BlockKind} {B : ι → Array Byte} {i : ι} :
    ∀ {is : List ι} {r rF : Res}, Holds m r rF → words S A Sz K B is r → i ∈ is →
      ∃ r' rF', Holds m r' rF' ∧ up (bytesAt (S.W i).ptr (A i) (Sz i) (K i) (B i)) r'
  | j :: is, _, rF, hh, hw, hi => by
    obtain ⟨r₁, r₂, hd, rfl, h1, h2⟩ := hw
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨_, _, Holds.split hd hh, h1⟩
    · have hh' : Holds m (rsum r₂ r₁) rF := by rw [rsum_comm hd.symm]; exact hh
      exact words_mem (Holds.split hd.symm hh') h2 hi

theorem words_heap {A Sz : ι → Nat} {K : ι → BlockKind} {B : ι → Array Byte}
    (hB : ∀ i, (B i).size = S.bytes i) :
    ∀ {is : List ι} {r : Res}, words S A Sz K B is r →
      (∀ l, r.heap l ≠ none ↔ ∃ i ∈ is, (S.W i).In l) ∧ r.know = Know.none ∧ r.gh = Ghost.unit
  | [], _, ⟨h1, h2, h3⟩ => ⟨fun l => by simp [h1, FHeap.empty], h2, h3⟩
  | i :: is, _, ⟨r₁, r₂, _, rfl, h1, h2⟩ => by
    obtain ⟨a, b, c⟩ := words_heap hB h2
    refine ⟨fun l => ?_, by simp [h1.2.1, b, Know.union_none], by simp [h1.2.2, c]⟩
    have e : r₁.heap l ≠ none ↔ (S.W i).In l := by
      rw [up_bytesAt_some h1 (rfl : (S.W i).ptr.block = some (S.W i).b) l,
        show (S.W i).ptr.off.toNat = (S.W i).o by simp [Conc.Word.ptr], hB i]
      exact Iff.rfl
    rw [rsum_heap_ne, e, a l]
    simp

namespace Rest

variable [Conc.Word.LocDisc D]

/-- **The start**: the one thread `0` has the words' bytes `B` (`is` names every word), aligned in
writable blocks, beside `Y` and what it keeps (`Q`); no atomic location is in a word's block yet
(`hat`). Each word has one write, of no clock, with its bytes. -/
theorem start {r : Res} {Q Y : FAssn} {A Sz : ι → Nat} {K : ι → BlockKind} {B : ι → Array Byte}
    {is : List ι} (ho : FOwned (upd (fun _ => rnil) 0 r) rnil m)
    (hF : (Q ⋆ (words S A Sz K B is ⋆ Y)) r) (his : ∀ i, i ∈ is)
    (hB : ∀ i, (B i).size = S.bytes i) (hDV : ∀ i, DV i (B i))
    (hal : ∀ i, (A i + (S.W i).o) % S.bytes i = 0) (hK : ∀ i, K i ≠ .constGlobal)
    (h1 : m.threads.size = 1) (hat : ∀ l ∈ m.atomics, ∀ i, l.block ≠ (S.W i).b) :
    ∃ rM rY, Q rM ∧ Y rY ∧ S.Rest D DV rY [] (upd (fun _ => rnil) 0 rM) m ∧
      ∀ i, curBytes m (S.W i).b (S.W i).o (S.bytes i) = B i ∧
        (S.W i).hist m = #[⟨B i, #[], #[]⟩] := by
  have ht : 0 < m.threads.size := by rw [h1]; decide
  obtain ⟨rM, _, hd, rfl, hQ, rW, rY, hdW, rfl, hW, hY⟩ := hF
  obtain ⟨hWl, hWk, hWg⟩ := words_heap hB hW
  have hWI : ∀ l, rW.heap l ≠ none ↔ S.In l := fun l => by
    rw [hWl]; exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, his i, h⟩⟩
  -- the words hold their values in live blocks, and every access to them was thread `0`'s
  have hw : ∀ i, (S.W i).Ok m (fun _ => True) D (DV i) ∧
      curBytes m (S.W i).b (S.W i).o (S.bytes i) = B i ∧
      (S.W i).hist m = #[⟨B i, #[], #[]⟩] := fun i => by
    obtain ⟨rR, -, -, hh⟩ := ho.part ht
    rw [upd_self] at hh
    have hh' : Holds m (rsum (rsum rW rY) rM) (rsum rR rnil) := by rw [rsum_comm hd.symm]; exact hh
    obtain ⟨r', rF', hh₁, hb⟩ :=
      words_mem (Holds.split hdW (Holds.split (r₁ := rsum rW rY) (r₂ := rM) hd.symm hh')) hW
        (his i)
    obtain ⟨b, blk, hpb, hblk, hlv, -, hlo, hsz, hA, hk, hx⟩ :=
      hh₁.bytesAt_block hb (by rw [hB i]; exact (S.W i).sz_pos)
    cases hpb
    have ho' : (S.W i).ptr.off.toNat = (S.W i).o := by simp [Conc.Word.ptr]
    rw [ho', hB i] at hsz hx
    rw [ho'] at hlo
    have hcb : curBytes m (S.W i).b (S.W i).o (S.bytes i) = B i := by
      unfold curBytes; rw [hblk]; exact hx
    have hi := Conc.Word.Ok.initD (W := S.W i) (D := D) (DV := DV i) (A := fun _ => True)
      ⟨blk, hblk, hlv, hsz, by rw [hA]; exact hal i, fun e => hK i ?_, hlo⟩
      (fun l hl hb => absurd hb (hat l hl i)) (by rw [hcb]; exact hDV i) fun e he hh => ?_
    · exact ⟨hi.1, hcb, by rw [hi.2, hcb]⟩
    · rw [e] at hk
      cases h : K i <;> rw [h] at hk <;> first | rfl | cases hk
    · refine (allLe_of_one h1 ?_).on _
      refine (ho.owns 0 ht).1 e he (.inl ?_)
      obtain ⟨hb', y, h2, h3, h4, h5⟩ := hh
      refine ⟨y, h2, h3, ?_⟩
      rw [upd_self, hb']
      exact Res.excl_of_heap (rsum_heap_ne_r (rsum_heap_ne_l
        ((hWI _).mpr ⟨i, rfl, h4, h5⟩)))
  have hg := ho.give (a := rM) (rA := rsum rW rY) ht (upd_self _ _ _) hd
  rw [upd_upd, rsum_rnil] at hg
  have hgo := hg.restCells hWI hWk hWg hdW
  exact ⟨rM, rY, hQ, hY, .of_nil (fun l hl => (hdW l).resolve_left ((hWI l).mpr hl)) hgo
    (.of_alone (t := 0) hgo fun u hu => upd_ne _ _ hu) (fun i => (hw i).1) (.of_one h1),
    fun i => (hw i).2⟩

omit [Conc.Word.LocDisc D] in
/-- **The end**: thread 0 joined every other thread (`hall`) and nothing is pending. It takes the words'
cells and `rY`, which holds no byte (`hYo`): the rest of the program is one thread's code on its own
memory, by plain accesses too. -/
theorem finish (hr : S.Rest D DV rY [] ow m) (hc : m.current = 0) (ht : 0 < m.threads.size)
    (hYo : ∀ l, rY.owned l = none) (hon : ∀ u, u ≠ 0 → ow u = rnil)
    (hall : ∀ u < m.threads.size, u ≠ 0 →
      ∃ rec, m.threads[u]? = some rec ∧ rec.joined = true ∧ rec.released = false ∧
      rec.joiner = some 0) :
    m.ClocksLe ∧ FHeap.Disjoint (ow 0).heap (rsum (cellsAt S.In m) rY).heap ∧
      FHeap.Disjoint (cellsAt S.In m).heap rY.heap ∧
      FOwned (upd (fun _ => rnil) 0 (rsum (ow 0) (rsum (cellsAt S.In m) rY))) rnil m := by
  have hcl : m.ClocksLe := hr.joined.clocksLe hr.csize hc hall
  obtain ⟨hoff, ho, -⟩ := hr.nil
  have hbyte : ∀ l, (rsum (cellsAt S.In m) rY).owned l ≠ none → S.In l := fun l hl =>
    Classical.byContradiction fun hn => ((Res.owned_sep rfl rfl).mp hl).elim
      (fun h => h (cellsAt_owned_none hn)) fun h => h (hYo l)
  have hw : m.Owns 0 (rsum (cellsAt S.In m) rY).owned := fun e he hh => by
    rcases hh with ⟨y, h1, h2, h3⟩ | hb
    · obtain ⟨i, hib, h4, h5⟩ := hbyte _ h3
      have hle : ∀ u < m.threads.size, VClock.le (m.clocks[u]!) (m.clocks[0]!) = true := fun u hu => by
        have := hcl u (by rw [hr.csize]; exact hu); rwa [hc] at this
      rcases (hr.ok i).wfp e he ⟨hib, y, h1, h2, h4, h5⟩ with ⟨-, u, hu, h⟩ | h
      · exact VClock.le_trans h (hle u hu)
      · exact h 0 ht trivial
    · exact (ho.owns 0 ht).1 e he (.inr hb)
  have hd := (ho.part ht).elim fun _ h => (FHeap.disjoint_union_right.mp h.2.2.disj).2
  have hm := ho.move (o' := rsum (ow 0) (rsum (cellsAt S.In m) rY)) (rO' := rnil) ht
    (FHeap.disjoint_empty _) (by rw [rsum_rnil]) ((ho.owns 0 ht).addOwns hw)
  have e : upd ow 0 (rsum (ow 0) (rsum (cellsAt S.In m) rY)) =
      upd (fun _ => rnil) 0 (rsum (ow 0) (rsum (cellsAt S.In m) rY)) := by
    funext u
    by_cases h : u = 0
    · subst h; rw [upd_self, upd_self]
    · rw [upd_ne _ _ h, upd_ne _ _ h, hon u h]
  refine ⟨hcl, hd, fun l => ?_, e ▸ hm⟩
  by_cases hl : S.In l
  · exact .inr (hoff l hl)
  · exact .inl (cellsAt_none hl)

end Rest

/-! ## A call of a concurrent function -/

/-- **A call of a concurrent function on `t`'s own part and the token `cur t`** (`WP.call_steps`), in a
protocol whose invariant gives the parts of a family of words (`hinv`) and which has the rule of a thread's own code
(`hstep`). The call may stop, and other threads run then: the caller's postcondition is for every ghost
value and memory of the invariant in which `t` has the part of the call's post. -/
theorem call_wpCur {Tgt α : Type} {P : Proto Tgt (Res × X)} {G : ThreadId → Res × X} {r : Res} {x : X}
    {n : Nat} (hcost : P.cost = none)
    (hinv : ∀ G m, P.inv G m → (G t).2 = x → (t < m.threads.size ∧ m.goneB t = false) ∧
      ∃ (S : Words ι) (D : (VClock → Prop) → ALoc → Prop) (DV : ι → Array Byte → Prop) (rY : Res)
        (pn : List (Res × VClock)), S.Rest D DV rY pn (own G m) m)
    (hstop : ∀ G m, P.inv G m → P.inv G { m with current := t })
    (hstep : ∀ {β : Type} {y : MemM β} {Pb : FAssn} {Qb : β → FAssn},
      FTTriple (Pb ⋆ cur t) y (fun v => Qb v ⋆ cur t) → ∀ G m r,
      P.inv (upd G t (r, x)) m → m.current = t → Pb r →
      P.WP t (ConcM.liftMem y : ConcM Tgt β)
        (fun v _ m' _ => ∃ r', Qb v r' ∧ m'.current = t ∧ P.inv (upd G t (r', x)) m') G m 0)
    {e : ConcM Tgt α} {Pa : FAssn} {Qa : α → FAssn}
    (hx : CTriple (Pa ⋆ cur t) e (fun a => Qa a ⋆ cur t))
    (hi : P.inv (upd G t (r, x)) m) (hc : m.current = t)
    (hpa : Pa r) {Q : α → (ThreadId → Res × X) → Mem → Nat → Prop}
    (h : ∀ a G₁ m' r' k, k ≤ n → Qa a r' → m'.current = t → P.inv (upd G₁ t (r', x)) m' → Q a G₁ m' k) :
    P.WP t e Q G m n := by
  refine WP.of_upd (g := (r, x)) hcost (WP.mono (fun a G₁ m₁ d₁ ⟨hd, r', hq, hc₁, hi₁⟩ g' =>
      h a _ m₁ r' d₁ hd hq hc₁ (by rwa [upd_upd]))
    (WP.depth (WP.call_steps (S := fun g r' => g = (r', x)) (D := fun _ _ _ _ => True)
      (Q := fun a G₁ m₁ _ => ∃ r', Qa a r' ∧ m₁.current = t ∧ P.inv (upd G₁ t (r', x)) m₁)
      hx hcost ?_ ?_ ?_ hi hc (r := r) (by rw [upd_self]) hpa)))
  · intro G m r hi hs
    obtain ⟨ht, _, _, _, _, _, hr⟩ := hinv _ _ (hstop _ _ hi) (by rw [hs])
    have := hr.part rfl ht.1
    rwa [own_live ht, hs] at this
  · intro β y Pb Qb htt G m m' r v hi hs hp hr
    have hi' : P.inv (upd G t (r, x)) { m with current := t } := by
      rw [← hs, upd_same]; exact hstop _ _ hi
    obtain ⟨hsz, r', hq, hc', hi''⟩ := (hstep htt G _ r hi' rfl hp).liftMem_ok hr
    exact ⟨_, r', hq, rfl, hsz, hc', hi'', trivial⟩
  · rintro G m m' _ r' v d - - hi' hc' rfl hq
    exact ⟨r', hq, hc', hi'⟩

end Words
end Zig
