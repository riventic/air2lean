import Proofs.Threadsync.Deadline
import ZigLean.Sep.Std.ThreadEvent
import ZigLean.Sep.Sync.LockSteps
import ZigLean.Sep.Fsym.AutoWP

/-!
# `Thread.ResetEvent` (`FutexImpl`) is an event (`EventImpl`), once for every program

The generic part of `Thread.ResetEvent`'s proof: the futex event of `ZigLean/Sep/Sync/Event.lean`
on bits, walked over `ThreadEventCode` (`ZigLean/Sep/Std/ThreadEvent.lean`), so the walk names no
translation. `wait` (`isSet`, then `waitUntilSet` with no timeout, whose `Deadline` block is on the
waiter's stack: `Proofs/Threadsync/Deadline.lean`, `FEvent.wp_liftPart`) and `set`, for every
protocol that has the event next to a lock.

The one step the walk takes as a premise is the setter's wake (`hwake`): the code's
`Thread.Futex.wake` is the OS's, and the OS's code differs (Linux: one `futex_wake`,
`LinuxWakeCode.swWake_wp`; macOS: a loop over `__ulock_wake`, `DarwinWakeCode.swWake_wp`).
Each program discharges it for its target and instantiates `ThreadEventCode.impl`
(`Threadsync.resetEvent`, `Proofs/Threadsync/Event.lean`; the golden cases' `event`,
`Proofs/Threadsync/EventCases.lean`).
-/

open Zig Zig.Conc Zig.FAssn Zig.Conc.Proto
open Threadsync (DPart bsD bsD_size dload dstore deadlinePre)

namespace Zig.ThreadEventCode

variable {Tgt : Type} (X : ThreadEventCode Tgt)

/-! `hwake`: the setter's `wake(maxInt(u32))` at `sw` by the code's `Thread.Futex.wake`: it is
done (`sd`). The target's rule (Linux: `LinuxWakeCode.swWake_wp`; macOS:
`DarwinWakeCode.swWake_wp`). -/

variable (hwake : ∀ {γ : Type} {L : FLock γ} {E : FEvent γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop},
    L.Fits (E.prim L) P U ok → P.cost = none → ∀ {t : ThreadId} {g : γ},
    (L.ph g = .out ∨ L.ph g = .gone) → 0 < (L.part g).gh.ac.frag .unmetered →
    FEvent.GoneUnjoined L E P t g → ∀ {G : ThreadId → γ} {m : Mem} {k : Nat}, m.current = t →
    P.inv (upd G t (E.set g .sw)) m →
    P.WP t (X.wake E.W.ptr (4294967295 : BitVec 32)) (fun _ G' m' d' => d' < k ∧
      m'.current = t ∧ (E.OneShot → E.IsSet m') ∧ P.inv (upd G' t (E.set g .sd)) m') G m k)

section
variable {γ : Type} {L : FLock γ} {E : FEvent γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-! ## `set` -/

section set
include hwake

/-- `FutexImpl.set` by a thread out of the event's code, out of the lock's code or gone from it: a
peek (if it reads `is_set`, it is done: `Fits.doneSet`), a release `xchg(is_set)`, then a wake if
it read `waiting` (`hwake`); it is done (`sd`). -/
theorem fset_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none)
    (t : ThreadId) (g : γ) (hgx : E.ph g = .out) (hgo : L.ph g = .out ∨ L.ph g = .gone)
    (hsx : E.sx g) (hjoin : FEvent.GoneUnjoined L E P t g) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hu : 0 < (L.part g).gh.ac.frag .unmetered) (hi : P.inv (upd G t g) m) :
    P.WP t (X.fset E.W.ptr) (fun _ G' m' d' => d' < d ∧
      m'.current = t ∧ (E.OneShot → E.IsSet m') ∧ P.inv (upd G' t (E.set g .sd)) m') G m d := by
  obtain ⟨fin, hfs, hfin⟩ := X.fset_eq
  rw [hfs, fsetOf]
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind]
  refine WP.bind (FEvent.wp_peek hE hgx hgo (.inr (.inl hsx)) hi fun k hk G₁ m₁ b hc₁ hi₁ hb2 => ?_)
  by_cases hb : b = 2
  · subst hb
    simp only [show ((2 : BitVec 32) == 2) = true from rfl, ↓reduceIte, StateT.run_pure]
    refine WP.pure' ?_
    show P.WP t (fin X.sret) _ _ _ _
    rw [hfin]
    have hs := (hb2.1 rfl).1
    exact WP.pure' ⟨by omega, hc₁, fun _ => hs, hE.doneSet hgx hgo hsx hs hi₁⟩
  simp only [show (b == 2) = false from beq_false_of_ne hb, Bool.false_eq_true, ↓reduceIte,
    StateT.run_bind]
  refine WP.bind (FEvent.wp_xchg hE rfl hgx hgo hsx rfl hi₁
    fun k₂ hk₂ G₂ m₂ o hc₂ hs₂ hcase => ?_)
  rcases hcase with ⟨rfl, hi₂⟩ | ⟨ho, hi₂⟩
  · simp only [show ((1 : BitVec 32) == 1) = true from rfl, ↓reduceIte, StateT.run_bind,
      bind_assoc]
    -- the code's `Thread.Futex.wake`, down to the OS wake (`hwake`)
    refine WP.bind (WP.callC (WP.mono (fun _ G₃ m₃ d₃ h₃ => ?_)
      (hwake hE hcost hgo hu hjoin hc₂ hi₂)))
    obtain ⟨hd₃, hc₃, hs₃, hi₃⟩ := h₃
    repeat (first
      | exact ⟨by omega, hc₃, hs₃, hi₃⟩
      | (show P.WP t (fin _) _ _ _ _; rw [hfin])
      | refine WP.pure' ?_
      | simp only [StateT.run_pure, pure_bind])
    done
  · simp only [show (o == 1) = false from beq_false_of_ne ho, Bool.false_eq_true, ↓reduceIte,
      StateT.run_pure, pure_bind]
    repeat (first
      | exact ⟨by omega, hc₂, fun _ => hs₂, hi₂⟩
      | (show P.WP t (fin _) _ _ _ _; rw [hfin])
      | refine WP.pure' ?_
      | simp only [StateT.run_pure, pure_bind])
    done

/-- `ResetEvent.set`'s resource contract, by a thread out of the event's code, out of the lock's
code or gone from it: the caller's positive unmetered fragment pays each tick of the wake (std's
macOS `Thread.Futex.wake` repeats on `EINTR`; the Linux wake ticks nowhere), and the set returns
the caller's exact part. A gone setter pays there only while it is not joined (THR-12). -/
theorem set_wp_resource (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none)
    {p : Ptr} (hp : p = E.W.ptr) (t : ThreadId) (g : γ) (hgx : E.ph g = .out)
    (hgo : L.ph g = .out ∨ L.ph g = .gone) (hsx : E.sx g) (hjoin : FEvent.GoneUnjoined L E P t g)
    (_io : Io) (G : ThreadId → γ) (m : Mem)
    (d : Nat) (hu : payUnmetered t (L.part g)) (hi : P.inv (upd G t g) m) :
    P.WP t (X.set p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      (E.OneShot → E.IsSet m') ∧ ∃ r', keepPart t (L.part g) r' ∧
        P.inv (upd G' t (L.setPart (E.set g .sd) r')) m') G m d := by
  subst hp
  rw [X.set_eq, ThreadMutexCode.wrapOf]
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind, StateT.run_pure, pure_bind]
  refine WP.bind (WP.callC (WP.mono (fun _ G' m' d' h => ?_)
    (X.fset_wp hwake hE hcost t g hgx hgo hsx hjoin G m d hu hi)))
  obtain ⟨hd, hc, hs, hi'⟩ := h
  refine WP.pure' ?_
  show P.WP t (X.FS.fin _) _ _ _ _
  rw [X.FS.fin_ret]
  exact WP.pure' ⟨hd, hc, hs, L.part g, rfl, by rw [FEvent.setPart_set_self hE]; exact hi'⟩

end set

/-! ## `wait`

The waiter's ghost value (`gD`) and its rules are the library's
(`ZigLean/Sep/Std/ThreadEvent.lean`). -/

/-- `Deadline.wait`'s call of `Thread.Futex.wait(word, waiting)` by a waiter at `w1` whose part
`r` admits the `timespec` block (`stackPre 24`; `FutexWaitCode.wait_wp`): on Linux the block's
push, store and `free` are steps of the waiter on its own part (`FEvent.wp_liftPartCur`,
`FEvent.wp_liftPart`), on both targets the OS wait at the event's word (`FEvent.wp_osWait`), on
macOS its return code (`FLock.wp_ulockResult`); it goes on at `w1` with the part `r`, at a smaller
depth. -/
theorem futexWait_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none)
    {t : ThreadId} {g : γ} (hgo : L.ph g = .out)
    (hlive : ∀ G₁ m₁, E.ph (G₁ t) = .w1 → L.ph (G₁ t) = .away → P.inv G₁ m₁ → ¬ E.IsSet m₁ →
      P.Live t G₁ m₁)
    {r : Res} (hpre : stackPre 24 t r) {G : ThreadId → γ} {m : Mem}
    {n : Nat} (hc : m.current = t) (hi : P.inv (upd G t (gD L E g .w1 r)) m)
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, k < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (gD L E g .w1 r)) m' →
      Q () G₁ m' k) :
    P.WP t (X.FW.wait E.W.ptr 1) Q G m n := by
  obtain ⟨TR, -, halloc, hfree, -⟩ :=
    stackPre.elim (n := 16) (a := 8) (c := 24) (by decide) (by decide) (by decide) hpre
  have hgo' : ∀ r', L.ph (gD L E g .w1 r') = .out := fun _ => by rw [gD_lph hE]; exact hgo
  refine X.FW.wait_wp
    (fun G' m' n' => n' = n ∧ m'.current = t ∧ P.inv (upd G' t (gD L E g .w1 r)) m')
    (fun G' m' n' => n' < n ∧ m'.current = t ∧ P.inv (upd G' t (gD L E g .w1 r)) m')
    (fun q G' m' n' => n' = n ∧ m'.current = t ∧ ∃ bs r', bs.size = 16 ∧
      SPart 16 8 TR q bs r' ∧ P.inv (upd G' t (gD L E g .w1 r')) m')
    (fun q G' m' n' => n' < n ∧ m'.current = t ∧ ∃ bs r', bs.size = 16 ∧
      SPart 16 8 TR q bs r' ∧ P.inv (upd G' t (gD L E g .w1 r')) m')
    (fun _ G' m' n' => n' < n ∧ m'.current = t ∧ P.inv (upd G' t (gD L E g .w1 r)) m')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨rfl, hc, hi⟩ fun G' m' n' ⟨hn, hc', hi'⟩ => h n' hn G' m' hc' hi'
  · -- Linux: the push of the `timespec` block
    rintro G' m' n' Q' ⟨rfl, hc', hi'⟩ hk
    exact FEvent.wp_liftPartCur hE (hgo' r) hi' hc' halloc gD_part
      fun q m'' r' _ hq hc'' _ hi'' => hk q G' m'' _
        ⟨rfl, hc'', _, r', by simp, hq, by rwa [gD_setPart] at hi''⟩
  · -- its undefined bytes
    rintro q G' m' n' Q' ⟨rfl, hc', bs, r', hbs, hq, hi'⟩ hk
    exact FEvent.wp_liftPart hE (hgo' r') hi' hc'
      (SPart.storeBytes_all (bs' := Array.replicate 16 Byte.undef) (by decide) hbs (by simp)
        (Nat.dvd_refl 8)) (by rw [gD_part]; exact hq)
      fun _ m'' r'' _ hq' hc'' _ hi'' => hk G' m'' _
        ⟨rfl, hc'', _, r'', by simp, hq', by rwa [gD_setPart] at hi''⟩
  · rintro q G' m' n' ⟨_, _, _, _, _, _, hi'⟩
    exact hE.wordWordAt (hE.wRest rfl) hi'
  · -- the OS wait at the event's word
    rintro q G' m' n' Q' ⟨rfl, hc', bs, r', hbs, hq, hi'⟩ hk
    exact FEvent.wp_osWait hE rfl (gD_ph hE) (hgo' r') hc' hi' hlive
      fun k hk' w G₁ m₁ hc₁ hto hi₁ => hk w G₁ m₁ k hto ⟨hk', hc₁, bs, r', hbs, hq, hi₁⟩
  · -- the `free` of the block: the part is `r` again
    rintro q G' m' n' Q' ⟨hn, hc', bs, r', hbs, hq, hi'⟩ hk
    exact FEvent.wp_liftPartCur hE (hgo' r') hi' hc' (hfree q bs hbs) (by rw [gD_part]; exact hq)
      fun _ m'' r'' _ hq' hc'' _ hi'' => hk G' m'' _
        ⟨hn, hc'', by rwa [gD_setPart, show r'' = r from hq'] at hi''⟩
  · -- macOS: the OS wait at the event's word, then its return code
    rintro G' m' n' ⟨-, -, hi'⟩
    exact hE.wordWordAt (hE.wRest rfl) hi'
  · rintro G' m' n' Q' ⟨rfl, hc', hi'⟩ hk
    exact FEvent.wp_osWait hE rfl (gD_ph hE) (hgo' r) hc' hi' hlive
      fun k hk' w G₁ m₁ hc₁ hto hi₁ => hk w G₁ m₁ k hto ⟨hk', hc₁, hi₁⟩
  · rintro w G' m' n' Q' ⟨hn, hc', hi'⟩ hk
    exact FLock.wp_ulockResult hE hc' hi'
      fun k hk' s' G₁ m₁ hs hc₁ hi₁ => hk s' G₁ m₁ k hs ⟨by omega, hc₁, hi₁⟩

/-- `futexWait_wp` with the deadline block `q`: the part inside it admits the `timespec` block
(`hnest`, `deadlinePre.elim`). -/
theorem futexWait_wpD (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none)
    {DR : BlockId → FAssn} {t : ThreadId} {g : γ} (hgo : L.ph g = .out)
    (hlive : ∀ G₁ m₁, E.ph (G₁ t) = .w1 → L.ph (G₁ t) = .away → P.inv G₁ m₁ → ¬ E.IsSet m₁ →
      P.Live t G₁ m₁)
    {q : Ptr} (hnest : ∀ r, DPart DR q bsD r → stackPre 24 t r) {r : Res}
    (hdp : DPart DR q bsD r) {G : ThreadId → γ} {m : Mem}
    {n : Nat} (hc : m.current = t) (hi : P.inv (upd G t (gD L E g .w1 r)) m)
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, k < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (gD L E g .w1 r)) m' →
      Q () G₁ m' k) :
    P.WP t (X.FW.wait E.W.ptr 1) Q G m n :=
  X.futexWait_wp hE hcost hgo hlive (hnest r hdp) hc hi h

/-- `Deadline.wait` with no timeout (`dwaitOf`), by a waiter at `w1` with its deadline block `q`:
one call of `Thread.Futex.wait` at the event's word with the value `waiting`. -/
theorem dwait_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none)
    {DR : BlockId → FAssn} {t : ThreadId} {g : γ} (hgo : L.ph g = .out)
    (hlive : ∀ G₁ m₁, E.ph (G₁ t) = .w1 → L.ph (G₁ t) = .away → P.inv G₁ m₁ → ¬ E.IsSet m₁ →
      P.Live t G₁ m₁)
    {q : Ptr} (hnest : ∀ r, DPart DR q bsD r → stackPre 24 t r) {r : Res} (G : ThreadId → γ)
    (m : Mem) (d : Nat) (hc : m.current = t)
    (hdp : DPart DR q bsD r) (hi : P.inv (upd G t (gD L E g .w1 r)) m) :
    P.WP t (X.dwait q E.W.ptr 1) (fun x G' m' d' => x = .ok () ∧ d' < d ∧
      m'.current = t ∧ ∃ r', DPart DR q bsD r' ∧
        P.inv (upd G' t (gD L E g .w1 r')) m') G m d := by
  obtain ⟨kT, fin, hdw, hfin⟩ := X.dwait_eq
  rw [hdw, ThreadFutexCode.dwaitOf]
  fsym [FEvent.wp_liftPart hE (g := gD L E g .w1 r) (t := t)
      (hgo := by simpa only [gD_lph hE] using hgo) (hi := hi) (hc := hc)
      (htt := dload (P := DR) (q := q))
      (hp := by simpa only [gD_part] using hdp) (hret := .inl (.inr hcost)),
    X.futexWait_wpD hE hcost hgo hlive hnest,
    gD_ph hE, gD_lph hE, gD_part, gD_setPart, hfin]

/-- `waitUntilSet`'s loop invariant: `t` is a waiter at `w1` with its deadline block `q`. -/
def wusInv (DR : BlockId → FAssn) (P : Proto Tgt γ) (L : FLock γ) (E : FEvent γ)
    (t : ThreadId) (g : γ) (q : Ptr) (D : Nat) (_ : X.σ) (G : ThreadId → γ) (m : Mem)
    (d : Nat) : Prop :=
  d ≤ D ∧ m.current = t ∧ ∃ r, DPart DR q bsD r ∧ P.inv (upd G t (gD L E g .w1 r)) m

/-- The loop ends when `t` reads `is_set`: it is out of the event's code. -/
def wusPost (DR : BlockId → FAssn) (P : Proto Tgt γ) (L : FLock γ) (E : FEvent γ)
    (t : ThreadId) (g : γ) (q : Ptr) (D : Nat) (x : X.E × X.σ) (G : ThreadId → γ) (m : Mem)
    (d : Nat) : Prop :=
  x.1 = X.stop ∧ (X.st x.2 == 2) = true ∧ d ≤ D ∧ m.current = t ∧ E.IsSet m ∧ E.Synced t m ∧
    ∃ r, DPart DR q bsD r ∧ P.inv (upd G t (gD L E g .out r)) m

/-- One repeat of `waitUntilSet`'s loop: `Deadline.wait`, then an acquire load. -/
theorem wus_body (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none)
    (DR : BlockId → FAssn) (hu : ∀ b r, DR b r → 0 < r.gh.ac.frag .unmetered)
    {t : ThreadId} {g : γ} (hgo : L.ph g = .out)
    (hlive : ∀ G₁ m₁, E.ph (G₁ t) = .w1 → L.ph (G₁ t) = .away → P.inv G₁ m₁ → ¬ E.IsSet m₁ →
      P.Live t G₁ m₁) (q : Ptr) (hnest : ∀ r, DPart DR q bsD r → stackPre 24 t r) (D : Nat)
    (s : X.σ) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (h : X.wusInv DR P L E t g q D s G m d) :
    P.WP t ((X.body E.W.ptr q).run s) (fun x G' m' d' =>
      if X.again x.1 then X.wusInv DR P L E t g q D x.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) x.2 < (fun (_ : X.σ) => 0) s)
      else X.wusPost DR P L E t g q D x G' m' d') G m d := by
  obtain ⟨kd, hb, hkd⟩ := X.body_eq
  rw [hb, wusBodyOf]
  fsym [hE.wp_tick_unmetered (g := gD L E g .w1 _) (t := t),
    DPart.unmetered hu, X.dwait_wp hE hcost hgo hlive hnest,
    FEvent.wp_load hE (g := gD L E g .w1 _) (.inr (gD_ph hE))
      (by simpa only [gD_lph hE] using hgo),
    gD_ph hE, gD_lph hE, gD_set hE, gD_part, gD_setPart, wusInv, wusPost, hkd, X.st_setSt,
    X.again_rep, X.again_stop]

set_option maxHeartbeats 400000 in
/-- `waitUntilSet(null)` by a waiter at `p₀` (`w0` or `w1`): it returns when the event is set,
out of the event's code. -/
theorem wus_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none)
    (DR : BlockId → FAssn) (hu : ∀ b r, DR b r → 0 < r.gh.ac.frag .unmetered)
    {t : ThreadId} {g : γ} (hgx : E.ph g = .out) (hgo : L.ph g = .out)
    (hlive : ∀ G₁ m₁, E.ph (G₁ t) = .w1 → L.ph (G₁ t) = .away → P.inv G₁ m₁ → ¬ E.IsSet m₁ →
      P.Live t G₁ m₁) {p₀ : EPh} (hp₀ : p₀.Waiting) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hc : m.current = t)
    (halloc : FTTriple ((· = L.part g) ⋆ cur t) (allocStack 48 8)
      (fun q => DPart DR q (Array.replicate 48 .undef) ⋆ cur t))
    (hfree : ∀ q bs, bs.size = 48 → FTTriple (DPart DR q bs ⋆ cur t)
      (free q) (fun _ => (· = L.part g) ⋆ cur t))
    (hnest : ∀ q bs r, DPart DR q bs r → stackPre 24 t r)
    (hi : P.inv (upd G t (E.set g p₀)) m) :
    P.WP t (X.wus E.W.ptr none) (fun x G' m' d' =>
      x = .ok () ∧ d' ≤ d ∧ m'.current = t ∧ E.IsSet m' ∧ E.Synced t m' ∧
        P.inv (upd G' t g) m') G m d := by
  obtain ⟨kl, fin, hw, hkl, hfin⟩ := X.wus_eq
  rw [hw, wusOf]
  rw [← gD_self hE] at hi
  fsym [X.wp_dassert,
    FEvent.wp_liftPartCur hE (g := gD L E g p₀ (L.part g)) (t := t)
      (hgo := by simpa only [gD_lph hE] using hgo) (htt := halloc)
      (hp := by simp only [gD_part]) (hret := .inl (.inr hcost)),
    FEvent.wp_liftPartCur hE (t := t) (hret := .inl (.inr hcost)), hfree,
    FEvent.wp_liftPart hE (g := gD L E g .w1 _) (t := t)
      (hgo := by simpa only [gD_lph hE] using hgo)
      (htt := dstore (P := DR) (bs := Array.replicate 48 .undef) (by simp))
      (hret := .inl (.inr hcost)), dstore,
    FEvent.wp_load hE (g := gD L E g p₀ _),
    FEvent.wp_cas hE (g := gD L E g .w0 _),
    (WP.liftMem_liftR (P := P) (t := t)
      (hnone := fun _ => (show P.Partial from Or.inr hcost))),
    (fun (q : Ptr) =>
      WP.loop _ _ (X.wusInv DR P L E t g q d) (fun _ => 0) (X.wusPost DR P L E t g q d)
        (X.wus_body hE hcost DR hu hgo hlive q (hnest q bsD) d)),
    wusTailOf, wusFinOf, hkl, hfin, X.st_setSt, X.fd_setSt, X.fd_setFd, X.dinit_eq, bsD_size,
    gD_ph hE, gD_lph hE, gD_set hE, gD_part, gD_setPart, gD_self hE, hE.lph, hE.lpart,
    FEvent.set_of, E.IsSet_of_hist_eq, FEvent.Synced.of_clocks, wusInv, wusPost]

/-- `FutexImpl.wait(null)` by a waiter out of the lock's code, at `w0` after its entry: `isSet`,
then `waitUntilSet`. -/
theorem fwait_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none)
    (DR : BlockId → FAssn) (hu : ∀ b r, DR b r → 0 < r.gh.ac.frag .unmetered)
    {t : ThreadId} {g : γ} (hgx : E.ph g = .out) (hgo : L.ph g = .out)
    (hlive : ∀ G₁ m₁, E.ph (G₁ t) = .w1 → L.ph (G₁ t) = .away → P.inv G₁ m₁ → ¬ E.IsSet m₁ →
      P.Live t G₁ m₁) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (halloc : FTTriple ((· = L.part g) ⋆ cur t) (allocStack 48 8)
      (fun q => DPart DR q (Array.replicate 48 .undef) ⋆ cur t))
    (hfree : ∀ q bs, bs.size = 48 → FTTriple (DPart DR q bs ⋆ cur t)
      (free q) (fun _ => (· = L.part g) ⋆ cur t))
    (hnest : ∀ q bs r, DPart DR q bs r → stackPre 24 t r)
    (hi : P.inv (upd G t (E.set g .w0)) m) :
    P.WP t (X.fwait E.W.ptr none) (fun x G' m' d' =>
      x = .ok () ∧ d' < d ∧ m'.current = t ∧ E.IsSet m' ∧ E.Synced t m' ∧
        P.inv (upd G' t g) m') G m d := by
  obtain ⟨fin, hfw, hfin⟩ := X.fwait_eq
  obtain ⟨ifin, his, hifin⟩ := X.isSet_eq
  rw [hfw, fwaitOf, his, isSetOf]
  fsym [FEvent.wp_load hE (g := E.set g .w0) (t := t)
      (hg := .inl (E.ph_set _ _)) (hgo := by rw [hE.lph]; exact hgo) (hi := hi),
    X.wus_wp hE hcost DR hu hgx hgo hlive, halloc, hfree, hnest, hfin, hifin, gD_self, E.set_set,
    FEvent.set_of, hE.lph, hE.lpart, EPh.Waiting]

/-- **`ResetEvent.wait`** by a thread out of the event's and the lock's code, as the only waiter
(`hone`, `hhb`): it returns when the event is set. -/
theorem wait_wp_resource (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none)
    {p : Ptr} (hp : p = E.W.ptr) (t : ThreadId) (g : γ) (hgx : E.ph g = .out)
    (hgo : L.ph g = .out) (hwx : E.wx g) (_io : Io) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hone : ∀ u, u ≠ t → ¬ (E.ph (G u)).Waiting)
    (hhb : ∀ j < (E.W.hist m).size, FEvent.Cur (E.W.hist m) j →
      (E.W.hist m)[j]!.Val (1 : BitVec 32) →
      VClock.le (E.W.hist m)[j]!.clock (m.clocks[t]!) = true)
    (hlive : ∀ G₁ m₁, E.ph (G₁ t) = .w1 → L.ph (G₁ t) = .away → P.inv G₁ m₁ → ¬ E.IsSet m₁ →
      P.Live t G₁ m₁)
    (hpre : deadlinePre t (L.part g)) (hi : P.inv (upd G t g) m) :
    P.WP t (X.wait p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      E.IsSet m' ∧ E.Synced t m' ∧ ∃ r', keepPart t (L.part g) r' ∧
        P.inv (upd G' t (L.setPart g r')) m') G m d := by
  subst hp
  have hi0 := hE.enterWait hgx hgo hwx hone hhb hi
  obtain ⟨DR, hu, halloc, hfree, hnest⟩ := Threadsync.deadlinePre.elim hpre
  obtain ⟨kok, kerr, fin, hw, hkok, hfin⟩ := X.wait_eq
  rw [hw, waitOf]
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind, pure_bind]
  refine WP.bind (WP.callC (WP.mono ?_ (X.fwait_wp hE hcost DR hu hgx hgo hlive G m d halloc
    hfree hnest hi0)))
  rintro x G₁ m₁ d₁ ⟨rfl, hd₁, hc₁, hs₁, hy₁, hi₁⟩
  rw [← L.setPart_self g] at hi₁
  simp only [isNonErr, isErr, Bool.not_false, ↓reduceIte, hkok]
  repeat (first
    | exact ⟨hd₁, hc₁, hs₁, hy₁, L.part g, rfl, hi₁⟩
    | (show P.WP t (fin _) _ _ _ _; rw [hfin])
    | refine WP.pure' ?_
    | simp only [StateT.run_pure, StateT.run_bind, pure_bind])
  done

/-! ## `reset` and `isSet` -/

/-- `ResetEvent.reset` by a thread out of the event's code that may reset it now. -/
theorem reset_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none)
    {p : Ptr} (hp : p = E.W.ptr) (t : ThreadId) (g : γ) (hgx : E.ph g = .out)
    (hgo : L.ph g = .out ∨ L.ph g = .gone) (hres : E.MayReset P t g)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (X.reset p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧ E.ResetBy t m' ∧
      P.inv (upd G' t g) m') G m d := by
  subst hp
  obtain ⟨_, _, _, mid, r, k, fin, heq, hk, hfin⟩ := X.freset_eq
  rw [X.reset_eq, ThreadMutexCode.wrapOf, heq, fresetOf]
  fsym [FEvent.wp_reset hE rfl hgx hgo hres, hk, hfin, X.FR.fin_ret]

/-- `ResetEvent.isSet` by a thread out of the event's code that has a role. -/
theorem peek_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none)
    {p : Ptr} (hp : p = E.W.ptr) (t : ThreadId) (g : γ) (hgx : E.ph g = .out)
    (hgo : L.ph g = .out ∨ L.ph g = .gone) (hr : E.May g)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m) :
    P.WP t (X.peek p) (fun b G' m' d' => d' < d ∧ m'.current = t ∧
      (b = true → E.IsSet m' ∧ E.Synced t m') ∧ (b = false → E.SeenUnset P t g m') ∧
      P.inv (upd G' t g) m') G m d := by
  subst hp
  obtain ⟨_, _, _, r, fin, heq, hfin⟩ := X.peek_eq
  obtain ⟨fini, hie, hifin⟩ := X.isSet_eq
  rw [heq, peekOf, hie, isSetOf]
  fsym [FEvent.wp_peek hE hgx hgo hr, hfin, hifin]
  -- the event is set iff the load read `is_set`
  all_goals
    have h := ‹FEvent.PeekPost P _ g _ _ _›
    first
      | exact (h.1 rfl).1
      | exact (h.1 rfl).2 rfl
      | exact h.2 (by simp_all)

end

/-- **`Thread.ResetEvent` (`FutexImpl`) is an event** (`EventImpl`) in every program whose code
it is, given its target's wake of the setter (`hwake`). -/
def impl : EventImpl Tgt where
  wait p _ := X.wait p
  set p _ := X.set p
  reset := X.reset
  isSet := X.peek
  reset_wp hE hcost _ hp := X.reset_wp hE hcost hp
  isSet_wp hE hcost _ hp := X.peek_wp hE hcost hp
  wait_pre := deadlinePre
  wait_post := keepPart
  wait_plain_pre _ _ := .inl
  wait_plain_post _ _ _ _ hr := hr
  wait_wp_resource hE hcost _ hp t g hgx hgo hwx io _ :=
    X.wait_wp_resource hE hcost hp t g hgx hgo hwx io
  set_pre := payUnmetered
  set_post := keepPart
  set_unmetered_pre _ _ hu := hu
  set_unmetered_post _ _ _ _ hr := hr
  set_wp_resource hE hcost _ hp t g hgx hgo hsx hj io _ :=
    X.set_wp_resource hwake hE hcost hp t g hgx hgo hsx hj io

end Zig.ThreadEventCode
