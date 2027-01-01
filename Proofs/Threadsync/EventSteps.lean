import Proofs.Threadsync.Deadline
import ZigLean.Sep.Std.ThreadEvent
import ZigLean.Sep.Sync.LockSteps
import ZigLean.Sep.Fsym.AutoWP

/-!
# The waiter's sleep of `Thread.ResetEvent` (`FutexImpl`)

`Deadline.wait` with no timeout by a waiter of the event (`dwait_wp`): a step of the loop of `waitUntilSet`, whose
invariant is generated from it (`Proofs/Threadsync/EventInv.lean`). The walks of `wait` and `set` are in
`Proofs/Threadsync/EventCode.lean`.
-/

open Zig Zig.Conc Zig.FAssn Zig.Conc.Proto
open Threadsync (DPart bsD bsD_size dload dstore deadlinePre)

namespace Zig.ThreadEventCode

variable {Tgt : Type} (X : ThreadEventCode Tgt)

section
variable {γ : Type} {L : FLock γ} {E : FEvent γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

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
    (hlive : E.SleepLive L P t g)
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
    exact FEvent.wp_osWait hE rfl (gD_ph hE) (hgo' r') hc' hi' (hlive.moved (.part _ (.place _ .refl)))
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
    exact FEvent.wp_osWait hE rfl (gD_ph hE) (hgo' r) hc' hi' (hlive.moved (.part _ (.place _ .refl)))
      fun k hk' w G₁ m₁ hc₁ hto hi₁ => hk w G₁ m₁ k hto ⟨hk', hc₁, hi₁⟩
  · rintro w G' m' n' Q' ⟨hn, hc', hi'⟩ hk
    exact FLock.wp_ulockResult hE hc' hi'
      fun k hk' s' G₁ m₁ hs hc₁ hi₁ => hk s' G₁ m₁ k hs ⟨by omega, hc₁, hi₁⟩

/-- `futexWait_wp` with the deadline block `q`: the part inside it admits the `timespec` block
(`hnest`, `deadlinePre.elim`). -/
theorem futexWait_wpD (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none)
    {DR : BlockId → FAssn} {t : ThreadId} {g : γ} (hgo : L.ph g = .out)
    (hlive : E.SleepLive L P t g)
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
    (hlive : E.SleepLive L P t g)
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

end

end Zig.ThreadEventCode
