import Proofs.Threadsync.Deadline
import ZigLean.Sep.Std.ThreadCond
import ZigLean.Sep.Fsym.AutoWP

/-!
# `Thread.Condition` (`FutexImpl`) is a condition (`CondImpl`), once for every program

The generic part of `Thread.Condition`'s proof: the futex-epoch condition of
`ZigLean/Sep/Sync/Cond.lean` on bits, walked over `ThreadCondCode` (`ZigLean/Sep/Std/ThreadCond.lean`),
so the walk names no translation. `wait` (with no timeout; its `Deadline` block is on the waiter's
stack, allocated while it holds the mutex and freed after it locked it again:
`Proofs/Threadsync/Deadline.lean`, `FCond.wp_liftPart`), `signal` (`wake(.one)`) and `broadcast`
(`wake(.all)`), with the code's mutex (`ThreadCondCode.M`), for every protocol that has the
condition next to its mutex. `wait` admits a Plain caller part (`plainPart`): it locks the mutex
again while its deadline block lives, and a mutex's `lock` admits a Plain part
(`MutexImpl.lock_plain_pre`; a stack-token part has no admission there).

The one step the walk takes as a premise is the signaller's wake at the epoch (`hwake`): the code's
`Thread.Futex.wake` is the OS's, and the OS's code differs (Linux: one `futex_wake`,
`LinuxWakeCode.epWake_wp`; macOS: a loop over `__ulock_wake`, `DarwinWakeCode.epWake_wp`). Each
program discharges it for its target and instantiates `ThreadCondCode.impl` (`Threadsync.threadCond`,
`Proofs/Threadsync/CondCases.lean`).
-/

open Zig Zig.Conc Zig.FAssn Zig.Conc.Proto
open Threadsync (DPart bsD bsD_size dload dstore)

namespace Zig.ThreadCondCode

variable {Tgt : Type} (X : ThreadCondCode Tgt)

/-! `hwake`: the signaller's wake of up to `w` waiters at the epoch (`signal`: `wake(1)`;
`broadcast`: `wake(waiters - signals)`) by the code's `Thread.Futex.wake`, at `wk nw q h` with
`0 < nw ≤ w` (and `nw < 2^31`, within std's clamp): it is out. The target's rule (Linux:
`LinuxWakeCode.epWake_wp`; macOS: `DarwinWakeCode.epWake_wp`). -/

variable (hwake : ∀ {γ : Type} {L : FLock γ} {C : FCond γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop},
    L.Fits (C.prim L) P U ok → P.cost = none → ∀ {t : ThreadId}
    {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ} {q nw : Nat} {sh : Array Word.Entry}
    {w : BitVec 32}, 0 < w.toNat → nw ≤ w.toNat → nw < 2 ^ 31 →
    C.ph g = .wk nw q sh → L.ph g ≠ .gone →
    0 < (L.part g).gh.ac.frag .unmetered → m.current = t →
    P.inv (upd G t g) m →
    ∀ {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop},
    (∀ d', d' < n → ∀ G₁ m', m'.current = t → C.S.Prefix sh m' →
      P.inv (upd G₁ t (C.set g .out)) m' → Q () G₁ m' d') →
    P.WP t (X.wake C.Ep.ptr w) Q G m n)

section
variable {γ : Type} {L : FLock γ} {C : FCond γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-! ## `signal` and `broadcast`: `wake(.one)` and `wake(.all)` -/

/-- `wake`'s loop invariant (locals read by `st`), for the call snapshot `h c`
(`FCond.Fits.enterSl`): `t` last read the state `(waiters, signals)` in the low and the high 16
bits (`waiters ≥ signals`); a served value (`waiters ≤ signals`) gave the history post and `t` is
out, else `t` is still at `sl h c`. -/
def sigInv {σ : Type} (st : σ → BitVec 32) (P : Proto Tgt γ) (C : FCond γ) (t : ThreadId) (g : γ)
    (h : Array Word.Entry) (c : VClock) (D : Nat) (s : σ) (G : ThreadId → γ) (m : Mem)
    (d : Nat) : Prop :=
  d < D ∧ m.current = t ∧ FCond.SOk (st s) ∧
    ((st s).toNat % 65536 ≤ (st s).toNat / 65536 → ∀ all, C.SigPost h c all m) ∧
    P.inv (upd G t (C.set g (FCond.afterSRead h c (st s)))) m

/-- `wake`'s loop ends (at `ret`) with `t` out and the history post for `all`. -/
def sigPost {σ E : Type} (ret : E) (all : Bool) (P : Proto Tgt γ) (C : FCond γ) (t : ThreadId)
    (g : γ) (h : Array Word.Entry) (c : VClock) (D : Nat) (r : E × σ) (G : ThreadId → γ)
    (m : Mem) (d : Nat) : Prop :=
  r.1 = ret ∧ d < D ∧ m.current = t ∧ P.inv (upd G t g) m ∧ C.SigPost h c all m

/-- **`FutexImpl.wake`'s entry** (`wentryOf`) outside or holding the mutex, preserving its complete
resource, with the history post of its call for `all`, from its loop body's step (`hbody`). -/
theorem entry_wp {σ E : Type} [Inhabited σ] {st : σ → BitVec 32} {setSt : σ → BitVec 32 → σ}
    (st_set : ∀ s v, st (setSt s v) = v) {body : Ptr → CM Tgt σ E} {again : E → Bool} {ret : E}
    {fin : E → ConcM Tgt Unit} (hfin : fin ret = pure ()) {all : Bool}
    (hC : L.Fits (C.prim L) P U ok) {p : Ptr} (hp : p = C.S.ptr) (t : ThreadId) (g : γ)
    (hgx : C.ph g = .out) (hgo : L.ph g = .out ∨ L.ph g = .holds) (hsx : C.sx g)
    (hbody : ∀ (h : Array Word.Entry) (c : VClock) (D : Nat) (s : σ) (G : ThreadId → γ)
      (m : Mem) (d : Nat), sigInv st P C t g h c D s G m d →
      P.WP t ((body C.S.ptr).run s) (fun r G' m' d' =>
        if again r.1 then sigInv st P C t g h c D r.2 G' m' d' ∧
          (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : σ) => 0) s)
        else sigPost ret all P C t g h c D r G' m' d') G m d)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m)
    (hcost : P.cost = none) :
    P.WP t (wentryOf setSt body again fin p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      P.inv (upd G' t g) m' ∧ C.SigPost (C.S.hist m) (m.clocks[t]!) all m') G m d := by
  subst hp
  have hi' := hC.enterSl hgx hgo hsx hi
  generalize C.S.hist m = h at hi' ⊢
  generalize m.clocks[t]! = c at hi' ⊢
  clear hi
  rw [wentryOf]
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind]
  refine WP.bind (FCond.wp_sload hC (C.ph_set _ _) hi'
    fun k₁ hk₁ G₁ m₁ b hc₁ hb hsp hi₁ => ?_)
  rw [C.set_set] at hi₁
  simp only [StateT.run_modify, pure_bind]
  refine WP.mono ?_ (WP.loop _ _ (sigInv st P C t g h c d) (fun _ => 0)
    (sigPost ret all P C t g h c d) (hbody h c d) _ G₁ m₁ k₁
    ⟨by omega, hc₁, by rw [st_set]; exact hb, by rw [st_set]; exact hsp,
      by rw [st_set]; exact hi₁⟩)
  rintro ⟨x, s'⟩ G₂ m₂ d₂ ⟨hx, hd₂, hc₂, hi₂, hp₂⟩
  obtain rfl : x = ret := hx
  show P.WP t (fin _) _ G₂ m₂ d₂
  rw [hfin]
  exact WP.pure' ⟨hd₂, hc₂, hi₂, hp₂⟩

section wake
include hwake

/-- `wake(.one)`'s loop body (`w1bodyOf`). -/
theorem w1_body (hC : L.Fits (C.prim L) P U ok) (hcost : P.cost = none)
    (t : ThreadId) (g : γ) (hgx : C.ph g = .out)
    (hgo : L.ph g = .out ∨ L.ph g = .holds) (hu : 0 < (L.part g).gh.ac.frag .unmetered)
    (h : Array Word.Entry) (c : VClock) (D : Nat)
    (s : X.σs) (G : ThreadId → γ) (m : Mem) (d : Nat) (hs : sigInv X.sst P C t g h c D s G m d) :
    P.WP t ((X.sbody C.S.ptr).run s) (fun r G' m' d' =>
      if X.sagain r.1 then sigInv X.sst P C t g h c D r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : X.σs) => 0) s)
      else sigPost X.sret false P C t g h c D r G' m' d') G m d := by
  obtain ⟨hd, hcur, hok, hsp₀, hi₀⟩ := hs
  rw [X.sbody_eq, w1bodyOf, StateT.run_bind]
  refine WP.bind ?_
  -- the loop's tick, paid from the unmetered fragment: the same writes (`m.ticked`)
  show P.WP t (ConcM.liftMem Zig.tick >>= fun a => pure (a, s)) _ _ _ _
  refine WP.bind (hC.wp_tick_unmetered_exact hi₀ hcur
    (by rw [hC.lph]; rcases hgo with hh | hh <;> rw [hh] <;> decide)
    (by rw [hC.lpart]; exact hu) fun hcur hi => WP.pure' ?_)
  have hsp : (X.sst s).toNat % 65536 ≤ (X.sst s).toNat / 65536 →
      ∀ all, C.SigPost h c all m.ticked :=
    fun hsv all => (hsp₀ hsv all).extend (Word.Extends.congr rfl rfl)
  clear hsp₀ hi₀
  obtain ⟨b, hb⟩ : ∃ b, X.sst s = b := ⟨_, rfl⟩
  rw [hb] at hok hsp hi
  by_cases hsv : b.toNat % 65536 ≤ b.toNat / 65536
  · have hp := hsp hsv false
    rw [show FCond.afterSRead h c b = .out by simp [FCond.afterSRead, hsv],
      FCond.set_of hgx] at hi
    clear hsp
    fsym [(WP.liftMem_liftR (P := P) (t := t)
        (hnone := fun _ => (show P.Partial from Or.inr hcost))),
      BitVec.udiv_eq, FCond.SOk, sigPost, X.sagain_ret, hb]
  · rw [show FCond.afterSRead h c b = .sl h c by simp [FCond.afterSRead, hsv]] at hi
    clear hsp
    have hgne : L.ph g ≠ .gone := by rcases hgo with hh | hh <;> rw [hh] <;> decide
    fsym [FCond.wp_post hC (sh := h) (c := c), FCond.wp_bump hC, hwake hC hcost,
      hC.wp_projE (t := t), FCond.SigPost.ofPost, hC.lpart, hgne, hu,
      (WP.liftMem_liftR (P := P) (t := t)
        (hnone := fun _ => (show P.Partial from Or.inr hcost))),
      C.ph_set, hC.lph, C.set_set, FCond.set_of, (FCond.set_of hgx), FCond.ptr_ep,
      BitVec.udiv_eq, FCond.SOk, FCond.PostOk, sigInv, sigPost, X.sagain_ret, X.sagain_rep,
      X.sst_set, hb]

/-- `wake(.all)`'s loop body (`wAbodyOf`): the `cmpxchg` posts `waiters - signals` signals (every
waiter gets its signal: the history post with `all = true`) and wakes as many. -/
theorem wA_body (hC : L.Fits (C.prim L) P U ok) (hcost : P.cost = none)
    (t : ThreadId) (g : γ) (hgx : C.ph g = .out)
    (hgo : L.ph g = .out ∨ L.ph g = .holds) (hu : 0 < (L.part g).gh.ac.frag .unmetered)
    (h : Array Word.Entry) (c : VClock) (D : Nat)
    (s : X.σb) (G : ThreadId → γ) (m : Mem) (d : Nat) (hs : sigInv X.bst P C t g h c D s G m d) :
    P.WP t ((X.bbody C.S.ptr).run s) (fun r G' m' d' =>
      if X.bagain r.1 then sigInv X.bst P C t g h c D r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : X.σb) => 0) s)
      else sigPost X.bret true P C t g h c D r G' m' d') G m d := by
  obtain ⟨hd, hcur, hok, hsp₀, hi₀⟩ := hs
  rw [X.bbody_eq, wAbodyOf, StateT.run_bind]
  refine WP.bind ?_
  -- the loop's tick, paid from the unmetered fragment: the same writes (`m.ticked`)
  show P.WP t (ConcM.liftMem Zig.tick >>= fun a => pure (a, s)) _ _ _ _
  refine WP.bind (hC.wp_tick_unmetered_exact hi₀ hcur
    (by rw [hC.lph]; rcases hgo with hh | hh <;> rw [hh] <;> decide)
    (by rw [hC.lpart]; exact hu) fun hcur hi => WP.pure' ?_)
  have hsp : (X.bst s).toNat % 65536 ≤ (X.bst s).toNat / 65536 →
      ∀ all, C.SigPost h c all m.ticked :=
    fun hsv all => (hsp₀ hsv all).extend (Word.Extends.congr rfl rfl)
  clear hsp₀ hi₀
  obtain ⟨b, hb⟩ : ∃ b, X.bst s = b := ⟨_, rfl⟩
  rw [hb] at hok hsp hi
  by_cases hsv : b.toNat % 65536 ≤ b.toNat / 65536
  · have hp := hsp hsv true
    rw [show FCond.afterSRead h c b = .out by simp [FCond.afterSRead, hsv],
      FCond.set_of hgx] at hi
    clear hsp
    fsym [(WP.liftMem_liftR (P := P) (t := t)
        (hnone := fun _ => (show P.Partial from Or.inr hcost))),
      BitVec.udiv_eq, condT_lo, condT_hi, FCond.SOk, sigPost, X.bagain_ret, hb]
  · rw [show FCond.afterSRead h c b = .sl h c by simp [FCond.afterSRead, hsv]] at hi
    clear hsp
    have hgne : L.ph g ≠ .gone := by rcases hgo with hh | hh <;> rw [hh] <;> decide
    fsym [FCond.wp_post hC (sh := h) (c := c), FCond.wp_bump hC, hwake hC hcost,
      hC.wp_projE (t := t), FCond.SigPost.ofPostAll, hC.lpart, hgne, hu,
      (WP.liftMem_liftR (P := P) (t := t)
        (hnone := fun _ => (show P.Partial from Or.inr hcost))),
      C.ph_set, hC.lph, C.set_set, FCond.set_of, (FCond.set_of hgx), FCond.ptr_ep,
      BitVec.udiv_eq, condT_lo, condT_hi, FCond.SOk, FCond.PostOk,
      sigInv, sigPost, X.bagain_ret, X.bagain_rep, X.bst_set, hb]

/-- **`Condition.signal`** (`wake(.one)`) outside or holding the mutex, preserving its complete
resource, with the history post of its call (`FCond.SigPost`). -/
theorem signal_wp (hC : L.Fits (C.prim L) P U ok) (hcost : P.cost = none)
    {p : Ptr} (hp : p = C.S.ptr) (t : ThreadId) (g : γ) (hgx : C.ph g = .out)
    (hgo : L.ph g = .out ∨ L.ph g = .holds) (hsx : C.sx g)
    (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hu : 0 < (L.part g).gh.ac.frag .unmetered) (hi : P.inv (upd G t g) m) :
    P.WP t (X.signal p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      P.inv (upd G' t g) m' ∧ C.SigPost (C.S.hist m) (m.clocks[t]!) false m') G m d := by
  obtain ⟨fin, hw, hfin⟩ := X.wakeOne_eq
  have hwk : ∀ (G : ThreadId → γ) (m : Mem) (d : Nat), P.inv (upd G t g) m →
      P.WP t (X.wakeOne p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
        P.inv (upd G' t g) m' ∧ C.SigPost (C.S.hist m) (m.clocks[t]!) false m') G m d :=
    fun G m d hi => by
      rw [hw]
      exact entry_wp X.sst_set hfin hC hp t g hgx hgo hsx
        (fun h c D => X.w1_body hwake hC hcost t g hgx hgo hu h c D) G m d hi hcost
  rw [X.signal_eq, ThreadMutexCode.wrapOf]
  fsym [hwk G m d hi, X.FS.fin_ret]

/-- **`Condition.broadcast`** (`wake(.all)`) outside or holding the mutex, preserving its
complete resource, with the history post of its call with `all = true` (`FCond.SigPost`). -/
theorem broadcast_wp (hC : L.Fits (C.prim L) P U ok) (hcost : P.cost = none)
    {p : Ptr} (hp : p = C.S.ptr) (t : ThreadId) (g : γ) (hgx : C.ph g = .out)
    (hgo : L.ph g = .out ∨ L.ph g = .holds) (hsx : C.sx g)
    (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hu : 0 < (L.part g).gh.ac.frag .unmetered) (hi : P.inv (upd G t g) m) :
    P.WP t (X.broadcast p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      P.inv (upd G' t g) m' ∧ C.SigPost (C.S.hist m) (m.clocks[t]!) true m') G m d := by
  obtain ⟨fin, hw, hfin⟩ := X.wakeAll_eq
  have hwk : ∀ (G : ThreadId → γ) (m : Mem) (d : Nat), P.inv (upd G t g) m →
      P.WP t (X.wakeAll p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
        P.inv (upd G' t g) m' ∧ C.SigPost (C.S.hist m) (m.clocks[t]!) true m') G m d :=
    fun G m d hi => by
      rw [hw]
      exact entry_wp X.bst_set hfin hC hp t g hgx hgo hsx
        (fun h c D => X.wA_body hwake hC hcost t g hgx hgo hu h c D) G m d hi hcost
  rw [X.broadcast_eq, ThreadMutexCode.wrapOf]
  fsym [hwk G m d hi, X.FB.fin_ret]

/-- The signal contract at its caller part: the proved profile returns the part it was called
with (`keepPart`). -/
theorem signal_wp_resource (hC : L.Fits (C.prim L) P U ok) (hcost : P.cost = none)
    {p : Ptr} (hp : p = C.S.ptr) (t : ThreadId) (g : γ) (hgx : C.ph g = .out)
    (hgo : L.ph g = .out ∨ L.ph g = .holds) (hsx : C.sx g)
    (_io : Io) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hu : payUnmetered t (L.part g)) (hi : P.inv (upd G t g) m) :
    P.WP t (X.signal p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ r', keepPart t (L.part g) r' ∧ P.inv (upd G' t (L.setPart g r')) m' ∧
        C.SigPost (C.S.hist m) (m.clocks[t]!) false m') G m d := by
  refine WP.mono ?_ (X.signal_wp hwake hC hcost hp t g hgx hgo hsx G m d hu hi)
  rintro _ G' m' d' ⟨hd, hc, hi', hs⟩
  exact ⟨hd, hc, L.part g, rfl, by simpa only [L.setPart_self] using hi', hs⟩

/-- The broadcast contract at its caller part (`keepPart`, as `signal`). -/
theorem broadcast_wp_resource (hC : L.Fits (C.prim L) P U ok) (hcost : P.cost = none)
    {p : Ptr} (hp : p = C.S.ptr) (t : ThreadId) (g : γ) (hgx : C.ph g = .out)
    (hgo : L.ph g = .out ∨ L.ph g = .holds) (hsx : C.sx g)
    (_io : Io) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hu : payUnmetered t (L.part g)) (hi : P.inv (upd G t g) m) :
    P.WP t (X.broadcast p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ r', keepPart t (L.part g) r' ∧ P.inv (upd G' t (L.setPart g r')) m' ∧
        C.SigPost (C.S.hist m) (m.clocks[t]!) true m') G m d := by
  refine WP.mono ?_ (X.broadcast_wp hwake hC hcost hp t g hgx hgo hsx G m d hu hi)
  rintro _ G' m' d' ⟨hd, hc, hi', hs⟩
  exact ⟨hd, hc, L.part g, rfl, by simpa only [L.setPart_self] using hi', hs⟩

end wake

/-! ## `wait`

The waiter's ghost values (`gD`, `gRD`) and their rules are the library's
(`ZigLean/Sep/Std/ThreadCond.lean`). -/

/-- `Deadline.wait`'s call of `Thread.Futex.wait(epoch, e)` by the registered waiter whose part
`r` admits the `timespec` block (`stackPre 24`; `FutexWaitCode.wait_wp`): on Linux the block's
push, store and `free` are steps of the waiter on its own part (`FCond.wp_liftPartCur`,
`FCond.wp_liftPart`), on both targets the OS wait at the epoch (`FCond.wp_osWaitEp`), on macOS its
return code (`FLock.wp_ulockResult`); it goes on at `afterWait` with the part `r`, at a smaller
depth. -/
theorem futexWait_wp (hC : C.Fits L P U ok) (hcost : P.cost = none)
    {t : ThreadId} {g : γ} {i jr : Nat} {e : BitVec 32}
    (hlive : ∀ G₁ m₁, (∃ i jr e, C.ph (G₁ t) = .reg i jr false e) → L.ph (G₁ t) = .away →
      P.inv G₁ m₁ → FCond.sOf (C.lastS m₁) = 0 → (∀ v, (C.ph (G₁ v)).sig = false) →
      P.Live t G₁ m₁)
    {r : Res} (hpre : stackPre 24 t r) {G : ThreadId → γ} {m : Mem}
    {n : Nat} (hc : m.current = t) (hi : P.inv (upd G t (gRD L C g i jr false e r)) m)
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, k < n → ∀ G₁ m', m'.current = t →
      P.inv (upd G₁ t (gRD L C g i jr true e r)) m' → Q () G₁ m' k) :
    P.WP t (X.FW.wait C.Ep.ptr e) Q G m n := by
  have hF := hC.toFits
  obtain ⟨TR, -, halloc, hfree, -⟩ :=
    stackPre.elim (n := 16) (a := 8) (c := 24) (by decide) (by decide) (by decide) hpre
  have hsp : ∀ {sn : Bool} {r₁ r₂ : Res},
      L.setPart (gRD L C g i jr sn e r₁) r₂ = gRD L C g i jr sn e r₂ :=
    L.setPart_setPart _ _ _
  have hpt : ∀ {sn : Bool} {r₁ : Res}, L.part (gRD L C g i jr sn e r₁) = r₁ :=
    L.part_setPart _ _
  have hwk : ∀ {r₁ : Res}, C.set (gRD L C g i jr false e r₁) (FCond.afterWait i jr e) =
      gRD L C g i jr true e r₁ := gRD_set hF
  refine X.FW.wait_wp
    (fun G' m' n' => n' = n ∧ m'.current = t ∧ P.inv (upd G' t (gRD L C g i jr false e r)) m')
    (fun G' m' n' => n' < n ∧ m'.current = t ∧ P.inv (upd G' t (gRD L C g i jr true e r)) m')
    (fun q G' m' n' => n' = n ∧ m'.current = t ∧ ∃ bs r', bs.size = 16 ∧
      SPart 16 8 TR q bs r' ∧ P.inv (upd G' t (gRD L C g i jr false e r')) m')
    (fun q G' m' n' => n' < n ∧ m'.current = t ∧ ∃ bs r', bs.size = 16 ∧
      SPart 16 8 TR q bs r' ∧ P.inv (upd G' t (gRD L C g i jr true e r')) m')
    (fun _ G' m' n' => n' < n ∧ m'.current = t ∧ P.inv (upd G' t (gRD L C g i jr true e r)) m')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨rfl, hc, hi⟩ fun G' m' n' ⟨hn, hc', hi'⟩ => h n' hn G' m' hc' hi'
  · -- Linux: the push of the `timespec` block
    rintro G' m' n' Q' ⟨rfl, hc', hi'⟩ hk
    exact FCond.wp_liftPartCur hF (.inl (gRD_lph hF)) hi' hc' halloc hpt
      fun q m'' r' _ hq hc'' _ _ hi'' => hk q G' m'' _
        ⟨rfl, hc'', _, r', by simp, hq, by rwa [hsp] at hi''⟩
  · -- its undefined bytes
    rintro q G' m' n' Q' ⟨rfl, hc', bs, r', hbs, hq, hi'⟩ hk
    exact FCond.wp_liftPart hF (.inl (gRD_lph hF)) hi' hc'
      (SPart.storeBytes_all (bs' := Array.replicate 16 Byte.undef) (by decide) hbs (by simp)
        (Nat.dvd_refl 8)) (by rw [hpt]; exact hq)
      fun _ m'' r'' _ hq' hc'' _ _ hi'' => hk G' m'' _
        ⟨rfl, hc'', _, r'', by simp, hq', by rwa [hsp] at hi''⟩
  · rintro q G' m' n' ⟨_, _, _, _, _, _, hi'⟩
    exact hF.wordWordAt (hF.wRest (.inr rfl)) hi'
  · -- the OS wait at the epoch
    rintro q G' m' n' Q' ⟨rfl, hc', bs, r', hbs, hq, hi'⟩ hk
    exact FCond.wp_osWaitEp hC (gRD_ph hF) (gRD_lph hF) hc' hi' hlive
      fun k hk' w G₁ m₁ hc₁ hto hi₁ => hk w G₁ m₁ k hto
        ⟨hk', hc₁, bs, r', hbs, hq, by rwa [hwk] at hi₁⟩
  · -- the `free` of the block: the part is `r` again
    rintro q G' m' n' Q' ⟨hn, hc', bs, r', hbs, hq, hi'⟩ hk
    exact FCond.wp_liftPartCur hF (.inl (gRD_lph hF)) hi' hc' (hfree q bs hbs)
      (by rw [hpt]; exact hq)
      fun _ m'' r'' _ hq' hc'' _ _ hi'' => hk G' m'' _
        ⟨hn, hc'', by rwa [hsp, show r'' = r from hq'] at hi''⟩
  · -- macOS: the OS wait at the epoch, then its return code
    rintro G' m' n' ⟨-, -, hi'⟩
    exact hF.wordWordAt (hF.wRest (.inr rfl)) hi'
  · rintro G' m' n' Q' ⟨rfl, hc', hi'⟩ hk
    exact FCond.wp_osWaitEp hC (gRD_ph hF) (gRD_lph hF) hc' hi' hlive
      fun k hk' w G₁ m₁ hc₁ hto hi₁ => hk w G₁ m₁ k hto ⟨hk', hc₁, by rwa [hwk] at hi₁⟩
  · rintro w G' m' n' Q' ⟨hn, hc', hi'⟩ hk
    exact FLock.wp_ulockResult hF hc' hi'
      fun k hk' s' G₁ m₁ hs hc₁ hi₁ => hk s' G₁ m₁ k hs ⟨by omega, hc₁, hi₁⟩

/-- `Deadline.wait` with no timeout (`dwaitOf`), by the registered waiter with its deadline
block `q` (a Plain residual, `hpl`): one call of `Thread.Futex.wait` at the epoch with its value
`e`. -/
theorem dwait_wp (hC : C.Fits L P U ok) (hcost : P.cost = none)
    {DR : BlockId → FAssn} (hpl : ∀ b r, DR b r → r.Plain) {t : ThreadId} {g : γ} {i jr : Nat}
    {e : BitVec 32}
    (hlive : ∀ G₁ m₁, (∃ i jr e, C.ph (G₁ t) = .reg i jr false e) → L.ph (G₁ t) = .away →
      P.inv G₁ m₁ → FCond.sOf (C.lastS m₁) = 0 → (∀ v, (C.ph (G₁ v)).sig = false) →
      P.Live t G₁ m₁)
    {q : Ptr} {r : Res} (G : ThreadId → γ) (m : Mem) (d : Nat) (hc : m.current = t)
    (hdp : DPart DR q bsD r) (hi : P.inv (upd G t (gRD L C g i jr false e r)) m) :
    P.WP t (X.dwait q C.Ep.ptr e) (fun x G' m' d' => x = .ok () ∧ d' < d ∧
      m'.current = t ∧ ∃ r', DPart DR q bsD r' ∧
        P.inv (upd G' t (gRD L C g i jr true e r')) m') G m d := by
  have hF := hC.toFits
  obtain ⟨kT, fin, hdw, hfin⟩ := X.dwait_eq
  rw [hdw, ThreadFutexCode.dwaitOf]
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind, pure_bind, bind_assoc]
  refine WP.bind (FCond.wp_liftPartM hF (.inl (gRD_lph hF)) hi hc dload
    (by rw [L.part_setPart]; exact hdp) fun a m₁ r₁ _ hq hc₁ _ _ hi₁ => ?_)
  obtain ⟨rfl, hdq⟩ := sep_lift.mp hq
  rw [L.setPart_setPart] at hi₁
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, bind_assoc]
  refine WP.bind (WP.callC (X.futexWait_wp hC hcost hlive (.inl (Threadsync.DPart.plain hpl hdq))
    hc₁ hi₁ fun k hk G₂ m₂ hc₂ hi₂ => ?_))
  repeat (first
    | exact ⟨rfl, by omega, hc₂, r₁, hdq, hi₂⟩
    | (show P.WP t (fin _) _ _ _ _; rw [hfin])
    | refine WP.pure' ?_
    | simp only [pure_bind, StateT.run_pure])
  done

/-- The inner loop's invariant: `t` registered at the epoch value `X.ep s` (`sn`: the state
value `X.st s` it read has a signal), the state value with `waiters ≥ signals` (`SOk`), and its
deadline block. -/
def innerInv (DR : BlockId → FAssn) (P : Proto Tgt γ) (L : FLock γ) (C : FCond γ)
    (t : ThreadId) (g : γ) (q : Ptr) (jr : Nat) (D : Nat) (s : X.σ)
    (G : ThreadId → γ) (m : Mem) (d : Nat) : Prop :=
  d < D ∧ m.current = t ∧ FCond.SOk (X.st s) ∧ ∃ i r, DPart DR q bsD r ∧
    P.inv (upd G t (gRD L C g i jr (decide ((X.st s).toNat / 65536 ≠ 0)) (X.ep s) r)) m

/-- The inner loop ends with no signal to take (`istop`), or with `t` holding the mutex again
(`done`). -/
def innerPost (DR : BlockId → FAssn) (P : Proto Tgt γ) (L : FLock γ) (C : FCond γ)
    (t : ThreadId) (g : γ) (q : Ptr) (jr : Nat) (D : Nat) (x : X.E × X.σ)
    (G : ThreadId → γ) (m : Mem) (d : Nat) : Prop :=
  d < D ∧ m.current = t ∧
  ((x.1 = X.istop ∧ ∃ i r, DPart DR q bsD r ∧
      P.inv (upd G t (gRD L C g i jr false (X.ep x.2) r)) m) ∨
    (x.1 = X.done ∧ ∃ rL r, DPart DR q bsD r ∧
      P.inv (upd G t (L.setPart (L.set g .holds rL) r)) m))

theorem inner_body (hC : L.Fits (C.prim L) P U ok) (hcost : P.cost = none)
    (DR : BlockId → FAssn) (hpl : ∀ b r, DR b r → r.Plain)
    (hLc : L.c = X.M.c) (t : ThreadId) (g : γ) (hgx : C.ph g = .out) (hok : ok g) (q : Ptr)
    (jr : Nat) (D : Nat) (hgv : P.Gives (X.M.env ⟨⟩)) (s : X.σ)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (h : X.innerInv DR P L C t g q jr D s G m d) :
    P.WP t ((X.inner C.S.ptr L.ptr).run s) (fun x G' m' d' =>
      if X.iagain x.1 then X.innerInv DR P L C t g q jr D x.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) x.2 < (fun (_ : X.σ) => 0) s)
      else X.innerPost DR P L C t g q jr D x G' m' d') G m d := by
  obtain ⟨hD, hc, hb, i, r, hdp, hi⟩ := h
  rw [X.inner_eq, innerOf, StateT.run_bind]
  -- the loop's tick, paid from the unmetered fragment of the deadline residual
  refine WP.bind ?_
  show P.WP t (ConcM.liftMem Zig.tick >>= fun a => pure (a, s)) _ _ _ _
  refine WP.bind (hC.wp_tick_unmetered hi hc (by rw [gRD_lph hC]; decide)
    (by rw [L.part_setPart]; exact (Threadsync.DPart.plain hpl hdp).unmetered)
    fun m₀ hc hi => WP.pure' ?_)
  obtain ⟨b, hsb⟩ : ∃ b, X.st s = b := ⟨_, rfl⟩
  rw [hsb] at hb hi
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hsb]
  by_cases hs0 : b.toNat / 65536 = 0
  · -- no signal to take
    rw [show decide (b.toNat / 65536 ≠ 0) = false by simp [hs0]] at hi
    simp only [condT_hi0 hs0, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    refine WP.pure' ?_
    simp only [X.iagain_stop, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hD, hc, .inl ⟨rfl, i, r, hdp, hi⟩⟩
  · -- take a signal
    rw [show decide (b.toNat / 65536 ≠ 0) = true by simp [hs0]] at hi
    have hb' := hb
    unfold FCond.SOk at hb'
    simp only [condT_hi1 hs0, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, hsb]
    refine WP.bind (WP.callRC_ok (v := b - 1) (by rw [Auto.sub_ok (by simp; omega)]; rfl) ?_)
    try simp only [StateT.run_get, pure_bind, hsb]
    refine WP.bind (WP.callRC_ok (v := b - 1 - 65536)
      (by try dsimp only
          rw [Auto.sub_ok (by bv_omega)]; rfl) ?_)
    try simp only [StateT.run_get, pure_bind, hsb]
    refine WP.bind (FCond.wp_consume hC (exp := b) (new := b - 1 - 65536) (by omega) (by bv_omega)
      (gRD_ph hC) hi
      fun k hk G₁ m₁ hc₁ => ⟨fun hi₁ => ?_, fun b' hb' hi₁ => ?_⟩)
    · -- the signal taken: `lock`
      rw [gRD_out hC hgx] at hi₁
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
      refine WP.bind (WP.callC (WP.mono ?_ (X.M.lock_wp hC hcost rfl hLc t _
        (by rw [L.ph_setPart, L.ph_set]) ((hC.ok_setPart _ _).mpr ((hC.ok_set _ _ _).mpr hok))
        trivial (by rw [L.part_setPart]; exact Threadsync.DPart.plain hpl hdp) ⟨⟩ hgv
        G₁ m₁ k hi₁)))
      rintro _ G₂ m₂ d₂ ⟨hd₂, hc₂, rL, hi₂⟩
      rw [gD_lock] at hi₂
      repeat (first
        | exact ⟨by omega, hc₂, .inr ⟨rfl, rL, r, hdp, hi₂⟩⟩
        | refine WP.pure' ?_
        | simp only [StateT.run_pure, pure_bind, X.iagain_done, Bool.false_eq_true, ↓reduceIte])
      done
    · -- the `cmpxchg` failed: the read value
      rw [show FCond.afterRead i jr (X.ep s) b' =
          .reg i jr (decide (b'.toNat / 65536 ≠ 0)) (X.ep s) from rfl, gRD_set hC] at hi₁
      simp only [Option.isSome_some, ↓reduceIte, StateT.run_bind]
      refine WP.bind (WP.callRC_ok (x := optPayload (some b')) rfl ?_)
      repeat (first
        | exact ⟨⟨by omega, hc₁, by rw [X.st_setSt]; exact hb', i, r, hdp,
            by rw [X.st_setSt, X.ep_setSt]; exact hi₁⟩, .inl (by omega)⟩
        | refine WP.pure' ?_
        | simp only [StateT.run_pure, StateT.run_modify, StateT.run_bind, pure_bind,
            X.iagain_rep, ↓reduceIte])
      done

/-- The outer loop's invariant: `t` registered before its futex wait at the epoch value
`X.ep s`, with its deadline block. -/
def outerInv (DR : BlockId → FAssn) (P : Proto Tgt γ) (L : FLock γ) (C : FCond γ)
    (t : ThreadId) (g : γ) (q : Ptr) (jr : Nat) (D : Nat) (s : X.σ)
    (G : ThreadId → γ) (m : Mem) (d : Nat) : Prop :=
  d < D ∧ m.current = t ∧ ∃ i r, DPart DR q bsD r ∧
    P.inv (upd G t (gRD L C g i jr false (X.ep s) r)) m

/-- The outer loop ends with `t` holding the mutex again, with its deadline block. -/
def outerPost (DR : BlockId → FAssn) (P : Proto Tgt γ) (L : FLock γ)
    (t : ThreadId) (g : γ) (q : Ptr) (D : Nat) (x : X.E × X.σ)
    (G : ThreadId → γ) (m : Mem) (d : Nat) : Prop :=
  d < D ∧ x.1 = X.done ∧ m.current = t ∧ ∃ rL r, DPart DR q bsD r ∧
    P.inv (upd G t (L.setPart (L.set g .holds rL) r)) m

theorem outer_body (hC : C.Fits L P U ok) (hcost : P.cost = none)
    (DR : BlockId → FAssn) (hpl : ∀ b r, DR b r → r.Plain)
    (hLc : L.c = X.M.c) (t : ThreadId) (g : γ) (hgx : C.ph g = .out) (hok : ok g) (q : Ptr)
    (jr : Nat) (D : Nat) (hgv : P.Gives (X.M.env ⟨⟩))
    (hlive : ∀ G₁ m₁, (∃ i jr e, C.ph (G₁ t) = .reg i jr false e) → L.ph (G₁ t) = .away →
      P.inv G₁ m₁ → FCond.sOf (C.lastS m₁) = 0 → (∀ v, (C.ph (G₁ v)).sig = false) →
      P.Live t G₁ m₁)
    (s : X.σ) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (h : X.outerInv DR P L C t g q jr D s G m d) :
    P.WP t ((X.outer C.S.ptr L.ptr q).run s) (fun x G' m' d' =>
      if X.oagain x.1 then X.outerInv DR P L C t g q jr D x.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) x.2 < (fun (_ : X.σ) => 0) s)
      else X.outerPost DR P L t g q D x G' m' d') G m d := by
  have hF := hC.toFits
  obtain ⟨hD, hc, i, r, hdp, hi⟩ := h
  obtain ⟨k, kerr, hout, hkstop, hkdone⟩ := X.outer_eq
  rw [hout, outerOf, StateT.run_bind]
  -- the loop's tick, paid from the unmetered fragment of the deadline residual
  refine WP.bind ?_
  show P.WP t (ConcM.liftMem Zig.tick >>= fun a => pure (a, s)) _ _ _ _
  refine WP.bind (hF.wp_tick_unmetered hi hc (by rw [gRD_lph hF]; decide)
    (by rw [L.part_setPart]; exact (Threadsync.DPart.plain hpl hdp).unmetered)
    fun m₀ hc hi => WP.pure' ?_)
  simp only [StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
  refine WP.bind (WP.callMC_ptrProject (hF.projE hi) ?_)
  dsimp only
  rw [FCond.ptr_ep]
  refine WP.bind (WP.callC (WP.mono ?_ (X.dwait_wp hC hcost hpl hlive G m₀ d hc hdp hi)))
  rintro x G₁ m₁ d₁ ⟨rfl, hd₁, hc₁, r₁, hdp₁, hi₁⟩
  simp only [isNonErr, isErr, Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, X.pay_ok]
  simp only [StateT.run_bind]
  refine WP.bind (WP.callMC_ptrProject (hF.projE hi₁) ?_)
  dsimp only
  rw [FCond.ptr_ep]
  refine WP.bind (FCond.wp_loadEp hF (gRD_ph hF) hi₁
    fun k₂ hk₂ G₂ m₂ v i' hc₂ hi₂ => ?_)
  rw [gRD_set hF] at hi₂
  simp only [StateT.run_modify, pure_bind]
  refine WP.bind (FCond.wp_loadS hF (gRD_ph hF) hi₂
    fun k₃ hk₃ G₃ m₃ b hc₃ hb hi₃ => ?_)
  rw [show FCond.afterRead i' jr v b = .reg i' jr (decide (b.toNat / 65536 ≠ 0)) v from rfl,
    gRD_set hF] at hi₃
  try simp only [StateT.run_modify, pure_bind]
  refine WP.bind (WP.mono ?_ (WP.loop _ _ (X.innerInv DR P L C t g q jr d) (fun _ => 0)
    (X.innerPost DR P L C t g q jr d) (X.inner_body hF hcost DR hpl hLc t g hgx hok q jr d hgv) _
    G₃ m₃ k₃ ⟨by omega, hc₃, by rw [X.st_setSt]; exact hb, i', r₁, hdp₁,
      by rw [X.st_setSt, X.ep_setSt, X.ep_setEp]; exact hi₃⟩))
  rintro ⟨x, s'⟩ G₄ m₄ d₄ ⟨hd₄, hc₄, ⟨hx, i₄, r₄, hdp₄, hi₄⟩ | ⟨hx, rL, r₄, hdp₄, hi₄⟩⟩
  · obtain rfl : x = X.istop := hx
    show P.WP t ((k X.istop).run s') _ G₄ m₄ d₄
    rw [hkstop, StateT.run_pure]
    refine WP.pure' ?_
    simp only [X.oagain_rep, ↓reduceIte]
    exact ⟨⟨by omega, hc₄, i₄, r₄, hdp₄, hi₄⟩, .inl (by omega)⟩
  · obtain rfl : x = X.done := hx
    show P.WP t ((k X.done).run s') _ G₄ m₄ d₄
    rw [hkdone, StateT.run_pure]
    refine WP.pure' ?_
    simp only [X.oagain_done, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by omega, rfl, hc₄, rL, r₄, hdp₄, hi₄⟩

/-- The end of `FutexImpl.wait`'s body: `t` holds the mutex again, with its deadline block. -/
def fwEnd (DR : BlockId → FAssn) (P : Proto Tgt γ) (L : FLock γ) (t : ThreadId) (g : γ)
    (q : Ptr) (D : Nat) (x : X.E) (G : ThreadId → γ) (m : Mem) (d : Nat) : Prop :=
  d < D ∧ x = X.done ∧ m.current = t ∧ ∃ rL r, DPart DR q bsD r ∧
    P.inv (upd G t (L.setPart (L.set g .holds rL) r)) m

/-- `FutexImpl.wait(null)` by the mutex's holder, out of the condition's code: its deadline
block is in its part from the `alloc` (while it holds the mutex) to the `free` (after it locked
the mutex again). -/
theorem fwait_wp (hC' : C.Fits L P U ok) (hcost : P.cost = none)
    (DR : BlockId → FAssn) (hpl : ∀ b r, DR b r → r.Plain)
    (hLc : L.c = X.M.c) (t : ThreadId) (g : γ) (hgx : C.ph g = .out) (hgh : L.ph g = .holds)
    (hok : ok g) (hgv : P.Gives (X.M.env ⟨⟩)) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hroom : ∀ T, (∀ u, T ≤ u → C.ph (upd G t g u) = .out) → C.nreg (upd G t g) T < 65535)
    (hent : ∀ rX, U (upd G t g) rX m → C.Inv L (upd G t (C.set g .en)) m →
      U (upd G t (C.set g .en)) rX m)
    (hlive : ∀ G₁ m₁, (∃ i jr e, C.ph (G₁ t) = .reg i jr false e) → L.ph (G₁ t) = .away →
      P.inv G₁ m₁ → FCond.sOf (C.lastS m₁) = 0 → (∀ v, (C.ph (G₁ v)).sig = false) →
      P.Live t G₁ m₁)
    (halloc : FTTriple ((· = L.part g) ⋆ cur t) (allocStack 48 8)
      (fun q => DPart DR q (Array.replicate 48 .undef) ⋆ cur t))
    (hfree : ∀ q bs, bs.size = 48 → FTTriple (DPart DR q bs ⋆ cur t)
      (free q) (fun _ => (· = L.part g) ⋆ cur t))
    (hi : P.inv (upd G t g) m) (hc : m.current = t) :
    P.WP t (X.fwait C.S.ptr L.ptr none) (fun x G' m' d' => d' < d ∧
      x = .ok () ∧ m'.current = t ∧ ∃ rL, P.inv (upd G' t (L.set g .holds rL)) m') G m d := by
  have hC := hC'.toFits
  have hi0 := hC.enterEn hgx hgh hroom hent hi
  have hgh0 : L.ph (C.set g .en) = .holds := by rw [hC.lph]; exact hgh
  obtain ⟨fin, hfw, hfin⟩ := X.fwait_eq
  rw [hfw, fwaitOf]
  refine WP.bind (FCond.wp_liftPartCur hC (.inr hgh0) hi0 hc halloc (hC.lpart _ _)
    (fun q m₁ r₁ _ hdp₁ hc₁ _ _ hi₁ => ?_) (.inl (.inr hcost)))
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map (WP.mono (Q := fun x => X.fwEnd DR P L t g q d x.1) (fun x G₂ m₂ d₂ hx => ?_) ?_)
  · -- the tail: `free` the deadline block
    obtain ⟨hd₂, hx, hc₂, rL, r₂, hdp₂, hi₂⟩ := hx
    show P.WP t (ConcM.liftMem (free q) >>= fun _ => _) _ G₂ m₂ d₂
    refine WP.bind (FCond.wp_liftPartCur hC (.inr (by rw [L.ph_setPart, L.ph_set])) hi₂ hc₂
      (hfree q bsD bsD_size) (by rw [L.part_setPart]; exact hdp₂)
      (fun _ m₃ r₃ _ hr₃ hc₃ _ _ hi₃ => ?_) (.inl (.inr hcost)))
    subst hr₃
    rw [gD_free] at hi₃
    rw [hx, hfin]
    exact WP.pure' ⟨hd₂, rfl, hc₃, rL, hi₃⟩
  -- the body
  simp only [StateT.run_bind, StateT.run_pure, pure_bind]
  refine WP.bind (WP.callMC_ptrProject (hC.projE hi₁) ?_)
  dsimp only
  rw [FCond.ptr_ep]
  refine WP.bind (FCond.wp_ldEp hC (g := gD L C g .en r₁) (gD_ph hC)
    (by rw [gD_lph hC]; exact hgh) hi₁ fun k₁ hk₁ G₁ m₂ v i hc₂ hi₂ => ?_)
  rw [gD_set hC] at hi₂
  simp only [StateT.run_modify, pure_bind]
  refine WP.bind (FCond.wp_reg hC (gD_ph hC) (by rw [gD_lph hC]; exact hgh) hi₂
    fun k₂ hk₂ G₂ m₃ jr old hc₃ hro hi₃ => ?_)
  rw [gD_set hC] at hi₃
  simp only [StateT.run_modify, StateT.run_get, pure_bind, X.st_setSt, X.st_setEp,
    condT_room hro]
  refine WP.bind (WP.callRC_ok X.dassert_true ?_)
  try simp only [StateT.run_get, pure_bind, X.st_setSt, X.st_setEp]
  refine WP.bind (WP.callRC_ok (v := old + 1)
    (by unfold FCond.RegOld at hro; rw [Auto.add_ok (by simp; omega)]; rfl) ?_)
  try simp only [StateT.run_modify, StateT.run_get, pure_bind]
  -- `unlock`
  refine WP.bind (WP.callC (WP.mono ?_ (X.M.unlock_wp hC hcost rfl hLc t _
    (by rw [gD_lph hC]; exact hgh)
    ((hC.ok_setPart _ _).mpr (by rw [hC.ok_calm _ _ .out rfl rfl, FCond.set_of hgx]; exact hok))
    (X.M.unlock_unmetered_pre _ _
      (by rw [L.part_setPart]; exact (Threadsync.DPart.plain hpl hdp₁).unmetered))
    ⟨⟩ hgv G₂ m₃ k₂ hi₃ hc₃)))
  rintro _ G₃ m₄ d₃ ⟨hd₃, hc₄, hi₄⟩
  rw [gD_unlock hC] at hi₄
  try simp only [StateT.run_get, pure_bind, X.fd_setSt, X.fd_setEp, X.fd_setFd]
  -- `Deadline.init(null)` and its store in the deadline block
  rw [X.dinit_eq]
  refine WP.bind (WP.callC (WP.pure' ?_))
  refine WP.bind (FCond.wp_liftPartM hC (.inl (gRD_lph hC)) hi₄ hc₄
    (dstore (bs := Array.replicate 48 .undef) (by simp)) (by rw [L.part_setPart]; exact hdp₁)
    fun _ m₅ r₅ _ hdp₅ hc₅ _ _ hi₅ => ?_)
  rw [L.setPart_setPart] at hi₅
  refine WP.mono ?_ (WP.loop _ _ (X.outerInv DR P L C t g q jr d) (fun _ => 0)
    (X.outerPost DR P L t g q d) (X.outer_body hC' hcost DR hpl hLc t g hgx hok q jr d hgv hlive) _
    G₃ m₅ d₃ ⟨by omega, hc₅, i, r₅, hdp₅, by simp only [X.ep_setSt, X.ep_setEp]; exact hi₅⟩)
  rintro ⟨x, s'⟩ G₄ m₆ d₄ ⟨hd₄, hx, hc₆, rL, r₆, hdp₆, hi₆⟩
  exact ⟨hd₄, hx, hc₆, rL, r₆, hdp₆, hi₆⟩

/-- **`Condition.wait`** by the mutex's holder, out of the condition's code: it returns holding
the mutex again. -/
theorem wait_wp_resource (hC : C.Fits L P U ok) (hcost : P.cost = none)
    {p q : Ptr} (hp : p = C.S.ptr) (hq : q = L.ptr) (hLc : L.c = X.M.c) (t : ThreadId) (g : γ)
    (hgx : C.ph g = .out) (hgh : L.ph g = .holds) (hok : ok g) (_io : Io)
    (hgv : P.Gives (X.M.env ⟨⟩)) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hroom : ∀ T, (∀ u, T ≤ u → C.ph (upd G t g u) = .out) → C.nreg (upd G t g) T < 65535)
    (hent : ∀ rX, U (upd G t g) rX m → C.Inv L (upd G t (C.set g .en)) m →
      U (upd G t (C.set g .en)) rX m)
    (hlive : ∀ G₁ m₁, (∃ i jr e, C.ph (G₁ t) = .reg i jr false e) → L.ph (G₁ t) = .away →
      P.inv G₁ m₁ → FCond.sOf (C.lastS m₁) = 0 → (∀ v, (C.ph (G₁ v)).sig = false) →
      P.Live t G₁ m₁)
    (hpre : plainPart t (L.part g)) (hi : P.inv (upd G t g) m) (hc : m.current = t) :
    P.WP t (X.wait p q) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ r' rL, keepPart t (L.part g) r' ∧
        P.inv (upd G' t (L.set (L.setPart g r') .holds rL)) m') G m d := by
  subst hp hq
  obtain ⟨DR, hpl, halloc, hfree⟩ := Threadsync.plain_elim (t := t) hpre
  obtain ⟨kerr, fin, hw, hfin⟩ := X.wait_eq
  rw [hw, waitOf]
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind, pure_bind]
  refine WP.bind (WP.callC (WP.mono ?_ (X.fwait_wp hC hcost DR hpl hLc t g hgx hgh hok hgv G m d
    hroom hent hlive halloc hfree hi hc)))
  rintro x G₁ m₁ d₁ ⟨hd₁, rfl, hc₁, rL, hi₁⟩
  rw [← L.setPart_self g] at hi₁
  repeat (first
    | exact ⟨hd₁, hc₁, L.part g, rL, rfl, hi₁⟩
    | (show P.WP t (fin _) _ _ _ _; rw [hfin])
    | refine WP.pure' ?_
    | simp only [StateT.run_pure, StateT.run_bind, pure_bind, isNonErr, isErr, Bool.not_false,
        ↓reduceIte, X.payW_ok])
  done

end

/-- **`Thread.Condition` (`FutexImpl`) is a condition** (`CondImpl`), with the code's mutex, in
every program whose code it is, given its target's wake at the epoch (`hwake`). Its environment is
the mutex's. -/
def impl : CondImpl Tgt where
  wait p _ q := X.wait p q
  signal p _ := X.signal p
  broadcast p _ := X.broadcast p
  c := X.M.c
  env := X.M.env
  env_persistent := X.M.env_persistent
  wait_pre := plainPart
  wait_post := keepPart
  wait_plain_pre _ _ h := h
  wait_plain_post _ _ _ _ hr := hr
  signal_pre := payUnmetered
  signal_post := keepPart
  signal_unmetered_pre _ _ hu := hu
  signal_unmetered_post _ _ _ _ hr := hr
  broadcast_pre := payUnmetered
  broadcast_post := keepPart
  broadcast_unmetered_pre _ _ hu := hu
  broadcast_unmetered_post _ _ _ _ hr := hr
  wait_wp_resource := X.wait_wp_resource
  signal_wp_resource hC hcost _ hp t g hgx hgo hsx io _ :=
    X.signal_wp_resource hwake hC.toFits hcost hp t g hgx hgo hsx io
  broadcast_wp_resource hC hcost _ hp t g hgx hgo hsx io _ :=
    X.broadcast_wp_resource hwake hC.toFits hcost hp t g hgx hgo hsx io

end Zig.ThreadCondCode
