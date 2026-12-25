import ZigLean.Sep.Std.ThreadEvent
import ZigLean.Sep.Std.ThreadDeadline
import ZigLean.Sep.Sync.EventTimed
import ZigLean.Sep.Sync.IoFutexTimed
import ZigLean.Sep.Sync.LockSteps
import ZigLean.Sep.Sync.StructRest
import ZigLean.Sep.Fsym.AutoWP

/-!
# `Thread.ResetEvent.timedWait` (`EventTimedImpl`), once for every program

`ResetEvent.timedWait(ns)` of Zig 0.14.1 and 0.15.2 is `FutexImpl.wait` with a timeout: `isSet`, then
`waitUntilSet` with a `Deadline` (`ZigLean/Sep/Std/ThreadDeadline.lean`) in the waiter's stack block. Each
pass of its loop waits with what is left of the timeout and reads the word; `error.Timeout` leaves the
loop only from a pass whose read found the event not set.

`ThreadEventTimedCode` is that code next to `ThreadEventCode`. `ThreadEventTimedCode.implOf` is the
contract `EventTimedImpl`, for a waiter that holds the state of the clock (`Os.clockIn`) next to a rest
with the plain mode.

**What `error.Timeout` says here**: nothing about the clock (the OS may end a timed wait at any time,
premise OSF-01) and nothing about the event (a set may come after the last read), so `Expired` is `True`.
The waiter is out of the event's code. **The contract is conditional** on
`Os.ElapsedFits V k`, which no premise gives: without it `Timer.read` can panic
(`ZigLean/Sep/Std/ThreadTimer.lean`).
-/

namespace Zig

open FAssn Conc Conc.Proto Os

namespace FEvent

variable {Tgt γ σ : Type} {L : FLock γ} {E : FEvent γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {t : ThreadId} {G : ThreadId → γ}
  {m : Mem} {n : Nat} {g : γ} {s : σ}

/-- **The waiter's OS futex wait with a timeout** (`Os.futexWait` with `timed`, OSF-01) at the word with
the value `waiting`, at `w1`, the current thread: it goes on at `w1` with any result, `timedOut` too. The
sleep can end by itself, so the client owes no liveness. -/
theorem wp_osWaitTimed (hE : L.Fits (E.prim L) P U ok) {e : BitVec 32} (he : e = 1)
    (hg : E.ph g = .w1) (hgo : L.ph g = .out) (hc : m.current = t) (hi : P.inv (upd G t g) m)
    {Q : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ r G₁ m', m'.current = t → P.inv (upd G₁ t g) m' → Q r G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t (Os.futexWait E.W.ptr e true : ConcM Tgt Os.WaitResult) Q G m n := by
  have hs : (E.prim L).pl.set g ((E.prim L).pl.ph g) = g := (E.prim L).pl.set_self g
  exact hE.wp_wordOsWaitTimed (hE.wRest rfl) (hE.wAp rfl) ((E.prim L).pl.ph g) hgo hc hi
    (fun G₁ m₁ b o hg₁ => waitOs hE hgo G₁ m₁ b o (by rwa [hs, or_self] at hg₁))
    (fun G₁ m₁ hg₁ _ hi₁ => by rw [hs, ← hg₁, upd_same]; exact hi₁)
    (waitRead hE hg hgo (hE.liveWaiter hi (.inr hg))) (waitSleepTimed hE he hg hgo)
    (by rw [hs]; exact waitEndTimed hE hg hgo (hE.heldOut hgo hi)) (by rw [hs]; exact h) hcost
    (hE.liveWaiter hi (.inr hg))

/-- **A load at the word by the waiter at `w1` that decides nothing** (`Thread.Futex.timedWait` with no
time left): it stays at `w1`, whatever it read. -/
theorem wp_loadStay (hE : L.Fits (E.prim L) P U ok) {ord : AtomicOrder} (hg : E.ph g = .w1)
    (hgo : L.ph g = .out) (hi : P.inv (upd G t g) m)
    {Q : BitVec 32 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ d, d < n → ∀ v G₁ m', m'.current = t → P.inv (upd G₁ t g) m' → Q (v, s) G₁ m' d)
    (hcost : P.cost = none := by first | rfl | assumption) :
    P.WP t ((atomicLoadC (n := 32) ord 4 E.W.ptr : CM Tgt σ (BitVec 32)).run s) Q G m n :=
  FLock.wp_wordLoad hE (hE.wRest rfl) (hE.wAp rfl) hi (hlv := hE.liveWaiter hi (.inr hg))
    fun k hk G₁ rY m₁ m' b _ hg₁ hc₁ hU hiL hY _ _ _ _ hh hw' hw₀ hct ⟨_, hr⟩ hA hS _ hL =>
      h k (by omega) b G₁ m' ((hA (fun _ => none) (fun _ _ _ => rfl)).current.trans hc₁) (by
        have := waitRead hE hg hgo (hE.liveWaiter hi (.inr hg)) G₁ rY m₁ m' hg₁ hc₁ hU hiL.w hY hh hw'
          hw₀ hct (.load hr) hA hS hL
        rw [← hg₁, upd_same]; exact this)

end FEvent

/-- `ResetEvent.timedWait` in normal form: `FutexImpl.wait` with the timeout. -/
def ThreadEventCode.twaitOf {Tgt σ E : Type} [Inhabited σ]
    (fwait : Ptr → Option (BitVec 64) → ConcM Tgt (Except ErrName Unit))
    (ret : Except ErrName Unit → E) (fin : E → ConcM Tgt (Except ErrName Unit)) (p : Ptr)
    (ns : BitVec 64) : ConcM Tgt (Except ErrName Unit) := do
  let e ← StateT.run' ((do
      let r ← callC (fwait p (some ns))
      pure (ret r)) : CM Tgt σ E) default
  fin e

/-- `Thread.ResetEvent` with `timedWait` in a program's generated code (module doc). -/
structure ThreadEventTimedCode (Tgt : Type) (env : Os.Env) extends ThreadEventCode Tgt,
    ThreadDeadlineCode Tgt env where
  /-- `ResetEvent.timedWait`. -/
  twait : Ptr → BitVec 64 → ConcM Tgt (Except ErrName Unit)
  twait_eq : ∃ (σ E : Type) (_ : Inhabited σ) (r : Except ErrName Unit → E)
      (fin : E → ConcM Tgt (Except ErrName Unit)),
    (∀ p ns, twait p ns = ThreadEventCode.twaitOf (σ := σ) fwait r fin p ns) ∧ ∀ v, fin (r v) = pure v

namespace ThreadEventTimedCode

open ThreadEventCode ThreadDeadline

variable {Tgt : Type} {env : Os.Env} (X : ThreadEventTimedCode Tgt env) {V : Clock → Int → Prop}

section
variable {γ : Type} {L : FLock γ} {E : FEvent γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {t : ThreadId} {g : γ} {rF : Res}
  {ns : BitVec 64} {s : Nat} {q : Ptr}

/-- The state of the clock of the code's timer. -/
abbrev Clk (V : Clock → Int → Prop) : FAssn := clockIn env V X.TM.clock

/-- The waiter's part `r` while it waits: the deadline block `q` with a timer that started at `s`, the
clock's state, and the rest `rF`. -/
def Dl (V : Clock → Int → Prop) (rF : Res) (ns : BitVec 64) (s : Nat) (q : Ptr) (r : Res) : Prop :=
  ∃ p, Reading V X.TM.clock p ∧ s ≤ p ∧
    TPart (X.Clk V) rF q (bytes ns (Timer.bytes s p)) r

theorem clk_plain {K : FAssn} (hF : rF.Plain) {r : Res} (h : (K ⋆ (· = rF)) r) : r.Plain := by
  obtain ⟨r₁, r₂, -, rfl, -, rfl⟩ := h
  exact hF.rsum_right _

theorem Dl.plain (hF : rF.Plain) {r : Res} (h : X.Dl V rF ns s q r) : r.Plain :=
  let ⟨_, _, _, h⟩ := h
  SPart.plain (fun _ _ => clk_plain hF) h

/-- `Deadline.init(ns)` by the waiter, next to its block. -/
theorem init_part (hv : env.ClockLt) (hF : rF.Plain) {bs : Array Byte} :
    CTriple (TPart (X.Clk V) rF q bs) (X.dinit (some ns)) (fun b r => ∃ s,
      Reading V X.TM.clock s ∧ b = bytes ns (Timer.bytes s s) ∧ TPart (X.Clk V) rF q bs r) := by
  obtain ⟨k, hk, hkok⟩ := X.dinit_some
  rw [hk]
  refine (X.TM.start_part hv hF).bind fun x => ?_
  refine CTriple.pre (P := FAssn.ex fun t => FAssn.ex fun s => ⟪x = .ok t ∧ Reading V X.TM.clock s ∧
    Enc.encode t = Timer.bytes s s⟫ ⋆ TPart (X.Clk V) rF q bs) ?_
    fun r ⟨t, s, h1, h2, h3, h4⟩ => ⟨t, s, sep_lift.mpr ⟨⟨h1, h2, h3⟩, h4⟩⟩
  refine CTriple.ex fun t => CTriple.ex fun s => CTriple.lift fun ⟨hx, hs, ht⟩ => ?_
  subst hx
  rw [hkok, ht, bytes_eq (by simp) (Timer.bytes_size _ _)]
  exact .ret' _ fun r h => ⟨s, hs, rfl, h⟩

/-- `Thread.Futex.timedWait(word, waiting, ns)` by a waiter at `w1` whose part `r` admits the `timespec`
block: it goes on at `w1` with `error.Timeout` or nothing. -/
theorem futexTimedWait_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none)
    (hgo : L.ph g = .out) {r : Res} (hpre : stackPre 24 t r) {G : ThreadId → γ} {m : Mem} {n : Nat}
    (hc : m.current = t) (hi : P.inv (upd G t (gD L E g .w1 r)) m)
    {Q : Except ErrName Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, k < n → ∀ x G₁ m', x = .ok () ∨ x = .error "Timeout" → m'.current = t →
      P.inv (upd G₁ t (gD L E g .w1 r)) m' → Q x G₁ m' k) :
    P.WP t (X.TF.timedWait E.W.ptr 1 ns) Q G m n := by
  have hgo' : ∀ r', L.ph (gD L E g .w1 r') = .out := fun _ => by rw [gD_lph hE]; exact hgo
  refine X.TF.timedWait_wp hE hcost (g₁ := gD L E g .w1 r) (g₂ := gD L E g .w1 r)
    (by rw [hgo']; decide) (by rw [hgo']; decide) hpre (fun hi => hE.wordWordAt (hE.wRest rfl) hi)
    (fun {G m n r Q} hc hi h => ?_) (fun {σ s G m n r Q} hc hi h => ?_) hc (by rwa [gD_setPart])
    (fun k hk x G₁ m' hx hc' hi' => h k hk x G₁ m' hx hc' (by rwa [gD_setPart] at hi'))
  · rw [gD_setPart] at hi
    exact FEvent.wp_osWaitTimed hE rfl (gD_ph hE) (hgo' _) hc hi
      (fun d hd w G₁ m' hc' hi' => h d hd w G₁ m' hc' (by rwa [gD_setPart])) hcost
  · rw [gD_setPart] at hi
    exact FEvent.wp_loadStay hE (gD_ph hE) (hgo' _) hi
      (fun d hd w G₁ m' hc' hi' => h d hd w G₁ m' hc' (by rwa [gD_setPart])) hcost

/-- **`Deadline.wait` with a timeout** by a waiter at `w1` with its deadline block: the read of the timer
on the waiter's own part, then `Thread.Futex.timedWait` with whatever is left. It goes on at `w1` with
`error.Timeout` or nothing. -/
theorem dwait_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none) (hv : env.ClockLt)
    (hV : ElapsedFits V X.TM.clock) (hF : rF.Plain) (hgo : L.ph g = .out)
    (hs : Reading V X.TM.clock s) (r : Res) (G : ThreadId → γ) (m : Mem) (n : Nat)
    (hdl : X.Dl V rF ns s q r) (hc : m.current = t) (hi : P.inv (upd G t (gD L E g .w1 r)) m) :
    P.WP t (X.dwait q E.W.ptr 1) (fun x G' m' d' => (x = .ok () ∨ x = .error "Timeout") ∧ d' < n ∧
      m'.current = t ∧ ∃ r', X.Dl V rF ns s q r' ∧ P.inv (upd G' t (gD L E g .w1 r')) m') G m n := by
  obtain ⟨p, hp, hsp, hpart⟩ := hdl
  obtain ⟨kN, k, fin, hdw, hk, hfin⟩ := X.dwait_some
  have hgo' : ∀ r', L.ph (gD L E g .w1 r') = .out := fun _ => by rw [gD_lph hE]; exact hgo
  obtain ⟨left, hk'⟩ : ∃ left : Ptr → BitVec 32 → BitVec 64 → BitVec 64 → BitVec 64,
      ∀ p e d v, k p e d v = callC (X.TF.timedWait p e (left p e d v)) >>= fun z => pure (X.dret z) :=
    ⟨fun p e d v => (hk p e d v).choose, fun p e d v => (hk p e d v).choose_spec⟩
  -- the read of the timer
  have hread : ∀ {G : ThreadId → γ} {m : Mem} {d : Nat} {r : Res}
      {Q : BitVec 64 → (ThreadId → γ) → Mem → Nat → Prop},
      TPart (X.Clk V) rF q (bytes ns (Timer.bytes s p)) r → m.current = t →
      P.inv (upd G t (gD L E g .w1 r)) m →
      (∀ a G₁ m₁ r₁ d₁, d₁ ≤ d → X.Dl V rF ns s q r₁ → m₁.current = t →
        P.inv (upd G₁ t (gD L E g .w1 r₁)) m₁ → Q a G₁ m₁ d₁) →
      P.WP t (X.TM.read (q.add 16)) Q G m d := fun hr hc hi h =>
    hE.wp_callPart hcost (X.TM.read_part hv hV hF hs hp hsp) hi hc (by rw [hgo']; decide)
      (by rw [gD_part]; exact hr) fun a G₁ m₁ r₁ d₁ hd ⟨v, hv, hsv, hr₁⟩ hc₁ hi₁ =>
        h a G₁ m₁ r₁ d₁ hd ⟨v, hv, hsv, hr₁⟩ hc₁ (by rwa [gD_setPart] at hi₁)
  -- the wait with what is left; the `timespec`'s block is admitted by the part's plain mode
  have hwait : ∀ {G : ThreadId → γ} {m : Mem} {d : Nat} {r : Res} {ns' : BitVec 64}
      {Q : Except ErrName Unit → (ThreadId → γ) → Mem → Nat → Prop},
      X.Dl V rF ns s q r → m.current = t → P.inv (upd G t (gD L E g .w1 r)) m →
      (∀ k, k < d → ∀ x G₁ m', x = .ok () ∨ x = .error "Timeout" → m'.current = t →
        P.inv (upd G₁ t (gD L E g .w1 r)) m' → Q x G₁ m' k) →
      P.WP t (X.TF.timedWait E.W.ptr 1 ns') Q G m d := fun hr hc hi h =>
    X.futexTimedWait_wp hE hcost hgo (.inl (Dl.plain X hF hr)) hc hi h
  rw [hdw]
  fsym [FEvent.wp_liftPart hE (g := gD L E g .w1 r) (t := t) (hgo := hgo' r) (hi := hi) (hc := hc)
      (htt := load_timeout (d := ns) (Timer.bytes_size s p))
      (hp := by simpa only [gD_part] using hpart) (hret := .inl (.inr hcost)),
    FEvent.wp_liftPart hE (g := gD L E g .w1 _) (t := t) (hgo := hgo' _)
      (htt := SPart.project (P := fun _ => X.Clk V ⋆ (· = rF)) (q := q) (k := 16)
        (bs := bytes ns (Timer.bytes s p)) (by rw [bytes_size (Timer.bytes_size _ _)]; decide)
        (by rw [bytes_size (Timer.bytes_size _ _)]; decide)) (hret := .inl (.inr hcost)),
    hread, hk', hwait, gD_ph hE, gD_lph hE, gD_part, gD_setPart, hfin]

/-! ## The deadline block's steps on the waiter's part -/

/-- The block's `allocStack`: the part is the clock's state `rR` next to `rF`. -/
theorem alloc_part (hF : rF.Plain) {rR : Res} (hK : X.Clk V rR) (hd : FHeap.Disjoint rR.heap rF.heap) :
    FTTriple (· = rsum rR rF) (allocStack 48 8)
      (fun q => TPart (X.Clk V) rF q (Array.replicate 48 .undef)) :=
  (SPart.alloc (rsum rR rF) (hF.rsum_right _) (by decide) (by decide)).post fun q r h => by
    obtain ⟨A, b, hq, h0, hA, r₁, r₂, hd', rfl, hb, rfl⟩ := h.get
    exact SPart.of hq h0 hA ⟨r₁, _, hd', rfl, hb, rR, rF, hd, rfl, hK, rfl⟩

/-- The deadline block `q` with any bytes, next to the clock's state and `rF`: what `waitUntilSet` frees. -/
def Bl (V : Clock → Int → Prop) (rF : Res) (q : Ptr) (r : Res) : Prop :=
  ∃ bs : Array Byte, bs.size = 48 ∧ TPart (X.Clk V) rF q bs r

theorem Dl.bl {r : Res} (h : X.Dl V rF ns s q r) : X.Bl V rF q r :=
  let ⟨_, _, _, h⟩ := h
  ⟨_, bytes_size (Timer.bytes_size _ _), h⟩

/-- The block's `free`: the clock's state next to `rF` again. -/
theorem free_part : FTTriple (X.Bl V rF q) (free q) (fun _ => X.Clk V ⋆ (· = rF)) :=
  fun m r rF' hh ⟨_, hbs, hp⟩ hc ho => by
    obtain ⟨b, r₀, h₀, hp⟩ := fix hp
    exact ((SPart.free (by decide) hbs).post fun _ r h => by rw [h]; exact h₀) m r rF' hh hp hc ho

/-- The block right after `Deadline.init`: both readings of the timer are `s`. -/
theorem Dl.init {r : Res} (hs : Reading V X.TM.clock s)
    (h : TPart (X.Clk V) rF q (bytes ns (Timer.bytes s s)) r) : X.Dl V rF ns s q r :=
  ⟨s, hs, Nat.le_refl s, h⟩

/-- `Deadline.init(ns)` by a waiter with its deadline block. -/
theorem dinit_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none) (hv : env.ClockLt)
    (hF : rF.Plain) (hgo : L.ph g = .out) {bs : Array Byte} {r : Res} {G : ThreadId → γ} {m : Mem}
    {d : Nat} (hc : m.current = t) (hr : TPart (X.Clk V) rF q bs r)
    (hi : P.inv (upd G t (gD L E g .w1 r)) m)
    {Q : Array Byte → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ s G₁ m₁ r₁ d₁, d₁ ≤ d → Reading V X.TM.clock s → TPart (X.Clk V) rF q bs r₁ →
      m₁.current = t → P.inv (upd G₁ t (gD L E g .w1 r₁)) m₁ → Q (bytes ns (Timer.bytes s s)) G₁ m₁ d₁) :
    P.WP t (X.dinit (some ns)) Q G m d :=
  hE.wp_callPart hcost (X.init_part (V := V) hv hF) hi hc (by rw [gD_lph hE, hgo]; decide)
    (by rw [gD_part]; exact hr) fun a G₁ m₁ r₁ d₁ hd hx hc₁ hi₁ => by
      obtain ⟨s, hs, hb, hr₁⟩ := hx
      subst hb; exact h s G₁ m₁ r₁ d₁ hd hs hr₁ hc₁ (by rwa [gD_setPart] at hi₁)

/-! ## `waitUntilSet` with a timeout -/

/-- The loop's invariant: `t` is a waiter at `w1` with its deadline block `q`. -/
def twusInv (V : Clock → Int → Prop) (rF : Res) (ns : BitVec 64) (s : Nat) (P : Proto Tgt γ)
    (L : FLock γ) (E : FEvent γ) (t : ThreadId) (g : γ) (q : Ptr) (D : Nat) (_ : X.σ)
    (G : ThreadId → γ) (m : Mem) (d : Nat) : Prop :=
  d ≤ D ∧ m.current = t ∧ ∃ r, X.Dl V rF ns s q r ∧ P.inv (upd G t (gD L E g .w1 r)) m

/-- The loop ends when `t` reads `is_set` (it is out of the event's code), or with `error.Timeout`, still
at `w1`. -/
def twusPost (V : Clock → Int → Prop) (rF : Res) (ns : BitVec 64) (s : Nat) (P : Proto Tgt γ)
    (L : FLock γ) (E : FEvent γ) (t : ThreadId) (g : γ) (q : Ptr) (D : Nat) (x : X.E × X.σ)
    (G : ThreadId → γ) (m : Mem) (d : Nat) : Prop :=
  d ≤ D ∧ m.current = t ∧ ∃ r, X.Dl V rF ns s q r ∧
    ((x.1 = X.stop ∧ (X.st x.2 == 2) = true ∧ E.IsSet m ∧ E.Synced t m ∧
        P.inv (upd G t (gD L E g .out r)) m) ∨
      x.1 = X.ret (.error "Timeout") ∧ P.inv (upd G t (gD L E g .w1 r)) m)

/-- One repeat of the loop: `Deadline.wait`, then an acquire load. `error.Timeout` ends the loop only
where the load read `waiting`. -/
theorem twus_body (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none) (hv : env.ClockLt)
    (hV : ElapsedFits V X.TM.clock) (hF : rF.Plain) (hgo : L.ph g = .out)
    (hs : Reading V X.TM.clock s) (D : Nat) (z : X.σ) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (h : X.twusInv V rF ns s P L E t g q D z G m d) :
    P.WP t ((X.body E.W.ptr q).run z) (fun x G' m' d' =>
      if X.again x.1 then X.twusInv V rF ns s P L E t g q D x.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) x.2 < (fun (_ : X.σ) => 0) z)
      else X.twusPost V rF ns s P L E t g q D x G' m' d') G m d := by
  obtain ⟨kd, hb, hkd, hke⟩ := X.body_eq
  have hu : ∀ {r}, X.Dl V rF ns s q r → 0 < r.gh.ac.frag .unmetered := fun h => (Dl.plain X hF h).2
  rw [hb, wusBodyOf]
  fsym [hE.wp_tick_unmetered (g := gD L E g .w1 _) (t := t), hu,
    X.dwait_wp hE hcost hv hV hF hgo hs,
    FEvent.wp_load hE (g := gD L E g .w1 _) (.inr (gD_ph hE))
      (by simpa only [gD_lph hE] using hgo),
    gD_ph hE, gD_lph hE, gD_set hE, gD_part, gD_setPart, twusInv, twusPost, hkd, hke, X.st_setSt,
    X.again_rep, X.again_stop, X.again_ret]

/-- What a timed wait returns: `ok` with the event set and the caller synchronized with a set, or
`error.Timeout`, which says nothing (module doc). -/
def TimedPost (E : FEvent γ) (t : ThreadId) (x : Except ErrName Unit) (m : Mem) : Prop :=
  (x = .ok () ∧ E.IsSet m ∧ E.Synced t m) ∨ x = .error "Timeout"

/-- A waiter that timed out leaves the event's code. -/
theorem leave_part (hE : L.Fits (E.prim L) P U ok) (hgo : L.ph g = .out) {G : ThreadId → γ} {m : Mem}
    {r : Res} (h : P.inv (upd G t (gD L E g .w1 r)) m) : P.inv (upd G t (gD L E g .out r)) m := by
  have := hE.leaveWait (gD_ph hE) (by rw [gD_lph hE]; exact hgo) h
  rwa [gD_set hE] at this

/-- The store of `Deadline.init`'s bytes in the fresh block. -/
theorem store_part : FTTriple (TPart (X.Clk V) rF q (Array.replicate 48 .undef))
    (storeBytes q 8 (bytes ns (Timer.bytes s s)))
    (fun _ => TPart (X.Clk V) rF q (bytes ns (Timer.bytes s s))) :=
  SPart.storeBytes_all (by decide) (by simp) (bytes_size (Timer.bytes_size _ _)) (Nat.dvd_refl 8)

/-- `waitUntilSet` after its `cmpxchg` by a waiter that is out already (it read `is_set`). -/
theorem twusTail_out {kl : X.E → CM Tgt X.σ X.E} {z : X.σ}
    (hz : X.st z = 2) {G : ThreadId → γ} {m : Mem} {d : Nat}
    {Q : X.E × X.σ → (ThreadId → γ) → Mem → Nat → Prop} (h : Q (X.ret (.ok ()), z) G m d) :
    P.WP t ((wusTailOf X.st X.fd X.dassert X.dinit (X.body) X.again kl X.ret E.W.ptr (some ns)).run z)
      Q G m d := by
  fsym [X.wp_dassert, wusTailOf, wusFinOf, hz]

/-- The loop of `waitUntilSet` by a waiter at `w1` with its deadline block: it ends with the event set, or
with `error.Timeout`. Either way the waiter is out of the event's code. -/
theorem twusLoop_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none) (hv : env.ClockLt)
    (hV : ElapsedFits V X.TM.clock) (hF : rF.Plain) (hgo : L.ph g = .out)
    (hs : Reading V X.TM.clock s) {z : X.σ} {r : Res} (hr : X.Dl V rF ns s q r) {G : ThreadId → γ}
    {m : Mem} {d : Nat} (hc : m.current = t) (hi : P.inv (upd G t (gD L E g .w1 r)) m)
    {Q : X.E × X.σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h₁ : ∀ z' G₁ m₁ r₁ d₁, d₁ ≤ d → X.st z' = 2 → E.IsSet m₁ → E.Synced t m₁ → X.Dl V rF ns s q r₁ →
      m₁.current = t → P.inv (upd G₁ t (gD L E g .out r₁)) m₁ → Q (X.stop, z') G₁ m₁ d₁)
    (h₂ : ∀ z' G₁ m₁ r₁ d₁, d₁ ≤ d → X.Dl V rF ns s q r₁ → m₁.current = t →
      P.inv (upd G₁ t (gD L E g .out r₁)) m₁ → Q (X.ret (.error "Timeout"), z') G₁ m₁ d₁) :
    P.WP t ((Zig.loop (X.body E.W.ptr q) X.again).run z) Q G m d := by
  refine WP.mono (fun x G₁ m₁ d₁ hp => ?_) (WP.loop _ _ (X.twusInv V rF ns s P L E t g q d) (fun _ => 0)
    (X.twusPost V rF ns s P L E t g q d) (X.twus_body hE hcost hv hV hF hgo hs d) z G m d
    ⟨Nat.le_refl d, hc, r, hr, hi⟩)
  obtain ⟨e, z'⟩ := x
  obtain ⟨hd, hc₁, r₁, hr₁, ⟨rfl, hst, hset, hsy, hi₁⟩ | ⟨rfl, hi₁⟩⟩ := hp
  · exact h₁ z' G₁ m₁ r₁ d₁ hd (eq_of_beq hst) hset hsy hr₁ hc₁ hi₁
  · exact h₂ z' G₁ m₁ r₁ d₁ hd hr₁ hc₁ (leave_part hE hgo hi₁)

set_option maxHeartbeats 800000 in
/-- `waitUntilSet` after its `cmpxchg` by a waiter at `w1`: `Deadline.init`, then the loop. It is out of
the event's code with its block. -/
theorem twusTail_wait (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none) (hv : env.ClockLt)
    (hV : ElapsedFits V X.TM.clock) (hF : rF.Plain) (hgo : L.ph g = .out)
    {kl : X.E → CM Tgt X.σ X.E} (hkl : kl X.stop = wusFinOf X.st X.dassert X.ret)
    (hkr : ∀ v, kl (X.ret v) = pure (X.ret v)) {z : X.σ} (hz : X.st z = 1) (hq : X.fd z = q) {r : Res}
    (hr : TPart (X.Clk V) rF q (Array.replicate 48 .undef) r) {G : ThreadId → γ} {m : Mem} {d : Nat}
    (hc : m.current = t) (hi : P.inv (upd G t (gD L E g .w1 r)) m)
    {Q : X.E × X.σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ x z' G₁ m₁ s r₁ d₁, d₁ ≤ d → TimedPost E t x m₁ → X.Dl V rF ns s q r₁ → m₁.current = t →
      P.inv (upd G₁ t (gD L E g .out r₁)) m₁ → Q (X.ret x, z') G₁ m₁ d₁) :
    P.WP t ((wusTailOf X.st X.fd X.dassert X.dinit (X.body) X.again kl X.ret E.W.ptr (some ns)).run z)
      Q G m d := by
  subst hq
  fsym [X.wp_dassert, X.dinit_wp hE hcost hv hF hgo,
    FEvent.wp_liftPart hE (g := gD L E g .w1 _) (t := t)
      (hgo := by simpa only [gD_lph hE] using hgo) (htt := X.store_part) (hret := .inl (.inr hcost)),
    Dl.init, X.twusLoop_wp hE hcost hv hV hF hgo, wusTailOf, wusFinOf, hkl, hkr, hz, gD_part, gD_setPart,
    TimedPost]

/-- `waitUntilSet` after its `cmpxchg`, whatever the word was: `2` is `twusTail_out`, `1` is
`twusTail_wait`. -/
theorem twusTail_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none) (hv : env.ClockLt)
    (hV : ElapsedFits V X.TM.clock) (hF : rF.Plain) (hgo : L.ph g = .out)
    {kl : X.E → CM Tgt X.σ X.E} (hkl : kl X.stop = wusFinOf X.st X.dassert X.ret)
    (hkr : ∀ v, kl (X.ret v) = pure (X.ret v)) {z : X.σ} (hq : X.fd z = q) {r : Res}
    (hr : TPart (X.Clk V) rF q (Array.replicate 48 .undef) r) {G : ThreadId → γ} {m : Mem} {d : Nat}
    (hc : m.current = t)
    (hi : (X.st z = 2 ∧ E.IsSet m ∧ E.Synced t m ∧ P.inv (upd G t (gD L E g .out r)) m) ∨
      X.st z = 1 ∧ P.inv (upd G t (gD L E g .w1 r)) m)
    {Q : X.E × X.σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ x z' G₁ m₁ r₁ d₁, d₁ ≤ d → TimedPost E t x m₁ → X.Bl V rF q r₁ → m₁.current = t →
      P.inv (upd G₁ t (gD L E g .out r₁)) m₁ → Q (X.ret x, z') G₁ m₁ d₁) :
    P.WP t ((wusTailOf X.st X.fd X.dassert X.dinit (X.body) X.again kl X.ret E.W.ptr (some ns)).run z)
      Q G m d := by
  obtain ⟨hz, hset, hsy, hi⟩ | ⟨hz, hi⟩ := hi
  · exact X.twusTail_out hz
      (h _ _ _ _ _ _ (Nat.le_refl d) (.inl ⟨rfl, hset, hsy⟩) ⟨_, by simp, hr⟩ hc hi)
  · exact X.twusTail_wait hE hcost hv hV hF hgo hkl hkr hz hq hr hc hi
      fun x z' G₁ m₁ s r₁ d₁ hd hx hr₁ hc₁ hi₁ => h x z' G₁ m₁ r₁ d₁ hd hx (Dl.bl X hr₁) hc₁ hi₁

/-- The `free` of the deadline block by a waiter that is out: what the wait returns stays true. -/
theorem twusFree_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none) (hgx : E.ph g = .out)
    (hgo : L.ph g = .out) {r : Res} (hr : X.Bl V rF q r) {G : ThreadId → γ} {m : Mem} {d : Nat}
    (hc : m.current = t) (hi : P.inv (upd G t (gD L E g .out r)) m)
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ m₁ r₁, (∀ x, TimedPost E t x m → TimedPost E t x m₁) → (X.Clk V ⋆ (· = rF)) r₁ →
      m₁.current = t → P.inv (upd G t (L.setPart g r₁)) m₁ → Q () G m₁ d) :
    P.WP t (ConcM.liftMem (free q) : ConcM Tgt Unit) Q G m d :=
  FEvent.wp_liftPart hE (by rw [gD_lph hE]; exact hgo) hi hc X.free_part (by rw [gD_part]; exact hr)
    (fun _ m₁ r₁ hrun hr₁ hc₁ hh hi₁ => h m₁ r₁ (fun _ hx =>
      hx.imp_left fun ⟨h1, h2, h3⟩ => ⟨h1, E.IsSet_of_hist_eq hh h2, h3.of_clocks hh (free_clocks hrun)⟩)
      hr₁ hc₁ (by rwa [gD_setPart, gD, FEvent.set_of hgx] at hi₁)) (.inl (.inr hcost))

/-- **`waitUntilSet(ns)`** by a waiter at `p₀` (`w0` or `w1`) whose part is the clock's state next to
`rF`: it is out of the event's code again, with that part. -/
theorem twus_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none) (hv : env.ClockLt)
    (hV : ElapsedFits V X.TM.clock) (hF : rF.Plain) (hgx : E.ph g = .out) (hgo : L.ph g = .out)
    {p₀ : EPh} (hp₀ : p₀.Waiting) {rR : Res} (hK : X.Clk V rR) (hd : FHeap.Disjoint rR.heap rF.heap)
    (hg : L.part g = rsum rR rF) (G : ThreadId → γ) (m : Mem) (d : Nat) (hc : m.current = t)
    (hi : P.inv (upd G t (E.set g p₀)) m) :
    P.WP t (X.wus E.W.ptr (some ns)) (fun x G' m' d' => d' ≤ d ∧ m'.current = t ∧
      TimedPost E t x m' ∧ ∃ r', (X.Clk V ⋆ (· = rF)) r' ∧ P.inv (upd G' t (L.setPart g r')) m')
      G m d := by
  obtain ⟨kl, fin, hw, hkl, hkr, hfin⟩ := X.wus_eq
  rw [hw, wusOf]
  rw [← gD_self hE, hg] at hi
  fsym [
    FEvent.wp_liftPart hE (g := gD L E g p₀ (rsum rR rF)) (t := t)
      (hgo := by simpa only [gD_lph hE] using hgo) (htt := X.alloc_part hF hK hd)
      (hp := by simp only [gD_part]) (hret := .inl (.inr hcost)),
    X.twusTail_wp hE hcost hv hV hF hgo hkl hkr, X.twusFree_wp hE hcost hgx hgo,
    FEvent.wp_load hE (g := gD L E g p₀ _),
    FEvent.wp_cas hE (g := gD L E g .w0 _),
    (WP.liftMem_liftR (P := P) (t := t)
      (hnone := fun _ => (show P.Partial from Or.inr hcost))),
    hfin, X.st_setSt, X.fd_setSt, X.fd_setFd,
    gD_ph hE, gD_lph hE, gD_set hE, gD_part, gD_setPart]

/-- **`FutexImpl.wait(ns)`** by a waiter at `w0` after its entry: `isSet`, then `waitUntilSet`. -/
theorem tfwait_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none) (hv : env.ClockLt)
    (hV : ElapsedFits V X.TM.clock) (hF : rF.Plain) (hgx : E.ph g = .out) (hgo : L.ph g = .out)
    {rR : Res} (hK : X.Clk V rR) (hd : FHeap.Disjoint rR.heap rF.heap) (hg : L.part g = rsum rR rF)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t (E.set g .w0)) m) :
    P.WP t (X.fwait E.W.ptr (some ns)) (fun x G' m' d' => d' < d ∧ m'.current = t ∧
      TimedPost E t x m' ∧ ∃ r', (X.Clk V ⋆ (· = rF)) r' ∧ P.inv (upd G' t (L.setPart g r')) m')
      G m d := by
  obtain ⟨fin, hfw, hfin⟩ := X.fwait_eq
  obtain ⟨ifin, his, hifin⟩ := X.isSet_eq
  have hself : ∀ {G : ThreadId → γ} {m : Mem}, P.inv (upd G t (E.set (E.set g .w0) .out)) m →
      P.inv (upd G t (L.setPart g (rsum rR rF))) m := fun h => by
    rw [← hg, L.setPart_self]; rwa [E.set_set, FEvent.set_of hgx] at h
  have hK' : (X.Clk V ⋆ (· = rF)) (rsum rR rF) := ⟨rR, rF, hd, rfl, hK, rfl⟩
  rw [hfw, fwaitOf, his, isSetOf]
  fsym [FEvent.wp_load hE (g := E.set g .w0) (t := t)
      (hg := .inl (E.ph_set _ _)) (hgo := by rw [hE.lph]; exact hgo) (hi := hi),
    X.twus_wp hE hcost hv hV hF hgx hgo (hK := hK) (hd := hd) (hg := hg), hfin, hifin, E.set_set,
    hself, hK', hE.lph, hE.lpart, EPh.Waiting, TimedPost]

/-- **`ResetEvent.timedWait(ns)`** by a thread out of the event's and the lock's code, as the only waiter
(`hone`, `hhb`), whose part is the clock's state next to a rest with the plain mode. -/
theorem twait_wp (hE : L.Fits (E.prim L) P U ok) (hcost : P.cost = none) (hv : env.ClockLt)
    (hV : ElapsedFits V X.TM.clock) {p : Ptr} (hp : p = E.W.ptr) (hF : rF.Plain)
    (hgx : E.ph g = .out) (hgo : L.ph g = .out) (hwx : E.wx g) {rR : Res} (hK : X.Clk V rR)
    (hd : FHeap.Disjoint rR.heap rF.heap) (hg : L.part g = rsum rR rF) (G : ThreadId → γ) (m : Mem)
    (d : Nat) (hone : ∀ u, u ≠ t → ¬ (E.ph (G u)).Waiting)
    (hhb : ∀ j < (E.W.hist m).size, FEvent.Cur (E.W.hist m) j →
      (E.W.hist m)[j]!.Val (1 : BitVec 32) → VClock.le (E.W.hist m)[j]!.clock (m.clocks[t]!) = true)
    (hi : P.inv (upd G t g) m) :
    P.WP t (X.twait p ns) (fun x G' m' d' => d' < d ∧ m'.current = t ∧
      TimedPost E t x m' ∧ ∃ r', (X.Clk V ⋆ (· = rF)) r' ∧ P.inv (upd G' t (L.setPart g r')) m')
      G m d := by
  subst hp
  obtain ⟨_, _, _, r, fin, hw, hfin⟩ := X.twait_eq
  rw [hw, twaitOf]
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind, StateT.run_pure]
  refine WP.bind (WP.callC (WP.mono (fun x G' m' d' h => ?_)
    (X.tfwait_wp hE hcost hv hV hF hgx hgo hK hd hg G m d (hE.enterWait hgx hgo hwx hone hhb hi))))
  refine WP.pure' ?_
  show P.WP t (fin (r x)) _ _ _ _
  rw [hfin]
  exact WP.pure' h

end

/-- **`Thread.ResetEvent` is an event with a wait that can time out** (`EventTimedImpl`), over the
program's `EventImpl` `base`, for a clock that OSK-01 allows (`ClockLt`) and under the hypothesis
`ElapsedFits` on the clock of the code's timer (module doc). -/
def implOf (base : EventImpl Tgt) (hv : env.ClockLt) (hV : ElapsedFits V X.TM.clock) :
    EventTimedImpl Tgt Io (T := BitVec 64) (fun _ => True) (fun _ => True) (fun _ => True) where
  toEventImpl := base
  waitTimeout p _ ns := X.twait p ns
  Pending _ _ := False
  -- std's `Thread.Futex` has no cancelation, and its wait reads no state of one
  Ready _ _ _ := True
  clock _ := X.Clk V
  wait_timeout_wp_resource hE hcost _ hp t g hgx hgo hwx _ _ ns _ G m d rR rF hK hF hd hg hone hhb _ _ hi := by
    refine WP.mono (fun x G' m' d' h => ?_)
      (X.twait_wp hE hcost hv hV hp hF hgx hgo hwx hK hd hg G m d hone hhb hi)
    obtain ⟨h1, h2, h3, _, ⟨rR', _, hd', rfl, hK', rfl⟩, hi'⟩ := h
    exact ⟨h1, h2, h3.imp id fun h => .inr ⟨h, trivial⟩, rR', hK', hd', hi'⟩

end ThreadEventTimedCode

/-- **The clock's state at the program's start** (what the waiter of `implOf` holds): the memory has it,
for a clock `k` whose readings from here on are in the range `V k`. -/
theorem Mem.Has.clockIn {m : Mem} (hns : m.NoStack) {env : Os.Env} {V : Clock → Int → Prop} {k : Clock}
    (hV : ∀ i, m.os.clockReads ≤ i → V k (env.clock k i)) : m.Has (clockIn env V k) :=
  ((Mem.Has.emp hns).sep_env .clock fun _ h _ => by rw [h.2.2]; rfl).mono fun _ h =>
    ⟨_, sep_lift.mpr ⟨hV, sep_emp.mp h⟩⟩

end Zig
