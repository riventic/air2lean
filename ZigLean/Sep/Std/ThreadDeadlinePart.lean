import ZigLean.Sep.Std.ThreadDeadline
import ZigLean.Sep.Sync.LockSteps
import ZigLean.Sep.Fsym.AutoWP

/-!
# A waiter with a `Thread.Futex.Deadline` in its part, for every primitive

`ResetEvent.timedWait` and `Condition.timedWait` (Zig 0.14.1 and 0.15.2) keep a `Deadline` in a block on
the waiter's stack. This file is what both need of `ThreadDeadlineCode`, for a waiter whose part is the
state of the clock next to a rest `rF` with the plain mode:
- the part's states: `Dl` (the block with a started timer) and `Bl` (the block with any bytes), with
  the steps from the `alloc` to the `free`;
- `dwait_wp`: `Deadline.wait` at a word of any primitive next to a lock, from the primitive's timed OS
  wait and its load of the word.
-/

namespace Zig

open FAssn Conc Conc.Proto Os

namespace ThreadDeadlineCode

open ThreadDeadline

variable {Tgt : Type} {env : Os.Env} (X : ThreadDeadlineCode Tgt env) {V : Clock → Int → Prop}
  {rF : Res} {ns : BitVec 64} {s : Nat} {q : Ptr}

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

variable {X} in
theorem Dl.plain (hF : rF.Plain) {r : Res} (h : X.Dl V rF ns s q r) : r.Plain :=
  let ⟨_, _, _, h⟩ := h
  SPart.plain (fun _ _ => clk_plain hF) h

/-- `Deadline.init(ns)` by the waiter, next to its block. -/
theorem init_part (hv : env.Valid) (hF : rF.Plain) {bs : Array Byte} :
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

variable {X} in
theorem Dl.bl {r : Res} (h : X.Dl V rF ns s q r) : X.Bl V rF q r :=
  let ⟨_, _, _, h⟩ := h
  ⟨_, bytes_size (Timer.bytes_size _ _), h⟩

/-- The block's `free`: the clock's state next to `rF` again. -/
theorem free_part : FTTriple (X.Bl V rF q) (free q) (fun _ => X.Clk V ⋆ (· = rF)) :=
  fun m r rF' hh ⟨_, hbs, hp⟩ hc ho => by
    obtain ⟨b, r₀, h₀, hp⟩ := fix hp
    exact ((SPart.free (by decide) hbs).post fun _ r h => by rw [h]; exact h₀) m r rF' hh hp hc ho

variable {X} in
/-- The block right after `Deadline.init`: both readings of the timer are `s`. -/
theorem Dl.init {r : Res} (hs : Reading V X.TM.clock s)
    (h : TPart (X.Clk V) rF q (bytes ns (Timer.bytes s s)) r) : X.Dl V rF ns s q r :=
  ⟨s, hs, Nat.le_refl s, h⟩

/-- The store of `Deadline.init`'s bytes in the fresh block. -/
theorem store_part : FTTriple (TPart (X.Clk V) rF q (Array.replicate 48 .undef))
    (storeBytes q 8 (bytes ns (Timer.bytes s s)))
    (fun _ => TPart (X.Clk V) rF q (bytes ns (Timer.bytes s s))) :=
  SPart.storeBytes_all (by decide) (by simp) (bytes_size (Timer.bytes_size _ _)) (Nat.dvd_refl 8)

/-- **`Deadline.wait` with a timeout** by thread `t` with its deadline block: the read of the timer on
`t`'s own part, then `Thread.Futex.timedWait` with whatever is left. It takes `t` from `g₁` to `g₂` with
`error.Timeout` or nothing, by the primitive's timed OS wait (`hwait`) or its load of the word
(`hload`), as `FutexTimedCode.timedWait_wp`. -/
theorem dwait_wp {γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {t : ThreadId} {g₁ g₂ : γ} {p : Ptr}
    {e : BitVec 32} (hP : L.Fits K P U ok) (hcost : P.cost = none) (hv : env.Valid)
    (hV : ElapsedFits V X.TM.clock) (hF : rF.Plain) (hl₁ : L.ph g₁ ≠ .gone) (hl₂ : L.ph g₂ ≠ .gone)
    (hs : Reading V X.TM.clock s)
    (hword : ∀ {G m r}, P.inv (upd G t (L.setPart g₁ r)) m → m.wordAt p = true)
    (hwait : ∀ {G m n r} {Q : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop}, m.current = t →
      P.inv (upd G t (L.setPart g₁ r)) m →
      (∀ k, k < n → ∀ w G₁ m', m'.current = t → P.inv (upd G₁ t (L.setPart g₂ r)) m' → Q w G₁ m' k) →
      P.WP t (Os.futexWait p e true : ConcM Tgt Os.WaitResult) Q G m n)
    (hload : ∀ {σ : Type} {s : σ} {G m n r}
      {Q : BitVec 32 × σ → (ThreadId → γ) → Mem → Nat → Prop}, m.current = t →
      P.inv (upd G t (L.setPart g₁ r)) m →
      (∀ k, k < n → ∀ v G₁ m', m'.current = t → P.inv (upd G₁ t (L.setPart g₂ r)) m' →
        Q (v, s) G₁ m' k) →
      P.WP t ((atomicLoadC (n := 32) AtomicOrder.seqCst 4 p : CM Tgt σ (BitVec 32)).run s) Q G m n)
    (r : Res) (G : ThreadId → γ) (m : Mem) (n : Nat) (hdl : X.Dl V rF ns s q r) (hc : m.current = t)
    (hi : P.inv (upd G t (L.setPart g₁ r)) m) :
    P.WP t (X.dwait q p e) (fun x G' m' d' => (x = .ok () ∨ x = .error "Timeout") ∧ d' < n ∧
      m'.current = t ∧ ∃ r', X.Dl V rF ns s q r' ∧ P.inv (upd G' t (L.setPart g₂ r')) m') G m n := by
  obtain ⟨v, hp, hsp, hpart⟩ := hdl
  obtain ⟨kN, k, fin, hdw, hk, hfin⟩ := X.dwait_some
  have hl : ∀ r, L.ph (L.setPart g₁ r) ≠ .gone := fun r => by rw [L.ph_setPart]; exact hl₁
  obtain ⟨left, hk'⟩ : ∃ left : Ptr → BitVec 32 → BitVec 64 → BitVec 64 → BitVec 64,
      ∀ p e d v, k p e d v = callC (X.TF.timedWait p e (left p e d v)) >>= fun z => pure (X.dret z) :=
    ⟨fun p e d v => (hk p e d v).choose, fun p e d v => (hk p e d v).choose_spec⟩
  -- the read of the timer
  have hread : ∀ {G : ThreadId → γ} {m : Mem} {d : Nat} {r : Res}
      {Q : BitVec 64 → (ThreadId → γ) → Mem → Nat → Prop},
      TPart (X.Clk V) rF q (bytes ns (Timer.bytes s v)) r → m.current = t →
      P.inv (upd G t (L.setPart g₁ r)) m →
      (∀ a G₁ m₁ r₁ d₁, d₁ ≤ d → X.Dl V rF ns s q r₁ → m₁.current = t →
        P.inv (upd G₁ t (L.setPart g₁ r₁)) m₁ → Q a G₁ m₁ d₁) →
      P.WP t (X.TM.read (q.add 16)) Q G m d := fun hr hc hi h =>
    hP.wp_callPart hcost (X.TM.read_part hv hV hF hs hp hsp) hi hc (hl _)
      (by rw [L.part_setPart]; exact hr) fun a G₁ m₁ r₁ d₁ hd ⟨v, hv, hsv, hr₁⟩ hc₁ hi₁ =>
        h a G₁ m₁ r₁ d₁ hd ⟨v, hv, hsv, hr₁⟩ hc₁ (by rwa [L.setPart_setPart] at hi₁)
  -- the wait with what is left; the `timespec`'s block is admitted by the part's plain mode
  have hrest : ∀ {G : ThreadId → γ} {m : Mem} {d : Nat} {r : Res} {ns' : BitVec 64}
      {Q : Except ErrName Unit → (ThreadId → γ) → Mem → Nat → Prop},
      X.Dl V rF ns s q r → m.current = t → P.inv (upd G t (L.setPart g₁ r)) m →
      (∀ k, k < d → ∀ x G₁ m', x = .ok () ∨ x = .error "Timeout" → m'.current = t →
        P.inv (upd G₁ t (L.setPart g₂ r)) m' → Q x G₁ m' k) →
      P.WP t (X.TF.timedWait p e ns') Q G m d := fun hr hc hi h =>
    X.TF.timedWait_wp hP hcost hl₁ hl₂ (.inl (Dl.plain hF hr)) hword hwait hload hc hi h
  rw [hdw]
  fsym [hP.wp_liftPartLive (g := L.setPart g₁ r) (t := t) (hg := hl r) (hi := hi) (hc := hc)
      (htt := load_timeout (d := ns) (Timer.bytes_size s v))
      (hp := by simpa only [L.part_setPart] using hpart) (hret := .inl (.inr hcost)),
    hP.wp_liftPartLive (g := L.setPart g₁ _) (t := t) (hg := hl _)
      (htt := SPart.project (P := fun _ => X.Clk V ⋆ (· = rF)) (q := q) (k := 16)
        (bs := bytes ns (Timer.bytes s v)) (by rw [bytes_size (Timer.bytes_size _ _)]; decide)
        (by rw [bytes_size (Timer.bytes_size _ _)]; decide)) (hret := .inl (.inr hcost)),
    hread, hk', hrest, L.part_setPart, L.setPart_setPart, hfin]

end ThreadDeadlineCode

end Zig
