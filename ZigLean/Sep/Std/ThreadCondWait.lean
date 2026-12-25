import ZigLean.Sep.Std.ThreadCond
import ZigLean.Sep.Sync.LockSteps
import ZigLean.Sep.Fsym.AutoWP

/-!
# The wait of `Thread.Condition` (`FutexImpl.wait`), once for every timeout

`FutexImpl.wait(mutex, timeout)` (Zig 0.14.1 and 0.15.2) keeps a `Deadline` in a block on the waiter's
stack: it registers, unlocks, starts the deadline and repeats `Deadline.wait` at the epoch until a
signal is there to take. `Condition.wait` calls it with `null`, `Condition.timedWait` with a number of
nanoseconds. This file is the walk of that code over `ThreadCondCode` for both.

The walk does not look into the block. A caller gives the block's states as assertions on the waiter's
part, each with the plain mode (the waiter locks the mutex again while the block lives):
- `fwait_wp`: `B q` for the fresh block, `S q bs` for the result `bs` of `Deadline.init` before its
  store, `D q` for the block with the deadline, `R` for the part after the `free`;
- `outer_wp`: `Deadline.wait` on `D q` (`hdw`), which returns nothing, or `error.Timeout` where `T`
  holds, and then the code after an `error.Timeout` (`hto`).

Its instances are `Condition.wait` (`Proofs/Threadsync/CondCode.lean`, `T` false) and
`Condition.timedWait` (`ZigLean/Sep/Std/ThreadCondTimed.lean`).
-/

namespace Zig.ThreadCondCode

open Conc Proto FAssn

variable {Tgt : Type} (X : ThreadCondCode Tgt) {γ : Type} {L : FLock γ} {C : FCond γ}
  {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-! ## The inner loop: take a signal -/

/-- The inner loop's invariant: `t` registered at the epoch value `X.ep s`, with its block (`D`), and
the state value `X.st s` that it read last counts it. `sn b` is the waiter's place after it read `b`. -/
def innerInv (sn : BitVec 32 → Bool) (D : FAssn) (P : Proto Tgt γ) (L : FLock γ) (C : FCond γ)
    (t : ThreadId) (g : γ) (jr : Nat) (d₀ : Nat) (s : X.σ) (G : ThreadId → γ) (m : Mem) (d : Nat) :
    Prop :=
  d < d₀ ∧ m.current = t ∧ FCond.LOk (X.st s) ∧ ∃ i r, D r ∧
    P.inv (upd G t (gRD L C g i jr (sn (X.st s)) (X.ep s) r)) m

/-- `t` holds the mutex again, with its block. -/
def lockedPost (D : FAssn) (P : Proto Tgt γ) (L : FLock γ) (t : ThreadId) (g : γ)
    (G : ThreadId → γ) (m : Mem) : Prop :=
  ∃ rL r, D r ∧ P.inv (upd G t (L.setPart (L.set g .holds rL) r)) m

/-- The inner loop ends with no signal to take (`stop`), or with `t` holding the mutex again
(`done`). -/
def innerPost (sn : BitVec 32 → Bool) (stop : X.E) (D : FAssn) (P : Proto Tgt γ) (L : FLock γ)
    (C : FCond γ) (t : ThreadId) (g : γ) (jr : Nat) (d₀ : Nat) (x : X.E × X.σ) (G : ThreadId → γ)
    (m : Mem) (d : Nat) : Prop :=
  d < d₀ ∧ m.current = t ∧
  ((x.1 = stop ∧ (X.st x.2).toNat / 65536 = 0 ∧ FCond.LOk (X.st x.2) ∧ ∃ i r, D r ∧
      P.inv (upd G t (gRD L C g i jr (sn (X.st x.2)) (X.ep x.2) r)) m) ∨
    (x.1 = X.done ∧ lockedPost D P L t g G m))

/-- **`lock` by a waiter that is out of the condition's code**, with its block. -/
theorem relock_wp (hC : L.Fits (C.prim L) P U ok) (hcost : P.cost = none) (hLc : L.c = X.M.c)
    {t : ThreadId} {g : γ} (hok : ok g) (hgv : P.Gives (X.M.env ⟨⟩)) {D : FAssn}
    (hpl : ∀ r, D r → r.Plain) {r : Res} (hr : D r) {G : ThreadId → γ} {m : Mem} {d : Nat}
    (hi : P.inv (upd G t (L.setPart (L.set g .out rnil) r)) m) :
    P.WP t (X.M.lock L.ptr ⟨⟩) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧ lockedPost D P L t g G' m')
      G m d := by
  refine WP.mono ?_ (X.M.lock_wp hC hcost rfl hLc t _ (by rw [L.ph_setPart, L.ph_set])
    ((hC.ok_setPart _ _).mpr ((hC.ok_set _ _ _).mpr hok)) trivial
    (by rw [L.part_setPart]; exact hpl r hr) ⟨⟩ hgv G m d hi)
  rintro _ G₂ m₂ d₂ ⟨hd₂, hc₂, rL, hi₂⟩
  rw [gD_lock] at hi₂
  exact ⟨hd₂, hc₂, rL, r, hr, hi₂⟩

/-- One pass of an inner loop with the exits `rep` and `stop`: the wait's own after a wake-up, and the
one after a timeout. -/
theorem inner_wp (hC : L.Fits (C.prim L) P U ok) (hcost : P.cost = none) {D : FAssn}
    (hpl : ∀ r, D r → r.Plain) (hLc : L.c = X.M.c) (t : ThreadId) (g : γ) (hgx : C.ph g = .out)
    (hok : ok g) (jr : Nat) (d₀ : Nat) (hgv : P.Gives (X.M.env ⟨⟩)) {sn : BitVec 32 → Bool}
    (hsn : ∀ b, b.toNat / 65536 ≠ 0 → sn b = true)
    (hread : ∀ {G : ThreadId → γ} {m : Mem} {i : Nat} {e b : BitVec 32} {r : Res},
      P.inv (upd G t (gRD L C g i jr (decide (b.toNat / 65536 ≠ 0)) e r)) m →
      P.inv (upd G t (gRD L C g i jr (sn b) e r)) m)
    {rep stop : X.E} {again : X.E → Bool} (hrep : again rep = true) (hstop : again stop = false)
    (hdone : again X.done = false) (s : X.σ)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (h : X.innerInv sn D P L C t g jr d₀ s G m d) :
    P.WP t ((innerOf X.st X.setSt (fun q => X.M.lock q ⟨⟩) rep stop X.done C.S.ptr L.ptr).run s)
      (fun x G' m' d' => if again x.1 then X.innerInv sn D P L C t g jr d₀ x.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) x.2 < (fun (_ : X.σ) => 0) s)
      else X.innerPost sn stop D P L C t g jr d₀ x G' m' d') G m d := by
  obtain ⟨hd, hc, hb, i, r, hr, hi⟩ := h
  rw [innerOf, StateT.run_bind]
  -- the loop's tick, paid from the unmetered fragment of the part
  refine WP.bind ?_
  show P.WP t (ConcM.liftMem Zig.tick >>= fun a => pure (a, s)) _ _ _ _
  refine WP.bind (hC.wp_tick_unmetered hi hc (by rw [gRD_lph hC]; decide)
    (by rw [L.part_setPart]; exact (hpl r hr).unmetered) fun m₀ hc hi => WP.pure' ?_)
  obtain ⟨b, hsb⟩ : ∃ b, X.st s = b := ⟨_, rfl⟩
  rw [hsb] at hb hi
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hsb]
  by_cases hs0 : b.toNat / 65536 = 0
  · -- no signal to take
    simp only [condT_hi0 hs0, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
    refine WP.pure' ?_
    simp only [hstop, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hd, hc, .inl ⟨rfl, by rw [hsb]; exact hs0, by rw [hsb]; exact hb, i, r, hr,
      by rw [hsb]; exact hi⟩⟩
  · -- take a signal
    rw [hsn b hs0] at hi
    have hb' := hb.1
    unfold FCond.SOk at hb'
    simp only [condT_hi1 hs0, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, hsb]
    refine WP.bind (WP.callRC_ok (v := b - 1) (by rw [Auto.sub_ok (by simp; omega)]; rfl) ?_)
    dsimp only
    refine WP.bind (WP.callRC_ok (v := b - 1 - 65536)
      (by rw [Auto.sub_ok (by bv_omega)]; rfl) ?_)
    simp only [hsb]
    refine WP.bind (FCond.wp_consume hC (exp := b) (new := b - 1 - 65536) (by omega) (by bv_omega)
      (gRD_ph hC) hi
      fun k hk G₁ m₁ hc₁ => ⟨fun hi₁ => ?_, fun b' hb' hi₁ => ?_⟩)
    · -- the signal taken: `lock`
      rw [gRD_out hC hgx] at hi₁
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
      refine WP.bind (WP.callC (WP.mono ?_ (X.relock_wp hC hcost hLc hok hgv hpl hr hi₁)))
      rintro _ G₂ m₂ d₂ ⟨hd₂, hc₂, hl⟩
      rw [StateT.run_pure]
      refine WP.pure' ?_
      simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, hc₂, .inr ⟨rfl, hl⟩⟩
    · -- the `cmpxchg` failed: the read value
      rw [show FCond.afterRead i jr (X.ep s) b' =
          .reg i jr (decide (b'.toNat / 65536 ≠ 0)) (X.ep s) from rfl, gRD_set hC] at hi₁
      simp only [Option.isSome_some, ↓reduceIte, StateT.run_bind]
      refine WP.bind (WP.callRC_ok (x := optPayload (some b')) rfl ?_)
      simp only [StateT.run_modify, StateT.run_pure, pure_bind]
      refine WP.pure' ?_
      simp only [hrep, ↓reduceIte]
      exact ⟨⟨by omega, hc₁, by rw [X.st_setSt]; exact hb', i, r, hr,
        by rw [X.st_setSt, X.ep_setSt]; exact hread hi₁⟩, .inl (by omega)⟩

/-! ## The outer loop: `Deadline.wait` -/

/-- The outer loop's invariant: `t` registered before its futex wait at the epoch value `X.ep s`, with
its block; the state value that it read last counts it. -/
def outerInv (D : FAssn) (P : Proto Tgt γ) (L : FLock γ) (C : FCond γ) (t : ThreadId) (g : γ)
    (jr : Nat) (d₀ : Nat) (s : X.σ) (G : ThreadId → γ) (m : Mem) (d : Nat) : Prop :=
  d < d₀ ∧ m.current = t ∧ FCond.LOk (X.st s) ∧ ∃ i r, D r ∧
    P.inv (upd G t (gRD L C g i jr false (X.ep s) r)) m

/-- The outer loop ends at an exit of `Ex`, with `t` holding the mutex again and its block. -/
def outerPost (Ex : X.E → Prop) (D : FAssn) (P : Proto Tgt γ) (L : FLock γ) (t : ThreadId) (g : γ)
    (d₀ : Nat) (x : X.E × X.σ) (G : ThreadId → γ) (m : Mem) (d : Nat) : Prop :=
  d < d₀ ∧ Ex x.1 ∧ m.current = t ∧ lockedPost D P L t g G m

/-- **One pass of the outer loop**, for a `Deadline.wait` that returns nothing, or `error.Timeout`
where `T` holds (`hdw`), with the waiter back from its futex wait, and for the code after that error
(`hto`). The exits `Ex` end the loop. -/
theorem outer_wp (hC' : C.Fits L P U ok) (hcost : P.cost = none) {D : FAssn}
    (hpl : ∀ r, D r → r.Plain) (hLc : L.c = X.M.c) (t : ThreadId) (g : γ) (hgx : C.ph g = .out)
    (hok : ok g) (q : Ptr) (jr : Nat) (d₀ : Nat) (hgv : P.Gives (X.M.env ⟨⟩)) {Ex : X.E → Prop}
    (hEx : ∀ e, Ex e → X.oagain e = false) (hdone : Ex X.done) {T : Prop}
    (hdw : ∀ i e r G m d, m.current = t → D r → P.inv (upd G t (gRD L C g i jr false e r)) m →
      P.WP t (X.dwait q C.Ep.ptr e) (fun x G' m' d' =>
        (x = .ok () ∨ x = .error "Timeout" ∧ T) ∧ d' < d ∧ m'.current = t ∧
        ∃ r', D r' ∧ P.inv (upd G' t (gRD L C g i jr true e r')) m') G m d)
    {k : X.E → CM Tgt X.σ X.E} {kerr : Ptr → Ptr → Ptr → Except ErrName Unit → CM Tgt X.σ X.E}
    (hout : ∀ p q d, X.outer p q d =
      outerOf X.ep X.setEp X.setSt X.dwait X.pay X.inner X.iagain k kerr p q d)
    (hkstop : k X.istop = pure X.orep) (hkdone : k X.done = pure X.done)
    (hto : T → ∀ s G m d, X.innerInv (fun _ => true) D P L C t g jr d₀ s G m d →
      P.WP t ((kerr C.S.ptr L.ptr q (.error "Timeout")).run s) (X.outerPost Ex D P L t g d₀) G m d)
    (s : X.σ) (G : ThreadId → γ) (m : Mem) (d : Nat) (h : X.outerInv D P L C t g jr d₀ s G m d) :
    P.WP t ((X.outer C.S.ptr L.ptr q).run s) (fun x G' m' d' =>
      if X.oagain x.1 then X.outerInv D P L C t g jr d₀ x.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) x.2 < (fun (_ : X.σ) => 0) s)
      else X.outerPost Ex D P L t g d₀ x G' m' d') G m d := by
  have hC := hC'.toFits
  obtain ⟨hd, hc, hb, i, r, hr, hi⟩ := h
  have hend : ∀ {x G' m' d'}, X.outerPost Ex D P L t g d₀ x G' m' d' →
      if X.oagain x.1 then X.outerInv D P L C t g jr d₀ x.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) x.2 < (fun (_ : X.σ) => 0) s)
      else X.outerPost Ex D P L t g d₀ x G' m' d' := fun h => by
    simp only [hEx _ h.2.1, Bool.false_eq_true, ↓reduceIte]; exact h
  rw [hout, outerOf, StateT.run_bind]
  -- the loop's tick, paid from the unmetered fragment of the part
  refine WP.bind ?_
  show P.WP t (ConcM.liftMem Zig.tick >>= fun a => pure (a, s)) _ _ _ _
  refine WP.bind (hC.wp_tick_unmetered hi hc (by rw [gRD_lph hC]; decide)
    (by rw [L.part_setPart]; exact (hpl r hr).unmetered) fun m₀ hc hi => WP.pure' ?_)
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine WP.bind (WP.callMC_ptrProject (hC.projE hi) ?_)
  dsimp only
  rw [FCond.ptr_ep]
  refine WP.bind (WP.callC (WP.mono ?_ (hdw i _ r G m₀ d hc hr hi)))
  rintro x G₁ m₁ d₁ ⟨rfl | ⟨rfl, hT⟩, hd₁, hc₁, r₁, hr₁, hi₁⟩
  rotate_left
  · -- `error.Timeout`
    simp only [isNonErr, isErr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact WP.mono (fun _ _ _ _ h => hend h)
      (hto hT s G₁ m₁ d₁ ⟨by omega, hc₁, hb, i, r₁, hr₁, hi₁⟩)
  simp only [isNonErr, isErr, Bool.not_false, ↓reduceIte, pure_bind, X.pay_ok]
  simp only [StateT.run_bind]
  refine WP.bind (WP.callMC_ptrProject (hC.projE hi₁) ?_)
  dsimp only
  rw [FCond.ptr_ep]
  refine WP.bind (FCond.wp_loadEp hC (gRD_ph hC) hi₁
    fun k₂ hk₂ G₂ m₂ v i' hc₂ hi₂ => ?_)
  rw [gRD_set hC] at hi₂
  simp only [StateT.run_modify, pure_bind]
  refine WP.bind (FCond.wp_loadS hC (gRD_ph hC) hi₂
    fun k₃ hk₃ G₃ m₃ b hc₃ hb hi₃ => ?_)
  rw [show FCond.afterRead i' jr v b = .reg i' jr (decide (b.toNat / 65536 ≠ 0)) v from rfl,
    gRD_set hC] at hi₃
  dsimp only
  refine WP.bind (WP.mono ?_ (WP.loop _ _
    (X.innerInv (fun b => decide (b.toNat / 65536 ≠ 0)) D P L C t g jr d) (fun _ => 0)
    (X.innerPost (fun b => decide (b.toNat / 65536 ≠ 0)) X.istop D P L C t g jr d)
    (fun s G m d h => by
      rw [X.inner_eq]
      exact X.inner_wp hC hcost hpl hLc t g hgx hok jr _ hgv (fun b hb => decide_eq_true hb)
        (fun h => h) X.iagain_rep X.iagain_stop X.iagain_done s G m d h) _
    G₃ m₃ k₃ ⟨by omega, hc₃, by rw [X.st_setSt]; exact hb, i', r₁, hr₁,
      by rw [X.st_setSt, X.ep_setSt, X.ep_setEp]; exact hi₃⟩))
  rintro ⟨x, s'⟩ G₄ m₄ d₄ ⟨hd₄, hc₄, ⟨hx, hs₄, hb₄, i₄, r₄, hr₄, hi₄⟩ | ⟨hx, hl⟩⟩
  · obtain rfl : x = X.istop := hx
    show P.WP t ((k X.istop).run s') _ G₄ m₄ d₄
    rw [hkstop, StateT.run_pure]
    refine WP.pure' ?_
    simp only [X.oagain_rep, ↓reduceIte]
    refine ⟨⟨by omega, hc₄, hb₄, i₄, r₄, hr₄, ?_⟩, .inl (by omega)⟩
    dsimp only at hi₄
    rwa [decide_eq_false fun h => h hs₄] at hi₄
  · obtain rfl : x = X.done := hx
    show P.WP t ((k X.done).run s') _ G₄ m₄ d₄
    rw [hkdone, StateT.run_pure]
    exact WP.pure' (hend ⟨by omega, hdone, hc₄, hl⟩)

/-! ## `FutexImpl.wait` -/

/-- **`FutexImpl.wait(o)`** by the mutex's holder, out of the condition's code. The block is in its
part from the `alloc` (while it holds the mutex) to the `free` (after it locked the mutex again);
`hbody` is a pass of the outer loop (`outer_wp`), and an exit `e` with `Ex e v` gives the result `v`. -/
theorem fwait_wp (hC' : C.Fits L P U ok) (hcost : P.cost = none) (hLc : L.c = X.M.c) (t : ThreadId)
    (g : γ) (hgx : C.ph g = .out) (hgh : L.ph g = .holds) (hok : ok g)
    (hgv : P.Gives (X.M.env ⟨⟩)) {o : Option (BitVec 64)} {B D : Ptr → FAssn}
    {S : Ptr → Array Byte → FAssn} {R : FAssn} (hplB : ∀ q r, B q r → r.Plain)
    (halloc : FTTriple ((· = L.part g) ⋆ cur t) (allocStack 48 8) (fun q => B q ⋆ cur t))
    (hinit : ∀ q, CTriple (B q) (X.dinit o) (S q))
    (hstore : ∀ q bs, FTTriple (S q bs) (storeBytes q 8 bs) (fun _ => D q))
    (hfree : ∀ q, FTTriple (D q ⋆ cur t) (free q) (fun _ => R ⋆ cur t))
    {Ex : X.E → Except ErrName Unit → Prop} {fin : X.E → ConcM Tgt (Except ErrName Unit)}
    (hfw : ∀ p q o, X.fwait p q o = fwaitOf X.st X.fd X.setEp X.setSt X.setFd X.dassert
      (fun q => X.M.unlock q ⟨⟩) X.dinit X.outer X.oagain fin p q o)
    (hfin : ∀ e v, Ex e v → fin e = pure v)
    (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hbody : ∀ q jr s G m d', X.outerInv (D q) P L C t g jr d s G m d' →
      P.WP t ((X.outer C.S.ptr L.ptr q).run s) (fun x G' m' d'' =>
        if X.oagain x.1 then X.outerInv (D q) P L C t g jr d x.2 G' m' d'' ∧
          (d'' < d' ∨ d'' = d' ∧ (fun _ => 0) x.2 < (fun (_ : X.σ) => 0) s)
        else X.outerPost (fun e => ∃ v, Ex e v) (D q) P L t g d x G' m' d'') G m d')
    (hroom : ∀ T, (∀ u, T ≤ u → C.ph (upd G t g u) = .out) → C.nreg (upd G t g) T < 65535)
    (hent : ∀ rX, U (upd G t g) rX m → C.Inv L (upd G t (C.set g .en)) m →
      U (upd G t (C.set g .en)) rX m)
    (hi : P.inv (upd G t g) m) (hc : m.current = t) :
    P.WP t (X.fwait C.S.ptr L.ptr o) (fun x G' m' d' => d' < d ∧ m'.current = t ∧
      (∃ e, Ex e x) ∧ ∃ r' rL, R r' ∧ P.inv (upd G' t (L.set (L.setPart g r') .holds rL)) m')
      G m d := by
  have hC := hC'.toFits
  have hi0 := hC.enterEn hgx hgh hroom hent hi
  have hgh0 : L.ph (C.set g .en) = .holds := by rw [hC.lph]; exact hgh
  rw [hfw, fwaitOf]
  refine WP.bind (FCond.wp_liftPartCur hC (.inr hgh0) hi0 hc halloc (hC.lpart _ _)
    (fun q m₁ r₁ _ hr₁ hc₁ _ _ hi₁ => ?_) (.inl (.inr hcost)))
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map (WP.mono (Q := X.outerPost (fun e => ∃ v, Ex e v) (D q) P L t g d)
    (fun x G₂ m₂ d₂ hx => ?_) ?_)
  · -- the tail: `free` the block
    obtain ⟨hd₂, ⟨v, hv⟩, hc₂, rL, r₂, hr₂, hi₂⟩ := hx
    show P.WP t (ConcM.liftMem (free q) >>= fun _ => _) _ G₂ m₂ d₂
    refine WP.bind (FCond.wp_liftPartCur hC (.inr (by rw [L.ph_setPart, L.ph_set])) hi₂ hc₂
      (hfree q) (by rw [L.part_setPart]; exact hr₂)
      (fun _ m₃ r₃ _ hr₃ hc₃ _ _ hi₃ => ?_) (.inl (.inr hcost)))
    rw [L.setPart_setPart, L.setPart_set] at hi₃
    rw [hfin _ v hv]
    exact WP.pure' ⟨hd₂, hc₃, ⟨_, hv⟩, r₃, rL, hr₃, hi₃⟩
  -- the body
  simp only [StateT.run_bind]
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
  simp only [StateT.run_get, pure_bind, X.st_setSt, condT_room hro]
  refine WP.bind (WP.callRC_ok X.dassert_true ?_)
  simp only [X.st_setSt]
  have hn : (old + 1).toNat = old.toNat + 1 := by
    unfold FCond.RegOld at hro
    rw [BitVec.toNat_add_of_lt (by simp; omega)]; rfl
  refine WP.bind (WP.callRC_ok (v := old + 1)
    (by unfold FCond.RegOld at hro; rw [Auto.add_ok (by simp; omega)]; rfl) ?_)
  dsimp only
  -- `unlock`
  refine WP.bind (WP.callC (WP.mono ?_ (X.M.unlock_wp hC hcost rfl hLc t _
    (by rw [gD_lph hC]; exact hgh)
    ((hC.ok_setPart _ _).mpr (by rw [hC.ok_calm _ _ .out rfl rfl, FCond.set_of hgx]; exact hok))
    (X.M.unlock_unmetered_pre _ _ (by rw [L.part_setPart]; exact (hplB q r₁ hr₁).unmetered))
    ⟨⟩ hgv G₂ m₃ k₂ hi₃ hc₃)))
  rintro _ G₃ m₄ d₃ ⟨hd₃, hc₄, hi₄⟩
  rw [gD_unlock hC] at hi₄
  simp only [X.fd_setSt, X.fd_setEp, X.fd_setFd]
  -- `Deadline.init` and its store in the block
  refine WP.bind (WP.callC (hC.wp_callPart hcost (hinit q) hi₄ hc₄ (by rw [gRD_lph hC]; decide)
    (by rw [L.part_setPart]; exact hr₁) fun bs G₄ m₅ r₄ d₄ hd₄ hr₄ hc₅ hi₅ => ?_))
  rw [L.setPart_setPart] at hi₅
  refine WP.bind (FCond.wp_liftPartM hC (.inl (gRD_lph hC)) hi₅ hc₅ (hstore q bs)
    (by rw [L.part_setPart]; exact hr₄) (fun _ m₆ r₅ _ hr₅ hc₆ _ _ hi₆ => ?_) (.inl (.inr hcost)))
  rw [L.setPart_setPart] at hi₆
  refine WP.loop _ _ (X.outerInv (D q) P L C t g jr d) (fun _ => 0)
    (X.outerPost (fun e => ∃ v, Ex e v) (D q) P L t g d) (hbody q jr) _
    G₄ m₆ d₄ ⟨by omega, hc₆, ?_, i, r₅, hr₅, by simp only [X.ep_setSt, X.ep_setEp]; exact hi₆⟩
  unfold FCond.RegOld at hro
  simp only [X.st_setSt, FCond.LOk, FCond.SOk, hn]
  omega

end Zig.ThreadCondCode
