import ZigLean.Sep.Std.IoCond

/-!
# `Io.Condition`'s cancelable wait (`CondCancelImpl`), once for every program

`Io.Condition.wait` of Zig 0.17.1 is `waitTimeout(…, .none)`: `waitUncancelable`'s code
(`IoCondCode`), but its futex wait is the cancelable one, and when that returns an error the waiter
calls `deregister`, locks the mutex and returns the error. `IoCondCancelCode Tgt O cw` is that code
over the futex operations `O` and the cancelable futex wait `cw` of its `Io`, in the form of
`IoCondCode`: normal forms, a program's functions with their unfolding equations over them, and the
exits the proof takes. With no timeout the code reads no clock, so the structure has no part for
one; the wait with a timeout is `IoCondTimedCode` (`IoCondTimed.lean`), with the same `deregister`
(`IoCondDeregCode`) and the same pass of the outer loop (`IoCondDeregCode.outerOf_wp`).

`IoCondCancelCode.implOf` adds the cancelable wait to a condition (`CondImpl`) of the same mutex
value: the rule `CondCancelImpl.wait_cancelable_wp_resource`, for every protocol that has the
condition next to its mutex. `deregister` (`dereg_wp`) is the canceled waiter's step of the
condition's primitive (`FCond.wp_leaveAs`), then, when it owes a wake, a signaller's epoch write and
wake (`FCond.wp_bump`, `FCond.wp_wakeEp`).

0.16.0's cancelable wait has other code (`IoCondLateCancelCode`): it looks for a signal first and
then drops the registration without `deregister`, so a canceled waiter can lose a signal, and the
contract is false for it over an `Io` that cancels (register C14). It holds over a futex
implementation for which no request is ever pending (`IoCondLateCancelCode.implOf`, whose
hypothesis is `∀ t m, ¬ F.Pending t m`): the futex wait then returns no `error.Canceled`.

The two codes share the pass up to the futex wait's result (`pollOf`, `IoCondLoop.poll_wp`) and the
way from the outer loop to `wait`'s return (`IoCondLoop.waitOf_wp`).
-/

namespace Zig

open Conc Proto FAssn

namespace IoCondCancelCode

variable {Tgt ι S : Type} [Packed S 32] (O : IoFutexOps Tgt ι)

/-- `deregister` after its `cmpxchg`, which returned `x`, in normal form: on failure a repeat with
the value read; on success, if a signal is pending and not every waiter has one, the epoch
increment and its futex wake. -/
def dafterOf {σ E : Type} (wa si : S → BitVec 16) (prev : σ → S) (setPrev : σ → S → σ) (rep ret : E)
    (p : Ptr) (io : ι) (x : Option S) : CM Tgt σ E := do
  if x.isSome = true then do
    let x ← optPayload x
    modify fun s => setPrev s x
    pure rep
  else do
    let x ← get
    if gt false (si (prev x)) (0 : BitVec 16) = true then do
      let x ← get
      let x_1 ← get
      if lt false (si (prev x)) (wa (prev x_1)) = true then do
        let i47 ← callMC (ptrProject p fun x => x.add 4)
        let _ ← atomicRmwC RmwOp.add false AtomicOrder.release 4 i47 (1 : BitVec 32)
        let i52 ← callMC (ptrProject p fun x => x.add 4)
        O.wakeC io i52 (1 : BitVec 32)
        pure ret
      else pure ret
    else pure ret

/-- `deregister`'s loop body, in normal form: the loop-entry tick, the `cmpxchg` that takes the
waiter back and keeps at most one signal for each waiter left, then `dafterOf`. -/
def dbodyOf {σ E : Type} (wa si : S → BitVec 16) (mk : BitVec 16 → BitVec 16 → S)
    (prev : σ → S) (setPrev : σ → S → σ) (rep ret : E) (p : Ptr) (io : ι) : CM Tgt σ E := do
  callMC tick
  let x ← get
  let x_1 ← get
  let x_2 ← sub false (wa (prev x_1)) (1 : BitVec 16)
  let x_3 ← get
  let x_4 ← get
  let x_5 ← sub false (wa (prev x_4)) (1 : BitVec 16)
  let y ← cmpxchgWeakAsC AtomicOrder.relaxed AtomicOrder.relaxed 4 p (prev x_3)
    (mk x_5 (Zig.min false (si (prev x)) x_2))
  dafterOf O wa si prev setPrev rep ret p io y

/-- `deregister` in normal form: the relaxed load of the state, then the loop. -/
def deregOf {σ E : Type} [Inhabited σ] (setPrev : σ → S → σ) (body : Ptr → ι → CM Tgt σ E)
    (again : E → Bool) (fin : E → ConcM Tgt Unit) (p : Ptr) (io : ι) : ConcM Tgt Unit := do
  let e ← StateT.run' (do
      let v ← atomicLoadAsC S AtomicOrder.relaxed 4 p
      modify fun s => setPrev s v
      loop (body p io) again) default
  fin e

/-- The start of a cancelable wait's outer loop body, in normal form: the loop-entry tick, the
futex wait `cw` on the epoch that the waiter saved, the epoch's load. `rest` is the code after it,
with the futex wait's result. -/
def pollOf {σ E : Type} (cw : ι → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit))
    (ep : σ → BitVec 32) (setEp : σ → BitVec 32 → σ) (rest : Except ErrName Unit → CM Tgt σ E)
    (p : Ptr) (io : ι) : CM Tgt σ E := do
  callMC tick
  let x ← callMC (ptrProject p fun x => x.add 4)
  let x_1 ← get
  let r ← callC (cw io x (ep x_1))
  let x ← callMC (ptrProject p fun x => x.add 4)
  let x ← atomicLoadC (n := 32) AtomicOrder.acquire 4 x
  modify fun s => setEp s x
  rest r

/-- The outer loop body of 0.16.0's cancelable wait, in normal form: the state's load and the inner
loop run whatever the futex wait returned, and the generated match `k` looks at its result then. -/
def lateOf {σ E : Type} (cw : ι → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit))
    (ep : σ → BitVec 32) (setEp : σ → BitVec 32 → σ) (setPrev : σ → S → σ)
    (inner : Ptr → ι → Ptr → CM Tgt σ E) (again : E → Bool)
    (k : Except ErrName Unit → E → CM Tgt σ E) (p : Ptr) (io : ι) (q : Ptr) : CM Tgt σ E :=
  pollOf cw ep setEp (fun r => do
    let x ← atomicLoadAsC S AtomicOrder.relaxed 4 p
    modify fun s => setPrev s x
    let y ← loop (inner p io q) again
    k r y) p io

/-- The cancelable wait's outer loop body, in normal form: as `IoCondCode.outerOf`, with the
cancelable futex wait `cw`. Its error ends the loop after `deregister` and `lock` (`cdone`). -/
def outerOf {σ E : Type} (cw : ι → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit))
    (ep : σ → BitVec 32) (setEp : σ → BitVec 32 → σ) (setPrev : σ → S → σ)
    (dereg lock : Ptr → ι → ConcM Tgt Unit) (inner : Ptr → ι → Ptr → CM Tgt σ E)
    (again : E → Bool) (k : E → CM Tgt σ E) (cdone : ErrName → E) (p : Ptr) (io : ι) (q : Ptr) :
    CM Tgt σ E := do
  callMC tick
  let x ← callMC (ptrProject p fun x => x.add 4)
  let x_1 ← get
  let r ← callC (cw io x (ep x_1))
  let x ← callMC (ptrProject p fun x => x.add 4)
  let x ← atomicLoadC (n := 32) AtomicOrder.acquire 4 x
  modify fun s => setEp s x
  if isNonErr r = true then do
    let x ← atomicLoadAsC S AtomicOrder.relaxed 4 p
    modify fun s => setPrev s x
    let y ← loop (inner p io q) again
    k y
  else do
    let _ ← callRC (unwrapErr r)
    let e ← callRC (unwrapErr r)
    callC (dereg p io)
    callC (lock q io)
    pure (cdone e)

end IoCondCancelCode

namespace IoCondLoop

open IoCondCode

variable {Tgt ι : Type} {B : IoCondBase Tgt ι} (X : IoCondLoop B) {F : IoFutexImpl Tgt}

section
variable {γ : Type} {L : FLock γ} {C : FCond γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-- A request of `t` was pending while it was registered. -/
def Asked (F : IoFutexImpl Tgt) (P : Proto Tgt γ) (C : FCond γ) (t : ThreadId) : Prop :=
  ∃ G₀ m₀, P.inv G₀ m₀ ∧ (C.ph (G₀ t)).isReg = true ∧ F.Pending t m₀

/-- A new part of a registered waiter. -/
theorem gR_setPart (hC : L.Fits (C.prim L) P U ok) {g : γ} {i jr : Nat} {sn : Bool}
    {e : BitVec 32} (r r' : Res) :
    L.setPart (gR L C (L.setPart g r) i jr sn e) r' = gR L C (L.setPart g r') i jr sn e := by
  have h : ∀ g p r, C.set (L.setPart g r) p = L.setPart (C.set g p) r := hC.set_part
  rw [gR, gR, ← h, ← L.setPart_set, L.setPart_setPart, L.setPart_set]

/-- **The start of a pass of the outer loop** (`pollOf`), over a futex wait `cw` that is `w` in every
memory of the protocol and meets the contract (`hFc`), on a caller whose part is `rF` and a piece
with the futex wait's resource `R`: the code after it runs back at the epoch that it loaded, still
registered, with some such piece, after a wake-up or with `error.Canceled`. -/
theorem poll_wp {expires : Prop} {w : Io → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)}
    {R : FAssn} (hFc : F.CancelWaitAt expires w R)
    {cw : ι → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)}
    (hC' : C.Fits L P U ok) (hcost : P.cost = none) (t : ThreadId) (g : γ) {rR rF : Res} (hR : R rR)
    (hdis : FHeap.Disjoint rR.heap rF.heap) (hplain : rF.Plain) (jr : Nat) (D : Nat) (io : ι)
    (hOc : ∀ ⦃G m⦄, P.inv G m → ∀ p e n, cw io p e n m = w ⟨⟩ p e n m)
    (hlive : ¬ expires → ∀ G₁ m₁, (∃ i jr e, C.ph (G₁ t) = .reg i jr false e) →
      L.ph (G₁ t) = .away → P.inv G₁ m₁ → FCond.sOf (C.lastS m₁) = 0 →
      (∀ v, (C.ph (G₁ v)).sig = false) → P.Live t G₁ m₁)
    (hrdy : ∀ G₁ m₁ r, R r → FHeap.Disjoint r.heap rF.heap → (C.ph (G₁ t)).isReg = true →
      L.part (G₁ t) = rsum r rF → m₁.current = t → P.inv G₁ m₁ → F.Ready t (rsum r rF) m₁)
    {rest : Except ErrName Unit → CM Tgt X.σ X.E}
    (s : X.σ) (G : ThreadId → γ) (m : Mem) (d : Nat)
    {Post : X.E × X.σ → (ThreadId → γ) → Mem → Nat → Prop}
    (hrest : ∀ rR r v i G' m' d', R rR → FHeap.Disjoint rR.heap rF.heap → d' < d → m'.current = t →
      (r = .ok () ∨ r = .error "Canceled" ∧ Asked F P C t) →
      P.inv (upd G' t (gR L C (L.setPart g (rsum rR rF)) i jr true v)) m' →
      P.WP t ((rest r).run (X.setEp s v)) Post G' m' d')
    (h : X.outerInv P L C t (L.setPart g (rsum rR rF)) jr D s G m d) :
    P.WP t ((IoCondCancelCode.pollOf cw X.ep X.setEp rest C.S.ptr io).run s) Post G m d := by
  obtain ⟨-, hc, i, hi⟩ := h
  have hC := hC'.toFits
  have hpt : ∀ r i sn e, L.part (gR L C (L.setPart g r) i jr sn e) = r := fun r i sn e => by
    simp only [gR, hC.lpart, L.part_set, L.part_setPart]
  rw [IoCondCancelCode.pollOf, StateT.run_bind]
  -- the loop's tick, paid from the unmetered fragment
  refine WP.bind ?_
  show P.WP t (ConcM.liftMem Zig.tick >>= fun a => pure (a, s)) _ _ _ _
  refine WP.bind (WP.mono (fun a G₀ m₀ d₀ ⟨hd₀, hc, hi⟩ => WP.pure' ?_)
    (WP.depth (Q := fun _ G₀ m₀ _ => m₀.current = t ∧ P.inv (upd G₀ t _) m₀)
    (hC.wp_tick_unmetered hi hc (by rw [gR_lph hC]; decide)
    (by rw [hpt]; exact (hplain.rsum_right _).unmetered) fun m₀ hc hi => ⟨hc, hi⟩)))
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine WP.bind (WP.callMC_ptrProject (hC.projE hi) ?_)
  dsimp only
  rw [FCond.ptr_ep]
  refine WP.bind (WP.callC (FCond.wp_waitCancelEp hFc hC' (fun _ _ h n => hOc h _ _ n) gR_ph
    (gR_lph hC) hc hR hdis (hpt _ _ _ _) (fun _ _ _ => F.waitPre_plain t _ (hplain.rsum_right _))
    (fun r G₁ m₁ hr hd hg₁ => by
      rw [gR_setPart hC] at hg₁
      exact hrdy G₁ m₁ r hr hd (by rw [hg₁, gR_ph]; rfl) (by rw [hg₁, hpt])) hi hlive
    fun k₁ hk₁ r rR G₁ m₁ hR hdis hc₁ hi₁ hr => ?_))
  rw [gR_setPart hC, FCond.afterWait, gR_set] at hi₁
  dsimp only
  refine WP.bind (WP.callMC_ptrProject (hC.projE hi₁) ?_)
  dsimp only
  rw [FCond.ptr_ep]
  refine WP.bind (FCond.wp_loadEp hC gR_ph hi₁
    fun k₂ hk₂ G₂ m₂ v i' hc₂ hi₂ => ?_)
  rw [gR_set] at hi₂
  simp only [StateT.run_modify, pure_bind]
  exact hrest rR r v i' G₂ m₂ k₂ hR hdis (by omega) hc₂ hr hi₂

/-- **A wait from its outer loop to its return**, by the mutex's holder, out of the condition's code,
for a caller with a Plain part: the core (`coreOf`) with the outer loop's body `outer` (`hbody`),
whose exits at the loop's end are in `Val`, and `wait`, which calls the core and checks its result.
The mutex is held again, with a result in `Good`. -/
theorem waitOf_wp (hC : C.Fits L P U ok) (hcost : P.cost = none) (hLc : L.c = B.M.c)
    (t : ThreadId) (g : γ) (hgx : C.ph g = .out) (hgh : L.ph g = .holds) (hok : ok g)
    (hplain : (L.part g).Plain) (io : ι) (hgv : P.Gives (B.M.env io))
    (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hroom : ∀ T, (∀ u, T ≤ u → C.ph (upd G t g u) = .out) → C.nreg (upd G t g) T < 65535)
    (hent : ∀ rX, U (upd G t g) rX m → C.Inv L (upd G t (C.set g .en)) m →
      U (upd G t (C.set g .en)) rX m)
    {R : Type} {outer : Ptr → ι → Ptr → CM Tgt X.σ X.E} {core wait : Ptr → ι → Ptr → ConcM Tgt R}
    {Val : X.E → Prop} {Good : R → Prop}
    (hcore : ∃ fin : X.E → ConcM Tgt R,
      (∀ p io q, core p io q =
        coreOf B.wa X.setEp B.dassert B.M.unlock outer X.oagain fin p io q) ∧
      ∀ x, Val x → ∃ r, Good r ∧ fin x = pure r)
    (hwait : ∃ (σw Ew : Type) (_ : Inhabited σw) (k : R → CM Tgt σw Ew) (fin : Ew → ConcM Tgt R),
      (∀ p io q, wait p io q = (do
        let e ← StateT.run' (do let r ← callC (core p io q); k r) default
        fin e)) ∧
      ∀ r, Good r → ∃ w, k r = pure w ∧ fin w = pure r)
    (hbody : ∀ jr s G' m' d', X.outerInv P L C t g jr d s G' m' d' →
      P.WP t ((outer C.S.ptr io L.ptr).run s) (fun r G₁ m₁ d₁ =>
        if X.oagain r.1 then X.outerInv P L C t g jr d r.2 G₁ m₁ d₁ ∧ d₁ < d'
        else d₁ < d ∧ Val r.1 ∧ m₁.current = t ∧ ∃ rL, P.inv (upd G₁ t (L.set g .holds rL)) m₁)
        G' m' d')
    (hi : P.inv (upd G t g) m) :
    P.WP t (wait C.S.ptr io L.ptr) (fun r G' m' d' => d' < d ∧ m'.current = t ∧ Good r ∧
      ∃ rL, P.inv (upd G' t (L.set g .holds rL)) m') G m d := by
  obtain ⟨fin, hcore, hfin⟩ := hcore
  obtain ⟨σw, Ew, _, k, finw, hw, hk⟩ := hwait
  rw [hw]
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind]
  refine WP.bind (WP.callC ?_)
  rw [hcore]
  refine X.coreOf_wp hC hcost hLc t g hgx hgh hok (B.M.unlock_unmetered_pre _ _ hplain.unmetered) io
    hgv G m d hroom hent (fun _ _ _ _ _ h => h)
    (Post := fun r G₁ m₁ d₁ => d₁ < d ∧ Val r.1 ∧ m₁.current = t ∧
      ∃ rL, P.inv (upd G₁ t (L.set g .holds rL)) m₁)
    (fun jr s G' m' d' h => WP.mono (fun r _ _ _ h' => ?_) (hbody jr s G' m' d' h)) ?_ hi
  · split at h' <;> rename_i hx
    · rw [ite_eq_left hx]; exact ⟨h'.1, .inl h'.2⟩
    · rw [ite_eq_right hx]; exact h'
  rintro ⟨x, s'⟩ G₄ m₄ d₄ ⟨hd₄, hx, hc₄, hi₄⟩
  obtain ⟨r, hr, hf⟩ := hfin x hx
  obtain ⟨w, hkr, hfw⟩ := hk r hr
  dsimp only
  rw [hf]
  refine WP.pure' ?_
  rw [hkr, StateT.run_pure]
  refine WP.pure' ?_
  dsimp only
  rw [hfw]
  exact WP.pure' ⟨hd₄, hc₄, hr, hi₄⟩

end

end IoCondLoop

namespace IoCondBase

variable {Tgt ι : Type} (B : IoCondBase Tgt ι)

/-- **A condition with a cancelable wait** (`CondCancelImpl`): the condition `D` whose mutex value and
wait's caller parts are this code's, with `wait`, for every translation of the wait's code. The
obligation `hw` is the contract's rule at these caller parts: from the mutex's holder, out of the
condition's code and with a Plain part, the wait leads to the mutex held again, with a signal taken or
with `error.Canceled`. -/
def cancelImpl (F : IoFutexImpl Tgt) (D : CondImpl Tgt ι) (hc : D.c = B.M.c)
    (hpre : D.wait_pre = plainPart) (hpost : D.wait_post = keepPart)
    (Ev : ι → FAssn) (hEv : ∀ io, Persistent (Ev io))
    (wait : Ptr → ι → Ptr → ConcM Tgt (Except ErrName Unit))
    (hw : ∀ (γ : Type) (L : FLock γ) (C : FCond γ) (P : Proto Tgt γ)
      (U : (ThreadId → γ) → Res → Mem → Prop) (ok : γ → Prop), C.Fits L P U ok →
      P.cost = none → L.c = B.M.c →
      ∀ (t : ThreadId) (g : γ), C.ph g = .out → L.ph g = .holds → ok g → C.cx g →
      (C.sx g ∨ ∀ G₁ rX m₁, U G₁ rX m₁ → (C.ph (G₁ t)).isReg = true →
        FCond.wOf (C.lastS m₁) ≤ 1) →
      ∀ (io : ι), P.Gives (Ev io) → ∀ (G : ThreadId → γ) (m : Mem) (d : Nat),
      (∀ T, (∀ u, T ≤ u → C.ph (upd G t g u) = .out) → C.nreg (upd G t g) T < 65535) →
      (∀ rX, U (upd G t g) rX m → C.Inv L (upd G t (C.set g .en)) m →
        U (upd G t (C.set g .en)) rX m) →
      (∀ G₁ m₁, (∃ i jr e, C.ph (G₁ t) = .reg i jr false e) → L.ph (G₁ t) = .away →
        P.inv G₁ m₁ → FCond.sOf (C.lastS m₁) = 0 → (∀ v, (C.ph (G₁ v)).sig = false) →
        P.Live t G₁ m₁) →
      (∀ G₁ m₁, (C.ph (G₁ t)).isReg = true → L.part (G₁ t) = L.part g → m₁.current = t →
        P.inv G₁ m₁ → F.Ready t (L.part g) m₁) →
      (L.part g).Plain → P.inv (upd G t g) m →
      P.WP t (wait C.S.ptr io L.ptr) (fun r G' m' d' => d' < d ∧ m'.current = t ∧
        (r = .ok () ∨ r = .error "Canceled" ∧ IoCondLoop.Asked F P C t) ∧
        ∃ rL, P.inv (upd G' t (L.set g .holds rL)) m') G m d) :
    CondCancelImpl Tgt ι where
  toCondImpl := D
  waitCancelable := wait
  cancelEnv := Ev
  cancelEnv_persistent := hEv
  Pending := F.Pending
  Ready := F.Ready
  wait_cancelable_wp_resource hC hcost _ _ hp hq hLc t g hgx hgh hok hcx hsx io hgv G m d hroom hent
      hlive hrdy hu hi _ := by
    subst hp hq
    rw [hpre] at hu
    rw [hpost]
    refine WP.mono ?_ (hw _ _ _ _ _ _ hC hcost (hLc.trans hc) t g hgx hgh hok hcx hsx io hgv G m d
      hroom hent hlive hrdy hu hi)
    rintro _ G' m' d' ⟨hd, hcur, hr, rL, hi'⟩
    exact ⟨hd, hcur, hr, _, rL, rfl, by simpa only [FLock.setPart_self] using hi'⟩

end IoCondBase

/-- `Io.Condition.deregister` in a program's generated code, over the futex operations `O` of its
`Io` (module doc), next to a wait's locals and inner loop: what a wait that can end without a signal
adds to `waitUncancelable`'s code, for a cancelation (`IoCondCancelCode`) and for a timeout
(`IoCondTimedCode`). -/
structure IoCondDeregCode (Tgt : Type) {ι : Type} (O : IoFutexOps Tgt ι) extends IoCondBase Tgt ι,
    IoCondLoop toIoCondBase where
  /-- `deregister`'s locals (`prev_state`) and exits: the return, the loop's repeat. -/
  σd : Type
  [inhd : Inhabited σd]
  Ed : Type
  dprev : σd → S
  dsetPrev : σd → S → σd
  dprev_set : ∀ s v, dprev (dsetPrev s v) = v := by intros; rfl
  dret : Ed
  drep : Ed
  dagain : Ed → Bool
  dagain_rep : dagain drep = true := by rfl
  dagain_ret : dagain dret = false := by rfl
  /-- `deregister`'s loop body. -/
  dbody : Ptr → ι → CM Tgt σd Ed
  dbody_eq : ∀ p io,
    dbody p io = IoCondCancelCode.dbodyOf O wa si pack dprev dsetPrev drep dret p io
  /-- `deregister`. -/
  dereg : Ptr → ι → ConcM Tgt Unit
  dereg_eq : ∃ fin : Ed → ConcM Tgt Unit,
    (∀ p io, dereg p io = IoCondCancelCode.deregOf dsetPrev dbody dagain fin p io) ∧
    fin dret = pure ()
  /-- The outer loop's exit with an error, after `deregister`. -/
  cdone : ErrName → E
  oagain_cdone : ∀ e, oagain (cdone e) = false := by intros; rfl

namespace IoCondDeregCode

open IoCondCode IoCondLoop IoCondCancelCode

attribute [instance] IoCondDeregCode.inhd

/-- The canceled waiter's new state: `(w, s) → (w - 1, min s (w - 1))`, for a state that counts it
(`FCond.LOk`). -/
theorem s_leave {Tgt ι : Type} (B : IoCondBase Tgt ι) {b : BitVec 32} (hb : FCond.LOk b) :
    FCond.LeaveOk (Packed.toBits (Packed.ofBits b : B.S))
      (Packed.toBits (B.pack (B.wa (Packed.ofBits b) - 1)
        (Zig.min false (B.si (Packed.ofBits b)) (B.wa (Packed.ofBits b) - 1)))) := by
  obtain ⟨-, hw⟩ := hb
  have h1 : (B.wa (Packed.ofBits b) - 1).toNat = b.toNat % 65536 - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, B.s_w]; simp; omega), B.s_w]; rfl
  have h2 : (Zig.min false (B.si (Packed.ofBits b)) (B.wa (Packed.ofBits b) - 1)).toNat =
      Min.min (b.toNat / 65536) (b.toNat % 65536 - 1) := by
    unfold Zig.min
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.ule, h1, B.s_s, decide_eq_true_eq]
    split
    · rw [B.s_s]; omega
    · rw [h1]; omega
  unfold FCond.LeaveOk
  rw [B.s_bits, B.s_mk, h1, h2]
  have := b.isLt
  omega

/-- `prev_state.waiters - 1` of a state that counts the waiter does not overflow. -/
theorem s_subL {Tgt ι : Type} (B : IoCondBase Tgt ι) {b : BitVec 32} (hb : FCond.LOk b) :
    (sub false (B.wa (Packed.ofBits b)) (1 : BitVec 16)).run =
      some (.ok (B.wa (Packed.ofBits b) - 1)) := by
  have := hb.2
  rw [Auto.sub_ok (by rw [B.s_w]; simp; omega)]; rfl

/-- `prev_state.signals < prev_state.waiters`. -/
theorem s_lt {Tgt ι : Type} (B : IoCondBase Tgt ι) (b : BitVec 32) :
    lt false (B.si (Packed.ofBits b)) (B.wa (Packed.ofBits b)) =
      decide (b.toNat / 65536 < b.toNat % 65536) := by
  simp only [lt, Bool.false_eq_true, ↓reduceIte, BitVec.ult, B.s_s, B.s_w]

variable {Tgt ι : Type} {O : IoFutexOps Tgt ι} {F : IoFutexImpl Tgt}
  (X : IoCondDeregCode Tgt O)

section
variable {γ : Type} {L : FLock γ} {C : FCond γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-- `deregister`'s loop invariant: `t` still registered, at `g'`, and the state value `b` that it
read last counts it. -/
def dInv (P : Proto Tgt γ) (t : ThreadId) (g' : γ) (D : Nat) (s : X.σd) (G : ThreadId → γ)
    (m : Mem) (d : Nat) : Prop :=
  d < D ∧ m.current = t ∧ ∃ b : BitVec 32, X.dprev s = Packed.ofBits b ∧ FCond.LOk b ∧
    P.inv (upd G t g') m

/-- `deregister`'s loop ends with `t` out of the condition's code. -/
def dPost (P : Proto Tgt γ) (C : FCond γ) (t : ThreadId) (g' : γ) (D : Nat) (r : X.Ed × X.σd)
    (G : ThreadId → γ) (m : Mem) (d : Nat) : Prop :=
  r.1 = X.dret ∧ d < D ∧ m.current = t ∧ P.inv (upd G t (C.set g' .out)) m

/-- What `deregister`'s loop body leaves (`WP.loop`). -/
def dNext (P : Proto Tgt γ) (C : FCond γ) (t : ThreadId) (g' : γ) (D d : Nat) (r : X.Ed × X.σd)
    (G : ThreadId → γ) (m : Mem) (d' : Nat) : Prop :=
  if X.dagain r.1 then X.dInv P t g' D r.2 G m d' ∧ (d' < d ∨ d' = d ∧ 0 < 0)
  else X.dPost P C t g' D r G m d'

theorem dNext_ret {t : ThreadId} {g' : γ} {D d d' : Nat} {s : X.σd} {G : ThreadId → γ} {m : Mem}
    (hd : d' < D) (hc : m.current = t) (hi : P.inv (upd G t (C.set g' .out)) m) :
    X.dNext P C t g' D d (X.dret, s) G m d' := by
  unfold dNext
  rw [X.dagain_ret]
  exact ⟨rfl, hd, hc, hi⟩

/-- `deregister` after a successful `cmpxchg` that owes no wake. -/
theorem dafter_out {t : ThreadId} {g' : γ} {D d k : Nat} {b : BitVec 32} {s : X.σd}
    {G : ThreadId → γ} {m : Mem} {p : Ptr} {io : ι} (hps : X.dprev s = Packed.ofBits b)
    (ho : ¬ FCond.Owes b) (hd : k < D) (hc : m.current = t)
    (hi : P.inv (upd G t (C.set g' .out)) m) :
    P.WP t ((dafterOf O X.wa X.si X.dprev X.dsetPrev X.drep X.dret p io none).run s)
      (X.dNext P C t g' D d) G m k := by
  have hend := X.dNext_ret (C := C) (s := s) (d := d) hd hc hi
  unfold dafterOf
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
    pure_bind, hps, X.s_sig]
  by_cases hs : b.toNat / 65536 = 0
  · simp only [hs, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      StateT.run_pure]
    exact WP.pure' hend
  · have hlt : ¬ b.toNat / 65536 < b.toNat % 65536 := fun h => ho ⟨by omega, h⟩
    simp only [hs, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, StateT.run_bind,
      StateT.run_get, pure_bind, hps, s_lt, hlt, decide_false, Bool.false_eq_true, StateT.run_pure]
    exact WP.pure' hend

/-- `deregister` after a successful `cmpxchg` that owes a wake: the epoch's increment and the wake
of one waiter. -/
theorem dafter_owed (hC : L.Fits (C.prim L) P U ok) (hcost : P.cost = none) {t : ThreadId}
    {g' : γ} {D d k q : Nat} {sh : Array Word.Entry} {b : BitVec 32} {s : X.σd}
    {G : ThreadId → γ} {m : Mem} {io : ι}
    (hO : ∀ ⦃G m⦄, P.inv G m → O.AgreesAt F io m) (hps : X.dprev s = Packed.ofBits b)
    (ho : FCond.Owes b) (hgo : L.ph g' = .out) (hu : 0 < (L.part g').gh.ac.frag .unmetered)
    (hd : k < D) (hi : P.inv (upd G t (C.set g' (.inc q 1 sh))) m) :
    P.WP t ((dafterOf O X.wa X.si X.dprev X.dsetPrev X.drep X.dret C.S.ptr io none).run s)
      (X.dNext P C t g' D d) G m k := by
  obtain ⟨h0, hlt⟩ := ho
  unfold dafterOf
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
    StateT.run_get, pure_bind, hps, X.s_sig, s_lt, hlt, show b.toNat / 65536 ≠ 0 by omega,
    ne_eq, not_false_eq_true, decide_true]
  refine WP.bind (WP.callMC_ptrProject (hC.projE hi) ?_)
  dsimp only
  rw [FCond.ptr_ep]
  refine WP.bind (FCond.wp_bump hC (C.ph_set _ _) hi fun k₂ hk₂ G₂ m₂ o hc₂ hi₂ => ?_)
  rw [C.set_set] at hi₂
  dsimp only
  refine WP.bind (WP.callMC_ptrProject (hC.projE hi₂) ?_)
  dsimp only
  rw [FCond.ptr_ep]
  refine WP.bind (FCond.wp_wakeEp hO hC (c := 1) (by decide) (by decide) (by decide)
    (by rw [hC.lph, hgo]; decide) (by rw [hC.lpart]; exact F.wakePre_unmetered _ _ hu)
    (C.ph_set _ _) hc₂ hi₂
    fun d₃ hd₃ G₃ m₃ hc₃ _ hi₃ => ?_)
  rw [C.set_set] at hi₃
  rw [StateT.run_pure]
  exact WP.pure' (X.dNext_ret (by omega) hc₃ hi₃)

/-- `deregister` after a failed `cmpxchg`, which read `b'`. -/
theorem dafter_fail {t : ThreadId} {g' : γ} {D d k : Nat} {b' : BitVec 32} {s : X.σd}
    {G : ThreadId → γ} {m : Mem} {p : Ptr} {io : ι} (hb : FCond.LOk b') (hk : k < d) (hd : k < D)
    (hc : m.current = t) (hi : P.inv (upd G t g') m) :
    P.WP t ((dafterOf O X.wa X.si X.dprev X.dsetPrev X.drep X.dret p io
      (some (Packed.ofBits b'))).run s) (X.dNext P C t g' D d) G m k := by
  unfold dafterOf
  simp only [Option.isSome_some, ↓reduceIte, StateT.run_bind]
  refine WP.bind (WP.callRC_ok (x := optPayload (some (Packed.ofBits b'))) rfl ?_)
  simp only [StateT.run_modify, StateT.run_pure, pure_bind]
  refine WP.pure' ?_
  unfold dNext
  rw [X.dagain_rep]
  exact ⟨⟨hd, hc, b', X.dprev_set _ _, hb, hi⟩, .inl hk⟩

/-- One pass of `deregister`'s loop. -/
theorem dereg_body (hC : L.Fits (C.prim L) P U ok) (hcost : P.cost = none) (t : ThreadId)
    {g' : γ} {i jr : Nat} {e : BitVec 32} (hg : C.ph g' = .reg i jr true e)
    (hgo : L.ph g' = .out) (hplain : (L.part g').Plain) (hcx : C.cx g')
    (hsx : C.sx g' ∨ ∀ G₁ rX m₁, U G₁ rX m₁ → (C.ph (G₁ t)).isReg = true →
      FCond.wOf (C.lastS m₁) ≤ 1)
    (D : Nat) (io : ι) (hO : ∀ ⦃G m⦄, P.inv G m → O.AgreesAt F io m) (s : X.σd)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (h : X.dInv P t g' D s G m d) :
    P.WP t ((X.dbody C.S.ptr io).run s) (X.dNext P C t g' D d) G m d := by
  obtain ⟨hD, hc, b, hps, hb, hi⟩ := h
  rw [X.dbody_eq, dbodyOf, StateT.run_bind]
  -- the loop's tick, paid from the unmetered fragment
  refine WP.bind ?_
  show P.WP t (ConcM.liftMem Zig.tick >>= fun a => pure (a, s)) _ _ _ _
  refine WP.bind (hC.wp_tick_unmetered hi hc (by rw [hgo]; decide) hplain.unmetered
    fun m₀ hc hi => WP.pure' ?_)
  -- the reads of the locals one at a time: the kernel check of one `simp` over the body runs out of
  -- memory
  iterate 2 rw [StateT.run_bind, StateT.run_get, pure_bind]; dsimp only
  rw [StateT.run_bind, hps]
  refine WP.bind (WP.callRC_ok (s_subL X.toIoCondBase hb) ?_)
  dsimp only
  iterate 2 rw [StateT.run_bind, StateT.run_get, pure_bind]; dsimp only
  rw [StateT.run_bind, hps]
  refine WP.bind (WP.callRC_ok (s_subL X.toIoCondBase hb) ?_)
  dsimp only
  rw [StateT.run_bind]
  refine WP.bind (FCond.wp_leaveAs hC X.s_dec hcx hsx hgo (s_leave X.toIoCondBase hb) hg hi
    fun k hk G₁ m₁ hc₁ => ⟨fun ho hi₁ => ?_, fun ho q sh hi₁ => ?_, fun b' r hd hb' hi₁ => ?_⟩)
  · rw [X.s_bits] at ho
    exact X.dafter_out hps ho (by omega) hc₁ hi₁
  · rw [X.s_bits] at ho
    exact X.dafter_owed hC hcost hO hps ho hgo hplain.unmetered (by omega) hi₁
  · obtain rfl := X.s_eq hd
    exact X.dafter_fail hb' (by omega) (by omega) hc₁ hi₁

/-- **`Io.Condition.deregister`** by a waiter back from its futex wait, out of the lock's code: it is
out of the condition's code. -/
theorem dereg_wp (hC : L.Fits (C.prim L) P U ok) (hcost : P.cost = none) (t : ThreadId)
    {g' : γ} {i jr : Nat} {e : BitVec 32} (hg : C.ph g' = .reg i jr true e)
    (hgo : L.ph g' = .out) (hplain : (L.part g').Plain) (hcx : C.cx g')
    (hsx : C.sx g' ∨ ∀ G₁ rX m₁, U G₁ rX m₁ → (C.ph (G₁ t)).isReg = true →
      FCond.wOf (C.lastS m₁) ≤ 1)
    (io : ι) (hO : ∀ ⦃G m⦄, P.inv G m → O.AgreesAt F io m)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g') m) :
    P.WP t (X.dereg C.S.ptr io) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      P.inv (upd G' t (C.set g' .out)) m') G m d := by
  obtain ⟨fin, hd, hfin⟩ := X.dereg_eq
  rw [hd, deregOf]
  refine WP.bind ?_
  rw [StateT.run'_eq]
  refine WP.map ?_
  simp only [StateT.run_bind]
  refine WP.bind (FCond.wp_loadLAs hC X.s_dec hg hi fun k hk G₁ m₁ b r hc₁ hr hb hi₁ => ?_)
  obtain rfl := X.s_eq hr
  simp only [StateT.run_modify, pure_bind]
  refine WP.mono ?_ (WP.loop _ _ (X.dInv P t g' d) (fun _ => 0) (X.dPost P C t g' d)
    (X.dereg_body hC hcost t hg hgo hplain hcx hsx d io hO) _ G₁ m₁ k
    ⟨by omega, hc₁, b, X.dprev_set _ _, hb, hi₁⟩)
  rintro ⟨x, s'⟩ G₂ m₂ d₂ ⟨rfl, hd₂, hc₂, hi₂⟩
  show P.WP t (fin X.dret) _ G₂ m₂ d₂
  rw [hfin]
  exact WP.pure' ⟨hd₂, hc₂, hi₂⟩

/-- **A registered waiter leaves without a signal** (`deregister`, then `lock`), out of the lock's
code: it holds the mutex again, out of the condition's code. A signal that it may have been woken
for goes on to another waiter (`dereg_wp`). -/
theorem leave_wp (hC : L.Fits (C.prim L) P U ok) (hcost : P.cost = none)
    (hLc : L.c = X.M.c) (t : ThreadId) (g : γ) (hgx : C.ph g = .out) (hok : ok g)
    (hcx : C.cx g) (hsx : C.sx g ∨ ∀ G₁ rX m₁, U G₁ rX m₁ → (C.ph (G₁ t)).isReg = true →
      FCond.wOf (C.lastS m₁) ≤ 1)
    (hplain : (L.part g).Plain) {i jr : Nat} {e : BitVec 32} (io : ι) (hgv : P.Gives (X.M.env io))
    (hO : ∀ ⦃G m⦄, P.inv G m → O.AgreesAt F io m) (r : X.E) (s : X.σ)
    (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t (gR L C g i jr true e)) m) :
    P.WP t ((do
        callC (X.dereg C.S.ptr io)
        callC (X.M.lock L.ptr io)
        pure r : CM Tgt X.σ X.E).run s) (fun r' G' m' d' => d' < d ∧ r' = (r, s) ∧
      m'.current = t ∧ ∃ rL, P.inv (upd G' t (L.set g .holds rL)) m') G m d := by
  simp only [StateT.run_bind]
  have hrole : C.cx (gR L C g i jr true e) ↔ C.cx g :=
    (C.cx_set _ _).trans (hC.role_l false g .out rnil)
  have hrole' : C.sx (gR L C g i jr true e) ↔ C.sx g :=
    (C.sx_set _ _).trans (hC.role_l true g .out rnil)
  refine WP.bind (WP.callC (WP.mono ?_ (X.dereg_wp hC hcost t gR_ph (gR_lph hC)
    (by simpa only [gR, hC.lpart, L.part_set] using hplain) (hrole.mpr hcx)
    (hsx.imp_left hrole'.mpr) io hO G m d hi)))
  rintro _ G₃ m₃ d₃ ⟨hd₃, hc₃, hi₃⟩
  rw [gR_out hC hgx] at hi₃
  refine WP.bind (WP.callC (WP.mono ?_ (X.M.lock_wp hC hcost rfl hLc t _
    (L.ph_set _ _ _) ((hC.ok_set _ _ _).mpr hok) trivial
    (by simpa only [L.part_set] using hplain) io hgv G₃ m₃ d₃ hi₃)))
  rintro _ G₄ m₄ d₄ ⟨hd₄, hc₄, rL, hi₄⟩
  rw [L.set_set] at hi₄
  rw [StateT.run_pure]
  exact WP.pure' ⟨by omega, rfl, hc₄, rL, hi₄⟩

/-- **One pass of the outer loop** of a wait that can end without a signal (`outerOf`), over a futex
wait `cw` that is `w` in every memory of the protocol and meets the contract (`hFc`), on a caller
whose part is `rF` and a piece with the futex wait's resource `R`. `Post` holds in three cases, each
with some such piece: the generated match `k` goes on, still registered, after a wake-up that left no
signal (`hstop`); the waiter took a signal and holds the mutex (`hdone`); it was canceled and holds
the mutex (`hcanc`). -/
theorem outerOf_wp {expires : Prop} {w : Io → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)}
    {R : FAssn} (hFc : F.CancelWaitAt expires w R)
    {cw : ι → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)}
    (hC' : C.Fits L P U ok) (hcost : P.cost = none)
    (hLc : L.c = X.M.c) (t : ThreadId) (g : γ) (hgx : C.ph g = .out) (hok : ok g)
    (hcx : C.cx g) (hsx : C.sx g ∨ ∀ G₁ rX m₁, U G₁ rX m₁ → (C.ph (G₁ t)).isReg = true →
      FCond.wOf (C.lastS m₁) ≤ 1) {rR rF : Res} (hR : R rR)
    (hdis : FHeap.Disjoint rR.heap rF.heap)
    (hplain : rF.Plain) (jr : Nat) (D : Nat) (io : ι) (hgv : P.Gives (X.M.env io))
    (hO : ∀ ⦃G m⦄, P.inv G m → O.AgreesAt F io m)
    (hOc : ∀ ⦃G m⦄, P.inv G m → ∀ p e n, cw io p e n m = w ⟨⟩ p e n m)
    (hlive : ¬ expires → ∀ G₁ m₁, (∃ i jr e, C.ph (G₁ t) = .reg i jr false e) →
      L.ph (G₁ t) = .away → P.inv G₁ m₁ → FCond.sOf (C.lastS m₁) = 0 →
      (∀ v, (C.ph (G₁ v)).sig = false) → P.Live t G₁ m₁)
    (hrdy : ∀ G₁ m₁ r, R r → FHeap.Disjoint r.heap rF.heap → (C.ph (G₁ t)).isReg = true →
      L.part (G₁ t) = rsum r rF → m₁.current = t → P.inv G₁ m₁ → F.Ready t (rsum r rF) m₁)
    {k : X.E → CM Tgt X.σ X.E} (hkdone : k X.done = pure X.done)
    (s : X.σ) (G : ThreadId → γ) (m : Mem) (d : Nat)
    {Post : X.E × X.σ → (ThreadId → γ) → Mem → Nat → Prop}
    (hstop : ∀ r s' G' m' d', R r → FHeap.Disjoint r.heap rF.heap → d' < d →
      X.outerInv P L C t (L.setPart g (rsum r rF)) jr D s' G' m' d' →
      P.WP t ((k X.istop).run s') Post G' m' d')
    (hdone : ∀ r s' G' m' d', R r → FHeap.Disjoint r.heap rF.heap → d' < d →
      X.outerPost P L (L.setPart g (rsum r rF)) t D (X.done, s') G' m' d' →
      Post (X.done, s') G' m' d')
    (hcanc : ∀ r s' G' m' d', R r → FHeap.Disjoint r.heap rF.heap → d' < d → Asked F P C t →
      m'.current = t → (∃ rL, P.inv (upd G' t (L.set (L.setPart g (rsum r rF)) .holds rL)) m') →
      Post (X.cdone "Canceled", s') G' m' d')
    (h : X.outerInv P L C t (L.setPart g (rsum rR rF)) jr D s G m d) :
    P.WP t ((IoCondCancelCode.outerOf cw X.ep X.setEp X.setPrev X.dereg X.M.lock X.inner X.iagain k X.cdone
      C.S.ptr io L.ptr).run s) Post G m d := by
  have hD := h.1
  have hC := hC'.toFits
  -- the side conditions do not read the part
  have hgx : ∀ r, C.ph (L.setPart g r) = .out := fun r => (hC.ph_part g r).trans hgx
  have hok : ∀ r, ok (L.setPart g r) := fun r => (hC.ok_setPart g r).mpr hok
  have hcx : ∀ r, C.cx (L.setPart g r) := fun r => (hC.role_part false g r).mpr hcx
  have hsx : ∀ r, C.sx (L.setPart g r) ∨ ∀ G₁ rX m₁, U G₁ rX m₁ →
      (C.ph (G₁ t)).isReg = true → FCond.wOf (C.lastS m₁) ≤ 1 :=
    fun r => hsx.imp_left (hC.role_part true g r).mpr
  have hpl : ∀ r, (L.part (L.setPart g (rsum r rF))).Plain := fun r => by
    rw [L.part_setPart]; exact hplain.rsum_right _
  refine X.poll_wp hFc hC' hcost t g hR hdis hplain jr D io hOc hlive hrdy s G m d
    (fun rR r v i' G₂ m₂ k₂ hR hdis hk₂ hc₂ hr hi₂ => ?_) h
  rcases hr with rfl | ⟨rfl, hask⟩
  · -- a wake-up, a timeout or a spurious return
    exact X.take_wpK hC hcost hLc t _ (hgx _) (hok _) (hpl _) io hgv hkdone
      (X.ep_setEp _ _) (show k₂ ≤ D by omega)
      (fun s' G' m' d' hd h => hstop rR s' G' m' d' hR hdis (by omega) h)
      (fun s' G' m' d' hd h => hdone rR s' G' m' d' hR hdis (by omega) h) hi₂
  · -- canceled: `deregister`, then `lock`
    rw [show isNonErr (.error "Canceled" : Except ErrName Unit) = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
    refine WP.bind (WP.callRC_ok (x := unwrapErr (.error "Canceled" : Except ErrName Unit)) rfl ?_)
    refine WP.bind (WP.callRC_ok (x := unwrapErr (.error "Canceled" : Except ErrName Unit)) rfl ?_)
    have := X.leave_wp hC hcost hLc t _ (hgx _) (hok _) (hcx _) (hsx _) (hpl _) io hgv hO (X.cdone "Canceled")
      (X.setEp s v) G₂ m₂ k₂ hi₂
    simp only [StateT.run_bind] at this
    refine WP.mono ?_ this
    rintro _ G₃ m₃ d₃ ⟨hd₃, rfl, hc₃, hi₃⟩
    exact hcanc rR _ _ _ _ hR hdis (by omega) hask hc₃ hi₃

end

end IoCondDeregCode

/-- The cancelable wait of `Io.Condition` in a program's generated code, over the futex operations
`O` and the cancelable futex wait `cw` of its `Io` (module doc). The locals and the inner loop are
`waitTimeout`'s. -/
structure IoCondCancelCode (Tgt : Type) {ι : Type} (O : IoFutexOps Tgt ι)
    (cw : ι → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)) extends
    IoCondDeregCode Tgt O where
  /-- The outer loop's body. -/
  outer : Ptr → ι → Ptr → CM Tgt σ E
  outer_eq : ∃ k : E → CM Tgt σ E,
    (∀ p io q, outer p io q = IoCondCancelCode.outerOf cw ep setEp setPrev dereg M.lock inner
      iagain k cdone p io q) ∧
    k istop = pure orep ∧ k done = pure done
  /-- `waitTimeout(…, .none)`. -/
  core : Ptr → ι → Ptr → ConcM Tgt (Except ErrName Unit)
  core_eq : ∃ fin : E → ConcM Tgt (Except ErrName Unit),
    (∀ p io q, core p io q = IoCondCode.coreOf wa setEp dassert M.unlock outer oagain fin p io q) ∧
    fin done = pure (.ok ()) ∧ ∀ e, fin (cdone e) = pure (.error e)
  /-- `wait`: the core, whose error is `error.Canceled` (`error.Timeout` is unreachable). -/
  wait : Ptr → ι → Ptr → ConcM Tgt (Except ErrName Unit)
  wait_eq : ∃ (σw Ew : Type) (_ : Inhabited σw) (k : Except ErrName Unit → CM Tgt σw Ew)
      (fin : Ew → ConcM Tgt (Except ErrName Unit)),
    (∀ p io q, wait p io q = (do
      let e ← StateT.run' (do let r ← callC (core p io q); k r) default
      fin e)) ∧
    ∀ r, r = .ok () ∨ r = .error "Canceled" → ∃ w, k r = pure w ∧ fin w = pure r

namespace IoCondCancelCode

open IoCondCode IoCondLoop IoCondDeregCode

variable {Tgt ι : Type} {O : IoFutexOps Tgt ι}
  {cw : ι → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)} {F : IoFutexImpl Tgt}
  (X : IoCondCancelCode Tgt O cw)

section
variable {γ : Type} {L : FLock γ} {C : FCond γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-- One pass of the cancelable wait's outer loop: a wake-up that left no signal repeats it. -/
theorem outer_body (hFc : F.CancelWord) (hC' : C.Fits L P U ok) (hcost : P.cost = none)
    (hLc : L.c = X.M.c) (t : ThreadId) (g : γ) (hgx : C.ph g = .out) (hok : ok g)
    (hcx : C.cx g) (hsx : C.sx g ∨ ∀ G₁ rX m₁, U G₁ rX m₁ → (C.ph (G₁ t)).isReg = true →
      FCond.wOf (C.lastS m₁) ≤ 1)
    (hplain : (L.part g).Plain) (jr : Nat) (D : Nat) (io : ι) (hgv : P.Gives (X.M.env io))
    (hO : ∀ ⦃G m⦄, P.inv G m → O.AgreesAt F io m)
    (hOc : ∀ ⦃G m⦄, P.inv G m → ∀ p e n, cw io p e n m = F.waitCancelable ⟨⟩ p e n m)
    (hlive : ∀ G₁ m₁, (∃ i jr e, C.ph (G₁ t) = .reg i jr false e) → L.ph (G₁ t) = .away →
      P.inv G₁ m₁ → FCond.sOf (C.lastS m₁) = 0 → (∀ v, (C.ph (G₁ v)).sig = false) →
      P.Live t G₁ m₁)
    (hrdy : ∀ G₁ m₁, (C.ph (G₁ t)).isReg = true → L.part (G₁ t) = L.part g → m₁.current = t →
      P.inv G₁ m₁ → F.Ready t (L.part g) m₁)
    (s : X.σ) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (h : X.outerInv P L C t g jr D s G m d) :
    P.WP t ((X.outer C.S.ptr io L.ptr).run s) (fun r G' m' d' =>
      if X.oagain r.1 then X.outerInv P L C t g jr D r.2 G' m' d' ∧ d' < d
      else d' < D ∧ (r.1 = X.done ∨ r.1 = X.cdone "Canceled" ∧ Asked F P C t) ∧ m'.current = t ∧
        ∃ rL, P.inv (upd G' t (L.set g .holds rL)) m') G m d := by
  obtain ⟨k, houter, hkstop, hkdone⟩ := X.outer_eq
  have hD := h.1
  rw [houter]
  -- the wait uses no piece of the part
  have hg : ∀ r, FAssn.emp r → L.setPart g (rsum r (L.part g)) = g := fun r hr => by
    rw [emp_eq_rnil hr, rnil_rsum, L.setPart_self]
  refine X.outerOf_wp hFc hC' hcost hLc t g hgx hok hcx hsx (rR := rnil) ⟨rfl, rfl, rfl⟩
    (FHeap.disjoint_empty _).symm hplain jr D io hgv hO hOc (fun _ => hlive)
    (fun G₁ m₁ r hr _ => by rw [emp_eq_rnil hr, rnil_rsum]; exact hrdy G₁ m₁) hkdone s G m d
    (fun r s' G' m' d' hr _ hd hinv => ?_) (fun r s' G' m' d' hr _ hd hpost => ?_)
    (fun r s' G' m' d' hr _ hd hask hc hi => ?_) (by rw [hg _ ⟨rfl, rfl, rfl⟩]; exact h)
  all_goals rw [hg r hr] at *
  · rw [hkstop, StateT.run_pure]
    refine WP.pure' ?_
    simp only [X.oagain_rep, ↓reduceIte]
    exact ⟨hinv, hd⟩
  · simp only [X.oagain_done, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hpost.1, .inl trivial, hpost.2.2⟩
  · simp only [X.oagain_cdone, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by omega, .inr ⟨trivial, hask⟩, hc, hi⟩

end

/-- **`Io.Condition` of 0.17.1 with its cancelable wait** (`IoCondBase.cancelImpl`). The environment `Ev`
makes the futex operations and the cancelable wait an implementation's in every memory that knows
`Ev io` (`hO`, `hOc`) and gives the mutex's (`hM`); that implementation has a cancelable wait at a word
next to a lock (`CancelWord`). -/
def implOf (F : IoFutexImpl Tgt) (hFc : F.CancelWord) (D : CondImpl Tgt ι) (hc : D.c = X.M.c)
    (hpre : D.wait_pre = plainPart) (hpost : D.wait_post = keepPart)
    (Ev : ι → FAssn) (hEv : ∀ io, Persistent (Ev io))
    (hO : ∀ io m, m.Knows (Ev io) → O.AgreesAt F io m)
    (hOc : ∀ io (m : Mem), m.Knows (Ev io) →
      ∀ p e n, cw io p e n m = F.waitCancelable ⟨⟩ p e n m)
    (hM : ∀ io (m : Mem), m.Knows (Ev io) → m.Knows (X.M.env io)) : CondCancelImpl Tgt ι :=
  X.cancelImpl F D hc hpre hpost Ev hEv X.wait fun γ L C P U ok hC hcost hLc t g hgx hgh hok hcx hsx io
      hgv G m d hroom hent hlive hrdy hpl hi => by
    obtain ⟨fin, hcore, hfd, hfc⟩ := X.core_eq
    obtain ⟨σw, Ew, hin, k, finw, hw, hk⟩ := X.wait_eq
    have hgM : P.Gives (X.M.env io) := fun _ _ h => hM io _ (hgv h)
    exact X.waitOf_wp hC hcost hLc t g hgx hgh hok hpl io hgM G m d hroom hent
      (Val := fun x => x = X.done ∨ x = X.cdone "Canceled" ∧ Asked F P C t)
      ⟨fin, hcore, by
        rintro x (rfl | ⟨rfl, hask⟩)
        · exact ⟨_, .inl rfl, hfd⟩
        · exact ⟨_, .inr ⟨rfl, hask⟩, hfc _⟩⟩
      ⟨σw, Ew, hin, k, finw, hw, fun r hr => hk r (hr.imp_right And.left)⟩
      (fun jr => X.outer_body hFc hC hcost hLc t g hgx hok hcx hsx hpl jr d io hgM
        (fun _ _ h => hO io _ (hgv h)) (fun _ _ h => hOc io _ (hgv h)) hlive hrdy) hi

end IoCondCancelCode

/-- 0.16.0's cancelable wait of `Io.Condition` (`waitInner(…, false)`) in a program's generated code,
over the cancelable futex wait `cw` of its `Io` (module doc). The equations say what the code does
after a futex wait that returned `ok`. After `error.Canceled` it does something else, which no
field describes. -/
structure IoCondLateCancelCode (Tgt : Type) {ι : Type}
    (cw : ι → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)) extends IoCondBase Tgt ι,
    IoCondLoop toIoCondBase where
  /-- The outer loop's body. -/
  outer : Ptr → ι → Ptr → CM Tgt σ E
  outer_eq : ∀ p io q, ∃ k : Except ErrName Unit → E → CM Tgt σ E,
    outer p io q = IoCondCancelCode.lateOf cw ep setEp setPrev inner iagain k p io q ∧
    k (.ok ()) istop = pure orep ∧ k (.ok ()) done = pure done
  /-- `waitInner(…, false)`. -/
  core : Ptr → ι → Ptr → ConcM Tgt (Except ErrName Unit)
  core_eq : ∃ fin : E → ConcM Tgt (Except ErrName Unit),
    (∀ p io q, core p io q = IoCondCode.coreOf wa setEp dassert M.unlock outer oagain fin p io q) ∧
    fin done = pure (.ok ())
  /-- `wait`: the core with a check of its result. -/
  wait : Ptr → ι → Ptr → ConcM Tgt (Except ErrName Unit)
  wait_eq : ∃ (σw Ew : Type) (_ : Inhabited σw) (k : Except ErrName Unit → CM Tgt σw Ew)
      (fin : Ew → ConcM Tgt (Except ErrName Unit)),
    (∀ p io q, wait p io q = (do
      let e ← StateT.run' (do let r ← callC (core p io q); k r) default
      fin e)) ∧
    ∃ w, k (.ok ()) = pure w ∧ fin w = pure (.ok ())

namespace IoCondLateCancelCode

open IoCondCode IoCondLoop

variable {Tgt ι : Type} {cw : ι → Ptr → BitVec 32 → ConcM Tgt (Except ErrName Unit)}
  {F : IoFutexImpl Tgt} (X : IoCondLateCancelCode Tgt cw)

/-- **0.16.0's `Io.Condition` with its cancelable wait** (`IoCondBase.cancelImpl`), over a futex
implementation for which no request is ever pending (`hnp`): its futex wait returns no
`error.Canceled`. `Ev` is as for `IoCondCancelCode.implOf`. -/
def implOf (F : IoFutexImpl Tgt) (hFc : F.CancelWord) (hnp : ∀ t m, ¬ F.Pending t m)
    (D : CondImpl Tgt ι) (hc : D.c = X.M.c)
    (hpre : D.wait_pre = plainPart) (hpost : D.wait_post = keepPart)
    (Ev : ι → FAssn) (hEv : ∀ io, Persistent (Ev io))
    (hOc : ∀ io (m : Mem), m.Knows (Ev io) →
      ∀ p e n, cw io p e n m = F.waitCancelable ⟨⟩ p e n m)
    (hM : ∀ io (m : Mem), m.Knows (Ev io) → m.Knows (X.M.env io)) : CondCancelImpl Tgt ι :=
  X.cancelImpl F D hc hpre hpost Ev hEv X.wait fun γ L C P U ok hC hcost hLc t g hgx hgh hok _ _ io hgv
      G m d hroom hent hlive hrdy hpl hi => by
    obtain ⟨fin, hcore, hfd⟩ := X.core_eq
    obtain ⟨σw, Ew, hin, kw, finw, hw, hk⟩ := X.wait_eq
    obtain ⟨k, houter, hkstop, hkdone⟩ := X.outer_eq C.S.ptr io L.ptr
    have hgM : P.Gives (X.M.env io) := fun _ _ h => hM io _ (hgv h)
    refine WP.mono (fun r G' m' d' ⟨hd, hc, hr, hi⟩ => ⟨hd, hc, .inl hr, hi⟩)
      (X.waitOf_wp hC hcost hLc t g hgx hgh hok hpl io hgM G m d hroom hent
        (Val := fun x => x = X.done) (Good := fun r => r = .ok ())
        ⟨fin, hcore, by rintro x rfl; exact ⟨_, rfl, hfd⟩⟩
        ⟨σw, Ew, hin, kw, finw, hw, by rintro r rfl; exact hk⟩ (fun jr s G m d' h => ?_) hi)
    have hD := h.1
    rw [houter, IoCondCancelCode.lateOf]
    -- the wait uses no piece of the part
    have hg : ∀ r, FAssn.emp r → L.setPart g (rsum r (L.part g)) = g := fun r hr => by
      rw [emp_eq_rnil hr, rnil_rsum, L.setPart_self]
    refine X.poll_wp hFc hC hcost t g (rR := rnil) ⟨rfl, rfl, rfl⟩ (FHeap.disjoint_empty _).symm hpl jr
      d io (fun _ _ h => hOc io _ (hgv h)) (fun _ => hlive)
      (fun G₁ m₁ r hr _ => by rw [emp_eq_rnil hr, rnil_rsum]; exact hrdy G₁ m₁) s G m d'
      (fun rR r v i G₂ m₂ k₂ hR _ hk₂ hc₂ hr hi₂ => ?_) (by rw [hg _ ⟨rfl, rfl, rfl⟩]; exact h)
    rw [hg _ hR] at hi₂
    obtain rfl | ⟨-, _, m₀, -, -, hp⟩ := hr
    · refine X.take_wpK hC.toFits hcost hLc t g hgx hok hpl io hgM hkdone (X.ep_setEp _ _)
        (show k₂ ≤ d by omega) (fun s' G' m' k' hk' hinv => ?_) (fun s' G' m' k' _ hpost => ?_) hi₂
      · rw [hkstop, StateT.run_pure]
        refine WP.pure' ?_
        simp only [X.oagain_rep, ↓reduceIte]
        exact ⟨hinv, by omega⟩
      · simp only [X.oagain_done, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hpost.1, trivial, hpost.2.2⟩
    · exact absurd hp (hnp t m₀)

end IoCondLateCancelCode

end Zig
