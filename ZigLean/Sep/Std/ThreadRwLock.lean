import ZigLean.Sep.Std.IoRwLock
import ZigLean.Sep.Std.ThreadMutex

/-!
# `Thread.RwLock.tryLockShared`, once for every program

The `Thread.RwLock` of 0.14.1 and 0.15.2 without libc (`DefaultRwLock`) is `Io.RwLock`'s code
(`IoRwLockCode`) over `Thread.Mutex` and `Thread.Semaphore`, so it is a `RwLockImpl` by
`IoRwLockCode.impl`. This file adds its `tryLockShared`: `ThreadRwLockTryCode` is the code structure
with that function, and `ThreadRwLockTryCode.tryLockShared_wp` its rule, for every protocol that has
the lock (`FRw.Fits`). The admission is `lockShared`'s, with a strong compare-exchange once, and the
outer mutex only if it is free: both slow paths end in `IoRwLockCode.slowAdd_wp`. So the code is an
instance of the contract with that function, `RwLockTryImpl` (`ThreadRwLockTryCode.impl`).

`DefaultRwLock.tryLock` has no rule and can have none (`ZigLean/Sep/Sync/RwLock.lean`, module doc).
-/

namespace Zig

open FAssn Conc Proto

namespace ThreadRwLockTryCode

variable {Tgt σ E : Type} [Inhabited σ]

/-- `tryLockShared`'s second try in normal form: the outer mutex's `tryLock`; with it the reader
goes in as on the slow path, without it the exit is `no` (`kN` the generated match on this block's
exit). -/
def trySlowOf (M : MutexImpl Tgt) (tryLock : Ptr → ConcM Tgt Bool) (kN : E → CM Tgt σ E)
    (yes no : E) (p : Ptr) (io : Io) : CM Tgt σ E := do
  let y ← (do
    let pm ← callMC (ptrProject p (·.add 32))
    let b ← callC (tryLock pm)
    if b then IoRwLockCode.slowAddOf M yes p io else pure no)
  kN y

/-- `tryLockShared` in normal form: the load; with no writer in the state, the checked add of a
reader (`addR`, as in `bodyOf`) and the strong CAS (`kC` the generated match on its exit); `kS` the
match that makes the second try. -/
def tryLockSharedOf (addR : BitVec 64 → Result (BitVec 64)) (kC : E → CM Tgt σ E)
    (kS : Ptr → Io → E → CM Tgt σ E) (yes fail slow : E) (fin : E → ConcM Tgt Bool) (p : Ptr)
    (io : Io) : ConcM Tgt Bool := do
  let e ← StateT.run' ((do
      let v ← atomicLoadC (n := 64) .seqCst 8 p
      let x ← (if (v &&& (4294967295 : BitVec 64) == (0 : BitVec 64)) then (do
          let z ← (do
            let n ← addR v
            let r ← cmpxchgC .seqCst .seqCst 8 p v n
            if r.isSome then (do
              let _ ← Zig.optPayload r
              pure fail)
            else pure yes)
          kC z)
        else pure slow)
      kS p io x) : CM Tgt σ E) default
  fin e

end ThreadRwLockTryCode

/-- `Thread.RwLock`'s code with `tryLockShared`: `IoRwLockCode` over `Thread.Mutex`, whose `tryLock` it
calls. -/
structure ThreadRwLockTryCode (Tgt : Type) extends IoRwLockCode Tgt where
  /-- The outer mutex's code, and the program's `Thread.Mutex.tryLock`, which is `FutexImpl`'s
  (`wrapV_eq`). -/
  MC : ThreadMutexCode Tgt
  MC_eq : MC.impl = M
  mutexTry : Ptr → ConcM Tgt Bool
  mutexTry_eq : ∀ p, mutexTry p = MC.tryLock p
  /-- `tryLockShared`'s locals and exits: the returns, the CAS's failure, the end of the first try,
  the refusal of the outer mutex. -/
  σT : Type
  [inhT : Inhabited σT]
  ET : Type
  tret : Bool → ET
  tfail : ET
  tslow : ET
  tno : ET
  tryLockShared : Ptr → Io → ConcM Tgt Bool
  tryLockShared_eq : ∃ (kC kN : ET → CM Tgt σT ET) (kS : Ptr → Io → ET → CM Tgt σT ET)
      (fin : ET → ConcM Tgt Bool),
    (∀ p io, tryLockShared p io = ThreadRwLockTryCode.tryLockSharedOf
      (Zig.add false · (4294967296 : BitVec 64)) kC kS (tret true) tfail tslow fin p io) ∧
    kC tfail = pure tslow ∧ kC (tret true) = pure (tret true) ∧
    (∀ p io, kS p io tslow = ThreadRwLockTryCode.trySlowOf M mutexTry kN (tret true) tno p io) ∧
    (∀ p io, kS p io (tret true) = pure (tret true)) ∧
    kN (tret true) = pure (tret true) ∧ kN tno = pure (tret false) ∧ ∀ v, fin (tret v) = pure v

namespace ThreadRwLockTryCode

open IoRwLockCode

attribute [instance] ThreadRwLockTryCode.inhT

variable (C : ThreadRwLockTryCode Tgt) {γ X Y : Type} {M L : FLock γ} {Cn : FCond γ}
  {S : FSem γ Y L Cn} {W : FRw γ X Y M L Cn S} {P : Proto Tgt γ}
  {UM US : (ThreadId → γ) → Res → Mem → Prop} {okM okS : γ → Prop}

/-- **`tryLockShared`** of a thread out of the lock (`g`), for every protocol with the component
(`FRw.Fits`) and with `lockShared`'s room: `true` and the thread is a reader, as after `lockShared`
(`RwLockImpl.lockShared_wp`); or `false` and it is at `g`. It never blocks, and nothing says that it
succeeds on a free lock. The walk: the load; with no writer in the value read, the checked add and
the strong CAS (`FRw.wp_casStrongR`); else, or when the CAS fails, the outer mutex's `tryLock`
(`ThreadMutexCode.tryLock_wp`), and with it the reader goes in as on `lockShared`'s slow path
(`IoRwLockCode.slowAdd_wp`). -/
theorem tryLockShared_wp (hW : W.Fits P UM US okM okS) (hcost : P.cost = none) (hMc : M.c = C.M.c)
    {p : Ptr} (hp : p = W.p) (t : ThreadId) (g : γ) (hg : W.Out g)
    (hokM : okM g) (hu : 0 < (M.part g).gh.ac.frag .unmetered)
    (hroom : ∀ G m, P.inv G m → W.ph (G t) = .out → W.nrd G m + 1 < RwState.countBound)
    (io : Io) (hgv : P.Gives (C.env io)) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hi : P.inv (upd G t g) m) :
    P.WP t (C.tryLockShared p io) (fun r G' m' d' => d' < d ∧ m'.current = t ∧
      ((r = true ∧ ∃ (q : Frac) (H : FHeap), 0 < q.val ∧
          W.R (W.xs (upd G' t g)) ⟨H, Know.none, Ghost.unit⟩ ∧
          P.inv (upd G' t (W.set (M.setPart g (rsum (M.part g) (shareRes H q))) (.rd q H))) m') ∨
       (r = false ∧ P.inv (upd G' t g) m')))
      G m d := by
  have hg' := hg
  obtain ⟨hwo, hmo, hmh, hlo, hlh, hco, hso⟩ := hg'
  have hsc := FRw.splace_out hco hso
  obtain rfl : p = W.st.ptr := hp.trans W.ptr_st.symm
  obtain ⟨kC, kN, kS, fin, htry, hkCf, hkCr, hkS, hkSr, hkNr, hkNn, hfin⟩ := C.tryLockShared_eq
  -- the second try, from any state with `t` where it was
  have hslow : ∀ (s : C.σT) G₁ m₁ k₁, k₁ < d → P.inv (upd G₁ t g) m₁ →
      P.WP t ((trySlowOf C.M C.mutexTry kN (C.tret true) C.tno W.st.ptr io).run s) (fun r G' m' d' =>
        ∃ v, fin r.1 = pure v ∧ d' < d ∧ m'.current = t ∧
        ((v = true ∧ ∃ (q : Frac) (H : FHeap), 0 < q.val ∧
            W.R (W.xs (upd G' t g)) ⟨H, Know.none, Ghost.unit⟩ ∧
            P.inv (upd G' t
              (W.set (M.setPart g (rsum (M.part g) (shareRes H q))) (.rd q H))) m') ∨
         (v = false ∧ P.inv (upd G' t g) m'))) G₁ m₁ k₁ := by
    intro s G₁ m₁ k₁ hk₁ hi₁
    simp only [trySlowOf, StateT.run_bind, bind_assoc]
    refine WP.bind (WP.callMC_ptrProject (hW.projW hi₁ (by decide) (by decide)) ?_)
    rw [C.mutexTry_eq]
    refine WP.bind (WP.callC (WP.mono (fun b G₂ m₂ k₂ h₂ => ?_)
      (C.MC.tryLock_wp (.inr rfl) hW.m hcost (hMc.trans (congrArg MutexImpl.c C.MC_eq).symm)
        (by rw [W.ptr_m, ← W.ptr_st]) t (L.set g .away rnil)
        (by rw [W.pair.ph_ba, hmo]) (hW.okM_away hokM ⟨.inl hwo, hsc⟩)
        (Or.inl (by show W.ph (L.set g .away rnil) = .out; rw [W.ph_l, hwo]))
        G₁ m₁ k₁ (hW.lAway hlo (.inl hmo) hi₁))))
    obtain ⟨hk₂, hc₂, ⟨rfl, rL, hi₂⟩ | ⟨rfl, hi₂⟩⟩ := h₂
    · rw [ite_eq_left (rfl : true = true)]
      refine WP.bind (WP.mono ?_ (C.slowAdd_wp hW hcost hMc _ _ t g hg hokM hu hroom io hgv
        G₂ m₂ k₂ hi₂))
      rintro ⟨_, _⟩ G₃ m₃ k₃ ⟨rfl, hk₃, hc₃, hsh⟩
      simp only [hkNr, StateT.run_pure]
      exact WP.pure' ⟨true, hfin _, by omega, hc₃, .inl ⟨rfl, hsh⟩⟩
    · rw [ite_eq_right Bool.false_ne_true, StateT.run_pure]
      refine WP.bind (WP.pure' ?_)
      simp only [hkNn, StateT.run_pure]
      replace hi₂ := hW.lBack hlo hlh (.inl rfl) hi₂
      rw [show M.set g .out rnil = g by rw [← hmo, ← hmh, M.set_self]] at hi₂
      exact WP.pure' ⟨false, hfin _, by omega, hc₂, .inr ⟨rfl, hi₂⟩⟩
  -- the checked add, abstracted as in `IoRwLockCode.body_wp`
  have haddR : ∀ r w a, r < RwState.countBound → w < RwState.countBound →
      (Zig.add false · (4294967296 : BitVec 64)) (RwState.encode r w a) =
        pure (RwState.encode (r + 1) w a) := fun r w a hr hw =>
    RwState.Family.checked_add_reader_stale (by decide) hr hw a true
  rw [htry]
  generalize (Zig.add false · (4294967296 : BitVec 64)) = addR at haddR ⊢
  rw [tryLockSharedOf]
  refine wp_frameV ?_
  rw [StateT.run_bind]
  refine WP.bind (FRw.wp_loadW hW (.inl hmo) hsc hi
    fun k₁ hk₁ G₁ m₁ b hc₁ ⟨rr, ww, aa, hrr, hww, hst⟩ hi₁ => ?_)
  rw [StateT.run_bind]
  refine WP.bind ?_
  by_cases hgd : (b &&& (4294967295 : BitVec 64) == (0 : BitVec 64)) = true
  · rw [ite_eq_left hgd, StateT.run_bind]
    refine WP.bind ?_
    rw [StateT.run_bind, CNorm.run_liftR, ← CNorm.run_callRC]
    refine WP.bind (WP.callRC_ok (v := RwState.encode (rr + 1) ww aa)
      (by rw [hst, haddR rr ww aa hrr hww]; rfl) ?_)
    rw [StateT.run_bind]
    refine WP.bind (FRw.wp_casStrongR hW hwo (.inl hmo) hsc hroom (beq_iff_eq.mp hgd)
      (by rw [hst]; exact (RwState.Family.add_reader 31 1 rr ww aa).symm) hi₁
      (fun k hk G₂ m₂ hc₂ q H hq hR hi₂ => ?_) (fun k hk G₂ m₂ b hc₂ hb hi₂ => ?_))
    · -- success: the reader is in
      rw [CNorm.run_ite,
        ite_eq_right (show ¬(none : Option (BitVec 64)).isSome = true from Bool.false_ne_true),
        StateT.run_pure]
      refine WP.pure' ?_
      rw [hkCr, StateT.run_pure]
      refine WP.pure' ?_
      rw [hkSr, StateT.run_pure]
      exact WP.pure' ⟨true, hfin _, by omega, hc₂, .inl ⟨rfl, q, H, hq,
        IoRwLockCode.share_R hW hi₂, hi₂⟩⟩
    · -- failure: the second try
      rw [CNorm.run_ite, ite_eq_left (show (some b).isSome = true from rfl), StateT.run_bind,
        CNorm.run_liftR, ← CNorm.run_callRC]
      refine WP.bind (WP.callRC_ok (v := b) (by rfl) ?_)
      rw [StateT.run_pure]
      refine WP.pure' ?_
      rw [hkCf, StateT.run_pure]
      refine WP.pure' ?_
      rw [hkS]
      exact hslow _ G₂ m₂ k (by omega) hi₂
  · -- a writer: the second try
    rw [ite_eq_right hgd, StateT.run_pure]
    refine WP.pure' ?_
    rw [hkS]
    exact hslow _ G₁ m₁ k₁ (by omega) hi₁

/-- **`Thread.RwLock` with its `tryLockShared`** (`RwLockTryImpl`), in every program whose code it
is. -/
def impl : RwLockTryImpl Tgt where
  toRwLockImpl := C.toIoRwLockCode.impl
  tryLockShared := C.tryLockShared
  tryLockShared_wp hW hcost hMc _ := fun hp t g hg hokM _ =>
    C.tryLockShared_wp hW hcost hMc hp t g hg hokM

end ThreadRwLockTryCode

end Zig
