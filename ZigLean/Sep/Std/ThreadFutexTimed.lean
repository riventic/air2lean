import ZigLean.Sep.Std.ThreadFutex
import ZigLean.Sep.Os.OsFutexTimed
import ZigLean.Sep.Sync.LockSteps

/-!
# `Thread.Futex.timedWait` on Linux and macOS, once for every program

`Thread.Futex.timedWait(p, e, ns)` (Zig 0.14.1 and 0.15.2) returns `error.Timeout`, or nothing:
- `ns = 0`: a seq_cst load of the word, `error.Timeout` if it reads `e`;
- else the OS's wait with the timeout: `LinuxImpl.wait` (`futex_4arg` with a `timespec` on the stack)
  or `DarwinImpl.wait` (`__ulock_wait2`). It returns `error.Timeout` for `ETIMEDOUT`, and nothing for a
  wake, a word that changed and an interrupt (macOS: also `EFAULT`).

`LinuxTimedCode` and `DarwinTimedCode` are that code in a program's generated code, as `LinuxWaitCode`
and `DarwinWaitCode` (`ZigLean/Sep/Std/ThreadFutex.lean`), which they extend. `FutexTimedCode.timedWait_wp`
reduces a call to two steps of the caller's primitive: its timed OS wait (`hwait`, premise OSF-01;
`FLock.Fits.wp_wordOsWaitTimed`), any result allowed, and its load of the word (`hload`).

**What `error.Timeout` says.** Nothing about the clock and nothing about the word: the OS may end a timed
wait at any time (OSF-01), and a word that reads `e` may have changed when the call returns. So the rule
gives both results at the same place of the primitive (`g₂`).
-/

namespace Zig

open Conc Proto FAssn

namespace LinuxWaitCode

variable {Tgt Er : Type}

/-- `LinuxImpl.wait(p, e, ns)` as the contract states it: `implOf` with the `timespec`'s two stores and
the errno `TIMEDOUT`, at which std's `switch` returns `error.Timeout`. The other errnos go to `rest`: a
valid `timespec` and a live word give none of them. -/
def timedOf [BEq Er] (errno : BitVec 64 → Result Er) (success intr again timedOut : Er)
    (dassert : Bool → Result Unit) (rest : Ptr → BitVec 64 → Er → ConcM Tgt (Except ErrName Unit))
    (p : Ptr) (e : BitVec 32) (ns : BitVec 64) : ConcM Tgt (Except ErrName Unit) := do
  let s ← ConcM.liftMem (allocStack 16 8)
  let _ ← ConcM.liftMem (storeBytes s 8 (Array.replicate 16 Byte.undef))
  let q ← ConcM.liftMem (StateT.lift (Zig.divTrunc false ns (1000000000 : BitVec 64)))
  let sec ← ConcM.liftMem (StateT.lift (Zig.intCast false true 64 q))
  let _ ← ConcM.liftMem (store (α := BitVec 64) 8 s sec)
  let s₈ ← ConcM.liftMem (ptrProject s (·.add 8))
  let r ← ConcM.liftMem (StateT.lift (Zig.rem false ns (1000000000 : BitVec 64)))
  let nsec ← ConcM.liftMem (StateT.lift (Zig.intCast false true 64 r))
  let _ ← ConcM.liftMem (store (α := BitVec 64) 8 s₈ nsec)
  let c ← Os.Linux.futex_4arg p (Os.Linux.FUTEX_WAIT ||| Os.Linux.FUTEX_PRIVATE) e (some s)
  let x ← ConcM.liftMem (StateT.lift (errno c))
  if x == success then do ConcM.liftMem (free s); pure (.ok ())
  else if x == intr then do ConcM.liftMem (free s); pure (.ok ())
  else if x == again then do ConcM.liftMem (free s); pure (.ok ())
  else if x == timedOut then do
    let _ ← ConcM.liftMem (StateT.lift (dassert true))
    ConcM.liftMem (free s)
    pure (.error "Timeout")
  else rest s c x

end LinuxWaitCode

namespace DarwinWaitCode

variable {Tgt Er : Type}

/-- `DarwinImpl.wait(p, e, ns)` as the contract states it: `implOf` with the timeout and the errno
`TIMEDOUT`, at which std's `switch` returns `error.Timeout`. -/
def timedOf [BEq Er] (errOf : BitVec 32 → Result Er) (intr fault timedOut : Er)
    (dassert : Bool → Result Unit)
    (rest : BitVec 32 → BitVec 32 → Er → ConcM Tgt (Except ErrName Unit)) (p : Ptr)
    (e : BitVec 32) (ns : BitVec 64) : ConcM Tgt (Except ErrName Unit) := do
  let _ ← ConcM.liftMem (StateT.lift (dassert (ns != 0)))
  let r ← Os.Darwin.__ulock_wait2 Os.Darwin.UL_COMPARE_AND_WAIT_NO_ERRNO (some p)
    (e.setWidth 64) ns 0
  if Zig.ge true r (0 : BitVec 32) then pure (.ok ())
  else do
    let c ← ConcM.liftMem (StateT.lift (Zig.sub true (0 : BitVec 32) r))
    let x ← ConcM.liftMem (StateT.lift (errOf c))
    if x == intr then pure (.ok ())
    else if x == fault then pure (.ok ())
    else if x == timedOut then do
      let _ ← ConcM.liftMem (StateT.lift (dassert true))
      pure (.error "Timeout")
    else rest r c x

end DarwinWaitCode

/-- `Thread.Futex.timedWait` as the contract states it (module doc), over the OS's wait `impl`; `fin` is
the generated match on the function's exit. -/
def LinuxWaitCode.timedWaitOf {Tgt σ E : Type} [Inhabited σ]
    (impl : Ptr → BitVec 32 → Option (BitVec 64) → ConcM Tgt (Except ErrName Unit))
    (ret : Except ErrName Unit → E) (fin : E → ConcM Tgt (Except ErrName Unit)) (p : Ptr)
    (e : BitVec 32) (ns : BitVec 64) : ConcM Tgt (Except ErrName Unit) := do
  let r ← StateT.run' ((do
      if ns == (0 : BitVec 64) then do
        let v ← atomicLoadC (n := 32) AtomicOrder.seqCst 4 p
        if v != e then pure (ret (.ok ())) else pure (ret (.error "Timeout"))
      else do
        let x ← callC (impl p e (some ns))
        pure (ret x)) : CM Tgt σ E) default
  fin r

/-- `Thread.Futex.timedWait`'s Linux code in a program's generated code (module doc). -/
structure LinuxTimedCode (Tgt : Type) extends LinuxWaitCode Tgt where
  /-- `os.linux.E.TIMEDOUT`. -/
  timedOut : Er
  timedOut_beq : (timedOut == timedOut) = true := by decide
  timedOut_success : (timedOut == success) = false := by decide
  timedOut_intr : (timedOut == intr) = false := by decide
  timedOut_again : (timedOut == again) = false := by decide
  errno_timedOut : errno (Os.Linux.waitCode .timedOut) = pure timedOut
  /-- `debug.assert`. -/
  dassert : Bool → Result Unit
  dassert_true : dassert true = pure () := by rfl
  timed_eq : ∃ rest, ∀ p e ns,
    impl p e (some ns) = LinuxWaitCode.timedOf errno success intr again timedOut dassert rest p e ns

/-- `Thread.Futex.timedWait`'s macOS code in a program's generated code (module doc). -/
structure DarwinTimedCode (Tgt : Type) extends DarwinWaitCode Tgt where
  /-- `c.darwin.E.TIMEDOUT`. -/
  timedOut : Er
  timedOut_beq : (timedOut == timedOut) = true := by decide
  timedOut_intr : (timedOut == intr) = false := by decide
  timedOut_fault : (timedOut == fault) = false := by decide
  err_timedOut : errOf 60#32 = pure timedOut
  /-- `debug.assert`. -/
  dassert : Bool → Result Unit
  dassert_true : dassert true = pure () := by rfl
  timed_eq : ∃ rest, ∀ p e ns,
    impl p e (some ns) = DarwinWaitCode.timedOf errOf intr fault timedOut dassert rest p e ns

/-- A cast to a signed integer of the same width keeps a value below its sign bit. -/
theorem intCast_signed_of_lt {n : Nat} {a : BitVec n} {safe : Bool} (hn : 0 < n)
    (h : 2 * a.toNat < 2 ^ n) :
    Zig.intCast false true n a safe = pure a := by
  have hp : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
  have hc : ((2 ^ (n - 1) : Nat) : Int) = 2 ^ (n - 1) := by norm_cast
  have h1 : Zig.intLo true n ≤ Zig.val false a ∧ Zig.val false a ≤ Zig.intHi true n := by
    simp only [Zig.intLo, Zig.intHi, Zig.val, Bool.false_eq_true, ↓reduceIte]
    omega
  unfold Zig.intCast
  rw [ite_eq_left h1]
  simp [Zig.val]

section Wait

variable {Tgt γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {t : ThreadId} {g₁ g₂ : γ} {p : Ptr}
  {e : BitVec 32} {ns : BitVec 64} {r : Res} {G : ThreadId → γ} {m : Mem} {n : Nat}
  {Q : Except ErrName Unit → (ThreadId → γ) → Mem → Nat → Prop}

/-- **`LinuxImpl.wait(p, e, ns)`** by thread `t`, whose part `r` admits the `timespec` block
(`stackPre 24`): the caller's timed OS wait (`hwait`), which takes `t` from `g₁` to `g₂` with any result;
then `error.Timeout` or nothing, with the part `r` again. -/
theorem LinuxTimedCode.impl_wp (C : LinuxTimedCode Tgt) (hP : L.Fits K P U ok)
    (hcost : P.cost = none) (hl₁ : L.ph g₁ ≠ .gone) (hl₂ : L.ph g₂ ≠ .gone)
    (hpre : stackPre 24 t r)
    (hword : ∀ {G m r}, P.inv (upd G t (L.setPart g₁ r)) m → m.wordAt p = true)
    (hwait : ∀ {G m n r} {Q : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop}, m.current = t →
      P.inv (upd G t (L.setPart g₁ r)) m →
      (∀ k, k < n → ∀ w G₁ m', m'.current = t → P.inv (upd G₁ t (L.setPart g₂ r)) m' → Q w G₁ m' k) →
      P.WP t (Os.futexWait p e true : ConcM Tgt Os.WaitResult) Q G m n)
    (hc : m.current = t) (hi : P.inv (upd G t (L.setPart g₁ r)) m)
    (h : ∀ k, k < n → ∀ x G₁ m', x = .ok () ∨ x = .error "Timeout" → m'.current = t →
      P.inv (upd G₁ t (L.setPart g₂ r)) m' → Q x G₁ m' k) :
    P.WP t (C.impl p e (some ns)) Q G m n := by
  obtain ⟨TR, -, halloc, hfree, -⟩ :=
    stackPre.elim (n := 16) (a := 8) (c := 24) (by decide) (by decide) (by decide) hpre
  obtain ⟨rest, hr⟩ := C.timed_eq
  rw [hr, LinuxWaitCode.timedOf]
  -- the place with the block
  let S (g : γ) (q : Ptr) (bs : Array Byte) (G : ThreadId → γ) (m : Mem) : Prop :=
    m.current = t ∧ ∃ r', SPart 16 8 TR q bs r' ∧ P.inv (upd G t (L.setPart g r')) m
  -- a step on the block
  have step : ∀ {α : Type} {x : MemM α} {φ : α → Prop} {q bs bs' G m n}
      {Q' : α → (ThreadId → γ) → Mem → Nat → Prop},
      FTTriple (SPart 16 8 TR q bs) x (fun v => ⟪φ v⟫ ⋆ SPart 16 8 TR q bs') → S g₁ q bs G m →
      (∀ v m', φ v → S g₁ q bs' G m' → Q' v G m' n) → P.WP t (ConcM.liftMem x) Q' G m n := by
    rintro α x φ q bs bs' G m n Q' hx ⟨hc, r', hs, hi⟩ hk
    exact hP.wp_liftPartLive hi hc (by rwa [L.ph_setPart]) hx (by rwa [L.part_setPart])
      (fun v m' r'' _ hq hc' hi' => by
        obtain ⟨hv, hq⟩ := sep_lift.mp hq
        exact hk v m' hv ⟨hc', r'', hq, by rwa [L.setPart_setPart] at hi'⟩) (.inl (.inr hcost))
  -- a pure step
  have calc_ : ∀ {α : Type} {x : Result α} {v : α} {G m n}
      {Q' : α → (ThreadId → γ) → Mem → Nat → Prop}, x = pure v → Q' v G m n →
      P.WP t (ConcM.liftMem (StateT.lift x)) Q' G m n :=
    fun hx hq => WP.liftMem_pure (by rw [hx]; rfl) rfl hq
  have hns := ns.isLt
  have h1 : (ns.udiv 1000000000#64).toNat = ns.toNat / 1000000000 := by simp
  have h2 : (ns.umod 1000000000#64).toNat = ns.toNat % 1000000000 := by simp
  have hu : ∀ v : BitVec 64, (Enc.encode v).size = 8 := fun v => LawfulEnc.size_encode v
  refine WP.bind (hP.wp_liftPartLiveCur hi hc (by rwa [L.ph_setPart]) halloc
    (by rw [L.part_setPart]) (fun q m₁ r₁ _ hq hc₁ hi₁ => ?_) (.inl (.inr hcost)))
  have hS : S g₁ q (Array.replicate 16 Byte.undef) G m₁ :=
    ⟨hc₁, r₁, hq, by rwa [L.setPart_setPart] at hi₁⟩
  refine WP.bind (step (φ := fun _ => True) (bs' := Array.replicate 16 Byte.undef)
    ((SPart.storeBytes_all (by decide) (by simp) (by simp) (Nat.dvd_refl 8)).post
      fun _ _ h => sep_lift.mpr ⟨trivial, h⟩) hS fun _ m₂ _ hS => ?_)
  refine WP.bind (calc_ (v := ns.udiv 1000000000#64) rfl ?_)
  refine WP.bind (calc_ (intCast_signed_of_lt (by decide) (by omega)) ?_)
  refine WP.bind (step (φ := fun _ => True) ((SPart.storeAt0 (by simp)).post
    fun _ _ h => sep_lift.mpr ⟨trivial, h⟩) hS fun _ m₃ _ hS => ?_)
  refine WP.bind (step (φ := fun v => v = q.add 8) (SPart.project (k := 8)
    (by rw [writeBytes_size _ _ _ (by simp [hu])]; simp)
    (by rw [writeBytes_size _ _ _ (by simp [hu])]; simp)) hS fun q₈ m₄ hq₈ hS => ?_)
  subst hq₈
  refine WP.bind (calc_ (v := ns.umod 1000000000#64) rfl ?_)
  refine WP.bind (calc_ (intCast_signed_of_lt (by decide) (by omega)) ?_)
  refine WP.bind (step (φ := fun _ => True) (bs' := timespecOf ns) ((SPart.storeAt (k := 8)
    (by rw [writeBytes_size _ _ _ (by simp [hu])]; simp)).post
    fun _ _ h => sep_lift.mpr ⟨trivial, by rwa [timespecBytes_all (by simp)] at h⟩)
    hS fun _ m₅ _ hS => ?_)
  -- the OS call
  have hop : decide (Os.Linux.FUTEX_WAIT ||| Os.Linux.FUTEX_PRIVATE = Os.Linux.FUTEX_WAIT) =
      false := by decide
  refine WP.bind (WP.futex_4arg_timed (.inr rfl) (step SPart.readTimespec hS
    fun v m₆ hv hS => ⟨fun hn => by simp [hn] at hv, fun _ => ?_⟩))
  obtain ⟨hc₆, r₆, hs₆, hi₆⟩ := hS
  refine ⟨hword hi₆, fun h => absurd h (by decide), ?_⟩
  rw [hop]
  refine hwait hc₆ hi₆ fun k hk w G₁ m₇ hc₇ hi₇ => ?_
  -- the block's `free`, then the result
  have ret : ∀ x : Except ErrName Unit, x = .ok () ∨ x = .error "Timeout" →
      P.WP t (ConcM.liftMem (free q) >>= fun _ => (pure x : ConcM Tgt (Except ErrName Unit)))
        Q G₁ m₇ k := fun x hx =>
    WP.bind (hP.wp_liftPartLiveCur hi₇ hc₇ (by rwa [L.ph_setPart]) (hfree q _ (timespecBytes_size _ _))
      (by rwa [L.part_setPart]) (fun _ m₈ r₈ _ hr₈ hc₈ hi₈ => WP.pure' (h k hk x G₁ m₈ hx hc₈ (by
        rwa [L.setPart_setPart, show r₈ = r from hr₈] at hi₈))) (.inl (.inr hcost)))
  cases w with
  | woken =>
    refine WP.bind (calc_ C.errno_woken ?_)
    simp only [C.success_beq, ↓reduceIte]; exact ret _ (.inl rfl)
  | interrupted =>
    refine WP.bind (calc_ C.errno_interrupted ?_)
    simp only [C.intr_success, C.intr_beq, Bool.false_eq_true, ↓reduceIte]; exact ret _ (.inl rfl)
  | mismatch =>
    refine WP.bind (calc_ C.errno_mismatch ?_)
    simp only [C.again_success, C.again_intr, C.again_beq, Bool.false_eq_true, ↓reduceIte]
    exact ret _ (.inl rfl)
  | timedOut =>
    refine WP.bind (calc_ C.errno_timedOut ?_)
    simp only [C.timedOut_success, C.timedOut_intr, C.timedOut_again, C.timedOut_beq,
      Bool.false_eq_true, ↓reduceIte]
    exact WP.bind (calc_ C.dassert_true (ret _ (.inr rfl)))

/-- **`DarwinImpl.wait(p, e, ns)`** (`ns ≠ 0`) by thread `t`: the caller's timed OS wait (`hwait`), which
takes `t` from `g₁` to `g₂` with any result, then its return code; `error.Timeout` or nothing. -/
theorem DarwinTimedCode.impl_wp (C : DarwinTimedCode Tgt) (hP : L.Fits K P U ok)
    (hcost : P.cost = none) (hns : ns ≠ 0) (hword : m.wordAt p = true)
    (hwait : ∀ {Q : Os.WaitResult → (ThreadId → γ) → Mem → Nat → Prop},
      (∀ k, k < n → ∀ w G₁ m', m'.current = t → P.inv (upd G₁ t g₂) m' → Q w G₁ m' k) →
      P.WP t (Os.futexWait p e true : ConcM Tgt Os.WaitResult) Q G m n)
    (h : ∀ k, k < n → ∀ x G₁ m', x = .ok () ∨ x = .error "Timeout" → m'.current = t →
      P.inv (upd G₁ t g₂) m' → Q x G₁ m' k) :
    P.WP t (C.impl p e (some ns)) Q G m n := by
  obtain ⟨rest, hr⟩ := C.timed_eq
  have calc_ : ∀ {α : Type} {x : Result α} {v : α} {G m n}
      {Q' : α → (ThreadId → γ) → Mem → Nat → Prop}, x = pure v → Q' v G m n →
      P.WP t (ConcM.liftMem (StateT.lift x)) Q' G m n :=
    fun hx hq => WP.liftMem_pure (by rw [hx]; rfl) rfl hq
  rw [hr, DarwinWaitCode.timedOf, show (ns != 0) = true by simpa using hns]
  refine WP.bind (calc_ C.dassert_true ?_)
  have hv : (e.setWidth 64).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_setWidth]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) e.isLt
  have he : (e.setWidth 64).setWidth 32 = e := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (by decide)]
    exact Nat.mod_eq_of_lt e.isLt
  refine WP.bind (WP.ulock_wait2_timed rfl hv hns hword ?_)
  rw [he]
  refine hwait fun k hk w G₁ m₁ hc₁ hi₁ => FLock.wp_ulockResult hP hc₁ hi₁
    fun k₂ hk₂ s G₂ m₂ hs hc₂ hi₂ => ?_
  have ret : ∀ x : Except ErrName Unit, x = .ok () ∨ x = .error "Timeout" →
      P.WP t (pure x : ConcM Tgt (Except ErrName Unit)) Q G₂ m₂ k₂ := fun x hx =>
    WP.pure' (h k₂ (by omega) x G₂ m₂ hx hc₂ hi₂)
  -- a negated errno `-c`
  have err : ∀ (c : Nat) (x : C.Er), Zig.ge true (Os.negErrno32 c) (0 : BitVec 32) = false →
      Zig.sub true (0 : BitVec 32) (Os.negErrno32 c) = pure (BitVec.ofNat 32 c) →
      C.errOf (BitVec.ofNat 32 c) = pure x →
      P.WP t (if (x == C.intr) = true then pure (.ok ())
        else if (x == C.fault) = true then pure (.ok ())
        else if (x == C.timedOut) = true then do
          let _ ← ConcM.liftMem (StateT.lift (C.dassert true))
          pure (.error "Timeout")
        else rest (Os.negErrno32 c) (BitVec.ofNat 32 c) x) Q G₂ m₂ k₂ →
      P.WP t (if Zig.ge true (Os.negErrno32 c) (0 : BitVec 32) = true then
          (pure (.ok ()) : ConcM Tgt (Except ErrName Unit))
        else do
          let c' ← ConcM.liftMem (StateT.lift (Zig.sub true (0 : BitVec 32) (Os.negErrno32 c)))
          let x ← ConcM.liftMem (StateT.lift (C.errOf c'))
          if (x == C.intr) = true then pure (.ok ())
          else if (x == C.fault) = true then pure (.ok ())
          else if (x == C.timedOut) = true then do
            let _ ← ConcM.liftMem (StateT.lift (C.dassert true))
            pure (.error "Timeout")
          else rest (Os.negErrno32 c) c' x) Q G₂ m₂ k₂ := fun c x hge hsub hx hk => by
    simp only [hge, Bool.false_eq_true, ↓reduceIte]
    exact WP.bind (calc_ hsub (WP.bind (calc_ hx hk)))
  cases w with
  | woken | mismatch =>
    rcases hs with rfl | hs
    · refine err Os.Darwin.E.FAULT C.fault (by decide) rfl C.err_fault ?_
      simp only [C.fault_intr, C.fault_beq, Bool.false_eq_true, ↓reduceIte]; exact ret _ (.inl rfl)
    · simp only [DarwinWaitCode.ge_of_nonneg hs, ↓reduceIte]; exact ret _ (.inl rfl)
  | interrupted =>
    subst hs
    refine err Os.Darwin.E.INTR C.intr (by decide) rfl C.err_intr ?_
    simp only [C.intr_beq, ↓reduceIte]; exact ret _ (.inl rfl)
  | timedOut =>
    subst hs
    refine err Os.Darwin.E.TIMEDOUT C.timedOut (by decide) rfl C.err_timedOut ?_
    simp only [C.timedOut_intr, C.timedOut_fault, C.timedOut_beq, Bool.false_eq_true, ↓reduceIte]
    exact WP.bind (calc_ C.dassert_true (ret _ (.inr rfl)))

end Wait

/-- The OS's wait of a program with a timeout: its target's (`FutexWaitCode` for the wait without
one). -/
inductive FutexTimedImpl (Tgt : Type) where
  | linux (C : LinuxTimedCode Tgt)
  | darwin (C : DarwinTimedCode Tgt)

/-- `LinuxImpl.wait` or `DarwinImpl.wait`. -/
def FutexTimedImpl.impl {Tgt : Type} :
    FutexTimedImpl Tgt → Ptr → BitVec 32 → Option (BitVec 64) → ConcM Tgt (Except ErrName Unit)
  | .linux C => C.impl
  | .darwin C => C.impl

/-- `Thread.Futex.timedWait`'s code in a program's generated code, on either target (module doc). -/
structure FutexTimedCode (Tgt : Type) where
  os : FutexTimedImpl Tgt
  /-- The function's locals and exits, its return. -/
  σ : Type
  [inh : Inhabited σ]
  E : Type
  ret : Except ErrName Unit → E
  timedWait : Ptr → BitVec 32 → BitVec 64 → ConcM Tgt (Except ErrName Unit)
  timedWait_eq : ∃ fin : E → ConcM Tgt (Except ErrName Unit),
    (∀ p e ns, timedWait p e ns = LinuxWaitCode.timedWaitOf (σ := σ) os.impl ret fin p e ns) ∧
      ∀ v, fin (ret v) = pure v

namespace FutexTimedCode

attribute [instance] FutexTimedCode.inh

variable {Tgt γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {t : ThreadId} {g₁ g₂ : γ} {p : Ptr}
  {e : BitVec 32} {ns : BitVec 64} {r : Res} {G : ThreadId → γ} {m : Mem} {n : Nat}
  {Q : Except ErrName Unit → (ThreadId → γ) → Mem → Nat → Prop}

/-- **`Thread.Futex.timedWait(p, e, ns)`** on either target, for every primitive over the word at `p`
next to a lock: from `g₁` with a part `r` that admits the `timespec` block (`stackPre 24`) to `g₂` with
the same part, by the primitive's timed OS wait (`hwait`) or its seq_cst load (`hload`, `ns = 0`). It
returns `error.Timeout` or nothing (module doc). -/
theorem timedWait_wp (C : FutexTimedCode Tgt) (hP : L.Fits K P U ok) (hcost : P.cost = none)
    (hl₁ : L.ph g₁ ≠ .gone) (hl₂ : L.ph g₂ ≠ .gone) (hpre : stackPre 24 t r)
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
    (hc : m.current = t) (hi : P.inv (upd G t (L.setPart g₁ r)) m)
    (h : ∀ k, k < n → ∀ x G₁ m', x = .ok () ∨ x = .error "Timeout" → m'.current = t →
      P.inv (upd G₁ t (L.setPart g₂ r)) m' → Q x G₁ m' k) :
    P.WP t (C.timedWait p e ns) Q G m n := by
  obtain ⟨fin, heq, hfin⟩ := C.timedWait_eq
  rw [heq, LinuxWaitCode.timedWaitOf, StateT.run'_eq]
  refine WP.bind (WP.map ?_)
  by_cases h0 : ns = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, StateT.run_bind]
    refine WP.bind (hload hc hi fun k hk v G₁ m₁ hc₁ hi₁ => ?_)
    by_cases hv : (v != e) = true
    · simp only [hv, ↓reduceIte, StateT.run_pure]
      refine WP.pure' ?_
      rw [hfin]; exact WP.pure' (h k hk _ G₁ m₁ (.inl rfl) hc₁ hi₁)
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
      refine WP.pure' ?_
      rw [hfin]; exact WP.pure' (h k hk _ G₁ m₁ (.inr rfl) hc₁ hi₁)
  simp only [show (ns == 0) = false from beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte,
    StateT.run_bind, StateT.run_pure]
  have fin' : ∀ k, k < n → ∀ x G₁ m', x = .ok () ∨ x = .error "Timeout" → m'.current = t →
      P.inv (upd G₁ t (L.setPart g₂ r)) m' →
      P.WP t (pure (C.ret x, (default : C.σ)) : ConcM Tgt (C.E × C.σ))
        (fun a G m d => P.WP t (fin a.1) Q G m d) G₁ m' k := fun k hk x G₁ m' hx hc' hi' => by
    refine WP.pure' ?_
    rw [hfin]; exact WP.pure' (h k hk x G₁ m' hx hc' hi')
  cases hos : C.os with
  | linux C' => exact WP.bind (WP.callC (C'.impl_wp hP hcost hl₁ hl₂ hpre hword hwait hc hi fin'))
  | darwin C' =>
    exact WP.bind (WP.callC (C'.impl_wp hP hcost h0 (hword hi) (hwait hc hi) fin'))

end FutexTimedCode

end Zig
