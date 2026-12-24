import IoThreaded.Slots
import ZigLean.Sep.Std.ThreadFutexLock
import ZigLean.Sep.Std.ThreadFutexSched

/-!
# The macOS futex slots of `Io.Threaded` (0.16.0, 0.17.1) at a lock's word and at a word next to it

As `Linux.lean`, over `__ulock_wait2` and the `__ulock_wake` loop. The wake ticks, so its rule
needs a caller part that pays them; `IoFutexImpl.wakeLock_wp` and `wakeWord_wp` have none.
-/

open Zig Zig.Conc Zig.Conc.Proto

namespace IoThreaded.Macos

open IoThreaded.Slots

/-- The uncancelable wait registers no syscall: `Syscall.finish` does nothing. -/
theorem finish_none (s : Io_Threaded_Syscall) (h : s.thread = none) :
    Io_Threaded_Syscall_finish s = pure () := by
  unfold Io_Threaded_Syscall_finish
  rw [h]; rfl

/-- `c.darwin.E` of a negated code. 0.17.1 narrows it to the enum's `u16` first (`narrow`). -/
def errOf (narrow : Bool) (x : BitVec 32) : Zig.Result c_darwin_E := do
  if narrow then Zig.enumOf (c_darwin_E.ofInt? (Zig.val false (← Zig.intCast true false 16 x)))
  else Zig.enumOf (c_darwin_E.ofInt? (Zig.val true x))

/-- std's `switch` on the other errnos of a wait: every one of them returns. -/
def waitRest (_ _ : BitVec 32) (x : c_darwin_E) : ConcM Tgt (Except Zig.ErrName Unit) :=
  if x == c_darwin_E.TIMEDOUT then pure (.ok ())
  else do
    ConcM.liftMem (StateT.lift Io_Threaded_recoverableOsBugDetected)
    pure (.ok ())

/-- The untimed wait's code, from the version's `errOf`. -/
def waitOf (narrow : Bool) (h : ∀ p e, Io_Threaded_Thread_futexWaitInner p e true none =
    DarwinWaitCode.implOf (errOf narrow) c_darwin_E.INTR c_darwin_E.FAULT waitRest p e) :
    DarwinWaitCode Tgt where
  Er := c_darwin_E
  errOf := errOf narrow
  intr := c_darwin_E.INTR
  fault := c_darwin_E.FAULT
  err_intr := by cases narrow <;> rfl
  err_fault := by cases narrow <;> rfl
  impl p e timeout := Io_Threaded_Thread_futexWaitInner p e true timeout
  impl_eq := ⟨_, h⟩
  wait p e := Io_Threaded_Thread_futexWaitUncancelable p e none
  wait_eq := ⟨_, _, fun _ _ => by
    unfold Io_Threaded_Thread_futexWaitUncancelable LinuxWaitCode.waitOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind]
    rfl, rfl⟩

/-- `Io.Threaded`'s untimed wait is the macOS wait code. -/
theorem wait_code : ∃ narrow, ∀ p e, Io_Threaded_Thread_futexWaitInner p e true none =
    DarwinWaitCode.implOf (errOf narrow) c_darwin_E.INTR c_darwin_E.FAULT waitRest p e := by
  first
  | exact ⟨true, fun _ _ => by
      unfold Io_Threaded_Thread_futexWaitInner DarwinWaitCode.implOf errOf waitRest
      simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind, StateT.run_bind,
        StateT.run_get, StateT.run_pure, StateT.run_modify, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, Zig.intCast_unsigned_widen _ 64 (by decide : 32 ≤ 64),
        finish_none]
      rfl⟩
  | exact ⟨false, fun _ _ => by
      unfold Io_Threaded_Thread_futexWaitInner DarwinWaitCode.implOf errOf waitRest
      simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind, StateT.run_bind,
        StateT.run_get, StateT.run_pure, StateT.run_modify, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, Zig.intCast_unsigned_widen _ 64 (by decide : 32 ≤ 64),
        finish_none]
      rfl⟩

/-- `UL{ .op = .COMPARE_AND_WAIT, .NO_ERRNO = true, .WAKE_ALL = all }` as the `u32` the kernel
reads. -/
theorem ul_bits (all : Bool) :
    Zig.Packed.toBits
      (⟨c_darwin_UL_Op.COMPARE_AND_WAIT, all, false, 0, false, false, false, 0, true, 0⟩ :
        c_darwin_UL) = DarwinWakeCode.ulOp all := by
  cases all <;> decide

/-- std's `switch` on the errno of a wake: done at `ENOENT`, again at `EINTR` and `ECANCELED`. -/
def wakeSwitch (e : c_darwin_E) :
    Zig.CM Tgt Io_Threaded_Thread_futexWakeLocals Io_Threaded_Thread_futexWakeExit :=
  if e == c_darwin_E.FAULT then throw .unreachable
  else if e == c_darwin_E.NOENT then pure .ret
  else if e == c_darwin_E.ALREADY then throw .unreachable
  else if e == c_darwin_E.INTR || e == c_darwin_E.CANCELED then pure .rep29
  else throw .unreachable

/-- The wake's code, from the version's `errOf`. `Io.Threaded`'s wake asserts `c ≠ 0`;
`Io.futexWake` returns at once for `0`. -/
def wakeOf (narrow : Bool) (h : ∀ p, Io_Threaded_Thread_futexWake.loop29 p =
    DarwinWakeCode.bodyOf (errOf narrow) wakeSwitch .ret (fun s => Zig.Packed.toBits s.local6) p) :
    DarwinWakeCode Tgt where
  σ := Io_Threaded_Thread_futexWakeLocals
  E := Io_Threaded_Thread_futexWakeExit
  ret := .ret
  rep := .rep29
  again := Io_Threaded_Thread_futexWake.again29
  fin e := match e with
    | .ret => pure ()
    | _ => throw .panic
  Er := c_darwin_E
  errOf := errOf narrow
  sw := wakeSwitch
  intr := c_darwin_E.INTR
  noent := c_darwin_E.NOENT
  err_intr := by cases narrow <;> rfl
  err_noent := by cases narrow <;> rfl
  opOf s := Zig.Packed.toBits s.local6
  pre c s := { s with local6 :=
    ⟨c_darwin_UL_Op.COMPARE_AND_WAIT, Zig.gt false c (1 : BitVec 32), false, 0, false, false, false,
      0, true, 0⟩ }
  op_pre _ _ := ul_bits _
  body := Io_Threaded_Thread_futexWake.loop29
  body_eq := h
  impl := Io_Threaded_Thread_futexWake
  impl_eq p c hc := by
    have hc' : (c != (0 : BitVec 32)) = true := bne_iff_ne.mpr hc
    simp only [Io_Threaded_Thread_futexWake, DarwinWakeCode.implOf, hc', pure_bind] <;> rfl
  wake := LinuxWakeCode.wakeOf Io_Threaded_Thread_futexWake
  wake_eq _ _ := rfl

/-- The loop of `Io.Threaded`'s wake is the macOS wake code. -/
theorem wake_code : ∃ narrow, ∀ p, Io_Threaded_Thread_futexWake.loop29 p =
    DarwinWakeCode.bodyOf (errOf narrow) wakeSwitch .ret
      (fun s => Zig.Packed.toBits s.local6) p := by
  first
  | refine ⟨true, fun _ => StateT.ext fun _ => ?_⟩
    simp only [Io_Threaded_Thread_futexWake.loop29, DarwinWakeCode.bodyOf, errOf, wakeSwitch,
      fsym_norm, StateT.run_bind, StateT.run_get, StateT.run_pure, bind_assoc, pure_bind,
      Norm.ite_bind, ↓reduceIte]
    done
  | refine ⟨false, fun _ => ?_⟩
    simp only [Io_Threaded_Thread_futexWake.loop29, DarwinWakeCode.bodyOf, errOf, bind_assoc,
      pure_bind, Norm.ite_bind] <;> rfl

variable {γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}
  {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ}

/-- **`IoFutexImpl.waitLock_wp`** of the translated `futexWaitUncancelable`, with
`waitPre := stackPre 24` (the bound both targets share; this code pushes no block). -/
theorem waitLock_wp {e : BitVec 32} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hP : L.Fits K P U ok) (hcost : P.cost = none) (hc1 : L.c ≠ 1) (he : e = BitVec.ofNat 32 L.c)
    (hcur : m.current = t) (hg : L.ph g = .spin) (hok : ok g) (hpre : stackPre 24 t (L.part g))
    (hi : P.inv (upd G t g) m)
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t g) m' → Q () G₁ m' d) :
    P.WP t (Io_Threaded_Thread_futexWaitUncancelable L.ptr e none) Q G m n := by
  obtain ⟨_, hw⟩ := wait_code
  exact FutexWaitCode.lock_wp (.darwin (waitOf _ hw)) hP hcost hc1 he hg hok hpre hcur hi h

/-- Why the two wake rules ask for the caller's part: `IoFutexImpl.wakeLock_wp` admits every part of
the thread, also the empty one, and the empty part cannot pay the tick of the loop. -/
theorem empty_part_does_not_pay (t : ThreadId) : ¬ payUnmetered t rnil := by
  unfold payUnmetered; decide

/-- **`IoFutexImpl.wakeLock_wp`** of the translated `futexWake`, with one more premise: the
caller's part pays the loop's ticks (`payUnmetered`). -/
theorem wakeLock_wp {c : BitVec 32} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hP : L.Fits K P U ok) (hcost : P.cost = none) (hc : 1 ≤ c.toNat) (hcur : m.current = t)
    (hg : L.ph g = .wake) (hok : ok g) (hu : payUnmetered t (L.part g))
    (hi : P.inv (upd G t g) m)
    (h : ∀ d, d < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (L.set g .out rnil)) m' →
      Q () G₁ m' d) :
    P.WP t (Io_Threaded_Thread_futexWake L.ptr c) Q G m n := by
  obtain ⟨_, hw⟩ := wake_code
  have := (wakeOf _ hw).lock_wp hP hcost hc hg hok hu hcur hi h
  rwa [show (wakeOf _ hw).wake L.ptr c = Io_Threaded_Thread_futexWake L.ptr c from
    ite_eq_right (by rw [beq_iff_eq]; rintro rfl; simp at hc)] at this

variable {A : γ → Prop} {W : Conc.Word 32 4}

/-- **`IoFutexImpl.waitWord_wp`** of the translated `futexWaitUncancelable`: the code owns no stack
block, so the client's facts are the OS wait's (`FLock.wp_wordOsWaitTo`). -/
theorem waitWord_wp : ∀ {γ : Type} {L : FLock γ} {K : FPrim γ} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {A : γ → Prop} {W : Word 32 4}
    {e : BitVec 32} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat} {g : γ}
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop} (p : K.Ph),
    L.Fits K P U ok → W.InRest U A → W.ApartL L.toLockWord → P.cost = none →
    L.ph g = .out → m.current = t → stackPre 24 t (L.part g) → P.inv (upd G t g) m →
    (∀ G₁ m₁ (b : Bool) (o : OsState), (G₁ t = g ∨ G₁ t = K.pl.set g p) → m₁.current = t → P.inv G₁ m₁ →
      o.clockReads = m₁.os.clockReads → P.inv G₁ { m₁.leaveSc b with os := o }) →
    (∀ G₁ m₁, G₁ t = g → m₁.current = t → P.inv G₁ m₁ →
      P.inv (upd G₁ t (K.pl.set g p)) m₁) →
    (∀ G₁ rY m₁ m', G₁ t = g → m₁.current = t → U G₁ (rsum (W.cellsR m₁) rY) m₁ →
      L.WInv (L.pl G₁) m₁ → (∀ l, W.In l → rY.heap l = none) → W.hist m' = W.hist m₁ →
      W.Ok m' (fun u => A (G₁ u)) → W.Ok m₁ (fun u => A (G₁ u)) → t < m₁.clocks.size →
      W.Run m₁ m' →
      (∀ hF, (∀ x, W.o ≤ x → x < W.o + 4 → hF (W.b, x) = none) →
        FStepIn hF m₁ m') →
      (W.Fresh m₁ → W.Fresh m' ∧ ∀ u, W.ownPos m₁ u ≤ W.ownPos m' u) →
      L.Inv G₁ (rsum (W.cellsR m') rY) m' → P.inv G₁ m') →
    (∀ G₁ rX m₁, U (upd G₁ t g) rX m₁ → L.WInv (L.pl (upd G₁ t g)) m₁ →
      U (upd G₁ t (L.set g .away rnil)) rX m₁) →
    (∀ G₁ m₁, G₁ t = L.set g .away rnil → P.inv G₁ m₁ → P.Live t G₁ m₁) →
    (∀ G₁ rY m₁ M, G₁ t = L.set g .away rnil → U G₁ (rsum (W.cellsR m₁) rY) m₁ →
      L.WInv (L.pl G₁) m₁ → (∀ l, W.In l → rY.heap l = none) → m₁.woken.contains t = false →
      m₁.waiters.any (·.1 == t) = false →
      W.Ok { m₁ with current := t } (fun u => A (G₁ u)) → t < m₁.clocks.size →
      M = ({ m₁ with current := t } : Mem).futexCompare W.b W.o →
      (M.atomics = m₁.atomics ∧ M.seen = m₁.seen ∧ M.nextMsg = m₁.nextMsg) →
      W.hist M = W.hist m₁ → W.Ok M (fun u => A (G₁ u)) → M.blocks = m₁.blocks → W.Holds m₁ e →
      U G₁ (rsum (W.cellsR m₁) rY) { M with waiters := M.waiters.push (t, W.key m₁) }) →
    (∀ G₁ rY m₁ M, G₁ t = L.set g .away rnil → U G₁ (rsum (W.cellsR m₁) rY) m₁ →
      L.WInv (L.pl G₁) m₁ → (∀ l, W.In l → rY.heap l = none) → m₁.waiters.any (·.1 == t) = false →
      (M.atomics = m₁.atomics ∧ M.seen = m₁.seen ∧ M.nextMsg = m₁.nextMsg) →
      (M = { m₁ with current := t, woken := m₁.woken.erase t } ∨ M = { m₁ with current := t } ∨
        (W.Ok { m₁ with current := t } (fun u => A (G₁ u)) ∧ t < m₁.clocks.size ∧
          M = ({ m₁ with current := t } : Mem).futexCompare W.b W.o ∧
          W.hist M = W.hist m₁ ∧ W.Ok M (fun u => A (G₁ u)) ∧ M.blocks = m₁.blocks)) →
      U (upd G₁ t (K.pl.set g p)) (rsum (W.cellsR m₁) rY) M) →
    A g → A (L.set g .away rnil) →
    (∀ d, d < n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t (K.pl.set g p)) m' →
      Q () G₁ m' d) →
    P.WP t (Io_Threaded_Thread_futexWaitUncancelable W.ptr e none) Q G m n := by
  intro γ L K P U ok A W e t G m n g Q p hP hW hap hcost hg hc _ hi hos hret hrd hUa hlive hUs hUo
    hlv hlva h
  obtain ⟨_, hw⟩ := wait_code
  exact (waitOf _ hw).word_wp hP hcost hW hi (fun h' => FLock.wp_wordOsWaitTo hP hW hap p hg hc hi
    hos hret hrd hUa hlive hUs hUo h' hcost hlv hlva) h

/-- **`IoFutexImpl.wakeWord_wp`** of the translated `futexWake`, for `c ≥ 1`, with two more premises:
the caller's part pays the loop's ticks (`payUnmetered`), and a thread that left the lock (`gone`)
exists and is not joined, so that it still owns the part it pays with. -/
theorem wakeWord_wp {c : BitVec 32} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hP : L.Fits K P U ok) (hW : W.InRest U A) (hap : W.ApartL L.toLockWord) (hcost : P.cost = none)
    (hc : 1 ≤ c.toNat) (hu : payUnmetered t (L.part g))
    (hlive : L.ph g = .gone → ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      t < m₁.threads.size ∧ joinedB m₁ t = false)
    (hcur : m.current = t) (hi : P.inv (upd G t g) m)
    (h : ∀ d, d < n → ∀ G₁ rX m₁ (j : Nat) cs m', G₁ t = g → U G₁ rX m₁ → L.WInv (L.pl G₁) m₁ →
      Min.min (Min.min c.toNat (2 ^ 31 - 1)) (Thread.waitersAt m₁.waiters (W.key m₁)) ≤ j →
      ((Thread.futexWake (W.key m₁) j cs).run { m₁ with current := t }).run =
        some (.ok ((), m')) → L.Inv G₁ rX m' → Q () G₁ m' d) :
    P.WP t (Io_Threaded_Thread_futexWake W.ptr c) Q G m n := by
  obtain ⟨_, hw⟩ := wake_code
  have := (wakeOf _ hw).word_wp hP hcost hW hap hc hu hlive hcur hi h
  rwa [show (wakeOf _ hw).wake W.ptr c = Io_Threaded_Thread_futexWake W.ptr c from
    ite_eq_right (by rw [beq_iff_eq]; rintro rfl; simp at hc)] at this

/-- **`IoFutexImpl.waitSched_wp`** of the translated `futexWaitUncancelable`, with one more premise:
the client's facts of the kernel's compare (`FutexCompare`). The code has no step of its own
(`Admin` is empty). -/
theorem waitSched_wp {p : Ptr} {e : BitVec 32} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (hcost : P.cost = none) (hns : P.strict = false) (hcur : m.current = t)
    (hi : P.inv (upd G t g) m)
    (hkeep : ∀ G₁ m₁ m₂, G₁ t = g → P.inv G₁ m₁ → m₁.SchedOnly m₂ → P.inv G₁ m₂)
    (hbytes : ∀ G₁ m₁, G₁ t = g → P.inv G₁ m₁ →
      ∃ v : BitVec 32, ∀ b, p.block = some b → curBytes m₁ b p.off.toNat 4 = Enc.encode v)
    (hread : ∀ G₁ m₁ m₂ bid blk o, G₁ t = g → P.inv G₁ m₁ → m₁.current = t →
      m₁.access p 4 4 = pure (bid, blk, o) →
      ((recordAccess bid o 4 .atomicRead).run m₁).run = some (.ok ((), m₂)) → P.inv G₁ m₂)
    (hcmp : FutexCompare P t g p)
    (h : ∀ d, d ≤ n → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t g) m' → Q () G₁ m' d) :
    P.WP t (Io_Threaded_Thread_futexWaitUncancelable p e none) Q G m n := by
  obtain ⟨_, hw⟩ := wait_code
  exact (waitOf _ hw).sched_wp hcost hns hcur hi hkeep hbytes hread hcmp h

end IoThreaded.Macos
