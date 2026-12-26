import IoThreaded.Slots
import IoThreaded.Syscall
import ZigLean.Sep.Std.ThreadedFutex

/-!
# The Linux futex slots of `Io.Threaded` (0.16.0, 0.17.1) prove the contract `IoFutexImpl`

`Io.Threaded.Thread.futexWaitUncancelable`, `futexWait` and `futexWake` as translated from std, down
to the kernel's futex (OSF-01, OSF-02), are the library's futex code (`ThreadedFutexCode`), so they
are an implementation of the contract (`futex`). This file only shows that the translation is that
code. One text for both versions.
-/

open Zig Zig.Conc Zig.Conc.Proto

namespace IoThreaded.Futex

open IoThreaded.Slots

/-- `os.linux.errno`, whose generated name depends on the version. -/
abbrev errno : BitVec 64 → Zig.Result os_linux_E__enum_1 := by
  first | exact os_linux_errno | exact os_linux_errno__anon_e364564323c2

/-- A syscall result that is not negative as an `isize` is `SUCCESS`. -/
theorem errno_nonneg {x : BitVec 64} (h : Zig.lt true x (0 : BitVec 64) = false) :
    errno x = pure os_linux_E__enum_1.SUCCESS := by
  first | unfold errno os_linux_errno | unfold errno os_linux_errno__anon_e364564323c2
  cases hg : Zig.gt true x (-(4096 : BitVec 64)) <;> simp only [pure_bind, h, hg] <;> rfl

/-- The uncancelable wait registers no syscall: `Syscall.finish` does nothing. -/
theorem finish_none (s : Io_Threaded_Syscall) (h : s.thread = none) :
    Io_Threaded_Syscall_finish s = pure () := by
  unfold Io_Threaded_Syscall_finish
  rw [h]; rfl

/-- `Io.Threaded`'s untimed wait is the Linux wait code. -/
def waitCode : LinuxWaitCode Tgt where
  Er := os_linux_E__enum_1
  success := os_linux_E__enum_1.SUCCESS
  intr := os_linux_E__enum_1.INTR
  again := os_linux_E__enum_1.AGAIN
  errno := errno
  errno_woken := errno_nonneg (by decide)
  errno_mismatch := by rfl
  errno_interrupted := by rfl
  impl p e timeout := Io_Threaded_Thread_futexWaitInner p e true timeout
  impl_eq := ⟨_, fun _ _ => by
    unfold Io_Threaded_Thread_futexWaitInner LinuxWaitCode.implOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind, StateT.run_bind,
      StateT.run_get, StateT.run_pure, StateT.run_modify, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, finish_none]
    rfl⟩
  wait p e := Io_Threaded_Thread_futexWaitUncancelable p e none
  wait_eq := ⟨_, _, fun _ _ => by
    unfold Io_Threaded_Thread_futexWaitUncancelable LinuxWaitCode.waitOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind]
    rfl, rfl⟩

/-- The `timespec` of a timeout: `timestampToPosix` of its nanoseconds as an `i96`. -/
theorem posix_eq (d : BitVec 64) :
    Io_Threaded_timestampToPosix (d.setWidth 96) =
      pure ⟨d.udiv 1000000000#64, d.umod 1000000000#64⟩ := by
  obtain ⟨-, h₁, h₂, h₃, h₄⟩ := timespec_i96 d
  simp only [Io_Threaded_timestampToPosix, h₁, h₂, h₃, h₄, StateT.run'_eq, StateT.run_bind,
    StateT.run_modify, StateT.run_get, StateT.run_pure, fsym_norm, pure_bind, bind_assoc, map_pure]

/-- Its bytes. -/
theorem posix_bytes (s n : BitVec 64) :
    Enc.encode (⟨s, n⟩ : os_linux_timespec__struct_1) = timespecBytes s n :=
  timespecBytes_all Array.size_replicate s n

/-- `Io.Threaded`'s cancelable wait, for every timeout. -/
theorem cancel_eq (ns : Option (BitVec 64)) : ∃ rest,
    LinuxWaitCode.TimedOutOk errno os_linux_E__enum_1.SUCCESS os_linux_E__enum_1.INTR
      os_linux_E__enum_1.AGAIN rest ∧
    ∀ p e, Io_Threaded_Thread_futexWait p e ns =
      LinuxWaitCode.sysOf Io_Threaded_Syscall_start Io_Threaded_Syscall_finish errno
        os_linux_E__enum_1.SUCCESS os_linux_E__enum_1.INTR os_linux_E__enum_1.AGAIN rest ns p e := by
  cases ns <;> exact ⟨_, And.symm ⟨fun _ _ => by
    unfold Io_Threaded_Thread_futexWait Io_Threaded_Thread_futexWaitInner LinuxWaitCode.sysOf
    simp only [fsym_norm, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind, StateT.run_bind,
      StateT.run_get, StateT.run_pure, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
      ↓reduceIte, LinuxWaitCode.setTime, (timespec_i96 _).1, posix_eq, store, posix_bytes]
    refine bind_congr fun _ => bind_congr fun _ => ?_
    -- the store of the `timespec`, with a timeout
    try refine bind_congr fun (_ : Unit) => ?_
    refine bind_congr fun x => ?_
    cases x with
    | error => simp only [fsym_norm, pure_bind, StateT.run_bind, StateT.run_pure, unwrapErr]
    | ok =>
      simp only [fsym_norm, bind_assoc, pure_bind, Norm.ite_bind, StateT.run_bind, StateT.run_get,
        StateT.run_pure, StateT.run_modify]
      rfl,
    by exact ⟨os_linux_E__enum_1.TIMEDOUT, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩⟩

/-- `Io.Threaded`'s cancelable wait is the same code inside a syscall registration. -/
def cancelCode : FutexCancelCode Syscall.code :=
  .linux waitCode (fun ns p e => Io_Threaded_Thread_futexWait p e ns) cancel_eq

/-- `Io.Threaded`'s wake (which asserts `c ≠ 0`; `Io.futexWake` returns at once for `0`) is the
Linux wake code. -/
def wakeCode : LinuxWakeCode Tgt where
  Er := os_linux_E__enum_1
  success := os_linux_E__enum_1.SUCCESS
  sw _ := pure ()
  errno := errno
  errno_ok _ h := errno_nonneg h
  impl := Io_Threaded_Thread_futexWake
  impl_eq _ c hc := by
    have hc' : (c != (0 : BitVec 32)) = true := bne_iff_ne.mpr hc
    unfold Io_Threaded_Thread_futexWake LinuxWakeCode.implOf
    simp only [hc', fsym_norm, zig_run, StateT.run'_eq, bind_assoc, pure_bind, Norm.ite_bind,
      LinuxWakeCode.min_count, LinuxWakeCode.intCast31_count,
      Zig.intCast_unsigned_widen _ 32 (by decide : 31 ≤ 32), LinuxWakeCode.setWidth_count,
      CNorm.liftMem_lift_pure, ite_self]
    rfl
  wake := LinuxWakeCode.wakeOf Io_Threaded_Thread_futexWake
  wake_eq _ _ := rfl

/-- The futex code of the translated `Io.Threaded`. -/
def code : ThreadedFutexCode Tgt := ⟨Syscall.code, .linux waitCode, cancelCode, .linux wakeCode⟩

/-- **The translated futex slots of `Io.Threaded` are an implementation of the contract.** -/
def futex : IoFutexImpl Tgt := code.impl

theorem futex_wait (io : Zig.Io) (p : Ptr) (e : BitVec 32) :
    futex.wait io p e = Io_Threaded_Thread_futexWaitUncancelable p e none := rfl

theorem futex_waitCancelable (io : Zig.Io) (p : Ptr) (e : BitVec 32) :
    futex.waitCancelable io p e = Io_Threaded_Thread_futexWait p e none := rfl

theorem futex_wake (io : Zig.Io) (p : Ptr) (c : BitVec 32) :
    futex.wake io p c = Io_Threaded_Thread_futexWake p c := rfl

/-! ## Why the contract asks for what it does

Each fact is about the translated code, without the premise of the contract that it explains. -/

/-- **The Linux wake does not reach every waiter it is asked for**: std clamps the request to
`maxInt(i32)`, and so does `IoFutexImpl.wakeWord_wp`. -/
theorem wake_clamps : ∃ (c : BitVec 32) (k : Nat),
    Os.wakeSize (some (Os.Linux.wakeLimit (LinuxWakeCode.count c))) k < min c.toNat k :=
  ⟨4294967295, 4294967295, by decide⟩

/-- **The thread does not sleep with the part that it calls with**: its `timespec` block is on it.
So the client's facts of a wait hold at every part (`IoFutexImpl.waitWord_wp`). -/
theorem sleeps_with_its_block {r₀ r : Res} {q : Ptr} {bs : Array Byte} (hbs : bs.size = 16)
    (h : SPart 16 8 (fun _ => (· = r₀)) q bs r) : r ≠ r₀ := by
  obtain ⟨A, b, hq, h0, -, rD, rP, hd, rfl, hD, hP⟩ := h.get
  obtain rfl : rP = r₀ := hP
  obtain ⟨r₁, r₂, hd', rfl, h₁, -⟩ := hD
  obtain ⟨c, hc, -⟩ := up_bytesAt_cell h₁ hq (j := 0) (by omega)
  intro he
  have he := congrArg (fun r : Res => r.heap (b, q.off.toNat + 0)) he
  have hn := hd (b, q.off.toNat + 0)
  simp only [rsum, FHeap.union_apply, hc, Option.some_or, reduceCtorEq, false_or] at he hn
  rw [hn] at he; cases he

/-- The word: the first four bytes of block `0`. -/
def word : Ptr := ⟨some 0, 0⟩

/-- A word that holds `0`, before the wait. -/
def start : Mem :=
  ((do let b ← Zig.alloc .global 4 4
       store (α := BitVec 32) 4 b 0) : MemM Unit).run {}
    |>.run.elim {} fun r => r.toOption.elim {} (·.2)

/-- The protocol that asks for a word that holds `0` and for no dead block. -/
def liveP : Proto Tgt Unit where
  inv _ m := curBytes m 0 0 4 = Enc.encode (0 : BitVec 32) ∧ m.blocks.all (·.live) = true
  init _ _ := True
  fin _ := True

/-- The run is at its first stop, an oracle's pick, and returns with a dead block when it goes on
at once with the first option. -/
def pickFrees {α : Type} : {n : Nat} → CoN Tgt (α × Mem) n → Bool
  | _, .sync (.pick _) m k =>
    match k (0 : Nat) { m with current := 0 } with
    | .leaf (some (.ok (_, m'))) => !m'.blocks.all (·.live)
    | _ => false
  | _, _ => false

/-- The translated wait for `1` finds `0` and returns; its `timespec` block is dead. -/
theorem wait_frees :
    pickFrees (Io_Threaded_Thread_futexWaitUncancelable word 1 none 1 start) = true := by
  decide +kernel

/-- Such a run does not keep `liveP`. -/
theorem not_safe {α : Type} {G : ThreadId → Unit} {n : Nat} (x : CoN Tgt (α × Mem) n)
    (hu : pickFrees x = true) :
    ¬ liveP.Safe 0 (fun _ G m _ => liveP.inv G m) start.threads.size G x := by
  intro h
  cases x with
  | leaf => cases hu
  | sync op m₀ k =>
    cases op with
    | pick count =>
      obtain ⟨hN, g, hi, -, hs⟩ := h
      have hs := hs (fun _ => ()) m₀ rfl hi (by rw [hN]; decide +kernel) 0 (by omega)
      unfold pickFrees at hu
      dsimp only at hu hs
      split at hu
      · rename_i hk
        rw [hk] at hs
        simp only [Proto.Safe] at hs
        rw [hs.2.2] at hu
        cases hu
      · cases hu
    | _ => cases hu

/-- **A wait that keeps the scheduler-only steps and the kernel's read is not enough**: `liveP`
survives both, and the translated wait does not keep it, because it frees its `timespec` block.
So a client without a lock shows that its invariant survives the thread's steps on its part
(`IoFutexImpl.waitSched_wp`). -/
theorem liveP_refutes : ¬ liveP.WP 0 (Io_Threaded_Thread_futexWaitUncancelable word 1 none)
    (fun _ G m _ => liveP.inv G m) (fun _ => ()) start 1 := by
  unfold Proto.WP
  exact not_safe _ wait_frees

end IoThreaded.Futex
