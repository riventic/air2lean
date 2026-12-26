import ZigLean.Sep.Os.OsFutex
import ZigLean.Sep.Thread.StackPart
import ZigLean.Sep.Fsym.AutoWP

/-!
# The OS futex rows with a timeout (premise OSF-01)

`os.linux.futex_4arg` with a `timespec` and macOS's `__ulock_wait2` with nanoseconds, for a wait at a
live writable word: the timed OS wait (`Os.futexWait` with `timed`; `WP.osFutexWaitTimed`) and its
return code. The rows with no timeout are in `ZigLean/Sep/Os/OsFutex.lean`.

The kernel reads the `timespec` before it validates the address (`Os.readTimespec`). The rule takes
that read as a step of its own (`hts`), so a caller proves it from the part that holds the `timespec`
(`SPart.readTimespec` for one in a stack block).
-/

namespace Zig

open FAssn Conc Os

/-! ## A `timespec` in a stack block -/

namespace SPart

variable {n a : Nat} {P : BlockId → FAssn} {q : Ptr} {bs bs' : Array Byte}

/-- A step on the block's bytes and extent is a step on the block in the part: the residual is the
frame. -/
theorem step {α : Type} {x : MemM α} {φ : α → Prop}
    (h : ∀ A b, q.block = some b → q.off = 0 → A % a = 0 →
      FTTriple (up (bytesAt q A n .stack bs) ⋆ bext b n .stack) x
        (fun v => ⟪φ v⟫ ⋆ (up (bytesAt q A n .stack bs') ⋆ bext b n .stack))) :
    FTTriple (SPart n a P q bs) x (fun v => ⟪φ v⟫ ⋆ SPart n a P q bs') := by
  intro m r rF hh hp hc ho
  obtain ⟨A, b, hq, h0, hA, hp⟩ := hp.get
  exact ((h A b hq h0 hA).frame (R := P b)).post
    (Q' := fun v => ⟪φ v⟫ ⋆ SPart n a P q bs') (fun _ r h => by
      obtain ⟨h1, h⟩ := sep_lift.mp (sep_assoc h)
      exact sep_lift.mpr ⟨h1, of hq h0 hA h⟩) m r rF hh hp hc ho

/-- The pointer `k` bytes into the block. -/
theorem project {k : Nat} (hk : k ≤ bs.size) (hpos : 0 < bs.size) :
    FTTriple (SPart n a P q bs) (ptrProject q (·.add k))
      (fun v => ⟪v = q.add k⟫ ⋆ SPart n a P q bs) :=
  step fun _ _ hq _ _ => FTTriple.ptrProjectAt hq hk hpos

/-- A store of a `u64` at the offset 0 of an 8-aligned block. -/
theorem storeAt0 {w : BitVec 64} (hk : 8 ≤ bs.size) :
    FTTriple (SPart n 8 P q bs) (Zig.store 8 q w)
      (fun _ => SPart n 8 P q (writeBytes bs 0 (Enc.encode w))) :=
  storeBytes (Enc.encode w) (by rw [LawfulEnc.size_encode]; decide)
    (by rw [LawfulEnc.size_encode]; exact hk) (Nat.dvd_refl 8)

/-- A store of a `u64` at the offset `k` of an 8-aligned block. -/
theorem storeAt {w : BitVec 64} {k : Nat} (hk : k + 8 ≤ bs.size) (h8 : k % 8 = 0 := by decide) :
    FTTriple (SPart n 8 P q bs) (Zig.store 8 (q.add k) w)
      (fun _ => SPart n 8 P q (writeBytes bs k (Enc.encode w))) := by
  have hs : (Enc.encode w).size = 8 := LawfulEnc.size_encode w
  refine (step (φ := fun _ => True) fun A b hq h0 hA => ?_).post fun _ _ h => (sep_lift.mp h).2
  fsym [FTotalTriple.storeBytesAt (k := (k : Int)) w]

end SPart

/-- The bytes of a `timespec`: the seconds, then the nanoseconds, both in 8 bytes. -/
def timespecBytes (sec nsec : BitVec 64) : Array Byte := Enc.encode sec ++ Enc.encode nsec

theorem timespecBytes_size (sec nsec : BitVec 64) : (timespecBytes sec nsec).size = 16 := by
  simp [timespecBytes, LawfulEnc.size_encode, show Enc.size (BitVec 64) = 8 from rfl]

/-- The two stores of a `timespec` over any 16 bytes. -/
theorem timespecBytes_all {bs : Array Byte} (h : bs.size = 16) (sec nsec : BitVec 64) :
    writeBytes (writeBytes bs 0 (Enc.encode sec)) 8 (Enc.encode nsec) = timespecBytes sec nsec := by
  have hs : ∀ v : BitVec 64, (Enc.encode v).size = 8 := fun v => LawfulEnc.size_encode v
  have e := writeBytes_append (a := bs) (o := 0) (cs := Enc.encode sec) (ds := Enc.encode nsec)
    (by rw [hs, hs]; omega)
  rw [hs] at e
  rw [e, timespecBytes, writeBytes_all (by rw [Array.size_append, hs, hs, h])]

theorem timespecBytes_sec (sec nsec : BitVec 64) :
    (Enc.decode ((timespecBytes sec nsec).extract 0 (0 + 8)) : Result (BitVec 64)) = pure sec := by
  have hs : (Enc.encode sec).size = 8 := LawfulEnc.size_encode sec
  rw [timespecBytes, Array.extract_append, hs, ← hs]
  simpa using LawfulEnc.decode_encode sec

theorem timespecBytes_nsec (sec nsec : BitVec 64) :
    (Enc.decode ((timespecBytes sec nsec).extract 8 (8 + 8)) : Result (BitVec 64)) = pure nsec := by
  have hs : ∀ v : BitVec 64, (Enc.encode v).size = 8 := fun v => LawfulEnc.size_encode v
  have e : (Enc.encode sec ++ Enc.encode nsec).extract 8 (8 + 8) = Enc.encode nsec := by
    rw [Array.extract_append, hs, Array.extract_eq_empty_of_le (by rw [hs]; decide), Array.empty_append]
    exact Array.extract_eq_self_of_le (by rw [hs]; decide)
  rw [timespecBytes, e]; exact LawfulEnc.decode_encode _

/-- The `timespec` of `d` nanoseconds as std computes it: `d / 10^9` seconds and `d % 10^9`
nanoseconds. -/
def timespecOf (d : BitVec 64) : Array Byte :=
  timespecBytes (d.udiv 1000000000#64) (d.umod 1000000000#64)

/-- The seconds and nanoseconds of a `u64` of nanoseconds are a valid `timespec`: no `EINVAL`. -/
theorem timespec_valid (d : BitVec 64) :
    ¬ ((d.udiv 1000000000#64).toInt < 0 ∨ (d.umod 1000000000#64).toInt < 0 ∨
      1000000000 ≤ (d.umod 1000000000#64).toInt) := by
  have h1 : (d.udiv 1000000000#64).toNat = d.toNat / 1000000000 := by simp
  have h2 : (d.umod 1000000000#64).toNat = d.toNat % 1000000000 := by simp
  have := d.isLt
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega)]
  omega

/-- std's `timestampToPosix` of a `u64` of nanoseconds, computed in an `i96` (`Io.Threaded`): no
overflow, and the seconds and nanoseconds of `timespecOf`. -/
theorem timespec_i96 (d : BitVec 64) :
    intCast false true 96 d (safe := false) = pure (d.setWidth 96) ∧
    divFloor true (d.setWidth 96) (1000000000 : BitVec 96) =
      pure ((d.udiv 1000000000#64).setWidth 96) ∧
    mod true (d.setWidth 96) (1000000000 : BitVec 96) =
      pure ((d.umod 1000000000#64).setWidth 96) ∧
    intCast true true 64 ((d.udiv 1000000000#64).setWidth 96) = pure (d.udiv 1000000000#64) ∧
    intCast true true 64 ((d.umod 1000000000#64).setWidth 96) = pure (d.umod 1000000000#64) := by
  have hd := d.isLt
  have hw : ∀ v : BitVec 64, (v.setWidth 96).toNat = v.toNat := fun v => by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := v.isLt; omega)]
  have hi : ∀ v : BitVec 64, (v.setWidth 96).toInt = v.toNat := fun v => by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [hw]; have := v.isLt; omega), hw]
  have hb : (1000000000 : BitVec 96).toInt = 1000000000 := by decide
  have h0 : ¬ (1000000000 : BitVec 96) = 0 := by decide
  have h1 : (d.udiv 1000000000#64).toNat = d.toNat / 1000000000 := by simp
  have h2 : (d.umod 1000000000#64).toNat = d.toNat % 1000000000 := by simp
  have hc : ∀ v : BitVec 64, v.toNat < 2 ^ 63 →
      intCast true true 64 (v.setWidth 96) = pure v := fun v hv => by
    simp only [intCast, val, intLo, intHi, ↓reduceIte, hi]
    rw [ite_eq_left (by simp; omega)]
    refine congrArg pure (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_ofInt]; omega
  refine ⟨?_, ?_, ?_, hc _ (by omega), hc _ (by omega)⟩
  · simp only [intCast, val, intLo, intHi]
    rw [ite_eq_left (by simp; omega)]
    refine congrArg pure (BitVec.eq_of_toNat_eq ?_)
    simp
  · have ho : (d.setWidth 96).sdivOverflow (1000000000 : BitVec 96) = false := by
      simp only [BitVec.sdivOverflow, hi, hb, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp only [divFloor, h0, ho, ↓reduceIte, Bool.false_eq_true, hi, hb]
    refine congrArg pure (BitVec.eq_of_toNat_eq ?_)
    rw [hw, h1, Int.fdiv_eq_ediv_of_nonneg _ (by decide), BitVec.toNat_ofInt]
    omega
  · have ho : remOverflows (d.setWidth 96) (1000000000 : BitVec 96) = false := by
      simp only [remOverflows, Bool.and_eq_false_iff]
      exact .inr (by decide)
    simp only [mod, h0, ho, ↓reduceIte, Bool.false_eq_true]
    refine congrArg pure (BitVec.eq_of_toInt_eq ?_)
    rw [BitVec.toInt_smod, hi, hi, hb, h2, Int.fmod_eq_emod_of_nonneg _ (by decide)]
    omega

/-- **The kernel's read of the `timespec`** that std stored in a stack block: valid. -/
theorem SPart.readTimespec {P : BlockId → FAssn} {q : Ptr} {d : BitVec 64} :
    FTTriple (SPart 16 8 P q (timespecOf d)) (Os.readTimespec q)
      (fun v => ⟪v.isSome = true⟫ ⋆ SPart 16 8 P q (timespecOf d)) := by
  refine SPart.step (φ := fun v : Option Nat => v.isSome = true) fun A b hq h0 hA => ?_
  have hs : (timespecOf d).size = 16 := timespecBytes_size _ _
  have h1 := timespecBytes_sec (d.udiv 1000000000#64) (d.umod 1000000000#64)
  have h2 := timespecBytes_nsec (d.udiv 1000000000#64) (d.umod 1000000000#64)
  rw [← timespecOf] at h1 h2
  have hv := timespec_valid d
  change FTTriple _ (do
    let sec ← Zig.load (BitVec 64) 8 q
    let nsec ← Zig.load (BitVec 64) 8 (q.add 8)
    if sec.toInt < 0 ∨ nsec.toInt < 0 ∨ 1000000000 ≤ nsec.toInt then return none
    return some (sec.toNat * 1000000000 + nsec.toNat)) _
  fsym [FTotalTriple.loadBlock (T := BitVec 64) (v := d.udiv 1000000000#64) hq,
    FTotalTriple.loadBytesAt (T := BitVec 64) (v := d.umod 1000000000#64)]
  rfl

/-! ## The rows -/

namespace Conc.Proto

variable {Tgt γ : Type} {P : Proto Tgt γ} {t : ThreadId} {G : ThreadId → γ} {m : Mem} {n : Nat}

/-- `os.linux.futex_4arg(uaddr, .{ .cmd = .WAIT, .private = _ }, val, timeout)` with a `timespec` at
`ts` (OSF-01, std's `Thread.Futex.timedWait` on Linux): the kernel's read of the `timespec`
(`Os.readTimespec`, a step of the caller), `EINVAL` if it is invalid; else, at a live writable word
(of an anonymous block for a shared wait), the timed OS wait with `futex_4arg`'s return code of each
result, `ETIMEDOUT` too. -/
theorem WP.futex_4arg_timed {p ts : Ptr} {op e : BitVec 32} {abi : Linux.Abi}
    (hop : op = Linux.FUTEX_WAIT ∨ op = Linux.FUTEX_WAIT ||| Linux.FUTEX_PRIVATE)
    {Q : BitVec 64 → (ThreadId → γ) → Mem → Nat → Prop}
    (h : P.WP t (ConcM.liftMem (Os.readTimespec ts abi.order) : ConcM Tgt (Option Nat))
      (fun v G m n => (v = none → Q (negErrno Linux.E.INVAL) G m n) ∧
        (v.isSome = true → m.wordAt p = true ∧
          (decide (op = Linux.FUTEX_WAIT) = true → m.anonAt p = true) ∧
          P.WP t (Os.futexWait p (abi.order.swapBits e) true (op = Linux.FUTEX_WAIT) :
            ConcM Tgt WaitResult) (fun r => Q (Linux.waitCode r abi)) G m n)) G m n) :
    P.WP t (Linux.futex_4arg p op e (some ts) abi : ConcM Tgt (BitVec 64)) Q G m n := by
  have hc : ¬ (op ≠ Linux.FUTEX_WAIT ∧ op ≠ Linux.FUTEX_WAIT ||| Linux.FUTEX_PRIVATE) :=
    fun ⟨h1, h2⟩ => hop.elim h1 h2
  unfold Linux.futex_4arg
  simp only [hc, ↓reduceIte, Option.isSome_some]
  refine WP.bind (WP.mono (fun v G₁ m₁ n₁ ⟨hnone, hsome⟩ => ?_) h)
  rcases v with _ | d
  · exact WP.pure' (hnone rfl)
  obtain ⟨hword, hanon, hw⟩ := hsome rfl
  simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨a, ha, hal⟩ := Mem.wordAt_ptrAddr hword
  refine WP.bind (WP.ptrAddr (fun er he => (MemM.noErr_of_run ha er he).elim) fun a' hr => ?_)
  obtain rfl := Zig.ptrAddr_value_eq ha hr
  simp only [hal, ne_eq, not_true_eq_false, ↓reduceIte]
  have hk := Linux.futexKey_wordAt (a := a) (s := op = Linux.FUTEX_WAIT) (abi := abi) hword hanon
  refine WP.bind (WP.futexKey (fun er he => (MemM.noErr_of_run hk er he).elim) fun r hr => ?_)
  obtain rfl : r = none := by
    simpa [zig_unfold, ExceptT.run] using congrArg ExceptT.run (hr.symm.trans hk)
  exact WP.bind (WP.mono (fun r _ _ _ hq => by cases r <;> exact WP.pure' hq) hw)

/-- libc `__ulock_wait2(UL{ .op = .COMPARE_AND_WAIT, .NO_ERRNO = true }, ptr, val, ns, 0)` with a
timeout (`ns ≠ 0`; OSF-01, std's `Thread.Futex.timedWait` on macOS) at a live writable word: the timed
OS wait, then its return code (`Darwin.ulockResult`). -/
theorem WP.ulock_wait2_timed {op : BitVec 32} {p : Ptr} {v ns : BitVec 64}
    (hop : op = Darwin.UL_COMPARE_AND_WAIT_NO_ERRNO) (hv : v.toNat < 2 ^ 32) (hns : ns ≠ 0)
    {Q : BitVec 32 → (ThreadId → γ) → Mem → Nat → Prop} (hword : m.wordAt p = true)
    (h : P.WP t (Os.futexWait p (v.setWidth 32) true : ConcM Tgt WaitResult)
      (fun r => P.WP t (Darwin.ulockResult r : ConcM Tgt (BitVec 32)) Q) G m n) :
    P.WP t (Darwin.__ulock_wait2 op (some p) v ns 0 : ConcM Tgt (BitVec 32)) Q G m n := by
  unfold Darwin.__ulock_wait2 Darwin.ulockWait
  have hc : ¬ (op ≠ Darwin.UL_COMPARE_AND_WAIT_NO_ERRNO ∨ 2 ^ 32 ≤ v.toNat) := by
    rintro (h1 | h2)
    · exact h1 hop
    · omega
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, hc, hns, not_false_eq_true, decide_true]
  have hk := Darwin.ulockAddr_wordAt (al := true) hword
  refine WP.bind (WP.liftMem (fun er he => (MemM.noErr_of_run hk er he).elim) (fun r m' he => ?_)
    (fun hn => by rw [hk] at hn; cases hn))
  rw [hk] at he
  cases he
  exact ⟨rfl, WP.bind h⟩

end Conc.Proto

end Zig
