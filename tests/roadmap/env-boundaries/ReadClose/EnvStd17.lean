import ZigLean.Env.Linux
import ZigLean.Sep.Full.AutoAll
import EnvStdIo
import EnvStd17.Gen

/-!
# E03: `posix.read` and `Io.Threaded.closeFd`, translated from AIR

`EnvStd17.Gen` is `std_io16.zig`'s `readClose` with std's `posix.read` and
`Io.Threaded.closeFd`, translated by `translate.sh` with only `os.linux.{read,close}` bound
(`registry/std<NN>.json`, ZigLean/Env/Linux.lean). No std function is modelled by hand. The file
of the Zig 0.17.1 translation is written; the file of the 0.16.0 translation is the same text
with that version's names (`scripts/fixtures.py instance`, `check.sh`): the statements and
proofs are the same for both versions.

The statements are total triples of the full-state logic over the host fragment `hostOwn H`
(`docs/sep-full-state.md` §Environment fragments), for every installed host `H` that meets
ENV-01's contract. `fsym` walks the generated code with the library's host rules
(`ZigLean/Sep/Full/EnvHost.lean`: one case per answer of the host) and this program's
`os.linux.errno` facts (`errno_ok`, `errno_err`).
-/

namespace EnvStd17.Proofs
open Zig Zig.Env Zig.Env.Linux Zig.Full Zig.Full.FAssn

theorem errno_err (e : IoError) :
    os_linux_errno__anon_e364564323c2 (errReturn e) = pure ⟨BitVec.ofNat 16 (errno e)⟩ := by
  cases e <;> rfl

theorem errno_ok (n : Nat) (h1 : n < 2 ^ 63) :
    os_linux_errno__anon_e364564323c2 (BitVec.ofNat 64 n) = pure os_linux_E__enum_1.SUCCESS := by
  have hti : (BitVec.ofNat 64 n).toInt = n := by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> simp <;> omega
  have hgt : Zig.gt true (BitVec.ofNat 64 n) 18446744073709547520#64 = true := by
    have hm : (18446744073709547520#64).toInt = -4096 := by decide
    simp only [Zig.gt, Zig.lt, ite_true, BitVec.slt, hm, hti, decide_eq_true_eq]
    omega
  have hlt : Zig.lt true (BitVec.ofNat 64 n) 0#64 = false := by
    simp [Zig.lt, BitVec.slt, hti]
  simp [os_linux_errno__anon_e364564323c2, zig_unfold, hgt, hlt, Zig.enumOf, os_linux_E__enum_1.ofInt?,
    Zig.val]
  rfl

/-- The error name of each modelled error in `posix.read`'s switch (errors it does not list are
`error.Unexpected`). -/
def readErrName : IoError → ErrName
  | .wouldBlock => "WouldBlock"
  | .brokenPipe => "Unexpected"
  | .noSpaceLeft => "Unexpected"
  | .accessDenied => "Unexpected"
  | .inputOutput => "InputOutput"
  | .connectionReset => "ConnectionResetByPeer"

/-- What `posix.read` returns for an `Ops.read` result. -/
def readResult : Except IoError (List UInt8) → Except ErrName (BitVec 64)
  | .ok bytes => .ok (BitVec.ofNat 64 bytes.length)
  | .error e => .error (readErrName e)

/-- The count `posix.read` asks the host for: at most `max_count` (`0x7ffff000`) bytes. -/
abbrev cap (len : Nat) : Nat := min 2147479552 len

/-! ## `posix.read`'s retry loop

The loop repeats only at `EINTR`, which no modelled answer is (P09 debt: no generator family
covers a retry loop yet, so its invariant, measure and exit post are written here). -/

@[fsym_inv] def _root_.EnvStd17.posix_read.loop13.inv (p0 : BitVec 32) (H : Host) (q : Ptr)
    (A S : Nat) (K : BlockKind) (bs : Array Byte) (len : BitVec 64) (s : posix_readLocals) :
    FAssn :=
  ⟪p0 = p0 ∧ s.local2 = ⟨q, len⟩⟫ ⋆ ((hostOwn H ⋆ up (bytesAt q A S K bs)) ⋆ plain)

set_option linter.unusedVariables false in
@[fsym_inv] def _root_.EnvStd17.posix_read.loop13.meas (s : posix_readLocals) : Nat := 0

@[fsym_inv] def _root_.EnvStd17.posix_read.loop13.post (p0 : BitVec 32) (H : Host) (q : Ptr)
    (A S : Nat) (K : BlockKind) (bs : Array Byte) (len : BitVec 64)
    (r : posix_readExit × posix_readLocals) : FAssn :=
  FAssn.ex fun n : Nat =>
    ⟪n = cap len.toNat ∧ r.1 = .ret (readResult (H.afterRead p0.toNat n).1)⟫ ⋆
      ((hostOwn (H.afterRead p0.toNat n).2 ⋆ up (bytesAt q A S K
        (writeBytes bs 0 (received (readGot (H.afterRead p0.toNat n).1))))) ⋆ plain)

/-! ## `readClose` -/

/-- The count the code computes (`@min(len, max_count)` and its two casts) is `cap len`. -/
theorem cap_val (len : BitVec 64) :
    (Zig.val false (Zig.min false (2147479552 : BitVec 64) len) % 2147483648).toNat =
      cap len.toNat := by
  rw [show (2147479552 : BitVec 64) = 2147479552#64 from rfl, EnvStdIo.min_cap]
  simp only [Zig.val, BitVec.toNat_ofNat, cap, Bool.false_eq_true, ite_false]
  omega

set_option maxHeartbeats 2000000 in
/-- **`readClose`, exactly**: one request for `cap len` bytes, its answer's result and received
bytes, then the handle's close. -/
theorem readClose_exact {H : Host} {errs : List IoError} (hC : Contract H.ops errs)
    {fd : BitVec 32} {h : Handle} {q : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte}
    {len : BitVec 64} (hfd : handle? fd = some h) (ho : H.ops.isOpen H.env h = true)
    (hl0 : len.toNat ≠ 0) (hw : cap len.toNat ≤ bs.size) (hK : K ≠ .constGlobal) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K bs) ⋆ plain) (readClose fd ⟨q, len⟩)
      (fun r => FAssn.ex fun n : Nat =>
        ⟪n = cap len.toNat ∧ r = readResult (H.afterRead h n).1⟫ ⋆
          (hostOwn ((H.afterRead h n).2.afterClose h) ⋆
            up (bytesAt q A S K (writeBytes bs 0 (received (readGot (H.afterRead h n).1)))) ⋆
            plain)) := by
  obtain rfl : h = fd.toNat := by
    unfold handle? at hfd; split at hfd <;> simp_all
  fsym [FTotalTriple.errno_ok_step errno_ok, FTotalTriple.errno_err_step errno_err]
  -- the count, the handle still open after the read, and each answer's result
  all_goals first
    | exact cap_val len
    | (simp_all [Host.afterRead_isOpen hC ho]; done)
    | (simp_all [readResult, readErrName]; done)
    | (simp_all [readResult]; apply BitVec.eq_of_toNat_eq; simp_all)

/-- **`readClose` (std `posix.read` + `Io.Threaded.closeFd`, translated from AIR).**
On an open descriptor and a nonempty writable buffer, under the ENV-01 contract: the generated
code never faults; it returns the number of received bytes, which are then at the buffer's start
(the rest of the buffer is unchanged), or the read error's Zig name; on both paths the handle is
closed exactly once, last, and is then no longer open, while other handles are unchanged. Every
resource outside the host and the buffer is the triple's frame. -/
theorem readClose_spec {H : Host} {errs : List IoError} (hC : Contract H.ops errs)
    {fd : BitVec 32} {h : Handle} {q : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte}
    {len : BitVec 64} (hfd : handle? fd = some h) (ho : H.ops.isOpen H.env h = true)
    (hl0 : len.toNat ≠ 0) (hw : cap len.toNat ≤ bs.size) (hK : K ≠ .constGlobal) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K bs) ⋆ plain) (readClose fd ⟨q, len⟩)
      (fun r => FAssn.ex fun H' : Host => FAssn.ex fun got : List UInt8 =>
        ⟪H'.ops = H.ops ∧ H'.ops.isOpen H'.env h = false ∧
          (∀ h', h' ≠ h → H'.ops.isOpen H'.env h' = H.ops.isOpen H.env h') ∧
          ((r = .ok (BitVec.ofNat 64 got.length) ∧ got.length ≤ len.toNat ∧
              H'.log = H.log ++ [.received h got, .closed h]) ∨
           (∃ e, r = .error (readErrName e) ∧ e ∈ errs ∧ got = [] ∧
              H'.log = H.log ++ [.failed h e, .closed h]))⟫ ⋆
          (hostOwn H' ⋆ up (bytesAt q A S K (writeBytes bs 0 (received got))) ⋆ plain)) := by
  refine (readClose_exact hC hfd ho hl0 hw hK).post fun r res hq => ?_
  obtain ⟨n, hq⟩ := hq
  obtain ⟨⟨rfl, hr⟩, hq⟩ := sep_lift.mp hq
  refine ⟨_, _, sep_lift.mpr ⟨?_, hq⟩⟩
  have hopen := Host.afterRead_isOpen hC ho (cap len.toNat)
  have hC1 : Contract (H.afterRead h (cap len.toNat)).2.ops errs := by simpa using hC
  have ho1 : (H.afterRead h (cap len.toNat)).2.ops.isOpen
      (H.afterRead h (cap len.toNat)).2.env h = true := by rw [hopen]; exact ho
  refine ⟨by simp [Host.afterClose], hC1.closeReleases _ h ho1, fun h' hne => ?_, ?_⟩
  · show (H.afterRead h (cap len.toNat)).2.ops.isOpen ((H.afterRead h (cap len.toNat)).2.ops.close
      (H.afterRead h (cap len.toNat)).2.env h) h' = _
    rw [hC1.closeFrame _ h h' hne, hopen]
  · revert hr
    unfold Host.afterRead
    cases hrd : H.ops.read H.env h (cap len.toNat) with
    | mk res s' =>
      cases res with
      | ok bytes =>
        intro hr
        have hb := hC.readBound H.env h _ bytes s' ho hrd
        exact .inl ⟨hr, by simp [readGot]; omega, by simp [Host.afterClose, readGot]⟩
      | error e =>
        intro hr
        exact .inr ⟨e, hr, hC.readError H.env h _ e s' ho hrd, rfl,
          by simp [Host.afterClose]⟩

/-! ## Negative: no open handle, no walk

Without the fact that `fd` names an open handle, no host rule applies (`ho` is a side goal the
walk cannot prove), so neither `readClose` nor a bare `write` walks. -/

set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
example {H : Host} {errs : List IoError} (hC : Contract H.ops errs) {fd : BitVec 32} {h : Handle}
    {q : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte} {len : BitVec 64}
    (hfd : handle? fd = some h) (hl0 : len.toNat ≠ 0) (hw : cap len.toNat ≤ bs.size)
    (hK : K ≠ .constGlobal) : True := by
  fail_if_success
    have : FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K bs) ⋆ plain) (readClose fd ⟨q, len⟩)
        (fun r => FAssn.ex fun n : Nat =>
          ⟪n = cap len.toNat ∧ r = readResult (H.afterRead h n).1⟫ ⋆
            (hostOwn ((H.afterRead h n).2.afterClose h) ⋆
              up (bytesAt q A S K (writeBytes bs 0 (received (readGot (H.afterRead h n).1)))) ⋆
              plain)) := by
      fsym [FTotalTriple.errno_ok_step errno_ok, FTotalTriple.errno_err_step errno_err]
  trivial

/-- With the open handle, the same write walks (`write_hostOwn`). -/
example {H : Host} {fd : BitVec 32} {h : Handle} {q : Ptr} {A S k n : Nat} {K : BlockKind}
    {bs : Array Byte} {buf : List UInt8} (hfd : handle? fd = some h)
    (ho : H.ops.isOpen H.env h = true) (hn : 0 < n) (hk : k + n ≤ bs.size) (hn64 : n < 2 ^ 64)
    (hbuf : byteValues? (bs.extract k (k + n)).toList = some buf) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K bs)) (write (fd, q.add k, BitVec.ofNat 64 n))
      (fun v => ⟪v = (H.afterWrite h buf).1⟫ ⋆
        (hostOwn (H.afterWrite h buf).2 ⋆ up (bytesAt q A S K bs))) := by
  fsym

set_option linter.unusedVariables false in
example {H : Host} {fd : BitVec 32} {h : Handle} {q : Ptr} {A S k n : Nat} {K : BlockKind}
    {bs : Array Byte} {buf : List UInt8} (hfd : handle? fd = some h) (hn : 0 < n)
    (hk : k + n ≤ bs.size) (hn64 : n < 2 ^ 64)
    (hbuf : byteValues? (bs.extract k (k + n)).toList = some buf) : True := by
  fail_if_success
    have : FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K bs))
        (write (fd, q.add k, BitVec.ofNat 64 n))
        (fun v => ⟪v = (H.afterWrite h buf).1⟫ ⋆
          (hostOwn (H.afterWrite h buf).2 ⋆ up (bytesAt q A S K bs))) := by
      fsym
  trivial

end EnvStd17.Proofs
