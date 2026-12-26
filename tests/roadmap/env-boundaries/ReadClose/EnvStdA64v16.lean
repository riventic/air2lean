import EnvStdA64v16.PosixInv

/-!
# E03: `posix.read` and `Io.Threaded.closeFd`, translated from AIR

`EnvStdA64v16.Gen` is `std_io16.zig`'s `readClose` with std's `posix.read` and
`Io.Threaded.closeFd`, translated by `translate.sh` with only `os.linux.{read,close}` bound
(`registry/std<NN>.json`, ZigLean/Env/Linux.lean). No std function is modelled by hand. The file
of the Zig 0.17.1 translation for x86_64-linux is written; the files of the 0.16.0 and the
aarch64-linux translations are the same text with their names (`scripts/fixtures.py instance`,
`check.sh`): the statements and proofs are the same for both versions and targets.

The statements are total triples of the full-state logic over the host fragment `hostOwn H`
(`docs/sep-full-state.md` §Environment fragments), for every installed host `H` that meets
ENV-01's contract. `fsym` walks the generated code with the library's host rules
(`ZigLean/Sep/Os/EnvHost.lean`: one case per answer of the host) and this program's
`os.linux.errno` facts (`EnvStdA64v16/PosixSpec.lean`); the invariant of `posix.read`'s loop is generated from the
function's statement there (`EnvStdA64v16/PosixInv.lean`).
-/

namespace EnvStdA64v16.Proofs
open Zig Zig.Env Zig.Env.Linux Zig.FAssn EnvStdIo

set_option maxHeartbeats 2000000 in
/-- `posix.read`: its loop never repeats, by the generated invariant (`EnvStdA64v16/PosixInv.lean`). -/
theorem posix_read_spec : ReadStmt := by
  intro fd s H errs q A S K cs hfd hC ho hb hq h0 hl hK
  fsym [posix_read]

/-! ## `readClose` -/

set_option maxHeartbeats 2000000 in
/-- **`readClose`, exactly**: one request for `min 0x7ffff000 len` bytes, its answer's result and
received bytes, then the handle's close. -/
theorem readClose_exact {H : Host} {errs : List IoError} (hC : Contract H.ops errs)
    {fd : BitVec 32} {h : Handle} {q : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte}
    {len : BitVec 64} (hfd : handle? fd = some h) (ho : H.ops.isOpen H.env h = true)
    (hl0 : len.toNat ≠ 0) (hw : min 0x7ffff000 len.toNat ≤ bs.size) (hK : K ≠ .constGlobal) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K bs) ⋆ plain) (readClose fd ⟨q, len⟩)
      (fun r => FAssn.ex fun n : Nat =>
        ⟪n = min 0x7ffff000 len.toNat ∧ r = readResult (H.afterRead h n).1⟫ ⋆
          (hostOwn ((H.afterRead h n).2.afterClose h) ⋆
            up (bytesAt q A S K (writeBytes bs 0 (received (readGot (H.afterRead h n).1)))) ⋆
            plain)) := by
  obtain rfl : h = fd.toNat := by
    unfold handle? at hfd; split at hfd <;> simp_all
  fsym [posix_read_spec fd]
  -- the handle still open after the read, and the answer's result
  · exact isOpen_afterRead hC ho
  · exact ReadAnswer.result ‹_›

/-- **`readClose` (std `posix.read` + `Io.Threaded.closeFd`, translated from AIR).**
On an open descriptor and a nonempty writable buffer, under the ENV-01 contract: the generated
code never faults; it returns the number of received bytes, which are then at the buffer's start
(the rest of the buffer is unchanged), or the read error's Zig name; on both paths the handle is
closed exactly once, last, and is then no longer open, while other handles are unchanged. Every
resource outside the host and the buffer is the triple's frame. -/
theorem readClose_spec {H : Host} {errs : List IoError} (hC : Contract H.ops errs)
    {fd : BitVec 32} {h : Handle} {q : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte}
    {len : BitVec 64} (hfd : handle? fd = some h) (ho : H.ops.isOpen H.env h = true)
    (hl0 : len.toNat ≠ 0) (hw : min 0x7ffff000 len.toNat ≤ bs.size) (hK : K ≠ .constGlobal) :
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
  obtain ⟨⟨hn, hr⟩, hq⟩ := sep_lift.mp hq
  refine ⟨_, _, sep_lift.mpr ⟨?_, hq⟩⟩
  have hopen : ∀ h', (H.afterRead h n).2.ops.isOpen (H.afterRead h n).2.env h' =
      H.ops.isOpen H.env h' := by
    simpa using Host.afterRead_isOpen hC ho n
  have hC1 : Contract (H.afterRead h n).2.ops errs := by simpa using hC
  have ho1 : (H.afterRead h n).2.ops.isOpen (H.afterRead h n).2.env h = true := by
    rw [hopen]; exact ho
  refine ⟨by simp [Host.afterClose], hC1.closeReleases _ h ho1, fun h' hne => ?_, ?_⟩
  · show (H.afterRead h n).2.ops.isOpen ((H.afterRead h n).2.ops.close
      (H.afterRead h n).2.env h) h' = _
    rw [hC1.closeFrame _ h h' hne, hopen]
  · revert hr
    unfold Host.afterRead
    cases hrd : H.ops.read H.env h n with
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
    (hfd : handle? fd = some h) (hl0 : len.toNat ≠ 0) (hw : min 0x7ffff000 len.toNat ≤ bs.size)
    (hK : K ≠ .constGlobal) : True := by
  fail_if_success
    have : FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K bs) ⋆ plain) (readClose fd ⟨q, len⟩)
        (fun r => FAssn.ex fun n : Nat =>
          ⟪n = min 0x7ffff000 len.toNat ∧ r = readResult (H.afterRead h n).1⟫ ⋆
            (hostOwn ((H.afterRead h n).2.afterClose h) ⋆
              up (bytesAt q A S K (writeBytes bs 0 (received (readGot (H.afterRead h n).1)))) ⋆
              plain)) := by
      fsym [posix_read_spec fd]
  trivial

/-- With the open handle, a write of `c` buffer bytes walks, one case per answer of the host
(`write_ok_hostOwn`, `write_wouldBlock_hostOwn`, …). -/
example {H : Host} {errs : List IoError} (hC : Contract H.ops errs) {fd : BitVec 32} {h : Handle}
    {q : Ptr} {A S : Nat} {K : BlockKind} {buf : List UInt8} {c : BitVec 64}
    (hfd : handle? fd = some h) (ho : H.ops.isOpen H.env h = true) (hn : 0 < c.toNat)
    (hk : c.toNat ≤ buf.length) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K (received buf))) (write (fd, q, c))
      (fun _ => hostOwn (H.afterWrite h (offered buf q q c.toNat)).2 ⋆
        up (bytesAt q A S K (received buf))) := by
  fsym

set_option linter.unusedVariables false in
example {H : Host} {errs : List IoError} (hC : Contract H.ops errs) {fd : BitVec 32} {h : Handle}
    {q : Ptr} {A S : Nat} {K : BlockKind} {buf : List UInt8} {c : BitVec 64}
    (hfd : handle? fd = some h) (hn : 0 < c.toNat) (hk : c.toNat ≤ buf.length) : True := by
  fail_if_success
    have : FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K (received buf))) (write (fd, q, c))
        (fun _ => hostOwn (H.afterWrite h (offered buf q q c.toNat)).2 ⋆
          up (bytesAt q A S K (received buf))) := by
      fsym
  trivial

end EnvStdA64v16.Proofs
