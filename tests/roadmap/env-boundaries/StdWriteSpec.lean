import ZigLean.Env.Linux
import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Inv.Offer
import EnvStdIo
import EnvStd15.Gen

/-!
# E03: the contracts of `fs.File.write` and `fs.File.close` over the ENV-03 primitives

`EnvStd15.Gen` is translated std I/O of Zig 0.15.2 (`StdIo.lean`). Each contract owns the installed
host with the open handle (`openHost`) and says what the call made of it. `HostWrote`, the relation
between the host before, the host after, the offered bytes and the result, composes: writes that took
`i` bytes, then one that is offered the rest. `air2lean-invgen` reads the invariant and the measure of
std's `writeAll` from the contract of `write` (`EnvStd15/Inv.lean`, `docs/invariant-synthesis.md`, the
offer family).

P09 debt: `posix.write`'s retry loop has a hand-written invariant. No family covers it: it repeats only
`EINTR`, which no modelled answer is.
-/

namespace EnvStd15.Proofs
open Zig Zig.Env Zig.Env.Linux Zig.FAssn EnvStdIo

theorem errno_err (e : IoError) :
    posix_errno__anon_c57b4435c781 (errReturn e) = pure ⟨BitVec.ofNat 16 (errno e)⟩ := by
  cases e <;> rfl

theorem errno_ok (n : Nat) (h1 : n < 2 ^ 63) :
    posix_errno__anon_c57b4435c781 (BitVec.ofNat 64 n) = pure os_linux_E__enum_1.SUCCESS := by
  have hti : (BitVec.ofNat 64 n).toInt = n := by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> simp <;> omega
  have hgt : Zig.gt true (BitVec.ofNat 64 n) 18446744073709547520#64 = true := by
    have hm : (18446744073709547520#64).toInt = -4096 := by decide
    simp only [Zig.gt, Zig.lt, ite_true, BitVec.slt, hm, hti, decide_eq_true_eq]
    omega
  have hlt : Zig.lt true (BitVec.ofNat 64 n) 0#64 = false := by
    simp [Zig.lt, BitVec.slt, hti]
  simp [posix_errno__anon_c57b4435c781, zig_unfold, hgt, hlt, Zig.enumOf, os_linux_E__enum_1.ofInt?,
    Zig.val]
  rfl

/-- The error name of each modelled error in `posix.write`'s switch. -/
@[fsym_arith] def writeErrName : IoError → ErrName
  | .wouldBlock => "WouldBlock"
  | .brokenPipe => "BrokenPipe"
  | .noSpaceLeft => "NoSpaceLeft"
  | .accessDenied => "AccessDenied"
  | .inputOutput => "InputOutput"
  | .connectionReset => "ConnectionResetByPeer"

/-! ## The host since an earlier host -/

/-- Since `H0`, the host `H` took only writes to `h`, which accepted `out`; the open handles are
`H0`'s. -/
structure Wrote (H0 H : Host) (h : Handle) (out : List UInt8) : Prop where
  isOpen : ∀ h', H.ops.isOpen H.env h' = H0.ops.isOpen H0.env h'
  log : ∃ evs, H.log = H0.log ++ evs ∧ OnlyWrites h evs ∧ written evs = out

/-- Since `H0`, the host `H` took writes to `h` that accepted `out`, then a write that failed
with `e`; the open handles are `H0`'s. -/
structure Failed (H0 H : Host) (h : Handle) (out : List UInt8) (e : IoError) : Prop where
  isOpen : ∀ h', H.ops.isOpen H.env h' = H0.ops.isOpen H0.env h'
  log : ∃ pre, H.log = H0.log ++ (pre ++ [.failed h e]) ∧ OnlyWrites h pre ∧ written pre = out

theorem Wrote.none (H : Host) (h : Handle) : Wrote H H h [] :=
  ⟨fun _ => rfl, [], by simp, fun _ hev => by simp at hev, rfl⟩

theorem Wrote.append {H0 H1 H2 : Host} {h : Handle} {a b : List UInt8} (h1 : Wrote H0 H1 h a)
    (h2 : Wrote H1 H2 h b) : Wrote H0 H2 h (a ++ b) := by
  obtain ⟨hopen, evs, hlog, honly, hwr⟩ := h1
  obtain ⟨hopen', evs', hlog', honly', hwr'⟩ := h2
  exact ⟨fun h' => (hopen' h').trans (hopen h'), evs ++ evs', by rw [hlog', hlog, List.append_assoc],
    honly.append honly', by rw [written_append, hwr, hwr']⟩

theorem Wrote.failed {H0 H1 H2 : Host} {h : Handle} {a b : List UInt8} {e : IoError} (h1 : Wrote H0 H1 h a)
    (h2 : Failed H1 H2 h b e) : Failed H0 H2 h (a ++ b) e := by
  obtain ⟨hopen, evs, hlog, honly, hwr⟩ := h1
  obtain ⟨hopen', evs', hlog', honly', hwr'⟩ := h2
  exact ⟨fun h' => (hopen' h').trans (hopen h'), evs ++ evs', by simp [hlog', hlog],
    honly.append honly', by rw [written_append, hwr, hwr']⟩

/-- What writes that were offered the bytes `xs` made of the host `H`: with the result `n`, the first `n` bytes
are accepted; with an error of `errs`, a proper prefix, then the write that failed. -/
inductive HostWrote (errs : List IoError) (h : Handle) (H H' : Host) (xs : List UInt8) :
    Except ErrName (BitVec 64) → Prop
  | ok {n : BitVec 64} (ops : H'.ops = H.ops) (le : n.toNat ≤ xs.length) (wrote : Wrote H H' h (xs.take n.toNat)) :
      HostWrote errs h H H' xs (.ok n)
  | error {e : IoError} {i : Nat} (ops : H'.ops = H.ops) (mem : e ∈ errs) (lt : i < xs.length)
      (failed : Failed H H' h (xs.take i) e) : HostWrote errs h H H' xs (.error (writeErrName e))

/-- The host `H` meets ENV-01's contract, and the handle `h` is open. -/
@[fsym_atom] def openHost (errs : List IoError) (h : Handle) (H : Host) : FAssn :=
  ⟪Contract H.ops errs ∧ H.ops.isOpen H.env h = true⟫ ⋆ hostOwn H

namespace HostWrote

variable {errs : List IoError} {h : Handle} {H H₁ H₂ : Host} {xs : List UInt8} {i j n : BitVec 64} {en : ErrName}

@[fsym] theorem start (hj : j.toNat = 0) : HostWrote errs h H H xs (.ok j) :=
  .ok rfl (by omega) (by simpa [hj] using Wrote.none H h)

@[fsym] theorem next (h₁ : HostWrote errs h H H₁ xs (.ok i)) (h₂ : HostWrote errs h H₁ H₂ (xs.drop i.toNat) (.ok n))
    (hj : j.toNat = i.toNat + n.toNat) : HostWrote errs h H H₂ xs (.ok j) := by
  obtain ⟨o₁, l₁, w₁⟩ := h₁
  obtain ⟨o₂, l₂, w₂⟩ := h₂
  simp at l₂
  exact .ok (o₂.trans o₁) (by omega) (by rw [hj, List.take_add]; exact w₁.append w₂)

@[fsym] theorem fails (h₁ : HostWrote errs h H H₁ xs (.ok i))
    (h₂ : HostWrote errs h H₁ H₂ (xs.drop i.toNat) (.error en)) : HostWrote errs h H H₂ xs (.error en) := by
  obtain ⟨o₁, l₁, w₁⟩ := h₁
  obtain _ | @⟨_, k, o₂, m, l₂, f⟩ := h₂
  simp at l₂
  exact .error (o₂.trans o₁) m (i := i.toNat + k) (by omega) (by rw [List.take_add]; exact w₁.failed f)

/-- One write of the host that accepted `n` of the `c` offered bytes. -/
@[fsym] theorem one {q : Ptr} {c : Nat} (hc : Contract H.ops errs) (ho : H.ops.isOpen H.env h = true)
    (hr : (H.ops.write H.env h (offered xs q q c)).1 = .ok n.toNat) (hn : n.toNat ≤ c) (hl : c ≤ xs.length) :
    HostWrote errs h H (H.afterWrite h (offered xs q q c)).2 xs (.ok n) := by
  refine .ok (by simp) (by omega) ⟨fun h' => ?_, [.wrote h ((offered xs q q c).take n.toNat)],
    Host.afterWrite_log_ok hr, fun ev hev => ⟨_, List.mem_singleton.mp hev⟩, ?_⟩
  · rw [Host.afterWrite_ops, Host.afterWrite_isOpen hc ho]
  · simp [written, Env.offered, List.take_take, Nat.min_eq_left hn]

/-- One write of the host that failed. -/
@[fsym] theorem oneFails {q : Ptr} {c : Nat} {e : IoError} (hc : Contract H.ops errs)
    (ho : H.ops.isOpen H.env h = true) (hr : (H.ops.write H.env h (offered xs q q c)).1 = .error e)
    (hl : 0 < xs.length) (hen : writeErrName e = en) :
    HostWrote errs h H (H.afterWrite h (offered xs q q c)).2 xs (.error en) :=
  hen ▸ .error (by simp) (hc.writeError H.env h _ e _ ho (by rw [← hr])) hl
    ⟨fun h' => by rw [Host.afterWrite_ops, Host.afterWrite_isOpen hc ho], [], by rw [Host.afterWrite_log_err hr]; simp,
      fun _ hev => by simp at hev, by simp [written]⟩

end HostWrote

/-- A write keeps the contract and the open handle. -/
theorem isOpen_afterWrite {H : Host} {errs : List IoError} {h : Handle} {b : List UInt8}
    (hc : Contract H.ops errs) (ho : H.ops.isOpen H.env h = true) :
    (H.afterWrite h b).2.ops.isOpen (H.afterWrite h b).2.env h = true := by
  rw [Host.afterWrite_ops, Host.afterWrite_isOpen hc ho, ho]

@[fsym] theorem contract_afterWrite {H : Host} {errs : List IoError} {h : Handle} {b : List UInt8}
    (hc : Contract H.ops errs) : Contract (H.afterWrite h b).2.ops errs := by rwa [Host.afterWrite_ops]

set_option linter.unusedVariables false in
/-- The loop repeats only `EINTR`, which no modelled answer is: one iteration. -/
@[fsym_inv] def _root_.EnvStd15.posix_write.loop9.inv (p0 : BitVec 32) (p1 : Slice) (errs : List IoError) (H : Host)
    (A S : Nat) (K : BlockKind) (bytes : List UInt8) (s : posix_writeLocals) : FAssn :=
  ⟪Contract H.ops errs ∧ H.ops.isOpen H.env p0.toNat = true⟫ ⋆ hostOwn H ⋆
    up (bytesAt p1.ptr A S K (received bytes)) ⋆ plain

set_option linter.unusedVariables false in
@[fsym_inv] def _root_.EnvStd15.posix_write.loop9.meas (s : posix_writeLocals) : Nat := 0

/-- What the write returns, and the host after it. -/
@[fsym_inv] def _root_.EnvStd15.posix_write.loop9.post (p0 : BitVec 32) (p1 : Slice) (errs : List IoError) (H : Host)
    (A S : Nat) (K : BlockKind) (bytes : List UInt8) (r : posix_writeExit × posix_writeLocals) : FAssn :=
  FAssn.ex fun v : Except ErrName (BitVec 64) => FAssn.ex fun H' : Host =>
    ⟪r.1 = .ret v ∧ HostWrote errs p0.toNat H H' bytes v ∧ AtMost v bytes.length ∧ SomeOf v bytes.length ∧
        Contract H'.ops errs ∧ H'.ops.isOpen H'.env p0.toNat = true⟫ ⋆
      hostOwn H' ⋆ up (bytesAt p1.ptr A S K (received bytes)) ⋆ plain

set_option maxHeartbeats 4000000 in
/-- **`fs.File.write`** offered the bytes at `s`: the host afterwards, and what the result says of it. -/
theorem fs_File_write_spec {f : fs_File} {s : Slice} {H : Host} {errs : List IoError} {A S : Nat} {K : BlockKind}
    {bytes : List UInt8} (hfd : handle? f.handle = some f.handle.toNat) (hs : s.len.toNat = bytes.length) :
    FTotalTriple (openHost errs f.handle.toNat H ⋆ up (bytesAt s.ptr A S K (bytes.map wbyte).toArray) ⋆ plain)
      (fs_File_write f s)
      (fun r => up (bytesAt s.ptr A S K (bytes.map wbyte).toArray) ⋆ plain ⋆ FAssn.ex fun H' : Host =>
        ⟪HostWrote errs f.handle.toNat H H' bytes r ∧ AtMost r bytes.length ∧ SomeOf r bytes.length⟫ ⋆
          openHost errs f.handle.toNat H') := by
  have hb : (bytes.map wbyte).toArray = received bytes := (received_eq bytes).symm
  rw [hb]
  unfold openHost
  fsym [fs_File_write, FTotalTriple.errno_ok_step errno_ok, FTotalTriple.errno_err_step errno_err]
  all_goals exact isOpen_afterWrite ‹_› ‹_›

/-- **`fs.File.close`** of the open handle. -/
theorem fs_File_close_spec {f : fs_File} {H : Host} {errs : List IoError} (hfd : handle? f.handle = some f.handle.toNat) :
    FTotalTriple (openHost errs f.handle.toNat H) (fs_File_close f)
      (fun _ => ⟪H.ops.isOpen H.env f.handle.toNat = true⟫ ⋆ hostOwn (H.afterClose f.handle.toNat)) := by
  unfold openHost
  fsym [fs_File_close, FTotalTriple.errno_ok_step errno_ok, FTotalTriple.errno_err_step errno_err]

end EnvStd15.Proofs
