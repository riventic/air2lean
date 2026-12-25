import ZigLean.Env.Linux
import ZigLean.Sep.Fsym.AutoAll
import EnvStdIo
import EnvStdA64v15.Gen

/-!
# E03: proofs about translated std I/O over the ENV-03 primitives

`EnvStdA64v15.Gen` is `std_io15.zig`'s `writeAllClose` and `readAllClose` with std's
`fs.File.writeAll`/`write`/`close`/`readAll`/`read` and `posix.write`/`read`/`close`/`errno`,
translated from AIR by `translate.sh` with only `os.linux.{read,write,close}` bound
(`registry/`, ZigLean/Env/Linux.lean). No std function is modelled by hand: every theorem below is
about generated code, under the ENV-01 contract of the installed operations and the ENV-03 binding of
the three primitives. This file, for the Zig 0.15.2 translation on x86_64-linux, is the written one;
its instances for the other translations of `std_io15.zig` are the same text with their names
(`scripts/fixtures.py instance`, `check.sh`). Zig 0.16.0's and 0.17.1's `posix.read` and
`Io.Threaded.closeFd` are proved in `ReadClose/`.

The statements are total triples of the full-state logic over the host fragment `hostOwn H`
(`docs/sep-full-state.md` §Environment fragments), for every installed host `H` that meets
ENV-01's contract. `fsym` walks the generated code with the library's host rules
(`ZigLean/Sep/Os/EnvHost.lean`: one case per answer of the host) and this program's
`posix.errno` facts (`errno_ok`, `errno_err`). What a loop of requests leaves of the host is
`EnvStdIo.lean`'s (`Wrote`, `Failed`, `Got`).
-/

namespace EnvStdA64v15.Proofs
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

/-- The handle that the descriptor names, as the host rules write it. -/
theorem handle_eq {fd : BitVec 32} {h : Handle} (hfd : handle? fd = some h) : h = fd.toNat := by
  unfold handle? at hfd; split at hfd <;> simp_all

/-! ## The loops

P09 debt: no generator family covers a retry loop (`posix.write` and `posix.read` repeat only at
`EINTR`, which no modelled answer is), and the offer family, which covers a loop whose index moves by
a call's result (`writeAll`), has no measure, while the proofs here are of termination too; a loop
that fills a buffer by a call's result (`readAll`) is in no family. So their invariants, measures and
exit posts are written here. The host is asked for at most `max_count` (`0x7ffff000`) bytes per
request. -/

set_option linter.unusedVariables false in
@[fsym_inv] def _root_.EnvStdA64v15.posix_write.loop9.inv (p0 : BitVec 32) (p1 : Slice) (H : Host)
    (q : Ptr) (A S : Nat) (K : BlockKind) (buf : List UInt8) (s : posix_writeLocals) : FAssn :=
  (hostOwn H ⋆ up (bytesAt q A S K (received buf))) ⋆ plain

set_option linter.unusedVariables false in
@[fsym_inv] def _root_.EnvStdA64v15.posix_write.loop9.meas (s : posix_writeLocals) : Nat := 0

/-- One write of the `c` offered bytes; the result is the answer's (`v`, by its case). -/
@[fsym_inv] def _root_.EnvStdA64v15.posix_write.loop9.post (p0 : BitVec 32) (p1 : Slice) (H : Host)
    (q : Ptr) (A S : Nat) (K : BlockKind) (buf : List UInt8)
    (r : posix_writeExit × posix_writeLocals) : FAssn :=
  FAssn.ex fun c : Nat => FAssn.ex fun v : Except ErrName (BitVec 64) =>
    ⟪c = min 0x7ffff000 p1.len.toNat ∧ r.1 = .ret v ∧
      (match v with
       | .ok x => (H.ops.write H.env p0.toNat (offered buf q p1.ptr c)).1 = .ok x.toNat ∧
           0 < x.toNat ∧ x.toNat ≤ c
       | .error en => ∃ e, (H.ops.write H.env p0.toNat (offered buf q p1.ptr c)).1 = .error e ∧
           en = writeErrName e)⟫ ⋆
      ((hostOwn (H.afterWrite p0.toNat (offered buf q p1.ptr c)).2 ⋆
        up (bytesAt q A S K (received buf))) ⋆ plain)

/-- The first `index` bytes were accepted. -/
@[fsym_inv] def _root_.EnvStdA64v15.fs_File_writeAll.loop5.inv (p0 : fs_File) (p1 : Slice)
    (H0 : Host) (errs : List IoError) (q : Ptr) (A S : Nat) (K : BlockKind) (buf : List UInt8)
    (s : fs_File_writeAllLocals) : FAssn :=
  FAssn.ex fun H : Host =>
    ⟪H.ops = H0.ops ∧ Contract H.ops errs ∧ H.ops.isOpen H.env p0.handle.toNat = true ∧
      p1.len.toNat = buf.length ∧ s.index.toNat ≤ buf.length ∧
      Wrote H0 H p0.handle.toNat (buf.take s.index.toNat)⟫ ⋆
      ((hostOwn H ⋆ up (bytesAt q A S K (received buf))) ⋆ plain)

@[fsym_inv] def _root_.EnvStdA64v15.fs_File_writeAll.loop5.meas (p1 : Slice)
    (s : fs_File_writeAllLocals) : Nat :=
  p1.len.toNat - s.index.toNat

set_option linter.unusedVariables false in
/-- Every byte accepted, or the first error after a proper prefix. -/
@[fsym_inv] def _root_.EnvStdA64v15.fs_File_writeAll.loop5.post (p0 : fs_File) (p1 : Slice)
    (H0 : Host) (errs : List IoError) (q : Ptr) (A S : Nat) (K : BlockKind) (buf : List UInt8)
    (r : fs_File_writeAllExit × fs_File_writeAllLocals) : FAssn :=
  FAssn.ex fun H : Host =>
    ⟪H.ops = H0.ops ∧ H.ops.isOpen H.env p0.handle.toNat = true ∧
      (match r.1 with
       | .br4 => Wrote H0 H p0.handle.toNat buf
       | .ret (.error en) => ∃ e i, en = writeErrName e ∧ e ∈ errs ∧ i < buf.length ∧
           Failed H0 H p0.handle.toNat (buf.take i) e
       | _ => False)⟫ ⋆
      ((hostOwn H ⋆ up (bytesAt q A S K (received buf))) ⋆ plain)

set_option linter.unusedVariables false in
@[fsym_inv] def _root_.EnvStdA64v15.posix_read.loop9.inv (p0 : BitVec 32) (p1 : Slice) (H : Host)
    (q : Ptr) (A S : Nat) (K : BlockKind) (cs : Array Byte) (s : posix_readLocals) : FAssn :=
  (hostOwn H ⋆ up (bytesAt q A S K cs)) ⋆ plain

set_option linter.unusedVariables false in
@[fsym_inv] def _root_.EnvStdA64v15.posix_read.loop9.meas (s : posix_readLocals) : Nat := 0

/-- One read of at most `c` bytes; the result is the answer's (`v`, by its case). -/
@[fsym_inv] def _root_.EnvStdA64v15.posix_read.loop9.post (p0 : BitVec 32) (p1 : Slice) (H : Host)
    (q : Ptr) (A S : Nat) (K : BlockKind) (cs : Array Byte)
    (r : posix_readExit × posix_readLocals) : FAssn :=
  FAssn.ex fun c : Nat => FAssn.ex fun v : Except ErrName (BitVec 64) =>
    ⟪c = min 0x7ffff000 p1.len.toNat ∧ r.1 = .ret v ∧
      (match v with
       | .ok x => ∃ bytes, (H.afterRead p0.toNat c).1 = .ok bytes ∧ bytes.length = x.toNat ∧
           x.toNat ≤ c
       | .error en => ∃ e, (H.afterRead p0.toNat c).1 = .error e ∧ en = readErrName e)⟫ ⋆
      ((hostOwn (H.afterRead p0.toNat c).2 ⋆ up (bytesAt q A S K
        (writeBytes cs (p1.ptr.off - q.off).toNat
          (received (readGot (H.afterRead p0.toNat c).1))))) ⋆ plain)

/-- The first `index` bytes were received and stored. -/
@[fsym_inv] def _root_.EnvStdA64v15.fs_File_readAll.loop5.inv (p0 : fs_File) (p1 : Slice)
    (H0 : Host) (errs : List IoError) (q : Ptr) (A S : Nat) (K : BlockKind) (bs : Array Byte)
    (s : fs_File_readAllLocals) : FAssn :=
  FAssn.ex fun H : Host => FAssn.ex fun cs : Array Byte =>
    ⟪H.ops = H0.ops ∧ Contract H.ops errs ∧ H.ops.isOpen H.env p0.handle.toNat = true ∧
      cs.size = bs.size ∧ s.index.toNat ≤ p1.len.toNat ∧
      Got H0 H p0.handle.toNat bs cs s.index.toNat []⟫ ⋆
      ((hostOwn H ⋆ up (bytesAt q A S K cs)) ⋆ plain)

@[fsym_inv] def _root_.EnvStdA64v15.fs_File_readAll.loop5.meas (p1 : Slice)
    (s : fs_File_readAllLocals) : Nat :=
  p1.len.toNat - s.index.toNat

/-- The buffer full, the end of the input before that, or the first error before that. -/
@[fsym_inv] def _root_.EnvStdA64v15.fs_File_readAll.loop5.post (p0 : fs_File) (p1 : Slice)
    (H0 : Host) (errs : List IoError) (q : Ptr) (A S : Nat) (K : BlockKind) (bs : Array Byte)
    (r : fs_File_readAllExit × fs_File_readAllLocals) : FAssn :=
  FAssn.ex fun H : Host => FAssn.ex fun cs : Array Byte =>
    ⟪H.ops = H0.ops ∧ H.ops.isOpen H.env p0.handle.toNat = true ∧
      (match r.1 with
       | .br4 => GotAll H0 H p0.handle.toNat bs cs r.2.index.toNat p1.len.toNat
       | .ret (.error en) => ∃ e i, en = readErrName e ∧ e ∈ errs ∧ i < p1.len.toNat ∧
           Got H0 H p0.handle.toNat bs cs i [.failed p0.handle.toNat e]
       | _ => False)⟫ ⋆
      ((hostOwn H ⋆ up (bytesAt q A S K cs)) ⋆ plain)

/-! ## The translated client `writeAllClose` -/

set_option maxHeartbeats 4000000 in
/-- **`writeAllClose`, exactly**: the host `H1` after the writes (every byte accepted, or the
first error after a proper prefix), then the handle's close. -/
theorem writeAllClose_exact {H : Host} {errs : List IoError} (hC : Contract H.ops errs)
    {fd : BitVec 32} {h : Handle} {q : Ptr} {A S : Nat} {K : BlockKind} {buf : List UInt8}
    {len : BitVec 64} (hfd : handle? fd = some h) (ho : H.ops.isOpen H.env h = true)
    (hl : len.toNat = buf.length) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K (received buf)) ⋆ plain)
      (writeAllClose ⟨fd⟩ ⟨q, len⟩)
      (fun r => FAssn.ex fun H1 : Host =>
        ⟪H1.ops = H.ops ∧ H1.ops.isOpen H1.env h = true ∧
          (match r with
           | .ok () => Wrote H H1 h buf
           | .error en => ∃ e i, en = writeErrName e ∧ e ∈ errs ∧ i < buf.length ∧
               Failed H H1 h (buf.take i) e)⟫ ⋆
        (hostOwn (H1.afterClose h) ⋆ up (bytesAt q A S K (received buf)) ⋆ plain)) := by
  obtain rfl := handle_eq hfd
  fsym [FTotalTriple.errno_ok_step errno_ok, FTotalTriple.errno_err_step errno_err]
  all_goals first
    | exact Wrote.refl _ _ (by simp)
    | exact ⟨_, by assumption, by rfl⟩
    | exact isOpen_afterWrite (errs := errs) (by assumption) (by assumption)
    | exact Wrote.step (errs := errs) (by assumption) (by assumption) (by assumption)
        (by assumption) (by simp only [Ptr.elem, Ptr.add_off]; omega) (by assumption)
        (by assumption)
    | exact Wrote.failPost (errs := errs) (by assumption) (by assumption) (by assumption)
        (by assumption) (by simp only [fsym_arith] at *; omega)
    | exact Wrote.of_take (by assumption) (by simp only [fsym_arith] at *; omega)
    | exact ⟨_, _, rfl, by assumption, by assumption, by assumption⟩

/-- **`writeAllClose` (std `fs.File.writeAll` + `fs.File.close`, translated from AIR).**
On an open descriptor whose buffer bytes are owned, under the ENV-01 contract of the installed
operations: the generated code never faults and terminates; it either writes the whole buffer
(the `wrote` events concatenate to it) or returns the first error, mapped to its Zig error name,
after a proper prefix; on both paths the handle is closed exactly once, last, and is then no longer
open, other handles are unchanged, and the buffer is unchanged. -/
theorem writeAllClose_spec {H : Host} {errs : List IoError} (hC : Contract H.ops errs)
    {fd : BitVec 32} {h : Handle} {q : Ptr} {A S : Nat} {K : BlockKind} {buf : List UInt8}
    {len : BitVec 64} (hfd : handle? fd = some h) (ho : H.ops.isOpen H.env h = true)
    (hl : len.toNat = buf.length) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K (received buf)) ⋆ plain)
      (writeAllClose ⟨fd⟩ ⟨q, len⟩)
      (fun r => FAssn.ex fun H' : Host =>
        ⟪H'.ops = H.ops ∧ H'.ops.isOpen H'.env h = false ∧
          (∀ h', h' ≠ h → H'.ops.isOpen H'.env h' = H.ops.isOpen H.env h') ∧
          ∃ evs, H'.log = H.log ++ evs ++ [.closed h] ∧ Event.closed h ∉ evs ∧
            ((r = .ok () ∧ OnlyWrites h evs ∧ written evs = buf) ∨
             (∃ e pre rest, r = .error (writeErrName e) ∧ e ∈ errs ∧
                evs = pre ++ [.failed h e] ∧ OnlyWrites h pre ∧ written pre ++ rest = buf ∧
                rest ≠ []))⟫ ⋆
        (hostOwn H' ⋆ up (bytesAt q A S K (received buf)) ⋆ plain)) := by
  refine (writeAllClose_exact hC hfd ho hl).post fun r res hq => ?_
  obtain ⟨H1, hq⟩ := hq
  obtain ⟨⟨hops, ho1, hr⟩, hq⟩ := sep_lift.mp hq
  refine ⟨_, sep_lift.mpr ⟨?_, hq⟩⟩
  have hC1 : Contract H1.ops errs := hops ▸ hC
  have hopen : ∀ h', H1.ops.isOpen H1.env h' = H.ops.isOpen H.env h' := by
    rcases r with en | ⟨⟩
    · obtain ⟨_, _, _, _, _, hf⟩ := hr
      exact hf.isOpen
    · exact hr.isOpen
  obtain ⟨hcl, hframe⟩ := afterClose_isOpen hC1 ho1 hopen
  refine ⟨hops, hcl, hframe, ?_⟩
  rcases r with en | ⟨⟩
  · obtain ⟨e, i, rfl, he, hi, _, pre, hlog, honly, hw⟩ := hr
    refine ⟨pre ++ [.failed h e], by simp [Host.afterClose, hlog], ?_,
      .inr ⟨e, pre, buf.drop i, rfl, he, rfl, honly, ?_, ?_⟩⟩
    · intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact honly.not_closed hm
      · simp at hm
    · rw [hw, List.take_append_drop]
    · simp; omega
  · obtain ⟨_, evs, hlog, honly, hw⟩ := hr
    exact ⟨evs, by simp [Host.afterClose, hlog], honly.not_closed, .inl ⟨rfl, honly, hw⟩⟩

/-! ## The translated client `readAllClose` -/

set_option maxHeartbeats 4000000 in
/-- **`readAllClose`, exactly**: the host `H1` after the reads and the buffer `cs` they leave (full,
or short at the end of the input or at the first error), then the handle's close. -/
theorem readAllClose_exact {H : Host} {errs : List IoError} (hC : Contract H.ops errs)
    {fd : BitVec 32} {h : Handle} {q : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte}
    {len : BitVec 64} (hfd : handle? fd = some h) (ho : H.ops.isOpen H.env h = true)
    (hl : len.toNat ≤ bs.size) (hK : K ≠ .constGlobal) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K bs) ⋆ plain) (readAllClose ⟨fd⟩ ⟨q, len⟩)
      (fun r => FAssn.ex fun H1 : Host => FAssn.ex fun cs : Array Byte =>
        ⟪H1.ops = H.ops ∧ H1.ops.isOpen H1.env h = true ∧
          (match r with
           | .ok n => GotAll H H1 h bs cs n.toNat len.toNat
           | .error en => ∃ e i, en = readErrName e ∧ e ∈ errs ∧ i < len.toNat ∧
               Got H H1 h bs cs i [.failed h e])⟫ ⋆
        (hostOwn (H1.afterClose h) ⋆ up (bytesAt q A S K cs) ⋆ plain)) := by
  obtain rfl := handle_eq hfd
  fsym [FTotalTriple.errno_ok_step errno_ok, FTotalTriple.errno_err_step errno_err]
  all_goals first
    | exact Got.refl _ _ (by simp)
    | exact ⟨_, by assumption, by rfl⟩
    | exact ⟨_, by assumption, by simp only [fsym_arith] at *; omega,
        by simp only [fsym_arith] at *; omega⟩
    | exact isOpen_afterRead (errs := errs) (by assumption) (by assumption)
    | exact (size_afterRead (by assumption) (by omega)).trans (by assumption)
    | exact Got.step (errs := errs) (by assumption) (by assumption) (by assumption)
        (by assumption) (by bv_omega) (by omega) (by omega) (by omega)
    | exact Got.failPost (errs := errs) (by assumption) (by assumption) (by assumption)
        (by assumption) (by omega) (toNat_lt_of_bne (by assumption) (by assumption))
    | exact Or.inr ⟨toNat_lt_of_bne (by assumption) (by assumption),
        Got.eof (errs := errs) (by assumption) (by assumption) (by assumption)
          (by assumption) (by bv_omega) (by omega)⟩
    | exact Or.inl ⟨toNat_eq_of_not_bne (by assumption), by assumption⟩
    | (split <;> first | assumption | exact (by assumption : False).elim)

/-- **`readAllClose` (std `fs.File.readAll` + `fs.File.close`, translated from AIR).**
On an open descriptor and a writable buffer of at least `len` bytes, under the ENV-01 contract of the
installed operations: the generated code never faults and terminates. `got` are the bytes that the
reads received, in order; they are at the buffer's start and the rest of the buffer is unchanged. The
result is their number, which is `len`, or less when the last read met the end of the input; or it is
the first read error, under its Zig error name, after fewer than `len` bytes. On every path the
handle is closed exactly once, last, and is then no longer open, and other handles are unchanged. -/
theorem readAllClose_spec {H : Host} {errs : List IoError} (hC : Contract H.ops errs)
    {fd : BitVec 32} {h : Handle} {q : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte}
    {len : BitVec 64} (hfd : handle? fd = some h) (ho : H.ops.isOpen H.env h = true)
    (hl : len.toNat ≤ bs.size) (hK : K ≠ .constGlobal) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K bs) ⋆ plain) (readAllClose ⟨fd⟩ ⟨q, len⟩)
      (fun r => FAssn.ex fun H' : Host => FAssn.ex fun got : List UInt8 =>
        ⟪H'.ops = H.ops ∧ H'.ops.isOpen H'.env h = false ∧
          (∀ h', h' ≠ h → H'.ops.isOpen H'.env h' = H.ops.isOpen H.env h') ∧
          ∃ evs last, H'.log = H.log ++ evs ++ last ++ [.closed h] ∧ OnlyReads h evs ∧
            readBytes evs = got ∧
            ((r = .ok (BitVec.ofNat 64 got.length) ∧ got.length = len.toNat ∧ last = []) ∨
             (r = .ok (BitVec.ofNat 64 got.length) ∧ got.length < len.toNat ∧
                last = [.received h []]) ∨
             (∃ e, r = .error (readErrName e) ∧ e ∈ errs ∧ got.length < len.toNat ∧
                last = [.failed h e]))⟫ ⋆
        (hostOwn H' ⋆ up (bytesAt q A S K (writeBytes bs 0 (received got))) ⋆ plain)) := by
  refine (readAllClose_exact hC hfd ho hl hK).post fun r res hq => ?_
  obtain ⟨H1, cs, hq⟩ := hq
  obtain ⟨⟨hops, ho1, hr⟩, hq⟩ := sep_lift.mp hq
  have hg : ∃ i last, Got H H1 h bs cs i last ∧
      ((r = .ok (BitVec.ofNat 64 i) ∧ i = len.toNat ∧ last = []) ∨
       (r = .ok (BitVec.ofNat 64 i) ∧ i < len.toNat ∧ last = [.received h []]) ∨
       (∃ e, r = .error (readErrName e) ∧ e ∈ errs ∧ i < len.toNat ∧ last = [.failed h e])) := by
    rcases r with en | n
    · obtain ⟨e, i, rfl, he, hi, hg⟩ := hr
      exact ⟨i, _, hg, .inr (.inr ⟨e, rfl, he, hi, rfl⟩)⟩
    · rcases hr with ⟨hi, hg⟩ | ⟨hi, hg⟩
      · exact ⟨_, _, hg, .inl ⟨by simp, hi, rfl⟩⟩
      · exact ⟨_, _, hg, .inr (.inl ⟨by simp, hi, rfl⟩)⟩
  obtain ⟨i, last, ⟨hopen, evs, hlog, honly, rfl, rfl⟩, hres⟩ := hg
  obtain ⟨hcl, hframe⟩ := afterClose_isOpen (hops ▸ hC : Contract H1.ops errs) ho1 hopen
  exact ⟨H1.afterClose h, readBytes evs, sep_lift.mpr ⟨⟨hops, hcl, hframe, evs, last,
    by simp [Host.afterClose, hlog], honly, rfl, hres⟩, hq⟩⟩

/-! ## Any contracted environment, and scripted runs -/

/-- `writeAllClose_spec` for operations over any state type, installed through `Ops.replay`. -/
theorem writeAllClose_spec_replay {σ : Type} {ops : Ops σ} {s0 : σ} {H : Host}
    {errs : List IoError} (hc : Contract ops errs) (hm : H.ops = ops.replay s0) {fd : BitVec 32}
    {h : Handle} {q : Ptr} {A S : Nat} {K : BlockKind} {buf : List UInt8} {len : BitVec 64}
    (hfd : handle? fd = some h) (ho : H.ops.isOpen H.env h = true)
    (hl : len.toNat = buf.length) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt q A S K (received buf)) ⋆ plain)
      (writeAllClose ⟨fd⟩ ⟨q, len⟩)
      (fun r => FAssn.ex fun H' : Host =>
        ⟪H'.ops = H.ops ∧ H'.ops.isOpen H'.env h = false ∧
          (∀ h', h' ≠ h → H'.ops.isOpen H'.env h' = H.ops.isOpen H.env h') ∧
          ∃ evs, H'.log = H.log ++ evs ++ [.closed h] ∧ Event.closed h ∉ evs ∧
            ((r = .ok () ∧ OnlyWrites h evs ∧ written evs = buf) ∨
             (∃ e pre rest, r = .error (writeErrName e) ∧ e ∈ errs ∧
                evs = pre ++ [.failed h e] ∧ OnlyWrites h pre ∧ written pre ++ rest = buf ∧
                rest ≠ []))⟫ ⋆
        (hostOwn H' ⋆ up (bytesAt q A S K (received buf)) ⋆ plain)) :=
  writeAllClose_spec (hm ▸ hc.replay s0) hfd ho hl

-- Partial writes are retried until every byte is accepted; the handle is closed once.
#guard demoRun 10 (writeAllClose ⟨3⟩ demoSlice) ==
  some (.ok (), [.wrote 3 [1, 2], .wrote 3 [3, 4], .wrote 3 [5], .closed 3], some [1, 2, 3, 4, 5])
-- The first error stops the loop after a proper prefix; the handle is still closed once.
#guard demoRun 1 (writeAllClose ⟨3⟩ demoSlice) ==
  some (.error "BrokenPipe", [.wrote 3 [1, 2], .failed 3 .brokenPipe, .closed 3],
    some [1, 2, 3, 4, 5])
-- Short reads are repeated until the buffer is full.
#guard demoRun 10 (readAllClose ⟨3⟩ demoSlice) ==
  some (.ok 5, [.received 3 [7, 7], .received 3 [7, 7], .received 3 [7], .closed 3],
    some [7, 7, 7, 7, 7])
-- The end of the input stops the loop; the rest of the buffer keeps its bytes.
#guard demoRun 1 (readAllClose ⟨3⟩ demoSlice) ==
  some (.ok 2, [.received 3 [7, 7], .received 3 [], .closed 3], some [7, 7, 3, 4, 5])

/-- **The hypotheses of `writeAllClose_spec` hold together**: the scripted host meets ENV-01's contract
(`scripted_contract`), descriptor 3 is open on it, and the start memory `demoMem n` holds the
precondition, so the client's run from there returns with the specified result and log. -/
theorem writeAllClose_start (n : Nat) :
    ∃ r m, (writeAllClose ⟨3⟩ demoSlice).run (demoMem n) = pure (r, m) ∧
      m.host.ops.isOpen m.host.env 3 = false ∧
      ∃ evs, m.host.log = evs ++ [.closed 3] ∧ Event.closed 3 ∉ evs ∧
        ((r = .ok () ∧ OnlyWrites 3 evs ∧ written evs = demoBuf) ∨
         (∃ pre rest, r = .error "BrokenPipe" ∧ evs = pre ++ [.failed 3 .brokenPipe] ∧
            OnlyWrites 3 pre ∧ written pre ++ rest = demoBuf ∧ rest ≠ [])) := by
  obtain ⟨_, r, m, s, sF, hrun, hh, H', hq⟩ := runs_demoMem (c := writeAllClose ⟨3⟩ demoSlice) n
    fun _ => writeAllClose_spec (scripted_contract n) (h := 3) rfl rfl rfl
  obtain ⟨⟨-, hcl, -, evs, hlog, hnc, hres⟩, hq⟩ := sep_lift.mp hq
  obtain rfl : m.host = H' := hh.env hq
  refine ⟨r, m, hrun, hcl, evs, by simpa [demoHost] using hlog, hnc, hres.imp_right ?_⟩
  rintro ⟨e, pre, rest, rfl, he, rfl, hrest⟩
  obtain rfl : e = .brokenPipe := by simpa using he
  exact ⟨pre, rest, rfl, rfl, hrest⟩

/-- **The hypotheses of `readAllClose_spec` hold together**: the same for the read client. (The
contract allows the host's one error, `brokenPipe`, to a read too; `posix.read` reports it as
`error.Unexpected`.) -/
theorem readAllClose_start (n : Nat) :
    ∃ r m, (readAllClose ⟨3⟩ demoSlice).run (demoMem n) = pure (r, m) ∧
      m.host.ops.isOpen m.host.env 3 = false ∧
      ∃ evs last, m.host.log = evs ++ last ++ [.closed 3] ∧ OnlyReads 3 evs ∧
        ((r = .ok (BitVec.ofNat 64 (readBytes evs).length) ∧ (readBytes evs).length = 5 ∧
            last = []) ∨
         (r = .ok (BitVec.ofNat 64 (readBytes evs).length) ∧ (readBytes evs).length < 5 ∧
            last = [.received 3 []]) ∨
         (r = .error "Unexpected" ∧ (readBytes evs).length < 5 ∧
            last = [.failed 3 .brokenPipe])) := by
  obtain ⟨_, r, m, s, sF, hrun, hh, H', got, hq⟩ := runs_demoMem (c := readAllClose ⟨3⟩ demoSlice) n
    fun _ => readAllClose_spec (scripted_contract n) (h := 3) rfl rfl
      (by rw [received_size]; decide) (by decide)
  obtain ⟨⟨-, hcl, -, evs, last, hlog, honly, rfl, hres⟩, hq⟩ := sep_lift.mp hq
  obtain rfl : m.host = H' := hh.env hq
  refine ⟨r, m, hrun, hcl, evs, last, by simpa [demoHost] using hlog, honly,
    hres.imp_right (Or.imp_right ?_)⟩
  rintro ⟨e, rfl, he, hlt, rfl⟩
  obtain rfl : e = .brokenPipe := by simpa using he
  exact ⟨rfl, hlt, rfl⟩

end EnvStdA64v15.Proofs
