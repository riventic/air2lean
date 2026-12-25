import ZigLean.Env.Linux
import ZigLean.Sep.Fsym.AutoAll
import EnvStdIo
import EnvStd15.Gen

/-!
# E03: proofs about translated std I/O over the ENV-03 primitives

`EnvStd15.Gen` is Zig 0.15.2's `fs.File.writeAll`/`write`/`close`/`readAll`/`read` and
`posix.write`/`read`/`close`/`errno`, translated from AIR by `translate.sh` with only
`os.linux.{read,write,close}` bound (`registry/std15.json`, ZigLean/Env/Linux.lean). No std
function is modelled by hand: every theorem below is about generated code, under the ENV-01
contract of the installed operations and the ENV-03 binding of the three primitives. Zig 0.16.0's
and 0.17.1's `posix.read` and `Io.Threaded.closeFd` are proved in `ReadClose/`.

The statements are total triples of the full-state logic over the host fragment `hostOwn H`
(`docs/sep-full-state.md` §Environment fragments), for every installed host `H` that meets
ENV-01's contract. `fsym` walks the generated code with the library's host rules
(`ZigLean/Sep/Os/EnvHost.lean`: one case per answer of the host) and this program's
`posix.errno` facts (`errno_ok`, `errno_err`).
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
def writeErrName : IoError → ErrName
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

theorem Wrote.refl (H : Host) (h : Handle) {out : List UInt8} (hout : out = []) :
    Wrote H H h out :=
  ⟨fun _ => rfl, [], by simp, fun _ hev => by simp at hev, by simp [hout, written]⟩

/-- A write that accepted `n` bytes from `p` on: the index moves to `j = i + n`. -/
theorem Wrote.step {H0 H : Host} {errs : List IoError} {h : Handle} {buf : List UInt8}
    {p q : Ptr} {i j c n : Nat} (hw : Wrote H0 H h (buf.take i)) (hc : Contract H.ops errs)
    (ho : H.ops.isOpen H.env h = true) (hr : (H.ops.write H.env h (offered buf q p c)).1 = .ok n)
    (hp : (p.off - q.off).toNat = i) (hn : n ≤ c) (hj : j = i + n) :
    Wrote H0 (H.afterWrite h (offered buf q p c)).2 h (buf.take j) := by
  obtain ⟨hopen, evs, hlog, honly, hwr⟩ := hw
  refine ⟨fun h' => ?_, evs ++ [.wrote h ((offered buf q p c).take n)], ?_, honly.append ?_, ?_⟩
  · simp only [Host.afterWrite_ops]
    rw [Host.afterWrite_isOpen hc ho, hopen]
  · rw [Host.afterWrite_log_ok hr, hlog, List.append_assoc]
  · intro ev hev
    simp only [List.mem_singleton] at hev
    exact ⟨_, hev⟩
  · rw [written_append, hwr, hj, List.take_add]
    simp [written, Env.offered, hp, List.take_take, Nat.min_eq_left hn]

/-- A write that failed with `e`. -/
theorem Wrote.fail {H0 H : Host} {errs : List IoError} {h : Handle} {out b : List UInt8}
    {e : IoError} (hw : Wrote H0 H h out) (hc : Contract H.ops errs)
    (ho : H.ops.isOpen H.env h = true) (hr : (H.ops.write H.env h b).1 = .error e) :
    e ∈ errs ∧ Failed H0 (H.afterWrite h b).2 h out e := by
  obtain ⟨hopen, evs, hlog, honly, hwr⟩ := hw
  refine ⟨hc.writeError H.env h b e _ ho (by rw [← hr]), fun h' => ?_, evs, ?_, honly, hwr⟩
  · simp only [Host.afterWrite_ops]
    rw [Host.afterWrite_isOpen hc ho, hopen]
  · rw [Host.afterWrite_log_err hr, hlog, List.append_assoc]

/-- The first error after `i < buf.length` accepted bytes, in `writeAll`'s exit form. -/
theorem Wrote.failPost {H0 H : Host} {errs : List IoError} {h : Handle} {buf b : List UInt8}
    {i : Nat} {e : IoError} (hw : Wrote H0 H h (buf.take i)) (hc : Contract H.ops errs)
    (ho : H.ops.isOpen H.env h = true) (hr : (H.ops.write H.env h b).1 = .error e)
    (hi : i < buf.length) :
    ∃ e' i', writeErrName e = writeErrName e' ∧ e' ∈ errs ∧ i' < buf.length ∧
      Failed H0 (H.afterWrite h b).2 h (buf.take i') e' :=
  have hf := hw.fail hc ho hr
  ⟨e, i, rfl, hf.1, hi, hf.2⟩

theorem Wrote.of_take {H0 H : Host} {h : Handle} {buf : List UInt8} {i : Nat}
    (hw : Wrote H0 H h (buf.take i)) (hi : buf.length ≤ i) : Wrote H0 H h buf := by
  rwa [List.take_of_length_le hi] at hw

theorem isOpen_afterWrite {H : Host} {errs : List IoError} {h : Handle} {b : List UInt8}
    (hc : Contract H.ops errs) (ho : H.ops.isOpen H.env h = true) :
    (H.afterWrite h b).2.ops.isOpen (H.afterWrite h b).2.env h = true := by
  rw [Host.afterWrite_ops, Host.afterWrite_isOpen hc ho, ho]

/-! ## `posix.write`'s retry loop and `fs.File.writeAll`'s loop

P09 debt: no generator family covers a retry loop (`posix.write` repeats only at `EINTR`, which no
modelled answer is), and the offer family, which covers a loop whose index moves by a call's result
(`writeAll`), has no measure, while the proof here is of termination too. So their invariants,
measures and exit posts are written here. The host is asked for at most `max_count`
(`0x7ffff000`) bytes per write. -/

set_option linter.unusedVariables false in
@[fsym_inv] def _root_.EnvStd15.posix_write.loop9.inv (p0 : BitVec 32) (p1 : Slice) (H : Host)
    (q : Ptr) (A S : Nat) (K : BlockKind) (buf : List UInt8) (s : posix_writeLocals) : FAssn :=
  (hostOwn H ⋆ up (bytesAt q A S K (received buf))) ⋆ plain

set_option linter.unusedVariables false in
@[fsym_inv] def _root_.EnvStd15.posix_write.loop9.meas (s : posix_writeLocals) : Nat := 0

/-- One write of the `c` offered bytes; the result is the answer's (`v`, by its case). -/
@[fsym_inv] def _root_.EnvStd15.posix_write.loop9.post (p0 : BitVec 32) (p1 : Slice) (H : Host)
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
@[fsym_inv] def _root_.EnvStd15.fs_File_writeAll.loop5.inv (p0 : fs_File) (p1 : Slice)
    (H0 : Host) (errs : List IoError) (q : Ptr) (A S : Nat) (K : BlockKind) (buf : List UInt8)
    (s : fs_File_writeAllLocals) : FAssn :=
  FAssn.ex fun H : Host =>
    ⟪H.ops = H0.ops ∧ Contract H.ops errs ∧ H.ops.isOpen H.env p0.handle.toNat = true ∧
      p1.len.toNat = buf.length ∧ s.index.toNat ≤ buf.length ∧
      Wrote H0 H p0.handle.toNat (buf.take s.index.toNat)⟫ ⋆
      ((hostOwn H ⋆ up (bytesAt q A S K (received buf))) ⋆ plain)

@[fsym_inv] def _root_.EnvStd15.fs_File_writeAll.loop5.meas (p1 : Slice)
    (s : fs_File_writeAllLocals) : Nat :=
  p1.len.toNat - s.index.toNat

set_option linter.unusedVariables false in
/-- Every byte accepted, or the first error after a proper prefix. -/
@[fsym_inv] def _root_.EnvStd15.fs_File_writeAll.loop5.post (p0 : fs_File) (p1 : Slice)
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
  obtain rfl : h = fd.toNat := by
    unfold handle? at hfd; split at hfd <;> simp_all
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

/-- **`writeAllClose` (std `fs.File.writeAll` + `fs.File.close`, translated from Zig 0.15.2 AIR).**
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
  refine ⟨by simp [Host.afterClose, hops], hC1.closeReleases _ h ho1, fun h' hne => ?_, ?_⟩
  · show H1.ops.isOpen (H1.ops.close H1.env h) h' = _
    rw [hC1.closeFrame _ h h' hne, hopen]
  · rcases r with en | ⟨⟩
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

/-! ## Any contracted environment, and a scripted run -/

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

/-- A scripted host: descriptor 3 is open until closed; each write accepts at most two bytes,
or fails with `brokenPipe` once `failAfter` writes were accepted. -/
def scripted (failAfter : Nat) : Ops Hist where
  clock hist k := (hist.length, hist ++ [.clock k])
  isOpen hist h := h == 3 && !(hist.contains (.close 3))
  read hist h max := (.ok [], hist ++ [.read h max])
  write hist h bytes :=
    if (hist.filter fun r => r matches .write ..).length < failAfter then
      (.ok (min 2 bytes.length), hist ++ [.write h bytes])
    else (.error .brokenPipe, hist ++ [.write h bytes])
  close hist h := hist ++ [.close h]

/-- Five bytes at the start of a global block, and the scripted host. -/
def demoMem (failAfter : Nat) : Mem :=
  { Mem.ofGlobals .fresh [((#[1, 2, 3, 4, 5] : Array UInt8).map enc, 1, .global)] with
    host := { ops := scripted failAfter } }

def demoSlice : Slice := ⟨⟨some 0, 0⟩, 5⟩

def demoRun (failAfter : Nat) : Option (Except ErrName Unit × List Event) :=
  match (writeAllClose ⟨3⟩ demoSlice).run (demoMem failAfter) with
  | some (.ok (r, m)) => some (r, m.host.log)
  | _ => none

-- Partial writes are retried until every byte is accepted; the handle is closed once.
#guard demoRun 10 ==
  some (.ok (), [.wrote 3 [1, 2], .wrote 3 [3, 4], .wrote 3 [5], .closed 3])
-- The first error stops the loop after a proper prefix; the handle is still closed once.
#guard demoRun 1 ==
  some (.error "BrokenPipe", [.wrote 3 [1, 2], .failed 3 .brokenPipe, .closed 3])

end EnvStd15.Proofs
