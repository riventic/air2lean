import EnvStdA64v15.StdWriteSpec
import EnvStdA64v15.Inv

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
`posix.errno` facts (`EnvStdA64v15/PosixSpec.lean`). `EnvStdA64v15/StdWriteSpec.lean` has the contracts of one write,
of one read and of the close; the invariants and the measures of the loops of `writeAll` and `readAll` are generated
from them (`EnvStdA64v15/Inv.lean`). What a loop of requests leaves of the host is `EnvStdIo.lean`'s (`HostWrote`,
`HostRead`).
-/

namespace EnvStdA64v15.Proofs
open Zig Zig.Env Zig.Env.Linux Zig.FAssn EnvStdIo

/-- The handle that the descriptor names, as the host rules write it. -/
theorem handle_eq {fd : BitVec 32} {h : Handle} (hfd : handle? fd = some h) : h = fd.toNat := by
  unfold handle? at hfd; split at hfd <;> simp_all

/-! ## The translated client `writeAllClose` -/

/-- `writeAllClose` by the contracts of `fs.File.write` and `fs.File.close`; the loop's invariant and measure are
generated (`EnvStdA64v15/Inv.lean`). -/
theorem writeAllClose_host {H : Host} {errs : List IoError} {f : fs_File} {q : Ptr} {A S : Nat} {K : BlockKind}
    {buf : List UInt8} {len : BitVec 64} (hfd : handle? f.handle = some f.handle.toNat) (hl : len.toNat = buf.length) :
    FTotalTriple (openHost errs f.handle.toNat H ⋆ up (bytesAt q A S K (buf.map wbyte).toArray) ⋆ plain)
      (writeAllClose f ⟨q, len⟩)
      (fun r => FAssn.ex fun H1 : Host =>
        ⟪HostWroteAll errs f.handle.toNat H H1 buf r ∧ H1.ops.isOpen H1.env f.handle.toNat = true⟫ ⋆
          (hostOwn (H1.afterClose f.handle.toNat) ⋆ up (bytesAt q A S K (buf.map wbyte).toArray) ⋆ plain)) := by
  fsym [fs_File_write_spec (hfd := hfd), fs_File_close_spec (errs := errs) (hfd := hfd)]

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
  have hb : received buf = (buf.map wbyte).toArray := received_eq buf
  rw [hb]
  refine ((writeAllClose_host (f := ⟨fd⟩) (errs := errs) (H := H) (q := q) (A := A) (S := S) (K := K) hfd hl).pre fun _ hp => ?_).post fun r _ hq => ?_
  · exact sep_assoc' (sep_lift.mpr ⟨⟨hC, ho⟩, hp⟩)
  · obtain ⟨H1, hq⟩ := hq
    obtain ⟨⟨hw, ho1⟩, hq⟩ := sep_lift.mp hq
    refine ⟨H1, sep_lift.mpr ⟨?_, hq⟩⟩
    rcases hw with ⟨o, w⟩ | ⟨o, m, l, f⟩
    · exact ⟨o, ho1, w⟩
    · exact ⟨o, ho1, _, _, rfl, m, l, f⟩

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
/-- **`fs.File.readAll`** into the bytes at `s`, by the contract of `fs.File.read`; the loop's invariant, measure and exit
post are generated (`EnvStdA64v15/Inv.lean`). -/
theorem fs_File_readAll_spec {H : Host} {errs : List IoError} {f : fs_File} {s : Slice} {A S : Nat} {K : BlockKind}
    {xs : List Byte} (hfd : handle? f.handle = some f.handle.toNat) (hs : s.len.toNat = xs.length) (hK : K ≠ .constGlobal) :
    FTotalTriple (openHost errs f.handle.toNat H ⋆ up (bytesAt s.ptr A S K xs.toArray) ⋆ plain) (fs_File_readAll f s)
      (fun r => FAssn.ex fun H' : Host => FAssn.ex fun ys : List Byte =>
        ⟪HostReadAll errs f.handle.toNat H H' xs ys r⟫ ⋆
          openHost errs f.handle.toNat H' ⋆ up (bytesAt s.ptr A S K ys.toArray) ⋆ plain) := by
  fsym [fs_File_readAll, fs_File_read_spec (hfd := hfd) (hK := hK)]
  -- how the loop ended: the buffer is full, or a read met the end of the input
  obtain ⟨hi, rfl⟩ | ⟨hi, hr, he, -⟩ := ‹Refilled _ _ _ _ _ _›
  · exact .full ‹_› ‹_› (hi.trans hs)
  · exact .short ‹_› ‹_› (hs ▸ hi) hr he rfl

/-- `readAllClose` into the bytes `xs`, all of the buffer, by the contracts of `fs.File.readAll` and `fs.File.close`. -/
theorem readAllClose_host {H : Host} {errs : List IoError} {f : fs_File} {q : Ptr} {A S : Nat} {K : BlockKind}
    {xs : List Byte} {len : BitVec 64} (hfd : handle? f.handle = some f.handle.toNat) (hl : len.toNat = xs.length)
    (hK : K ≠ .constGlobal) :
    FTotalTriple (openHost errs f.handle.toNat H ⋆ up (bytesAt q A S K xs.toArray) ⋆ plain) (readAllClose f ⟨q, len⟩)
      (fun r => FAssn.ex fun H1 : Host => FAssn.ex fun ys : List Byte =>
        ⟪HostReadAll errs f.handle.toNat H H1 xs ys r ∧ H1.ops.isOpen H1.env f.handle.toNat = true⟫ ⋆
          hostOwn (H1.afterClose f.handle.toNat) ⋆ up (bytesAt q A S K ys.toArray) ⋆ plain) := by
  fsym [fs_File_readAll_spec (hfd := hfd) (hK := hK), fs_File_close_spec (errs := errs) (hfd := hfd)]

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
  obtain ⟨bs⟩ := bs
  -- the buffer is the `len` bytes `xs` that the reads are given and the rest `zs`
  obtain ⟨xs, zs, rfl, hx⟩ : ∃ xs zs, bs = xs ++ zs ∧ len.toNat = xs.length :=
    ⟨bs.take len.toNat, bs.drop len.toNat, by simp, by simp at hl; simp [Nat.min_eq_left hl]⟩
  refine ((readAllClose_host (f := ⟨fd⟩) (errs := errs) (H := H) (q := q) (A := A) (S := S) hfd hx hK).frame
    (R := up (bytesAt (q.add xs.length) A S K zs.toArray))).conseq (fun _ hp => ?_) fun r _ hq => ?_
  · exact sep_assoc' (sep_assoc' (sep_lift.mpr ⟨⟨hC, ho⟩, sep_mono_right (fun _ => (bytes_rest xs zs).mp) hp⟩))
  · obtain ⟨H1, hq⟩ := sep_ex.mp hq
    obtain ⟨ys, hq⟩ := sep_ex.mp hq
    obtain ⟨⟨hr, ho1⟩, hq⟩ := sep_lift.mp (sep_assoc hq)
    refine ⟨H1, (ys ++ zs).toArray, sep_lift.mpr ⟨?_, sep_mono_right (fun _ hq => ?_) (sep_assoc hq)⟩⟩
    · obtain ⟨o, l, g⟩ | ⟨o, m, l, g⟩ := hr
      · refine ⟨o, ho1, ?_⟩
        obtain ⟨hi, g⟩ | ⟨hi, g⟩ := g
        · exact .inl ⟨hi.trans hx.symm, g.frame l⟩
        · exact .inr ⟨hx ▸ hi, g.frame l⟩
      · exact ⟨o, ho1, _, _, rfl, m, hx ▸ l, g.frame (Nat.le_of_lt l)⟩
    · exact (bytes_rest ys zs).mpr (hr.length ▸ hq)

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
