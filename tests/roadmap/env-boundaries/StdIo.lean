import StdWriteSpec
import EnvStd15.Inv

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
`posix.errno` facts (`errno_ok`, `errno_err`). `StdWriteSpec.lean` has the contracts of one write and of
the close; the invariant and the measure of `writeAll`'s loop are generated from them (`EnvStd15/Inv.lean`).
-/

namespace EnvStd15.Proofs
open Zig Zig.Env Zig.Env.Linux Zig.FAssn EnvStdIo

/-- What `writeAll` made of the host: every byte accepted, or the first error after a proper prefix. -/
inductive HostWroteAll (errs : List IoError) (h : Handle) (H H' : Host) (xs : List UInt8) : Except ErrName Unit → Prop
  | ok (ops : H'.ops = H.ops) (wrote : Wrote H H' h xs) : HostWroteAll errs h H H' xs (.ok ())
  | error {e : IoError} {i : Nat} (ops : H'.ops = H.ops) (mem : e ∈ errs) (lt : i < xs.length)
      (failed : Failed H H' h (xs.take i) e) : HostWroteAll errs h H H' xs (.error (writeErrName e))

@[fsym] theorem HostWroteAll.whole {errs : List IoError} {h : Handle} {H H' : Host} {xs : List UInt8} {n : BitVec 64}
    (hw : HostWrote errs h H H' xs (.ok n)) (hn : n.toNat = xs.length) : HostWroteAll errs h H H' xs (.ok ()) := by
  obtain ⟨o, _, w⟩ := hw
  exact .ok o (by rwa [hn, List.take_length] at w)

@[fsym] theorem HostWroteAll.fails {errs : List IoError} {h : Handle} {H H' : Host} {xs : List UInt8} {en : ErrName}
    (hw : HostWrote errs h H H' xs (.error en)) : HostWroteAll errs h H H' xs (.error en) := by
  obtain _ | ⟨o, m, l, f⟩ := hw
  exact .error o m l f

/-- `writeAllClose` by the contracts of `fs.File.write` and `fs.File.close`; the loop's invariant and measure are
generated (`EnvStd15/Inv.lean`). -/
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
  obtain rfl : h = fd.toNat := by
    unfold handle? at hfd; split at hfd <;> simp_all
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
