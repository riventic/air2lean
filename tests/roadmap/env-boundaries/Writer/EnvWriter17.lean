import ZigLean.Sep.Full.AutoAll
import ZigLean.Sep.Full.WriterIface
import EnvWriter17.Gen

/-!
# E03: `std.Io.Writer`'s client, for every implementation of the drain/flush contract

`EnvWriter17.Gen` is `std_writer.zig`'s `writeFlush` (`w.writeAll(bytes)`, then `w.flush()`)
translated from Zig 0.17.1's AIR with `Io.Writer.VTable` opened (`translate.sh`, premise EXT-05):
the program has no writer, so every call through the vtable reaches the environment
(`Ext.call0` for `drain`, `Ext.call1` for `flush`), and the theorems assume only the contract of
`ZigLean/Sep/Full/WriterIface.lean` of the functions the vtable names, for any sink `Sk`.
The 0.16.0 file is this text with that version's names (`scripts/fixtures.py instance`).

These are `CTriple`s: partial correctness without a panic. A writer whose `drain` always returns
`.ok 0` meets the contract, and `writeAll` then never returns (PR #1151, "Totality").
-/

namespace EnvWriter17.Proofs

open Zig Zig.Full Zig.Full.FAssn EnvWriter17

variable [Ext]

/-- The environment's `drain` entries: `Ext.call0`. -/
def drainEnv : EnvFn Tgt (Ptr × Slice × BitVec 64) (Except ErrName (BitVec 64)) :=
  fun f a => Ext.call0 f a.1 a.2.1 a.2.2

/-- The environment's `flush` entries: `Ext.call1`. -/
def flushEnv : EnvFn Tgt Ptr (Except ErrName Unit) := fun f w => Ext.call1 f w

variable (Sk : Ptr → List UInt8 → FAssn) (w vt dF sF fF rF : Ptr)

set_option maxHeartbeats 2000000 in
/-- **`w.flush()`, for every writer**: the call through the vtable's `flush` entry meets the
contract of the function it runs. -/
theorem flush_spec (buf : Slice) (pend out : List UInt8)
    (h : ∀ vt buf pend out, FnSpec (writerFlushPre Sk vt buf pend out)
      (writerFlushPost Sk vt buf pend out) (Table.callOr [] flushEnv fF)) :
    CTriple (writerAt w vt buf pend ⋆ Sk w out ⋆ vtR vt [dF, sF, fF, rF] ⋆ plain)
      (Io_Writer_flush w)
      (fun r => writerFlushPost Sk vt buf pend out w r ⋆ vtR vt [dF, sF, fF, rF] ⋆ plain) := by
  rw [show Table.callOr [] flushEnv fF = fun a => extCall (flushEnv fF a) from
    funext (Table.callOr_of_fresh (Table.fresh_nil _) flushEnv)] at h
  fsym [FnSpec.writerFlush h]

set_option maxHeartbeats 4000000 in
/-- **`w.write(bytes)`, for every writer**: the bytes go into the buffer when they fit, else to
`drain` as its one data part; the logical stream grows by the first `n` of them on `.ok n`. -/
theorem write_spec (buf s : Slice) (pend out bs : List UInt8) (A S : Nat) (K : BlockKind)
    (hs : s.len.toNat = bs.length) (hfit : buf.len.toNat + bs.length < 2 ^ 64)
    (h : ∀ vt buf pend out D, FnSpec (writerDrainPre Sk vt buf pend out D)
      (writerDrainPost Sk vt buf pend out D) (Table.callOr [] drainEnv dF)) :
    CTriple (writerAt w vt buf pend ⋆ Sk w out ⋆ vtR vt [dF, sF, fF, rF] ⋆
        up (bytesAt s.ptr A S K (bs.map wbyte).toArray) ⋆ plain)
      (Io_Writer_write w s)
      (fun r => (FAssn.ex fun buf' : Slice => FAssn.ex fun pend' : List UInt8 =>
        FAssn.ex fun out' : List UInt8 => writerAt w vt buf' pend' ⋆ Sk w out' ⋆
          ⟪out <+: out' ∧ match r with
            | .ok n => n.toNat ≤ bs.length ∧ out' ++ pend' = out ++ pend ++ bs.take n.toNat
            | .error e => e = "WriteFailed" ∧ out' ++ pend' <+: out ++ pend ++ bs⟫) ⋆
        vtR vt [dF, sF, fF, rF] ⋆ up (bytesAt s.ptr A S K (bs.map wbyte).toArray) ⋆ plain) := by
  rw [show Table.callOr [] drainEnv dF = fun a => extCall (drainEnv dF a) from
    funext (Table.callOr_of_fresh (Table.fresh_nil _) drainEnv)] at h
  fsym [FnSpec.writerDrain h]

end EnvWriter17.Proofs
