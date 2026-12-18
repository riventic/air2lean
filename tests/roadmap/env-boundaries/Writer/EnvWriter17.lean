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

/-! The translated Discarding drain uses checked arithmetic at i29 and i59. These are counterexamples
to fitting every offer and cumulative count into 64 bits, independent of the loop proof.
The first input uses a two-byte pattern, not an actual allocation of 2^64 bytes. -/

theorem discard_pattern_overflow :
    (Zig.mul false (2 : BitVec 64) 0x8000000000000000).run = some (.error .overflow) := by
  decide +kernel

theorem discard_count_overflow :
    (Zig.add false (0xffffffffffffffff : BitVec 64) 1).run = some (.error .overflow) := by
  decide +kernel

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

/-! ## `w.write(bytes)` and `writeAll`: where `fsym` stops

`write_spec` (`Io_Writer_write w s`, same hypotheses as `flush_spec` with the drain contract
`h : ∀ vt buf pend out D, FnSpec (writerDrainPre …) (writerDrainPost …) (Table.callOr [] drainEnv dF)`,
`hs : s.len.toNat = bs.length`, `hfit : buf.len.toNat + bs.length < 2 ^ 64`; pre
`writerAt w vt buf pend ⋆ Sk w out ⋆ vtR vt [dF, sF, fF, rF] ⋆ up (bytesAt s.ptr A S K bs') ⋆ plain`;
post: `∃ buf' pend' out'`, the writer and the sink, `out <+: out'`, on `.ok n` `n ≤ bs.length`
and `out' ++ pend' = out ++ pend ++ bs.take n`, on an error `WriteFailed` and a prefix of
`out ++ pend ++ bs`) is not stated as a theorem yet. The tuple argument, the stack-local
`&.{bytes}` with owned contents, and the alias and size rules are exercised separately in
`SepAuto.Conc`, `SepAuto.Views` and `SepAuto.Region`. The complete write proof and the
generated invariant for the writeAll loop remain open.
`writerDrainProgress_decreases` bounds successful drain iterations under the optional
progress contract. It does not imply termination of the drain itself. -/

end EnvWriter17.Proofs
