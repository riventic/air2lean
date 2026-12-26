import HostImports.Gen
import ZigLean.Sep.Fsym.AutoAll

/-!
# Clients of the host imports of ENV-04

One text for the translation of `host_imports.zig` by every Zig version (check.sh). Each theorem
holds for every installed host `H`, over the host fragment `hostOwn H`:

* `logRecord_spec`: `scope ++ msg` reaches the host's log in one call, or `msg` alone when both do not
  fit in the buffer. ENV-04's `LogResumes` is the only thing it knows of the host.
* `fail_spec`: the panic handler stops the module for every host: with the program's own `@trap()`
  when the host returns, and by the host otherwise. Which of the two is the host's answer to exactly
  this message, so the theorem also says that the message reaches the host.
* `logShort_spec`, `logShort_long`: a message within the limit is logged; a longer one is a panic.
-/
namespace HostImports.Proofs
open Zig Zig.FAssn Zig.Env Zig.Env.Import Zig.Env.Linux

/-- The host's answer to `boxhub_panic` with the message `msg`: does it return? -/
abbrev panicReturns (H : Host) (msg : List UInt8) : Bool :=
  (H.ops.call H.env ⟨"boxhub_panic", [], msg⟩).1

/-- What the host's log gets for a record. -/
def record (scope msg : List UInt8) : List UInt8 :=
  if scope.length + msg.length ≤ 64 then scope ++ msg else msg

/-- The host after a call of `boxhub_log`. -/
abbrev logged (H : Host) (level : BitVec 32) (msg : List UInt8) : Host :=
  (H.afterCall ⟨"boxhub_log", [level.toNat], msg⟩).2

section

variable {H : Host} {A S : Nat} {K : BlockKind}

theorem fail_spec {msg : List UInt8} {p : Ptr} {n : BitVec 32} (hn : n.toNat = msg.length) :
    FErrTriple (StoppedBy (panicReturns H msg))
      (hostOwn H ⋆ up (bytesAt p A S K (received msg))) (fail p n) (fun _ => ⟪False⟫) := by
  fsym [Boxhub.panic]

theorem logShort_spec (hl : Boxhub.LogResumes H.ops) {msg : List UInt8} {p : Ptr}
    {n limit : BitVec 32} (hn : n.toNat = msg.length) (hle : n.toNat ≤ limit.toNat) :
    FTotalTriple (hostOwn H ⋆ up (bytesAt p A S K (received msg))) (logShort p n limit)
      (fun _ => hostOwn (logged H 1 msg) ⋆ up (bytesAt p A S K (received msg))) := by
  fsym [Boxhub.log, hl.answer]

/-- The message of the panic of `logShort`: `record too long`. -/
def tooLong : List UInt8 := [114, 101, 99, 111, 114, 100, 32, 116, 111, 111, 32, 108, 111, 110, 103]

theorem tooLong_length : tooLong.length = 15 := rfl

theorem tooLong_text : tooLong = "record too long".toUTF8.toList := by decide +kernel

/-- The program's first global is this string literal: the message and its sentinel. -/
theorem literal : globals0[0]?.map (·.1) = some (received (tooLong ++ [0])) := by decide +kernel

theorem logShort_long {msg : List UInt8} {p : Ptr} {n limit : BitVec 32}
    (hlt : limit.toNat < n.toNat) :
    FErrTriple (StoppedBy (panicReturns H tooLong))
      (hostOwn H ⋆ cbytesAt ⟨some 0, 0⟩ A (received (tooLong ++ [0])) ⋆
        up (bytesAt p A S K (received msg)))
      (logShort p n limit) (fun _ => ⟪False⟫) := by
  fsym [Boxhub.panic, tooLong_length]

set_option maxHeartbeats 2000000 in
/-- `known` gives the address of each block, which the program compares also for an empty slice (the
aliasing check of `@memcpy`). -/
theorem logRecord_spec (hl : Boxhub.LogResumes H.ops) (L : FLogic) (κ : StackPos) [L.Pushes κ]
    {k : Nat} (hk : stackCharge 64 1 ≤ k) {level : BitVec 32} {scope msg : List UInt8} {ps pm : Ptr}
    {ns nm : BitVec 32} (hs : ns.toNat = scope.length) (hm : nm.toNat = msg.length)
    {bs bm : BlockId} (hbs : ps.block = some bs) (hbm : pm.block = some bm)
    {A' S' : Nat} {K' : BlockKind} :
    L.T (hostOwn H ⋆ up (bytesAt ps A S K (received scope)) ⋆ known bs A ⋆
        up (bytesAt pm A' S' K' (received msg)) ⋆ known bm A' ⋆ room κ k)
      (logRecord level ps ns pm nm)
      (fun _ => hostOwn (logged H level (record scope msg)) ⋆
        up (bytesAt ps A S K (received scope)) ⋆ up (bytesAt pm A' S' K' (received msg)) ⋆
        room κ k) := by
  unfold record
  split
  · fsym [Boxhub.log, hl.answer, FTotalTriple.importCall_part (scope ++ msg)]
  · fsym [Boxhub.log, hl.answer]

end

end HostImports.Proofs
