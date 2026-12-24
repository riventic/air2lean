import IoOpen.IoFileSpec
/-!
# Clients outside the file contracts have no proof (`check.sh`)

`IoFileSpec`'s theorems with one change each, and their proofs: every theorem here must fail, and
where the change is (`check.sh` runs this file and checks each failure's message).

* `offer_all`: the postcondition claims that a write accepts every offered byte: the walk ends with
  that claim as an open goal (a write may be partial).
* `stream_all`: the same claim about std's `writeStreaming`, whose result `.ok n` is claimed to be
  the number of all offered bytes: the walk ends with that claim open.
* `close_twice`: the precondition holds a closed handle: the close contract asks for an open one,
  and no rule applies at the call.
-/

namespace IoOpen.IoFileNeg

open Zig Zig.FAssn IoOpen.IoFile IoOpen.IoFileSpec

variable [Ext] (io : IoFile.Io) (fo fc : Ptr) (R : FAssn) (Open Closed : Io_File → FileLog → FAssn)

set_option maxHeartbeats 8000000 in
theorem offer_all (hv : 0 ≤ io.vtable.off) (f : Io_File) (l : FileLog) (s : Slice) (A S : Nat)
    (K : BlockKind) (bytes : List UInt8) (hs : s.len.toNat = bytes.length)
    (h : ∀ q l hd D, FnSpec (fileWritePre ops io.userdata R Open q l hd D)
      (fileWritePost ops writeErrors R Open q l hd D) (operateTbl.callOr operateEnv fo))
    (hc : ∀ fs, FnSpec (fileClosePre io.userdata 4 R Open fs) (fileClosePost 4 R Closed fs)
      (closeTbl.callOr closeEnv fc)) :
    CTriple (vtR (io.vtable.add 120) [fo] ⋆ vtR (io.vtable.add 376) [fc] ⋆ R ⋆ Open f l ⋆
        up (bytesAt s.ptr A S K (bytes.map wbyte).toArray) ⋆ plain)
      (offer io f s)
      (fun r => vtR (io.vtable.add 120) [fo] ⋆ vtR (io.vtable.add 376) [fc] ⋆ R ⋆
        up (bytesAt s.ptr A S K (bytes.map wbyte).toArray) ⋆ plain ⋆ FAssn.ex fun l' : FileLog =>
          ⟪FileWrote ops writeErrors l l' bytes r ∧ l'.wrote = l.wrote ++ bytes⟫ ⋆ Closed f l') := by
  fsym [operate_write_spec io fo R Open hv (hd := none) (h := h), close_spec io fc R Open Closed hv (h := hc)]

set_option maxHeartbeats 8000000 in
theorem stream_all (hv : 0 ≤ io.vtable.off) (f : Io_File) (header data : Slice) (splat : BitVec 64)
    (l : FileLog) (hd : Option DataPart) (D : List DataPart)
    (h : ∀ q l hd D, FnSpec (fileWritePre ops io.userdata R Open q l hd D)
      (fileWritePost ops writeErrors R Open q l hd D) (operateTbl.callOr operateEnv fo)) :
    CTriple (⟪D ≠ [] ∧ data.len.toNat = D.length⟫ ⋆ vtR (io.vtable.add 120) [fo] ⋆ R ⋆ Open f l ⋆
        headerAt header hd ⋆ dataAt data.ptr D ⋆ plain)
      (Io_File_writeStreaming f io header data splat)
      (fun r => vtR (io.vtable.add 120) [fo] ⋆ R ⋆ headerAt header hd ⋆ dataAt data.ptr D ⋆
        plain ⋆ ⟪∀ n, r = .ok n → n.toNat = (fileBytes hd D splat.toNat).length⟫ ⋆
        FAssn.ex fun l' : FileLog => Open f l') := by
  fsym [operate_write_spec io fo R Open hv (h := h)]

set_option maxHeartbeats 4000000 in
theorem close_twice (hv : 0 ≤ io.vtable.off) (f : Io_File) (l : FileLog)
    (h : ∀ fs, FnSpec (fileClosePre io.userdata 4 R Open fs) (fileClosePost 4 R Closed fs)
      (closeTbl.callOr closeEnv fc)) :
    CTriple (vtR (io.vtable.add 376) [fc] ⋆ R ⋆ Closed f l ⋆ plain) (Io_File_close f io)
      (fun _ => vtR (io.vtable.add 376) [fc] ⋆ R ⋆ Closed f l ⋆ plain) := by
  fsym [FnSpec.fileClose h]

end IoOpen.IoFileNeg
