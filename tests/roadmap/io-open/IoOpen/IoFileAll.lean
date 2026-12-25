import IoOpen.IoFileInv

/-!
# std's `Io.File.writeStreamingAll` over every `Io` (E03, P09)

`writeStreamingAll` offers the rest of the bytes to `writeStreaming` until all of them are accepted.
Its loop's invariant is generated (`IoFileInv.lean`, the offer family of docs/invariant-synthesis.md)
from the contract of one write, `writeStreaming_one`. The claim is of partial correctness: a write
that accepts no byte of a non-empty slice meets the slot's contract (`operate` may return `0`), and
over an `Io` that always does so the loop does not end.
-/

namespace IoOpen.IoFileAll

open Zig Zig.FAssn IoOpen.IoFile IoOpen.IoFileSpec

variable [Ext]

set_option maxHeartbeats 8000000 in
/-- **`writeStreamingAll` over every `Io`** whose `operate` slot holds a function that meets the write
contract: on success the file's log is the entry's with all of the bytes appended, and on an error
(`Canceled` or one of the write's) with a prefix of them (`StreamWroteAll`). -/
theorem writeStreamingAll_spec (io : IoFile.Io) (fo : Ptr) (R : FAssn) (Open : Io_File → FileLog → FAssn)
    (hv : 0 ≤ io.vtable.off) (f : Io_File) (s : Slice) (l : FileLog) (A S : Nat) (K : BlockKind)
    (bytes : List UInt8) (hs : s.len.toNat = bytes.length)
    (h : ∀ q l hd D, FnSpec (fileWritePre ops io.userdata R Open q l hd D)
      (fileWritePost ops writeErrors R Open q l hd D) (operateTbl.callOr operateEnv fo)) :
    CTriple (vtR (io.vtable.add 120) [fo] ⋆ R ⋆ Open f l ⋆
        up (bytesAt s.ptr A S K (bytes.map wbyte).toArray) ⋆ plain)
      (Io_File_writeStreamingAll f io s)
      (fun r => vtR (io.vtable.add 120) [fo] ⋆ R ⋆
        up (bytesAt s.ptr A S K (bytes.map wbyte).toArray) ⋆ plain ⋆ FAssn.ex fun l' : FileLog =>
          ⟪StreamWroteAll writeErrors l l' bytes r⟫ ⋆ Open f l') := by
  fsym [Io_File_writeStreamingAll, writeStreaming_one io fo R Open hv (h := h)]

end IoOpen.IoFileAll
