import IoOpen.IoFile
import ZigLean.Sep.Fsym.AutoAll

/-!
# `iofile.zig`: streaming file I/O for every `std.Io` (docs/interfaces.md, "std.Io")

std's `Io.operate` and `Io.File.close` read the slots `operate` and `fileClose` of the `Io` value's
vtable and call the functions there. The theorems assume the library's contracts of these functions
(`ZigLean/Sep/Iface/FileIface.lean`), for any implementation's assertions `R`, `Open` and `Closed`;
they hold for the program's functions and the environment's (`Table.callOr`, premise EXT-05).

* `operate_write_spec`: a streaming write of any header and any slices: partial progress, or an error
  of the enumerated ones.
* `operate_read_spec`: a streaming read into any buffers.
* `close_spec`: `file.close(io)`: an open handle becomes a closed one.
* `offer_spec`: one write and `close`: the file is closed, and the accepted bytes grew by a prefix
  of the offered ones, exactly the first `n` for the result `n`.
* `haltedOperate_write`, `haltedOperate_read`, `haltedClose` and `offerHalted_spec`: an implementation that meets the
  contracts, and the client over it. `closeOne_no_close`: one that does not.
-/

namespace IoOpen.IoFileSpec

open Zig Zig.FAssn IoOpen.IoFile

variable [Ext]

/-- The operations and results of std's `Io.Operation` that the contract names. -/
@[reducible] def ops : FileOps Io_File Io_Operation Io_Operation_Result__union_1 where
  write q := .file_write_streaming ⟨q.file, q.header, q.data, q.splat⟩
  read f d := .file_read_streaming ⟨f, d⟩
  wrote := .file_write_streaming
  got := .file_read_streaming

/-- The errors of `Io.Operation.FileWriteStreaming.Error`. -/
abbrev writeErrors : Array ErrName := #["AccessDenied", "BrokenPipe", "DeviceBusy", "DiskQuota",
  "FileBusy", "FileTooBig", "InputOutput", "LockViolation", "NoDevice", "NoSpaceLeft",
  "NotOpenForWriting", "PermissionDenied", "SystemResources", "Unexpected", "WouldBlock"]

/-- The errors of `Io.Operation.FileReadStreaming.Error`. -/
abbrev readErrors : Array ErrName := #["AccessDenied", "ConnectionResetByPeer", "EndOfStream",
  "InputOutput", "IsDir", "LockViolation", "NotOpenForReading", "SocketUnconnected",
  "SystemResources", "Unexpected", "WouldBlock"]

/-- The environment's `operate` and `fileClose` functions. -/
def operateEnv : EnvFn Tgt (Option Ptr × Io_Operation) (Except ErrName Io_Operation_Result__union_1) :=
  fun f a => Ext.call0 f a.1 a.2
def closeEnv : EnvFn Tgt (Option Ptr × Slice) Unit := fun f a => Ext.call1 f a.1 a.2

/-- The program's: `Halted.operate` and `Halted.fileClose`, at their addresses in `mem0`. -/
def operateTbl : Table Tgt (Option Ptr × Io_Operation) (Except ErrName Io_Operation_Result__union_1) :=
  [(⟨some 16, 0⟩, fun a => ConcM.liftMem (Halted_operate a.1 a.2))]
def closeTbl : Table Tgt (Option Ptr × Slice) Unit :=
  [(⟨some 48, 0⟩, fun a => ConcM.liftMem (Halted_fileClose a.1 a.2))]

section Clients

variable (io : IoFile.Io) (fo fc : Ptr) (R : FAssn) (Open Closed : Io_File → FileLog → FAssn)

set_option maxHeartbeats 4000000 in
/-- **A streaming write through `Io.operate`, for every `Io`** whose `operate` slot holds a function
that meets the write contract. -/
theorem operate_write_spec (hv : 0 ≤ io.vtable.off) (f : Io_File) (header data : Slice)
    (splat : BitVec 64) (l : FileLog) (hd : Option DataPart) (D : List DataPart)
    (h : ∀ q l hd D, FnSpec (fileWritePre ops io.userdata R Open q l hd D)
      (fileWritePost ops writeErrors R Open q l hd D) (operateTbl.callOr operateEnv fo)) :
    CTriple (⟪D ≠ [] ∧ data.len.toNat = D.length⟫ ⋆ vtR (io.vtable.add 120) [fo] ⋆ R ⋆ Open f l ⋆
        headerAt header hd ⋆ dataAt data.ptr D)
      (Io_operate io (.file_write_streaming ⟨f, header, data, splat⟩))
      (fun r => vtR (io.vtable.add 120) [fo] ⋆ R ⋆ headerAt header hd ⋆ dataAt data.ptr D ⋆
        FAssn.ex fun l' : FileLog =>
          ⟪FileWrote ops writeErrors l l' (fileBytes hd D splat.toNat) r⟫ ⋆ Open f l') := by
  fsym [FnSpec.fileWrite h]

set_option maxHeartbeats 4000000 in
/-- **A streaming read through `Io.operate`, for every `Io`** whose `operate` slot holds a function
that meets the read contract, with any set `Er` of errors. -/
theorem operate_read_spec (hv : 0 ≤ io.vtable.off) (Er : Array ErrName) (f : Io_File) (data : Slice)
    (l : FileLog) (D : List BufPart)
    (h : ∀ f data l D, FnSpec (fileReadPre ops io.userdata R Open f data l D)
      (fileReadPost ops Er R Open f data l D) (operateTbl.callOr operateEnv fo)) :
    CTriple (⟪D ≠ [] ∧ data.len.toNat = D.length⟫ ⋆ vtR (io.vtable.add 120) [fo] ⋆ R ⋆ Open f l ⋆
        buffersAt data.ptr D)
      (Io_operate io (.file_read_streaming ⟨f, data⟩))
      (fun r => vtR (io.vtable.add 120) [fo] ⋆ R ⋆ FAssn.ex fun D' : List BufPart =>
        FAssn.ex fun l' : FileLog =>
          ⟪D'.map (·.place) = D.map (·.place) ∧ FileGot ops Er l l' (bufferBytes D') r⟫ ⋆
            Open f l' ⋆ buffersAt data.ptr D') := by
  fsym [FnSpec.fileRead h]

set_option maxHeartbeats 8000000 in
/-- **std's `Io.File.writeStreaming`, for every `Io`**: the wrapper stores `operate`'s result, whose
payload is a tagged union with an error union of its own, and reads its parts back. -/
theorem writeStreaming_spec (hv : 0 ≤ io.vtable.off) (f : Io_File) (header data : Slice)
    (splat : BitVec 64) (l : FileLog) (hd : Option DataPart) (D : List DataPart)
    (h : ∀ q l hd D, FnSpec (fileWritePre ops io.userdata R Open q l hd D)
      (fileWritePost ops writeErrors R Open q l hd D) (operateTbl.callOr operateEnv fo)) :
    CTriple (⟪D ≠ [] ∧ data.len.toNat = D.length⟫ ⋆ vtR (io.vtable.add 120) [fo] ⋆ R ⋆ Open f l ⋆
        headerAt header hd ⋆ dataAt data.ptr D ⋆ plain)
      (Io_File_writeStreaming f io header data splat)
      (fun r => vtR (io.vtable.add 120) [fo] ⋆ R ⋆ headerAt header hd ⋆ dataAt data.ptr D ⋆ plain ⋆
        FAssn.ex fun l' : FileLog =>
          ⟪StreamWrote writeErrors l l' (fileBytes hd D splat.toNat) r⟫ ⋆ Open f l') := by
  fsym [operate_write_spec io fo R Open hv (h := h)]

set_option maxHeartbeats 8000000 in
/-- **A streaming write of one slice, without a header, for every `Io`**: the contract of a call that
is offered a list of bytes (`q` holds the slice). `air2lean-invgen` reads the invariant of a loop that
offers the rest of a slice from it (docs/invariant-synthesis.md, the offer family). -/
theorem writeStreaming_one (hv : 0 ≤ io.vtable.off) (f : Io_File) (hp q : Ptr) (s : Slice) (l : FileLog)
    (A S : Nat) (K : BlockKind) (bytes : List UInt8) (hs : s.len.toNat = bytes.length)
    (h : ∀ q l hd D, FnSpec (fileWritePre ops io.userdata R Open q l hd D)
      (fileWritePost ops writeErrors R Open q l hd D) (operateTbl.callOr operateEnv fo)) :
    CTriple (vtR (io.vtable.add 120) [fo] ⋆ R ⋆ Open f l ⋆ up (pts q 8 s) ⋆
        up (bytesAt s.ptr A S K (bytes.map wbyte).toArray) ⋆ plain)
      (Io_File_writeStreaming f io ⟨hp, 0⟩ ⟨q, 1⟩ 1)
      (fun r => vtR (io.vtable.add 120) [fo] ⋆ R ⋆ up (pts q 8 s) ⋆
        up (bytesAt s.ptr A S K (bytes.map wbyte).toArray) ⋆ plain ⋆ FAssn.ex fun l' : FileLog =>
          ⟪StreamWrote writeErrors l l' bytes r ∧ AtMost r bytes.length⟫ ⋆ Open f l') := by
  fsym [writeStreaming_spec io fo R Open hv (hd := none) (h := h)]

set_option maxHeartbeats 8000000 in
/-- **std's `Io.File.readStreaming`, for every `Io`** whose errors are the declared ones. -/
theorem readStreaming_spec (hv : 0 ≤ io.vtable.off) (f : Io_File) (data : Slice) (l : FileLog)
    (D : List BufPart)
    (h : ∀ f data l D, FnSpec (fileReadPre ops io.userdata R Open f data l D)
      (fileReadPost ops readErrors R Open f data l D) (operateTbl.callOr operateEnv fo)) :
    CTriple (⟪D ≠ [] ∧ data.len.toNat = D.length⟫ ⋆ vtR (io.vtable.add 120) [fo] ⋆ R ⋆ Open f l ⋆
        buffersAt data.ptr D ⋆ plain)
      (Io_File_readStreaming f io data)
      (fun r => vtR (io.vtable.add 120) [fo] ⋆ R ⋆ plain ⋆ FAssn.ex fun D' : List BufPart =>
        FAssn.ex fun l' : FileLog =>
          ⟪D'.map (·.place) = D.map (·.place) ∧ StreamGot readErrors l l' (bufferBytes D') r⟫ ⋆
            Open f l' ⋆ buffersAt data.ptr D') := by
  fsym [operate_read_spec io fo R Open hv readErrors (h := h)]

set_option maxHeartbeats 4000000 in
/-- **`file.close(io)`, for every `Io`** whose `fileClose` slot holds a function that meets the
close contract. -/
theorem close_spec (hv : 0 ≤ io.vtable.off) (f : Io_File) (l : FileLog)
    (h : ∀ fs, FnSpec (fileClosePre io.userdata 4 R Open fs) (fileClosePost 4 R Closed fs)
      (closeTbl.callOr closeEnv fc)) :
    CTriple (vtR (io.vtable.add 376) [fc] ⋆ R ⋆ Open f l ⋆ plain) (Io_File_close f io)
      (fun _ => vtR (io.vtable.add 376) [fc] ⋆ R ⋆ Closed f l ⋆ plain) := by
  fsym [FnSpec.fileClose h]

set_option maxHeartbeats 8000000 in
/-- **`offer`, for every `Io`** whose two slots hold functions that meet the contracts: one write of
`bytes`, then `close`, on every path. -/
theorem offer_spec (hv : 0 ≤ io.vtable.off) (f : Io_File) (l : FileLog) (s : Slice) (A S : Nat)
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
          ⟪FileWrote ops writeErrors l l' bytes r⟫ ⋆ Closed f l') := by
  fsym [operate_write_spec io fo R Open hv (hd := none) (h := h), close_spec io fc R Open Closed hv (h := hc)]

end Clients

/-! ## The toy implementation -/

/-- The toy's state: its counter at `t`, and the address of its block, which `@alignCast` reads. -/
def haltedState (t : Ptr) : FAssn := FAssn.ex fun n : BitVec 64 => FAssn.ex fun b : BlockId =>
  FAssn.ex fun A : Nat => ⟪t.block = some b ∧ (A + t.off.toNat) % 8 = 0⟫ ⋆ known b A ⋆ up (pts t 8 n)

section Halted

/-! The toy touches no file: its functions meet the contracts for any assertions of the files. -/

variable (Open : Io_File → FileLog → FAssn)

omit [Ext] in
set_option maxHeartbeats 4000000 in
/-- **`Halted.operate` meets the write contract**, by its translated code. -/
theorem haltedOperate_write (t : Ptr) (q : FileWrite Io_File) (l : FileLog) (hd : Option DataPart)
    (D : List DataPart) :
    FnSpec (Tgt := Tgt) (fileWritePre ops (some t) (haltedState t) Open q l hd D)
      (fileWritePost ops writeErrors (haltedState t) Open q l hd D)
      fun a => ConcM.liftMem (Halted_operate a.1 a.2) := by
  rintro ⟨u, o⟩
  unfold fileWritePre fileWritePost haltedState
  fsym

omit [Ext] in
set_option maxHeartbeats 4000000 in
/-- **`Halted.operate` meets the read contract**, with any set `Er` of errors. -/
theorem haltedOperate_read (t : Ptr) (Er : Array ErrName) (f : Io_File) (data : Slice) (l : FileLog)
    (D : List BufPart) :
    FnSpec (Tgt := Tgt) (fileReadPre ops (some t) (haltedState t) Open f data l D)
      (fileReadPost ops Er (haltedState t) Open f data l D)
      fun a => ConcM.liftMem (Halted_operate a.1 a.2) := by
  rintro ⟨u, o⟩
  unfold fileReadPre fileReadPost haltedState
  fsym

omit [Ext] in
/-- **`Halted.fileClose` meets the close contract.** -/
theorem haltedClose (t : Ptr) (fs : List (Io_File × FileLog)) :
    FnSpec (Tgt := Tgt) (fileClosePre (some t) 4 (haltedState t) Open fs)
      (fileClosePost 4 (haltedState t) Open fs)
      fun a => ConcM.liftMem (Halted_fileClose a.1 a.2) := by
  rintro ⟨u, s⟩
  unfold fileClosePre fileClosePost
  fsym

set_option maxHeartbeats 8000000 in
/-- **`offerHalted`**: the client over the toy's `Io`, whose vtable (global 0) holds
`Halted.operate` (global 16) and `Halted.fileClose` (global 48). -/
theorem offerHalted_spec (t : Ptr) (f : Io_File) (l : FileLog) (s : Slice) (A S : Nat)
    (K : BlockKind) (bytes : List UInt8) (hs : s.len.toNat = bytes.length) :
    CTriple (vtR ((⟨some 0, 0⟩ : Ptr).add 120) [⟨some 16, 0⟩] ⋆
        vtR ((⟨some 0, 0⟩ : Ptr).add 376) [⟨some 48, 0⟩] ⋆ haltedState t ⋆ Open f l ⋆
        up (bytesAt s.ptr A S K (bytes.map wbyte).toArray) ⋆ plain)
      (offerHalted t f s)
      (fun r => vtR ((⟨some 0, 0⟩ : Ptr).add 120) [⟨some 16, 0⟩] ⋆
        vtR ((⟨some 0, 0⟩ : Ptr).add 376) [⟨some 48, 0⟩] ⋆ haltedState t ⋆
        up (bytesAt s.ptr A S K (bytes.map wbyte).toArray) ⋆ plain ⋆ FAssn.ex fun l' : FileLog =>
          ⟪FileWrote ops writeErrors l l' bytes r⟫ ⋆ Open f l') := by
  have h := offer_spec ⟨some t, ⟨some 0, 0⟩⟩ ⟨some 16, 0⟩ ⟨some 48, 0⟩ (haltedState t) Open
    Open (Int.le_refl 0) f l s A S K bytes hs
    (fun q l hd D => Table.contract_of_sel (C := FnSpec _ _) (by rfl) operateEnv
      (haltedOperate_write Open t q l hd D))
    (fun fs => Table.contract_of_sel (C := FnSpec _ _) (by rfl) closeEnv (haltedClose Open t fs))
  fsym [h]

end Halted

omit [Ext] in
/-- **`closeOne` meets no close contract**, whatever its state `R` (that some memory has): the
contract is for every list of files, and it panics for none. -/
theorem closeOne_no_close (u : Option Ptr) (R : FAssn) (Open Closed : Io_File → FileLog → FAssn)
    {m : Mem} {r rF : Res} (hh : Holds m r rF) (hr : R r) (hf : m.FConc)
    (ho : m.OwnsRes m.current r) :
    ¬ ∀ fs, FnSpec (Tgt := Tgt) (fileClosePre u 4 R Open fs) (fileClosePost 4 R Closed fs)
      fun a => ConcM.liftMem (closeOne a.1 a.2) := fun h => by
  have t := FnSpec.fileClose h ⟨⟨some 0, 0⟩, 0⟩ []
  have : Error.unreachable = .stackOverflow :=
    CTriple.Run.error_iff.mp (t 0 m r rF hh
      (sep_lift.2 ⟨rfl, sep_mono_right (fun _ h => sep_emp.2 h) (sep_emp.2 hr)⟩) hf ho)
  cases this

end IoOpen.IoFileSpec
