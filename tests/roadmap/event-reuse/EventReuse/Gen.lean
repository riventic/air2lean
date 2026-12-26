-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","io_model":"translated","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
-- air2lean-interfaces: {"ext":[{"field":"call0","type":"fn (?*anyopaque, *const u32, u32, Io.Timeout) error{Canceled}!void"},{"field":"call1","type":"fn (?*anyopaque, *const u32, u32) void"},{"field":"call2","type":"fn (?*anyopaque, Io.Clock) Io.Timestamp"},{"field":"call3","type":"fn (?*anyopaque) bool"}],"interfaces":[{"contract":"Zig.IoFutexImpl","interface":"std.Io","premise":"EXT-05","struct":"Io.VTable"},{"contract":"Zig.Budget.stepPre","interface":"Solver","premise":"EXT-05","struct":"event_reuse.Solver"}]}
import ZigLean


namespace EventReuse

structure mem_Allocator_VTable where
  alloc : Zig.Ptr
  resize : Zig.Ptr
  remap : Zig.Ptr
  free : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc mem_Allocator_VTable :=
  Zig.Enc.record 32 8 (fun (v : mem_Allocator_VTable) => (v.alloc, v.resize, v.remap, v.free)) (fun t => ({ alloc := t.1, resize := t.2.1, remap := t.2.2.1, free := t.2.2.2 } : mem_Allocator_VTable)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (Zig.Ptr))))))

structure mem_Allocator where
  ptr : Zig.Ptr
  vtable : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

inductive Verdict where
  | solved
  | expired
  | capped
  deriving Repr, Inhabited, DecidableEq

def Verdict.toBits : Verdict → BitVec 8
  | .solved => (0 : BitVec 8)
  | .expired => (1 : BitVec 8)
  | .capped => (2 : BitVec 8)

def Verdict.tags : Zig.TagTree Verdict :=
  (.node (.node .nil 0 .solved .nil) 1 .expired (.node .nil 2 .capped .nil))

def Verdict.ofInt? (v : Int) : Option Verdict := Zig.TagTree.find? Verdict.tags v

def Verdict.isNamed (_ : Verdict) : Bool := true

instance : Zig.Packed Verdict 8 where
  toBits := Verdict.toBits
  ofBits b := (Verdict.ofInt? (Zig.val false b)).getD default
  valid b := (Verdict.ofInt? (Zig.val false b)).isSome

structure Solver where
  ctx : Option (Zig.Ptr)
  step : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Solver :=
  Zig.Enc.record 16 8 (fun (v : Solver) => (v.ctx, v.step)) (fun t => ({ ctx := t.1, step := t.2 } : Solver)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Zig.Ptr))))

inductive Io_Mutex_State where
  | unlocked
  | locked_once
  | contended
  deriving Repr, Inhabited, DecidableEq

def Io_Mutex_State.toBits : Io_Mutex_State → BitVec 32
  | .unlocked => (0 : BitVec 32)
  | .locked_once => (1 : BitVec 32)
  | .contended => (2 : BitVec 32)

def Io_Mutex_State.tags : Zig.TagTree Io_Mutex_State :=
  (.node (.node .nil 0 .unlocked .nil) 1 .locked_once (.node .nil 2 .contended .nil))

def Io_Mutex_State.ofInt? (v : Int) : Option Io_Mutex_State := Zig.TagTree.find? Io_Mutex_State.tags v

def Io_Mutex_State.isNamed (_ : Io_Mutex_State) : Bool := true

instance : Zig.Packed Io_Mutex_State 32 where
  toBits := Io_Mutex_State.toBits
  ofBits b := (Io_Mutex_State.ofInt? (Zig.val false b)).getD default
  valid b := (Io_Mutex_State.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc Io_Mutex_State where
  size := 4
  align := 4
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 32 ← Zig.Enc.decode bs
    match Io_Mutex_State.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

structure atomic_Value_Io_Mutex_State where
  raw : Io_Mutex_State
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc atomic_Value_Io_Mutex_State :=
  Zig.Enc.record 4 4 (fun (v : atomic_Value_Io_Mutex_State) => (v.raw)) (fun t => ({ raw := t } : atomic_Value_Io_Mutex_State)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Io_Mutex_State)))

structure Io_Mutex where
  state : atomic_Value_Io_Mutex_State
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Mutex :=
  Zig.Enc.record 4 4 (fun (v : Io_Mutex) => (v.state)) (fun t => ({ state := t } : Io_Mutex)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (atomic_Value_Io_Mutex_State)))

inductive Io_Event where
  | unset
  | waiting
  | is_set
  deriving Repr, Inhabited, DecidableEq

def Io_Event.toBits : Io_Event → BitVec 32
  | .unset => (0 : BitVec 32)
  | .waiting => (1 : BitVec 32)
  | .is_set => (2 : BitVec 32)

def Io_Event.tags : Zig.TagTree Io_Event :=
  (.node (.node .nil 0 .unset .nil) 1 .waiting (.node .nil 2 .is_set .nil))

def Io_Event.ofInt? (v : Int) : Option Io_Event := Zig.TagTree.find? Io_Event.tags v

def Io_Event.isNamed (_ : Io_Event) : Bool := true

instance : Zig.Packed Io_Event 32 where
  toBits := Io_Event.toBits
  ofBits b := (Io_Event.ofInt? (Zig.val false b)).getD default
  valid b := (Io_Event.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc Io_Event where
  size := 4
  align := 4
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 32 ← Zig.Enc.decode bs
    match Io_Event.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

structure Box where
  m : Io_Mutex
  ev : Io_Event
  v : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Box :=
  Zig.Enc.record 12 4 (fun (v : Box) => (v.m, v.ev, v.v)) (fun t => ({ m := t.1, ev := t.2.1, v := t.2.2 } : Box)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Io_Mutex)) (Zig.Enc.Parts.cons 4 (inferInstance : Zig.Enc (Io_Event)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (BitVec 32)))))

structure Thread_SpawnConfig where
  stack_size : BitVec 64
  allocator : Option (mem_Allocator)
  deriving Repr, Inhabited, DecidableEq

structure Io_VTable where
  crashHandler : Zig.Ptr
  async : Zig.Ptr
  concurrent : Zig.Ptr
  await : Zig.Ptr
  cancel : Zig.Ptr
  groupAsync : Zig.Ptr
  groupConcurrent : Zig.Ptr
  groupAwait : Zig.Ptr
  groupCancel : Zig.Ptr
  recancel : Zig.Ptr
  swapCancelProtection : Zig.Ptr
  checkCancel : Zig.Ptr
  futexWait : Zig.Ptr
  futexWaitUncancelable : Zig.Ptr
  futexWake : Zig.Ptr
  operate : Zig.Ptr
  batchAwaitAsync : Zig.Ptr
  batchAwaitConcurrent : Zig.Ptr
  batchCancel : Zig.Ptr
  dirCreateDir : Zig.Ptr
  dirCreateDirPath : Zig.Ptr
  dirCreateDirPathOpen : Zig.Ptr
  dirOpenDir : Zig.Ptr
  dirStat : Zig.Ptr
  dirStatFile : Zig.Ptr
  dirAccess : Zig.Ptr
  dirCreateFile : Zig.Ptr
  dirCreateFileAtomic : Zig.Ptr
  dirOpenFile : Zig.Ptr
  dirClose : Zig.Ptr
  dirRead : Zig.Ptr
  dirRealPath : Zig.Ptr
  dirRealPathFile : Zig.Ptr
  dirDeleteFile : Zig.Ptr
  dirDeleteDir : Zig.Ptr
  dirRename : Zig.Ptr
  dirRenamePreserve : Zig.Ptr
  dirSymLink : Zig.Ptr
  dirReadLink : Zig.Ptr
  dirSetOwner : Zig.Ptr
  dirSetFileOwner : Zig.Ptr
  dirSetPermissions : Zig.Ptr
  dirSetFilePermissions : Zig.Ptr
  dirSetTimestamps : Zig.Ptr
  dirHardLink : Zig.Ptr
  fileStat : Zig.Ptr
  fileLength : Zig.Ptr
  fileClose : Zig.Ptr
  fileWritePositional : Zig.Ptr
  fileWriteFileStreaming : Zig.Ptr
  fileWriteFilePositional : Zig.Ptr
  fileReadPositional : Zig.Ptr
  fileSeekBy : Zig.Ptr
  fileSeekTo : Zig.Ptr
  fileSync : Zig.Ptr
  fileIsTty : Zig.Ptr
  fileEnableAnsiEscapeCodes : Zig.Ptr
  fileSupportsAnsiEscapeCodes : Zig.Ptr
  fileSetLength : Zig.Ptr
  fileSetOwner : Zig.Ptr
  fileSetPermissions : Zig.Ptr
  fileSetTimestamps : Zig.Ptr
  fileLock : Zig.Ptr
  fileTryLock : Zig.Ptr
  fileUnlock : Zig.Ptr
  fileDowngradeLock : Zig.Ptr
  fileRealPath : Zig.Ptr
  fileHardLink : Zig.Ptr
  fileMemoryMapCreate : Zig.Ptr
  fileMemoryMapDestroy : Zig.Ptr
  fileMemoryMapSetLength : Zig.Ptr
  fileMemoryMapRead : Zig.Ptr
  fileMemoryMapWrite : Zig.Ptr
  processExecutableOpen : Zig.Ptr
  processExecutablePath : Zig.Ptr
  lockStderr : Zig.Ptr
  tryLockStderr : Zig.Ptr
  unlockStderr : Zig.Ptr
  processCurrentPath : Zig.Ptr
  processSetCurrentDir : Zig.Ptr
  processSetCurrentPath : Zig.Ptr
  processReplace : Zig.Ptr
  processSpawn : Zig.Ptr
  childWait : Zig.Ptr
  childKill : Zig.Ptr
  progressParentFile : Zig.Ptr
  inheritParentDir : Zig.Ptr
  inheritParentFile : Zig.Ptr
  now : Zig.Ptr
  clockResolution : Zig.Ptr
  sleep : Zig.Ptr
  random : Zig.Ptr
  randomSecure : Zig.Ptr
  netListenIp : Zig.Ptr
  netAccept : Zig.Ptr
  netBindIp : Zig.Ptr
  netConnectIp : Zig.Ptr
  netListenUnix : Zig.Ptr
  netConnectUnix : Zig.Ptr
  netSocketCreatePair : Zig.Ptr
  netWriteFile : Zig.Ptr
  netClose : Zig.Ptr
  netShutdown : Zig.Ptr
  netInterfaceNameResolve : Zig.Ptr
  netInterfaceName : Zig.Ptr
  netLookup : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_VTable :=
  Zig.Enc.record 848 8 (fun (v : Io_VTable) => (v.crashHandler, v.async, v.concurrent, v.await, v.cancel, v.groupAsync, v.groupConcurrent, v.groupAwait, v.groupCancel, v.recancel, v.swapCancelProtection, v.checkCancel, v.futexWait, v.futexWaitUncancelable, v.futexWake, v.operate, v.batchAwaitAsync, v.batchAwaitConcurrent, v.batchCancel, v.dirCreateDir, v.dirCreateDirPath, v.dirCreateDirPathOpen, v.dirOpenDir, v.dirStat, v.dirStatFile, v.dirAccess, v.dirCreateFile, v.dirCreateFileAtomic, v.dirOpenFile, v.dirClose, v.dirRead, v.dirRealPath, v.dirRealPathFile, v.dirDeleteFile, v.dirDeleteDir, v.dirRename, v.dirRenamePreserve, v.dirSymLink, v.dirReadLink, v.dirSetOwner, v.dirSetFileOwner, v.dirSetPermissions, v.dirSetFilePermissions, v.dirSetTimestamps, v.dirHardLink, v.fileStat, v.fileLength, v.fileClose, v.fileWritePositional, v.fileWriteFileStreaming, v.fileWriteFilePositional, v.fileReadPositional, v.fileSeekBy, v.fileSeekTo, v.fileSync, v.fileIsTty, v.fileEnableAnsiEscapeCodes, v.fileSupportsAnsiEscapeCodes, v.fileSetLength, v.fileSetOwner, v.fileSetPermissions, v.fileSetTimestamps, v.fileLock, v.fileTryLock, v.fileUnlock, v.fileDowngradeLock, v.fileRealPath, v.fileHardLink, v.fileMemoryMapCreate, v.fileMemoryMapDestroy, v.fileMemoryMapSetLength, v.fileMemoryMapRead, v.fileMemoryMapWrite, v.processExecutableOpen, v.processExecutablePath, v.lockStderr, v.tryLockStderr, v.unlockStderr, v.processCurrentPath, v.processSetCurrentDir, v.processSetCurrentPath, v.processReplace, v.processSpawn, v.childWait, v.childKill, v.progressParentFile, v.inheritParentDir, v.inheritParentFile, v.now, v.clockResolution, v.sleep, v.random, v.randomSecure, v.netListenIp, v.netAccept, v.netBindIp, v.netConnectIp, v.netListenUnix, v.netConnectUnix, v.netSocketCreatePair, v.netWriteFile, v.netClose, v.netShutdown, v.netInterfaceNameResolve, v.netInterfaceName, v.netLookup)) (fun t => ({ crashHandler := t.1, async := t.2.1, concurrent := t.2.2.1, await := t.2.2.2.1, cancel := t.2.2.2.2.1, groupAsync := t.2.2.2.2.2.1, groupConcurrent := t.2.2.2.2.2.2.1, groupAwait := t.2.2.2.2.2.2.2.1, groupCancel := t.2.2.2.2.2.2.2.2.1, recancel := t.2.2.2.2.2.2.2.2.2.1, swapCancelProtection := t.2.2.2.2.2.2.2.2.2.2.1, checkCancel := t.2.2.2.2.2.2.2.2.2.2.2.1, futexWait := t.2.2.2.2.2.2.2.2.2.2.2.2.1, futexWaitUncancelable := t.2.2.2.2.2.2.2.2.2.2.2.2.2.1, futexWake := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, operate := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, batchAwaitAsync := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, batchAwaitConcurrent := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, batchCancel := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirCreateDir := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirCreateDirPath := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirCreateDirPathOpen := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirOpenDir := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirStat := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirStatFile := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirAccess := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirCreateFile := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirCreateFileAtomic := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirOpenFile := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirClose := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirRead := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirRealPath := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirRealPathFile := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirDeleteFile := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirDeleteDir := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirRename := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirRenamePreserve := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirSymLink := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirReadLink := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirSetOwner := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirSetFileOwner := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirSetPermissions := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirSetFilePermissions := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirSetTimestamps := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dirHardLink := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileStat := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileLength := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileClose := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileWritePositional := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileWriteFileStreaming := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileWriteFilePositional := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileReadPositional := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileSeekBy := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileSeekTo := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileSync := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileIsTty := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileEnableAnsiEscapeCodes := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileSupportsAnsiEscapeCodes := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileSetLength := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileSetOwner := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileSetPermissions := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileSetTimestamps := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileLock := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileTryLock := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileUnlock := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileDowngradeLock := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileRealPath := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileHardLink := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileMemoryMapCreate := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileMemoryMapDestroy := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileMemoryMapSetLength := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileMemoryMapRead := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fileMemoryMapWrite := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, processExecutableOpen := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, processExecutablePath := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, lockStderr := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, tryLockStderr := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, unlockStderr := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, processCurrentPath := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, processSetCurrentDir := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, processSetCurrentPath := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, processReplace := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, processSpawn := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, childWait := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, childKill := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, progressParentFile := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, inheritParentDir := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, inheritParentFile := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, now := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, clockResolution := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, sleep := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, random := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, randomSecure := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netListenIp := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netAccept := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netBindIp := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netConnectIp := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netListenUnix := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netConnectUnix := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netSocketCreatePair := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netWriteFile := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netClose := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netShutdown := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netInterfaceNameResolve := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netInterfaceName := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, netLookup := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 } : Io_VTable)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 24 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 32 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 40 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 48 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 56 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 64 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 72 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 80 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 88 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 96 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 104 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 112 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 120 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 128 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 136 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 144 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 152 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 160 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 168 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 176 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 184 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 192 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 200 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 208 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 216 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 224 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 232 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 240 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 248 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 256 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 264 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 272 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 280 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 288 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 296 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 304 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 312 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 320 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 328 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 336 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 344 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 352 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 360 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 368 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 376 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 384 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 392 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 400 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 408 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 416 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 424 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 432 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 440 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 448 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 456 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 464 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 472 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 480 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 488 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 496 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 504 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 512 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 520 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 528 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 536 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 544 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 552 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 560 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 568 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 576 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 584 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 592 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 600 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 608 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 616 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 624 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 632 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 640 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 648 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 656 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 664 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 672 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 680 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 688 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 696 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 704 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 712 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 720 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 728 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 736 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 744 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 752 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 760 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 768 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 776 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 784 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 792 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 800 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 808 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 816 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 824 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 832 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.last 840 (inferInstance : Zig.Enc (Zig.Ptr))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

structure Io_Timestamp where
  nanoseconds : BitVec 96
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Timestamp :=
  Zig.Enc.record 16 16 (fun (v : Io_Timestamp) => (v.nanoseconds)) (fun t => ({ nanoseconds := t } : Io_Timestamp)) (Zig.Enc.Parts.last 0 (Zig.intEncExt .little true 96))

inductive Io_TimeoutTag where
  | none
  | duration
  | deadline
  deriving Repr, Inhabited, DecidableEq

def Io_TimeoutTag.toBits : Io_TimeoutTag → BitVec 2
  | .none => (0 : BitVec 2)
  | .duration => (1 : BitVec 2)
  | .deadline => (2 : BitVec 2)

def Io_TimeoutTag.tags : Zig.TagTree Io_TimeoutTag :=
  (.node (.node .nil 0 .none .nil) 1 .duration (.node .nil 2 .deadline .nil))

def Io_TimeoutTag.ofInt? (v : Int) : Option Io_TimeoutTag := Zig.TagTree.find? Io_TimeoutTag.tags v

def Io_TimeoutTag.isNamed (_ : Io_TimeoutTag) : Bool := true

instance : Zig.Packed Io_TimeoutTag 2 where
  toBits := Io_TimeoutTag.toBits
  ofBits b := (Io_TimeoutTag.ofInt? (Zig.val false b)).getD default
  valid b := (Io_TimeoutTag.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc Io_TimeoutTag where
  size := 1
  align := 1
  encode v := (Zig.intEncExt .little false 2).encode v.toBits
  decode bs := do
    let b : BitVec 2 ← (Zig.intEncExt .little false 2).decode bs
    match Io_TimeoutTag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

structure Io_Duration where
  nanoseconds : BitVec 96
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Duration :=
  Zig.Enc.record 16 16 (fun (v : Io_Duration) => (v.nanoseconds)) (fun t => ({ nanoseconds := t } : Io_Duration)) (Zig.Enc.Parts.last 0 (Zig.intEncExt .little true 96))

inductive Io_Clock where
  | real
  | awake
  | boot
  | cpu_process
  | cpu_thread
  deriving Repr, Inhabited, DecidableEq

def Io_Clock.toBits : Io_Clock → BitVec 3
  | .real => (0 : BitVec 3)
  | .awake => (1 : BitVec 3)
  | .boot => (2 : BitVec 3)
  | .cpu_process => (3 : BitVec 3)
  | .cpu_thread => (4 : BitVec 3)

def Io_Clock.tags : Zig.TagTree Io_Clock :=
  (.node (.node (.node .nil 0 .real .nil) 1 .awake .nil) 2 .boot (.node (.node .nil 3 .cpu_process .nil) 4 .cpu_thread .nil))

def Io_Clock.ofInt? (v : Int) : Option Io_Clock := Zig.TagTree.find? Io_Clock.tags v

def Io_Clock.isNamed (_ : Io_Clock) : Bool := true

instance : Zig.Packed Io_Clock 3 where
  toBits := Io_Clock.toBits
  ofBits b := (Io_Clock.ofInt? (Zig.val false b)).getD default
  valid b := (Io_Clock.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc Io_Clock where
  size := 1
  align := 1
  encode v := (Zig.intEncExt .little false 3).encode v.toBits
  decode bs := do
    let b : BitVec 3 ← (Zig.intEncExt .little false 3).decode bs
    match Io_Clock.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

structure Io_Clock_Duration where
  raw : Io_Duration
  clock : Io_Clock
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Clock_Duration :=
  Zig.Enc.record 32 16 (fun (v : Io_Clock_Duration) => (v.raw, v.clock)) (fun t => ({ raw := t.1, clock := t.2 } : Io_Clock_Duration)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Io_Duration)) (Zig.Enc.Parts.last 16 (inferInstance : Zig.Enc (Io_Clock))))

structure Io_Clock_Timestamp where
  raw : Io_Timestamp
  clock : Io_Clock
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Clock_Timestamp :=
  Zig.Enc.record 32 16 (fun (v : Io_Clock_Timestamp) => (v.raw, v.clock)) (fun t => ({ raw := t.1, clock := t.2 } : Io_Clock_Timestamp)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Io_Timestamp)) (Zig.Enc.Parts.last 16 (inferInstance : Zig.Enc (Io_Clock))))

inductive Io_Timeout where
  | none
  | duration (v : Io_Clock_Duration)
  | deadline (v : Io_Clock_Timestamp)
  | undef_duration (v : Io_Clock_Duration) (written : List String)
  | undef_deadline (v : Io_Clock_Timestamp) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def Io_Timeout.tag : Io_Timeout → Io_TimeoutTag
  | .none => .none
  | .duration _ => .duration
  | .undef_duration _ _ => .duration
  | .deadline _ => .deadline
  | .undef_deadline _ _ => .deadline

def Io_Timeout.get_none : Io_Timeout → Zig.Result (Unit)
  | .none => pure ()
  | _ => throw .illegal

def Io_Timeout.modify_none (_g : Unit → Unit) : Io_Timeout → Io_Timeout
  | .none => .none
  | _ => .none

def Io_Timeout.setTag_none : Io_Timeout → Io_Timeout
  | .none => .none
  | _ => .none

def Io_Timeout.get_duration : Io_Timeout → Zig.Result (Io_Clock_Duration)
  | .duration v => pure v
  | .undef_duration _ _ => throw .unspecified
  | _ => throw .illegal

def Io_Timeout.modify_duration (g : Io_Clock_Duration → Io_Clock_Duration) : Io_Timeout → Io_Timeout
  | .duration v => .duration (g v)
  | .undef_duration v w => .undef_duration (g v) w
  | _ => .undef_duration (g default) []

def Io_Timeout.setTag_duration : Io_Timeout → Io_Timeout
  | .duration v => .duration v
  | .undef_duration v w => .undef_duration v w
  | _ => .undef_duration default []

def Io_Timeout.set_duration (v : Io_Clock_Duration) (_ : Io_Timeout) : Io_Timeout := .duration v

def Io_Timeout.setField_duration (k : String) (g : Io_Clock_Duration → Io_Clock_Duration) : Io_Timeout → Io_Timeout
  | .duration v => .duration (g v)
  | .undef_duration v w => if ["raw", "clock"].all (k :: w).contains then .duration (g v) else .undef_duration (g v) (k :: w)
  | _ => if ["raw", "clock"].all ([k]).contains then .duration (g default) else .undef_duration (g default) ([k])

def Io_Timeout.get_deadline : Io_Timeout → Zig.Result (Io_Clock_Timestamp)
  | .deadline v => pure v
  | .undef_deadline _ _ => throw .unspecified
  | _ => throw .illegal

def Io_Timeout.modify_deadline (g : Io_Clock_Timestamp → Io_Clock_Timestamp) : Io_Timeout → Io_Timeout
  | .deadline v => .deadline (g v)
  | .undef_deadline v w => .undef_deadline (g v) w
  | _ => .undef_deadline (g default) []

def Io_Timeout.setTag_deadline : Io_Timeout → Io_Timeout
  | .deadline v => .deadline v
  | .undef_deadline v w => .undef_deadline v w
  | _ => .undef_deadline default []

def Io_Timeout.set_deadline (v : Io_Clock_Timestamp) (_ : Io_Timeout) : Io_Timeout := .deadline v

def Io_Timeout.setField_deadline (k : String) (g : Io_Clock_Timestamp → Io_Clock_Timestamp) : Io_Timeout → Io_Timeout
  | .deadline v => .deadline (g v)
  | .undef_deadline v w => if ["raw", "clock"].all (k :: w).contains then .deadline (g v) else .undef_deadline (g v) (k :: w)
  | _ => if ["raw", "clock"].all ([k]).contains then .deadline (g default) else .undef_deadline (g default) ([k])

/-- The arms of `Io_Timeout`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def Io_Timeout.encArms (d₀ : Zig.Enc (Io_Clock_Duration)) (d₁ : Zig.Enc (Io_Clock_Timestamp)) : Zig.Enc.Arms Io_Timeout Io_TimeoutTag where
  parts v := match v with
    | .none => []
    | .duration x₀ => [(0, d₀.encode x₀)]
    | .deadline x₀ => [(0, d₁.encode x₀)]
    | .undef_duration _ _ => []
    | .undef_deadline _ _ => []
  decode t bs := match t with
    | .none => pure .none
    | .duration => do pure (.duration (← @Zig.Enc.decodeAt _ d₀ bs 0))
    | .deadline => do pure (.deadline (← @Zig.Enc.decodeAt _ d₁ bs 0))

instance : Zig.Enc Io_Timeout :=
  Zig.Enc.tagged 48 16 32 (inferInstance : Zig.Enc Io_TimeoutTag) Io_Timeout.tag (Io_Timeout.encArms (inferInstance : Zig.Enc (Io_Clock_Duration)) (inferInstance : Zig.Enc (Io_Clock_Timestamp)))

structure Io where
  userdata : Option (Zig.Ptr)
  vtable : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io :=
  Zig.Enc.record 16 8 (fun (v : Io) => (v.userdata, v.vtable)) (fun t => ({ userdata := t.1, vtable := t.2 } : Io)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Zig.Ptr))))

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["ThreadQuotaExceeded", "SystemResources", "OutOfMemory", "LockedMemoryLimitExceeded", "Unexpected", "ConcurrencyUnavailable", "Canceled", "InputOutput", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "WouldBlock", "AccessDenied", "LockViolation", "EndOfStream", "DiskQuota", "FileTooBig", "NoSpaceLeft", "DeviceBusy", "PermissionDenied", "BrokenPipe", "NotOpenForWriting", "NoDevice", "FileBusy", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "Unseekable", "Unimplemented", "CorruptedData", "ReadFailed", "NotTerminalDevice", "NonResizable", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "Unsupported", "WriteFailed", "Overflow", "InvalidDebugInfo", "MissingDebugInfo", "UnsupportedDebugInfo", "StreamTooLong", "NoSymtab", "NoStrtab", "BadSymtab", "TruncatedElfFile", "InvalidCompressedSection", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfClass", "InvalidElfEndian", "MemoryMappingNotSupported", "CrcMismatch", "InvalidCharacter", "MappingAlreadyExists", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "UnsupportedAddrSize", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidOperand", "InvalidRegister", "UnsupportedRegister", "UnsupportedDwarfVersion", "UnsupportedAugmentation", "IncompatibleRegisterSize", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "WindowTooSmall", "Closed", "ParseFailed", "UnresolvedScope", "InvalidEnd", "Incomplete", "NonCanonical", "InvalidDnsPacket", "InvalidHostName", "SectionOversize", "SizeTooSmall", "InvalidSyscallParameters"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

/-- The spawn targets of the program; fields are captured by value. -/
inductive Tgt where
  | add (a : (Zig.Ptr) × (Io))

/-- The child protocol obligation for the complete captured tuple. Pointer
identities are copied; a proof must explicitly justify ownership transfer or sharing. -/
abbrev Tgt.spawnInit {γ : Type} (P : Zig.Conc.Proto Tgt γ) (target : Tgt) (ghost : γ) : Prop :=
  P.init target ghost

/-- Each captured field in source order. A value is copied and carries no ownership;
a pointer or slice copies only its identity, so a spawn proof must hand over or share its
region (`Zig.FCapture.grant`). An `other` field's obligation cannot be discharged. -/
def Tgt.captures : Tgt → List Zig.Conc.Capture
  | .add (capture0, _) => [.ptr capture0, .other]

/-- The environment's implementations of the open interfaces (`docs/interfaces.md`,
premise EXT-05): `call<i> f args` runs the environment's function at `f`, a pointer that is no
function of the program. -/
class Ext where
  /-- `fn (?*anyopaque, *const u32, u32, Io.Timeout) error{Canceled}!void` -/
  call0 : Zig.Ptr → (Option (Zig.Ptr)) → (Zig.Ptr) → (BitVec 32) → (Io_Timeout) → Zig.ConcM Tgt (Except Zig.ErrName (Unit))
  /-- `fn (?*anyopaque, *const u32, u32) void` -/
  call1 : Zig.Ptr → (Option (Zig.Ptr)) → (Zig.Ptr) → (BitVec 32) → Zig.ConcM Tgt (Unit)
  /-- `fn (?*anyopaque, Io.Clock) Io.Timestamp` -/
  call2 : Zig.Ptr → (Option (Zig.Ptr)) → (Io_Clock) → Zig.ConcM Tgt (Io_Timestamp)
  /-- `fn (?*anyopaque) bool` -/
  call3 : Zig.Ptr → (Option (Zig.Ptr)) → Zig.ConcM Tgt (Bool)

/-- The closed program's environment: no function besides the program's. -/
@[reducible] def Ext.closed : Ext where
  call0 _ _ _ _ _ := throw .illegal
  call1 _ _ _ _ := throw .illegal
  call2 _ _ _ := throw .illegal
  call3 _ _ := throw .illegal

structure Io_Clock_nowLocals where
  deriving Inhabited

inductive Io_Clock_nowExit where
  | ret (v : Io_Timestamp)

def Io_Clock_now [Ext] (p0 : Io_Clock) (p1 : Io) : Zig.ConcM Tgt (Io_Timestamp) := do
  let e ← ((do
    let i2 ← pure ((p1).vtable)
    let i3 ← Zig.callMC (Zig.ptrProject i2 (·.add 704))
    let i4 ← Zig.load (Zig.Ptr) 8 i3
    let i5 ← pure ((p1).userdata)
    let i6 ← (Zig.callC (Zig.extCall (Ext.call2 i4 i5 p0)))
    pure (.ret i6)) : Zig.CM Tgt Io_Clock_nowLocals Io_Clock_nowExit).run' (default : Io_Clock_nowLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Clock_now

structure Io_Timestamp_durationToLocals where
  local2 : Io_Duration
  deriving Inhabited

inductive Io_Timestamp_durationToExit where
  | ret (v : Io_Duration)

def Io_Timestamp_durationTo (p0 : Io_Timestamp) (p1 : Io_Timestamp) : Zig.Result (Io_Duration) := do
  let e ← ((do
    let i4 ← pure ((p1).nanoseconds)
    let i5 ← pure ((p0).nanoseconds)
    let i6 ← Zig.sub true i4 i5
    let _i7 ← modify (fun s => { s with local2 := { s.local2 with nanoseconds := i6 } })
    pure (.ret (← get).local2)) : Zig.M Io_Timestamp_durationToLocals Io_Timestamp_durationToExit).run' (default : Io_Timestamp_durationToLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Timestamp_durationTo

structure Io_Clock_Timestamp_durationFromNowLocals where
  local4 : Io_Clock_Duration
  deriving Inhabited

inductive Io_Clock_Timestamp_durationFromNowExit where
  | ret (v : Io_Clock_Duration)

def Io_Clock_Timestamp_durationFromNow [Ext] (p0 : Io_Clock_Timestamp) (p1 : Io) : Zig.ConcM Tgt (Io_Clock_Duration) := do
  let e ← ((do
    let i2 ← pure ((p0).clock)
    let i3 ← Zig.callC (Io_Clock_now i2 p1)
    let i6 ← pure ((p0).clock)
    let _i7 ← modify (fun s => { s with local4 := { s.local4 with clock := i6 } })
    let i9 ← pure ((p0).raw)
    let i10 ← Zig.callRC (Io_Timestamp_durationTo i3 i9)
    let _i11 ← modify (fun s => { s with local4 := { s.local4 with raw := i10 } })
    pure (.ret (← get).local4)) : Zig.CM Tgt Io_Clock_Timestamp_durationFromNowLocals Io_Clock_Timestamp_durationFromNowExit).run' (default : Io_Clock_Timestamp_durationFromNowLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Clock_Timestamp_durationFromNow

structure Io_Timestamp_addDurationLocals where
  local2 : Io_Timestamp
  deriving Inhabited

inductive Io_Timestamp_addDurationExit where
  | ret (v : Io_Timestamp)

def Io_Timestamp_addDuration (p0 : Io_Timestamp) (p1 : Io_Duration) : Zig.Result (Io_Timestamp) := do
  let e ← ((do
    let i4 ← pure ((p0).nanoseconds)
    let i5 ← pure ((p1).nanoseconds)
    let i6 ← Zig.add true i4 i5
    let _i7 ← modify (fun s => { s with local2 := { s.local2 with nanoseconds := i6 } })
    pure (.ret (← get).local2)) : Zig.M Io_Timestamp_addDurationLocals Io_Timestamp_addDurationExit).run' (default : Io_Timestamp_addDurationLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Timestamp_addDuration

structure Io_Clock_Timestamp_fromNowLocals where
  local2 : Io_Clock_Timestamp
  deriving Inhabited

inductive Io_Clock_Timestamp_fromNowExit where
  | ret (v : Io_Clock_Timestamp)

def Io_Clock_Timestamp_fromNow [Ext] (p0 : Io) (p1 : Io_Clock_Duration) : Zig.ConcM Tgt (Io_Clock_Timestamp) := do
  let e ← ((do
    let i4 ← pure ((p1).clock)
    let _i5 ← modify (fun s => { s with local2 := { s.local2 with clock := i4 } })
    let i7 ← pure ((p1).clock)
    let i8 ← Zig.callC (Io_Clock_now i7 p0)
    let i9 ← pure ((p1).raw)
    let i10 ← Zig.callRC (Io_Timestamp_addDuration i8 i9)
    let _i11 ← modify (fun s => { s with local2 := { s.local2 with raw := i10 } })
    pure (.ret (← get).local2)) : Zig.CM Tgt Io_Clock_Timestamp_fromNowLocals Io_Clock_Timestamp_fromNowExit).run' (default : Io_Clock_Timestamp_fromNowLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Clock_Timestamp_fromNow

structure Io_Event_isSetLocals where
  deriving Inhabited

inductive Io_Event_isSetExit where
  | ret (v : Bool)
  | br2 (v : Bool)

def Io_Event_isSet [Ext] (p0 : Zig.Ptr) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    let i1 ← Zig.atomicLoadAsC (Io_Event) Zig.AtomicOrder.acquire 4 p0
    match ← ((do
      match i1 with
      | .is_set => (do
        pure (.br2 true))
      | .unset | .waiting => (do
        pure (.br2 false))) : Zig.CM Tgt Io_Event_isSetLocals Io_Event_isSetExit) with
    | .br2 v2 => (do
      pure (.ret v2))
    | e => pure e) : Zig.CM Tgt Io_Event_isSetLocals Io_Event_isSetExit).run' (default : Io_Event_isSetLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_Event_isSet

structure Io_Event_resetLocals where
  deriving Inhabited

inductive Io_Event_resetExit where
  | ret

def Io_Event_reset [Ext] (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i1 ← Zig.atomicStoreAsC Zig.AtomicOrder.relaxed 4 p0 Io_Event.unset
    pure .ret) : Zig.CM Tgt Io_Event_resetLocals Io_Event_resetExit).run' (default : Io_Event_resetLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Io_Event_reset

structure Io_futexWake__anon_4452949d4fe3Locals where
  deriving Inhabited

inductive Io_futexWake__anon_4452949d4fe3Exit where
  | ret
  | br3

def Io_futexWake__anon_4452949d4fe3 [Ext] (p0 : Io) (p1 : Zig.Ptr) (p2 : BitVec 32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p2 == (0 : BitVec 32))
      if i4 then (do
        pure .ret)
      else (do
        pure .br3)) : Zig.CM Tgt Io_futexWake__anon_4452949d4fe3Locals Io_futexWake__anon_4452949d4fe3Exit) with
    | .br3 => (do
      let i8 ← pure ((p0).vtable)
      let i9 ← Zig.callMC (Zig.ptrProject i8 (·.add 112))
      let i10 ← Zig.load (Zig.Ptr) 8 i9
      let i11 ← pure ((p0).userdata)
      let i12 ← pure (p1)
      let _i13 ← (Zig.callC (Zig.extCall (Ext.call1 i10 i11 i12 p2)))
      pure .ret)
    | e => pure e) : Zig.CM Tgt Io_futexWake__anon_4452949d4fe3Locals Io_futexWake__anon_4452949d4fe3Exit).run' (default : Io_futexWake__anon_4452949d4fe3Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_futexWake__anon_4452949d4fe3

structure Io_Event_setLocals where
  deriving Inhabited

inductive Io_Event_setExit where
  | ret
  | br3

def Io_Event_set [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.atomicRmwAsC Zig.RmwOp.xchg Zig.AtomicOrder.release 4 p0 Io_Event.is_set
    match ← ((do
      match i2 with
      | .waiting => (do
        let i7 ← pure (p0)
        let _i8 ← Zig.callC (Io_futexWake__anon_4452949d4fe3 p1 i7 (4294967295 : BitVec 32))
        pure .br3)
      | .unset | .is_set => (do
        pure .br3)) : Zig.CM Tgt Io_Event_setLocals Io_Event_setExit) with
    | .br3 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt Io_Event_setLocals Io_Event_setExit).run' (default : Io_Event_setLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Event_set

structure Io_Timeout_toDeadlineLocals where
  local2 : Io_Timeout
  deriving Inhabited

inductive Io_Timeout_toDeadlineExit where
  | ret (v : Io_Timeout)
  | br4

def Io_Timeout_toDeadline [Ext] (p0 : Io_Timeout) (p1 : Io) : Zig.ConcM Tgt (Io_Timeout) := do
  let e ← ((do
    let i3 ← pure (Io_Timeout.tag p0)
    match ← ((do
      match i3 with
      | .none => (do
        let _i8 ← modify (fun s => { s with local2 := Io_Timeout.none })
        pure .br4)
      | .duration => (do
        let i10 ← Zig.callRC (Io_Timeout.get_duration p0)
        let _i11 ← modify (fun s => { s with local2 := (Io_Timeout.setTag_deadline s.local2) })
        let i13 ← Zig.callC (Io_Clock_Timestamp_fromNow p1 i10)
        let _i14 ← modify (fun s => { s with local2 := (Io_Timeout.set_deadline (i13) s.local2) })
        pure .br4)
      | .deadline => (do
        let i16 ← Zig.callRC (Io_Timeout.get_deadline p0)
        let _i17 ← modify (fun s => { s with local2 := (Io_Timeout.setTag_deadline s.local2) })
        let _i19 ← modify (fun s => { s with local2 := (Io_Timeout.set_deadline (i16) s.local2) })
        pure .br4)) : Zig.CM Tgt Io_Timeout_toDeadlineLocals Io_Timeout_toDeadlineExit) with
    | .br4 => (do
      let _i21 ← pure ((← get).local2)
      pure (.ret (← get).local2))
    | e => pure e) : Zig.CM Tgt Io_Timeout_toDeadlineLocals Io_Timeout_toDeadlineExit).run' (default : Io_Timeout_toDeadlineLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_Timeout_toDeadline

structure Io_futexWaitTimeout__anon_789ef504e0d5Locals where
  deriving Inhabited

inductive Io_futexWaitTimeout__anon_789ef504e0d5Exit where
  | ret (v : Except Zig.ErrName (Unit))

def Io_futexWaitTimeout__anon_789ef504e0d5 [Ext] (p0 : Io) (p1 : Zig.Ptr) (p2 : Io_Event) (p3 : Io_Timeout) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let i4 ← pure (Io_Event.toBits p2)
    let i5 ← pure (i4)
    let i6 ← pure ((p0).vtable)
    let i7 ← Zig.callMC (Zig.ptrProject i6 (·.add 96))
    let i8 ← Zig.load (Zig.Ptr) 8 i7
    let i9 ← pure ((p0).userdata)
    let i10 ← pure (p1)
    let i11 ← (Zig.callC (Zig.extCall (Ext.call0 i8 i9 i10 i5 p3)))
    pure (.ret i11)) : Zig.CM Tgt Io_futexWaitTimeout__anon_789ef504e0d5Locals Io_futexWaitTimeout__anon_789ef504e0d5Exit).run' (default : Io_futexWaitTimeout__anon_789ef504e0d5Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_futexWaitTimeout__anon_789ef504e0d5

structure Io_Timeout_toDurationFromNowLocals where
  deriving Inhabited

inductive Io_Timeout_toDurationFromNowExit where
  | ret (v : Option (Io_Clock_Duration))
  | br3 (v : Option (Io_Clock_Duration))

def Io_Timeout_toDurationFromNow [Ext] (p0 : Io_Timeout) (p1 : Io) : Zig.ConcM Tgt (Option (Io_Clock_Duration)) := do
  let e ← ((do
    let i2 ← pure (Io_Timeout.tag p0)
    match ← ((do
      match i2 with
      | .none => (do
        pure (.br3 none))
      | .duration => (do
        let i8 ← Zig.callRC (Io_Timeout.get_duration p0)
        let i9 ← pure (some i8)
        pure (.br3 i9))
      | .deadline => (do
        let i11 ← Zig.callRC (Io_Timeout.get_deadline p0)
        let i12 ← Zig.callC (Io_Clock_Timestamp_durationFromNow i11 p1)
        let i13 ← pure (some i12)
        pure (.br3 i13))) : Zig.CM Tgt Io_Timeout_toDurationFromNowLocals Io_Timeout_toDurationFromNowExit) with
    | .br3 v3 => (do
      pure (.ret v3))
    | e => pure e) : Zig.CM Tgt Io_Timeout_toDurationFromNowLocals Io_Timeout_toDurationFromNowExit).run' (default : Io_Timeout_toDurationFromNowLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_Timeout_toDurationFromNow

structure Io_Event_waitTimeoutLocals where
  deriving Inhabited

inductive Io_Event_waitTimeoutExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br8
  | br3
  | br36 (v : Io_Clock_Duration)
  | br20
  | br43
  | br30
  | rep19

def Io_Event_waitTimeout.again19 : Io_Event_waitTimeoutExit → Bool
  | .rep19 => true
  | _ => false

def Io_Event_waitTimeout.loop19 [Ext] (p0 : Zig.Ptr) (p1 : Io) (p2 : Io_Timeout) (i18 : Io_Timeout) : Zig.CM Tgt Io_Event_waitTimeoutLocals Io_Event_waitTimeoutExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i21 ← pure (p0)
    let i22 ← Zig.callC (Io_futexWaitTimeout__anon_789ef504e0d5 p1 i21 Io_Event.waiting p2)
    match i22 with
    | .error _ => (do
      let i24 ← Zig.callRC (Zig.unwrapErr i22)
      let i25 ← pure (i24)
      let i26 ← pure ((.error i25) : Except Zig.ErrName (Unit))
      pure (.ret i26))
    | .ok _v23 => (do
      let i28 ← pure (p0)
      let i29 ← Zig.atomicLoadAsC (Io_Event) Zig.AtomicOrder.acquire 4 i28
      match ← ((do
        match i29 with
        | .unset => (do
          throw (.site Io_Event_waitTimeoutLocals 34 .unreachable))
        | .waiting => (do
          match ← ((do
            let i37 ← Zig.callC (Io_Timeout_toDurationFromNow i18 p1)
            let i38 ← pure ((i37).isSome)
            if i38 then (do
              let i40 ← Zig.optPayload i37
              pure (.br36 i40))
            else (do
              pure .br20)) : Zig.CM Tgt Io_Event_waitTimeoutLocals Io_Event_waitTimeoutExit) with
          | .br36 v36 => (do
            match ← ((do
              let i44 ← pure ((v36).raw)
              let i45 ← pure ((i44).nanoseconds)
              let i46 ← pure (Zig.le true i45 (0 : BitVec 96))
              if i46 then (do
                pure (.ret (.error "Timeout" : Except Zig.ErrName (Unit))))
              else (do
                pure .br43)) : Zig.CM Tgt Io_Event_waitTimeoutLocals Io_Event_waitTimeoutExit) with
            | .br43 => (do
              pure .br30)
            | e => pure e)
          | e => pure e)
        | .is_set => (do
          pure (.ret (.ok () : Except Zig.ErrName (Unit))))) : Zig.CM Tgt Io_Event_waitTimeoutLocals Io_Event_waitTimeoutExit) with
      | .br30 => (do
        pure .br20)
      | e => pure e)) : Zig.CM Tgt Io_Event_waitTimeoutLocals Io_Event_waitTimeoutExit) with
  | .br20 => (do
    pure .rep19)
  | e => pure e

def Io_Event_waitTimeout [Ext] (p0 : Zig.Ptr) (p1 : Io) (p2 : Io_Timeout) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    match ← ((do
      let i4 ← Zig.cmpxchgAsC Zig.AtomicOrder.acquire Zig.AtomicOrder.acquire 4 p0 Io_Event.unset Io_Event.waiting
      let i5 ← pure ((i4).isSome)
      if i5 then (do
        let i7 ← Zig.optPayload i4
        match ← ((do
          match i7 with
          | .unset => (do
            throw (.site Io_Event_waitTimeoutLocals 12 .unreachable))
          | .waiting => (do
            pure .br8)
          | .is_set => (do
            pure (.ret (.ok () : Except Zig.ErrName (Unit))))) : Zig.CM Tgt Io_Event_waitTimeoutLocals Io_Event_waitTimeoutExit) with
        | .br8 => (do
          pure .br3)
        | e => pure e)
      else (do
        pure .br3)) : Zig.CM Tgt Io_Event_waitTimeoutLocals Io_Event_waitTimeoutExit) with
    | .br3 => (do
      let i18 ← Zig.callC (Io_Timeout_toDeadline p2 p1)
      Zig.loop (Io_Event_waitTimeout.loop19 p0 p1 p2 i18) Io_Event_waitTimeout.again19)
    | e => pure e) : Zig.CM Tgt Io_Event_waitTimeoutLocals Io_Event_waitTimeoutExit).run' (default : Io_Event_waitTimeoutLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_Event_waitTimeout.loop19 Io_Event_waitTimeout

structure Io_futexWaitUncancelable__anon_db8d73c2f746Locals where
  deriving Inhabited

inductive Io_futexWaitUncancelable__anon_db8d73c2f746Exit where
  | ret

def Io_futexWaitUncancelable__anon_db8d73c2f746 [Ext] (p0 : Io) (p1 : Zig.Ptr) (p2 : Io_Event) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← pure (Io_Event.toBits p2)
    let i4 ← pure (i3)
    let i5 ← pure ((p0).vtable)
    let i6 ← Zig.callMC (Zig.ptrProject i5 (·.add 104))
    let i7 ← Zig.load (Zig.Ptr) 8 i6
    let i8 ← pure ((p0).userdata)
    let i9 ← pure (p1)
    let _i10 ← (Zig.callC (Zig.extCall (Ext.call1 i7 i8 i9 i4)))
    pure .ret) : Zig.CM Tgt Io_futexWaitUncancelable__anon_db8d73c2f746Locals Io_futexWaitUncancelable__anon_db8d73c2f746Exit).run' (default : Io_futexWaitUncancelable__anon_db8d73c2f746Locals)
  match e with
  | .ret => pure ()

attribute [zig_run] Io_futexWaitUncancelable__anon_db8d73c2f746

structure Io_Event_waitUncancelableLocals where
  deriving Inhabited

inductive Io_Event_waitUncancelableExit where
  | ret
  | br7
  | br2
  | br18
  | rep17

def Io_Event_waitUncancelable.again17 : Io_Event_waitUncancelableExit → Bool
  | .rep17 => true
  | _ => false

def Io_Event_waitUncancelable.loop17 [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i19 ← pure (p0)
    let _i20 ← Zig.callC (Io_futexWaitUncancelable__anon_db8d73c2f746 p1 i19 Io_Event.waiting)
    let i21 ← pure (p0)
    let i22 ← Zig.atomicLoadAsC (Io_Event) Zig.AtomicOrder.acquire 4 i21
    match i22 with
    | .unset => (do
      throw (.site Io_Event_waitUncancelableLocals 26 .unreachable))
    | .waiting => (do
      pure .br18)
    | .is_set => (do
      pure .ret)) : Zig.CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit) with
  | .br18 => (do
    pure .rep17)
  | e => pure e

def Io_Event_waitUncancelable [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    match ← ((do
      let i3 ← Zig.cmpxchgAsC Zig.AtomicOrder.acquire Zig.AtomicOrder.acquire 4 p0 Io_Event.unset Io_Event.waiting
      let i4 ← pure ((i3).isSome)
      if i4 then (do
        let i6 ← Zig.optPayload i3
        match ← ((do
          match i6 with
          | .unset => (do
            throw (.site Io_Event_waitUncancelableLocals 11 .unreachable))
          | .waiting => (do
            pure .br7)
          | .is_set => (do
            pure .ret)) : Zig.CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit) with
        | .br7 => (do
          pure .br2)
        | e => pure e)
      else (do
        pure .br2)) : Zig.CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit) with
    | .br2 => (do
      Zig.loop (Io_Event_waitUncancelable.loop17 p0 p1) Io_Event_waitUncancelable.again17)
    | e => pure e) : Zig.CM Tgt Io_Event_waitUncancelableLocals Io_Event_waitUncancelableExit).run' (default : Io_Event_waitUncancelableLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Event_waitUncancelable.loop17 Io_Event_waitUncancelable

structure Io_futexWaitUncancelable__anon_66142888cd0bLocals where
  deriving Inhabited

inductive Io_futexWaitUncancelable__anon_66142888cd0bExit where
  | ret

def Io_futexWaitUncancelable__anon_66142888cd0b [Ext] (p0 : Io) (p1 : Zig.Ptr) (p2 : Io_Mutex_State) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← pure (Io_Mutex_State.toBits p2)
    let i4 ← pure (i3)
    let i5 ← pure ((p0).vtable)
    let i6 ← Zig.callMC (Zig.ptrProject i5 (·.add 104))
    let i7 ← Zig.load (Zig.Ptr) 8 i6
    let i8 ← pure ((p0).userdata)
    let i9 ← pure (p1)
    let _i10 ← (Zig.callC (Zig.extCall (Ext.call1 i7 i8 i9 i4)))
    pure .ret) : Zig.CM Tgt Io_futexWaitUncancelable__anon_66142888cd0bLocals Io_futexWaitUncancelable__anon_66142888cd0bExit).run' (default : Io_futexWaitUncancelable__anon_66142888cd0bLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Io_futexWaitUncancelable__anon_66142888cd0b

structure Io_Mutex_lockUncancelableLocals where
  deriving Inhabited

inductive Io_Mutex_lockUncancelableExit where
  | ret
  | br4 (v : Option (Io_Mutex_State))
  | br2 (v : Io_Mutex_State)
  | br13
  | br26 (v : Io_Mutex_State)
  | br24
  | br22
  | rep23

def Io_Mutex_lockUncancelable.again23 : Io_Mutex_lockUncancelableExit → Bool
  | .rep23 => true
  | _ => false

def Io_Mutex_lockUncancelable.loop23 [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i25 ← pure p0
    match ← ((do
      let i27 ← pure i25
      let i28 ← Zig.atomicRmwAsC Zig.RmwOp.xchg Zig.AtomicOrder.acquire 4 i27 Io_Mutex_State.contended
      pure (.br26 i28)) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit) with
    | .br26 v26 => (do
      let i30 ← pure (v26 != Io_Mutex_State.unlocked)
      if i30 then (do
        let i32 ← pure p0
        let i33 ← pure i32
        let i34 ← pure (i33)
        let _i35 ← Zig.callC (Io_futexWaitUncancelable__anon_66142888cd0b p1 i34 Io_Mutex_State.contended)
        pure .br24)
      else (do
        pure .br22))
    | e => pure e) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit) with
  | .br24 => (do
    pure .rep23)
  | e => pure e

def Io_Mutex_lockUncancelable [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    match ← ((do
      let i3 ← pure p0
      match ← ((do
        let i5 ← pure i3
        let i6 ← Zig.cmpxchgAsC Zig.AtomicOrder.acquire Zig.AtomicOrder.relaxed 4 i5 Io_Mutex_State.unlocked Io_Mutex_State.locked_once
        pure (.br4 i6)) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit) with
      | .br4 v4 => (do
        let i8 ← pure ((v4).isSome)
        if i8 then (do
          let i10 ← Zig.optPayload v4
          pure (.br2 i10))
        else (do
          pure .ret))
      | e => pure e) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit) with
    | .br2 v2 => (do
      match ← ((do
        let i14 ← pure (v2 == Io_Mutex_State.contended)
        if i14 then (do
          let i16 ← pure p0
          let i17 ← pure i16
          let i18 ← pure (i17)
          let _i19 ← Zig.callC (Io_futexWaitUncancelable__anon_66142888cd0b p1 i18 Io_Mutex_State.contended)
          pure .br13)
        else (do
          pure .br13)) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit) with
      | .br13 => (do
        match ← ((do
          Zig.loop (Io_Mutex_lockUncancelable.loop23 p0 p1) Io_Mutex_lockUncancelable.again23) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit) with
        | .br22 => (do
          pure .ret)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Mutex_lockUncancelableLocals Io_Mutex_lockUncancelableExit).run' (default : Io_Mutex_lockUncancelableLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Mutex_lockUncancelable.loop23 Io_Mutex_lockUncancelable

structure Io_futexWake__anon_abb0e28be9a9Locals where
  deriving Inhabited

inductive Io_futexWake__anon_abb0e28be9a9Exit where
  | ret
  | br3

def Io_futexWake__anon_abb0e28be9a9 [Ext] (p0 : Io) (p1 : Zig.Ptr) (p2 : BitVec 32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p2 == (0 : BitVec 32))
      if i4 then (do
        pure .ret)
      else (do
        pure .br3)) : Zig.CM Tgt Io_futexWake__anon_abb0e28be9a9Locals Io_futexWake__anon_abb0e28be9a9Exit) with
    | .br3 => (do
      let i8 ← pure ((p0).vtable)
      let i9 ← Zig.callMC (Zig.ptrProject i8 (·.add 112))
      let i10 ← Zig.load (Zig.Ptr) 8 i9
      let i11 ← pure ((p0).userdata)
      let i12 ← pure (p1)
      let _i13 ← (Zig.callC (Zig.extCall (Ext.call1 i10 i11 i12 p2)))
      pure .ret)
    | e => pure e) : Zig.CM Tgt Io_futexWake__anon_abb0e28be9a9Locals Io_futexWake__anon_abb0e28be9a9Exit).run' (default : Io_futexWake__anon_abb0e28be9a9Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_futexWake__anon_abb0e28be9a9

structure Io_Mutex_unlockLocals where
  deriving Inhabited

inductive Io_Mutex_unlockExit where
  | ret
  | br3 (v : Io_Mutex_State)
  | br7

def Io_Mutex_unlock [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    match ← ((do
      let i4 ← pure i2
      let i5 ← Zig.atomicRmwAsC Zig.RmwOp.xchg Zig.AtomicOrder.release 4 i4 Io_Mutex_State.unlocked
      pure (.br3 i5)) : Zig.CM Tgt Io_Mutex_unlockLocals Io_Mutex_unlockExit) with
    | .br3 v3 => (do
      match ← ((do
        match v3 with
        | .unlocked => (do
          throw (.site Io_Mutex_unlockLocals 11 .unreachable))
        | .locked_once => (do
          pure .br7)
        | .contended => (do
          let i14 ← pure p0
          let i15 ← pure i14
          let i16 ← pure (i15)
          let _i17 ← Zig.callC (Io_futexWake__anon_abb0e28be9a9 p1 i16 (1 : BitVec 32))
          pure .br7)) : Zig.CM Tgt Io_Mutex_unlockLocals Io_Mutex_unlockExit) with
      | .br7 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Mutex_unlockLocals Io_Mutex_unlockExit).run' (default : Io_Mutex_unlockLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Mutex_unlock

structure Io_Timestamp_withClockLocals where
  local2 : Io_Clock_Timestamp
  deriving Inhabited

inductive Io_Timestamp_withClockExit where
  | ret (v : Io_Clock_Timestamp)

def Io_Timestamp_withClock (p0 : Io_Timestamp) (p1 : Io_Clock) : Zig.Result (Io_Clock_Timestamp) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local2 := { s.local2 with raw := p0 } })
    let _i6 ← modify (fun s => { s with local2 := { s.local2 with clock := p1 } })
    pure (.ret (← get).local2)) : Zig.M Io_Timestamp_withClockLocals Io_Timestamp_withClockExit).run' (default : Io_Timestamp_withClockLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Timestamp_withClock

structure debug_assertLocals where
  deriving Inhabited

inductive debug_assertExit where
  | ret
  | br1

def debug_assert (p0 : Bool) : Zig.Result (Unit) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (!p0)
      if i2 then (do
        throw (.site debug_assertLocals 4 .unreachable))
      else (do
        pure .br1)) : Zig.M debug_assertLocals debug_assertExit) with
    | .br1 => (do
      pure .ret)
    | e => pure e) : Zig.M debug_assertLocals debug_assertExit).run' (default : debug_assertLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] debug_assert

structure addLocals where
  deriving Inhabited

inductive addExit where
  | ret

def add [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let _i3 ← Zig.callC (Io_Mutex_lockUncancelable i2 p1)
    let i4 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
    let i5 ← Zig.load (BitVec 32) 4 i4
    let i6 ← Zig.add false i5 (3 : BitVec 32)
    let _i7 ← Zig.store (α := BitVec 32) 4 i4 i6
    let i8 ← pure p0
    let _i9 ← Zig.callC (Io_Mutex_unlock i8 p1)
    let i10 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
    let _i11 ← Zig.callC (Io_Event_set i10 p1)
    pure .ret) : Zig.CM Tgt addLocals addExit).run' (default : addLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] add

structure nextLocals where
  deriving Inhabited

inductive nextExit where
  | ret (v : BitVec 32)

def next [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let i2 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
    let _i3 ← Zig.callC (Io_Event_waitUncancelable i2 p1)
    let i4 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
    let i5 ← pure (i4)
    let i6 ← Zig.callC (Io_Event_isSet i5)
    let _i7 ← Zig.callRC (debug_assert i6)
    let i8 ← pure p0
    let _i9 ← Zig.callC (Io_Mutex_lockUncancelable i8 p1)
    let i10 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
    let i11 ← Zig.load (BitVec 32) 4 i10
    let i12 ← pure p0
    let _i13 ← Zig.callC (Io_Mutex_unlock i12 p1)
    pure (.ret i11)) : Zig.CM Tgt nextLocals nextExit).run' (default : nextLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] next

structure solvePausedLocals where
  i : BitVec 32
  deriving Inhabited

inductive solvePausedExit where
  | ret (v : Except Zig.ErrName (Verdict))
  | br15
  | br22
  | br33
  | br13
  | br9
  | br7
  | rep8

def solvePaused.again8 : solvePausedExit → Bool
  | .rep8 => true
  | _ => false

def solvePaused.loop8 [Ext] (p0 : Io) (p1 : Solver) (p2 : Zig.Ptr) (p3 : Io_Timestamp) (p4 : BitVec 32) : Zig.CM Tgt solvePausedLocals solvePausedExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i10 ← pure ((← get).i)
    let i11 ← pure (Zig.lt false i10 p4)
    if i11 then (do
      match ← ((do
        let i14 ← Zig.callC (Io_Clock_now Io_Clock.awake p0)
        match ← ((do
          let i16 ← pure ((i14).nanoseconds)
          let i17 ← pure ((p3).nanoseconds)
          let i18 ← pure (Zig.ge true i16 i17)
          if i18 then (do
            pure (.ret (.ok Verdict.expired : Except Zig.ErrName (Verdict))))
          else (do
            pure .br15)) : Zig.CM Tgt solvePausedLocals solvePausedExit) with
        | .br15 => (do
          match ← ((do
            let i23 ← pure ((p1).step)
            let i24 ← pure ((p1).ctx)
            let i25 ← (Zig.callC (Zig.extCall (Ext.call3 i23 i24)))
            if i25 then (do
              pure (.ret (.ok Verdict.solved : Except Zig.ErrName (Verdict))))
            else (do
              pure .br22)) : Zig.CM Tgt solvePausedLocals solvePausedExit) with
          | .br22 => (do
            let i29 ← Zig.callRC (Io_Timestamp_withClock p3 Io_Clock.awake)
            let i30 ← pure (Io_Timeout.deadline i29)
            let i31 ← Zig.callC (Io_Event_waitTimeout p2 p0 i30)
            let i32 ← pure (Zig.isNonErr i31)
            match ← ((do
              if i32 then (do
                pure .br33)
              else (do
                let i36 ← Zig.callRC (Zig.unwrapErr i31)
                if i36 == "Timeout" then (do
                  pure .br33)
                else (do
                  if i36 == "Canceled" then (do
                    pure (.ret (.error "Canceled" : Except Zig.ErrName (Verdict))))
                  else (do
                    throw (.site solvePausedLocals 38 .panic))))) : Zig.CM Tgt solvePausedLocals solvePausedExit) with
            | .br33 => (do
              pure .br13)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.CM Tgt solvePausedLocals solvePausedExit) with
      | .br13 => (do
        let i43 ← pure ((← get).i)
        let i44 ← Zig.add false i43 (1 : BitVec 32)
        let _i45 ← modify (fun s => { s with i := i44 })
        pure .br9)
      | e => pure e)
    else (do
      pure .br7)) : Zig.CM Tgt solvePausedLocals solvePausedExit) with
  | .br9 => (do
    pure .rep8)
  | e => pure e

def solvePaused [Ext] (p0 : Io) (p1 : Solver) (p2 : Zig.Ptr) (p3 : Io_Timestamp) (p4 : BitVec 32) : Zig.ConcM Tgt (Except Zig.ErrName (Verdict)) := do
  let e ← ((do
    let _i6 ← modify (fun s => { s with i := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (solvePaused.loop8 p0 p1 p2 p3 p4) solvePaused.again8) : Zig.CM Tgt solvePausedLocals solvePausedExit) with
    | .br7 => (do
      pure (.ret (.ok Verdict.capped : Except Zig.ErrName (Verdict))))
    | e => pure e) : Zig.CM Tgt solvePausedLocals solvePausedExit).run' (default : solvePausedLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] solvePaused.loop8 solvePaused

structure solvePausedWithinLocals where
  deriving Inhabited

inductive solvePausedWithinExit where
  | ret (v : Except Zig.ErrName (Verdict))

def solvePausedWithin [Ext] (p0 : Io) (p1 : Solver) (p2 : Zig.Ptr) (p3 : Io_Duration) (p4 : BitVec 32) : Zig.ConcM Tgt (Except Zig.ErrName (Verdict)) := do
  let e ← ((do
    let i5 ← Zig.callC (Io_Clock_now Io_Clock.awake p0)
    let i6 ← Zig.callRC (Io_Timestamp_addDuration i5 p3)
    let i7 ← Zig.callC (solvePaused p0 p1 p2 i6 p4)
    pure (.ret i7)) : Zig.CM Tgt solvePausedWithinLocals solvePausedWithinExit).run' (default : solvePausedWithinLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] solvePausedWithin

structure nextPausedLocals where
  deriving Inhabited

inductive nextPausedExit where
  | ret (v : BitVec 32)
  | br5

def nextPaused [Ext] (p0 : Zig.Ptr) (p1 : Io) (p2 : Solver) (p3 : Io_Duration) (p4 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    match ← ((do
      let i6 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
      let i7 ← Zig.callC (solvePausedWithin p1 p2 i6 p3 p4)
      let i8 ← pure (Zig.isNonErr i7)
      if i8 then (do
        let _i10 ← Zig.callRC (Zig.unwrapPayload i7)
        pure .br5)
      else (do
        let _i12 ← Zig.callRC (Zig.unwrapErr i7)
        let _i13 ← Zig.callRC (Zig.unwrapErr i7)
        pure .br5)) : Zig.CM Tgt nextPausedLocals nextPausedExit) with
    | .br5 => (do
      let i15 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
      let _i16 ← Zig.callC (Io_Event_waitUncancelable i15 p1)
      let i17 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
      let i18 ← pure (i17)
      let i19 ← Zig.callC (Io_Event_isSet i18)
      let _i20 ← Zig.callRC (debug_assert i19)
      let i21 ← pure p0
      let _i22 ← Zig.callC (Io_Mutex_lockUncancelable i21 p1)
      let i23 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
      let i24 ← Zig.load (BitVec 32) 4 i23
      let i25 ← pure p0
      let _i26 ← Zig.callC (Io_Mutex_unlock i25 p1)
      pure (.ret i24))
    | e => pure e) : Zig.CM Tgt nextPausedLocals nextPausedExit).run' (default : nextPausedLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] nextPaused

structure nextTimedLocals where
  deriving Inhabited

inductive nextTimedExit where
  | ret (v : BitVec 32)
  | br3

def nextTimed [Ext] (p0 : Zig.Ptr) (p1 : Io) (p2 : Io_Timeout) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    match ← ((do
      let i4 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
      let i5 ← Zig.callC (Io_Event_waitTimeout i4 p1 p2)
      let i6 ← pure (Zig.isNonErr i5)
      if i6 then (do
        pure .br3)
      else (do
        let _i9 ← Zig.callRC (Zig.unwrapErr i5)
        let i10 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
        let _i11 ← Zig.callC (Io_Event_waitUncancelable i10 p1)
        pure .br3)) : Zig.CM Tgt nextTimedLocals nextTimedExit) with
    | .br3 => (do
      let i13 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
      let i14 ← pure (i13)
      let i15 ← Zig.callC (Io_Event_isSet i14)
      let _i16 ← Zig.callRC (debug_assert i15)
      let i17 ← pure p0
      let _i18 ← Zig.callC (Io_Mutex_lockUncancelable i17 p1)
      let i19 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
      let i20 ← Zig.load (BitVec 32) 4 i19
      let i21 ← pure p0
      let _i22 ← Zig.callC (Io_Mutex_unlock i21 p1)
      pure (.ret i20))
    | e => pure e) : Zig.CM Tgt nextTimedLocals nextTimedExit).run' (default : nextTimedLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] nextTimed

structure twiceLocals where
  b : Zig.Ptr
  deriving Inhabited

inductive twiceExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br18 (v : Zig.ThreadId)

def twice [Ext] (p0 : Io) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 12 4
  let e ← ((do
    let i1 ← pure (← get).b
    let _i2 ← Zig.store (α := Box) 4 i1 ({ m := ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex), ev := Io_Event.unset, v := (0 : BitVec 32) } : Box)
    let i3 ← pure (i1, p0)
    let i4 ← Zig.spawnC (Tgt.add i3)
    match i4 with
    | .error _ => (do
      let i6 ← Zig.callRC (Zig.unwrapErr i4)
      let i7 ← pure (i6)
      let i8 ← pure ((.error i7) : Except Zig.ErrName (BitVec 32))
      pure (.ret i8))
    | .ok v5 => (do
      let i10 ← Zig.callC (next i1 p0)
      let i11 ← Zig.callMC (Zig.ptrProject i1 (·.add 4))
      let _i12 ← Zig.callC (Io_Event_reset i11)
      let i13 ← Zig.callMC (Zig.ptrProject i1 (·.add 4))
      let i14 ← pure (i13)
      let i15 ← Zig.callC (Io_Event_isSet i14)
      let i16 ← pure (!i15)
      let _i17 ← Zig.callRC (debug_assert i16)
      match ← ((do
        let i19 ← pure (i1, p0)
        let i20 ← Zig.spawnC (Tgt.add i19)
        let i21 ← pure (Zig.isNonErr i20)
        if i21 then (do
          let i23 ← Zig.callRC (Zig.unwrapPayload i20)
          pure (.br18 i23))
        else (do
          let _i25 ← Zig.callRC (Zig.unwrapErr i20)
          let i26 ← Zig.callRC (Zig.unwrapErr i20)
          let _i27 ← Zig.joinC v5
          let i28 ← pure (i26)
          let i29 ← pure ((.error i28) : Except Zig.ErrName (BitVec 32))
          pure (.ret i29))) : Zig.CM Tgt twiceLocals twiceExit) with
      | .br18 v18 => (do
        let i31 ← Zig.callC (next i1 p0)
        let _i32 ← Zig.joinC v5
        let _i33 ← Zig.joinC v18
        let i34 ← Zig.mul false (10 : BitVec 32) i10
        let i35 ← Zig.add false i34 i31
        let i36 ← pure ((.ok i35) : Except Zig.ErrName (BitVec 32))
        pure (.ret i36))
      | e => pure e)) : Zig.CM Tgt twiceLocals twiceExit).run' { (default : twiceLocals) with b := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] twice

structure twicePausedLocals where
  b : Zig.Ptr
  deriving Inhabited

inductive twicePausedExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br21 (v : Zig.ThreadId)

def twicePaused [Ext] (p0 : Io) (p1 : Solver) (p2 : Io_Duration) (p3 : BitVec 32) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s4 ← Zig.allocStack 12 4
  let e ← ((do
    let i4 ← pure (← get).b
    let _i5 ← Zig.store (α := Box) 4 i4 ({ m := ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex), ev := Io_Event.unset, v := (0 : BitVec 32) } : Box)
    let i6 ← pure (i4, p0)
    let i7 ← Zig.spawnC (Tgt.add i6)
    match i7 with
    | .error _ => (do
      let i9 ← Zig.callRC (Zig.unwrapErr i7)
      let i10 ← pure (i9)
      let i11 ← pure ((.error i10) : Except Zig.ErrName (BitVec 32))
      pure (.ret i11))
    | .ok v8 => (do
      let i13 ← Zig.callC (nextPaused i4 p0 p1 p2 p3)
      let i14 ← Zig.callMC (Zig.ptrProject i4 (·.add 4))
      let _i15 ← Zig.callC (Io_Event_reset i14)
      let i16 ← Zig.callMC (Zig.ptrProject i4 (·.add 4))
      let i17 ← pure (i16)
      let i18 ← Zig.callC (Io_Event_isSet i17)
      let i19 ← pure (!i18)
      let _i20 ← Zig.callRC (debug_assert i19)
      match ← ((do
        let i22 ← pure (i4, p0)
        let i23 ← Zig.spawnC (Tgt.add i22)
        let i24 ← pure (Zig.isNonErr i23)
        if i24 then (do
          let i26 ← Zig.callRC (Zig.unwrapPayload i23)
          pure (.br21 i26))
        else (do
          let _i28 ← Zig.callRC (Zig.unwrapErr i23)
          let i29 ← Zig.callRC (Zig.unwrapErr i23)
          let _i30 ← Zig.joinC v8
          let i31 ← pure (i29)
          let i32 ← pure ((.error i31) : Except Zig.ErrName (BitVec 32))
          pure (.ret i32))) : Zig.CM Tgt twicePausedLocals twicePausedExit) with
      | .br21 v21 => (do
        let i34 ← Zig.callC (nextPaused i4 p0 p1 p2 p3)
        let _i35 ← Zig.joinC v8
        let _i36 ← Zig.joinC v21
        let i37 ← Zig.mul false (10 : BitVec 32) i13
        let i38 ← Zig.add false i37 i34
        let i39 ← pure ((.ok i38) : Except Zig.ErrName (BitVec 32))
        pure (.ret i39))
      | e => pure e)) : Zig.CM Tgt twicePausedLocals twicePausedExit).run' { (default : twicePausedLocals) with b := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] twicePaused

structure twiceTimedLocals where
  b : Zig.Ptr
  deriving Inhabited

inductive twiceTimedExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br19 (v : Zig.ThreadId)

def twiceTimed [Ext] (p0 : Io) (p1 : Io_Timeout) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s2 ← Zig.allocStack 12 4
  let e ← ((do
    let i2 ← pure (← get).b
    let _i3 ← Zig.store (α := Box) 4 i2 ({ m := ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex), ev := Io_Event.unset, v := (0 : BitVec 32) } : Box)
    let i4 ← pure (i2, p0)
    let i5 ← Zig.spawnC (Tgt.add i4)
    match i5 with
    | .error _ => (do
      let i7 ← Zig.callRC (Zig.unwrapErr i5)
      let i8 ← pure (i7)
      let i9 ← pure ((.error i8) : Except Zig.ErrName (BitVec 32))
      pure (.ret i9))
    | .ok v6 => (do
      let i11 ← Zig.callC (nextTimed i2 p0 p1)
      let i12 ← Zig.callMC (Zig.ptrProject i2 (·.add 4))
      let _i13 ← Zig.callC (Io_Event_reset i12)
      let i14 ← Zig.callMC (Zig.ptrProject i2 (·.add 4))
      let i15 ← pure (i14)
      let i16 ← Zig.callC (Io_Event_isSet i15)
      let i17 ← pure (!i16)
      let _i18 ← Zig.callRC (debug_assert i17)
      match ← ((do
        let i20 ← pure (i2, p0)
        let i21 ← Zig.spawnC (Tgt.add i20)
        let i22 ← pure (Zig.isNonErr i21)
        if i22 then (do
          let i24 ← Zig.callRC (Zig.unwrapPayload i21)
          pure (.br19 i24))
        else (do
          let _i26 ← Zig.callRC (Zig.unwrapErr i21)
          let i27 ← Zig.callRC (Zig.unwrapErr i21)
          let _i28 ← Zig.joinC v6
          let i29 ← pure (i27)
          let i30 ← pure ((.error i29) : Except Zig.ErrName (BitVec 32))
          pure (.ret i30))) : Zig.CM Tgt twiceTimedLocals twiceTimedExit) with
      | .br19 v19 => (do
        let i32 ← Zig.callC (nextTimed i2 p0 p1)
        let _i33 ← Zig.joinC v6
        let _i34 ← Zig.joinC v19
        let i35 ← Zig.mul false (10 : BitVec 32) i11
        let i36 ← Zig.add false i35 i32
        let i37 ← pure ((.ok i36) : Except Zig.ErrName (BitVec 32))
        pure (.ret i37))
      | e => pure e)) : Zig.CM Tgt twiceTimedLocals twiceTimedExit).run' { (default : twiceTimedLocals) with b := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] twiceTimed

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch [Ext] : Tgt → Zig.ConcM Tgt Unit
  | .add a =>
    let (capture0, capture1) := a
    discard (add capture0 capture1)

attribute [zig_run] dispatch

end EventReuse