-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","io_model":"translated","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
-- air2lean-interfaces: {"ext":[{"field":"call0","type":"fn (?*anyopaque, *const u32, u32) void"}],"interfaces":[{"contract":"Zig.IoFutexImpl","interface":"std.Io","premise":"EXT-05","struct":"Io.VTable"}]}
import ZigLean


namespace IoOpen.IoFutex

structure Io where
  userdata : Option (Zig.Ptr)
  vtable : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io :=
  Zig.Enc.record 16 8 (fun (v : Io) => (v.userdata, v.vtable)) (fun t => ({ userdata := t.1, vtable := t.2 } : Io)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Zig.Ptr))))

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

structure Counter where
  io : Io
  m : Io_Mutex
  n : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Counter :=
  Zig.Enc.record 24 8 (fun (v : Counter) => (v.io, v.m, v.n)) (fun t => ({ io := t.1, m := t.2.1, n := t.2.2 } : Counter)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Io)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Io_Mutex)) (Zig.Enc.Parts.last 20 (inferInstance : Zig.Enc (BitVec 32)))))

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

structure atomic_Value_u32 where
  raw : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc atomic_Value_u32 :=
  Zig.Enc.record 4 4 (fun (v : atomic_Value_u32) => (v.raw)) (fun t => ({ raw := t } : atomic_Value_u32)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 32)))

structure Io_Condition_State where
  waiters : BitVec 16
  signals : BitVec 16
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed Io_Condition_State 32 where
  toBits v := ((Zig.Packed.toBits v.waiters).setWidth 32 <<< 0) ||| ((Zig.Packed.toBits v.signals).setWidth 32 <<< 16)
  ofBits b := { waiters := Zig.Packed.get b 0, signals := Zig.Packed.get b 16 }

instance : Zig.Enc Io_Condition_State where
  size := 4
  align := 4
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 32 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

structure atomic_Value_Io_Condition_State where
  raw : Io_Condition_State
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc atomic_Value_Io_Condition_State :=
  Zig.Enc.record 4 4 (fun (v : atomic_Value_Io_Condition_State) => (v.raw)) (fun t => ({ raw := t } : atomic_Value_Io_Condition_State)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Io_Condition_State)))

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

structure Io_Condition where
  state : atomic_Value_Io_Condition_State
  epoch : atomic_Value_u32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Condition :=
  Zig.Enc.record 8 4 (fun (v : Io_Condition) => (v.state, v.epoch)) (fun t => ({ state := t.1, epoch := t.2 } : Io_Condition)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (atomic_Value_Io_Condition_State)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (atomic_Value_u32))))

structure Io_Semaphore where
  mutex : Io_Mutex
  cond : Io_Condition
  permits : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Semaphore :=
  Zig.Enc.record 24 8 (fun (v : Io_Semaphore) => (v.mutex, v.cond, v.permits)) (fun t => ({ mutex := t.1, cond := t.2.1, permits := t.2.2 } : Io_Semaphore)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (Io_Mutex)) (Zig.Enc.Parts.cons 12 (inferInstance : Zig.Enc (Io_Condition)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 64)))))

structure Io_RwLock where
  state : BitVec 64
  mutex : Io_Mutex
  semaphore : Io_Semaphore
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_RwLock :=
  Zig.Enc.record 40 8 (fun (v : Io_RwLock) => (v.state, v.mutex, v.semaphore)) (fun t => ({ state := t.1, mutex := t.2.1, semaphore := t.2.2 } : Io_RwLock)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.cons 32 (inferInstance : Zig.Enc (Io_Mutex)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Io_Semaphore)))))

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

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["ThreadQuotaExceeded", "SystemResources", "OutOfMemory", "LockedMemoryLimitExceeded", "Unexpected", "ConcurrencyUnavailable", "Canceled", "InputOutput", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "WouldBlock", "AccessDenied", "LockViolation", "EndOfStream", "DiskQuota", "FileTooBig", "NoSpaceLeft", "DeviceBusy", "PermissionDenied", "BrokenPipe", "NotOpenForWriting", "NoDevice", "FileBusy", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "Unseekable", "Unimplemented", "CorruptedData", "ReadFailed", "NotTerminalDevice", "NonResizable", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "Unsupported", "WriteFailed", "Overflow", "InvalidDebugInfo", "MissingDebugInfo", "UnsupportedDebugInfo", "StreamTooLong", "NoSymtab", "NoStrtab", "BadSymtab", "TruncatedElfFile", "InvalidCompressedSection", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfClass", "InvalidElfEndian", "MemoryMappingNotSupported", "CrcMismatch", "MappingAlreadyExists", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "InvalidCharacter", "UnsupportedAddrSize", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidOperand", "InvalidRegister", "UnsupportedRegister", "UnsupportedDwarfVersion", "UnsupportedAugmentation", "IncompatibleRegisterSize", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "WindowTooSmall", "Closed", "ParseFailed", "UnresolvedScope", "InvalidEnd", "Incomplete", "NonCanonical", "InvalidDnsPacket", "InvalidHostName", "SectionOversize", "SizeTooSmall", "InvalidSyscallParameters"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

/-- The spawn targets of the program. -/
inductive Tgt where
  | work (a : Zig.Ptr)

/-- The environment's implementations of the open interfaces (`docs/interfaces.md`,
premise EXT-05): `call<i> f args` runs the environment's function at `f`, a pointer that is no
function of the program. -/
class Ext where
  /-- `fn (?*anyopaque, *const u32, u32) void` -/
  call0 : Zig.Ptr → (Option (Zig.Ptr)) → (Zig.Ptr) → (BitVec 32) → Zig.ConcM Tgt (Unit)

/-- The closed program's environment: no function besides the program's. -/
@[reducible] def Ext.closed : Ext where
  call0 _ _ _ _ := throw .illegal

structure Io_futexWake__anon_61005c422fa7Locals where
  deriving Inhabited

inductive Io_futexWake__anon_61005c422fa7Exit where
  | ret
  | br3

def Io_futexWake__anon_61005c422fa7 [Ext] (p0 : Io) (p1 : Zig.Ptr) (p2 : BitVec 32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p2 == (0 : BitVec 32))
      if i4 then (do
        pure .ret)
      else (do
        pure .br3)) : Zig.CM Tgt Io_futexWake__anon_61005c422fa7Locals Io_futexWake__anon_61005c422fa7Exit) with
    | .br3 => (do
      let i8 ← pure ((p0).vtable)
      let i9 ← Zig.callMC (Zig.ptrProject i8 (·.add 112))
      let i10 ← Zig.load (Zig.Ptr) 8 i9
      let i11 ← pure ((p0).userdata)
      let i12 ← pure (p1)
      let _i13 ← (Zig.callC (Zig.extCall (Ext.call0 i10 i11 i12 p2)))
      pure .ret)
    | e => pure e) : Zig.CM Tgt Io_futexWake__anon_61005c422fa7Locals Io_futexWake__anon_61005c422fa7Exit).run' (default : Io_futexWake__anon_61005c422fa7Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_futexWake__anon_61005c422fa7

structure Io_Condition_broadcastLocals where
  prev_state : Io_Condition_State
  deriving Inhabited

inductive Io_Condition_broadcastExit where
  | ret
  | br5 (v : Io_Condition_State)
  | br27 (v : Option (Io_Condition_State))
  | br19 (v : Io_Condition_State)
  | br36 (v : BitVec 32)
  | br12
  | br10
  | rep11

def Io_Condition_broadcast.again11 : Io_Condition_broadcastExit → Bool
  | .rep11 => true
  | _ => false

def Io_Condition_broadcast.loop11 [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i14 ← pure (((← get).prev_state).waiters)
    let i16 ← pure (((← get).prev_state).signals)
    let i17 ← pure (Zig.gt false i14 i16)
    if i17 then (do
      match ← ((do
        let i20 ← pure p0
        let i21 ← pure ((← get).prev_state)
        let i23 ← pure (((← get).prev_state).waiters)
        let i25 ← pure (((← get).prev_state).waiters)
        let i26 ← pure { waiters := i23, signals := i25 : Io_Condition_State }
        match ← ((do
          let i28 ← pure i20
          let i29 ← Zig.cmpxchgWeakAsC Zig.AtomicOrder.release Zig.AtomicOrder.relaxed 4 i28 i21 i26
          pure (.br27 i29)) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit) with
        | .br27 v27 => (do
          let i31 ← pure ((v27).isSome)
          if i31 then (do
            let i33 ← Zig.optPayload v27
            pure (.br19 i33))
          else (do
            let i35 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
            match ← ((do
              let i37 ← pure i35
              let i38 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.release 4 i37 (1 : BitVec 32)
              pure (.br36 i38)) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit) with
            | .br36 _v36 => (do
              let i40 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
              let i41 ← pure i40
              let i42 ← pure (i41)
              let i44 ← pure (((← get).prev_state).waiters)
              let i46 ← pure (((← get).prev_state).signals)
              let i47 ← Zig.sub false i44 i46
              let i48 ← Zig.intCast false false 32 i47 (safe := false)
              let _i49 ← Zig.callC (Io_futexWake__anon_61005c422fa7 p1 i42 i48)
              pure .ret)
            | e => pure e))
        | e => pure e) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit) with
      | .br19 v19 => (do
        let _i51 ← modify (fun s => { s with prev_state := v19 })
        pure .br12)
      | e => pure e)
    else (do
      pure .br10)) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit) with
  | .br12 => (do
    pure .rep11)
  | e => pure e

def Io_Condition_broadcast [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← pure (i3)
    match ← ((do
      let i6 ← pure i4
      let i7 ← Zig.atomicLoadAsC (Io_Condition_State) Zig.AtomicOrder.relaxed 4 i6
      pure (.br5 i7)) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit) with
    | .br5 v5 => (do
      let _i9 ← modify (fun s => { s with prev_state := v5 })
      match ← ((do
        Zig.loop (Io_Condition_broadcast.loop11 p0 p1) Io_Condition_broadcast.again11) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit) with
      | .br10 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Condition_broadcastLocals Io_Condition_broadcastExit).run' (default : Io_Condition_broadcastLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Condition_broadcast.loop11 Io_Condition_broadcast

structure Io_Condition_signalLocals where
  prev_state : Io_Condition_State
  deriving Inhabited

inductive Io_Condition_signalExit where
  | ret
  | br5 (v : Io_Condition_State)
  | br28 (v : Option (Io_Condition_State))
  | br19 (v : Io_Condition_State)
  | br37 (v : BitVec 32)
  | br12
  | br10
  | rep11

def Io_Condition_signal.again11 : Io_Condition_signalExit → Bool
  | .rep11 => true
  | _ => false

def Io_Condition_signal.loop11 [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i14 ← pure (((← get).prev_state).waiters)
    let i16 ← pure (((← get).prev_state).signals)
    let i17 ← pure (Zig.gt false i14 i16)
    if i17 then (do
      match ← ((do
        let i20 ← pure p0
        let i21 ← pure ((← get).prev_state)
        let i23 ← pure (((← get).prev_state).waiters)
        let i25 ← pure (((← get).prev_state).signals)
        let i26 ← Zig.add false i25 (1 : BitVec 16)
        let i27 ← pure { waiters := i23, signals := i26 : Io_Condition_State }
        match ← ((do
          let i29 ← pure i20
          let i30 ← Zig.cmpxchgWeakAsC Zig.AtomicOrder.release Zig.AtomicOrder.relaxed 4 i29 i21 i27
          pure (.br28 i30)) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit) with
        | .br28 v28 => (do
          let i32 ← pure ((v28).isSome)
          if i32 then (do
            let i34 ← Zig.optPayload v28
            pure (.br19 i34))
          else (do
            let i36 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
            match ← ((do
              let i38 ← pure i36
              let i39 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.release 4 i38 (1 : BitVec 32)
              pure (.br37 i39)) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit) with
            | .br37 _v37 => (do
              let i41 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
              let i42 ← pure i41
              let i43 ← pure (i42)
              let _i44 ← Zig.callC (Io_futexWake__anon_61005c422fa7 p1 i43 (1 : BitVec 32))
              pure .ret)
            | e => pure e))
        | e => pure e) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit) with
      | .br19 v19 => (do
        let _i46 ← modify (fun s => { s with prev_state := v19 })
        pure .br12)
      | e => pure e)
    else (do
      pure .br10)) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit) with
  | .br12 => (do
    pure .rep11)
  | e => pure e

def Io_Condition_signal [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← pure (i3)
    match ← ((do
      let i6 ← pure i4
      let i7 ← Zig.atomicLoadAsC (Io_Condition_State) Zig.AtomicOrder.relaxed 4 i6
      pure (.br5 i7)) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit) with
    | .br5 v5 => (do
      let _i9 ← modify (fun s => { s with prev_state := v5 })
      match ← ((do
        Zig.loop (Io_Condition_signal.loop11 p0 p1) Io_Condition_signal.again11) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit) with
      | .br10 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Condition_signalLocals Io_Condition_signalExit).run' (default : Io_Condition_signalLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Condition_signal.loop11 Io_Condition_signal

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
      let _i13 ← (Zig.callC (Zig.extCall (Ext.call0 i10 i11 i12 p2)))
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

structure Io_futexWaitUncancelable__anon_71adb1d04dcdLocals where
  deriving Inhabited

inductive Io_futexWaitUncancelable__anon_71adb1d04dcdExit where
  | ret

def Io_futexWaitUncancelable__anon_71adb1d04dcd [Ext] (p0 : Io) (p1 : Zig.Ptr) (p2 : BitVec 32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← pure (p2)
    let i4 ← pure ((p0).vtable)
    let i5 ← Zig.callMC (Zig.ptrProject i4 (·.add 104))
    let i6 ← Zig.load (Zig.Ptr) 8 i5
    let i7 ← pure ((p0).userdata)
    let i8 ← pure (p1)
    let _i9 ← (Zig.callC (Zig.extCall (Ext.call0 i6 i7 i8 i3)))
    pure .ret) : Zig.CM Tgt Io_futexWaitUncancelable__anon_71adb1d04dcdLocals Io_futexWaitUncancelable__anon_71adb1d04dcdExit).run' (default : Io_futexWaitUncancelable__anon_71adb1d04dcdLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Io_futexWaitUncancelable__anon_71adb1d04dcd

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
    let _i10 ← (Zig.callC (Zig.extCall (Ext.call0 i7 i8 i9 i4)))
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

structure Io_Condition_waitUncancelableLocals where
  epoch : BitVec 32
  prev_state : Io_Condition_State
  deriving Inhabited

inductive Io_Condition_waitUncancelableExit where
  | ret
  | br6 (v : BitVec 32)
  | br13 (v : Io_Condition_State)
  | br11
  | br30 (v : BitVec 32)
  | br39 (v : Io_Condition_State)
  | br61 (v : Option (Io_Condition_State))
  | br51 (v : Io_Condition_State)
  | br46
  | br44
  | br35
  | rep45
  | rep22

def Io_Condition_waitUncancelable.again45 : Io_Condition_waitUncancelableExit → Bool
  | .rep45 => true
  | _ => false

def Io_Condition_waitUncancelable.again22 : Io_Condition_waitUncancelableExit → Bool
  | .rep22 => true
  | _ => false

def Io_Condition_waitUncancelable.loop45 [Ext] (p0 : Zig.Ptr) (p1 : Io) (p2 : Zig.Ptr) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i48 ← pure (((← get).prev_state).signals)
    let i49 ← pure (Zig.gt false i48 (0 : BitVec 16))
    if i49 then (do
      match ← ((do
        let i52 ← pure p0
        let i53 ← pure ((← get).prev_state)
        let i55 ← pure (((← get).prev_state).waiters)
        let i56 ← Zig.sub false i55 (1 : BitVec 16)
        let i58 ← pure (((← get).prev_state).signals)
        let i59 ← Zig.sub false i58 (1 : BitVec 16)
        let i60 ← pure { waiters := i56, signals := i59 : Io_Condition_State }
        match ← ((do
          let i62 ← pure i52
          let i63 ← Zig.cmpxchgWeakAsC Zig.AtomicOrder.acquire Zig.AtomicOrder.relaxed 4 i62 i53 i60
          pure (.br61 i63)) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit) with
        | .br61 v61 => (do
          let i65 ← pure ((v61).isSome)
          if i65 then (do
            let i67 ← Zig.optPayload v61
            pure (.br51 i67))
          else (do
            let _i69 ← Zig.callC (Io_Mutex_lockUncancelable p2 p1)
            pure .ret))
        | e => pure e) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit) with
      | .br51 v51 => (do
        let _i71 ← modify (fun s => { s with prev_state := v51 })
        pure .br46)
      | e => pure e)
    else (do
      pure .br44)) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit) with
  | .br46 => (do
    pure .rep45)
  | e => pure e

def Io_Condition_waitUncancelable.loop22 [Ext] (p0 : Zig.Ptr) (p1 : Io) (p2 : Zig.Ptr) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit := do
  Zig.callMC Zig.tick
  let i23 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
  let i24 ← pure i23
  let i25 ← pure (i24)
  let i26 ← pure ((← get).epoch)
  let _i27 ← Zig.callC (Io_futexWaitUncancelable__anon_71adb1d04dcd p1 i25 i26)
  let i28 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
  let i29 ← pure (i28)
  match ← ((do
    let i31 ← pure i29
    let i32 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.acquire 4 i31
    pure (.br30 i32)) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit) with
  | .br30 v30 => (do
    let _i34 ← modify (fun s => { s with epoch := v30 })
    match ← ((do
      let i37 ← pure p0
      let i38 ← pure (i37)
      match ← ((do
        let i40 ← pure i38
        let i41 ← Zig.atomicLoadAsC (Io_Condition_State) Zig.AtomicOrder.relaxed 4 i40
        pure (.br39 i41)) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit) with
      | .br39 v39 => (do
        let _i43 ← modify (fun s => { s with prev_state := v39 })
        match ← ((do
          Zig.loop (Io_Condition_waitUncancelable.loop45 p0 p1 p2) Io_Condition_waitUncancelable.again45) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit) with
        | .br44 => (do
          pure .br35)
        | e => pure e)
      | e => pure e) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit) with
    | .br35 => (do
      pure .rep22)
    | e => pure e)
  | e => pure e

def Io_Condition_waitUncancelable [Ext] (p0 : Zig.Ptr) (p1 : Io) (p2 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i4 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
    let i5 ← pure (i4)
    match ← ((do
      let i7 ← pure i5
      let i8 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.acquire 4 i7
      pure (.br6 i8)) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit) with
    | .br6 v6 => (do
      let _i10 ← modify (fun s => { s with epoch := v6 })
      match ← ((do
        let i12 ← pure p0
        match ← ((do
          let i14 ← pure i12
          let i15 ← Zig.atomicRmwAsC Zig.RmwOp.add Zig.AtomicOrder.relaxed 4 i14 (Zig.Packed.ofBits (1 : BitVec 32) : Io_Condition_State)
          pure (.br13 i15)) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit) with
        | .br13 v13 => (do
          let i17 ← pure ((v13).waiters)
          let i18 ← pure (Zig.lt false i17 (65535 : BitVec 16))
          let _i19 ← Zig.callRC (debug_assert i18)
          pure .br11)
        | e => pure e) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit) with
      | .br11 => (do
        let _i21 ← Zig.callC (Io_Mutex_unlock p2 p1)
        Zig.loop (Io_Condition_waitUncancelable.loop22 p0 p1 p2) Io_Condition_waitUncancelable.again22)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Condition_waitUncancelableLocals Io_Condition_waitUncancelableExit).run' (default : Io_Condition_waitUncancelableLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Condition_waitUncancelable.loop45 Io_Condition_waitUncancelable.loop22 Io_Condition_waitUncancelable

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
      let _i13 ← (Zig.callC (Zig.extCall (Ext.call0 i10 i11 i12 p2)))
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
    let _i10 ← (Zig.callC (Zig.extCall (Ext.call0 i7 i8 i9 i4)))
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

structure Io_RwLock_lockSharedUncancelableLocals where
  state : BitVec 64
  deriving Inhabited

inductive Io_RwLock_lockSharedUncancelableExit where
  | ret
  | br15 (v : BitVec 64)
  | br9
  | br7
  | rep8

def Io_RwLock_lockSharedUncancelable.again8 : Io_RwLock_lockSharedUncancelableExit → Bool
  | .rep8 => true
  | _ => false

def Io_RwLock_lockSharedUncancelable.loop8 [Ext] (p0 : Zig.Ptr) : Zig.CM Tgt Io_RwLock_lockSharedUncancelableLocals Io_RwLock_lockSharedUncancelableExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i10 ← pure ((← get).state)
    let i11 ← pure (i10 &&& (4294967295 : BitVec 64))
    let i12 ← pure (i11)
    let i13 ← pure (i12 == (0 : BitVec 64))
    if i13 then (do
      match ← ((do
        let i16 ← pure p0
        let i17 ← pure ((← get).state)
        let i18 ← pure ((← get).state)
        let i19 ← Zig.add false i18 (4294967296 : BitVec 64)
        let i20 ← Zig.cmpxchgWeakC Zig.AtomicOrder.seqCst Zig.AtomicOrder.seqCst 8 i16 i17 i19
        let i21 ← pure ((i20).isSome)
        if i21 then (do
          let i23 ← Zig.optPayload i20
          pure (.br15 i23))
        else (do
          pure .ret)) : Zig.CM Tgt Io_RwLock_lockSharedUncancelableLocals Io_RwLock_lockSharedUncancelableExit) with
      | .br15 v15 => (do
        let _i26 ← modify (fun s => { s with state := v15 })
        pure .br9)
      | e => pure e)
    else (do
      pure .br7)) : Zig.CM Tgt Io_RwLock_lockSharedUncancelableLocals Io_RwLock_lockSharedUncancelableExit) with
  | .br9 => (do
    pure .rep8)
  | e => pure e

def Io_RwLock_lockSharedUncancelable [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← pure (i3)
    let i5 ← Zig.atomicLoadC (n := 64) Zig.AtomicOrder.seqCst 8 i4
    let _i6 ← modify (fun s => { s with state := i5 })
    match ← ((do
      Zig.loop (Io_RwLock_lockSharedUncancelable.loop8 p0) Io_RwLock_lockSharedUncancelable.again8) : Zig.CM Tgt Io_RwLock_lockSharedUncancelableLocals Io_RwLock_lockSharedUncancelableExit) with
    | .br7 => (do
      let i30 ← Zig.callMC (Zig.ptrProject p0 (·.add 32))
      let _i31 ← Zig.callC (Io_Mutex_lockUncancelable i30 p1)
      let i32 ← pure p0
      let _i33 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.seqCst 8 i32 (4294967296 : BitVec 64)
      let i34 ← Zig.callMC (Zig.ptrProject p0 (·.add 32))
      let _i35 ← Zig.callC (Io_Mutex_unlock i34 p1)
      pure .ret)
    | e => pure e) : Zig.CM Tgt Io_RwLock_lockSharedUncancelableLocals Io_RwLock_lockSharedUncancelableExit).run' (default : Io_RwLock_lockSharedUncancelableLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_RwLock_lockSharedUncancelable.loop8 Io_RwLock_lockSharedUncancelable

structure Io_Semaphore_waitUncancelableLocals where
  deriving Inhabited

inductive Io_Semaphore_waitUncancelableExit where
  | ret
  | br6
  | br4
  | br22
  | rep5

def Io_Semaphore_waitUncancelable.again5 : Io_Semaphore_waitUncancelableExit → Bool
  | .rep5 => true
  | _ => false

def Io_Semaphore_waitUncancelable.loop5 [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.CM Tgt Io_Semaphore_waitUncancelableLocals Io_Semaphore_waitUncancelableExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i7 ← pure p0
    let i8 ← Zig.load (BitVec 64) 8 i7
    let i9 ← pure (i8)
    let i10 ← pure (i9 == (0 : BitVec 64))
    if i10 then (do
      let i12 ← Zig.callMC (Zig.ptrProject p0 (·.add 12))
      let i13 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
      let _i14 ← Zig.callC (Io_Condition_waitUncancelable i12 p1 i13)
      pure .br6)
    else (do
      pure .br4)) : Zig.CM Tgt Io_Semaphore_waitUncancelableLocals Io_Semaphore_waitUncancelableExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def Io_Semaphore_waitUncancelable [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
    let _i3 ← Zig.callC (Io_Mutex_lockUncancelable i2 p1)
    match ← ((do
      Zig.loop (Io_Semaphore_waitUncancelable.loop5 p0 p1) Io_Semaphore_waitUncancelable.again5) : Zig.CM Tgt Io_Semaphore_waitUncancelableLocals Io_Semaphore_waitUncancelableExit) with
    | .br4 => (do
      let i18 ← pure p0
      let i19 ← Zig.load (BitVec 64) 8 i18
      let i20 ← Zig.sub false i19 (1 : BitVec 64)
      let _i21 ← Zig.store (α := BitVec 64) 8 i18 i20
      match ← ((do
        let i23 ← pure p0
        let i24 ← Zig.load (BitVec 64) 8 i23
        let i25 ← pure (i24)
        let i26 ← pure (Zig.gt false i25 (0 : BitVec 64))
        if i26 then (do
          let i28 ← Zig.callMC (Zig.ptrProject p0 (·.add 12))
          let _i29 ← Zig.callC (Io_Condition_signal i28 p1)
          pure .br22)
        else (do
          pure .br22)) : Zig.CM Tgt Io_Semaphore_waitUncancelableLocals Io_Semaphore_waitUncancelableExit) with
      | .br22 => (do
        let i32 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
        let _i33 ← Zig.callC (Io_Mutex_unlock i32 p1)
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Semaphore_waitUncancelableLocals Io_Semaphore_waitUncancelableExit).run' (default : Io_Semaphore_waitUncancelableLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Semaphore_waitUncancelable.loop5 Io_Semaphore_waitUncancelable

structure Io_RwLock_lockUncancelableLocals where
  deriving Inhabited

inductive Io_RwLock_lockUncancelableExit where
  | ret
  | br8

def Io_RwLock_lockUncancelable [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let _i3 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.seqCst 8 i2 (2 : BitVec 64)
    let i4 ← Zig.callMC (Zig.ptrProject p0 (·.add 32))
    let _i5 ← Zig.callC (Io_Mutex_lockUncancelable i4 p1)
    let i6 ← pure p0
    let i7 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.seqCst 8 i6 (18446744073709551615 : BitVec 64)
    match ← ((do
      let i9 ← pure (i7 &&& (9223372032559808512 : BitVec 64))
      let i10 ← pure (i9)
      let i11 ← pure (i10 != (0 : BitVec 64))
      if i11 then (do
        let i13 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
        let _i14 ← Zig.callC (Io_Semaphore_waitUncancelable i13 p1)
        pure .br8)
      else (do
        pure .br8)) : Zig.CM Tgt Io_RwLock_lockUncancelableLocals Io_RwLock_lockUncancelableExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt Io_RwLock_lockUncancelableLocals Io_RwLock_lockUncancelableExit).run' (default : Io_RwLock_lockUncancelableLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_RwLock_lockUncancelable

structure Io_RwLock_unlockLocals where
  deriving Inhabited

inductive Io_RwLock_unlockExit where
  | ret

def Io_RwLock_unlock [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let _i3 ← Zig.atomicRmwC Zig.RmwOp.and false Zig.AtomicOrder.seqCst 8 i2 (18446744073709551614 : BitVec 64)
    let i4 ← Zig.callMC (Zig.ptrProject p0 (·.add 32))
    let _i5 ← Zig.callC (Io_Mutex_unlock i4 p1)
    pure .ret) : Zig.CM Tgt Io_RwLock_unlockLocals Io_RwLock_unlockExit).run' (default : Io_RwLock_unlockLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Io_RwLock_unlock

structure Io_Semaphore_postLocals where
  deriving Inhabited

inductive Io_Semaphore_postExit where
  | ret

def Io_Semaphore_post [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
    let _i3 ← Zig.callC (Io_Mutex_lockUncancelable i2 p1)
    let i4 ← pure p0
    let i5 ← Zig.load (BitVec 64) 8 i4
    let i6 ← Zig.add false i5 (1 : BitVec 64)
    let _i7 ← Zig.store (α := BitVec 64) 8 i4 i6
    let i8 ← Zig.callMC (Zig.ptrProject p0 (·.add 12))
    let _i9 ← Zig.callC (Io_Condition_signal i8 p1)
    let i10 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
    let _i11 ← Zig.callC (Io_Mutex_unlock i10 p1)
    pure .ret) : Zig.CM Tgt Io_Semaphore_postLocals Io_Semaphore_postExit).run' (default : Io_Semaphore_postLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Io_Semaphore_post

structure Io_RwLock_unlockSharedLocals where
  deriving Inhabited

inductive Io_RwLock_unlockSharedExit where
  | ret
  | br8 (v : Bool)
  | br4

def Io_RwLock_unlockShared [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.atomicRmwC Zig.RmwOp.sub false Zig.AtomicOrder.seqCst 8 i2 (4294967296 : BitVec 64)
    match ← ((do
      let i5 ← pure (i3 &&& (9223372032559808512 : BitVec 64))
      let i6 ← pure (i5)
      let i7 ← pure (i6 == (4294967296 : BitVec 64))
      match ← ((do
        if i7 then (do
          let i10 ← pure (i3 &&& (1 : BitVec 64))
          let i11 ← pure (i10)
          let i12 ← pure (i11 != (0 : BitVec 64))
          pure (.br8 i12))
        else (do
          pure (.br8 false))) : Zig.CM Tgt Io_RwLock_unlockSharedLocals Io_RwLock_unlockSharedExit) with
      | .br8 v8 => (do
        if v8 then (do
          let i16 ← Zig.callMC (Zig.ptrProject p0 (·.add 8))
          let _i17 ← Zig.callC (Io_Semaphore_post i16 p1)
          pure .br4)
        else (do
          pure .br4))
      | e => pure e) : Zig.CM Tgt Io_RwLock_unlockSharedLocals Io_RwLock_unlockSharedExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt Io_RwLock_unlockSharedLocals Io_RwLock_unlockSharedExit).run' (default : Io_RwLock_unlockSharedLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_RwLock_unlockShared

structure workLocals where
  local1 : BitVec 64
  deriving Inhabited

inductive workExit where
  | ret
  | br6
  | br3
  | rep4

def work.again4 : workExit → Bool
  | .rep4 => true
  | _ => false

def work.loop4 [Ext] (p0 : Zig.Ptr) : Zig.CM Tgt workLocals workExit := do
  Zig.callMC Zig.tick
  let i5 ← pure ((← get).local1)
  match ← ((do
    let i7 ← pure (i5)
    let i8 ← pure (Zig.lt false i7 (2 : BitVec 64))
    if i8 then (do
      let i10 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i11 ← pure p0
      let i12 ← Zig.load (Io) 8 i11
      let _i13 ← Zig.callC (Io_Mutex_lockUncancelable i10 i12)
      let i14 ← Zig.callMC (Zig.ptrProject p0 (·.add 20))
      let i15 ← Zig.load (BitVec 32) 4 i14
      let i16 ← Zig.add false i15 (1 : BitVec 32)
      let _i17 ← Zig.store (α := BitVec 32) 4 i14 i16
      let i18 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i19 ← pure p0
      let i20 ← Zig.load (Io) 8 i19
      let _i21 ← Zig.callC (Io_Mutex_unlock i18 i20)
      pure .br6)
    else (do
      pure .br3)) : Zig.CM Tgt workLocals workExit) with
  | .br6 => (do
    let i24 ← Zig.add false i5 (1 : BitVec 64) (safe := false)
    let _i25 ← modify (fun s => { s with local1 := i24 })
    pure .rep4)
  | e => pure e

def work [Ext] (p0 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (work.loop4 p0) work.again4) : Zig.CM Tgt workLocals workExit) with
    | .br3 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt workLocals workExit).run' (default : workLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] work.loop4 work

structure mutexCounterLocals where
  c : Zig.Ptr
  deriving Inhabited

inductive mutexCounterExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def mutexCounter [Ext] (p0 : Io) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 24 8
  let e ← ((do
    let i1 ← pure (← get).c
    let i2 ← pure i1
    let _i3 ← Zig.store (α := Io) 8 i2 p0
    let i4 ← Zig.callMC (Zig.ptrProject i1 (·.add 16))
    let _i5 ← Zig.store (α := Io_Mutex) 4 i4 ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex)
    let i6 ← Zig.callMC (Zig.ptrProject i1 (·.add 20))
    let _i7 ← Zig.store (α := BitVec 32) 4 i6 (0 : BitVec 32)
    let i8 ← pure (i1)
    let i9 ← Zig.spawnC (Tgt.work i8)
    match i9 with
    | .error _ => (do
      let i11 ← Zig.callRC (Zig.unwrapErr i9)
      let i12 ← pure (i11)
      let i13 ← pure ((.error i12) : Except Zig.ErrName (BitVec 32))
      pure (.ret i13))
    | .ok v10 => (do
      let _i15 ← Zig.callC (work i1)
      let _i16 ← Zig.joinC v10
      let i17 ← Zig.callMC (Zig.ptrProject i1 (·.add 20))
      let i18 ← Zig.load (BitVec 32) 4 i17
      let i19 ← pure ((.ok i18) : Except Zig.ErrName (BitVec 32))
      pure (.ret i19))) : Zig.CM Tgt mutexCounterLocals mutexCounterExit).run' { (default : mutexCounterLocals) with c := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] mutexCounter

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch [Ext] : Tgt → Zig.ConcM Tgt Unit
  | .work a => discard (work a)

attribute [zig_run] dispatch

end IoOpen.IoFutex