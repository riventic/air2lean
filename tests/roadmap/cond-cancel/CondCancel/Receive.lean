-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","io_model":"translated","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
-- air2lean-interfaces: {"ext":[{"field":"call0","type":"fn (?*anyopaque, *const u32, u32, Io.Timeout) error{Canceled}!void"},{"field":"call1","type":"fn (?*anyopaque, *const u32, u32) void"},{"field":"call2","type":"fn (?*anyopaque, Io.Clock) Io.Timestamp"}],"interfaces":[{"contract":"Zig.IoFutexImpl","interface":"std.Io","premise":"EXT-05","struct":"Io.VTable"}]}
import ZigLean


namespace CondCancel.Receive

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

structure atomic_Value_u32 where
  raw : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc atomic_Value_u32 :=
  Zig.Enc.record 4 4 (fun (v : atomic_Value_u32) => (v.raw)) (fun t => ({ raw := t } : atomic_Value_u32)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 32)))

structure Io_Condition where
  state : atomic_Value_Io_Condition_State
  epoch : atomic_Value_u32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Condition :=
  Zig.Enc.record 8 4 (fun (v : Io_Condition) => (v.state, v.epoch)) (fun t => ({ state := t.1, epoch := t.2 } : Io_Condition)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (atomic_Value_Io_Condition_State)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (atomic_Value_u32))))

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
  c : Io_Condition
  done : Io_Event
  v : BitVec 32
  ready : Bool
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Box :=
  Zig.Enc.record 24 4 (fun (v : Box) => (v.m, v.c, v.done, v.v, v.ready)) (fun t => ({ m := t.1, c := t.2.1, done := t.2.2.1, v := t.2.2.2.1, ready := t.2.2.2.2 } : Box)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Io_Mutex)) (Zig.Enc.Parts.cons 4 (inferInstance : Zig.Enc (Io_Condition)) (Zig.Enc.Parts.cons 12 (inferInstance : Zig.Enc (Io_Event)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 20 (inferInstance : Zig.Enc (Bool)))))))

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
def errorTable : Array Zig.ErrName := #["ThreadQuotaExceeded", "SystemResources", "OutOfMemory", "LockedMemoryLimitExceeded", "Unexpected", "Canceled", "ConcurrencyUnavailable", "InputOutput", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "WouldBlock", "AccessDenied", "LockViolation", "EndOfStream", "DiskQuota", "FileTooBig", "NoSpaceLeft", "DeviceBusy", "PermissionDenied", "BrokenPipe", "NotOpenForWriting", "NoDevice", "FileBusy", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "Unseekable", "Unimplemented", "CorruptedData", "ReadFailed", "NotTerminalDevice", "NonResizable", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "MemoryMappingNotSupported", "MappingAlreadyExists", "Unsupported", "WriteFailed", "Overflow", "InvalidDebugInfo", "MissingDebugInfo", "UnsupportedDebugInfo", "StreamTooLong", "NoSymtab", "NoStrtab", "BadSymtab", "TruncatedElfFile", "InvalidCompressedSection", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfClass", "InvalidElfEndian", "CrcMismatch", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "InvalidCharacter", "UnsupportedAddrSize", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidOperand", "InvalidRegister", "UnsupportedRegister", "UnsupportedDwarfVersion", "UnsupportedAugmentation", "IncompatibleRegisterSize", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "WindowTooSmall", "Closed", "ParseFailed", "UnresolvedScope", "InvalidEnd", "Incomplete", "NonCanonical", "InvalidDnsPacket", "InvalidHostName", "SectionOversize", "SizeTooSmall", "InvalidSyscallParameters"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

/-- The spawn targets of the program; fields are captured by value. -/
inductive Tgt where
  | producer (a : (Zig.Ptr) × (Io) × (Bool))

/-- The child protocol obligation for the complete captured tuple. Pointer
identities are copied; a proof must explicitly justify ownership transfer or sharing. -/
abbrev Tgt.spawnInit {γ : Type} (P : Zig.Conc.Proto Tgt γ) (target : Tgt) (ghost : γ) : Prop :=
  P.init target ghost

/-- Each captured field in source order. A value is copied and carries no ownership;
a pointer or slice copies only its identity, so a spawn proof must hand over or share its
region (`Zig.FCapture.grant`). An `other` field's obligation cannot be discharged. -/
def Tgt.captures : Tgt → List Zig.Conc.Capture
  | .producer (capture0, _, _) => [.ptr capture0, .other, .value]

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

/-- The closed program's environment: no function besides the program's. -/
@[reducible] def Ext.closed : Ext where
  call0 _ _ _ _ _ := throw .illegal
  call1 _ _ _ _ := throw .illegal
  call2 _ _ _ := throw .illegal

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

structure Io_Clock_Timestamp_durationToLocals where
  local6 : Io_Clock_Duration
  deriving Inhabited

inductive Io_Clock_Timestamp_durationToExit where
  | ret (v : Io_Clock_Duration)

def Io_Clock_Timestamp_durationTo (p0 : Io_Clock_Timestamp) (p1 : Io_Clock_Timestamp) : Zig.Result (Io_Clock_Duration) := do
  let e ← ((do
    let i2 ← pure ((p0).clock)
    let i3 ← pure ((p1).clock)
    let i4 ← pure (i2 == i3)
    let _i5 ← Zig.call (debug_assert i4)
    let i8 ← pure ((p0).raw)
    let i9 ← pure ((p1).raw)
    let i10 ← Zig.call (Io_Timestamp_durationTo i8 i9)
    let _i11 ← modify (fun s => { s with local6 := { s.local6 with raw := i10 } })
    let i13 ← pure ((p0).clock)
    let _i14 ← modify (fun s => { s with local6 := { s.local6 with clock := i13 } })
    pure (.ret (← get).local6)) : Zig.M Io_Clock_Timestamp_durationToLocals Io_Clock_Timestamp_durationToExit).run' (default : Io_Clock_Timestamp_durationToLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Clock_Timestamp_durationTo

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

structure Io_Clock_Timestamp_nowLocals where
  local2 : Io_Clock_Timestamp
  deriving Inhabited

inductive Io_Clock_Timestamp_nowExit where
  | ret (v : Io_Clock_Timestamp)

def Io_Clock_Timestamp_now [Ext] (p0 : Io) (p1 : Io_Clock) : Zig.ConcM Tgt (Io_Clock_Timestamp) := do
  let e ← ((do
    let i4 ← pure ((p0).vtable)
    let i5 ← Zig.callMC (Zig.ptrProject i4 (·.add 704))
    let i6 ← Zig.load (Zig.Ptr) 8 i5
    let i7 ← pure ((p0).userdata)
    let i8 ← (Zig.callC (Zig.extCall (Ext.call2 i6 i7 p1)))
    let _i9 ← modify (fun s => { s with local2 := { s.local2 with raw := i8 } })
    let _i11 ← modify (fun s => { s with local2 := { s.local2 with clock := p1 } })
    pure (.ret (← get).local2)) : Zig.CM Tgt Io_Clock_Timestamp_nowLocals Io_Clock_Timestamp_nowExit).run' (default : Io_Clock_Timestamp_nowLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Clock_Timestamp_now

structure Io_Clock_Timestamp_untilNowLocals where
  deriving Inhabited

inductive Io_Clock_Timestamp_untilNowExit where
  | ret (v : Io_Clock_Duration)

def Io_Clock_Timestamp_untilNow [Ext] (p0 : Io_Clock_Timestamp) (p1 : Io) : Zig.ConcM Tgt (Io_Clock_Duration) := do
  let e ← ((do
    let i2 ← pure ((p0).clock)
    let i3 ← Zig.callC (Io_Clock_Timestamp_now p1 i2)
    let i4 ← Zig.callRC (Io_Clock_Timestamp_durationTo p0 i3)
    pure (.ret i4)) : Zig.CM Tgt Io_Clock_Timestamp_untilNowLocals Io_Clock_Timestamp_untilNowExit).run' (default : Io_Clock_Timestamp_untilNowLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Clock_Timestamp_untilNow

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
      let _i13 ← (Zig.callC (Zig.extCall (Ext.call1 i10 i11 i12 p2)))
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

structure Io_Condition_deregisterLocals where
  prev_state : Io_Condition_State
  deriving Inhabited

inductive Io_Condition_deregisterExit where
  | ret
  | br5 (v : Io_Condition_State)
  | br25 (v : Option (Io_Condition_State))
  | br18 (v : Io_Condition_State)
  | br37 (v : Bool)
  | br48 (v : BitVec 32)
  | br33
  | br11
  | rep10

def Io_Condition_deregister.again10 : Io_Condition_deregisterExit → Bool
  | .rep10 => true
  | _ => false

def Io_Condition_deregister.loop10 [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.CM Tgt Io_Condition_deregisterLocals Io_Condition_deregisterExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i13 ← pure (((← get).prev_state).signals)
    let i15 ← pure (((← get).prev_state).waiters)
    let i16 ← Zig.sub false i15 (1 : BitVec 16)
    let i17 ← pure (Zig.min false i13 i16)
    match ← ((do
      let i19 ← pure p0
      let i20 ← pure ((← get).prev_state)
      let i22 ← pure (((← get).prev_state).waiters)
      let i23 ← Zig.sub false i22 (1 : BitVec 16)
      let i24 ← pure { waiters := i23, signals := i17 : Io_Condition_State }
      match ← ((do
        let i26 ← pure i19
        let i27 ← Zig.cmpxchgWeakAsC Zig.AtomicOrder.relaxed Zig.AtomicOrder.relaxed 4 i26 i20 i24
        pure (.br25 i27)) : Zig.CM Tgt Io_Condition_deregisterLocals Io_Condition_deregisterExit) with
      | .br25 v25 => (do
        let i29 ← pure ((v25).isSome)
        if i29 then (do
          let i31 ← Zig.optPayload v25
          pure (.br18 i31))
        else (do
          match ← ((do
            let i35 ← pure (((← get).prev_state).signals)
            let i36 ← pure (Zig.gt false i35 (0 : BitVec 16))
            match ← ((do
              if i36 then (do
                let i40 ← pure (((← get).prev_state).signals)
                let i42 ← pure (((← get).prev_state).waiters)
                let i43 ← pure (Zig.lt false i40 i42)
                pure (.br37 i43))
              else (do
                pure (.br37 false))) : Zig.CM Tgt Io_Condition_deregisterLocals Io_Condition_deregisterExit) with
            | .br37 v37 => (do
              if v37 then (do
                let i47 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
                match ← ((do
                  let i49 ← pure i47
                  let i50 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.release 4 i49 (1 : BitVec 32)
                  pure (.br48 i50)) : Zig.CM Tgt Io_Condition_deregisterLocals Io_Condition_deregisterExit) with
                | .br48 _v48 => (do
                  let i52 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
                  let i53 ← pure i52
                  let i54 ← pure (i53)
                  let _i55 ← Zig.callC (Io_futexWake__anon_61005c422fa7 p1 i54 (1 : BitVec 32))
                  pure .br33)
                | e => pure e)
              else (do
                pure .br33))
            | e => pure e) : Zig.CM Tgt Io_Condition_deregisterLocals Io_Condition_deregisterExit) with
          | .br33 => (do
            pure .ret)
          | e => pure e))
      | e => pure e) : Zig.CM Tgt Io_Condition_deregisterLocals Io_Condition_deregisterExit) with
    | .br18 v18 => (do
      let _i59 ← modify (fun s => { s with prev_state := v18 })
      pure .br11)
    | e => pure e) : Zig.CM Tgt Io_Condition_deregisterLocals Io_Condition_deregisterExit) with
  | .br11 => (do
    pure .rep10)
  | e => pure e

def Io_Condition_deregister [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← pure (i3)
    match ← ((do
      let i6 ← pure i4
      let i7 ← Zig.atomicLoadAsC (Io_Condition_State) Zig.AtomicOrder.relaxed 4 i6
      pure (.br5 i7)) : Zig.CM Tgt Io_Condition_deregisterLocals Io_Condition_deregisterExit) with
    | .br5 v5 => (do
      let _i9 ← modify (fun s => { s with prev_state := v5 })
      Zig.loop (Io_Condition_deregister.loop10 p0 p1) Io_Condition_deregister.again10)
    | e => pure e) : Zig.CM Tgt Io_Condition_deregisterLocals Io_Condition_deregisterExit).run' (default : Io_Condition_deregisterLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Io_Condition_deregister.loop10 Io_Condition_deregister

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

structure Io_futexWaitTimeout__anon_e7b2900e549dLocals where
  deriving Inhabited

inductive Io_futexWaitTimeout__anon_e7b2900e549dExit where
  | ret (v : Except Zig.ErrName (Unit))

def Io_futexWaitTimeout__anon_e7b2900e549d [Ext] (p0 : Io) (p1 : Zig.Ptr) (p2 : BitVec 32) (p3 : Io_Timeout) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let i4 ← pure (p2)
    let i5 ← pure ((p0).vtable)
    let i6 ← Zig.callMC (Zig.ptrProject i5 (·.add 96))
    let i7 ← Zig.load (Zig.Ptr) 8 i6
    let i8 ← pure ((p0).userdata)
    let i9 ← pure (p1)
    let i10 ← (Zig.callC (Zig.extCall (Ext.call0 i7 i8 i9 i4 p3)))
    pure (.ret i10)) : Zig.CM Tgt Io_futexWaitTimeout__anon_e7b2900e549dLocals Io_futexWaitTimeout__anon_e7b2900e549dExit).run' (default : Io_futexWaitTimeout__anon_e7b2900e549dLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_futexWaitTimeout__anon_e7b2900e549d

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

structure Io_Condition_waitTimeoutLocals where
  epoch : BitVec 32
  prev_state : Io_Condition_State
  deriving Inhabited

inductive Io_Condition_waitTimeoutExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br8 (v : BitVec 32)
  | br15 (v : Io_Condition_State)
  | br13
  | br33 (v : BitVec 32)
  | br44 (v : Io_Condition_State)
  | br66 (v : Option (Io_Condition_State))
  | br56 (v : Io_Condition_State)
  | br51
  | br49
  | br38
  | br89
  | br95
  | br25
  | rep50
  | rep24

def Io_Condition_waitTimeout.again50 : Io_Condition_waitTimeoutExit → Bool
  | .rep50 => true
  | _ => false

def Io_Condition_waitTimeout.again24 : Io_Condition_waitTimeoutExit → Bool
  | .rep24 => true
  | _ => false

def Io_Condition_waitTimeout.loop50 [Ext] (p0 : Zig.Ptr) (p1 : Io) (p2 : Zig.Ptr) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i53 ← pure (((← get).prev_state).signals)
    let i54 ← pure (Zig.gt false i53 (0 : BitVec 16))
    if i54 then (do
      match ← ((do
        let i57 ← pure p0
        let i58 ← pure ((← get).prev_state)
        let i60 ← pure (((← get).prev_state).waiters)
        let i61 ← Zig.sub false i60 (1 : BitVec 16)
        let i63 ← pure (((← get).prev_state).signals)
        let i64 ← Zig.sub false i63 (1 : BitVec 16)
        let i65 ← pure { waiters := i61, signals := i64 : Io_Condition_State }
        match ← ((do
          let i67 ← pure i57
          let i68 ← Zig.cmpxchgWeakAsC Zig.AtomicOrder.acquire Zig.AtomicOrder.relaxed 4 i67 i58 i65
          pure (.br66 i68)) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
        | .br66 v66 => (do
          let i70 ← pure ((v66).isSome)
          if i70 then (do
            let i72 ← Zig.optPayload v66
            pure (.br56 i72))
          else (do
            let _i74 ← Zig.callC (Io_Mutex_lockUncancelable p2 p1)
            pure (.ret (.ok () : Except Zig.ErrName (Unit)))))
        | e => pure e) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
      | .br56 v56 => (do
        let _i76 ← modify (fun s => { s with prev_state := v56 })
        pure .br51)
      | e => pure e)
    else (do
      pure .br49)) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
  | .br51 => (do
    pure .rep50)
  | e => pure e

def Io_Condition_waitTimeout.loop24 [Ext] (p0 : Zig.Ptr) (p1 : Io) (p2 : Zig.Ptr) (i4 : Io_Timeout) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i26 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
    let i27 ← pure i26
    let i28 ← pure (i27)
    let i29 ← pure ((← get).epoch)
    let i30 ← Zig.callC (Io_futexWaitTimeout__anon_e7b2900e549d p1 i28 i29 i4)
    let i31 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
    let i32 ← pure (i31)
    match ← ((do
      let i34 ← pure i32
      let i35 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.acquire 4 i34
      pure (.br33 i35)) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
    | .br33 v33 => (do
      let _i37 ← modify (fun s => { s with epoch := v33 })
      match ← ((do
        let i39 ← pure (Zig.isNonErr i30)
        if i39 then (do
          let i42 ← pure p0
          let i43 ← pure (i42)
          match ← ((do
            let i45 ← pure i43
            let i46 ← Zig.atomicLoadAsC (Io_Condition_State) Zig.AtomicOrder.relaxed 4 i45
            pure (.br44 i46)) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
          | .br44 v44 => (do
            let _i48 ← modify (fun s => { s with prev_state := v44 })
            match ← ((do
              Zig.loop (Io_Condition_waitTimeout.loop50 p0 p1 p2) Io_Condition_waitTimeout.again50) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
            | .br49 => (do
              pure .br38)
            | e => pure e)
          | e => pure e)
        else (do
          let _i81 ← Zig.callRC (Zig.unwrapErr i30)
          let i82 ← Zig.callRC (Zig.unwrapErr i30)
          let _i83 ← Zig.callC (Io_Condition_deregister p0 p1)
          let _i84 ← Zig.callC (Io_Mutex_lockUncancelable p2 p1)
          let i85 ← pure (i82)
          let i86 ← pure ((.error i85) : Except Zig.ErrName (Unit))
          pure (.ret i86))) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
      | .br38 => (do
        let i88 ← pure (Io_Timeout.tag i4)
        match ← ((do
          match i88 with
          | .none => (do
            pure .br89)
          | .deadline => (do
            let i94 ← Zig.callRC (Io_Timeout.get_deadline i4)
            match ← ((do
              let i96 ← Zig.callC (Io_Clock_Timestamp_untilNow i94 p1)
              let i97 ← pure ((i96).raw)
              let i98 ← pure ((i97).nanoseconds)
              let i99 ← pure (Zig.ge true i98 (0 : BitVec 96))
              if i99 then (do
                let _i101 ← Zig.callC (Io_Condition_deregister p0 p1)
                let _i102 ← Zig.callC (Io_Mutex_lockUncancelable p2 p1)
                pure (.ret (.error "Timeout" : Except Zig.ErrName (Unit))))
              else (do
                pure .br95)) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
            | .br95 => (do
              pure .br89)
            | e => pure e)
          | .duration => (do
            throw (.site Io_Condition_waitTimeoutLocals 106 .unreachable))) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
        | .br89 => (do
          pure .br25)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
  | .br25 => (do
    pure .rep24)
  | e => pure e

def Io_Condition_waitTimeout [Ext] (p0 : Zig.Ptr) (p1 : Io) (p2 : Zig.Ptr) (p3 : Io_Timeout) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let i4 ← Zig.callC (Io_Timeout_toDeadline p3 p1)
    let i6 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
    let i7 ← pure (i6)
    match ← ((do
      let i9 ← pure i7
      let i10 ← Zig.atomicLoadC (n := 32) Zig.AtomicOrder.acquire 4 i9
      pure (.br8 i10)) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
    | .br8 v8 => (do
      let _i12 ← modify (fun s => { s with epoch := v8 })
      match ← ((do
        let i14 ← pure p0
        match ← ((do
          let i16 ← pure i14
          let i17 ← Zig.atomicRmwAsC Zig.RmwOp.add Zig.AtomicOrder.relaxed 4 i16 (Zig.Packed.ofBits (1 : BitVec 32) : Io_Condition_State)
          pure (.br15 i17)) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
        | .br15 v15 => (do
          let i19 ← pure ((v15).waiters)
          let i20 ← pure (Zig.lt false i19 (65535 : BitVec 16))
          let _i21 ← Zig.callRC (debug_assert i20)
          pure .br13)
        | e => pure e) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit) with
      | .br13 => (do
        let _i23 ← Zig.callC (Io_Mutex_unlock p2 p1)
        Zig.loop (Io_Condition_waitTimeout.loop24 p0 p1 p2 i4) Io_Condition_waitTimeout.again24)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Io_Condition_waitTimeoutLocals Io_Condition_waitTimeoutExit).run' (default : Io_Condition_waitTimeoutLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_Condition_waitTimeout.loop50 Io_Condition_waitTimeout.loop24 Io_Condition_waitTimeout

structure Io_Condition_waitLocals where
  deriving Inhabited

inductive Io_Condition_waitExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br5

def Io_Condition_wait [Ext] (p0 : Zig.Ptr) (p1 : Io) (p2 : Zig.Ptr) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let i3 ← Zig.callC (Io_Condition_waitTimeout p0 p1 p2 Io_Timeout.none)
    let i4 ← pure (Zig.isNonErr i3)
    match ← ((do
      if i4 then (do
        pure .br5)
      else (do
        let i8 ← Zig.callRC (Zig.unwrapErr i3)
        if i8 == "Timeout" then (do
          let _i12 ← pure (i8)
          throw (.site Io_Condition_waitLocals 13 .panic))
        else (do
          if i8 == "Canceled" then (do
            pure (.ret (.error "Canceled" : Except Zig.ErrName (Unit))))
          else (do
            throw (.site Io_Condition_waitLocals 10 .panic))))) : Zig.CM Tgt Io_Condition_waitLocals Io_Condition_waitExit) with
    | .br5 => (do
      pure (.ret (.ok () : Except Zig.ErrName (Unit))))
    | e => pure e) : Zig.CM Tgt Io_Condition_waitLocals Io_Condition_waitExit).run' (default : Io_Condition_waitLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_Condition_wait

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
    let _i9 ← (Zig.callC (Zig.extCall (Ext.call1 i6 i7 i8 i3)))
    pure .ret) : Zig.CM Tgt Io_futexWaitUncancelable__anon_71adb1d04dcdLocals Io_futexWaitUncancelable__anon_71adb1d04dcdExit).run' (default : Io_futexWaitUncancelable__anon_71adb1d04dcdLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Io_futexWaitUncancelable__anon_71adb1d04dcd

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

structure producerLocals where
  deriving Inhabited

inductive producerExit where
  | ret
  | br11

def producer [Ext] (p0 : Zig.Ptr) (p1 : Io) (p2 : Bool) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let _i4 ← Zig.callC (Io_Mutex_lockUncancelable i3 p1)
    let i5 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let _i6 ← Zig.store (α := BitVec 32) 4 i5 (7 : BitVec 32)
    let i7 ← Zig.callMC (Zig.ptrProject p0 (·.add 20))
    let _i8 ← Zig.store (α := Bool) 1 i7 true
    let i9 ← pure p0
    let _i10 ← Zig.callC (Io_Mutex_unlock i9 p1)
    match ← ((do
      if p2 then (do
        let i13 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
        let _i14 ← Zig.callC (Io_Condition_broadcast i13 p1)
        pure .br11)
      else (do
        let i16 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
        let _i17 ← Zig.callC (Io_Condition_signal i16 p1)
        pure .br11)) : Zig.CM Tgt producerLocals producerExit) with
    | .br11 => (do
      let i19 ← Zig.callMC (Zig.ptrProject p0 (·.add 12))
      let _i20 ← Zig.callC (Io_Event_set i19 p1)
      pure .ret)
    | e => pure e) : Zig.CM Tgt producerLocals producerExit).run' (default : producerLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] producer

structure receiveLocals where
  deriving Inhabited

inductive receiveExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br6
  | br4
  | rep5

def receive.again5 : receiveExit → Bool
  | .rep5 => true
  | _ => false

def receive.loop5 [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.CM Tgt receiveLocals receiveExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i7 ← Zig.callMC (Zig.ptrProject p0 (·.add 20))
    let i8 ← Zig.load (Bool) 1 i7
    let i9 ← pure (!i8)
    if i9 then (do
      let i11 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
      let i12 ← pure p0
      let i13 ← Zig.callC (Io_Condition_wait i11 p1 i12)
      match i13 with
      | .error _ => (do
        let i15 ← Zig.callRC (Zig.unwrapErr i13)
        let i16 ← pure p0
        let _i17 ← Zig.callC (Io_Mutex_unlock i16 p1)
        let i18 ← pure ((.error i15) : Except Zig.ErrName (BitVec 32))
        pure (.ret i18))
      | .ok _v14 => (do
        pure .br6))
    else (do
      pure .br4)) : Zig.CM Tgt receiveLocals receiveExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def receive [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let e ← ((do
    let i2 ← pure p0
    let _i3 ← Zig.callC (Io_Mutex_lockUncancelable i2 p1)
    match ← ((do
      Zig.loop (receive.loop5 p0 p1) receive.again5) : Zig.CM Tgt receiveLocals receiveExit) with
    | .br4 => (do
      let i23 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i24 ← Zig.load (BitVec 32) 4 i23
      let i25 ← pure p0
      let _i26 ← Zig.callC (Io_Mutex_unlock i25 p1)
      let i27 ← pure ((.ok i24) : Except Zig.ErrName (BitVec 32))
      pure (.ret i27))
    | e => pure e) : Zig.CM Tgt receiveLocals receiveExit).run' (default : receiveLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] receive.loop5 receive

structure receiveUncancelableLocals where
  deriving Inhabited

inductive receiveUncancelableExit where
  | ret (v : BitVec 32)
  | br6
  | br4
  | rep5

def receiveUncancelable.again5 : receiveUncancelableExit → Bool
  | .rep5 => true
  | _ => false

def receiveUncancelable.loop5 [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.CM Tgt receiveUncancelableLocals receiveUncancelableExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i7 ← Zig.callMC (Zig.ptrProject p0 (·.add 20))
    let i8 ← Zig.load (Bool) 1 i7
    let i9 ← pure (!i8)
    if i9 then (do
      let i11 ← Zig.callMC (Zig.ptrProject p0 (·.add 4))
      let i12 ← pure p0
      let _i13 ← Zig.callC (Io_Condition_waitUncancelable i11 p1 i12)
      pure .br6)
    else (do
      pure .br4)) : Zig.CM Tgt receiveUncancelableLocals receiveUncancelableExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def receiveUncancelable [Ext] (p0 : Zig.Ptr) (p1 : Io) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let i2 ← pure p0
    let _i3 ← Zig.callC (Io_Mutex_lockUncancelable i2 p1)
    match ← ((do
      Zig.loop (receiveUncancelable.loop5 p0 p1) receiveUncancelable.again5) : Zig.CM Tgt receiveUncancelableLocals receiveUncancelableExit) with
    | .br4 => (do
      let i17 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i18 ← Zig.load (BitVec 32) 4 i17
      let i19 ← pure p0
      let _i20 ← Zig.callC (Io_Mutex_unlock i19 p1)
      pure (.ret i18))
    | e => pure e) : Zig.CM Tgt receiveUncancelableLocals receiveUncancelableExit).run' (default : receiveUncancelableLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] receiveUncancelable.loop5 receiveUncancelable

structure handoffLocals where
  b : Zig.Ptr
  deriving Inhabited

inductive handoffExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br11 (v : BitVec 32)

def handoff [Ext] (p0 : Io) (p1 : Bool) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s2 ← Zig.allocStack 24 4
  let e ← ((do
    let i2 ← pure (← get).b
    let _i3 ← Zig.store (α := Box) 4 i2 ({ m := ({ state := ({ raw := Io_Mutex_State.unlocked } : atomic_Value_Io_Mutex_State) } : Io_Mutex), c := ({ state := ({ raw := (Zig.Packed.ofBits (0 : BitVec 32) : Io_Condition_State) } : atomic_Value_Io_Condition_State), epoch := ({ raw := (0 : BitVec 32) } : atomic_Value_u32) } : Io_Condition), done := Io_Event.unset, v := (0 : BitVec 32), ready := false } : Box)
    let i4 ← pure (i2, p0, p1)
    let i5 ← Zig.spawnC (Tgt.producer i4)
    match i5 with
    | .error _ => (do
      let i7 ← Zig.callRC (Zig.unwrapErr i5)
      let i8 ← pure (i7)
      let i9 ← pure ((.error i8) : Except Zig.ErrName (BitVec 32))
      pure (.ret i9))
    | .ok v6 => (do
      match ← ((do
        let i12 ← Zig.callC (receive i2 p0)
        let i13 ← pure (Zig.isNonErr i12)
        if i13 then (do
          let i15 ← Zig.callRC (Zig.unwrapPayload i12)
          pure (.br11 i15))
        else (do
          let _i17 ← Zig.callRC (Zig.unwrapErr i12)
          let i18 ← Zig.callC (receiveUncancelable i2 p0)
          pure (.br11 i18))) : Zig.CM Tgt handoffLocals handoffExit) with
      | .br11 v11 => (do
        let i20 ← Zig.callMC (Zig.ptrProject i2 (·.add 12))
        let _i21 ← Zig.callC (Io_Event_waitUncancelable i20 p0)
        let _i22 ← Zig.joinC v6
        let i23 ← pure ((.ok v11) : Except Zig.ErrName (BitVec 32))
        pure (.ret i23))
      | e => pure e)) : Zig.CM Tgt handoffLocals handoffExit).run' { (default : handoffLocals) with b := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] handoff

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch [Ext] : Tgt → Zig.ConcM Tgt Unit
  | .producer a =>
    let (capture0, capture1, capture2) := a
    discard (producer capture0 capture1 capture2)

attribute [zig_run] dispatch

end CondCancel.Receive