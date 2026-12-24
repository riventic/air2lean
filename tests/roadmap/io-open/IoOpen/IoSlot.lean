-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","io_model":"translated","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
-- air2lean-interfaces: {"ext":[{"field":"call0","type":"fn (?*anyopaque, Io.Clock) Io.Timestamp"},{"field":"call1","type":"fn (?*anyopaque, []u8) void"}],"interfaces":[{"contract":"Zig.randomFillPre","interface":"std.Io","premise":"EXT-05","struct":"Io.VTable"}]}
import ZigLean


namespace IoOpen.IoSlot

structure Toy where
  state : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Toy :=
  Zig.Enc.record 1 1 (fun (v : Toy) => (v.state)) (fun t => ({ state := t } : Toy)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 8)))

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

structure Io_Duration where
  nanoseconds : BitVec 96
  deriving Repr, Inhabited, DecidableEq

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

structure Io_Clock_Duration where
  raw : Io_Duration
  clock : Io_Clock
  deriving Repr, Inhabited, DecidableEq

structure Io_Clock_Timestamp where
  raw : Io_Timestamp
  clock : Io_Clock
  deriving Repr, Inhabited, DecidableEq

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

structure Io where
  userdata : Option (Zig.Ptr)
  vtable : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io :=
  Zig.Enc.record 16 8 (fun (v : Io) => (v.userdata, v.vtable)) (fun t => ({ userdata := t.1, vtable := t.2 } : Io)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Zig.Ptr))))

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["ConcurrencyUnavailable", "Canceled", "InputOutput", "SystemResources", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "WouldBlock", "AccessDenied", "LockViolation", "Unexpected", "EndOfStream", "DiskQuota", "FileTooBig", "NoSpaceLeft", "DeviceBusy", "PermissionDenied", "BrokenPipe", "NotOpenForWriting", "NoDevice", "FileBusy", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "Unseekable", "Unimplemented", "CorruptedData", "ReadFailed", "NotTerminalDevice", "NonResizable", "LockedMemoryLimitExceeded", "OutOfMemory", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "Unsupported", "WriteFailed", "Overflow", "InvalidDebugInfo", "MissingDebugInfo", "UnsupportedDebugInfo", "StreamTooLong", "NoSymtab", "NoStrtab", "BadSymtab", "TruncatedElfFile", "InvalidCompressedSection", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfClass", "InvalidElfEndian", "MemoryMappingNotSupported", "CrcMismatch", "MappingAlreadyExists", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "InvalidCharacter", "UnsupportedAddrSize", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidOperand", "InvalidRegister", "UnsupportedRegister", "UnsupportedDwarfVersion", "UnsupportedAugmentation", "IncompatibleRegisterSize", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "WindowTooSmall", "Closed", "ParseFailed", "UnresolvedScope", "InvalidEnd", "Incomplete", "NonCanonical", "InvalidDnsPacket", "InvalidHostName", "SectionOversize", "ThreadQuotaExceeded", "SizeTooSmall", "InvalidSyscallParameters"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: ioslot.Toy.vtable
  (Zig.Enc.encode (({ crashHandler := (⟨some 1, 0⟩ : Zig.Ptr), async := (⟨some 2, 0⟩ : Zig.Ptr), concurrent := (⟨some 3, 0⟩ : Zig.Ptr), await := (⟨some 4, 0⟩ : Zig.Ptr), cancel := (⟨some 5, 0⟩ : Zig.Ptr), groupAsync := (⟨some 6, 0⟩ : Zig.Ptr), groupConcurrent := (⟨some 7, 0⟩ : Zig.Ptr), groupAwait := (⟨some 8, 0⟩ : Zig.Ptr), groupCancel := (⟨some 9, 0⟩ : Zig.Ptr), recancel := (⟨some 10, 0⟩ : Zig.Ptr), swapCancelProtection := (⟨some 11, 0⟩ : Zig.Ptr), checkCancel := (⟨some 12, 0⟩ : Zig.Ptr), futexWait := (⟨some 13, 0⟩ : Zig.Ptr), futexWaitUncancelable := (⟨some 14, 0⟩ : Zig.Ptr), futexWake := (⟨some 15, 0⟩ : Zig.Ptr), operate := (⟨some 16, 0⟩ : Zig.Ptr), batchAwaitAsync := (⟨some 17, 0⟩ : Zig.Ptr), batchAwaitConcurrent := (⟨some 18, 0⟩ : Zig.Ptr), batchCancel := (⟨some 19, 0⟩ : Zig.Ptr), dirCreateDir := (⟨some 20, 0⟩ : Zig.Ptr), dirCreateDirPath := (⟨some 21, 0⟩ : Zig.Ptr), dirCreateDirPathOpen := (⟨some 22, 0⟩ : Zig.Ptr), dirOpenDir := (⟨some 23, 0⟩ : Zig.Ptr), dirStat := (⟨some 24, 0⟩ : Zig.Ptr), dirStatFile := (⟨some 25, 0⟩ : Zig.Ptr), dirAccess := (⟨some 26, 0⟩ : Zig.Ptr), dirCreateFile := (⟨some 27, 0⟩ : Zig.Ptr), dirCreateFileAtomic := (⟨some 28, 0⟩ : Zig.Ptr), dirOpenFile := (⟨some 29, 0⟩ : Zig.Ptr), dirClose := (⟨some 30, 0⟩ : Zig.Ptr), dirRead := (⟨some 31, 0⟩ : Zig.Ptr), dirRealPath := (⟨some 32, 0⟩ : Zig.Ptr), dirRealPathFile := (⟨some 33, 0⟩ : Zig.Ptr), dirDeleteFile := (⟨some 34, 0⟩ : Zig.Ptr), dirDeleteDir := (⟨some 35, 0⟩ : Zig.Ptr), dirRename := (⟨some 36, 0⟩ : Zig.Ptr), dirRenamePreserve := (⟨some 37, 0⟩ : Zig.Ptr), dirSymLink := (⟨some 38, 0⟩ : Zig.Ptr), dirReadLink := (⟨some 39, 0⟩ : Zig.Ptr), dirSetOwner := (⟨some 40, 0⟩ : Zig.Ptr), dirSetFileOwner := (⟨some 41, 0⟩ : Zig.Ptr), dirSetPermissions := (⟨some 42, 0⟩ : Zig.Ptr), dirSetFilePermissions := (⟨some 43, 0⟩ : Zig.Ptr), dirSetTimestamps := (⟨some 44, 0⟩ : Zig.Ptr), dirHardLink := (⟨some 45, 0⟩ : Zig.Ptr), fileStat := (⟨some 46, 0⟩ : Zig.Ptr), fileLength := (⟨some 47, 0⟩ : Zig.Ptr), fileClose := (⟨some 48, 0⟩ : Zig.Ptr), fileWritePositional := (⟨some 49, 0⟩ : Zig.Ptr), fileWriteFileStreaming := (⟨some 50, 0⟩ : Zig.Ptr), fileWriteFilePositional := (⟨some 51, 0⟩ : Zig.Ptr), fileReadPositional := (⟨some 52, 0⟩ : Zig.Ptr), fileSeekBy := (⟨some 53, 0⟩ : Zig.Ptr), fileSeekTo := (⟨some 54, 0⟩ : Zig.Ptr), fileSync := (⟨some 55, 0⟩ : Zig.Ptr), fileIsTty := (⟨some 56, 0⟩ : Zig.Ptr), fileEnableAnsiEscapeCodes := (⟨some 57, 0⟩ : Zig.Ptr), fileSupportsAnsiEscapeCodes := (⟨some 58, 0⟩ : Zig.Ptr), fileSetLength := (⟨some 59, 0⟩ : Zig.Ptr), fileSetOwner := (⟨some 60, 0⟩ : Zig.Ptr), fileSetPermissions := (⟨some 61, 0⟩ : Zig.Ptr), fileSetTimestamps := (⟨some 62, 0⟩ : Zig.Ptr), fileLock := (⟨some 63, 0⟩ : Zig.Ptr), fileTryLock := (⟨some 64, 0⟩ : Zig.Ptr), fileUnlock := (⟨some 65, 0⟩ : Zig.Ptr), fileDowngradeLock := (⟨some 66, 0⟩ : Zig.Ptr), fileRealPath := (⟨some 67, 0⟩ : Zig.Ptr), fileHardLink := (⟨some 68, 0⟩ : Zig.Ptr), fileMemoryMapCreate := (⟨some 69, 0⟩ : Zig.Ptr), fileMemoryMapDestroy := (⟨some 70, 0⟩ : Zig.Ptr), fileMemoryMapSetLength := (⟨some 71, 0⟩ : Zig.Ptr), fileMemoryMapRead := (⟨some 72, 0⟩ : Zig.Ptr), fileMemoryMapWrite := (⟨some 73, 0⟩ : Zig.Ptr), processExecutableOpen := (⟨some 74, 0⟩ : Zig.Ptr), processExecutablePath := (⟨some 75, 0⟩ : Zig.Ptr), lockStderr := (⟨some 76, 0⟩ : Zig.Ptr), tryLockStderr := (⟨some 77, 0⟩ : Zig.Ptr), unlockStderr := (⟨some 78, 0⟩ : Zig.Ptr), processCurrentPath := (⟨some 79, 0⟩ : Zig.Ptr), processSetCurrentDir := (⟨some 80, 0⟩ : Zig.Ptr), processSetCurrentPath := (⟨some 81, 0⟩ : Zig.Ptr), processReplace := (⟨some 82, 0⟩ : Zig.Ptr), processSpawn := (⟨some 83, 0⟩ : Zig.Ptr), childWait := (⟨some 84, 0⟩ : Zig.Ptr), childKill := (⟨some 85, 0⟩ : Zig.Ptr), progressParentFile := (⟨some 86, 0⟩ : Zig.Ptr), inheritParentDir := (⟨some 87, 0⟩ : Zig.Ptr), inheritParentFile := (⟨some 88, 0⟩ : Zig.Ptr), now := (⟨some 89, 0⟩ : Zig.Ptr), clockResolution := (⟨some 90, 0⟩ : Zig.Ptr), sleep := (⟨some 91, 0⟩ : Zig.Ptr), random := (⟨some 92, 0⟩ : Zig.Ptr), randomSecure := (⟨some 93, 0⟩ : Zig.Ptr), netListenIp := (⟨some 94, 0⟩ : Zig.Ptr), netAccept := (⟨some 95, 0⟩ : Zig.Ptr), netBindIp := (⟨some 96, 0⟩ : Zig.Ptr), netConnectIp := (⟨some 97, 0⟩ : Zig.Ptr), netListenUnix := (⟨some 98, 0⟩ : Zig.Ptr), netConnectUnix := (⟨some 99, 0⟩ : Zig.Ptr), netSocketCreatePair := (⟨some 100, 0⟩ : Zig.Ptr), netWriteFile := (⟨some 101, 0⟩ : Zig.Ptr), netClose := (⟨some 102, 0⟩ : Zig.Ptr), netShutdown := (⟨some 103, 0⟩ : Zig.Ptr), netInterfaceNameResolve := (⟨some 104, 0⟩ : Zig.Ptr), netInterfaceName := (⟨some 105, 0⟩ : Zig.Ptr), netLookup := (⟨some 106, 0⟩ : Zig.Ptr) } : Io_VTable) : Io_VTable), 8, .constGlobal),
  -- 1: Io.noCrashHandler
  (#[.undef], 1, .constGlobal),
  -- 2: Io.noAsync
  (#[.undef], 1, .constGlobal),
  -- 3: Io.failingConcurrent
  (#[.undef], 1, .constGlobal),
  -- 4: Io.unreachableAwait
  (#[.undef], 1, .constGlobal),
  -- 5: Io.unreachableCancel
  (#[.undef], 1, .constGlobal),
  -- 6: Io.noGroupAsync
  (#[.undef], 1, .constGlobal),
  -- 7: Io.failingGroupConcurrent
  (#[.undef], 1, .constGlobal),
  -- 8: Io.unreachableGroupAwait
  (#[.undef], 1, .constGlobal),
  -- 9: Io.unreachableGroupCancel
  (#[.undef], 1, .constGlobal),
  -- 10: Io.unreachableRecancel
  (#[.undef], 1, .constGlobal),
  -- 11: Io.unreachableSwapCancelProtection
  (#[.undef], 1, .constGlobal),
  -- 12: Io.unreachableCheckCancel
  (#[.undef], 1, .constGlobal),
  -- 13: Io.noFutexWait
  (#[.undef], 1, .constGlobal),
  -- 14: Io.noFutexWaitUncancelable
  (#[.undef], 1, .constGlobal),
  -- 15: Io.noFutexWake
  (#[.undef], 1, .constGlobal),
  -- 16: Io.failingOperate
  (#[.undef], 1, .constGlobal),
  -- 17: Io.unreachableBatchAwaitAsync
  (#[.undef], 1, .constGlobal),
  -- 18: Io.unreachableBatchAwaitConcurrent
  (#[.undef], 1, .constGlobal),
  -- 19: Io.unreachableBatchCancel
  (#[.undef], 1, .constGlobal),
  -- 20: Io.failingDirCreateDir
  (#[.undef], 1, .constGlobal),
  -- 21: Io.failingDirCreateDirPath
  (#[.undef], 1, .constGlobal),
  -- 22: Io.failingDirCreateDirPathOpen
  (#[.undef], 1, .constGlobal),
  -- 23: Io.failingDirOpenDir
  (#[.undef], 1, .constGlobal),
  -- 24: Io.failingDirStat
  (#[.undef], 1, .constGlobal),
  -- 25: Io.failingDirStatFile
  (#[.undef], 1, .constGlobal),
  -- 26: Io.failingDirAccess
  (#[.undef], 1, .constGlobal),
  -- 27: Io.failingDirCreateFile
  (#[.undef], 1, .constGlobal),
  -- 28: Io.failingDirCreateFileAtomic
  (#[.undef], 1, .constGlobal),
  -- 29: Io.failingDirOpenFile
  (#[.undef], 1, .constGlobal),
  -- 30: Io.unreachableDirClose
  (#[.undef], 1, .constGlobal),
  -- 31: Io.noDirRead
  (#[.undef], 1, .constGlobal),
  -- 32: Io.failingDirRealPath
  (#[.undef], 1, .constGlobal),
  -- 33: Io.failingDirRealPathFile
  (#[.undef], 1, .constGlobal),
  -- 34: Io.failingDirDeleteFile
  (#[.undef], 1, .constGlobal),
  -- 35: Io.failingDirDeleteDir
  (#[.undef], 1, .constGlobal),
  -- 36: Io.failingDirRename
  (#[.undef], 1, .constGlobal),
  -- 37: Io.failingDirRenamePreserve
  (#[.undef], 1, .constGlobal),
  -- 38: Io.failingDirSymLink
  (#[.undef], 1, .constGlobal),
  -- 39: Io.failingDirReadLink
  (#[.undef], 1, .constGlobal),
  -- 40: Io.failingDirSetOwner
  (#[.undef], 1, .constGlobal),
  -- 41: Io.failingDirSetFileOwner
  (#[.undef], 1, .constGlobal),
  -- 42: Io.failingDirSetPermissions
  (#[.undef], 1, .constGlobal),
  -- 43: Io.failingDirSetFilePermissions
  (#[.undef], 1, .constGlobal),
  -- 44: Io.noDirSetTimestamps
  (#[.undef], 1, .constGlobal),
  -- 45: Io.failingDirHardLink
  (#[.undef], 1, .constGlobal),
  -- 46: Io.failingFileStat
  (#[.undef], 1, .constGlobal),
  -- 47: Io.failingFileLength
  (#[.undef], 1, .constGlobal),
  -- 48: Io.unreachableFileClose
  (#[.undef], 1, .constGlobal),
  -- 49: Io.failingFileWritePositional
  (#[.undef], 1, .constGlobal),
  -- 50: Io.noFileWriteFileStreaming
  (#[.undef], 1, .constGlobal),
  -- 51: Io.noFileWriteFilePositional
  (#[.undef], 1, .constGlobal),
  -- 52: Io.failingFileReadPositional
  (#[.undef], 1, .constGlobal),
  -- 53: Io.failingFileSeekBy
  (#[.undef], 1, .constGlobal),
  -- 54: Io.failingFileSeekTo
  (#[.undef], 1, .constGlobal),
  -- 55: Io.failingFileSync
  (#[.undef], 1, .constGlobal),
  -- 56: Io.unreachableFileIsTty
  (#[.undef], 1, .constGlobal),
  -- 57: Io.unreachableFileEnableAnsiEscapeCodes
  (#[.undef], 1, .constGlobal),
  -- 58: Io.unreachableFileSupportsAnsiEscapeCodes
  (#[.undef], 1, .constGlobal),
  -- 59: Io.failingFileSetLength
  (#[.undef], 1, .constGlobal),
  -- 60: Io.failingFileSetOwner
  (#[.undef], 1, .constGlobal),
  -- 61: Io.failingFileSetPermissions
  (#[.undef], 1, .constGlobal),
  -- 62: Io.noFileSetTimestamps
  (#[.undef], 1, .constGlobal),
  -- 63: Io.failingFileLock
  (#[.undef], 1, .constGlobal),
  -- 64: Io.failingFileTryLock
  (#[.undef], 1, .constGlobal),
  -- 65: Io.unreachableFileUnlock
  (#[.undef], 1, .constGlobal),
  -- 66: Io.failingFileDowngradeLock
  (#[.undef], 1, .constGlobal),
  -- 67: Io.failingFileRealPath
  (#[.undef], 1, .constGlobal),
  -- 68: Io.failingFileHardLink
  (#[.undef], 1, .constGlobal),
  -- 69: Io.failingFileMemoryMapCreate
  (#[.undef], 1, .constGlobal),
  -- 70: Io.unreachableFileMemoryMapDestroy
  (#[.undef], 1, .constGlobal),
  -- 71: Io.unreachableFileMemoryMapSetLength
  (#[.undef], 1, .constGlobal),
  -- 72: Io.unreachableFileMemoryMapRead
  (#[.undef], 1, .constGlobal),
  -- 73: Io.unreachableFileMemoryMapWrite
  (#[.undef], 1, .constGlobal),
  -- 74: Io.failingProcessExecutableOpen
  (#[.undef], 1, .constGlobal),
  -- 75: Io.failingProcessExecutablePath
  (#[.undef], 1, .constGlobal),
  -- 76: Io.unreachableLockStderr
  (#[.undef], 1, .constGlobal),
  -- 77: Io.noTryLockStderr
  (#[.undef], 1, .constGlobal),
  -- 78: Io.unreachableUnlockStderr
  (#[.undef], 1, .constGlobal),
  -- 79: Io.failingProcessCurrentPath
  (#[.undef], 1, .constGlobal),
  -- 80: Io.failingProcessSetCurrentDir
  (#[.undef], 1, .constGlobal),
  -- 81: Io.failingProcessSetCurrentPath
  (#[.undef], 1, .constGlobal),
  -- 82: Io.failingProcessReplace
  (#[.undef], 1, .constGlobal),
  -- 83: Io.failingProcessSpawn
  (#[.undef], 1, .constGlobal),
  -- 84: Io.unreachableChildWait
  (#[.undef], 1, .constGlobal),
  -- 85: Io.unreachableChildKill
  (#[.undef], 1, .constGlobal),
  -- 86: Io.failingProgressParentFile
  (#[.undef], 1, .constGlobal),
  -- 87: Io.failingInheritParentDir
  (#[.undef], 1, .constGlobal),
  -- 88: Io.failingInheritParentFile
  (#[.undef], 1, .constGlobal),
  -- 89: ioslot.Toy.now
  (#[.undef], 1, .constGlobal),
  -- 90: Io.failingClockResolution
  (#[.undef], 1, .constGlobal),
  -- 91: Io.noSleep
  (#[.undef], 1, .constGlobal),
  -- 92: ioslot.Toy.random
  (#[.undef], 1, .constGlobal),
  -- 93: Io.failingRandomSecure
  (#[.undef], 1, .constGlobal),
  -- 94: Io.failingNetListenIp
  (#[.undef], 1, .constGlobal),
  -- 95: Io.failingNetAccept
  (#[.undef], 1, .constGlobal),
  -- 96: Io.failingNetBindIp
  (#[.undef], 1, .constGlobal),
  -- 97: Io.failingNetConnectIp
  (#[.undef], 1, .constGlobal),
  -- 98: Io.failingNetListenUnix
  (#[.undef], 1, .constGlobal),
  -- 99: Io.failingNetConnectUnix
  (#[.undef], 1, .constGlobal),
  -- 100: Io.failingNetSocketCreatePair
  (#[.undef], 1, .constGlobal),
  -- 101: Io.failingNetWriteFile
  (#[.undef], 1, .constGlobal),
  -- 102: Io.unreachableNetClose
  (#[.undef], 1, .constGlobal),
  -- 103: Io.failingNetShutdown
  (#[.undef], 1, .constGlobal),
  -- 104: Io.failingNetInterfaceNameResolve
  (#[.undef], 1, .constGlobal),
  -- 105: Io.unreachableNetInterfaceName
  (#[.undef], 1, .constGlobal),
  -- 106: Io.failingNetLookup
  (#[.undef], 1, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

/-- The spawn targets of the program. -/
inductive Tgt where

/-- The environment's implementations of the open interfaces (`docs/interfaces.md`,
premise EXT-05): `call<i> f args` runs the environment's function at `f`, a pointer that is no
function of the program. -/
class Ext where
  /-- `fn (?*anyopaque, Io.Clock) Io.Timestamp` -/
  call0 : Zig.Ptr → (Option (Zig.Ptr)) → (Io_Clock) → Zig.ConcM Tgt (Io_Timestamp)
  /-- `fn (?*anyopaque, []u8) void` -/
  call1 : Zig.Ptr → (Option (Zig.Ptr)) → (Zig.Slice) → Zig.ConcM Tgt (Unit)

/-- The closed program's environment: no function besides the program's. -/
@[reducible] def Ext.closed : Ext where
  call0 _ _ _ := throw .illegal
  call1 _ _ _ := throw .illegal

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

structure Io_noFutexWaitLocals where
  deriving Inhabited

inductive Io_noFutexWaitExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br6 (v : Bool)

def Io_noFutexWait (p0 : Option (Zig.Ptr)) (p1 : Zig.Ptr) (p2 : BitVec 32) (p3 : Io_Timeout) : Zig.MemM (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let i4 ← Zig.load (BitVec 32) 4 p1
    let i5 ← pure (i4 == p2)
    match ← ((do
      if i5 then (do
        pure (.br6 true))
      else (do
        let i9 ← pure (Io_Timeout.tag p3)
        let i10 ← pure (i9 != Io_TimeoutTag.none)
        pure (.br6 i10))) : Zig.MM Io_noFutexWaitLocals Io_noFutexWaitExit) with
    | .br6 v6 => (do
      let _i12 ← Zig.callR (debug_assert v6)
      pure (.ret (.ok () : Except Zig.ErrName (Unit))))
    | e => pure e) : Zig.MM Io_noFutexWaitLocals Io_noFutexWaitExit).run' (default : Io_noFutexWaitLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Io_noFutexWait

structure Io_noFutexWaitUncancelableLocals where
  deriving Inhabited

inductive Io_noFutexWaitUncancelableExit where
  | ret

def Io_noFutexWaitUncancelable (p0 : Option (Zig.Ptr)) (p1 : Zig.Ptr) (p2 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← Zig.load (BitVec 32) 4 p1
    let i4 ← pure (i3 == p2)
    let _i5 ← Zig.callR (debug_assert i4)
    pure .ret) : Zig.MM Io_noFutexWaitUncancelableLocals Io_noFutexWaitUncancelableExit).run' (default : Io_noFutexWaitUncancelableLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Io_noFutexWaitUncancelable

structure Io_noFutexWakeLocals where
  deriving Inhabited

inductive Io_noFutexWakeExit where
  | ret

def Io_noFutexWake (p0 : Option (Zig.Ptr)) (p1 : Zig.Ptr) (p2 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    pure .ret) : Zig.MM Io_noFutexWakeLocals Io_noFutexWakeExit).run' (default : Io_noFutexWakeLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Io_noFutexWake

structure Toy_randomLocals where
  deriving Inhabited

inductive Toy_randomExit where
  | ret
  | br3

def Toy_random (p0 : Option (Zig.Ptr)) (p1 : Zig.Slice) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← Zig.callR (Zig.optPtrIsSome p0)
    match ← ((do
      if i2 then (do
        pure .br3)
      else (do
        throw (.site Toy_randomLocals 6 .panic))) : Zig.MM Toy_randomLocals Toy_randomExit) with
    | .br3 => (do
      let i8 ← Zig.optPayload p0
      let i9 ← pure (i8)
      let i10 ← pure i9
      let i11 ← pure i9
      let i12 ← Zig.load (BitVec 8) 1 i11
      let i13 ← pure (Zig.mulWrap i12 (5 : BitVec 8))
      let i14 ← pure (Zig.addWrap i13 (1 : BitVec 8))
      let _i15 ← Zig.store (α := BitVec 8) 1 i10 i14
      let i16 ← pure i9
      let i17 ← Zig.load (BitVec 8) 1 i16
      let _i18 ← pure p1.len
      let _i19 ← Zig.callM (Zig.memset (α := BitVec 8) 1 p1.ptr p1.len (some i17))
      pure .ret)
    | e => pure e) : Zig.MM Toy_randomLocals Toy_randomExit).run' (default : Toy_randomLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Toy_random

structure Io_randomLocals where
  deriving Inhabited

inductive Io_randomExit where
  | ret

def Io_random [Ext] (p0 : Io) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← pure ((p0).vtable)
    let i3 ← Zig.callMC (Zig.ptrProject i2 (·.add 728))
    let i4 ← Zig.load (Zig.Ptr) 8 i3
    let i5 ← pure ((p0).userdata)
    let _i6 ← (if i4 == (⟨some 92, 0⟩ : Zig.Ptr) then Zig.callMC (Toy_random i5 p1) else Zig.callC (Zig.extCall (Ext.call1 i4 i5 p1)))
    pure .ret) : Zig.CM Tgt Io_randomLocals Io_randomExit).run' (default : Io_randomLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Io_random

structure Toy_ioLocals where
  local1 : Io
  deriving Inhabited

inductive Toy_ioExit where
  | ret (v : Io)

def Toy_io (p0 : Zig.Ptr) : Zig.MemM (Io) := do
  let e ← ((do
    let i3 ← pure (p0)
    let i4 ← pure (some i3)
    let _i5 ← modify (fun s => { s with local1 := { s.local1 with userdata := i4 } })
    let _i7 ← modify (fun s => { s with local1 := { s.local1 with vtable := (⟨some 0, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM Toy_ioLocals Toy_ioExit).run' (default : Toy_ioLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Toy_io

structure Toy_nowLocals where
  local14 : Io_Timestamp
  deriving Inhabited

inductive Toy_nowExit where
  | ret (v : Io_Timestamp)
  | br3

def Toy_now (p0 : Option (Zig.Ptr)) (p1 : Io_Clock) : Zig.MemM (Io_Timestamp) := do
  let e ← ((do
    let i2 ← Zig.callR (Zig.optPtrIsSome p0)
    match ← ((do
      if i2 then (do
        pure .br3)
      else (do
        throw (.site Toy_nowLocals 6 .panic))) : Zig.MM Toy_nowLocals Toy_nowExit) with
    | .br3 => (do
      let i8 ← Zig.optPayload p0
      let i9 ← pure (i8)
      let i10 ← pure i9
      let i11 ← Zig.load (BitVec 8) 1 i10
      let i12 ← pure (Zig.addWrap i11 (1 : BitVec 8))
      let _i13 ← Zig.store (α := BitVec 8) 1 i10 i12
      let i16 ← pure i9
      let i17 ← Zig.load (BitVec 8) 1 i16
      let i18 ← Zig.intCast false true 96 i17 (safe := false)
      let _i19 ← modify (fun s => { s with local14 := { s.local14 with nanoseconds := i18 } })
      pure (.ret (← get).local14))
    | e => pure e) : Zig.MM Toy_nowLocals Toy_nowExit).run' (default : Toy_nowLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Toy_now

structure awakeOnlyLocals where
  local8 : Io_Timestamp
  deriving Inhabited

inductive awakeOnlyExit where
  | ret (v : Io_Timestamp)
  | br2

def awakeOnly (p0 : Option (Zig.Ptr)) (p1 : Io_Clock) : Zig.MemM (Io_Timestamp) := do
  let e ← ((do
    match ← ((do
      let i3 ← pure (p1 != Io_Clock.awake)
      if i3 then (do
        throw (.site awakeOnlyLocals 5 .unreachable))
      else (do
        pure .br2)) : Zig.MM awakeOnlyLocals awakeOnlyExit) with
    | .br2 => (do
      let _i10 ← modify (fun s => { s with local8 := { s.local8 with nanoseconds := (0 : BitVec 96) } })
      pure (.ret (← get).local8))
    | e => pure e) : Zig.MM awakeOnlyLocals awakeOnlyExit).run' (default : awakeOnlyLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] awakeOnly

structure clockLocals where
  deriving Inhabited

inductive clockExit where
  | ret (v : BitVec 96)

def clock [Ext] (p0 : Io) : Zig.ConcM Tgt (BitVec 96) := do
  let e ← ((do
    let i1 ← pure ((p0).vtable)
    let i2 ← Zig.callMC (Zig.ptrProject i1 (·.add 704))
    let i3 ← Zig.load (Zig.Ptr) 8 i2
    let i4 ← pure ((p0).userdata)
    let i5 ← (if i3 == (⟨some 89, 0⟩ : Zig.Ptr) then Zig.callMC (Toy_now i4 Io_Clock.awake) else Zig.callC (Zig.extCall (Ext.call0 i3 i4 Io_Clock.awake)))
    let i6 ← pure ((i5).nanoseconds)
    pure (.ret i6)) : Zig.CM Tgt clockLocals clockExit).run' (default : clockLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] clock

structure clockToyLocals where
  deriving Inhabited

inductive clockToyExit where
  | ret (v : BitVec 96)

def clockToy [Ext] (p0 : Zig.Ptr) : Zig.ConcM Tgt (BitVec 96) := do
  let e ← ((do
    let i1 ← Zig.callMC (Toy_io p0)
    let i2 ← Zig.callC (clock i1)
    pure (.ret i2)) : Zig.CM Tgt clockToyLocals clockToyExit).run' (default : clockToyLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] clockToy

structure rollLocals where
  b : Zig.Ptr
  deriving Inhabited

inductive rollExit where
  | ret (v : BitVec 8)

def roll [Ext] (p0 : Io) : Zig.ConcM Tgt (BitVec 8) := do
  let s1 ← Zig.allocStack 1 1
  let e ← ((do
    let i1 ← pure (← get).b
    let _i2 ← Zig.storeUndef (Vector (BitVec 8) 1) 1 i1
    let i3 ← pure (⟨i1, (1 : BitVec 64)⟩ : Zig.Slice)
    let _i4 ← Zig.callC (Io_random p0 i3)
    let i5 ← Zig.callMC (Zig.load (BitVec 8) 1 (i1.elem 1 (0 : BitVec 64)))
    let i6 ← Zig.rem false i5 (6 : BitVec 8)
    let i7 ← Zig.add false i6 (1 : BitVec 8)
    pure (.ret i7)) : Zig.CM Tgt rollLocals rollExit).run' { (default : rollLocals) with b := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] roll

structure rollToyLocals where
  deriving Inhabited

inductive rollToyExit where
  | ret (v : BitVec 8)

def rollToy [Ext] (p0 : Zig.Ptr) : Zig.ConcM Tgt (BitVec 8) := do
  let e ← ((do
    let i1 ← Zig.callMC (Toy_io p0)
    let i2 ← Zig.callC (roll i1)
    pure (.ret i2)) : Zig.CM Tgt rollToyLocals rollToyExit).run' (default : rollToyLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] rollToy

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch [Ext] : Tgt → Zig.ConcM Tgt Unit :=
  fun t => nomatch t

attribute [zig_run] dispatch

end IoOpen.IoSlot