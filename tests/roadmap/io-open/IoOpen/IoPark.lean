-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","io_model":"translated","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
-- air2lean-interfaces: {"ext":[{"field":"call0","type":"fn (?*anyopaque, *const u32, u32, Io.Timeout) error{Canceled}!void"}],"interfaces":[{"contract":"Zig.IoFutexImpl","interface":"std.Io","premise":"EXT-05","struct":"Io.VTable"}]}
import ZigLean


namespace IoOpen.IoPark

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
def errorTable : Array Zig.ErrName := #["Canceled", "ConcurrencyUnavailable", "InputOutput", "SystemResources", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "WouldBlock", "AccessDenied", "LockViolation", "Unexpected", "EndOfStream", "DiskQuota", "FileTooBig", "NoSpaceLeft", "DeviceBusy", "PermissionDenied", "BrokenPipe", "NotOpenForWriting", "NoDevice", "FileBusy", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "Unseekable", "Unimplemented", "CorruptedData", "ReadFailed", "NotTerminalDevice", "NonResizable", "LockedMemoryLimitExceeded", "OutOfMemory", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "Unsupported", "WriteFailed", "Overflow", "InvalidDebugInfo", "MissingDebugInfo", "UnsupportedDebugInfo", "StreamTooLong", "NoSymtab", "NoStrtab", "BadSymtab", "TruncatedElfFile", "InvalidCompressedSection", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfClass", "InvalidElfEndian", "MemoryMappingNotSupported", "CrcMismatch", "MappingAlreadyExists", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "InvalidCharacter", "UnsupportedAddrSize", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidOperand", "InvalidRegister", "UnsupportedRegister", "UnsupportedDwarfVersion", "UnsupportedAugmentation", "IncompatibleRegisterSize", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "WindowTooSmall", "Closed", "ParseFailed", "UnresolvedScope", "InvalidEnd", "Incomplete", "NonCanonical", "InvalidDnsPacket", "InvalidHostName", "SectionOversize", "ThreadQuotaExceeded", "SizeTooSmall", "InvalidSyscallParameters"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

/-- The spawn targets of the program. -/
inductive Tgt where

/-- The environment's implementations of the open interfaces (`docs/interfaces.md`,
premise EXT-05): `call<i> f args` runs the environment's function at `f`, a pointer that is no
function of the program. -/
class Ext where
  /-- `fn (?*anyopaque, *const u32, u32, Io.Timeout) error{Canceled}!void` -/
  call0 : Zig.Ptr → (Option (Zig.Ptr)) → (Zig.Ptr) → (BitVec 32) → (Io_Timeout) → Zig.ConcM Tgt (Except Zig.ErrName (Unit))

/-- The closed program's environment: no function besides the program's. -/
@[reducible] def Ext.closed : Ext where
  call0 _ _ _ _ _ := throw .illegal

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

structure Io_futexWait__anon_3817be9445dbLocals where
  deriving Inhabited

inductive Io_futexWait__anon_3817be9445dbExit where
  | ret (v : Except Zig.ErrName (Unit))

def Io_futexWait__anon_3817be9445db [Ext] (p0 : Io) (p1 : Zig.Ptr) (p2 : BitVec 32) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let i3 ← Zig.callC (Io_futexWaitTimeout__anon_e7b2900e549d p0 p1 p2 Io_Timeout.none)
    pure (.ret i3)) : Zig.CM Tgt Io_futexWait__anon_3817be9445dbLocals Io_futexWait__anon_3817be9445dbExit).run' (default : Io_futexWait__anon_3817be9445dbLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_futexWait__anon_3817be9445db

structure parkLocals where
  deriving Inhabited

inductive parkExit where
  | ret (v : Except Zig.ErrName (Unit))

def park [Ext] (p0 : Io) (p1 : Zig.Ptr) (p2 : BitVec 32) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let i3 ← pure (p1)
    let i4 ← Zig.callC (Io_futexWait__anon_3817be9445db p0 i3 p2)
    pure (.ret i4)) : Zig.CM Tgt parkLocals parkExit).run' (default : parkLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] park

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch [Ext] : Tgt → Zig.ConcM Tgt Unit :=
  fun t => nomatch t

attribute [zig_run] dispatch

end IoOpen.IoPark