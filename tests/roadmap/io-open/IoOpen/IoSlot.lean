-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","io_model":"translated","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
-- air2lean-interfaces: {"ext":[{"field":"call0","type":"fn (?*anyopaque, []u8) void"}],"interfaces":[{"contract":"Zig.Full.randomFillPre","interface":"std.Io","premise":"EXT-05","struct":"Io.VTable"}]}
import ZigLean


namespace IoOpen.IoSlot

structure Toy where
  state : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Toy where
  size := 1
  align := 1
  encode v := Zig.Enc.fields 1 [(0, Zig.Enc.encode v.state)]
  decode bs := do pure { state := ← Zig.Enc.decodeAt bs 0 }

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

instance : Zig.Enc Io_VTable where
  size := 848
  align := 8
  encode v := Zig.Enc.fields 848 [(0, Zig.Enc.encode v.crashHandler), (8, Zig.Enc.encode v.async), (16, Zig.Enc.encode v.concurrent), (24, Zig.Enc.encode v.await), (32, Zig.Enc.encode v.cancel), (40, Zig.Enc.encode v.groupAsync), (48, Zig.Enc.encode v.groupConcurrent), (56, Zig.Enc.encode v.groupAwait), (64, Zig.Enc.encode v.groupCancel), (72, Zig.Enc.encode v.recancel), (80, Zig.Enc.encode v.swapCancelProtection), (88, Zig.Enc.encode v.checkCancel), (96, Zig.Enc.encode v.futexWait), (104, Zig.Enc.encode v.futexWaitUncancelable), (112, Zig.Enc.encode v.futexWake), (120, Zig.Enc.encode v.operate), (128, Zig.Enc.encode v.batchAwaitAsync), (136, Zig.Enc.encode v.batchAwaitConcurrent), (144, Zig.Enc.encode v.batchCancel), (152, Zig.Enc.encode v.dirCreateDir), (160, Zig.Enc.encode v.dirCreateDirPath), (168, Zig.Enc.encode v.dirCreateDirPathOpen), (176, Zig.Enc.encode v.dirOpenDir), (184, Zig.Enc.encode v.dirStat), (192, Zig.Enc.encode v.dirStatFile), (200, Zig.Enc.encode v.dirAccess), (208, Zig.Enc.encode v.dirCreateFile), (216, Zig.Enc.encode v.dirCreateFileAtomic), (224, Zig.Enc.encode v.dirOpenFile), (232, Zig.Enc.encode v.dirClose), (240, Zig.Enc.encode v.dirRead), (248, Zig.Enc.encode v.dirRealPath), (256, Zig.Enc.encode v.dirRealPathFile), (264, Zig.Enc.encode v.dirDeleteFile), (272, Zig.Enc.encode v.dirDeleteDir), (280, Zig.Enc.encode v.dirRename), (288, Zig.Enc.encode v.dirRenamePreserve), (296, Zig.Enc.encode v.dirSymLink), (304, Zig.Enc.encode v.dirReadLink), (312, Zig.Enc.encode v.dirSetOwner), (320, Zig.Enc.encode v.dirSetFileOwner), (328, Zig.Enc.encode v.dirSetPermissions), (336, Zig.Enc.encode v.dirSetFilePermissions), (344, Zig.Enc.encode v.dirSetTimestamps), (352, Zig.Enc.encode v.dirHardLink), (360, Zig.Enc.encode v.fileStat), (368, Zig.Enc.encode v.fileLength), (376, Zig.Enc.encode v.fileClose), (384, Zig.Enc.encode v.fileWritePositional), (392, Zig.Enc.encode v.fileWriteFileStreaming), (400, Zig.Enc.encode v.fileWriteFilePositional), (408, Zig.Enc.encode v.fileReadPositional), (416, Zig.Enc.encode v.fileSeekBy), (424, Zig.Enc.encode v.fileSeekTo), (432, Zig.Enc.encode v.fileSync), (440, Zig.Enc.encode v.fileIsTty), (448, Zig.Enc.encode v.fileEnableAnsiEscapeCodes), (456, Zig.Enc.encode v.fileSupportsAnsiEscapeCodes), (464, Zig.Enc.encode v.fileSetLength), (472, Zig.Enc.encode v.fileSetOwner), (480, Zig.Enc.encode v.fileSetPermissions), (488, Zig.Enc.encode v.fileSetTimestamps), (496, Zig.Enc.encode v.fileLock), (504, Zig.Enc.encode v.fileTryLock), (512, Zig.Enc.encode v.fileUnlock), (520, Zig.Enc.encode v.fileDowngradeLock), (528, Zig.Enc.encode v.fileRealPath), (536, Zig.Enc.encode v.fileHardLink), (544, Zig.Enc.encode v.fileMemoryMapCreate), (552, Zig.Enc.encode v.fileMemoryMapDestroy), (560, Zig.Enc.encode v.fileMemoryMapSetLength), (568, Zig.Enc.encode v.fileMemoryMapRead), (576, Zig.Enc.encode v.fileMemoryMapWrite), (584, Zig.Enc.encode v.processExecutableOpen), (592, Zig.Enc.encode v.processExecutablePath), (600, Zig.Enc.encode v.lockStderr), (608, Zig.Enc.encode v.tryLockStderr), (616, Zig.Enc.encode v.unlockStderr), (624, Zig.Enc.encode v.processCurrentPath), (632, Zig.Enc.encode v.processSetCurrentDir), (640, Zig.Enc.encode v.processSetCurrentPath), (648, Zig.Enc.encode v.processReplace), (656, Zig.Enc.encode v.processSpawn), (664, Zig.Enc.encode v.childWait), (672, Zig.Enc.encode v.childKill), (680, Zig.Enc.encode v.progressParentFile), (688, Zig.Enc.encode v.inheritParentDir), (696, Zig.Enc.encode v.inheritParentFile), (704, Zig.Enc.encode v.now), (712, Zig.Enc.encode v.clockResolution), (720, Zig.Enc.encode v.sleep), (728, Zig.Enc.encode v.random), (736, Zig.Enc.encode v.randomSecure), (744, Zig.Enc.encode v.netListenIp), (752, Zig.Enc.encode v.netAccept), (760, Zig.Enc.encode v.netBindIp), (768, Zig.Enc.encode v.netConnectIp), (776, Zig.Enc.encode v.netListenUnix), (784, Zig.Enc.encode v.netConnectUnix), (792, Zig.Enc.encode v.netSocketCreatePair), (800, Zig.Enc.encode v.netWriteFile), (808, Zig.Enc.encode v.netClose), (816, Zig.Enc.encode v.netShutdown), (824, Zig.Enc.encode v.netInterfaceNameResolve), (832, Zig.Enc.encode v.netInterfaceName), (840, Zig.Enc.encode v.netLookup)]
  decode bs := do pure { crashHandler := ← Zig.Enc.decodeAt bs 0, async := ← Zig.Enc.decodeAt bs 8, concurrent := ← Zig.Enc.decodeAt bs 16, await := ← Zig.Enc.decodeAt bs 24, cancel := ← Zig.Enc.decodeAt bs 32, groupAsync := ← Zig.Enc.decodeAt bs 40, groupConcurrent := ← Zig.Enc.decodeAt bs 48, groupAwait := ← Zig.Enc.decodeAt bs 56, groupCancel := ← Zig.Enc.decodeAt bs 64, recancel := ← Zig.Enc.decodeAt bs 72, swapCancelProtection := ← Zig.Enc.decodeAt bs 80, checkCancel := ← Zig.Enc.decodeAt bs 88, futexWait := ← Zig.Enc.decodeAt bs 96, futexWaitUncancelable := ← Zig.Enc.decodeAt bs 104, futexWake := ← Zig.Enc.decodeAt bs 112, operate := ← Zig.Enc.decodeAt bs 120, batchAwaitAsync := ← Zig.Enc.decodeAt bs 128, batchAwaitConcurrent := ← Zig.Enc.decodeAt bs 136, batchCancel := ← Zig.Enc.decodeAt bs 144, dirCreateDir := ← Zig.Enc.decodeAt bs 152, dirCreateDirPath := ← Zig.Enc.decodeAt bs 160, dirCreateDirPathOpen := ← Zig.Enc.decodeAt bs 168, dirOpenDir := ← Zig.Enc.decodeAt bs 176, dirStat := ← Zig.Enc.decodeAt bs 184, dirStatFile := ← Zig.Enc.decodeAt bs 192, dirAccess := ← Zig.Enc.decodeAt bs 200, dirCreateFile := ← Zig.Enc.decodeAt bs 208, dirCreateFileAtomic := ← Zig.Enc.decodeAt bs 216, dirOpenFile := ← Zig.Enc.decodeAt bs 224, dirClose := ← Zig.Enc.decodeAt bs 232, dirRead := ← Zig.Enc.decodeAt bs 240, dirRealPath := ← Zig.Enc.decodeAt bs 248, dirRealPathFile := ← Zig.Enc.decodeAt bs 256, dirDeleteFile := ← Zig.Enc.decodeAt bs 264, dirDeleteDir := ← Zig.Enc.decodeAt bs 272, dirRename := ← Zig.Enc.decodeAt bs 280, dirRenamePreserve := ← Zig.Enc.decodeAt bs 288, dirSymLink := ← Zig.Enc.decodeAt bs 296, dirReadLink := ← Zig.Enc.decodeAt bs 304, dirSetOwner := ← Zig.Enc.decodeAt bs 312, dirSetFileOwner := ← Zig.Enc.decodeAt bs 320, dirSetPermissions := ← Zig.Enc.decodeAt bs 328, dirSetFilePermissions := ← Zig.Enc.decodeAt bs 336, dirSetTimestamps := ← Zig.Enc.decodeAt bs 344, dirHardLink := ← Zig.Enc.decodeAt bs 352, fileStat := ← Zig.Enc.decodeAt bs 360, fileLength := ← Zig.Enc.decodeAt bs 368, fileClose := ← Zig.Enc.decodeAt bs 376, fileWritePositional := ← Zig.Enc.decodeAt bs 384, fileWriteFileStreaming := ← Zig.Enc.decodeAt bs 392, fileWriteFilePositional := ← Zig.Enc.decodeAt bs 400, fileReadPositional := ← Zig.Enc.decodeAt bs 408, fileSeekBy := ← Zig.Enc.decodeAt bs 416, fileSeekTo := ← Zig.Enc.decodeAt bs 424, fileSync := ← Zig.Enc.decodeAt bs 432, fileIsTty := ← Zig.Enc.decodeAt bs 440, fileEnableAnsiEscapeCodes := ← Zig.Enc.decodeAt bs 448, fileSupportsAnsiEscapeCodes := ← Zig.Enc.decodeAt bs 456, fileSetLength := ← Zig.Enc.decodeAt bs 464, fileSetOwner := ← Zig.Enc.decodeAt bs 472, fileSetPermissions := ← Zig.Enc.decodeAt bs 480, fileSetTimestamps := ← Zig.Enc.decodeAt bs 488, fileLock := ← Zig.Enc.decodeAt bs 496, fileTryLock := ← Zig.Enc.decodeAt bs 504, fileUnlock := ← Zig.Enc.decodeAt bs 512, fileDowngradeLock := ← Zig.Enc.decodeAt bs 520, fileRealPath := ← Zig.Enc.decodeAt bs 528, fileHardLink := ← Zig.Enc.decodeAt bs 536, fileMemoryMapCreate := ← Zig.Enc.decodeAt bs 544, fileMemoryMapDestroy := ← Zig.Enc.decodeAt bs 552, fileMemoryMapSetLength := ← Zig.Enc.decodeAt bs 560, fileMemoryMapRead := ← Zig.Enc.decodeAt bs 568, fileMemoryMapWrite := ← Zig.Enc.decodeAt bs 576, processExecutableOpen := ← Zig.Enc.decodeAt bs 584, processExecutablePath := ← Zig.Enc.decodeAt bs 592, lockStderr := ← Zig.Enc.decodeAt bs 600, tryLockStderr := ← Zig.Enc.decodeAt bs 608, unlockStderr := ← Zig.Enc.decodeAt bs 616, processCurrentPath := ← Zig.Enc.decodeAt bs 624, processSetCurrentDir := ← Zig.Enc.decodeAt bs 632, processSetCurrentPath := ← Zig.Enc.decodeAt bs 640, processReplace := ← Zig.Enc.decodeAt bs 648, processSpawn := ← Zig.Enc.decodeAt bs 656, childWait := ← Zig.Enc.decodeAt bs 664, childKill := ← Zig.Enc.decodeAt bs 672, progressParentFile := ← Zig.Enc.decodeAt bs 680, inheritParentDir := ← Zig.Enc.decodeAt bs 688, inheritParentFile := ← Zig.Enc.decodeAt bs 696, now := ← Zig.Enc.decodeAt bs 704, clockResolution := ← Zig.Enc.decodeAt bs 712, sleep := ← Zig.Enc.decodeAt bs 720, random := ← Zig.Enc.decodeAt bs 728, randomSecure := ← Zig.Enc.decodeAt bs 736, netListenIp := ← Zig.Enc.decodeAt bs 744, netAccept := ← Zig.Enc.decodeAt bs 752, netBindIp := ← Zig.Enc.decodeAt bs 760, netConnectIp := ← Zig.Enc.decodeAt bs 768, netListenUnix := ← Zig.Enc.decodeAt bs 776, netConnectUnix := ← Zig.Enc.decodeAt bs 784, netSocketCreatePair := ← Zig.Enc.decodeAt bs 792, netWriteFile := ← Zig.Enc.decodeAt bs 800, netClose := ← Zig.Enc.decodeAt bs 808, netShutdown := ← Zig.Enc.decodeAt bs 816, netInterfaceNameResolve := ← Zig.Enc.decodeAt bs 824, netInterfaceName := ← Zig.Enc.decodeAt bs 832, netLookup := ← Zig.Enc.decodeAt bs 840 }

structure Io where
  userdata : Option (Zig.Ptr)
  vtable : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io where
  size := 16
  align := 8
  encode v := Zig.Enc.fields 16 [(0, Zig.Enc.encode v.userdata), (8, Zig.Enc.encode v.vtable)]
  decode bs := do pure { userdata := ← Zig.Enc.decodeAt bs 0, vtable := ← Zig.Enc.decodeAt bs 8 }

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
  -- 89: Io.noNow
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
  /-- `fn (?*anyopaque, []u8) void` -/
  call0 : Zig.Ptr → (Option (Zig.Ptr)) → (Zig.Slice) → Zig.ConcM Tgt (Unit)

/-- The closed program's environment: no function besides the program's. -/
@[reducible] def Ext.closed : Ext where
  call0 _ _ _ := throw .illegal

structure Toy_randomLocals where
  deriving Inhabited

inductive Toy_randomExit where
  | ret
  | br3

def Toy_random (p0 : Option (Zig.Ptr)) (p1 : Zig.Slice) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← pure ((p0).isSome)
    match ← ((do
      if i2 then (do
        pure .br3)
      else (do
        throw .panic)) : Zig.MM Toy_randomLocals Toy_randomExit) with
    | .br3 => (do
      let i8 ← Zig.optPayload p0
      let i9 ← pure (i8)
      let i10 ← pure i9
      let i11 ← pure i9
      let i12 ← Zig.load (BitVec 8) 1 i11
      let i13 ← pure (Zig.mulWrap i12 (5 : BitVec 8))
      let i14 ← pure (Zig.addWrap i13 (1 : BitVec 8))
      Zig.store (α := BitVec 8) 1 i10 i14
      let i16 ← pure i9
      let i17 ← Zig.load (BitVec 8) 1 i16
      let _i18 ← pure p1.len
      Zig.callM (Zig.memset (α := BitVec 8) 1 p1.ptr p1.len (some i17))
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
    let _i6 ← (if i4 == (⟨some 92, 0⟩ : Zig.Ptr) then Zig.callMC (Toy_random i5 p1) else Zig.callC (Zig.extCall (Ext.call0 i4 i5 p1)))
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
    modify (fun s => { s with local1 := { s.local1 with userdata := i4 } })
    modify (fun s => { s with local1 := { s.local1 with vtable := (⟨some 0, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM Toy_ioLocals Toy_ioExit).run' (default : Toy_ioLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Toy_io

structure rollLocals where
  b : Zig.Ptr
  deriving Inhabited

inductive rollExit where
  | ret (v : BitVec 8)

def roll [Ext] (p0 : Io) : Zig.ConcM Tgt (BitVec 8) := do
  let s1 ← Zig.allocStack 1 1
  let e ← ((do
    let i1 ← pure (← get).b
    Zig.storeUndef (Vector (BitVec 8) 1) 1 i1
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