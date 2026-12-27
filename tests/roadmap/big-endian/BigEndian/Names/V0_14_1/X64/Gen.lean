-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.4.19...6.13.4-musl","zig_version":"0.14.1"}}
import ZigLean


namespace BigEndian.Names.V0_14_1.X64

structure Level where
  bits : BitVec 16
  deriving Repr, Inhabited, DecidableEq

def Level.low : Level := ⟨(1 : BitVec 16)⟩
def Level.high : Level := ⟨(4660 : BitVec 16)⟩

def Level.toBits (e : Level) : BitVec 16 := e.bits

def Level.ofInt? (v : Int) : Option Level :=
  if 0 ≤ v ∧ v ≤ 65535 then Option.some ⟨BitVec.ofInt 16 v⟩ else Option.none

def Level.tags : Zig.TagTree Level :=
  (.node (.node .nil 1 .low .nil) 4660 .high .nil)

def Level.isNamed (e : Level) : Bool :=
  (Zig.TagTree.find? Level.tags (Zig.val false e.bits)).isSome

instance : Zig.Packed Level 16 where
  toBits := Level.toBits
  ofBits b := ⟨b⟩

inductive Color where
  | red
  | green
  | blue
  deriving Repr, Inhabited, DecidableEq

def Color.toBits : Color → BitVec 2
  | .red => (0 : BitVec 2)
  | .green => (1 : BitVec 2)
  | .blue => (2 : BitVec 2)

def Color.tags : Zig.TagTree Color :=
  (.node (.node .nil 0 .red .nil) 1 .green (.node .nil 2 .blue .nil))

def Color.ofInt? (v : Int) : Option Color := Zig.TagTree.find? Color.tags v

def Color.isNamed (_ : Color) : Bool := true

instance : Zig.Packed Color 2 where
  toBits := Color.toBits
  ofBits b := (Color.ofInt? (Zig.val false b)).getD default
  valid b := (Color.ofInt? (Zig.val false b)).isSome

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["Empty", "TooLong", "DiskQuota", "FileTooBig", "InputOutput", "NoSpaceLeft", "DeviceBusy", "InvalidArgument", "AccessDenied", "BrokenPipe", "SystemResources", "OperationAborted", "NotOpenForWriting", "LockViolation", "WouldBlock", "ConnectionResetByPeer", "ProcessNotFound", "NoDevice", "Unexpected", "MissingDebugInfo", "UnsupportedOperatingSystem", "InvalidRegister", "UnimplementedArch", "UnimplementedOs", "RegisterContextRequired", "ThreadContextNotSupported", "IncompatibleRegisterSize", "OutOfMemory", "InvalidDebugInfo", "Found", "SharingViolation", "PathAlreadyExists", "FileNotFound", "PipeBusy", "NameTooLong", "InvalidUtf8", "InvalidWtf8", "BadPathName", "NetworkNotFound", "AntivirusInterference", "SymLinkLoop", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "IsDir", "NotDir", "FileLocksNotSupported", "FileBusy", "NotSupported", "FileSystem", "NotLink", "UnrecognizedVolume", "PermissionDenied", "UnknownName", "Unseekable", "MemoryMappingNotSupported", "LockedMemoryLimitExceeded", "MappingAlreadyExists", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfEndian", "UnimplementedDwarfForeignEndian", "Overflow", "EndOfBuffer", "InvalidBuffer", "InvalidAddrSize", "PointerBaseNotSpecified", "NonNativeIndirection", "PointerOverflow", "UnsupportedAddrSize", "UnsupportedDwarfVersion", "UnsupportedDwarfSection", "EndOfFile", "ConnectionTimedOut", "NotOpenForReading", "SocketNotConnected", "Canceled", "Utf8ExpectedContinuation", "Utf8OverlongEncoding", "Utf8EncodesSurrogateHalf", "Utf8CodepointTooLarge", "InvalidExe", "EndOfStream", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "InvalidMatch", "InvalidBlockType", "WrongStoredBlockNlen", "InvalidDynamicBlockHeader", "Timeout", "MissingFDE", "MissingCIE", "AddressOutOfRange", "InvalidOperand", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidCFARule", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "InvalidExpressionValue", "NoExpressionValue", "InvalidCFA", "RegisterSizeMismatch", "InvalidAddress", "InvalidExpressionAddress", "UnimplementedRegisterRule", "PkgConfigCrashed", "PkgConfigFailed", "PkgConfigNotInstalled", "PkgConfigInvalidOutput", "CurrentWorkingDirectoryUnlinked", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "ProcessAlreadyExec", "InvalidProcessGroupId", "InvalidName", "InvalidHandle", "WaitAbandoned", "WaitTimeOut", "Utf8InvalidStartByte", "TruncatedInput", "Utf8CannotEncodeSurrogateHalf", "CodepointTooLarge", "UnsupportedReparsePointType", "UnmappedMemory", "InvalidSyscallParameters"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: the name of Color.red
  (Zig.Enc.encode (#v[114, 101, 100, 0] : Vector (BitVec 8) 4), 1, .constGlobal),
  -- 1: the name of Color.green
  (Zig.Enc.encode (#v[103, 114, 101, 101, 110, 0] : Vector (BitVec 8) 6), 1, .constGlobal),
  -- 2: the name of Color.blue
  (Zig.Enc.encode (#v[98, 108, 117, 101, 0] : Vector (BitVec 8) 5), 1, .constGlobal),
  -- 3: the name of Level.low
  (Zig.Enc.encode (#v[108, 111, 119, 0] : Vector (BitVec 8) 4), 1, .constGlobal),
  -- 4: the name of Level.high
  (Zig.Enc.encode (#v[104, 105, 103, 104, 0] : Vector (BitVec 8) 5), 1, .constGlobal),
  -- 5: the name of error.Empty
  (Zig.Enc.encode (#v[69, 109, 112, 116, 121, 0] : Vector (BitVec 8) 6), 1, .constGlobal),
  -- 6: the name of error.TooLong
  (Zig.Enc.encode (#v[84, 111, 111, 76, 111, 110, 103, 0] : Vector (BitVec 8) 8), 1, .constGlobal),
  -- 7: the name of error.DiskQuota
  (Zig.Enc.encode (#v[68, 105, 115, 107, 81, 117, 111, 116, 97, 0] : Vector (BitVec 8) 10), 1, .constGlobal),
  -- 8: the name of error.FileTooBig
  (Zig.Enc.encode (#v[70, 105, 108, 101, 84, 111, 111, 66, 105, 103, 0] : Vector (BitVec 8) 11), 1, .constGlobal),
  -- 9: the name of error.InputOutput
  (Zig.Enc.encode (#v[73, 110, 112, 117, 116, 79, 117, 116, 112, 117, 116, 0] : Vector (BitVec 8) 12), 1, .constGlobal),
  -- 10: the name of error.NoSpaceLeft
  (Zig.Enc.encode (#v[78, 111, 83, 112, 97, 99, 101, 76, 101, 102, 116, 0] : Vector (BitVec 8) 12), 1, .constGlobal),
  -- 11: the name of error.DeviceBusy
  (Zig.Enc.encode (#v[68, 101, 118, 105, 99, 101, 66, 117, 115, 121, 0] : Vector (BitVec 8) 11), 1, .constGlobal),
  -- 12: the name of error.InvalidArgument
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 65, 114, 103, 117, 109, 101, 110, 116, 0] : Vector (BitVec 8) 16), 1, .constGlobal),
  -- 13: the name of error.AccessDenied
  (Zig.Enc.encode (#v[65, 99, 99, 101, 115, 115, 68, 101, 110, 105, 101, 100, 0] : Vector (BitVec 8) 13), 1, .constGlobal),
  -- 14: the name of error.BrokenPipe
  (Zig.Enc.encode (#v[66, 114, 111, 107, 101, 110, 80, 105, 112, 101, 0] : Vector (BitVec 8) 11), 1, .constGlobal),
  -- 15: the name of error.SystemResources
  (Zig.Enc.encode (#v[83, 121, 115, 116, 101, 109, 82, 101, 115, 111, 117, 114, 99, 101, 115, 0] : Vector (BitVec 8) 16), 1, .constGlobal),
  -- 16: the name of error.OperationAborted
  (Zig.Enc.encode (#v[79, 112, 101, 114, 97, 116, 105, 111, 110, 65, 98, 111, 114, 116, 101, 100, 0] : Vector (BitVec 8) 17), 1, .constGlobal),
  -- 17: the name of error.NotOpenForWriting
  (Zig.Enc.encode (#v[78, 111, 116, 79, 112, 101, 110, 70, 111, 114, 87, 114, 105, 116, 105, 110, 103, 0] : Vector (BitVec 8) 18), 1, .constGlobal),
  -- 18: the name of error.LockViolation
  (Zig.Enc.encode (#v[76, 111, 99, 107, 86, 105, 111, 108, 97, 116, 105, 111, 110, 0] : Vector (BitVec 8) 14), 1, .constGlobal),
  -- 19: the name of error.WouldBlock
  (Zig.Enc.encode (#v[87, 111, 117, 108, 100, 66, 108, 111, 99, 107, 0] : Vector (BitVec 8) 11), 1, .constGlobal),
  -- 20: the name of error.ConnectionResetByPeer
  (Zig.Enc.encode (#v[67, 111, 110, 110, 101, 99, 116, 105, 111, 110, 82, 101, 115, 101, 116, 66, 121, 80, 101, 101, 114, 0] : Vector (BitVec 8) 22), 1, .constGlobal),
  -- 21: the name of error.ProcessNotFound
  (Zig.Enc.encode (#v[80, 114, 111, 99, 101, 115, 115, 78, 111, 116, 70, 111, 117, 110, 100, 0] : Vector (BitVec 8) 16), 1, .constGlobal),
  -- 22: the name of error.NoDevice
  (Zig.Enc.encode (#v[78, 111, 68, 101, 118, 105, 99, 101, 0] : Vector (BitVec 8) 9), 1, .constGlobal),
  -- 23: the name of error.Unexpected
  (Zig.Enc.encode (#v[85, 110, 101, 120, 112, 101, 99, 116, 101, 100, 0] : Vector (BitVec 8) 11), 1, .constGlobal),
  -- 24: the name of error.MissingDebugInfo
  (Zig.Enc.encode (#v[77, 105, 115, 115, 105, 110, 103, 68, 101, 98, 117, 103, 73, 110, 102, 111, 0] : Vector (BitVec 8) 17), 1, .constGlobal),
  -- 25: the name of error.UnsupportedOperatingSystem
  (Zig.Enc.encode (#v[85, 110, 115, 117, 112, 112, 111, 114, 116, 101, 100, 79, 112, 101, 114, 97, 116, 105, 110, 103, 83, 121, 115, 116, 101, 109, 0] : Vector (BitVec 8) 27), 1, .constGlobal),
  -- 26: the name of error.InvalidRegister
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 82, 101, 103, 105, 115, 116, 101, 114, 0] : Vector (BitVec 8) 16), 1, .constGlobal),
  -- 27: the name of error.UnimplementedArch
  (Zig.Enc.encode (#v[85, 110, 105, 109, 112, 108, 101, 109, 101, 110, 116, 101, 100, 65, 114, 99, 104, 0] : Vector (BitVec 8) 18), 1, .constGlobal),
  -- 28: the name of error.UnimplementedOs
  (Zig.Enc.encode (#v[85, 110, 105, 109, 112, 108, 101, 109, 101, 110, 116, 101, 100, 79, 115, 0] : Vector (BitVec 8) 16), 1, .constGlobal),
  -- 29: the name of error.RegisterContextRequired
  (Zig.Enc.encode (#v[82, 101, 103, 105, 115, 116, 101, 114, 67, 111, 110, 116, 101, 120, 116, 82, 101, 113, 117, 105, 114, 101, 100, 0] : Vector (BitVec 8) 24), 1, .constGlobal),
  -- 30: the name of error.ThreadContextNotSupported
  (Zig.Enc.encode (#v[84, 104, 114, 101, 97, 100, 67, 111, 110, 116, 101, 120, 116, 78, 111, 116, 83, 117, 112, 112, 111, 114, 116, 101, 100, 0] : Vector (BitVec 8) 26), 1, .constGlobal),
  -- 31: the name of error.IncompatibleRegisterSize
  (Zig.Enc.encode (#v[73, 110, 99, 111, 109, 112, 97, 116, 105, 98, 108, 101, 82, 101, 103, 105, 115, 116, 101, 114, 83, 105, 122, 101, 0] : Vector (BitVec 8) 25), 1, .constGlobal),
  -- 32: the name of error.OutOfMemory
  (Zig.Enc.encode (#v[79, 117, 116, 79, 102, 77, 101, 109, 111, 114, 121, 0] : Vector (BitVec 8) 12), 1, .constGlobal),
  -- 33: the name of error.InvalidDebugInfo
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 68, 101, 98, 117, 103, 73, 110, 102, 111, 0] : Vector (BitVec 8) 17), 1, .constGlobal),
  -- 34: the name of error.Found
  (Zig.Enc.encode (#v[70, 111, 117, 110, 100, 0] : Vector (BitVec 8) 6), 1, .constGlobal),
  -- 35: the name of error.SharingViolation
  (Zig.Enc.encode (#v[83, 104, 97, 114, 105, 110, 103, 86, 105, 111, 108, 97, 116, 105, 111, 110, 0] : Vector (BitVec 8) 17), 1, .constGlobal),
  -- 36: the name of error.PathAlreadyExists
  (Zig.Enc.encode (#v[80, 97, 116, 104, 65, 108, 114, 101, 97, 100, 121, 69, 120, 105, 115, 116, 115, 0] : Vector (BitVec 8) 18), 1, .constGlobal),
  -- 37: the name of error.FileNotFound
  (Zig.Enc.encode (#v[70, 105, 108, 101, 78, 111, 116, 70, 111, 117, 110, 100, 0] : Vector (BitVec 8) 13), 1, .constGlobal),
  -- 38: the name of error.PipeBusy
  (Zig.Enc.encode (#v[80, 105, 112, 101, 66, 117, 115, 121, 0] : Vector (BitVec 8) 9), 1, .constGlobal),
  -- 39: the name of error.NameTooLong
  (Zig.Enc.encode (#v[78, 97, 109, 101, 84, 111, 111, 76, 111, 110, 103, 0] : Vector (BitVec 8) 12), 1, .constGlobal),
  -- 40: the name of error.InvalidUtf8
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 85, 116, 102, 56, 0] : Vector (BitVec 8) 12), 1, .constGlobal),
  -- 41: the name of error.InvalidWtf8
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 87, 116, 102, 56, 0] : Vector (BitVec 8) 12), 1, .constGlobal),
  -- 42: the name of error.BadPathName
  (Zig.Enc.encode (#v[66, 97, 100, 80, 97, 116, 104, 78, 97, 109, 101, 0] : Vector (BitVec 8) 12), 1, .constGlobal),
  -- 43: the name of error.NetworkNotFound
  (Zig.Enc.encode (#v[78, 101, 116, 119, 111, 114, 107, 78, 111, 116, 70, 111, 117, 110, 100, 0] : Vector (BitVec 8) 16), 1, .constGlobal),
  -- 44: the name of error.AntivirusInterference
  (Zig.Enc.encode (#v[65, 110, 116, 105, 118, 105, 114, 117, 115, 73, 110, 116, 101, 114, 102, 101, 114, 101, 110, 99, 101, 0] : Vector (BitVec 8) 22), 1, .constGlobal),
  -- 45: the name of error.SymLinkLoop
  (Zig.Enc.encode (#v[83, 121, 109, 76, 105, 110, 107, 76, 111, 111, 112, 0] : Vector (BitVec 8) 12), 1, .constGlobal),
  -- 46: the name of error.ProcessFdQuotaExceeded
  (Zig.Enc.encode (#v[80, 114, 111, 99, 101, 115, 115, 70, 100, 81, 117, 111, 116, 97, 69, 120, 99, 101, 101, 100, 101, 100, 0] : Vector (BitVec 8) 23), 1, .constGlobal),
  -- 47: the name of error.SystemFdQuotaExceeded
  (Zig.Enc.encode (#v[83, 121, 115, 116, 101, 109, 70, 100, 81, 117, 111, 116, 97, 69, 120, 99, 101, 101, 100, 101, 100, 0] : Vector (BitVec 8) 22), 1, .constGlobal),
  -- 48: the name of error.IsDir
  (Zig.Enc.encode (#v[73, 115, 68, 105, 114, 0] : Vector (BitVec 8) 6), 1, .constGlobal),
  -- 49: the name of error.NotDir
  (Zig.Enc.encode (#v[78, 111, 116, 68, 105, 114, 0] : Vector (BitVec 8) 7), 1, .constGlobal),
  -- 50: the name of error.FileLocksNotSupported
  (Zig.Enc.encode (#v[70, 105, 108, 101, 76, 111, 99, 107, 115, 78, 111, 116, 83, 117, 112, 112, 111, 114, 116, 101, 100, 0] : Vector (BitVec 8) 22), 1, .constGlobal),
  -- 51: the name of error.FileBusy
  (Zig.Enc.encode (#v[70, 105, 108, 101, 66, 117, 115, 121, 0] : Vector (BitVec 8) 9), 1, .constGlobal),
  -- 52: the name of error.NotSupported
  (Zig.Enc.encode (#v[78, 111, 116, 83, 117, 112, 112, 111, 114, 116, 101, 100, 0] : Vector (BitVec 8) 13), 1, .constGlobal),
  -- 53: the name of error.FileSystem
  (Zig.Enc.encode (#v[70, 105, 108, 101, 83, 121, 115, 116, 101, 109, 0] : Vector (BitVec 8) 11), 1, .constGlobal),
  -- 54: the name of error.NotLink
  (Zig.Enc.encode (#v[78, 111, 116, 76, 105, 110, 107, 0] : Vector (BitVec 8) 8), 1, .constGlobal),
  -- 55: the name of error.UnrecognizedVolume
  (Zig.Enc.encode (#v[85, 110, 114, 101, 99, 111, 103, 110, 105, 122, 101, 100, 86, 111, 108, 117, 109, 101, 0] : Vector (BitVec 8) 19), 1, .constGlobal),
  -- 56: the name of error.PermissionDenied
  (Zig.Enc.encode (#v[80, 101, 114, 109, 105, 115, 115, 105, 111, 110, 68, 101, 110, 105, 101, 100, 0] : Vector (BitVec 8) 17), 1, .constGlobal),
  -- 57: the name of error.UnknownName
  (Zig.Enc.encode (#v[85, 110, 107, 110, 111, 119, 110, 78, 97, 109, 101, 0] : Vector (BitVec 8) 12), 1, .constGlobal),
  -- 58: the name of error.Unseekable
  (Zig.Enc.encode (#v[85, 110, 115, 101, 101, 107, 97, 98, 108, 101, 0] : Vector (BitVec 8) 11), 1, .constGlobal),
  -- 59: the name of error.MemoryMappingNotSupported
  (Zig.Enc.encode (#v[77, 101, 109, 111, 114, 121, 77, 97, 112, 112, 105, 110, 103, 78, 111, 116, 83, 117, 112, 112, 111, 114, 116, 101, 100, 0] : Vector (BitVec 8) 26), 1, .constGlobal),
  -- 60: the name of error.LockedMemoryLimitExceeded
  (Zig.Enc.encode (#v[76, 111, 99, 107, 101, 100, 77, 101, 109, 111, 114, 121, 76, 105, 109, 105, 116, 69, 120, 99, 101, 101, 100, 101, 100, 0] : Vector (BitVec 8) 26), 1, .constGlobal),
  -- 61: the name of error.MappingAlreadyExists
  (Zig.Enc.encode (#v[77, 97, 112, 112, 105, 110, 103, 65, 108, 114, 101, 97, 100, 121, 69, 120, 105, 115, 116, 115, 0] : Vector (BitVec 8) 21), 1, .constGlobal),
  -- 62: the name of error.InvalidElfMagic
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 69, 108, 102, 77, 97, 103, 105, 99, 0] : Vector (BitVec 8) 16), 1, .constGlobal),
  -- 63: the name of error.InvalidElfVersion
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 69, 108, 102, 86, 101, 114, 115, 105, 111, 110, 0] : Vector (BitVec 8) 18), 1, .constGlobal),
  -- 64: the name of error.InvalidElfEndian
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 69, 108, 102, 69, 110, 100, 105, 97, 110, 0] : Vector (BitVec 8) 17), 1, .constGlobal),
  -- 65: the name of error.UnimplementedDwarfForeignEndian
  (Zig.Enc.encode (#v[85, 110, 105, 109, 112, 108, 101, 109, 101, 110, 116, 101, 100, 68, 119, 97, 114, 102, 70, 111, 114, 101, 105, 103, 110, 69, 110, 100, 105, 97, 110, 0] : Vector (BitVec 8) 32), 1, .constGlobal),
  -- 66: the name of error.Overflow
  (Zig.Enc.encode (#v[79, 118, 101, 114, 102, 108, 111, 119, 0] : Vector (BitVec 8) 9), 1, .constGlobal),
  -- 67: the name of error.EndOfBuffer
  (Zig.Enc.encode (#v[69, 110, 100, 79, 102, 66, 117, 102, 102, 101, 114, 0] : Vector (BitVec 8) 12), 1, .constGlobal),
  -- 68: the name of error.InvalidBuffer
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 66, 117, 102, 102, 101, 114, 0] : Vector (BitVec 8) 14), 1, .constGlobal),
  -- 69: the name of error.InvalidAddrSize
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 65, 100, 100, 114, 83, 105, 122, 101, 0] : Vector (BitVec 8) 16), 1, .constGlobal),
  -- 70: the name of error.PointerBaseNotSpecified
  (Zig.Enc.encode (#v[80, 111, 105, 110, 116, 101, 114, 66, 97, 115, 101, 78, 111, 116, 83, 112, 101, 99, 105, 102, 105, 101, 100, 0] : Vector (BitVec 8) 24), 1, .constGlobal),
  -- 71: the name of error.NonNativeIndirection
  (Zig.Enc.encode (#v[78, 111, 110, 78, 97, 116, 105, 118, 101, 73, 110, 100, 105, 114, 101, 99, 116, 105, 111, 110, 0] : Vector (BitVec 8) 21), 1, .constGlobal),
  -- 72: the name of error.PointerOverflow
  (Zig.Enc.encode (#v[80, 111, 105, 110, 116, 101, 114, 79, 118, 101, 114, 102, 108, 111, 119, 0] : Vector (BitVec 8) 16), 1, .constGlobal),
  -- 73: the name of error.UnsupportedAddrSize
  (Zig.Enc.encode (#v[85, 110, 115, 117, 112, 112, 111, 114, 116, 101, 100, 65, 100, 100, 114, 83, 105, 122, 101, 0] : Vector (BitVec 8) 20), 1, .constGlobal),
  -- 74: the name of error.UnsupportedDwarfVersion
  (Zig.Enc.encode (#v[85, 110, 115, 117, 112, 112, 111, 114, 116, 101, 100, 68, 119, 97, 114, 102, 86, 101, 114, 115, 105, 111, 110, 0] : Vector (BitVec 8) 24), 1, .constGlobal),
  -- 75: the name of error.UnsupportedDwarfSection
  (Zig.Enc.encode (#v[85, 110, 115, 117, 112, 112, 111, 114, 116, 101, 100, 68, 119, 97, 114, 102, 83, 101, 99, 116, 105, 111, 110, 0] : Vector (BitVec 8) 24), 1, .constGlobal),
  -- 76: the name of error.EndOfFile
  (Zig.Enc.encode (#v[69, 110, 100, 79, 102, 70, 105, 108, 101, 0] : Vector (BitVec 8) 10), 1, .constGlobal),
  -- 77: the name of error.ConnectionTimedOut
  (Zig.Enc.encode (#v[67, 111, 110, 110, 101, 99, 116, 105, 111, 110, 84, 105, 109, 101, 100, 79, 117, 116, 0] : Vector (BitVec 8) 19), 1, .constGlobal),
  -- 78: the name of error.NotOpenForReading
  (Zig.Enc.encode (#v[78, 111, 116, 79, 112, 101, 110, 70, 111, 114, 82, 101, 97, 100, 105, 110, 103, 0] : Vector (BitVec 8) 18), 1, .constGlobal),
  -- 79: the name of error.SocketNotConnected
  (Zig.Enc.encode (#v[83, 111, 99, 107, 101, 116, 78, 111, 116, 67, 111, 110, 110, 101, 99, 116, 101, 100, 0] : Vector (BitVec 8) 19), 1, .constGlobal),
  -- 80: the name of error.Canceled
  (Zig.Enc.encode (#v[67, 97, 110, 99, 101, 108, 101, 100, 0] : Vector (BitVec 8) 9), 1, .constGlobal),
  -- 81: the name of error.Utf8ExpectedContinuation
  (Zig.Enc.encode (#v[85, 116, 102, 56, 69, 120, 112, 101, 99, 116, 101, 100, 67, 111, 110, 116, 105, 110, 117, 97, 116, 105, 111, 110, 0] : Vector (BitVec 8) 25), 1, .constGlobal),
  -- 82: the name of error.Utf8OverlongEncoding
  (Zig.Enc.encode (#v[85, 116, 102, 56, 79, 118, 101, 114, 108, 111, 110, 103, 69, 110, 99, 111, 100, 105, 110, 103, 0] : Vector (BitVec 8) 21), 1, .constGlobal),
  -- 83: the name of error.Utf8EncodesSurrogateHalf
  (Zig.Enc.encode (#v[85, 116, 102, 56, 69, 110, 99, 111, 100, 101, 115, 83, 117, 114, 114, 111, 103, 97, 116, 101, 72, 97, 108, 102, 0] : Vector (BitVec 8) 25), 1, .constGlobal),
  -- 84: the name of error.Utf8CodepointTooLarge
  (Zig.Enc.encode (#v[85, 116, 102, 56, 67, 111, 100, 101, 112, 111, 105, 110, 116, 84, 111, 111, 76, 97, 114, 103, 101, 0] : Vector (BitVec 8) 22), 1, .constGlobal),
  -- 85: the name of error.InvalidExe
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 69, 120, 101, 0] : Vector (BitVec 8) 11), 1, .constGlobal),
  -- 86: the name of error.EndOfStream
  (Zig.Enc.encode (#v[69, 110, 100, 79, 102, 83, 116, 114, 101, 97, 109, 0] : Vector (BitVec 8) 12), 1, .constGlobal),
  -- 87: the name of error.BadGzipHeader
  (Zig.Enc.encode (#v[66, 97, 100, 71, 122, 105, 112, 72, 101, 97, 100, 101, 114, 0] : Vector (BitVec 8) 14), 1, .constGlobal),
  -- 88: the name of error.BadZlibHeader
  (Zig.Enc.encode (#v[66, 97, 100, 90, 108, 105, 98, 72, 101, 97, 100, 101, 114, 0] : Vector (BitVec 8) 14), 1, .constGlobal),
  -- 89: the name of error.WrongGzipChecksum
  (Zig.Enc.encode (#v[87, 114, 111, 110, 103, 71, 122, 105, 112, 67, 104, 101, 99, 107, 115, 117, 109, 0] : Vector (BitVec 8) 18), 1, .constGlobal),
  -- 90: the name of error.WrongGzipSize
  (Zig.Enc.encode (#v[87, 114, 111, 110, 103, 71, 122, 105, 112, 83, 105, 122, 101, 0] : Vector (BitVec 8) 14), 1, .constGlobal),
  -- 91: the name of error.WrongZlibChecksum
  (Zig.Enc.encode (#v[87, 114, 111, 110, 103, 90, 108, 105, 98, 67, 104, 101, 99, 107, 115, 117, 109, 0] : Vector (BitVec 8) 18), 1, .constGlobal),
  -- 92: the name of error.InvalidCode
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 67, 111, 100, 101, 0] : Vector (BitVec 8) 12), 1, .constGlobal),
  -- 93: the name of error.OversubscribedHuffmanTree
  (Zig.Enc.encode (#v[79, 118, 101, 114, 115, 117, 98, 115, 99, 114, 105, 98, 101, 100, 72, 117, 102, 102, 109, 97, 110, 84, 114, 101, 101, 0] : Vector (BitVec 8) 26), 1, .constGlobal),
  -- 94: the name of error.IncompleteHuffmanTree
  (Zig.Enc.encode (#v[73, 110, 99, 111, 109, 112, 108, 101, 116, 101, 72, 117, 102, 102, 109, 97, 110, 84, 114, 101, 101, 0] : Vector (BitVec 8) 22), 1, .constGlobal),
  -- 95: the name of error.MissingEndOfBlockCode
  (Zig.Enc.encode (#v[77, 105, 115, 115, 105, 110, 103, 69, 110, 100, 79, 102, 66, 108, 111, 99, 107, 67, 111, 100, 101, 0] : Vector (BitVec 8) 22), 1, .constGlobal),
  -- 96: the name of error.InvalidMatch
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 77, 97, 116, 99, 104, 0] : Vector (BitVec 8) 13), 1, .constGlobal),
  -- 97: the name of error.InvalidBlockType
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 66, 108, 111, 99, 107, 84, 121, 112, 101, 0] : Vector (BitVec 8) 17), 1, .constGlobal),
  -- 98: the name of error.WrongStoredBlockNlen
  (Zig.Enc.encode (#v[87, 114, 111, 110, 103, 83, 116, 111, 114, 101, 100, 66, 108, 111, 99, 107, 78, 108, 101, 110, 0] : Vector (BitVec 8) 21), 1, .constGlobal),
  -- 99: the name of error.InvalidDynamicBlockHeader
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 68, 121, 110, 97, 109, 105, 99, 66, 108, 111, 99, 107, 72, 101, 97, 100, 101, 114, 0] : Vector (BitVec 8) 26), 1, .constGlobal),
  -- 100: the name of error.Timeout
  (Zig.Enc.encode (#v[84, 105, 109, 101, 111, 117, 116, 0] : Vector (BitVec 8) 8), 1, .constGlobal),
  -- 101: the name of error.MissingFDE
  (Zig.Enc.encode (#v[77, 105, 115, 115, 105, 110, 103, 70, 68, 69, 0] : Vector (BitVec 8) 11), 1, .constGlobal),
  -- 102: the name of error.MissingCIE
  (Zig.Enc.encode (#v[77, 105, 115, 115, 105, 110, 103, 67, 73, 69, 0] : Vector (BitVec 8) 11), 1, .constGlobal),
  -- 103: the name of error.AddressOutOfRange
  (Zig.Enc.encode (#v[65, 100, 100, 114, 101, 115, 115, 79, 117, 116, 79, 102, 82, 97, 110, 103, 101, 0] : Vector (BitVec 8) 18), 1, .constGlobal),
  -- 104: the name of error.InvalidOperand
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 79, 112, 101, 114, 97, 110, 100, 0] : Vector (BitVec 8) 15), 1, .constGlobal),
  -- 105: the name of error.UnimplementedUserOpcode
  (Zig.Enc.encode (#v[85, 110, 105, 109, 112, 108, 101, 109, 101, 110, 116, 101, 100, 85, 115, 101, 114, 79, 112, 99, 111, 100, 101, 0] : Vector (BitVec 8) 24), 1, .constGlobal),
  -- 106: the name of error.InvalidOpcode
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 79, 112, 99, 111, 100, 101, 0] : Vector (BitVec 8) 14), 1, .constGlobal),
  -- 107: the name of error.InvalidOperation
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 79, 112, 101, 114, 97, 116, 105, 111, 110, 0] : Vector (BitVec 8) 17), 1, .constGlobal),
  -- 108: the name of error.InvalidCFARule
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 67, 70, 65, 82, 117, 108, 101, 0] : Vector (BitVec 8) 15), 1, .constGlobal),
  -- 109: the name of error.UnimplementedExpressionCall
  (Zig.Enc.encode (#v[85, 110, 105, 109, 112, 108, 101, 109, 101, 110, 116, 101, 100, 69, 120, 112, 114, 101, 115, 115, 105, 111, 110, 67, 97, 108, 108, 0] : Vector (BitVec 8) 28), 1, .constGlobal),
  -- 110: the name of error.UnimplementedOpcode
  (Zig.Enc.encode (#v[85, 110, 105, 109, 112, 108, 101, 109, 101, 110, 116, 101, 100, 79, 112, 99, 111, 100, 101, 0] : Vector (BitVec 8) 20), 1, .constGlobal),
  -- 111: the name of error.UnimplementedTypedComparison
  (Zig.Enc.encode (#v[85, 110, 105, 109, 112, 108, 101, 109, 101, 110, 116, 101, 100, 84, 121, 112, 101, 100, 67, 111, 109, 112, 97, 114, 105, 115, 111, 110, 0] : Vector (BitVec 8) 29), 1, .constGlobal),
  -- 112: the name of error.UnimplementedTypeConversion
  (Zig.Enc.encode (#v[85, 110, 105, 109, 112, 108, 101, 109, 101, 110, 116, 101, 100, 84, 121, 112, 101, 67, 111, 110, 118, 101, 114, 115, 105, 111, 110, 0] : Vector (BitVec 8) 28), 1, .constGlobal),
  -- 113: the name of error.UnknownExpressionOpcode
  (Zig.Enc.encode (#v[85, 110, 107, 110, 111, 119, 110, 69, 120, 112, 114, 101, 115, 115, 105, 111, 110, 79, 112, 99, 111, 100, 101, 0] : Vector (BitVec 8) 24), 1, .constGlobal),
  -- 114: the name of error.IncompleteExpressionContext
  (Zig.Enc.encode (#v[73, 110, 99, 111, 109, 112, 108, 101, 116, 101, 69, 120, 112, 114, 101, 115, 115, 105, 111, 110, 67, 111, 110, 116, 101, 120, 116, 0] : Vector (BitVec 8) 28), 1, .constGlobal),
  -- 115: the name of error.InvalidCFAOpcode
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 67, 70, 65, 79, 112, 99, 111, 100, 101, 0] : Vector (BitVec 8) 17), 1, .constGlobal),
  -- 116: the name of error.InvalidExpression
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 69, 120, 112, 114, 101, 115, 115, 105, 111, 110, 0] : Vector (BitVec 8) 18), 1, .constGlobal),
  -- 117: the name of error.InvalidFrameBase
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 70, 114, 97, 109, 101, 66, 97, 115, 101, 0] : Vector (BitVec 8) 17), 1, .constGlobal),
  -- 118: the name of error.InvalidIntegralTypeSize
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 73, 110, 116, 101, 103, 114, 97, 108, 84, 121, 112, 101, 83, 105, 122, 101, 0] : Vector (BitVec 8) 24), 1, .constGlobal),
  -- 119: the name of error.InvalidSubExpression
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 83, 117, 98, 69, 120, 112, 114, 101, 115, 115, 105, 111, 110, 0] : Vector (BitVec 8) 21), 1, .constGlobal),
  -- 120: the name of error.InvalidTypeLength
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 84, 121, 112, 101, 76, 101, 110, 103, 116, 104, 0] : Vector (BitVec 8) 18), 1, .constGlobal),
  -- 121: the name of error.TruncatedIntegralType
  (Zig.Enc.encode (#v[84, 114, 117, 110, 99, 97, 116, 101, 100, 73, 110, 116, 101, 103, 114, 97, 108, 84, 121, 112, 101, 0] : Vector (BitVec 8) 22), 1, .constGlobal),
  -- 122: the name of error.DivisionByZero
  (Zig.Enc.encode (#v[68, 105, 118, 105, 115, 105, 111, 110, 66, 121, 90, 101, 114, 111, 0] : Vector (BitVec 8) 15), 1, .constGlobal),
  -- 123: the name of error.InvalidExpressionValue
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 69, 120, 112, 114, 101, 115, 115, 105, 111, 110, 86, 97, 108, 117, 101, 0] : Vector (BitVec 8) 23), 1, .constGlobal),
  -- 124: the name of error.NoExpressionValue
  (Zig.Enc.encode (#v[78, 111, 69, 120, 112, 114, 101, 115, 115, 105, 111, 110, 86, 97, 108, 117, 101, 0] : Vector (BitVec 8) 18), 1, .constGlobal),
  -- 125: the name of error.InvalidCFA
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 67, 70, 65, 0] : Vector (BitVec 8) 11), 1, .constGlobal),
  -- 126: the name of error.RegisterSizeMismatch
  (Zig.Enc.encode (#v[82, 101, 103, 105, 115, 116, 101, 114, 83, 105, 122, 101, 77, 105, 115, 109, 97, 116, 99, 104, 0] : Vector (BitVec 8) 21), 1, .constGlobal),
  -- 127: the name of error.InvalidAddress
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 65, 100, 100, 114, 101, 115, 115, 0] : Vector (BitVec 8) 15), 1, .constGlobal),
  -- 128: the name of error.InvalidExpressionAddress
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 69, 120, 112, 114, 101, 115, 115, 105, 111, 110, 65, 100, 100, 114, 101, 115, 115, 0] : Vector (BitVec 8) 25), 1, .constGlobal),
  -- 129: the name of error.UnimplementedRegisterRule
  (Zig.Enc.encode (#v[85, 110, 105, 109, 112, 108, 101, 109, 101, 110, 116, 101, 100, 82, 101, 103, 105, 115, 116, 101, 114, 82, 117, 108, 101, 0] : Vector (BitVec 8) 26), 1, .constGlobal),
  -- 130: the name of error.PkgConfigCrashed
  (Zig.Enc.encode (#v[80, 107, 103, 67, 111, 110, 102, 105, 103, 67, 114, 97, 115, 104, 101, 100, 0] : Vector (BitVec 8) 17), 1, .constGlobal),
  -- 131: the name of error.PkgConfigFailed
  (Zig.Enc.encode (#v[80, 107, 103, 67, 111, 110, 102, 105, 103, 70, 97, 105, 108, 101, 100, 0] : Vector (BitVec 8) 16), 1, .constGlobal),
  -- 132: the name of error.PkgConfigNotInstalled
  (Zig.Enc.encode (#v[80, 107, 103, 67, 111, 110, 102, 105, 103, 78, 111, 116, 73, 110, 115, 116, 97, 108, 108, 101, 100, 0] : Vector (BitVec 8) 22), 1, .constGlobal),
  -- 133: the name of error.PkgConfigInvalidOutput
  (Zig.Enc.encode (#v[80, 107, 103, 67, 111, 110, 102, 105, 103, 73, 110, 118, 97, 108, 105, 100, 79, 117, 116, 112, 117, 116, 0] : Vector (BitVec 8) 23), 1, .constGlobal),
  -- 134: the name of error.CurrentWorkingDirectoryUnlinked
  (Zig.Enc.encode (#v[67, 117, 114, 114, 101, 110, 116, 87, 111, 114, 107, 105, 110, 103, 68, 105, 114, 101, 99, 116, 111, 114, 121, 85, 110, 108, 105, 110, 107, 101, 100, 0] : Vector (BitVec 8) 32), 1, .constGlobal),
  -- 135: the name of error.InvalidBatchScriptArg
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 66, 97, 116, 99, 104, 83, 99, 114, 105, 112, 116, 65, 114, 103, 0] : Vector (BitVec 8) 22), 1, .constGlobal),
  -- 136: the name of error.ResourceLimitReached
  (Zig.Enc.encode (#v[82, 101, 115, 111, 117, 114, 99, 101, 76, 105, 109, 105, 116, 82, 101, 97, 99, 104, 101, 100, 0] : Vector (BitVec 8) 21), 1, .constGlobal),
  -- 137: the name of error.InvalidUserId
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 85, 115, 101, 114, 73, 100, 0] : Vector (BitVec 8) 14), 1, .constGlobal),
  -- 138: the name of error.ProcessAlreadyExec
  (Zig.Enc.encode (#v[80, 114, 111, 99, 101, 115, 115, 65, 108, 114, 101, 97, 100, 121, 69, 120, 101, 99, 0] : Vector (BitVec 8) 19), 1, .constGlobal),
  -- 139: the name of error.InvalidProcessGroupId
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 80, 114, 111, 99, 101, 115, 115, 71, 114, 111, 117, 112, 73, 100, 0] : Vector (BitVec 8) 22), 1, .constGlobal),
  -- 140: the name of error.InvalidName
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 78, 97, 109, 101, 0] : Vector (BitVec 8) 12), 1, .constGlobal),
  -- 141: the name of error.InvalidHandle
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 72, 97, 110, 100, 108, 101, 0] : Vector (BitVec 8) 14), 1, .constGlobal),
  -- 142: the name of error.WaitAbandoned
  (Zig.Enc.encode (#v[87, 97, 105, 116, 65, 98, 97, 110, 100, 111, 110, 101, 100, 0] : Vector (BitVec 8) 14), 1, .constGlobal),
  -- 143: the name of error.WaitTimeOut
  (Zig.Enc.encode (#v[87, 97, 105, 116, 84, 105, 109, 101, 79, 117, 116, 0] : Vector (BitVec 8) 12), 1, .constGlobal),
  -- 144: the name of error.Utf8InvalidStartByte
  (Zig.Enc.encode (#v[85, 116, 102, 56, 73, 110, 118, 97, 108, 105, 100, 83, 116, 97, 114, 116, 66, 121, 116, 101, 0] : Vector (BitVec 8) 21), 1, .constGlobal),
  -- 145: the name of error.TruncatedInput
  (Zig.Enc.encode (#v[84, 114, 117, 110, 99, 97, 116, 101, 100, 73, 110, 112, 117, 116, 0] : Vector (BitVec 8) 15), 1, .constGlobal),
  -- 146: the name of error.Utf8CannotEncodeSurrogateHalf
  (Zig.Enc.encode (#v[85, 116, 102, 56, 67, 97, 110, 110, 111, 116, 69, 110, 99, 111, 100, 101, 83, 117, 114, 114, 111, 103, 97, 116, 101, 72, 97, 108, 102, 0] : Vector (BitVec 8) 30), 1, .constGlobal),
  -- 147: the name of error.CodepointTooLarge
  (Zig.Enc.encode (#v[67, 111, 100, 101, 112, 111, 105, 110, 116, 84, 111, 111, 76, 97, 114, 103, 101, 0] : Vector (BitVec 8) 18), 1, .constGlobal),
  -- 148: the name of error.UnsupportedReparsePointType
  (Zig.Enc.encode (#v[85, 110, 115, 117, 112, 112, 111, 114, 116, 101, 100, 82, 101, 112, 97, 114, 115, 101, 80, 111, 105, 110, 116, 84, 121, 112, 101, 0] : Vector (BitVec 8) 28), 1, .constGlobal),
  -- 149: the name of error.UnmappedMemory
  (Zig.Enc.encode (#v[85, 110, 109, 97, 112, 112, 101, 100, 77, 101, 109, 111, 114, 121, 0] : Vector (BitVec 8) 15), 1, .constGlobal),
  -- 150: the name of error.InvalidSyscallParameters
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 83, 121, 115, 99, 97, 108, 108, 80, 97, 114, 97, 109, 101, 116, 101, 114, 115, 0] : Vector (BitVec 8) 25), 1, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

def Color.tagName (e : Color) : Zig.Result Zig.Slice :=
  match e with
  | .red => pure ⟨⟨Option.some 0, 0⟩, 3⟩
  | .green => pure ⟨⟨Option.some 1, 0⟩, 5⟩
  | .blue => pure ⟨⟨Option.some 2, 0⟩, 4⟩

def Level.tagName (e : Level) : Zig.Result Zig.Slice :=
  match Zig.TagTree.find? (α := Zig.Slice) (.node (.node .nil 1 ⟨⟨Option.some 3, 0⟩, 3⟩ .nil) 4660 ⟨⟨Option.some 4, 0⟩, 4⟩ .nil) (Zig.val false e.toBits) with
  | Option.some s => pure s
  | Option.none => throw .illegal

def errorNameOf (e : Zig.ErrName) : Zig.Result Zig.Slice :=
  match errorTable.idxOf? e with
  | some k => pure ⟨⟨some (5 + k), 0⟩, BitVec.ofNat 64 e.utf8ByteSize⟩
  | none => throw .unspecified

structure colorNameLocals where
  deriving Inhabited

inductive colorNameExit where
  | ret (v : Zig.Slice)
  | br2

def colorName (p0 : Color) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let i1 ← pure (Color.isNamed p0)
    match ← ((do
      if i1 then (do
        pure .br2)
      else (do
        throw (.site colorNameLocals 5 .panic))) : Zig.MM colorNameLocals colorNameExit) with
    | .br2 => (do
      let i7 ← Zig.callR (Color.tagName p0)
      pure (.ret i7))
    | e => pure e) : Zig.MM colorNameLocals colorNameExit).run' (default : colorNameLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] colorName

structure faultNameLocals where
  deriving Inhabited

inductive faultNameExit where
  | ret (v : Zig.Slice)

def faultName (p0 : Zig.ErrName) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← Zig.callR (errorNameOf i1)
    pure (.ret i2)) : Zig.MM faultNameLocals faultNameExit).run' (default : faultNameLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] faultName

structure levelNameLocals where
  deriving Inhabited

inductive levelNameExit where
  | ret (v : Zig.Slice)
  | br2

def levelName (p0 : Level) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let i1 ← pure (Level.isNamed p0)
    match ← ((do
      if i1 then (do
        pure .br2)
      else (do
        throw (.site levelNameLocals 5 .panic))) : Zig.MM levelNameLocals levelNameExit) with
    | .br2 => (do
      let i7 ← Zig.callR (Level.tagName p0)
      pure (.ret i7))
    | e => pure e) : Zig.MM levelNameLocals levelNameExit).run' (default : levelNameLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] levelName

structure nameByteLocals where
  deriving Inhabited

inductive nameByteExit where
  | ret (v : BitVec 8)
  | br3
  | br11

def nameByte (p0 : Color) (p1 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let e ← ((do
    let i2 ← pure (Color.isNamed p0)
    match ← ((do
      if i2 then (do
        pure .br3)
      else (do
        throw (.site nameByteLocals 6 .panic))) : Zig.MM nameByteLocals nameByteExit) with
    | .br3 => (do
      let i8 ← Zig.callR (Color.tagName p0)
      let i9 ← pure i8.len
      let i10 ← pure (Zig.le false p1 i9)
      match ← ((do
        if i10 then (do
          pure .br11)
        else (do
          throw (.site nameByteLocals 14 .outOfBounds))) : Zig.MM nameByteLocals nameByteExit) with
      | .br11 => (do
        let i16 ← Zig.callM (Zig.checkSentinelIndex i8.len p1 >>= fun _ => Zig.load (BitVec 8) 1 (i8.ptr.elem 1 p1))
        pure (.ret i16))
      | e => pure e)
    | e => pure e) : Zig.MM nameByteLocals nameByteExit).run' (default : nameByteLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] nameByte

structure storedLenByteLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive storedLenByteExit where
  | ret (v : BitVec 8)
  | br4
  | br15

def storedLenByte (p0 : Color) (p1 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s2 ← Zig.allocStack 16 8
  let e ← ((do
    let i2 ← pure (← get).s
    let i3 ← pure (Color.isNamed p0)
    match ← ((do
      if i3 then (do
        pure .br4)
      else (do
        throw (.site storedLenByteLocals 7 .panic))) : Zig.MM storedLenByteLocals storedLenByteExit) with
    | .br4 => (do
      let i9 ← Zig.callR (Color.tagName p0)
      let i10 ← pure (i9)
      let _i11 ← Zig.store (α := Zig.Slice) 8 i2 i10
      let i12 ← pure (i2)
      let i13 ← Zig.add false (8 : BitVec 64) p1
      let i14 ← pure (Zig.lt false i13 (16 : BitVec 64))
      match ← ((do
        if i14 then (do
          pure .br15)
        else (do
          throw (.site storedLenByteLocals 18 .outOfBounds))) : Zig.MM storedLenByteLocals storedLenByteExit) with
      | .br15 => (do
        let i20 ← Zig.callM (Zig.checkIndex (16 : BitVec 64) i13 >>= fun _ => Zig.load (BitVec 8) 1 (i12.elem 1 i13))
        pure (.ret i20))
      | e => pure e)
    | e => pure e) : Zig.MM storedLenByteLocals storedLenByteExit).run' { (default : storedLenByteLocals) with s := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] storedLenByte

structure storedNullableLenByteLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive storedNullableLenByteExit where
  | ret (v : BitVec 8)
  | br11

def storedNullableLenByte (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s4 ← Zig.allocStack 16 8
  let e ← ((do
    let i3 ← Zig.callM (Zig.ptrFromAddrNullable (p0).toNat)
    let i4 ← pure (← get).s
    let i5 ← pure i3
    let i6 ← pure (⟨i5, p1⟩ : Zig.Slice)
    let _i7 ← (letI : Zig.Enc (Zig.Slice) := Zig.nullableSliceEnc; Zig.store (α := Zig.Slice) 8 i4 i6)
    let i8 ← pure (i4)
    let i9 ← Zig.add false (8 : BitVec 64) p2
    let i10 ← pure (Zig.lt false i9 (16 : BitVec 64))
    match ← ((do
      if i10 then (do
        pure .br11)
      else (do
        throw (.site storedNullableLenByteLocals 14 .outOfBounds))) : Zig.MM storedNullableLenByteLocals storedNullableLenByteExit) with
    | .br11 => (do
      let i16 ← Zig.callM (Zig.checkIndex (16 : BitVec 64) i9 >>= fun _ => Zig.load (BitVec 8) 1 (i8.elem 1 i9))
      pure (.ret i16))
    | e => pure e) : Zig.MM storedNullableLenByteLocals storedNullableLenByteExit).run' { (default : storedNullableLenByteLocals) with s := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] storedNullableLenByte

end BigEndian.Names.V0_14_1.X64