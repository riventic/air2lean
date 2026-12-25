-- air2lean-profile: {"allocator_model":"translated","correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace DiffTest.ListsEnvironment

structure test_allocator_TestAllocator_OracleRule where
  attempt_min : BitVec 64
  attempt_max : BitVec 64
  attempt_mod : BitVec 64
  attempt_rem : BitVec 64
  bytes_min : BitVec 64
  bytes_max : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc test_allocator_TestAllocator_OracleRule :=
  Zig.Enc.record 48 8 (fun (v : test_allocator_TestAllocator_OracleRule) => (v.attempt_min, v.attempt_max, v.attempt_mod, v.attempt_rem, v.bytes_min, v.bytes_max)) (fun t => ({ attempt_min := t.1, attempt_max := t.2.1, attempt_mod := t.2.2.1, attempt_rem := t.2.2.2.1, bytes_min := t.2.2.2.2.1, bytes_max := t.2.2.2.2.2 } : test_allocator_TestAllocator_OracleRule)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.cons 24 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.cons 32 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 40 (inferInstance : Zig.Enc (BitVec 64))))))))

structure debug_SafetyLock_State__enum_1 where
  bits : BitVec 64
  deriving Repr, Inhabited, DecidableEq

def debug_SafetyLock_State__enum_1.unlocked : debug_SafetyLock_State__enum_1 := ⟨(0 : BitVec 64)⟩
def debug_SafetyLock_State__enum_1.exclusive : debug_SafetyLock_State__enum_1 := ⟨(18446744073709551615 : BitVec 64)⟩

def debug_SafetyLock_State__enum_1.toBits (e : debug_SafetyLock_State__enum_1) : BitVec 64 := e.bits

def debug_SafetyLock_State__enum_1.ofInt? (v : Int) : Option debug_SafetyLock_State__enum_1 :=
  if 0 ≤ v ∧ v ≤ 18446744073709551615 then Option.some ⟨BitVec.ofInt 64 v⟩ else Option.none

def debug_SafetyLock_State__enum_1.tags : Zig.TagTree debug_SafetyLock_State__enum_1 :=
  (.node (.node .nil 0 .unlocked .nil) 18446744073709551615 .exclusive .nil)

def debug_SafetyLock_State__enum_1.isNamed (e : debug_SafetyLock_State__enum_1) : Bool :=
  (Zig.TagTree.find? debug_SafetyLock_State__enum_1.tags (Zig.val false e.bits)).isSome

instance : Zig.Packed debug_SafetyLock_State__enum_1 64 where
  toBits := debug_SafetyLock_State__enum_1.toBits
  ofBits b := ⟨b⟩

instance : Zig.Enc debug_SafetyLock_State__enum_1 where
  size := 8
  align := 8
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 64 ← Zig.Enc.decode bs
    pure ⟨b⟩

structure debug_SafetyLock where
  state : debug_SafetyLock_State__enum_1
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc debug_SafetyLock :=
  Zig.Enc.record 8 8 (fun (v : debug_SafetyLock) => (v.state)) (fun t => ({ state := t } : debug_SafetyLock)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (debug_SafetyLock_State__enum_1)))

structure array_list_Aligned___u8_null where
  items : Zig.Slice
  capacity : BitVec 64
  pointer_stability : debug_SafetyLock
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc array_list_Aligned___u8_null :=
  Zig.Enc.record 32 8 (fun (v : array_list_Aligned___u8_null) => (v.items, v.capacity, v.pointer_stability)) (fun t => ({ items := t.1, capacity := t.2.1, pointer_stability := t.2.2 } : array_list_Aligned___u8_null)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Slice)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (debug_SafetyLock)))))

structure test_allocator_TestAllocator where
  fail_at : Option (BitVec 64)
  failures : Zig.Slice
  request_cap : BitVec 64
  oracle : Zig.Slice
  budget : Option (BitVec 64)
  count : BitVec 64
  live : array_list_Aligned___u8_null
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc test_allocator_TestAllocator :=
  Zig.Enc.record 112 8 (fun (v : test_allocator_TestAllocator) => (v.fail_at, v.failures, v.request_cap, v.oracle, v.budget, v.count, v.live)) (fun t => ({ fail_at := t.1, failures := t.2.1, request_cap := t.2.2.1, oracle := t.2.2.2.1, budget := t.2.2.2.2.1, count := t.2.2.2.2.2.1, live := t.2.2.2.2.2.2 } : test_allocator_TestAllocator)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (BitVec 64))) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Zig.Slice)) (Zig.Enc.Parts.cons 32 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.cons 40 (inferInstance : Zig.Enc (Zig.Slice)) (Zig.Enc.Parts.cons 56 (inferInstance : Zig.Enc (Option (BitVec 64))) (Zig.Enc.Parts.cons 72 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 80 (inferInstance : Zig.Enc (array_list_Aligned___u8_null)))))))))

structure os_linux_PROT__struct_1 where
  READ : Bool
  WRITE : Bool
  EXEC : Bool
  SEM : Bool
  __ : BitVec 20
  GROWSDOWN : Bool
  GROWSUP : Bool
  ___ : BitVec 6
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed os_linux_PROT__struct_1 32 where
  toBits v := ((Zig.Packed.toBits v.READ).setWidth 32 <<< 0) ||| ((Zig.Packed.toBits v.WRITE).setWidth 32 <<< 1) ||| ((Zig.Packed.toBits v.EXEC).setWidth 32 <<< 2) ||| ((Zig.Packed.toBits v.SEM).setWidth 32 <<< 3) ||| ((Zig.Packed.toBits v.__).setWidth 32 <<< 4) ||| ((Zig.Packed.toBits v.GROWSDOWN).setWidth 32 <<< 24) ||| ((Zig.Packed.toBits v.GROWSUP).setWidth 32 <<< 25) ||| ((Zig.Packed.toBits v.___).setWidth 32 <<< 26)
  ofBits b := { READ := Zig.Packed.get b 0, WRITE := Zig.Packed.get b 1, EXEC := Zig.Packed.get b 2, SEM := Zig.Packed.get b 3, __ := Zig.Packed.get b 4, GROWSDOWN := Zig.Packed.get b 24, GROWSUP := Zig.Packed.get b 25, ___ := Zig.Packed.get b 26 }

structure os_linux_MREMAP where
  MAYMOVE : Bool
  FIXED : Bool
  DONTUNMAP : Bool
  «_» : BitVec 29
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed os_linux_MREMAP 32 where
  toBits v := ((Zig.Packed.toBits v.MAYMOVE).setWidth 32 <<< 0) ||| ((Zig.Packed.toBits v.FIXED).setWidth 32 <<< 1) ||| ((Zig.Packed.toBits v.DONTUNMAP).setWidth 32 <<< 2) ||| ((Zig.Packed.toBits v.«_»).setWidth 32 <<< 3)
  ofBits b := { MAYMOVE := Zig.Packed.get b 0, FIXED := Zig.Packed.get b 1, DONTUNMAP := Zig.Packed.get b 2, «_» := Zig.Packed.get b 3 }

inductive os_linux_MAP_TYPE where
  | SHARED
  | PRIVATE
  | SHARED_VALIDATE
  | DROPPABLE
  deriving Repr, Inhabited, DecidableEq

def os_linux_MAP_TYPE.toBits : os_linux_MAP_TYPE → BitVec 4
  | .SHARED => (1 : BitVec 4)
  | .PRIVATE => (2 : BitVec 4)
  | .SHARED_VALIDATE => (3 : BitVec 4)
  | .DROPPABLE => (8 : BitVec 4)

def os_linux_MAP_TYPE.tags : Zig.TagTree os_linux_MAP_TYPE :=
  (.node (.node (.node .nil 1 .SHARED .nil) 2 .PRIVATE .nil) 3 .SHARED_VALIDATE (.node .nil 8 .DROPPABLE .nil))

def os_linux_MAP_TYPE.ofInt? (v : Int) : Option os_linux_MAP_TYPE := Zig.TagTree.find? os_linux_MAP_TYPE.tags v

def os_linux_MAP_TYPE.isNamed (_ : os_linux_MAP_TYPE) : Bool := true

instance : Zig.Packed os_linux_MAP_TYPE 4 where
  toBits := os_linux_MAP_TYPE.toBits
  ofBits b := (os_linux_MAP_TYPE.ofInt? (Zig.val false b)).getD default
  valid b := (os_linux_MAP_TYPE.ofInt? (Zig.val false b)).isSome

structure os_linux_MAP__struct_1 where
  TYPE : os_linux_MAP_TYPE
  FIXED : Bool
  ANONYMOUS : Bool
  «32BIT» : Bool
  _7 : BitVec 1
  GROWSDOWN : Bool
  _9 : BitVec 2
  DENYWRITE : Bool
  EXECUTABLE : Bool
  LOCKED : Bool
  NORESERVE : Bool
  POPULATE : Bool
  NONBLOCK : Bool
  STACK : Bool
  HUGETLB : Bool
  SYNC : Bool
  FIXED_NOREPLACE : Bool
  _21 : BitVec 5
  UNINITIALIZED : Bool
  «_» : BitVec 5
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed os_linux_MAP__struct_1 32 where
  toBits v := ((Zig.Packed.toBits v.TYPE).setWidth 32 <<< 0) ||| ((Zig.Packed.toBits v.FIXED).setWidth 32 <<< 4) ||| ((Zig.Packed.toBits v.ANONYMOUS).setWidth 32 <<< 5) ||| ((Zig.Packed.toBits v.«32BIT»).setWidth 32 <<< 6) ||| ((Zig.Packed.toBits v._7).setWidth 32 <<< 7) ||| ((Zig.Packed.toBits v.GROWSDOWN).setWidth 32 <<< 8) ||| ((Zig.Packed.toBits v._9).setWidth 32 <<< 9) ||| ((Zig.Packed.toBits v.DENYWRITE).setWidth 32 <<< 11) ||| ((Zig.Packed.toBits v.EXECUTABLE).setWidth 32 <<< 12) ||| ((Zig.Packed.toBits v.LOCKED).setWidth 32 <<< 13) ||| ((Zig.Packed.toBits v.NORESERVE).setWidth 32 <<< 14) ||| ((Zig.Packed.toBits v.POPULATE).setWidth 32 <<< 15) ||| ((Zig.Packed.toBits v.NONBLOCK).setWidth 32 <<< 16) ||| ((Zig.Packed.toBits v.STACK).setWidth 32 <<< 17) ||| ((Zig.Packed.toBits v.HUGETLB).setWidth 32 <<< 18) ||| ((Zig.Packed.toBits v.SYNC).setWidth 32 <<< 19) ||| ((Zig.Packed.toBits v.FIXED_NOREPLACE).setWidth 32 <<< 20) ||| ((Zig.Packed.toBits v._21).setWidth 32 <<< 21) ||| ((Zig.Packed.toBits v.UNINITIALIZED).setWidth 32 <<< 26) ||| ((Zig.Packed.toBits v.«_»).setWidth 32 <<< 27)
  ofBits b := { TYPE := Zig.Packed.get b 0, FIXED := Zig.Packed.get b 4, ANONYMOUS := Zig.Packed.get b 5, «32BIT» := Zig.Packed.get b 6, _7 := Zig.Packed.get b 7, GROWSDOWN := Zig.Packed.get b 8, _9 := Zig.Packed.get b 9, DENYWRITE := Zig.Packed.get b 11, EXECUTABLE := Zig.Packed.get b 12, LOCKED := Zig.Packed.get b 13, NORESERVE := Zig.Packed.get b 14, POPULATE := Zig.Packed.get b 15, NONBLOCK := Zig.Packed.get b 16, STACK := Zig.Packed.get b 17, HUGETLB := Zig.Packed.get b 18, SYNC := Zig.Packed.get b 19, FIXED_NOREPLACE := Zig.Packed.get b 20, _21 := Zig.Packed.get b 21, UNINITIALIZED := Zig.Packed.get b 26, «_» := Zig.Packed.get b 27 }
  valid b := Zig.Packed.validAt (os_linux_MAP_TYPE) b 0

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

instance : Zig.Enc mem_Allocator :=
  Zig.Enc.record 16 8 (fun (v : mem_Allocator) => (v.ptr, v.vtable)) (fun t => ({ ptr := t.1, vtable := t.2 } : mem_Allocator)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Zig.Ptr))))

structure mem_Alignment where
  bits : BitVec 6
  deriving Repr, Inhabited, DecidableEq

def mem_Alignment.«1» : mem_Alignment := ⟨(0 : BitVec 6)⟩
def mem_Alignment.«2» : mem_Alignment := ⟨(1 : BitVec 6)⟩
def mem_Alignment.«4» : mem_Alignment := ⟨(2 : BitVec 6)⟩
def mem_Alignment.«8» : mem_Alignment := ⟨(3 : BitVec 6)⟩
def mem_Alignment.«16» : mem_Alignment := ⟨(4 : BitVec 6)⟩
def mem_Alignment.«32» : mem_Alignment := ⟨(5 : BitVec 6)⟩
def mem_Alignment.«64» : mem_Alignment := ⟨(6 : BitVec 6)⟩

def mem_Alignment.toBits (e : mem_Alignment) : BitVec 6 := e.bits

def mem_Alignment.ofInt? (v : Int) : Option mem_Alignment :=
  if 0 ≤ v ∧ v ≤ 63 then Option.some ⟨BitVec.ofInt 6 v⟩ else Option.none

def mem_Alignment.tags : Zig.TagTree mem_Alignment :=
  (.node (.node (.node .nil 0 .«1» .nil) 1 .«2» (.node .nil 2 .«4» .nil)) 3 .«8» (.node (.node .nil 4 .«16» .nil) 5 .«32» (.node .nil 6 .«64» .nil)))

def mem_Alignment.isNamed (e : mem_Alignment) : Bool :=
  (Zig.TagTree.find? mem_Alignment.tags (Zig.val false e.bits)).isSome

instance : Zig.Packed mem_Alignment 6 where
  toBits := mem_Alignment.toBits
  ofBits b := ⟨b⟩

instance : Zig.Enc mem_Alignment where
  size := 1
  align := 1
  encode v := (Zig.intEncExt .little false 6).encode v.toBits
  decode bs := do
    let b : BitVec 6 ← (Zig.intEncExt .little false 6).decode bs
    pure ⟨b⟩

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["ConcurrencyUnavailable", "Canceled", "InputOutput", "SystemResources", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "WouldBlock", "AccessDenied", "LockViolation", "Unexpected", "EndOfStream", "DiskQuota", "FileTooBig", "NoSpaceLeft", "DeviceBusy", "PermissionDenied", "BrokenPipe", "NotOpenForWriting", "NoDevice", "FileBusy", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "Unseekable", "Unimplemented", "CorruptedData", "ReadFailed", "NotTerminalDevice", "NonResizable", "LockedMemoryLimitExceeded", "OutOfMemory", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "Unsupported", "WriteFailed", "Overflow", "InvalidDebugInfo", "MissingDebugInfo", "UnsupportedDebugInfo", "StreamTooLong", "NoSymtab", "NoStrtab", "BadSymtab", "TruncatedElfFile", "InvalidCompressedSection", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfClass", "InvalidElfEndian", "MemoryMappingNotSupported", "CrcMismatch", "MappingAlreadyExists", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "InvalidCharacter", "UnsupportedAddrSize", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidOperand", "InvalidRegister", "UnsupportedRegister", "UnsupportedDwarfVersion", "UnsupportedAugmentation", "IncompatibleRegisterSize", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "WindowTooSmall", "Closed", "ParseFailed", "UnresolvedScope", "InvalidEnd", "Incomplete", "NonCanonical", "InvalidDnsPacket", "InvalidHostName", "SectionOversize", "ThreadQuotaExceeded", "SizeTooSmall", "InvalidSyscallParameters"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: heap.PageAllocator.addr_hint
  (Zig.Enc.encode (none : Option (Zig.Ptr)), 8, .global),
  -- 1: heap.PageAllocator.vtable
  (Zig.Enc.encode (({ alloc := (⟨some 2, 0⟩ : Zig.Ptr), resize := (⟨some 3, 0⟩ : Zig.Ptr), remap := (⟨some 4, 0⟩ : Zig.Ptr), free := (⟨some 5, 0⟩ : Zig.Ptr) } : mem_Allocator_VTable) : mem_Allocator_VTable), 8, .constGlobal),
  -- 2: heap.PageAllocator.alloc
  (#[.undef], 1, .constGlobal),
  -- 3: heap.PageAllocator.resize
  (#[.undef], 1, .constGlobal),
  -- 4: heap.PageAllocator.remap
  (#[.undef], 1, .constGlobal),
  -- 5: heap.PageAllocator.free
  (#[.undef], 1, .constGlobal),
  -- 6: test_allocator.TestAllocator.alloc
  (#[.undef], 1, .constGlobal),
  -- 7: test_allocator.TestAllocator.resize
  (#[.undef], 1, .constGlobal),
  -- 8: test_allocator.TestAllocator.remap
  (#[.undef], 1, .constGlobal),
  -- 9: test_allocator.TestAllocator.free
  (#[.undef], 1, .constGlobal),
  -- 10: a constant
  (Zig.Enc.encode ((#v[] : Vector (Zig.Slice) 0) : Vector (Zig.Slice) 0), 8, .constGlobal),
  -- 11: a constant
  (Zig.Enc.encode ((#v[(104 : BitVec 8), (97 : BitVec 8), (114 : BitVec 8), (110 : BitVec 8), (101 : BitVec 8), (115 : BitVec 8), (115 : BitVec 8), (79 : BitVec 8), (117 : BitVec 8), (116 : BitVec 8), (79 : BitVec 8), (102 : BitVec 8), (77 : BitVec 8), (101 : BitVec 8), (109 : BitVec 8), (111 : BitVec 8), (114 : BitVec 8), (121 : BitVec 8), (0 : BitVec 8)] : Vector (BitVec 8) 19) : Vector (BitVec 8) 19), 1, .constGlobal),
  -- 12: a constant
  (Zig.Enc.encode (({ alloc := (⟨some 6, 0⟩ : Zig.Ptr), resize := (⟨some 7, 0⟩ : Zig.Ptr), remap := (⟨some 8, 0⟩ : Zig.Ptr), free := (⟨some 9, 0⟩ : Zig.Ptr) } : mem_Allocator_VTable) : mem_Allocator_VTable), 8, .constGlobal),
  -- 13: a constant
  (Zig.Enc.encode ((#v[(100 : BitVec 8), (111 : BitVec 8), (117 : BitVec 8), (98 : BitVec 8), (108 : BitVec 8), (101 : BitVec 8), (70 : BitVec 8), (114 : BitVec 8), (101 : BitVec 8), (101 : BitVec 8), (0 : BitVec 8)] : Vector (BitVec 8) 11) : Vector (BitVec 8) 11), 1, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. The program reads arbitrary words: query `k` of a run answers `arbitrary[k]` (`Mem.arbitrary`). -/
def mem0 (σ : Zig.Placement) (arbitrary : Array (BitVec 64)) : Zig.Mem := { Zig.Mem.ofGlobals σ globals0 with arbitrary }

/-- The spawn targets of the program. -/
inductive Tgt where

structure array_list_Aligned___u8_null_growCapacityLocals where
  deriving Inhabited

inductive array_list_Aligned___u8_null_growCapacityExit where
  | ret (v : BitVec 64)

def array_list_Aligned___u8_null_growCapacity (p0 : BitVec 64) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.divTrunc false p0 (2 : BitVec 64)
    let i2 ← Zig.add false i1 (8 : BitVec 64)
    let i3 ← pure (Zig.addSat false p0 i2)
    pure (.ret i3)) : Zig.M array_list_Aligned___u8_null_growCapacityLocals array_list_Aligned___u8_null_growCapacityExit).run' (default : array_list_Aligned___u8_null_growCapacityLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] array_list_Aligned___u8_null_growCapacity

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

structure debug_SafetyLock_assertUnlockedLocals where
  deriving Inhabited

inductive debug_SafetyLock_assertUnlockedExit where
  | ret

def debug_SafetyLock_assertUnlocked (p0 : debug_SafetyLock) : Zig.Result (Unit) := do
  let e ← ((do
    let i1 ← pure ((p0).state)
    let i2 ← pure (i1 == debug_SafetyLock_State__enum_1.unlocked)
    let _i3 ← Zig.call (debug_assert i2)
    pure .ret) : Zig.M debug_SafetyLock_assertUnlockedLocals debug_SafetyLock_assertUnlockedExit).run' (default : debug_SafetyLock_assertUnlockedLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] debug_SafetyLock_assertUnlocked

structure array_list_Aligned___u8_null_allocatedSliceLocals where
  local1 : array_list_Aligned___u8_null
  deriving Inhabited

inductive array_list_Aligned___u8_null_allocatedSliceExit where
  | ret (v : Zig.Slice)

def array_list_Aligned___u8_null_allocatedSlice (p0 : array_list_Aligned___u8_null) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i7 ← pure (((← get).local1).capacity)
    let i8 ← pure ((((← get).local1).items).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM array_list_Aligned___u8_null_allocatedSliceLocals array_list_Aligned___u8_null_allocatedSliceExit).run' (default : array_list_Aligned___u8_null_allocatedSliceLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] array_list_Aligned___u8_null_allocatedSlice

structure mem_absorbSentinel__anon_417c3d6dc3f2Locals where
  deriving Inhabited

inductive mem_absorbSentinel__anon_417c3d6dc3f2Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_417c3d6dc3f2 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    pure (.ret p0)) : Zig.MM mem_absorbSentinel__anon_417c3d6dc3f2Locals mem_absorbSentinel__anon_417c3d6dc3f2Exit).run' (default : mem_absorbSentinel__anon_417c3d6dc3f2Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_417c3d6dc3f2

structure math_isPowerOfTwo__anon_38853e1fe316Locals where
  deriving Inhabited

inductive math_isPowerOfTwo__anon_38853e1fe316Exit where
  | ret (v : Bool)

def math_isPowerOfTwo__anon_38853e1fe316 (p0 : BitVec 64) : Zig.Result (Bool) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← pure (Zig.gt false i1 (0 : BitVec 64))
    let _i3 ← Zig.call (debug_assert i2)
    let i4 ← Zig.sub false p0 (1 : BitVec 64)
    let i5 ← pure (p0 &&& i4)
    let i6 ← pure (i5)
    let i7 ← pure (i6 == (0 : BitVec 64))
    pure (.ret i7)) : Zig.M math_isPowerOfTwo__anon_38853e1fe316Locals math_isPowerOfTwo__anon_38853e1fe316Exit).run' (default : math_isPowerOfTwo__anon_38853e1fe316Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_isPowerOfTwo__anon_38853e1fe316

structure mem_Alignment_fromByteUnitsLocals where
  deriving Inhabited

inductive mem_Alignment_fromByteUnitsExit where
  | ret (v : mem_Alignment)

def mem_Alignment_fromByteUnits (p0 : BitVec 64) : Zig.Result (mem_Alignment) := do
  let e ← ((do
    let i1 ← Zig.call (math_isPowerOfTwo__anon_38853e1fe316 p0)
    let _i2 ← Zig.call (debug_assert i1)
    let i3 ← pure (Zig.ctz 7 p0)
    let i4 ← Zig.intCast false false 6 i3
    let i5 ← Zig.enumOf (mem_Alignment.ofInt? (Zig.val false i4))
    pure (.ret i5)) : Zig.M mem_Alignment_fromByteUnitsLocals mem_Alignment_fromByteUnitsExit).run' (default : mem_Alignment_fromByteUnitsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Alignment_fromByteUnits

structure mem_isValidAlignGeneric__anon_32d5b5f10ec2Locals where
  deriving Inhabited

inductive mem_isValidAlignGeneric__anon_32d5b5f10ec2Exit where
  | ret (v : Bool)
  | br3 (v : Bool)

def mem_isValidAlignGeneric__anon_32d5b5f10ec2 (p0 : BitVec 64) : Zig.Result (Bool) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← pure (Zig.gt false i1 (0 : BitVec 64))
    match ← ((do
      if i2 then (do
        let i5 ← Zig.call (math_isPowerOfTwo__anon_38853e1fe316 p0)
        pure (.br3 i5))
      else (do
        pure (.br3 false))) : Zig.M mem_isValidAlignGeneric__anon_32d5b5f10ec2Locals mem_isValidAlignGeneric__anon_32d5b5f10ec2Exit) with
    | .br3 v3 => (do
      pure (.ret v3))
    | e => pure e) : Zig.M mem_isValidAlignGeneric__anon_32d5b5f10ec2Locals mem_isValidAlignGeneric__anon_32d5b5f10ec2Exit).run' (default : mem_isValidAlignGeneric__anon_32d5b5f10ec2Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_isValidAlignGeneric__anon_32d5b5f10ec2

structure mem_alignBackward__anon_f056e98f6fd2Locals where
  deriving Inhabited

inductive mem_alignBackward__anon_f056e98f6fd2Exit where
  | ret (v : BitVec 64)

def mem_alignBackward__anon_f056e98f6fd2 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i2 ← Zig.call (mem_isValidAlignGeneric__anon_32d5b5f10ec2 p1)
    let _i3 ← Zig.call (debug_assert i2)
    let i4 ← Zig.sub false p1 (1 : BitVec 64)
    let i5 ← pure (~~~i4)
    let i6 ← pure (p0 &&& i5)
    pure (.ret i6)) : Zig.M mem_alignBackward__anon_f056e98f6fd2Locals mem_alignBackward__anon_f056e98f6fd2Exit).run' (default : mem_alignBackward__anon_f056e98f6fd2Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_alignBackward__anon_f056e98f6fd2

structure mem_alignForward__anon_589277751031Locals where
  deriving Inhabited

inductive mem_alignForward__anon_589277751031Exit where
  | ret (v : BitVec 64)

def mem_alignForward__anon_589277751031 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i2 ← Zig.call (mem_isValidAlignGeneric__anon_32d5b5f10ec2 p1)
    let _i3 ← Zig.call (debug_assert i2)
    let i4 ← Zig.sub false p1 (1 : BitVec 64)
    let i5 ← Zig.add false p0 i4
    let i6 ← Zig.call (mem_alignBackward__anon_f056e98f6fd2 i5 p1)
    pure (.ret i6)) : Zig.M mem_alignForward__anon_589277751031Locals mem_alignForward__anon_589277751031Exit).run' (default : mem_alignForward__anon_589277751031Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_alignForward__anon_589277751031

structure heap_PageAllocator_unmapLocals where
  local1 : Zig.Slice
  deriving Inhabited

inductive heap_PageAllocator_unmapExit where
  | ret
  | br7
  | br4

def heap_PageAllocator_unmap (p0 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    match ← ((do
      let i6 ← pure (((← get).local1).len)
      match ← ((do
        pure .br7) : Zig.CM Tgt heap_PageAllocator_unmapLocals heap_PageAllocator_unmapExit) with
      | .br7 => (do
        let i9 ← Zig.callRC (mem_alignForward__anon_589277751031 i6 (4096 : BitVec 64))
        let i11 ← pure (((← get).local1).ptr)
        let i12 ← pure i11
        let i13 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
        let i14 ← pure (⟨i12, i13⟩ : Zig.Slice)
        let i15 ← pure (i14)
        let _i16 ← Zig.callSharedC (Zig.Os.munmap Zig.Os.Target.linux i15)
        pure .br4)
      | e => pure e) : Zig.CM Tgt heap_PageAllocator_unmapLocals heap_PageAllocator_unmapExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt heap_PageAllocator_unmapLocals heap_PageAllocator_unmapExit).run' (default : heap_PageAllocator_unmapLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] heap_PageAllocator_unmap

structure heap_PageAllocator_freeLocals where
  deriving Inhabited

inductive heap_PageAllocator_freeExit where
  | ret
  | br11

def heap_PageAllocator_free (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i4 ← pure p1.ptr
    let i5 ← pure p1.len
    let i6 ← pure (i5 == (0 : BitVec 64))
    let i7 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i4)))
    let i8 ← pure (i7 &&& (4095 : BitVec 64))
    let i9 ← pure (i8 == (0 : BitVec 64))
    let i10 ← pure (i6 || i9)
    match ← ((do
      if i10 then (do
        pure .br11)
      else (do
        throw (.site heap_PageAllocator_freeLocals 14 .panic))) : Zig.CM Tgt heap_PageAllocator_freeLocals heap_PageAllocator_freeExit) with
    | .br11 => (do
      let i16 ← Zig.callMC (Zig.checkAlign 4096 p1.ptr >>= fun _ => pure p1)
      let _i17 ← Zig.callC (heap_PageAllocator_unmap i16)
      pure .ret)
    | e => pure e) : Zig.CM Tgt heap_PageAllocator_freeLocals heap_PageAllocator_freeExit).run' (default : heap_PageAllocator_freeLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] heap_PageAllocator_free

structure array_list_Aligned___u8_null_swapRemoveLocals where
  deriving Inhabited

inductive array_list_Aligned___u8_null_swapRemoveExit where
  | ret (v : Zig.Slice)
  | br9
  | br19
  | br33
  | br48

def array_list_Aligned___u8_null_swapRemove (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let i2 ← Zig.callM (Zig.ptrProject p0 (·.add 24))
    let i3 ← Zig.load (debug_SafetyLock) 8 i2
    let _i4 ← Zig.callR (debug_SafetyLock_assertUnlocked i3)
    let i5 ← pure p0
    let i6 ← Zig.load (Zig.Slice) 8 i5
    let i7 ← pure i6.len
    let i8 ← pure (Zig.lt false p1 i7)
    match ← ((do
      if i8 then (do
        pure .br9)
      else (do
        throw (.site array_list_Aligned___u8_null_swapRemoveLocals 12 .outOfBounds))) : Zig.MM array_list_Aligned___u8_null_swapRemoveLocals array_list_Aligned___u8_null_swapRemoveExit) with
    | .br9 => (do
      let i14 ← Zig.callM (Zig.checkIndex i6.len p1 >>= fun _ => Zig.load (Zig.Slice) 8 (i6.ptr.elem 16 p1))
      let i15 ← pure p0
      let i16 ← Zig.load (Zig.Slice) 8 i15
      let i17 ← pure i16.len
      let i18 ← pure (Zig.lt false p1 i17)
      match ← ((do
        if i18 then (do
          pure .br19)
        else (do
          throw (.site array_list_Aligned___u8_null_swapRemoveLocals 22 .outOfBounds))) : Zig.MM array_list_Aligned___u8_null_swapRemoveLocals array_list_Aligned___u8_null_swapRemoveExit) with
      | .br19 => (do
        let i24 ← Zig.callM (Zig.checkIndex i16.len p1) >>= fun _ => Zig.callM (Zig.ptrProject i16.ptr (·.elem 16 p1))
        let i25 ← pure p0
        let i26 ← pure p0
        let i27 ← Zig.callM (Zig.ptrProject i26 (·.add 8))
        let i28 ← Zig.load (BitVec 64) 8 i27
        let i29 ← Zig.sub false i28 (1 : BitVec 64)
        let i30 ← Zig.load (Zig.Slice) 8 i25
        let i31 ← pure i30.len
        let i32 ← pure (Zig.lt false i29 i31)
        match ← ((do
          if i32 then (do
            pure .br33)
          else (do
            throw (.site array_list_Aligned___u8_null_swapRemoveLocals 36 .outOfBounds))) : Zig.MM array_list_Aligned___u8_null_swapRemoveLocals array_list_Aligned___u8_null_swapRemoveExit) with
        | .br33 => (do
          let i38 ← Zig.callM (Zig.checkIndex i30.len i29 >>= fun _ => Zig.load (Zig.Slice) 8 (i30.ptr.elem 16 i29))
          let _i39 ← Zig.store (α := Zig.Slice) 8 i24 i38
          let i40 ← pure p0
          let i41 ← pure p0
          let i42 ← Zig.callM (Zig.ptrProject i41 (·.add 8))
          let i43 ← Zig.load (BitVec 64) 8 i42
          let i44 ← Zig.sub false i43 (1 : BitVec 64)
          let i45 ← Zig.load (Zig.Slice) 8 i40
          let i46 ← pure i45.len
          let i47 ← pure (Zig.lt false i44 i46)
          match ← ((do
            if i47 then (do
              pure .br48)
            else (do
              throw (.site array_list_Aligned___u8_null_swapRemoveLocals 51 .outOfBounds))) : Zig.MM array_list_Aligned___u8_null_swapRemoveLocals array_list_Aligned___u8_null_swapRemoveExit) with
          | .br48 => (do
            let i53 ← Zig.callM (Zig.checkIndex i45.len i44) >>= fun _ => Zig.callM (Zig.ptrProject i45.ptr (·.elem 16 i44))
            let _i54 ← Zig.storeUndef (Zig.Slice) 8 i53
            let i55 ← pure p0
            let i56 ← Zig.callM (Zig.ptrProject i55 (·.add 8))
            let i57 ← Zig.load (BitVec 64) 8 i56
            let i58 ← Zig.sub false i57 (1 : BitVec 64)
            let _i59 ← Zig.store (α := BitVec 64) 8 i56 i58
            pure (.ret i14))
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM array_list_Aligned___u8_null_swapRemoveLocals array_list_Aligned___u8_null_swapRemoveExit).run' (default : array_list_Aligned___u8_null_swapRemoveLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] array_list_Aligned___u8_null_swapRemove

structure test_allocator_TestAllocator_freeLocals where
  local4 : Zig.Slice
  local16 : BitVec 64
  local31 : Zig.Slice
  deriving Inhabited

inductive test_allocator_TestAllocator_freeExit where
  | ret
  | br10
  | br40 (v : Bool)
  | br54
  | br34
  | br25
  | br22
  | rep23

def test_allocator_TestAllocator_free.again23 : test_allocator_TestAllocator_freeExit → Bool
  | .rep23 => true
  | _ => false

mutual

def test_allocator_TestAllocator_free (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.ConcM Tgt (Unit) := do
  Zig.ConcM.liftMem Zig.tick
  let e ← ((do
    let _i5 ← modify (fun s => { s with local4 := p1 })
    let i7 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i8 ← pure (i7 &&& (7 : BitVec 64))
    let i9 ← pure (i8 == (0 : BitVec 64))
    match ← ((do
      if i9 then (do
        pure .br10)
      else (do
        throw (.site test_allocator_TestAllocator_freeLocals 13 .panic))) : Zig.CM Tgt test_allocator_TestAllocator_freeLocals test_allocator_TestAllocator_freeExit) with
    | .br10 => (do
      let i15 ← Zig.callMC (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      let _i17 ← modify (fun s => { s with local16 := (0 : BitVec 64) })
      let i18 ← Zig.callMC (Zig.ptrProject i15 (·.add 80))
      let i19 ← pure i18
      let i20 ← Zig.load (Zig.Slice) 8 i19
      let i21 ← pure i20.len
      match ← ((do
        Zig.loop (test_allocator_TestAllocator_free.loop23 p1 p2 p3 i15 i20 i21) test_allocator_TestAllocator_free.again23) : Zig.CM Tgt test_allocator_TestAllocator_freeLocals test_allocator_TestAllocator_freeExit) with
      | .br22 => (do
        throw (.site test_allocator_TestAllocator_freeLocals 64 .panic))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt test_allocator_TestAllocator_freeLocals test_allocator_TestAllocator_freeExit).run' (default : test_allocator_TestAllocator_freeLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic
partial_fixpoint

def test_allocator_TestAllocator_free.loop23 (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) (i15 : Zig.Ptr) (i20 : Zig.Slice) (i21 : BitVec 64) : Zig.CM Tgt test_allocator_TestAllocator_freeLocals test_allocator_TestAllocator_freeExit := do
  Zig.callMC Zig.tick
  let i24 ← pure ((← get).local16)
  match ← ((do
    let i26 ← pure (i24)
    let i27 ← pure (i21)
    let i28 ← pure (Zig.lt false i26 i27)
    if i28 then (do
      let i30 ← Zig.callMC (Zig.checkIndex i20.len i24 >>= fun _ => Zig.load (Zig.Slice) 8 (i20.ptr.elem 16 i24))
      let _i32 ← modify (fun s => { s with local31 := i30 })
      match ← ((do
        let i36 ← pure (((← get).local31).ptr)
        let i38 ← pure (((← get).local4).ptr)
        let i39 ← Zig.callMC (Zig.ptrEqAddr i36 i38)
        match ← ((do
          if i39 then (do
            let i43 ← pure (((← get).local31).len)
            let i45 ← pure (((← get).local4).len)
            let i46 ← pure (i43)
            let i47 ← pure (i45)
            let i48 ← pure (i46 == i47)
            pure (.br40 i48))
          else (do
            pure (.br40 false))) : Zig.CM Tgt test_allocator_TestAllocator_freeLocals test_allocator_TestAllocator_freeExit) with
        | .br40 v40 => (do
          if v40 then (do
            let i52 ← Zig.callMC (Zig.ptrProject i15 (·.add 80))
            let _i53 ← Zig.callMC (array_list_Aligned___u8_null_swapRemove i52 i24)
            match ← ((do
              let _i55 ← (if (⟨some 5, 0⟩ : Zig.Ptr) == (⟨some 5, 0⟩ : Zig.Ptr) then (do Zig.callC (heap_PageAllocator_free (← Zig.callMC Zig.undefPtr) p1 p2 p3)) else if (⟨some 5, 0⟩ : Zig.Ptr) == (⟨some 9, 0⟩ : Zig.Ptr) then (do Zig.callC (test_allocator_TestAllocator_free (← Zig.callMC Zig.undefPtr) p1 p2 p3)) else throw .illegal)
              pure .br54) : Zig.CM Tgt test_allocator_TestAllocator_freeLocals test_allocator_TestAllocator_freeExit) with
            | .br54 => (do
              pure .ret)
            | e => pure e)
          else (do
            pure .br34))
        | e => pure e) : Zig.CM Tgt test_allocator_TestAllocator_freeLocals test_allocator_TestAllocator_freeExit) with
      | .br34 => (do
        pure .br25)
      | e => pure e)
    else (do
      pure .br22)) : Zig.CM Tgt test_allocator_TestAllocator_freeLocals test_allocator_TestAllocator_freeExit) with
  | .br25 => (do
    let i61 ← Zig.add false i24 (1 : BitVec 64) (safe := false)
    let _i62 ← modify (fun s => { s with local16 := i61 })
    pure .rep23)
  | e => pure e
partial_fixpoint

end

attribute [zig_run] test_allocator_TestAllocator_free.eq_def test_allocator_TestAllocator_free.loop23.eq_def

structure mem_Allocator_free__anon_bdf55bf76821Locals where
  deriving Inhabited

inductive mem_Allocator_free__anon_bdf55bf76821Exit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_bdf55bf76821 (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_417c3d6dc3f2 p1)
    let i3 ← pure i2.ptr
    let i4 ← pure i2.len
    let i5 ← Zig.mul false i4 (16 : BitVec 64) (safe := false)
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, i5⟩ : Zig.Slice)
    match ← ((do
      let i9 ← pure i7.len
      let i10 ← pure (i9)
      let i11 ← pure (i10 == (0 : BitVec 64))
      if i11 then (do
        pure .ret)
      else (do
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_bdf55bf76821Locals mem_Allocator_free__anon_bdf55bf76821Exit) with
    | .br8 => (do
      let _i15 ← pure i7.len
      let _i16 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i7.ptr i7.len none)
      let i17 ← Zig.callRC (mem_Alignment_fromByteUnits (8 : BitVec 64))
      let i18 ← Zig.callMC Zig.returnAddress
      match ← ((do
        let i20 ← pure ((p0).vtable)
        let i21 ← Zig.callMC (Zig.ptrProject i20 (·.add 24))
        let i22 ← Zig.load (Zig.Ptr) 8 i21
        let i23 ← pure ((p0).ptr)
        let _i24 ← (if i22 == (⟨some 5, 0⟩ : Zig.Ptr) then Zig.callC (heap_PageAllocator_free i23 i7 i17 i18) else if i22 == (⟨some 9, 0⟩ : Zig.Ptr) then Zig.callC (test_allocator_TestAllocator_free i23 i7 i17 i18) else throw .illegal)
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_bdf55bf76821Locals mem_Allocator_free__anon_bdf55bf76821Exit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_bdf55bf76821Locals mem_Allocator_free__anon_bdf55bf76821Exit).run' (default : mem_Allocator_free__anon_bdf55bf76821Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_bdf55bf76821

structure math_mul__anon_44faaf286c79Locals where
  deriving Inhabited

inductive math_mul__anon_44faaf286c79Exit where
  | ret (v : Except Zig.ErrName (BitVec 64))
  | br3

def math_mul__anon_44faaf286c79 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.Result (Except Zig.ErrName (BitVec 64)) := do
  let e ← ((do
    let i2 ← pure (Zig.mulWithOverflow false p0 p1)
    match ← ((do
      let i4 ← pure ((i2).2)
      let i5 ← pure (i4 != (0 : BitVec 1))
      if i5 then (do
        pure (.ret (.error "Overflow" : Except Zig.ErrName (BitVec 64))))
      else (do
        pure .br3)) : Zig.M math_mul__anon_44faaf286c79Locals math_mul__anon_44faaf286c79Exit) with
    | .br3 => (do
      let i9 ← pure ((i2).1)
      let i10 ← pure ((.ok i9) : Except Zig.ErrName (BitVec 64))
      pure (.ret i10))
    | e => pure e) : Zig.M math_mul__anon_44faaf286c79Locals math_mul__anon_44faaf286c79Exit).run' (default : math_mul__anon_44faaf286c79Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] math_mul__anon_44faaf286c79

structure mem_Alignment_toByteUnitsLocals where
  deriving Inhabited

inductive mem_Alignment_toByteUnitsExit where
  | ret (v : BitVec 64)

def mem_Alignment_toByteUnits (p0 : mem_Alignment) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i1 ← pure (mem_Alignment.toBits p0)
    let i2 ← pure (Zig.shl (1 : BitVec 64) i1)
    pure (.ret i2)) : Zig.M mem_Alignment_toByteUnitsLocals mem_Alignment_toByteUnitsExit).run' (default : mem_Alignment_toByteUnitsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Alignment_toByteUnits

structure heap_PageAllocator_reallocLocals where
  local17 : Zig.Slice
  local57 : Zig.Slice
  deriving Inhabited

inductive heap_PageAllocator_reallocExit where
  | ret (v : Option (Zig.Ptr))
  | br11
  | br20
  | br22
  | br33
  | br45 (v : Zig.Slice)
  | br43
  | br84
  | br65

def heap_PageAllocator_realloc (p0 : Zig.Slice) (p1 : mem_Alignment) (p2 : BitVec 64) (p3 : Bool) : Zig.ConcM Tgt (Option (Zig.Ptr)) := do
  let e ← ((do
    let i4 ← pure p0.ptr
    let i5 ← pure p0.len
    let i6 ← pure (i5 == (0 : BitVec 64))
    let i7 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i4)))
    let i8 ← pure (i7 &&& (4095 : BitVec 64))
    let i9 ← pure (i8 == (0 : BitVec 64))
    let i10 ← pure (i6 || i9)
    match ← ((do
      if i10 then (do
        pure .br11)
      else (do
        throw (.site heap_PageAllocator_reallocLocals 14 .panic))) : Zig.CM Tgt heap_PageAllocator_reallocLocals heap_PageAllocator_reallocExit) with
    | .br11 => (do
      let i16 ← Zig.callMC (Zig.checkAlign 4096 p0.ptr >>= fun _ => pure p0)
      let _i18 ← modify (fun s => { s with local17 := i16 })
      match ← ((do
        pure .br20) : Zig.CM Tgt heap_PageAllocator_reallocLocals heap_PageAllocator_reallocExit) with
      | .br20 => (do
        match ← ((do
          let i23 ← Zig.callRC (mem_Alignment_toByteUnits p1)
          let i24 ← pure (i23)
          let i25 ← pure (Zig.gt false i24 (4096 : BitVec 64))
          if i25 then (do
            pure (.ret none))
          else (do
            pure .br22)) : Zig.CM Tgt heap_PageAllocator_reallocLocals heap_PageAllocator_reallocExit) with
        | .br22 => (do
          let i29 ← Zig.callRC (mem_alignForward__anon_589277751031 p2 (4096 : BitVec 64))
          let i31 ← pure (((← get).local17).len)
          let i32 ← Zig.callRC (mem_alignForward__anon_589277751031 i31 (4096 : BitVec 64))
          match ← ((do
            let i34 ← pure (i29)
            let i35 ← pure (i32)
            let i36 ← pure (i34 == i35)
            if i36 then (do
              let i39 ← pure (((← get).local17).ptr)
              let i40 ← pure (some i39)
              pure (.ret i40))
            else (do
              pure .br33)) : Zig.CM Tgt heap_PageAllocator_reallocLocals heap_PageAllocator_reallocExit) with
          | .br33 => (do
            match ← ((do
              if p3 then (do
                match ← ((do
                  let i47 ← pure (((← get).local17).ptr)
                  let i48 ← pure (some i47)
                  let i49 ← pure { MAYMOVE := p3, FIXED := false, DONTUNMAP := false, «_» := (0 : BitVec 29) : os_linux_MREMAP }
                  let i50 ← Zig.callSharedC (Zig.Os.mremap Zig.Os.Target.linux i48 i32 i29 (Zig.Packed.toBits i49) none)
                  let i51 ← pure (Zig.isNonErr i50)
                  if i51 then (do
                    let i53 ← Zig.callRC (Zig.unwrapPayload i50)
                    pure (.br45 i53))
                  else (do
                    let _i55 ← Zig.callRC (Zig.unwrapErr i50)
                    pure (.ret none))) : Zig.CM Tgt heap_PageAllocator_reallocLocals heap_PageAllocator_reallocExit) with
                | .br45 v45 => (do
                  let _i58 ← modify (fun s => { s with local57 := v45 })
                  let i61 ← pure (((← get).local57).ptr)
                  let i62 ← pure (some i61)
                  pure (.ret i62))
                | e => pure e)
              else (do
                pure .br43)) : Zig.CM Tgt heap_PageAllocator_reallocLocals heap_PageAllocator_reallocExit) with
            | .br43 => (do
              match ← ((do
                let i66 ← pure (i29)
                let i67 ← pure (i32)
                let i68 ← pure (Zig.lt false i66 i67)
                if i68 then (do
                  let i71 ← pure (((← get).local17).ptr)
                  let i72 ← Zig.callMC (Zig.ptrProject i71 (·.elem 1 i29))
                  let i73 ← Zig.sub false i32 i29
                  let i74 ← pure i72
                  let i75 ← Zig.sub false i73 (0 : BitVec 64) (safe := false)
                  let i76 ← pure (⟨i74, i75⟩ : Zig.Slice)
                  let i77 ← pure i76.ptr
                  let i78 ← pure i76.len
                  let i79 ← pure (i78 == (0 : BitVec 64))
                  let i80 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i77)))
                  let i81 ← pure (i80 &&& (4095 : BitVec 64))
                  let i82 ← pure (i81 == (0 : BitVec 64))
                  let i83 ← pure (i79 || i82)
                  match ← ((do
                    if i83 then (do
                      pure .br84)
                    else (do
                      throw (.site heap_PageAllocator_reallocLocals 87 .panic))) : Zig.CM Tgt heap_PageAllocator_reallocLocals heap_PageAllocator_reallocExit) with
                  | .br84 => (do
                    let i89 ← Zig.callMC (Zig.checkAlign 4096 i76.ptr >>= fun _ => pure i76)
                    let _i90 ← Zig.callSharedC (Zig.Os.munmap Zig.Os.Target.linux i89)
                    let i92 ← pure (((← get).local17).ptr)
                    let i93 ← pure (some i92)
                    pure (.ret i93))
                  | e => pure e)
                else (do
                  pure .br65)) : Zig.CM Tgt heap_PageAllocator_reallocLocals heap_PageAllocator_reallocExit) with
              | .br65 => (do
                pure (.ret none))
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt heap_PageAllocator_reallocLocals heap_PageAllocator_reallocExit).run' (default : heap_PageAllocator_reallocLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] heap_PageAllocator_realloc

structure heap_PageAllocator_remapLocals where
  deriving Inhabited

inductive heap_PageAllocator_remapExit where
  | ret (v : Option (Zig.Ptr))

def heap_PageAllocator_remap (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) (p4 : BitVec 64) : Zig.ConcM Tgt (Option (Zig.Ptr)) := do
  let e ← ((do
    let i5 ← Zig.callC (heap_PageAllocator_realloc p1 p2 p3 true)
    pure (.ret i5)) : Zig.CM Tgt heap_PageAllocator_remapLocals heap_PageAllocator_remapExit).run' (default : heap_PageAllocator_remapLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] heap_PageAllocator_remap

structure test_allocator_TestAllocator_remapLocals where
  deriving Inhabited

inductive test_allocator_TestAllocator_remapExit where
  | ret (v : Option (Zig.Ptr))

def test_allocator_TestAllocator_remap (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) (p4 : BitVec 64) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    pure (.ret none)) : Zig.MM test_allocator_TestAllocator_remapLocals test_allocator_TestAllocator_remapExit).run' (default : test_allocator_TestAllocator_remapLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] test_allocator_TestAllocator_remap

structure mem_Allocator_remap__anon_7981c78b2520Locals where
  deriving Inhabited

inductive mem_Allocator_remap__anon_7981c78b2520Exit where
  | ret (v : Option (Zig.Slice))
  | br3
  | br16
  | br29 (v : BitVec 64)
  | br40 (v : Option (Zig.Ptr))
  | br37 (v : Zig.Ptr)
  | br62
  | br69

def mem_Allocator_remap__anon_7981c78b2520 (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Option (Zig.Slice)) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p2)
      let i5 ← pure (i4 == (0 : BitVec 64))
      if i5 then (do
        let _i7 ← Zig.callC (mem_Allocator_free__anon_bdf55bf76821 p0 p1)
        let i8 ← pure p1.ptr
        let i9 ← pure i8
        let i10 ← pure (i9)
        let _i11 ← pure p1.len
        let i12 ← pure (⟨i10, (0 : BitVec 64)⟩ : Zig.Slice)
        let i13 ← pure (some i12)
        pure (.ret i13))
      else (do
        pure .br3)) : Zig.CM Tgt mem_Allocator_remap__anon_7981c78b2520Locals mem_Allocator_remap__anon_7981c78b2520Exit) with
    | .br3 => (do
      match ← ((do
        let i17 ← pure p1.len
        let i18 ← pure (i17)
        let i19 ← pure (i18 == (0 : BitVec 64))
        if i19 then (do
          pure (.ret none))
        else (do
          pure .br16)) : Zig.CM Tgt mem_Allocator_remap__anon_7981c78b2520Locals mem_Allocator_remap__anon_7981c78b2520Exit) with
      | .br16 => (do
        let i23 ← Zig.callMC (mem_absorbSentinel__anon_417c3d6dc3f2 p1)
        let i24 ← pure i23.ptr
        let i25 ← pure i23.len
        let i26 ← Zig.mul false i25 (16 : BitVec 64) (safe := false)
        let i27 ← pure (i24)
        let i28 ← pure (⟨i27, i26⟩ : Zig.Slice)
        match ← ((do
          let i30 ← Zig.callRC (math_mul__anon_44faaf286c79 (16 : BitVec 64) p2)
          let i31 ← pure (Zig.isNonErr i30)
          if i31 then (do
            let i33 ← Zig.callRC (Zig.unwrapPayload i30)
            pure (.br29 i33))
          else (do
            let _i35 ← Zig.callRC (Zig.unwrapErr i30)
            pure (.ret none))) : Zig.CM Tgt mem_Allocator_remap__anon_7981c78b2520Locals mem_Allocator_remap__anon_7981c78b2520Exit) with
        | .br29 v29 => (do
          match ← ((do
            let i38 ← Zig.callRC (mem_Alignment_fromByteUnits (8 : BitVec 64))
            let i39 ← Zig.callMC Zig.returnAddress
            match ← ((do
              let i41 ← pure ((p0).vtable)
              let i42 ← Zig.callMC (Zig.ptrProject i41 (·.add 16))
              let i43 ← Zig.load (Zig.Ptr) 8 i42
              let i44 ← pure ((p0).ptr)
              let i45 ← (if i43 == (⟨some 4, 0⟩ : Zig.Ptr) then Zig.callC (heap_PageAllocator_remap i44 i28 i38 v29 i39) else if i43 == (⟨some 8, 0⟩ : Zig.Ptr) then Zig.callMC (test_allocator_TestAllocator_remap i44 i28 i38 v29 i39) else throw .illegal)
              pure (.br40 i45)) : Zig.CM Tgt mem_Allocator_remap__anon_7981c78b2520Locals mem_Allocator_remap__anon_7981c78b2520Exit) with
            | .br40 v40 => (do
              let i47 ← Zig.callRC (Zig.optPtrIsSome v40)
              if i47 then (do
                let i49 ← Zig.optPayload v40
                pure (.br37 i49))
              else (do
                pure (.ret none)))
            | e => pure e) : Zig.CM Tgt mem_Allocator_remap__anon_7981c78b2520Locals mem_Allocator_remap__anon_7981c78b2520Exit) with
          | .br37 v37 => (do
            let i52 ← pure v37
            let i53 ← Zig.sub false v29 (0 : BitVec 64) (safe := false)
            let i54 ← pure (⟨i52, i53⟩ : Zig.Slice)
            let i55 ← pure i54.ptr
            let i56 ← pure i54.len
            let i57 ← pure (i56 == (0 : BitVec 64))
            let i58 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i55)))
            let i59 ← pure (i58 &&& (7 : BitVec 64))
            let i60 ← pure (i59 == (0 : BitVec 64))
            let i61 ← pure (i57 || i60)
            match ← ((do
              if i61 then (do
                pure .br62)
              else (do
                throw (.site mem_Allocator_remap__anon_7981c78b2520Locals 65 .panic))) : Zig.CM Tgt mem_Allocator_remap__anon_7981c78b2520Locals mem_Allocator_remap__anon_7981c78b2520Exit) with
            | .br62 => (do
              let i67 ← Zig.rem false i56 (16 : BitVec 64)
              let i68 ← pure (i67 == (0 : BitVec 64))
              match ← ((do
                if i68 then (do
                  pure .br69)
                else (do
                  throw (.site mem_Allocator_remap__anon_7981c78b2520Locals 72 .panic))) : Zig.CM Tgt mem_Allocator_remap__anon_7981c78b2520Locals mem_Allocator_remap__anon_7981c78b2520Exit) with
              | .br69 => (do
                let i74 ← Zig.divExact false i56 (16 : BitVec 64)
                let i75 ← Zig.callMC (Zig.checkAlign 8 i55 >>= fun _ => pure (some i55))
                let i76 ← pure (i75.map fun q => (⟨q, i74⟩ : Zig.Slice))
                pure (.ret i76))
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_remap__anon_7981c78b2520Locals mem_Allocator_remap__anon_7981c78b2520Exit).run' (default : mem_Allocator_remap__anon_7981c78b2520Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_remap__anon_7981c78b2520

structure mem_isValidAlignLocals where
  deriving Inhabited

inductive mem_isValidAlignExit where
  | ret (v : Bool)

def mem_isValidAlign (p0 : BitVec 64) : Zig.Result (Bool) := do
  let e ← ((do
    let i1 ← Zig.call (mem_isValidAlignGeneric__anon_32d5b5f10ec2 p0)
    pure (.ret i1)) : Zig.M mem_isValidAlignLocals mem_isValidAlignExit).run' (default : mem_isValidAlignLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_isValidAlign

structure mem_alignPointerOffset__anon_7004c05f4892Locals where
  ov : BitVec 64 × BitVec 1
  deriving Inhabited

inductive mem_alignPointerOffset__anon_7004c05f4892Exit where
  | ret (v : Option (BitVec 64))
  | br4
  | br15
  | br31

def mem_alignPointerOffset__anon_7004c05f4892 (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Option (BitVec 64)) := do
  let e ← ((do
    let i2 ← Zig.callR (mem_isValidAlign p1)
    let _i3 ← Zig.callR (debug_assert i2)
    match ← ((do
      let i5 ← pure (p1)
      let i6 ← pure (Zig.le false i5 (4096 : BitVec 64))
      if i6 then (do
        pure (.ret (some (0 : BitVec 64))))
      else (do
        pure .br4)) : Zig.MM mem_alignPointerOffset__anon_7004c05f4892Locals mem_alignPointerOffset__anon_7004c05f4892Exit) with
    | .br4 => (do
      let i10 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
      let i12 ← Zig.sub false p1 (1 : BitVec 64)
      let i13 ← pure (Zig.addWithOverflow false i10 i12)
      let _i14 ← modify (fun s => { s with ov := i13 })
      match ← ((do
        let i17 ← pure (((← get).ov).snd)
        let i18 ← pure (i17 != (0 : BitVec 1))
        if i18 then (do
          pure (.ret none))
        else (do
          pure .br15)) : Zig.MM mem_alignPointerOffset__anon_7004c05f4892Locals mem_alignPointerOffset__anon_7004c05f4892Exit) with
      | .br15 => (do
        let i23 ← pure (((← get).ov).fst)
        let i24 ← Zig.sub false p1 (1 : BitVec 64)
        let i25 ← pure (~~~i24)
        let i26 ← pure (i23 &&& i25)
        let _i27 ← modify (fun s => { s with ov := { s.ov with fst := i26 } })
        let i29 ← pure (((← get).ov).fst)
        let i30 ← Zig.sub false i29 i10
        match ← ((do
          let i32 ← Zig.rem false i30 (1 : BitVec 64)
          let i33 ← pure (i32)
          let i34 ← pure (i33 != (0 : BitVec 64))
          if i34 then (do
            pure (.ret none))
          else (do
            pure .br31)) : Zig.MM mem_alignPointerOffset__anon_7004c05f4892Locals mem_alignPointerOffset__anon_7004c05f4892Exit) with
        | .br31 => (do
          let i38 ← Zig.divTrunc false i30 (1 : BitVec 64)
          let i39 ← pure (some i38)
          pure (.ret i39))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM mem_alignPointerOffset__anon_7004c05f4892Locals mem_alignPointerOffset__anon_7004c05f4892Exit).run' (default : mem_alignPointerOffset__anon_7004c05f4892Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_alignPointerOffset__anon_7004c05f4892

structure mem_alignPointer__anon_53311c568cf7Locals where
  deriving Inhabited

inductive mem_alignPointer__anon_53311c568cf7Exit where
  | ret (v : Option (Zig.Ptr))
  | br2 (v : BitVec 64)
  | br13

def mem_alignPointer__anon_53311c568cf7 (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      let i3 ← Zig.callM (mem_alignPointerOffset__anon_7004c05f4892 p0 p1)
      let i4 ← pure ((i3).isSome)
      if i4 then (do
        let i6 ← Zig.optPayload i3
        pure (.br2 i6))
      else (do
        pure (.ret none))) : Zig.MM mem_alignPointer__anon_53311c568cf7Locals mem_alignPointer__anon_53311c568cf7Exit) with
    | .br2 v2 => (do
      let i9 ← Zig.callM (Zig.ptrProject p0 (·.elem 1 v2))
      let i10 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i9)))
      let i11 ← pure (i10 &&& (4095 : BitVec 64))
      let i12 ← pure (i11 == (0 : BitVec 64))
      match ← ((do
        if i12 then (do
          pure .br13)
        else (do
          throw (.site mem_alignPointer__anon_53311c568cf7Locals 16 .panic))) : Zig.MM mem_alignPointer__anon_53311c568cf7Locals mem_alignPointer__anon_53311c568cf7Exit) with
      | .br13 => (do
        let i18 ← Zig.callM (Zig.checkAlign 4096 i9 >>= fun _ => pure (some i9))
        pure (.ret i18))
      | e => pure e)
    | e => pure e) : Zig.MM mem_alignPointer__anon_53311c568cf7Locals mem_alignPointer__anon_53311c568cf7Exit).run' (default : mem_alignPointer__anon_53311c568cf7Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_alignPointer__anon_53311c568cf7

structure heap_PageAllocator_mapLocals where
  local14 : Option (Zig.Ptr)
  local15 : Option (Zig.Ptr)
  local53 : Zig.Slice
  deriving Inhabited

inductive heap_PageAllocator_mapExit where
  | ret (v : Option (Zig.Ptr))
  | br2
  | br4
  | br16
  | br18
  | br33
  | br44 (v : Zig.Slice)
  | br60
  | br82
  | br72
  | br100
  | br114
  | br93
  | br123

def heap_PageAllocator_map (p0 : BitVec 64) (p1 : mem_Alignment) : Zig.ConcM Tgt (Option (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      pure .br2) : Zig.CM Tgt heap_PageAllocator_mapLocals heap_PageAllocator_mapExit) with
    | .br2 => (do
      match ← ((do
        let i5 ← pure (p0)
        let i6 ← pure (Zig.ge false i5 (18446744073709547519 : BitVec 64))
        if i6 then (do
          pure (.ret none))
        else (do
          pure .br4)) : Zig.CM Tgt heap_PageAllocator_mapLocals heap_PageAllocator_mapExit) with
      | .br4 => (do
        let i10 ← Zig.callRC (mem_Alignment_toByteUnits p1)
        let i11 ← Zig.callRC (mem_alignForward__anon_589277751031 p0 (4096 : BitVec 64))
        let i12 ← pure (Zig.subSat false i10 (4096 : BitVec 64))
        let i13 ← Zig.add false i11 i12
        match ← ((do
          let i17 ← Zig.atomicLoadUnorderedEncC (Option (Zig.Ptr)) 8 (⟨some 0, 0⟩ : Zig.Ptr)
          match ← ((do
            let i19 ← Zig.callRC (Zig.optPtrIsNull i17)
            if i19 then (do
              let _i21 ← modify (fun s => { s with local14 := none })
              let _i22 ← modify (fun s => { s with local15 := none })
              pure .br16)
            else (do
              pure .br18)) : Zig.CM Tgt heap_PageAllocator_mapLocals heap_PageAllocator_mapExit) with
          | .br18 => (do
            let i25 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.optPtrAddr i17)))
            let i26 ← pure (Zig.subWrap i25 i11)
            let i27 ← Zig.sub false i10 (1 : BitVec 64)
            let i28 ← pure (~~~i27)
            let i29 ← pure (i26 &&& i28)
            let i30 ← pure (Zig.subWrap i29 i12)
            let i31 ← pure (i30 &&& (4095 : BitVec 64))
            let i32 ← pure (i31 == (0 : BitVec 64))
            match ← ((do
              if i32 then (do
                pure .br33)
              else (do
                throw (.site heap_PageAllocator_mapLocals 36 .panic))) : Zig.CM Tgt heap_PageAllocator_mapLocals heap_PageAllocator_mapExit) with
            | .br33 => (do
              let i38 ← Zig.callMC (Zig.checkAddr 4096 false (i30).toNat >>= fun _ => Zig.optPtrFromAddr (i30).toNat)
              let _i39 ← modify (fun s => { s with local14 := i17 })
              let _i40 ← modify (fun s => { s with local15 := i38 })
              pure .br16)
            | e => pure e)
          | e => pure e) : Zig.CM Tgt heap_PageAllocator_mapLocals heap_PageAllocator_mapExit) with
        | .br16 => (do
          match ← ((do
            let i45 ← pure ((← get).local15)
            let i46 ← Zig.callSharedC (Zig.Os.mmap Zig.Os.Target.linux i45 i13 (Zig.Packed.toBits (Zig.Packed.ofBits (3 : BitVec 32) : os_linux_PROT__struct_1)) (Zig.Packed.toBits (Zig.Packed.ofBits (34 : BitVec 32) : os_linux_MAP__struct_1)) (-(1 : BitVec 32)) (0 : BitVec 64))
            let i47 ← pure (Zig.isNonErr i46)
            if i47 then (do
              let i49 ← Zig.callRC (Zig.unwrapPayload i46)
              pure (.br44 i49))
            else (do
              let _i51 ← Zig.callRC (Zig.unwrapErr i46)
              pure (.ret none))) : Zig.CM Tgt heap_PageAllocator_mapLocals heap_PageAllocator_mapExit) with
          | .br44 v44 => (do
            let _i54 ← modify (fun s => { s with local53 := v44 })
            let i57 ← pure (((← get).local53).ptr)
            let i58 ← Zig.callMC (mem_alignPointer__anon_53311c568cf7 i57 i10)
            let i59 ← Zig.callRC (Zig.optPtrIsSome i58)
            match ← ((do
              if i59 then (do
                pure .br60)
              else (do
                throw (.site heap_PageAllocator_mapLocals 63 .panic))) : Zig.CM Tgt heap_PageAllocator_mapLocals heap_PageAllocator_mapExit) with
            | .br60 => (do
              let i65 ← Zig.optPayload i58
              let i67 ← pure (((← get).local53).ptr)
              let i68 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i65)))
              let i69 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i67)))
              let i70 ← pure (Zig.subWrap i68 i69)
              let i71 ← Zig.divExact false i70 (1 : BitVec 64)
              match ← ((do
                let i73 ← pure (i71)
                let i74 ← pure (i73 != (0 : BitVec 64))
                if i74 then (do
                  let i76 ← pure ((← get).local53)
                  let i77 ← pure i76.ptr
                  let i78 ← pure i77
                  let i79 ← Zig.sub false i71 (0 : BitVec 64) (safe := false)
                  let i80 ← pure i76.len
                  let i81 ← pure (Zig.le false i71 i80)
                  match ← ((do
                    if i81 then (do
                      pure .br82)
                    else (do
                      throw (.site heap_PageAllocator_mapLocals 85 .outOfBounds))) : Zig.CM Tgt heap_PageAllocator_mapLocals heap_PageAllocator_mapExit) with
                  | .br82 => (do
                    let i87 ← Zig.callMC (Zig.checkSliceEnd i76.len (0 : BitVec 64) i79 0 >>= fun _ => pure (⟨i78, i79⟩ : Zig.Slice))
                    let i88 ← pure (i87)
                    let _i89 ← Zig.callSharedC (Zig.Os.munmap Zig.Os.Target.linux i88)
                    pure .br72)
                  | e => pure e)
                else (do
                  pure .br72)) : Zig.CM Tgt heap_PageAllocator_mapLocals heap_PageAllocator_mapExit) with
              | .br72 => (do
                let i92 ← Zig.sub false i13 i71
                match ← ((do
                  let i94 ← pure (i92)
                  let i95 ← pure (i11)
                  let i96 ← pure (Zig.gt false i94 i95)
                  if i96 then (do
                    let i98 ← Zig.callMC (Zig.ptrProject i65 (·.elem 1 i11))
                    let i99 ← pure (Zig.le false i11 i92)
                    match ← ((do
                      if i99 then (do
                        pure .br100)
                      else (do
                        throw (.site heap_PageAllocator_mapLocals 103 .outOfBounds))) : Zig.CM Tgt heap_PageAllocator_mapLocals heap_PageAllocator_mapExit) with
                    | .br100 => (do
                      let i105 ← Zig.sub false i92 i11 (safe := false)
                      let i106 ← pure (⟨i98, i105⟩ : Zig.Slice)
                      let i107 ← pure i106.ptr
                      let i108 ← pure i106.len
                      let i109 ← pure (i108 == (0 : BitVec 64))
                      let i110 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i107)))
                      let i111 ← pure (i110 &&& (4095 : BitVec 64))
                      let i112 ← pure (i111 == (0 : BitVec 64))
                      let i113 ← pure (i109 || i112)
                      match ← ((do
                        if i113 then (do
                          pure .br114)
                        else (do
                          throw (.site heap_PageAllocator_mapLocals 117 .panic))) : Zig.CM Tgt heap_PageAllocator_mapLocals heap_PageAllocator_mapExit) with
                      | .br114 => (do
                        let i119 ← Zig.callMC (Zig.checkAlign 4096 i106.ptr >>= fun _ => pure i106)
                        let _i120 ← Zig.callSharedC (Zig.Os.munmap Zig.Os.Target.linux i119)
                        pure .br93)
                      | e => pure e)
                    | e => pure e)
                  else (do
                    pure .br93)) : Zig.CM Tgt heap_PageAllocator_mapLocals heap_PageAllocator_mapExit) with
                | .br93 => (do
                  match ← ((do
                    let i124 ← pure i65
                    let i125 ← pure ((← get).local14)
                    let i126 ← pure (some i124)
                    let _i127 ← Zig.cmpxchgPtrC (α := Option (Zig.Ptr)) Zig.AtomicOrder.relaxed Zig.AtomicOrder.relaxed 8 (⟨some 0, 0⟩ : Zig.Ptr) i125 i126
                    pure .br123) : Zig.CM Tgt heap_PageAllocator_mapLocals heap_PageAllocator_mapExit) with
                  | .br123 => (do
                    let i129 ← pure (some i65)
                    pure (.ret i129))
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt heap_PageAllocator_mapLocals heap_PageAllocator_mapExit).run' (default : heap_PageAllocator_mapLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] heap_PageAllocator_map

structure heap_PageAllocator_allocLocals where
  deriving Inhabited

inductive heap_PageAllocator_allocExit where
  | ret (v : Option (Zig.Ptr))

def heap_PageAllocator_alloc (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.ConcM Tgt (Option (Zig.Ptr)) := do
  let e ← ((do
    let i4 ← pure (p1)
    let i5 ← pure (Zig.gt false i4 (0 : BitVec 64))
    let _i6 ← Zig.callRC (debug_assert i5)
    let i7 ← Zig.callC (heap_PageAllocator_map p1 p2)
    pure (.ret i7)) : Zig.CM Tgt heap_PageAllocator_allocLocals heap_PageAllocator_allocExit).run' (default : heap_PageAllocator_allocLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] heap_PageAllocator_alloc

structure math_isPowerOfTwo__anon_9124094e80c9Locals where
  deriving Inhabited

inductive math_isPowerOfTwo__anon_9124094e80c9Exit where
  | ret (v : Bool)

def math_isPowerOfTwo__anon_9124094e80c9  : Zig.Result (Bool) := do
  let e ← ((do
    let _i0 ← Zig.call (debug_assert true)
    pure (.ret true)) : Zig.M math_isPowerOfTwo__anon_9124094e80c9Locals math_isPowerOfTwo__anon_9124094e80c9Exit).run' (default : math_isPowerOfTwo__anon_9124094e80c9Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_isPowerOfTwo__anon_9124094e80c9

structure simd_firstTrue__anon_99f92652e349Locals where
  deriving Inhabited

inductive simd_firstTrue__anon_99f92652e349Exit where
  | ret (v : Option (BitVec 1))
  | br1

def simd_firstTrue__anon_99f92652e349 (p0 : Zig.Vec (Bool) 2) : Zig.Result (Option (BitVec 1)) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (Zig.Vec.reduce (· || ·) p0)
      let i3 ← pure (!i2)
      if i3 then (do
        pure (.ret none))
      else (do
        pure .br1)) : Zig.M simd_firstTrue__anon_99f92652e349Locals simd_firstTrue__anon_99f92652e349Exit) with
    | .br1 => (do
      let i7 ← pure (Zig.Vec.select p0 ((⟨#v[(0 : BitVec 1), (1 : BitVec 1)]⟩) : Zig.Vec (BitVec 1) 2) ((⟨#v[(1 : BitVec 1), (1 : BitVec 1)]⟩) : Zig.Vec (BitVec 1) 2))
      let i8 ← pure (Zig.Vec.reduce (Zig.min false) i7)
      let i9 ← pure (some i8)
      pure (.ret i9))
    | e => pure e) : Zig.M simd_firstTrue__anon_99f92652e349Locals simd_firstTrue__anon_99f92652e349Exit).run' (default : simd_firstTrue__anon_99f92652e349Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] simd_firstTrue__anon_99f92652e349

structure mem_findScalarPos__anon_81a3de1317e0Locals where
  i : BitVec 64
  local120 : BitVec 64
  deriving Inhabited

inductive mem_findScalarPos__anon_81a3de1317e0Exit where
  | ret (v : Option (BitVec 64))
  | br3
  | br14
  | br37
  | br51
  | br45
  | br29
  | br74
  | br88
  | br82
  | br66
  | br27
  | br103
  | br18
  | br116
  | br13
  | br127
  | br135
  | br153
  | br146
  | br143
  | rep28
  | rep144

def mem_findScalarPos__anon_81a3de1317e0.again144 : mem_findScalarPos__anon_81a3de1317e0Exit → Bool
  | .rep144 => true
  | _ => false

def mem_findScalarPos__anon_81a3de1317e0.again28 : mem_findScalarPos__anon_81a3de1317e0Exit → Bool
  | .rep28 => true
  | _ => false

def mem_findScalarPos__anon_81a3de1317e0.loop144 (p2 : BitVec 64) (i140 : Zig.Slice) (i141 : BitVec 64) (i142 : BitVec 64) : Zig.MM mem_findScalarPos__anon_81a3de1317e0Locals mem_findScalarPos__anon_81a3de1317e0Exit := do
  Zig.callM Zig.tick
  let i145 ← pure ((← get).local120)
  match ← ((do
    let i147 ← pure (i145)
    let i148 ← pure (i142)
    let i149 ← pure (Zig.lt false i147 i148)
    if i149 then (do
      let i151 ← Zig.callM (Zig.checkIndex i140.len i145 >>= fun _ => Zig.load (BitVec 64) 8 (i140.ptr.elem 8 i145))
      let i152 ← Zig.add false i141 i145
      match ← ((do
        let i154 ← pure (i151)
        let i155 ← pure (p2)
        let i156 ← pure (i154 == i155)
        if i156 then (do
          let i158 ← pure (some i152)
          pure (.ret i158))
        else (do
          pure .br153)) : Zig.MM mem_findScalarPos__anon_81a3de1317e0Locals mem_findScalarPos__anon_81a3de1317e0Exit) with
      | .br153 => (do
        pure .br146)
      | e => pure e)
    else (do
      pure .br143)) : Zig.MM mem_findScalarPos__anon_81a3de1317e0Locals mem_findScalarPos__anon_81a3de1317e0Exit) with
  | .br146 => (do
    let i163 ← Zig.add false i145 (1 : BitVec 64) (safe := false)
    let _i164 ← modify (fun s => { s with local120 := i163 })
    pure .rep144)
  | e => pure e

def mem_findScalarPos__anon_81a3de1317e0.loop28 (p0 : Zig.Slice) (i26 : Zig.Vec (BitVec 64) 2) : Zig.MM mem_findScalarPos__anon_81a3de1317e0Locals mem_findScalarPos__anon_81a3de1317e0Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i30 ← pure ((← get).i)
    let i31 ← pure p0.ptr
    let i32 ← Zig.callM (Zig.ptrProject i31 (·.elem 8 i30))
    let i33 ← Zig.add false i30 (2 : BitVec 64) (safe := false)
    let i34 ← pure (i32)
    let i35 ← pure p0.len
    let i36 ← pure (Zig.le false i33 i35)
    match ← ((do
      if i36 then (do
        pure .br37)
      else (do
        throw (.site mem_findScalarPos__anon_81a3de1317e0Locals 40 .outOfBounds))) : Zig.MM mem_findScalarPos__anon_81a3de1317e0Locals mem_findScalarPos__anon_81a3de1317e0Exit) with
    | .br37 => (do
      let i42 ← Zig.load (Vector (BitVec 64) 2) 8 i34
      let i43 ← pure (⟨i42⟩ : Zig.Vec (BitVec 64) 2)
      let i44 ← Zig.Vec.map2M (fun x0 x1 => pure (x0 == x1)) i43 i26
      match ← ((do
        let i46 ← pure (Zig.Vec.reduce (· || ·) i44)
        if i46 then (do
          let i48 ← pure ((← get).i)
          let i49 ← Zig.callR (simd_firstTrue__anon_99f92652e349 i44)
          let i50 ← pure ((i49).isSome)
          match ← ((do
            if i50 then (do
              pure .br51)
            else (do
              throw (.site mem_findScalarPos__anon_81a3de1317e0Locals 54 .panic))) : Zig.MM mem_findScalarPos__anon_81a3de1317e0Locals mem_findScalarPos__anon_81a3de1317e0Exit) with
          | .br51 => (do
            let i56 ← Zig.optPayload i49
            let i57 ← Zig.intCast false false 64 i56 (safe := false)
            let i58 ← Zig.add false i48 i57
            let i59 ← pure (some i58)
            pure (.ret i59))
          | e => pure e)
        else (do
          pure .br45)) : Zig.MM mem_findScalarPos__anon_81a3de1317e0Locals mem_findScalarPos__anon_81a3de1317e0Exit) with
      | .br45 => (do
        let i62 ← pure ((← get).i)
        let i63 ← Zig.add false i62 (2 : BitVec 64)
        let _i64 ← modify (fun s => { s with i := i63 })
        pure .br29)
      | e => pure e)
    | e => pure e) : Zig.MM mem_findScalarPos__anon_81a3de1317e0Locals mem_findScalarPos__anon_81a3de1317e0Exit) with
  | .br29 => (do
    match ← ((do
      let i67 ← pure ((← get).i)
      let i68 ← pure p0.ptr
      let i69 ← Zig.callM (Zig.ptrProject i68 (·.elem 8 i67))
      let i70 ← Zig.add false i67 (2 : BitVec 64) (safe := false)
      let i71 ← pure (i69)
      let i72 ← pure p0.len
      let i73 ← pure (Zig.le false i70 i72)
      match ← ((do
        if i73 then (do
          pure .br74)
        else (do
          throw (.site mem_findScalarPos__anon_81a3de1317e0Locals 77 .outOfBounds))) : Zig.MM mem_findScalarPos__anon_81a3de1317e0Locals mem_findScalarPos__anon_81a3de1317e0Exit) with
      | .br74 => (do
        let i79 ← Zig.load (Vector (BitVec 64) 2) 8 i71
        let i80 ← pure (⟨i79⟩ : Zig.Vec (BitVec 64) 2)
        let i81 ← Zig.Vec.map2M (fun x0 x1 => pure (x0 == x1)) i80 i26
        match ← ((do
          let i83 ← pure (Zig.Vec.reduce (· || ·) i81)
          if i83 then (do
            let i85 ← pure ((← get).i)
            let i86 ← Zig.callR (simd_firstTrue__anon_99f92652e349 i81)
            let i87 ← pure ((i86).isSome)
            match ← ((do
              if i87 then (do
                pure .br88)
              else (do
                throw (.site mem_findScalarPos__anon_81a3de1317e0Locals 91 .panic))) : Zig.MM mem_findScalarPos__anon_81a3de1317e0Locals mem_findScalarPos__anon_81a3de1317e0Exit) with
            | .br88 => (do
              let i93 ← Zig.optPayload i86
              let i94 ← Zig.intCast false false 64 i93 (safe := false)
              let i95 ← Zig.add false i85 i94
              let i96 ← pure (some i95)
              pure (.ret i96))
            | e => pure e)
          else (do
            pure .br82)) : Zig.MM mem_findScalarPos__anon_81a3de1317e0Locals mem_findScalarPos__anon_81a3de1317e0Exit) with
        | .br82 => (do
          let i99 ← pure ((← get).i)
          let i100 ← Zig.add false i99 (2 : BitVec 64)
          let _i101 ← modify (fun s => { s with i := i100 })
          pure .br66)
        | e => pure e)
      | e => pure e) : Zig.MM mem_findScalarPos__anon_81a3de1317e0Locals mem_findScalarPos__anon_81a3de1317e0Exit) with
    | .br66 => (do
      match ← ((do
        let i104 ← pure ((← get).i)
        let i105 ← Zig.add false i104 (4 : BitVec 64)
        let i106 ← pure p0.len
        let i107 ← pure (i105)
        let i108 ← pure (i106)
        let i109 ← pure (Zig.ge false i107 i108)
        if i109 then (do
          pure .br27)
        else (do
          pure .br103)) : Zig.MM mem_findScalarPos__anon_81a3de1317e0Locals mem_findScalarPos__anon_81a3de1317e0Exit) with
      | .br103 => (do
        pure .rep28)
      | e => pure e)
    | e => pure e)
  | e => pure e

def mem_findScalarPos__anon_81a3de1317e0 (p0 : Zig.Slice) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Option (BitVec 64)) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure p0.len
      let i5 ← pure (p1)
      let i6 ← pure (i4)
      let i7 ← pure (Zig.ge false i5 i6)
      if i7 then (do
        pure (.ret none))
      else (do
        pure .br3)) : Zig.MM mem_findScalarPos__anon_81a3de1317e0Locals mem_findScalarPos__anon_81a3de1317e0Exit) with
    | .br3 => (do
      let _i12 ← modify (fun s => { s with i := p1 })
      match ← ((do
        match ← ((do
          pure .br14) : Zig.MM mem_findScalarPos__anon_81a3de1317e0Locals mem_findScalarPos__anon_81a3de1317e0Exit) with
        | .br14 => (do
          let i16 ← Zig.callR (math_isPowerOfTwo__anon_9124094e80c9 )
          if i16 then (do
            match ← ((do
              let i19 ← pure ((← get).i)
              let i20 ← Zig.add false i19 (4 : BitVec 64)
              let i21 ← pure p0.len
              let i22 ← pure (i20)
              let i23 ← pure (i21)
              let i24 ← pure (Zig.lt false i22 i23)
              if i24 then (do
                let i26 ← pure ((Zig.Vec.splat p2 : Zig.Vec (BitVec 64) 2))
                match ← ((do
                  Zig.loop (mem_findScalarPos__anon_81a3de1317e0.loop28 p0 i26) mem_findScalarPos__anon_81a3de1317e0.again28) : Zig.MM mem_findScalarPos__anon_81a3de1317e0Locals mem_findScalarPos__anon_81a3de1317e0Exit) with
                | .br27 => (do
                  pure .br18)
                | e => pure e)
              else (do
                pure .br18)) : Zig.MM mem_findScalarPos__anon_81a3de1317e0Locals mem_findScalarPos__anon_81a3de1317e0Exit) with
            | .br18 => (do
              match ← ((do
                pure .br116) : Zig.MM mem_findScalarPos__anon_81a3de1317e0Locals mem_findScalarPos__anon_81a3de1317e0Exit) with
              | .br116 => (do
                pure .br13)
              | e => pure e)
            | e => pure e)
          else (do
            pure .br13))
        | e => pure e) : Zig.MM mem_findScalarPos__anon_81a3de1317e0Locals mem_findScalarPos__anon_81a3de1317e0Exit) with
      | .br13 => (do
        let _i121 ← modify (fun s => { s with local120 := (0 : BitVec 64) })
        let i122 ← pure ((← get).i)
        let i123 ← pure p0.ptr
        let i124 ← Zig.callM (Zig.ptrProject i123 (·.elem 8 i122))
        let i125 ← pure p0.len
        let i126 ← pure (Zig.le false i122 i125)
        match ← ((do
          if i126 then (do
            pure .br127)
          else (do
            throw (.site mem_findScalarPos__anon_81a3de1317e0Locals 130 .outOfBounds))) : Zig.MM mem_findScalarPos__anon_81a3de1317e0Locals mem_findScalarPos__anon_81a3de1317e0Exit) with
        | .br127 => (do
          let i132 ← Zig.sub false i125 i122 (safe := false)
          let i133 ← pure p0.len
          let i134 ← pure (Zig.le false i125 i133)
          match ← ((do
            if i134 then (do
              pure .br135)
            else (do
              throw (.site mem_findScalarPos__anon_81a3de1317e0Locals 138 .outOfBounds))) : Zig.MM mem_findScalarPos__anon_81a3de1317e0Locals mem_findScalarPos__anon_81a3de1317e0Exit) with
          | .br135 => (do
            let i140 ← Zig.callM (Zig.checkSliceEnd p0.len i122 i132 0 >>= fun _ => pure (⟨i124, i132⟩ : Zig.Slice))
            let i141 ← pure ((← get).i)
            let i142 ← pure i140.len
            match ← ((do
              Zig.loop (mem_findScalarPos__anon_81a3de1317e0.loop144 p2 i140 i141 i142) mem_findScalarPos__anon_81a3de1317e0.again144) : Zig.MM mem_findScalarPos__anon_81a3de1317e0Locals mem_findScalarPos__anon_81a3de1317e0Exit) with
            | .br143 => (do
              pure (.ret none))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM mem_findScalarPos__anon_81a3de1317e0Locals mem_findScalarPos__anon_81a3de1317e0Exit).run' (default : mem_findScalarPos__anon_81a3de1317e0Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_findScalarPos__anon_81a3de1317e0.loop144 mem_findScalarPos__anon_81a3de1317e0.loop28 mem_findScalarPos__anon_81a3de1317e0

structure mem_findScalar__anon_4017393e57caLocals where
  deriving Inhabited

inductive mem_findScalar__anon_4017393e57caExit where
  | ret (v : Option (BitVec 64))

def mem_findScalar__anon_4017393e57ca (p0 : Zig.Slice) (p1 : BitVec 64) : Zig.MemM (Option (BitVec 64)) := do
  let e ← ((do
    let i2 ← Zig.callM (mem_findScalarPos__anon_81a3de1317e0 p0 (0 : BitVec 64) p1)
    pure (.ret i2)) : Zig.MM mem_findScalar__anon_4017393e57caLocals mem_findScalar__anon_4017393e57caExit).run' (default : mem_findScalar__anon_4017393e57caLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_findScalar__anon_4017393e57ca

structure test_allocator_TestAllocator_OracleRule_matchesLocals where
  deriving Inhabited

inductive test_allocator_TestAllocator_OracleRule_matchesExit where
  | ret (v : Bool)
  | br7 (v : Bool)
  | br19
  | br15 (v : Bool)
  | br31 (v : Bool)
  | br39 (v : Bool)

def test_allocator_TestAllocator_OracleRule_matches (p0 : test_allocator_TestAllocator_OracleRule) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.Result (Bool) := do
  let e ← ((do
    let i3 ← pure ((p0).attempt_min)
    let i4 ← pure (i3)
    let i5 ← pure (p1)
    let i6 ← pure (Zig.le false i4 i5)
    match ← ((do
      if i6 then (do
        let i9 ← pure ((p0).attempt_max)
        let i10 ← pure (p1)
        let i11 ← pure (i9)
        let i12 ← pure (Zig.le false i10 i11)
        pure (.br7 i12))
      else (do
        pure (.br7 false))) : Zig.M test_allocator_TestAllocator_OracleRule_matchesLocals test_allocator_TestAllocator_OracleRule_matchesExit) with
    | .br7 v7 => (do
      match ← ((do
        if v7 then (do
          let i17 ← pure ((p0).attempt_mod)
          let i18 ← pure (i17 != (0 : BitVec 64))
          match ← ((do
            if i18 then (do
              pure .br19)
            else (do
              throw (.site test_allocator_TestAllocator_OracleRule_matchesLocals 22 .divByZero))) : Zig.M test_allocator_TestAllocator_OracleRule_matchesLocals test_allocator_TestAllocator_OracleRule_matchesExit) with
          | .br19 => (do
            let i24 ← Zig.rem false p1 i17
            let i25 ← pure ((p0).attempt_rem)
            let i26 ← pure (i24)
            let i27 ← pure (i25)
            let i28 ← pure (i26 == i27)
            pure (.br15 i28))
          | e => pure e)
        else (do
          pure (.br15 false))) : Zig.M test_allocator_TestAllocator_OracleRule_matchesLocals test_allocator_TestAllocator_OracleRule_matchesExit) with
      | .br15 v15 => (do
        match ← ((do
          if v15 then (do
            let i33 ← pure ((p0).bytes_min)
            let i34 ← pure (i33)
            let i35 ← pure (p2)
            let i36 ← pure (Zig.le false i34 i35)
            pure (.br31 i36))
          else (do
            pure (.br31 false))) : Zig.M test_allocator_TestAllocator_OracleRule_matchesLocals test_allocator_TestAllocator_OracleRule_matchesExit) with
        | .br31 v31 => (do
          match ← ((do
            if v31 then (do
              let i41 ← pure ((p0).bytes_max)
              let i42 ← pure (p2)
              let i43 ← pure (i41)
              let i44 ← pure (Zig.le false i42 i43)
              pure (.br39 i44))
            else (do
              pure (.br39 false))) : Zig.M test_allocator_TestAllocator_OracleRule_matchesLocals test_allocator_TestAllocator_OracleRule_matchesExit) with
          | .br39 v39 => (do
            pure (.ret v39))
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.M test_allocator_TestAllocator_OracleRule_matchesLocals test_allocator_TestAllocator_OracleRule_matchesExit).run' (default : test_allocator_TestAllocator_OracleRule_matchesLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] test_allocator_TestAllocator_OracleRule_matches

structure test_allocator_TestAllocator_oracleDeniesLocals where
  local3 : BitVec 64
  deriving Inhabited

inductive test_allocator_TestAllocator_oracleDeniesExit where
  | ret (v : Bool)
  | br17
  | br11
  | br8
  | rep9

def test_allocator_TestAllocator_oracleDenies.again9 : test_allocator_TestAllocator_oracleDeniesExit → Bool
  | .rep9 => true
  | _ => false

def test_allocator_TestAllocator_oracleDenies.loop9 (p1 : BitVec 64) (p2 : BitVec 64) (i6 : Zig.Slice) (i7 : BitVec 64) : Zig.MM test_allocator_TestAllocator_oracleDeniesLocals test_allocator_TestAllocator_oracleDeniesExit := do
  Zig.callM Zig.tick
  let i10 ← pure ((← get).local3)
  match ← ((do
    let i12 ← pure (i10)
    let i13 ← pure (i7)
    let i14 ← pure (Zig.lt false i12 i13)
    if i14 then (do
      let i16 ← Zig.callM (Zig.checkIndex i6.len i10 >>= fun _ => Zig.load (test_allocator_TestAllocator_OracleRule) 8 (i6.ptr.elem 48 i10))
      match ← ((do
        let i18 ← Zig.callR (test_allocator_TestAllocator_OracleRule_matches i16 p1 p2)
        if i18 then (do
          pure (.ret true))
        else (do
          pure .br17)) : Zig.MM test_allocator_TestAllocator_oracleDeniesLocals test_allocator_TestAllocator_oracleDeniesExit) with
      | .br17 => (do
        pure .br11)
      | e => pure e)
    else (do
      pure .br8)) : Zig.MM test_allocator_TestAllocator_oracleDeniesLocals test_allocator_TestAllocator_oracleDeniesExit) with
  | .br11 => (do
    let i24 ← Zig.add false i10 (1 : BitVec 64) (safe := false)
    let _i25 ← modify (fun s => { s with local3 := i24 })
    pure .rep9)
  | e => pure e

def test_allocator_TestAllocator_oracleDenies (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Bool) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 64) })
    let i5 ← Zig.callM (Zig.ptrProject p0 (·.add 40))
    let i6 ← Zig.load (Zig.Slice) 8 i5
    let i7 ← pure i6.len
    match ← ((do
      Zig.loop (test_allocator_TestAllocator_oracleDenies.loop9 p1 p2 i6 i7) test_allocator_TestAllocator_oracleDenies.again9) : Zig.MM test_allocator_TestAllocator_oracleDeniesLocals test_allocator_TestAllocator_oracleDeniesExit) with
    | .br8 => (do
      pure (.ret false))
    | e => pure e) : Zig.MM test_allocator_TestAllocator_oracleDeniesLocals test_allocator_TestAllocator_oracleDeniesExit).run' (default : test_allocator_TestAllocator_oracleDeniesLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] test_allocator_TestAllocator_oracleDenies.loop9 test_allocator_TestAllocator_oracleDenies

structure test_allocator_TestAllocator_liveBytesLocals where
  total : BitVec 64
  local3 : BitVec 64
  deriving Inhabited

inductive test_allocator_TestAllocator_liveBytesExit where
  | ret (v : BitVec 64)
  | br12
  | br9
  | rep10

def test_allocator_TestAllocator_liveBytes.again10 : test_allocator_TestAllocator_liveBytesExit → Bool
  | .rep10 => true
  | _ => false

def test_allocator_TestAllocator_liveBytes.loop10 (i7 : Zig.Slice) (i8 : BitVec 64) : Zig.MM test_allocator_TestAllocator_liveBytesLocals test_allocator_TestAllocator_liveBytesExit := do
  Zig.callM Zig.tick
  let i11 ← pure ((← get).local3)
  match ← ((do
    let i13 ← pure (i11)
    let i14 ← pure (i8)
    let i15 ← pure (Zig.lt false i13 i14)
    if i15 then (do
      let i17 ← Zig.callM (Zig.checkIndex i7.len i11 >>= fun _ => Zig.load (Zig.Slice) 8 (i7.ptr.elem 16 i11))
      let i18 ← pure ((← get).total)
      let i19 ← pure i17.len
      let i20 ← Zig.add false i18 i19
      let _i21 ← modify (fun s => { s with total := i20 })
      pure .br12)
    else (do
      pure .br9)) : Zig.MM test_allocator_TestAllocator_liveBytesLocals test_allocator_TestAllocator_liveBytesExit) with
  | .br12 => (do
    let i24 ← Zig.add false i11 (1 : BitVec 64) (safe := false)
    let _i25 ← modify (fun s => { s with local3 := i24 })
    pure .rep10)
  | e => pure e

def test_allocator_TestAllocator_liveBytes (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with total := (0 : BitVec 64) })
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 64) })
    let i5 ← Zig.callM (Zig.ptrProject p0 (·.add 80))
    let i6 ← pure i5
    let i7 ← Zig.load (Zig.Slice) 8 i6
    let i8 ← pure i7.len
    match ← ((do
      Zig.loop (test_allocator_TestAllocator_liveBytes.loop10 i7 i8) test_allocator_TestAllocator_liveBytes.again10) : Zig.MM test_allocator_TestAllocator_liveBytesLocals test_allocator_TestAllocator_liveBytesExit) with
    | .br9 => (do
      let i27 ← pure ((← get).total)
      pure (.ret i27))
    | e => pure e) : Zig.MM test_allocator_TestAllocator_liveBytesLocals test_allocator_TestAllocator_liveBytesExit).run' (default : test_allocator_TestAllocator_liveBytesLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] test_allocator_TestAllocator_liveBytes.loop10 test_allocator_TestAllocator_liveBytes

structure test_allocator_TestAllocator_overBudgetLocals where
  deriving Inhabited

inductive test_allocator_TestAllocator_overBudgetExit where
  | ret (v : Bool)
  | br2 (v : BitVec 64)

def test_allocator_TestAllocator_overBudget (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Bool) := do
  let e ← ((do
    match ← ((do
      let i3 ← Zig.callM (Zig.ptrProject p0 (·.add 56))
      let i4 ← Zig.load (Option (BitVec 64)) 8 i3
      let i5 ← pure ((i4).isSome)
      if i5 then (do
        let i7 ← Zig.optPayload i4
        pure (.br2 i7))
      else (do
        pure (.ret false))) : Zig.MM test_allocator_TestAllocator_overBudgetLocals test_allocator_TestAllocator_overBudgetExit) with
    | .br2 v2 => (do
      let i10 ← Zig.callM (test_allocator_TestAllocator_liveBytes p0)
      let i11 ← pure (Zig.addSat false i10 p1)
      let i12 ← pure (i11)
      let i13 ← pure (v2)
      let i14 ← pure (Zig.gt false i12 i13)
      pure (.ret i14))
    | e => pure e) : Zig.MM test_allocator_TestAllocator_overBudgetLocals test_allocator_TestAllocator_overBudgetExit).run' (default : test_allocator_TestAllocator_overBudgetLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] test_allocator_TestAllocator_overBudget

structure array_list_Aligned___u8_null_addOneAssumeCapacityLocals where
  deriving Inhabited

inductive array_list_Aligned___u8_null_addOneAssumeCapacityExit where
  | ret (v : Zig.Ptr)
  | br23

def array_list_Aligned___u8_null_addOneAssumeCapacity (p0 : Zig.Ptr) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← pure p0
    let i2 ← Zig.callM (Zig.ptrProject i1 (·.add 8))
    let i3 ← Zig.load (BitVec 64) 8 i2
    let i4 ← Zig.callM (Zig.ptrProject p0 (·.add 16))
    let i5 ← Zig.load (BitVec 64) 8 i4
    let i6 ← pure (i3)
    let i7 ← pure (i5)
    let i8 ← pure (Zig.lt false i6 i7)
    let _i9 ← Zig.callR (debug_assert i8)
    let i10 ← pure p0
    let i11 ← Zig.callM (Zig.ptrProject i10 (·.add 8))
    let i12 ← Zig.load (BitVec 64) 8 i11
    let i13 ← Zig.add false i12 (1 : BitVec 64)
    let _i14 ← Zig.store (α := BitVec 64) 8 i11 i13
    let i15 ← pure p0
    let i16 ← pure p0
    let i17 ← Zig.callM (Zig.ptrProject i16 (·.add 8))
    let i18 ← Zig.load (BitVec 64) 8 i17
    let i19 ← Zig.sub false i18 (1 : BitVec 64)
    let i20 ← Zig.load (Zig.Slice) 8 i15
    let i21 ← pure i20.len
    let i22 ← pure (Zig.lt false i19 i21)
    match ← ((do
      if i22 then (do
        pure .br23)
      else (do
        throw (.site array_list_Aligned___u8_null_addOneAssumeCapacityLocals 26 .outOfBounds))) : Zig.MM array_list_Aligned___u8_null_addOneAssumeCapacityLocals array_list_Aligned___u8_null_addOneAssumeCapacityExit) with
    | .br23 => (do
      let i28 ← Zig.callM (Zig.checkIndex i20.len i19) >>= fun _ => Zig.callM (Zig.ptrProject i20.ptr (·.elem 16 i19))
      pure (.ret i28))
    | e => pure e) : Zig.MM array_list_Aligned___u8_null_addOneAssumeCapacityLocals array_list_Aligned___u8_null_addOneAssumeCapacityExit).run' (default : array_list_Aligned___u8_null_addOneAssumeCapacityLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] array_list_Aligned___u8_null_addOneAssumeCapacity

structure array_list_Aligned___u8_null_appendLocals where
  deriving Inhabited

inductive array_list_Aligned___u8_null_appendExit where
  | ret (v : Except Zig.ErrName (Unit))

structure test_allocator_TestAllocator_allocLocals where
  deriving Inhabited

inductive test_allocator_TestAllocator_allocExit where
  | ret (v : Option (Zig.Ptr))
  | br7
  | br24 (v : Bool)
  | br33 (v : Bool)
  | br19
  | br47 (v : Bool)
  | br44
  | br57 (v : Option (Zig.Ptr))
  | br56 (v : Zig.Ptr)
  | br66

structure mem_Allocator_allocBytesAligned__anon_caf344927ceaLocals where
  deriving Inhabited

inductive mem_Allocator_allocBytesAligned__anon_caf344927ceaExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3
  | br10 (v : Option (Zig.Ptr))
  | br9 (v : Zig.Ptr)
  | br30

structure mem_Allocator_allocWithSizeAndAlignment__anon_c04c6447b1c7Locals where
  deriving Inhabited

inductive mem_Allocator_allocWithSizeAndAlignment__anon_c04c6447b1c7Exit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3 (v : BitVec 64)

structure mem_Allocator_alignedAlloc__anon_fc085d029304Locals where
  deriving Inhabited

inductive mem_Allocator_alignedAlloc__anon_fc085d029304Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br3 (v : Except Zig.ErrName (Zig.Slice))

structure array_list_Aligned___u8_null_ensureTotalCapacityPreciseLocals where
  local22 : Zig.Slice
  local40 : Zig.Slice
  deriving Inhabited

inductive array_list_Aligned___u8_null_ensureTotalCapacityPreciseExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br6
  | br17
  | br52
  | br63
  | br75

structure array_list_Aligned___u8_null_ensureTotalCapacityLocals where
  deriving Inhabited

inductive array_list_Aligned___u8_null_ensureTotalCapacityExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br3

structure array_list_Aligned___u8_null_addOneLocals where
  deriving Inhabited

inductive array_list_Aligned___u8_null_addOneExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))

mutual

def test_allocator_TestAllocator_alloc (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.ConcM Tgt (Option (Zig.Ptr)) := do
  Zig.ConcM.liftMem Zig.tick
  let e ← ((do
    let i4 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i5 ← pure (i4 &&& (7 : BitVec 64))
    let i6 ← pure (i5 == (0 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site test_allocator_TestAllocator_allocLocals 10 .panic))) : Zig.CM Tgt test_allocator_TestAllocator_allocLocals test_allocator_TestAllocator_allocExit) with
    | .br7 => (do
      let i12 ← Zig.callMC (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      let i13 ← Zig.callMC (Zig.ptrProject i12 (·.add 72))
      let i14 ← Zig.load (BitVec 64) 8 i13
      let i15 ← Zig.callMC (Zig.ptrProject i12 (·.add 72))
      let i16 ← Zig.load (BitVec 64) 8 i15
      let i17 ← Zig.add false i16 (1 : BitVec 64)
      let _i18 ← Zig.store (α := BitVec 64) 8 i15 i17
      match ← ((do
        let i20 ← pure i12
        let i21 ← Zig.load (Option (BitVec 64)) 8 i20
        let i22 ← pure (some i14)
        let i23 ← pure (i21 == i22)
        match ← ((do
          if i23 then (do
            pure (.br24 true))
          else (do
            let i27 ← Zig.callMC (Zig.ptrProject i12 (·.add 32))
            let i28 ← Zig.load (BitVec 64) 8 i27
            let i29 ← pure (p1)
            let i30 ← pure (i28)
            let i31 ← pure (Zig.gt false i29 i30)
            pure (.br24 i31))) : Zig.CM Tgt test_allocator_TestAllocator_allocLocals test_allocator_TestAllocator_allocExit) with
        | .br24 v24 => (do
          match ← ((do
            if v24 then (do
              pure (.br33 true))
            else (do
              let i36 ← Zig.callMC (Zig.ptrProject i12 (·.add 16))
              let i37 ← Zig.load (Zig.Slice) 8 i36
              let i38 ← Zig.callMC (mem_findScalar__anon_4017393e57ca i37 i14)
              let i39 ← pure ((i38).isSome)
              pure (.br33 i39))) : Zig.CM Tgt test_allocator_TestAllocator_allocLocals test_allocator_TestAllocator_allocExit) with
          | .br33 v33 => (do
            if v33 then (do
              pure (.ret none))
            else (do
              pure .br19))
          | e => pure e)
        | e => pure e) : Zig.CM Tgt test_allocator_TestAllocator_allocLocals test_allocator_TestAllocator_allocExit) with
      | .br19 => (do
        match ← ((do
          let i45 ← pure (i12)
          let i46 ← Zig.callMC (test_allocator_TestAllocator_oracleDenies i45 i14 p1)
          match ← ((do
            if i46 then (do
              pure (.br47 true))
            else (do
              let i50 ← pure (i12)
              let i51 ← Zig.callMC (test_allocator_TestAllocator_overBudget i50 p1)
              pure (.br47 i51))) : Zig.CM Tgt test_allocator_TestAllocator_allocLocals test_allocator_TestAllocator_allocExit) with
          | .br47 v47 => (do
            if v47 then (do
              pure (.ret none))
            else (do
              pure .br44))
          | e => pure e) : Zig.CM Tgt test_allocator_TestAllocator_allocLocals test_allocator_TestAllocator_allocExit) with
        | .br44 => (do
          match ← ((do
            match ← ((do
              let i58 ← (if (⟨some 2, 0⟩ : Zig.Ptr) == (⟨some 2, 0⟩ : Zig.Ptr) then (do Zig.callC (heap_PageAllocator_alloc (← Zig.callMC Zig.undefPtr) p1 p2 p3)) else if (⟨some 2, 0⟩ : Zig.Ptr) == (⟨some 6, 0⟩ : Zig.Ptr) then (do Zig.callC (test_allocator_TestAllocator_alloc (← Zig.callMC Zig.undefPtr) p1 p2 p3)) else throw .illegal)
              pure (.br57 i58)) : Zig.CM Tgt test_allocator_TestAllocator_allocLocals test_allocator_TestAllocator_allocExit) with
            | .br57 v57 => (do
              let i60 ← Zig.callRC (Zig.optPtrIsSome v57)
              if i60 then (do
                let i62 ← Zig.optPayload v57
                pure (.br56 i62))
              else (do
                throw (.site test_allocator_TestAllocator_allocLocals 64 .panic)))
            | e => pure e) : Zig.CM Tgt test_allocator_TestAllocator_allocLocals test_allocator_TestAllocator_allocExit) with
          | .br56 v56 => (do
            match ← ((do
              let i67 ← Zig.callMC (Zig.ptrProject i12 (·.add 80))
              let i68 ← pure v56
              let i69 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
              let i70 ← pure (⟨i68, i69⟩ : Zig.Slice)
              let i71 ← Zig.callC (array_list_Aligned___u8_null_append i67 ({ ptr := (← Zig.callMC Zig.undefPtr), vtable := (⟨some 1, 0⟩ : Zig.Ptr) } : mem_Allocator) i70)
              let i72 ← pure (Zig.isNonErr i71)
              if i72 then (do
                pure .br66)
              else (do
                let _i75 ← Zig.callRC (Zig.unwrapErr i71)
                throw (.site test_allocator_TestAllocator_allocLocals 76 .panic))) : Zig.CM Tgt test_allocator_TestAllocator_allocLocals test_allocator_TestAllocator_allocExit) with
            | .br66 => (do
              let i78 ← pure (some v56)
              pure (.ret i78))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt test_allocator_TestAllocator_allocLocals test_allocator_TestAllocator_allocExit).run' (default : test_allocator_TestAllocator_allocLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic
partial_fixpoint

def mem_Allocator_allocBytesAligned__anon_caf344927cea (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  Zig.ConcM.liftMem Zig.tick
  let e ← ((do
    match ← ((do
      let i4 ← pure (p1)
      let i5 ← pure (i4 == (0 : BitVec 64))
      if i5 then (do
        pure (.ret (.ok (⟨none, 18446744073709551608⟩ : Zig.Ptr) : Except Zig.ErrName (Zig.Ptr))))
      else (do
        pure .br3)) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_caf344927ceaLocals mem_Allocator_allocBytesAligned__anon_caf344927ceaExit) with
    | .br3 => (do
      match ← ((do
        match ← ((do
          let i11 ← pure ((p0).vtable)
          let i12 ← pure i11
          let i13 ← Zig.load (Zig.Ptr) 8 i12
          let i14 ← pure ((p0).ptr)
          let i15 ← (if i13 == (⟨some 2, 0⟩ : Zig.Ptr) then Zig.callC (heap_PageAllocator_alloc i14 p1 mem_Alignment.«8» p2) else if i13 == (⟨some 6, 0⟩ : Zig.Ptr) then Zig.callC (test_allocator_TestAllocator_alloc i14 p1 mem_Alignment.«8» p2) else throw .illegal)
          pure (.br10 i15)) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_caf344927ceaLocals mem_Allocator_allocBytesAligned__anon_caf344927ceaExit) with
        | .br10 v10 => (do
          let i17 ← Zig.callRC (Zig.optPtrIsSome v10)
          if i17 then (do
            let i19 ← Zig.optPayload v10
            pure (.br9 i19))
          else (do
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Ptr)))))
        | e => pure e) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_caf344927ceaLocals mem_Allocator_allocBytesAligned__anon_caf344927ceaExit) with
      | .br9 v9 => (do
        let i22 ← pure v9
        let i23 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
        let i24 ← pure (⟨i22, i23⟩ : Zig.Slice)
        let _i25 ← pure i24.len
        let _i26 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i24.ptr i24.len none)
        let i27 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr v9)))
        let i28 ← pure (i27 &&& (7 : BitVec 64))
        let i29 ← pure (i28 == (0 : BitVec 64))
        match ← ((do
          if i29 then (do
            pure .br30)
          else (do
            throw (.site mem_Allocator_allocBytesAligned__anon_caf344927ceaLocals 33 .panic))) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_caf344927ceaLocals mem_Allocator_allocBytesAligned__anon_caf344927ceaExit) with
        | .br30 => (do
          let i35 ← Zig.callMC (Zig.checkAlign 8 v9 >>= fun _ => pure v9)
          let i36 ← pure ((.ok i35) : Except Zig.ErrName (Zig.Ptr))
          pure (.ret i36))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_caf344927ceaLocals mem_Allocator_allocBytesAligned__anon_caf344927ceaExit).run' (default : mem_Allocator_allocBytesAligned__anon_caf344927ceaLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic
partial_fixpoint

def mem_Allocator_allocWithSizeAndAlignment__anon_c04c6447b1c7 (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  Zig.ConcM.liftMem Zig.tick
  let e ← ((do
    match ← ((do
      let i4 ← Zig.callRC (math_mul__anon_44faaf286c79 (16 : BitVec 64) p1)
      let i5 ← pure (Zig.isNonErr i4)
      if i5 then (do
        let i7 ← Zig.callRC (Zig.unwrapPayload i4)
        pure (.br3 i7))
      else (do
        let _i9 ← Zig.callRC (Zig.unwrapErr i4)
        pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Ptr))))) : Zig.CM Tgt mem_Allocator_allocWithSizeAndAlignment__anon_c04c6447b1c7Locals mem_Allocator_allocWithSizeAndAlignment__anon_c04c6447b1c7Exit) with
    | .br3 v3 => (do
      let i11 ← Zig.callC (mem_Allocator_allocBytesAligned__anon_caf344927cea p0 v3 p2)
      pure (.ret i11))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithSizeAndAlignment__anon_c04c6447b1c7Locals mem_Allocator_allocWithSizeAndAlignment__anon_c04c6447b1c7Exit).run' (default : mem_Allocator_allocWithSizeAndAlignment__anon_c04c6447b1c7Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic
partial_fixpoint

def mem_Allocator_alignedAlloc__anon_fc085d029304 (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  Zig.ConcM.liftMem Zig.tick
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    match ← ((do
      let i4 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_c04c6447b1c7 p0 p1 i2)
      match i4 with
      | .error _ => (do
        let i6 ← Zig.callRC (Zig.unwrapErr i4)
        let i7 ← pure ((.error i6) : Except Zig.ErrName (Zig.Slice))
        pure (.br3 i7))
      | .ok v5 => (do
        let i9 ← pure (v5)
        let i10 ← pure i9
        let i11 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
        let i12 ← pure (⟨i10, i11⟩ : Zig.Slice)
        let i13 ← pure ((.ok i12) : Except Zig.ErrName (Zig.Slice))
        pure (.br3 i13))) : Zig.CM Tgt mem_Allocator_alignedAlloc__anon_fc085d029304Locals mem_Allocator_alignedAlloc__anon_fc085d029304Exit) with
    | .br3 v3 => (do
      pure (.ret v3))
    | e => pure e) : Zig.CM Tgt mem_Allocator_alignedAlloc__anon_fc085d029304Locals mem_Allocator_alignedAlloc__anon_fc085d029304Exit).run' (default : mem_Allocator_alignedAlloc__anon_fc085d029304Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic
partial_fixpoint

def array_list_Aligned___u8_null_ensureTotalCapacityPrecise (p0 : Zig.Ptr) (p1 : mem_Allocator) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  Zig.ConcM.liftMem Zig.tick
  let e ← ((do
    let i3 ← Zig.callMC (Zig.ptrProject p0 (·.add 24))
    let i4 ← Zig.load (debug_SafetyLock) 8 i3
    let _i5 ← Zig.callRC (debug_SafetyLock_assertUnlocked i4)
    match ← ((do
      let i7 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i8 ← Zig.load (BitVec 64) 8 i7
      let i9 ← pure (i8)
      let i10 ← pure (p2)
      let i11 ← pure (Zig.ge false i9 i10)
      if i11 then (do
        pure (.ret (.ok () : Except Zig.ErrName (Unit))))
      else (do
        pure .br6)) : Zig.CM Tgt array_list_Aligned___u8_null_ensureTotalCapacityPreciseLocals array_list_Aligned___u8_null_ensureTotalCapacityPreciseExit) with
    | .br6 => (do
      let i15 ← Zig.load (array_list_Aligned___u8_null) 8 p0
      let i16 ← Zig.callMC (array_list_Aligned___u8_null_allocatedSlice i15)
      match ← ((do
        let i18 ← Zig.callC (mem_Allocator_remap__anon_7981c78b2520 p1 i16 p2)
        let i19 ← Zig.callRC (Zig.optPtrIsSome (i18.map (·.ptr)))
        if i19 then (do
          let i21 ← Zig.optPayload i18
          let _i23 ← modify (fun s => { s with local22 := i21 })
          let i25 ← pure p0
          let i26 ← pure i25
          let i28 ← pure (((← get).local22).ptr)
          let _i29 ← Zig.store (α := Zig.Ptr) 8 i26 i28
          let i30 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
          let i32 ← pure (((← get).local22).len)
          let _i33 ← Zig.store (α := BitVec 64) 8 i30 i32
          pure .br17)
        else (do
          let i35 ← Zig.callC (mem_Allocator_alignedAlloc__anon_fc085d029304 p1 p2)
          match i35 with
          | .error _ => (do
            let i37 ← Zig.callRC (Zig.unwrapErr i35)
            let i38 ← pure ((.error i37) : Except Zig.ErrName (Unit))
            pure (.ret i38))
          | .ok v36 => (do
            let _i41 ← modify (fun s => { s with local40 := v36 })
            let i43 ← pure p0
            let i44 ← Zig.callMC (Zig.ptrProject i43 (·.add 8))
            let i45 ← Zig.load (BitVec 64) 8 i44
            let i46 ← pure ((← get).local40)
            let i47 ← pure i46.ptr
            let i48 ← pure i47
            let i49 ← Zig.sub false i45 (0 : BitVec 64) (safe := false)
            let i50 ← pure i46.len
            let i51 ← pure (Zig.le false i45 i50)
            match ← ((do
              if i51 then (do
                pure .br52)
              else (do
                throw (.site array_list_Aligned___u8_null_ensureTotalCapacityPreciseLocals 55 .outOfBounds))) : Zig.CM Tgt array_list_Aligned___u8_null_ensureTotalCapacityPreciseLocals array_list_Aligned___u8_null_ensureTotalCapacityPreciseExit) with
            | .br52 => (do
              let i57 ← Zig.callMC (Zig.checkSliceEnd i46.len (0 : BitVec 64) i49 0 >>= fun _ => pure (⟨i48, i49⟩ : Zig.Slice))
              let i58 ← pure p0
              let i59 ← Zig.load (Zig.Slice) 8 i58
              let i60 ← pure i57.len
              let i61 ← pure i59.len
              let i62 ← pure (i60 == i61)
              match ← ((do
                if i62 then (do
                  pure .br63)
                else (do
                  throw (.site array_list_Aligned___u8_null_ensureTotalCapacityPreciseLocals 66 .panic))) : Zig.CM Tgt array_list_Aligned___u8_null_ensureTotalCapacityPreciseLocals array_list_Aligned___u8_null_ensureTotalCapacityPreciseExit) with
              | .br63 => (do
                let i68 ← pure i59.ptr
                let i69 ← pure i57.ptr
                let i70 ← Zig.callMC (Zig.ptrProject i68 (·.elem 16 i60))
                let i71 ← Zig.callMC (Zig.ptrProject i69 (·.elem 16 i60))
                let i72 ← Zig.callMC (Zig.ptrLe i70 i69)
                let i73 ← Zig.callMC (Zig.ptrLe i71 i68)
                let i74 ← pure (i72 || i73)
                match ← ((do
                  if i74 then (do
                    pure .br75)
                  else (do
                    throw (.site array_list_Aligned___u8_null_ensureTotalCapacityPreciseLocals 78 .panic))) : Zig.CM Tgt array_list_Aligned___u8_null_ensureTotalCapacityPreciseLocals array_list_Aligned___u8_null_ensureTotalCapacityPreciseExit) with
                | .br75 => (do
                  let _i80 ← Zig.callMC (Zig.memcpy 16 8 8 i57.ptr i68 i57.len i59.len)
                  let _i81 ← Zig.callC (mem_Allocator_free__anon_bdf55bf76821 p1 i16)
                  let i82 ← pure p0
                  let i83 ← pure i82
                  let i85 ← pure (((← get).local40).ptr)
                  let i86 ← pure (i85)
                  let _i87 ← Zig.store (α := Zig.Ptr) 8 i83 i86
                  let i88 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
                  let i90 ← pure (((← get).local40).len)
                  let _i91 ← Zig.store (α := BitVec 64) 8 i88 i90
                  pure .br17)
                | e => pure e)
              | e => pure e)
            | e => pure e))) : Zig.CM Tgt array_list_Aligned___u8_null_ensureTotalCapacityPreciseLocals array_list_Aligned___u8_null_ensureTotalCapacityPreciseExit) with
      | .br17 => (do
        pure (.ret (.ok () : Except Zig.ErrName (Unit))))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt array_list_Aligned___u8_null_ensureTotalCapacityPreciseLocals array_list_Aligned___u8_null_ensureTotalCapacityPreciseExit).run' (default : array_list_Aligned___u8_null_ensureTotalCapacityPreciseLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic
partial_fixpoint

def array_list_Aligned___u8_null_ensureTotalCapacity (p0 : Zig.Ptr) (p1 : mem_Allocator) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  Zig.ConcM.liftMem Zig.tick
  let e ← ((do
    match ← ((do
      let i4 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
      let i5 ← Zig.load (BitVec 64) 8 i4
      let i6 ← pure (i5)
      let i7 ← pure (p2)
      let i8 ← pure (Zig.ge false i6 i7)
      if i8 then (do
        pure (.ret (.ok () : Except Zig.ErrName (Unit))))
      else (do
        pure .br3)) : Zig.CM Tgt array_list_Aligned___u8_null_ensureTotalCapacityLocals array_list_Aligned___u8_null_ensureTotalCapacityExit) with
    | .br3 => (do
      let i12 ← Zig.callRC (array_list_Aligned___u8_null_growCapacity p2)
      let i13 ← Zig.callC (array_list_Aligned___u8_null_ensureTotalCapacityPrecise p0 p1 i12)
      pure (.ret i13))
    | e => pure e) : Zig.CM Tgt array_list_Aligned___u8_null_ensureTotalCapacityLocals array_list_Aligned___u8_null_ensureTotalCapacityExit).run' (default : array_list_Aligned___u8_null_ensureTotalCapacityLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic
partial_fixpoint

def array_list_Aligned___u8_null_addOne (p0 : Zig.Ptr) (p1 : mem_Allocator) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  Zig.ConcM.liftMem Zig.tick
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.callMC (Zig.ptrProject i2 (·.add 8))
    let i4 ← Zig.load (BitVec 64) 8 i3
    let i5 ← Zig.add false i4 (1 : BitVec 64)
    let i6 ← Zig.callC (array_list_Aligned___u8_null_ensureTotalCapacity p0 p1 i5)
    match i6 with
    | .error _ => (do
      let i8 ← Zig.callRC (Zig.unwrapErr i6)
      let i9 ← pure ((.error i8) : Except Zig.ErrName (Zig.Ptr))
      pure (.ret i9))
    | .ok _v7 => (do
      let i11 ← Zig.callMC (array_list_Aligned___u8_null_addOneAssumeCapacity p0)
      let i12 ← pure ((.ok i11) : Except Zig.ErrName (Zig.Ptr))
      pure (.ret i12))) : Zig.CM Tgt array_list_Aligned___u8_null_addOneLocals array_list_Aligned___u8_null_addOneExit).run' (default : array_list_Aligned___u8_null_addOneLocals)
  match e with
  | .ret v => pure v
partial_fixpoint

def array_list_Aligned___u8_null_append (p0 : Zig.Ptr) (p1 : mem_Allocator) (p2 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  Zig.ConcM.liftMem Zig.tick
  let e ← ((do
    let i3 ← Zig.callC (array_list_Aligned___u8_null_addOne p0 p1)
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callRC (Zig.unwrapErr i3)
      let i6 ← pure ((.error i5) : Except Zig.ErrName (Unit))
      pure (.ret i6))
    | .ok v4 => (do
      let _i8 ← Zig.store (α := Zig.Slice) 8 v4 p2
      pure (.ret (.ok () : Except Zig.ErrName (Unit))))) : Zig.CM Tgt array_list_Aligned___u8_null_appendLocals array_list_Aligned___u8_null_appendExit).run' (default : array_list_Aligned___u8_null_appendLocals)
  match e with
  | .ret v => pure v
partial_fixpoint

end

attribute [zig_run] test_allocator_TestAllocator_alloc.eq_def mem_Allocator_allocBytesAligned__anon_caf344927cea.eq_def mem_Allocator_allocWithSizeAndAlignment__anon_c04c6447b1c7.eq_def mem_Allocator_alignedAlloc__anon_fc085d029304.eq_def array_list_Aligned___u8_null_ensureTotalCapacityPrecise.eq_def array_list_Aligned___u8_null_ensureTotalCapacity.eq_def array_list_Aligned___u8_null_addOne.eq_def array_list_Aligned___u8_null_append.eq_def

structure allocLocals where
  deriving Inhabited

inductive allocExit where
  | ret (v : Option (Zig.Ptr))

def alloc (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) (p3 : mem_Alignment) (p4 : BitVec 64) : Zig.ConcM Tgt (Option (Zig.Ptr)) := do
  let e ← ((do
    let i5 ← (if p0 == (⟨some 2, 0⟩ : Zig.Ptr) then Zig.callC (heap_PageAllocator_alloc p1 p2 p3 p4) else if p0 == (⟨some 6, 0⟩ : Zig.Ptr) then Zig.callC (test_allocator_TestAllocator_alloc p1 p2 p3 p4) else throw .illegal)
    pure (.ret i5)) : Zig.CM Tgt allocLocals allocExit).run' (default : allocLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] alloc

structure freeLocals where
  deriving Inhabited

inductive freeExit where
  | ret

def free (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : Zig.Slice) (p3 : mem_Alignment) (p4 : BitVec 64) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i5 ← (if p0 == (⟨some 5, 0⟩ : Zig.Ptr) then Zig.callC (heap_PageAllocator_free p1 p2 p3 p4) else if p0 == (⟨some 9, 0⟩ : Zig.Ptr) then Zig.callC (test_allocator_TestAllocator_free p1 p2 p3 p4) else throw .illegal)
    pure .ret) : Zig.CM Tgt freeLocals freeExit).run' (default : freeLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] free

structure test_allocator_TestAllocator_allocatorLocals where
  local1 : mem_Allocator
  deriving Inhabited

inductive test_allocator_TestAllocator_allocatorExit where
  | ret (v : mem_Allocator)

def test_allocator_TestAllocator_allocator (p0 : Zig.Ptr) : Zig.MemM (mem_Allocator) := do
  let e ← ((do
    let i3 ← pure (p0)
    let _i4 ← modify (fun s => { s with local1 := { s.local1 with ptr := i3 } })
    let _i6 ← modify (fun s => { s with local1 := { s.local1 with vtable := (⟨some 12, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM test_allocator_TestAllocator_allocatorLocals test_allocator_TestAllocator_allocatorExit).run' (default : test_allocator_TestAllocator_allocatorLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] test_allocator_TestAllocator_allocator

structure initLocals where
  deriving Inhabited

inductive initExit where
  | ret (v : mem_Allocator)

def init (p0 : Zig.Ptr) (p1 : Option (BitVec 64)) (p2 : Zig.Slice) (p3 : BitVec 64) (p4 : Zig.Slice) (p5 : Option (BitVec 64)) : Zig.MemM (mem_Allocator) := do
  let e ← ((do
    let i6 ← pure p0
    let _i7 ← Zig.store (α := Option (BitVec 64)) 8 i6 p1
    let i8 ← Zig.callM (Zig.ptrProject p0 (·.add 16))
    let _i9 ← Zig.store (α := Zig.Slice) 8 i8 p2
    let i10 ← Zig.callM (Zig.ptrProject p0 (·.add 32))
    let _i11 ← Zig.store (α := BitVec 64) 8 i10 p3
    let i12 ← Zig.callM (Zig.ptrProject p0 (·.add 40))
    let _i13 ← Zig.store (α := Zig.Slice) 8 i12 p4
    let i14 ← Zig.callM (Zig.ptrProject p0 (·.add 56))
    let _i15 ← Zig.store (α := Option (BitVec 64)) 8 i14 p5
    let i16 ← Zig.callM (Zig.ptrProject p0 (·.add 72))
    let _i17 ← Zig.store (α := BitVec 64) 8 i16 (0 : BitVec 64)
    let i18 ← Zig.callM (Zig.ptrProject p0 (·.add 80))
    let _i19 ← Zig.store (α := array_list_Aligned___u8_null) 8 i18 ({ items := (⟨(⟨some 10, 0⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice), capacity := (0 : BitVec 64), pointer_stability := ({ state := debug_SafetyLock_State__enum_1.unlocked } : debug_SafetyLock) } : array_list_Aligned___u8_null)
    let i20 ← Zig.callM (test_allocator_TestAllocator_allocator p0)
    pure (.ret i20)) : Zig.MM initLocals initExit).run' (default : initLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] init

structure liveLocals where
  deriving Inhabited

inductive liveExit where
  | ret (v : BitVec 64)

def live (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrProject p0 (·.add 80))
    let i2 ← pure i1
    let i3 ← Zig.callM (Zig.ptrProject i2 (·.add 8))
    let i4 ← Zig.load (BitVec 64) 8 i3
    pure (.ret i4)) : Zig.MM liveLocals liveExit).run' (default : liveLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] live

structure remapLocals where
  deriving Inhabited

inductive remapExit where
  | ret (v : Option (Zig.Ptr))

def remap (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : Zig.Slice) (p3 : mem_Alignment) (p4 : BitVec 64) (p5 : BitVec 64) : Zig.ConcM Tgt (Option (Zig.Ptr)) := do
  let e ← ((do
    let i6 ← (if p0 == (⟨some 4, 0⟩ : Zig.Ptr) then Zig.callC (heap_PageAllocator_remap p1 p2 p3 p4 p5) else if p0 == (⟨some 8, 0⟩ : Zig.Ptr) then Zig.callMC (test_allocator_TestAllocator_remap p1 p2 p3 p4 p5) else throw .illegal)
    pure (.ret i6)) : Zig.CM Tgt remapLocals remapExit).run' (default : remapLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] remap

structure heap_PageAllocator_resizeLocals where
  deriving Inhabited

inductive heap_PageAllocator_resizeExit where
  | ret (v : Bool)

def heap_PageAllocator_resize (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) (p4 : BitVec 64) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    let i5 ← Zig.callC (heap_PageAllocator_realloc p1 p2 p3 false)
    let i6 ← Zig.callRC (Zig.optPtrIsSome i5)
    pure (.ret i6)) : Zig.CM Tgt heap_PageAllocator_resizeLocals heap_PageAllocator_resizeExit).run' (default : heap_PageAllocator_resizeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] heap_PageAllocator_resize

structure test_allocator_TestAllocator_resizeLocals where
  deriving Inhabited

inductive test_allocator_TestAllocator_resizeExit where
  | ret (v : Bool)

def test_allocator_TestAllocator_resize (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) (p4 : BitVec 64) : Zig.MemM (Bool) := do
  let e ← ((do
    pure (.ret false)) : Zig.MM test_allocator_TestAllocator_resizeLocals test_allocator_TestAllocator_resizeExit).run' (default : test_allocator_TestAllocator_resizeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] test_allocator_TestAllocator_resize

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch : Tgt → Zig.ConcM Tgt Unit :=
  fun t => nomatch t

attribute [zig_run] dispatch

end DiffTest.ListsEnvironment