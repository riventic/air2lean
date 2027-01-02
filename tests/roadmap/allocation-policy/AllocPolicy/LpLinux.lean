-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace AllocPolicy.LpLinux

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

structure lists_lists_Node where
  val : BitVec 32
  next : Option (Zig.Ptr)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc lists_lists_Node :=
  Zig.Enc.record 16 8 (fun (v : lists_lists_Node) => (v.val, v.next)) (fun t => ({ val := t.1, next := t.2 } : lists_lists_Node)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Option (Zig.Ptr)))))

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

structure array_list_Aligned_u32_null where
  items : Zig.Slice
  capacity : BitVec 64
  pointer_stability : debug_SafetyLock
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc array_list_Aligned_u32_null :=
  Zig.Enc.record 32 8 (fun (v : array_list_Aligned_u32_null) => (v.items, v.capacity, v.pointer_stability)) (fun t => ({ items := t.1, capacity := t.2.1, pointer_stability := t.2.2 } : array_list_Aligned_u32_null)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Slice)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (debug_SafetyLock)))))

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["OutOfMemory", "WriteFailed", "ConcurrencyUnavailable", "Canceled", "InputOutput", "SystemResources", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "WouldBlock", "AccessDenied", "LockViolation", "Unexpected", "EndOfStream", "DiskQuota", "FileTooBig", "NoSpaceLeft", "DeviceBusy", "PermissionDenied", "BrokenPipe", "NotOpenForWriting", "NoDevice", "FileBusy", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "Unseekable", "Unimplemented", "CorruptedData", "ReadFailed", "NotTerminalDevice", "NonResizable", "LockedMemoryLimitExceeded", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "Unsupported", "Overflow", "InvalidDebugInfo", "MissingDebugInfo", "UnsupportedDebugInfo", "StreamTooLong", "NoSymtab", "NoStrtab", "BadSymtab", "TruncatedElfFile", "InvalidCompressedSection", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfClass", "InvalidElfEndian", "MemoryMappingNotSupported", "CrcMismatch", "MappingAlreadyExists", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "InvalidCharacter", "UnsupportedAddrSize", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidOperand", "InvalidRegister", "UnsupportedRegister", "UnsupportedDwarfVersion", "UnsupportedAugmentation", "IncompatibleRegisterSize", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "WindowTooSmall", "Closed", "ParseFailed", "UnresolvedScope", "InvalidEnd", "Incomplete", "NonCanonical", "InvalidDnsPacket", "InvalidHostName", "SectionOversize", "ThreadQuotaExceeded", "SizeTooSmall", "InvalidSyscallParameters"]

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
  -- 6: a constant
  (Zig.Enc.encode ((#v[] : Vector (BitVec 32) 0) : Vector (BitVec 32) 0), 4, .constGlobal),
  -- 7: a constant
  (Zig.Enc.encode ((#v[] : Vector (BitVec 32) 0) : Vector (BitVec 32) 0), 4, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. The program reads arbitrary words: query `k` of a run answers `arbitrary[k]` (`Mem.arbitrary`). -/
def mem0 (σ : Zig.Placement) (arbitrary : Array (BitVec 64)) : Zig.Mem := { Zig.Mem.ofGlobals σ globals0 with arbitrary }

/-- The spawn targets of the program. -/
inductive Tgt where

structure array_list_Aligned_u32_null_growCapacityLocals where
  deriving Inhabited

inductive array_list_Aligned_u32_null_growCapacityExit where
  | ret (v : BitVec 64)

def array_list_Aligned_u32_null_growCapacity (p0 : BitVec 64) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.divTrunc false p0 (2 : BitVec 64)
    let i2 ← Zig.add false i1 (32 : BitVec 64)
    let i3 ← pure (Zig.addSat false p0 i2)
    pure (.ret i3)) : Zig.M array_list_Aligned_u32_null_growCapacityLocals array_list_Aligned_u32_null_growCapacityExit).run' (default : array_list_Aligned_u32_null_growCapacityLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] array_list_Aligned_u32_null_growCapacity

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

structure array_list_Aligned_u32_null_allocatedSliceLocals where
  local1 : array_list_Aligned_u32_null
  deriving Inhabited

inductive array_list_Aligned_u32_null_allocatedSliceExit where
  | ret (v : Zig.Slice)

def array_list_Aligned_u32_null_allocatedSlice (p0 : array_list_Aligned_u32_null) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i7 ← pure (((← get).local1).capacity)
    let i8 ← pure ((((← get).local1).items).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM array_list_Aligned_u32_null_allocatedSliceLocals array_list_Aligned_u32_null_allocatedSliceExit).run' (default : array_list_Aligned_u32_null_allocatedSliceLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] array_list_Aligned_u32_null_allocatedSlice

structure mem_absorbSentinel__anon_6f5b4b6f7cb0Locals where
  deriving Inhabited

inductive mem_absorbSentinel__anon_6f5b4b6f7cb0Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_6f5b4b6f7cb0 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    pure (.ret p0)) : Zig.MM mem_absorbSentinel__anon_6f5b4b6f7cb0Locals mem_absorbSentinel__anon_6f5b4b6f7cb0Exit).run' (default : mem_absorbSentinel__anon_6f5b4b6f7cb0Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_6f5b4b6f7cb0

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

structure mem_Allocator_free__anon_10fd68fdc68dLocals where
  deriving Inhabited

inductive mem_Allocator_free__anon_10fd68fdc68dExit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_10fd68fdc68d (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_6f5b4b6f7cb0 p1)
    let i3 ← pure i2.ptr
    let i4 ← pure i2.len
    let i5 ← Zig.mul false i4 (4 : BitVec 64) (safe := false)
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, i5⟩ : Zig.Slice)
    match ← ((do
      let i9 ← pure i7.len
      let i10 ← pure (i9)
      let i11 ← pure (i10 == (0 : BitVec 64))
      if i11 then (do
        pure .ret)
      else (do
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_10fd68fdc68dLocals mem_Allocator_free__anon_10fd68fdc68dExit) with
    | .br8 => (do
      let _i15 ← pure i7.len
      let _i16 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i7.ptr i7.len none)
      let i17 ← Zig.callRC (mem_Alignment_fromByteUnits (4 : BitVec 64))
      let i18 ← Zig.callMC Zig.returnAddress
      match ← ((do
        let i20 ← pure ((p0).vtable)
        let i21 ← Zig.callMC (Zig.ptrProject i20 (·.add 24))
        let i22 ← Zig.load (Zig.Ptr) 8 i21
        let i23 ← pure ((p0).ptr)
        let _i24 ← (if i22 == (⟨some 5, 0⟩ : Zig.Ptr) then Zig.callC (heap_PageAllocator_free i23 i7 i17 i18) else throw .illegal)
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_10fd68fdc68dLocals mem_Allocator_free__anon_10fd68fdc68dExit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_10fd68fdc68dLocals mem_Allocator_free__anon_10fd68fdc68dExit).run' (default : mem_Allocator_free__anon_10fd68fdc68dLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_10fd68fdc68d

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

structure mem_Allocator_remap__anon_fdce5ddbfdcfLocals where
  deriving Inhabited

inductive mem_Allocator_remap__anon_fdce5ddbfdcfExit where
  | ret (v : Option (Zig.Slice))
  | br3
  | br16
  | br29 (v : BitVec 64)
  | br40 (v : Option (Zig.Ptr))
  | br37 (v : Zig.Ptr)
  | br62
  | br69

def mem_Allocator_remap__anon_fdce5ddbfdcf (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Option (Zig.Slice)) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p2)
      let i5 ← pure (i4 == (0 : BitVec 64))
      if i5 then (do
        let _i7 ← Zig.callC (mem_Allocator_free__anon_10fd68fdc68d p0 p1)
        let i8 ← pure p1.ptr
        let i9 ← pure i8
        let i10 ← pure (i9)
        let _i11 ← pure p1.len
        let i12 ← pure (⟨i10, (0 : BitVec 64)⟩ : Zig.Slice)
        let i13 ← pure (some i12)
        pure (.ret i13))
      else (do
        pure .br3)) : Zig.CM Tgt mem_Allocator_remap__anon_fdce5ddbfdcfLocals mem_Allocator_remap__anon_fdce5ddbfdcfExit) with
    | .br3 => (do
      match ← ((do
        let i17 ← pure p1.len
        let i18 ← pure (i17)
        let i19 ← pure (i18 == (0 : BitVec 64))
        if i19 then (do
          pure (.ret none))
        else (do
          pure .br16)) : Zig.CM Tgt mem_Allocator_remap__anon_fdce5ddbfdcfLocals mem_Allocator_remap__anon_fdce5ddbfdcfExit) with
      | .br16 => (do
        let i23 ← Zig.callMC (mem_absorbSentinel__anon_6f5b4b6f7cb0 p1)
        let i24 ← pure i23.ptr
        let i25 ← pure i23.len
        let i26 ← Zig.mul false i25 (4 : BitVec 64) (safe := false)
        let i27 ← pure (i24)
        let i28 ← pure (⟨i27, i26⟩ : Zig.Slice)
        match ← ((do
          let i30 ← Zig.callRC (math_mul__anon_44faaf286c79 (4 : BitVec 64) p2)
          let i31 ← pure (Zig.isNonErr i30)
          if i31 then (do
            let i33 ← Zig.callRC (Zig.unwrapPayload i30)
            pure (.br29 i33))
          else (do
            let _i35 ← Zig.callRC (Zig.unwrapErr i30)
            pure (.ret none))) : Zig.CM Tgt mem_Allocator_remap__anon_fdce5ddbfdcfLocals mem_Allocator_remap__anon_fdce5ddbfdcfExit) with
        | .br29 v29 => (do
          match ← ((do
            let i38 ← Zig.callRC (mem_Alignment_fromByteUnits (4 : BitVec 64))
            let i39 ← Zig.callMC Zig.returnAddress
            match ← ((do
              let i41 ← pure ((p0).vtable)
              let i42 ← Zig.callMC (Zig.ptrProject i41 (·.add 16))
              let i43 ← Zig.load (Zig.Ptr) 8 i42
              let i44 ← pure ((p0).ptr)
              let i45 ← (if i43 == (⟨some 4, 0⟩ : Zig.Ptr) then Zig.callC (heap_PageAllocator_remap i44 i28 i38 v29 i39) else throw .illegal)
              pure (.br40 i45)) : Zig.CM Tgt mem_Allocator_remap__anon_fdce5ddbfdcfLocals mem_Allocator_remap__anon_fdce5ddbfdcfExit) with
            | .br40 v40 => (do
              let i47 ← Zig.callRC (Zig.optPtrIsSome v40)
              if i47 then (do
                let i49 ← Zig.optPayload v40
                pure (.br37 i49))
              else (do
                pure (.ret none)))
            | e => pure e) : Zig.CM Tgt mem_Allocator_remap__anon_fdce5ddbfdcfLocals mem_Allocator_remap__anon_fdce5ddbfdcfExit) with
          | .br37 v37 => (do
            let i52 ← pure v37
            let i53 ← Zig.sub false v29 (0 : BitVec 64) (safe := false)
            let i54 ← pure (⟨i52, i53⟩ : Zig.Slice)
            let i55 ← pure i54.ptr
            let i56 ← pure i54.len
            let i57 ← pure (i56 == (0 : BitVec 64))
            let i58 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i55)))
            let i59 ← pure (i58 &&& (3 : BitVec 64))
            let i60 ← pure (i59 == (0 : BitVec 64))
            let i61 ← pure (i57 || i60)
            match ← ((do
              if i61 then (do
                pure .br62)
              else (do
                throw (.site mem_Allocator_remap__anon_fdce5ddbfdcfLocals 65 .panic))) : Zig.CM Tgt mem_Allocator_remap__anon_fdce5ddbfdcfLocals mem_Allocator_remap__anon_fdce5ddbfdcfExit) with
            | .br62 => (do
              let i67 ← Zig.rem false i56 (4 : BitVec 64)
              let i68 ← pure (i67 == (0 : BitVec 64))
              match ← ((do
                if i68 then (do
                  pure .br69)
                else (do
                  throw (.site mem_Allocator_remap__anon_fdce5ddbfdcfLocals 72 .panic))) : Zig.CM Tgt mem_Allocator_remap__anon_fdce5ddbfdcfLocals mem_Allocator_remap__anon_fdce5ddbfdcfExit) with
              | .br69 => (do
                let i74 ← Zig.divExact false i56 (4 : BitVec 64)
                let i75 ← Zig.callMC (Zig.checkAlign 4 i55 >>= fun _ => pure (some i55))
                let i76 ← pure (i75.map fun q => (⟨q, i74⟩ : Zig.Slice))
                pure (.ret i76))
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_remap__anon_fdce5ddbfdcfLocals mem_Allocator_remap__anon_fdce5ddbfdcfExit).run' (default : mem_Allocator_remap__anon_fdce5ddbfdcfLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_remap__anon_fdce5ddbfdcf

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

structure mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals where
  deriving Inhabited

inductive mem_Allocator_allocBytesAligned__anon_c9141768de1aExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3
  | br10 (v : Option (Zig.Ptr))
  | br9 (v : Zig.Ptr)
  | br30

def mem_Allocator_allocBytesAligned__anon_c9141768de1a (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p1)
      let i5 ← pure (i4 == (0 : BitVec 64))
      if i5 then (do
        pure (.ret (.ok (⟨none, 18446744073709551612⟩ : Zig.Ptr) : Except Zig.ErrName (Zig.Ptr))))
      else (do
        pure .br3)) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals mem_Allocator_allocBytesAligned__anon_c9141768de1aExit) with
    | .br3 => (do
      match ← ((do
        match ← ((do
          let i11 ← pure ((p0).vtable)
          let i12 ← pure i11
          let i13 ← Zig.load (Zig.Ptr) 8 i12
          let i14 ← pure ((p0).ptr)
          let i15 ← (if i13 == (⟨some 2, 0⟩ : Zig.Ptr) then Zig.callC (heap_PageAllocator_alloc i14 p1 mem_Alignment.«4» p2) else throw .illegal)
          pure (.br10 i15)) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals mem_Allocator_allocBytesAligned__anon_c9141768de1aExit) with
        | .br10 v10 => (do
          let i17 ← Zig.callRC (Zig.optPtrIsSome v10)
          if i17 then (do
            let i19 ← Zig.optPayload v10
            pure (.br9 i19))
          else (do
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Ptr)))))
        | e => pure e) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals mem_Allocator_allocBytesAligned__anon_c9141768de1aExit) with
      | .br9 v9 => (do
        let i22 ← pure v9
        let i23 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
        let i24 ← pure (⟨i22, i23⟩ : Zig.Slice)
        let _i25 ← pure i24.len
        let _i26 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i24.ptr i24.len none)
        let i27 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr v9)))
        let i28 ← pure (i27 &&& (3 : BitVec 64))
        let i29 ← pure (i28 == (0 : BitVec 64))
        match ← ((do
          if i29 then (do
            pure .br30)
          else (do
            throw (.site mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals 33 .panic))) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals mem_Allocator_allocBytesAligned__anon_c9141768de1aExit) with
        | .br30 => (do
          let i35 ← Zig.callMC (Zig.checkAlign 4 v9 >>= fun _ => pure v9)
          let i36 ← pure ((.ok i35) : Except Zig.ErrName (Zig.Ptr))
          pure (.ret i36))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals mem_Allocator_allocBytesAligned__anon_c9141768de1aExit).run' (default : mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocBytesAligned__anon_c9141768de1a

structure mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810Locals where
  deriving Inhabited

inductive mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810Exit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3 (v : BitVec 64)

def mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810 (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      let i4 ← Zig.callRC (math_mul__anon_44faaf286c79 (4 : BitVec 64) p1)
      let i5 ← pure (Zig.isNonErr i4)
      if i5 then (do
        let i7 ← Zig.callRC (Zig.unwrapPayload i4)
        pure (.br3 i7))
      else (do
        let _i9 ← Zig.callRC (Zig.unwrapErr i4)
        pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Ptr))))) : Zig.CM Tgt mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810Locals mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810Exit) with
    | .br3 v3 => (do
      let i11 ← Zig.callC (mem_Allocator_allocBytesAligned__anon_c9141768de1a p0 v3 p2)
      pure (.ret i11))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810Locals mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810Exit).run' (default : mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810

structure mem_Allocator_alignedAlloc__anon_0b20c0554625Locals where
  deriving Inhabited

inductive mem_Allocator_alignedAlloc__anon_0b20c0554625Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br3 (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_alignedAlloc__anon_0b20c0554625 (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    match ← ((do
      let i4 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810 p0 p1 i2)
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
        pure (.br3 i13))) : Zig.CM Tgt mem_Allocator_alignedAlloc__anon_0b20c0554625Locals mem_Allocator_alignedAlloc__anon_0b20c0554625Exit) with
    | .br3 v3 => (do
      pure (.ret v3))
    | e => pure e) : Zig.CM Tgt mem_Allocator_alignedAlloc__anon_0b20c0554625Locals mem_Allocator_alignedAlloc__anon_0b20c0554625Exit).run' (default : mem_Allocator_alignedAlloc__anon_0b20c0554625Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_alignedAlloc__anon_0b20c0554625

structure array_list_Aligned_u32_null_ensureTotalCapacityPreciseLocals where
  local22 : Zig.Slice
  local40 : Zig.Slice
  deriving Inhabited

inductive array_list_Aligned_u32_null_ensureTotalCapacityPreciseExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br6
  | br17
  | br52
  | br63
  | br75

def array_list_Aligned_u32_null_ensureTotalCapacityPrecise (p0 : Zig.Ptr) (p1 : mem_Allocator) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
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
        pure .br6)) : Zig.CM Tgt array_list_Aligned_u32_null_ensureTotalCapacityPreciseLocals array_list_Aligned_u32_null_ensureTotalCapacityPreciseExit) with
    | .br6 => (do
      let i15 ← Zig.load (array_list_Aligned_u32_null) 8 p0
      let i16 ← Zig.callMC (array_list_Aligned_u32_null_allocatedSlice i15)
      match ← ((do
        let i18 ← Zig.callC (mem_Allocator_remap__anon_fdce5ddbfdcf p1 i16 p2)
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
          let i35 ← Zig.callC (mem_Allocator_alignedAlloc__anon_0b20c0554625 p1 p2)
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
                throw (.site array_list_Aligned_u32_null_ensureTotalCapacityPreciseLocals 55 .outOfBounds))) : Zig.CM Tgt array_list_Aligned_u32_null_ensureTotalCapacityPreciseLocals array_list_Aligned_u32_null_ensureTotalCapacityPreciseExit) with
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
                  throw (.site array_list_Aligned_u32_null_ensureTotalCapacityPreciseLocals 66 .panic))) : Zig.CM Tgt array_list_Aligned_u32_null_ensureTotalCapacityPreciseLocals array_list_Aligned_u32_null_ensureTotalCapacityPreciseExit) with
              | .br63 => (do
                let i68 ← pure i59.ptr
                let i69 ← pure i57.ptr
                let i70 ← Zig.callMC (Zig.ptrProject i68 (·.elem 4 i60))
                let i71 ← Zig.callMC (Zig.ptrProject i69 (·.elem 4 i60))
                let i72 ← Zig.callMC (Zig.ptrLe i70 i69)
                let i73 ← Zig.callMC (Zig.ptrLe i71 i68)
                let i74 ← pure (i72 || i73)
                match ← ((do
                  if i74 then (do
                    pure .br75)
                  else (do
                    throw (.site array_list_Aligned_u32_null_ensureTotalCapacityPreciseLocals 78 .panic))) : Zig.CM Tgt array_list_Aligned_u32_null_ensureTotalCapacityPreciseLocals array_list_Aligned_u32_null_ensureTotalCapacityPreciseExit) with
                | .br75 => (do
                  let _i80 ← Zig.callMC (Zig.memcpy 4 4 4 i57.ptr i68 i57.len i59.len)
                  let _i81 ← Zig.callC (mem_Allocator_free__anon_10fd68fdc68d p1 i16)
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
            | e => pure e))) : Zig.CM Tgt array_list_Aligned_u32_null_ensureTotalCapacityPreciseLocals array_list_Aligned_u32_null_ensureTotalCapacityPreciseExit) with
      | .br17 => (do
        pure (.ret (.ok () : Except Zig.ErrName (Unit))))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt array_list_Aligned_u32_null_ensureTotalCapacityPreciseLocals array_list_Aligned_u32_null_ensureTotalCapacityPreciseExit).run' (default : array_list_Aligned_u32_null_ensureTotalCapacityPreciseLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] array_list_Aligned_u32_null_ensureTotalCapacityPrecise

structure array_list_Aligned_u32_null_ensureTotalCapacityLocals where
  deriving Inhabited

inductive array_list_Aligned_u32_null_ensureTotalCapacityExit where
  | ret (v : Except Zig.ErrName (Unit))
  | br3

def array_list_Aligned_u32_null_ensureTotalCapacity (p0 : Zig.Ptr) (p1 : mem_Allocator) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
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
        pure .br3)) : Zig.CM Tgt array_list_Aligned_u32_null_ensureTotalCapacityLocals array_list_Aligned_u32_null_ensureTotalCapacityExit) with
    | .br3 => (do
      let i12 ← Zig.callRC (array_list_Aligned_u32_null_growCapacity p2)
      let i13 ← Zig.callC (array_list_Aligned_u32_null_ensureTotalCapacityPrecise p0 p1 i12)
      pure (.ret i13))
    | e => pure e) : Zig.CM Tgt array_list_Aligned_u32_null_ensureTotalCapacityLocals array_list_Aligned_u32_null_ensureTotalCapacityExit).run' (default : array_list_Aligned_u32_null_ensureTotalCapacityLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] array_list_Aligned_u32_null_ensureTotalCapacity

structure array_list_Aligned_u32_null_addOneAssumeCapacityLocals where
  deriving Inhabited

inductive array_list_Aligned_u32_null_addOneAssumeCapacityExit where
  | ret (v : Zig.Ptr)
  | br23

def array_list_Aligned_u32_null_addOneAssumeCapacity (p0 : Zig.Ptr) : Zig.MemM (Zig.Ptr) := do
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
        throw (.site array_list_Aligned_u32_null_addOneAssumeCapacityLocals 26 .outOfBounds))) : Zig.MM array_list_Aligned_u32_null_addOneAssumeCapacityLocals array_list_Aligned_u32_null_addOneAssumeCapacityExit) with
    | .br23 => (do
      let i28 ← Zig.callM (Zig.checkIndex i20.len i19) >>= fun _ => Zig.callM (Zig.ptrProject i20.ptr (·.elem 4 i19))
      pure (.ret i28))
    | e => pure e) : Zig.MM array_list_Aligned_u32_null_addOneAssumeCapacityLocals array_list_Aligned_u32_null_addOneAssumeCapacityExit).run' (default : array_list_Aligned_u32_null_addOneAssumeCapacityLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] array_list_Aligned_u32_null_addOneAssumeCapacity

structure array_list_Aligned_u32_null_addOneLocals where
  deriving Inhabited

inductive array_list_Aligned_u32_null_addOneExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))

def array_list_Aligned_u32_null_addOne (p0 : Zig.Ptr) (p1 : mem_Allocator) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.callMC (Zig.ptrProject i2 (·.add 8))
    let i4 ← Zig.load (BitVec 64) 8 i3
    let i5 ← Zig.add false i4 (1 : BitVec 64)
    let i6 ← Zig.callC (array_list_Aligned_u32_null_ensureTotalCapacity p0 p1 i5)
    match i6 with
    | .error _ => (do
      let i8 ← Zig.callRC (Zig.unwrapErr i6)
      let i9 ← pure ((.error i8) : Except Zig.ErrName (Zig.Ptr))
      pure (.ret i9))
    | .ok _v7 => (do
      let i11 ← Zig.callMC (array_list_Aligned_u32_null_addOneAssumeCapacity p0)
      let i12 ← pure ((.ok i11) : Except Zig.ErrName (Zig.Ptr))
      pure (.ret i12))) : Zig.CM Tgt array_list_Aligned_u32_null_addOneLocals array_list_Aligned_u32_null_addOneExit).run' (default : array_list_Aligned_u32_null_addOneLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] array_list_Aligned_u32_null_addOne

structure array_list_Aligned_u32_null_appendLocals where
  deriving Inhabited

inductive array_list_Aligned_u32_null_appendExit where
  | ret (v : Except Zig.ErrName (Unit))

def array_list_Aligned_u32_null_append (p0 : Zig.Ptr) (p1 : mem_Allocator) (p2 : BitVec 32) : Zig.ConcM Tgt (Except Zig.ErrName (Unit)) := do
  let e ← ((do
    let i3 ← Zig.callC (array_list_Aligned_u32_null_addOne p0 p1)
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callRC (Zig.unwrapErr i3)
      let i6 ← pure ((.error i5) : Except Zig.ErrName (Unit))
      pure (.ret i6))
    | .ok v4 => (do
      let _i8 ← Zig.store (α := BitVec 32) 4 v4 p2
      pure (.ret (.ok () : Except Zig.ErrName (Unit))))) : Zig.CM Tgt array_list_Aligned_u32_null_appendLocals array_list_Aligned_u32_null_appendExit).run' (default : array_list_Aligned_u32_null_appendLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] array_list_Aligned_u32_null_append

structure array_list_Aligned_u32_null_clearAndFreeLocals where
  deriving Inhabited

inductive array_list_Aligned_u32_null_clearAndFreeExit where
  | ret

def array_list_Aligned_u32_null_clearAndFree (p0 : Zig.Ptr) (p1 : mem_Allocator) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (Zig.ptrProject p0 (·.add 24))
    let i3 ← Zig.load (debug_SafetyLock) 8 i2
    let _i4 ← Zig.callRC (debug_SafetyLock_assertUnlocked i3)
    let i5 ← Zig.load (array_list_Aligned_u32_null) 8 p0
    let i6 ← Zig.callMC (array_list_Aligned_u32_null_allocatedSlice i5)
    let _i7 ← Zig.callC (mem_Allocator_free__anon_10fd68fdc68d p1 i6)
    let i8 ← pure p0
    let i9 ← Zig.callMC (Zig.ptrProject i8 (·.add 8))
    let _i10 ← Zig.store (α := BitVec 64) 8 i9 (0 : BitVec 64)
    let i11 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let _i12 ← Zig.store (α := BitVec 64) 8 i11 (0 : BitVec 64)
    pure .ret) : Zig.CM Tgt array_list_Aligned_u32_null_clearAndFreeLocals array_list_Aligned_u32_null_clearAndFreeExit).run' (default : array_list_Aligned_u32_null_clearAndFreeLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] array_list_Aligned_u32_null_clearAndFree

structure array_list_Aligned_u32_null_deinitLocals where
  deriving Inhabited

inductive array_list_Aligned_u32_null_deinitExit where
  | ret

def array_list_Aligned_u32_null_deinit (p0 : Zig.Ptr) (p1 : mem_Allocator) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (Zig.ptrProject p0 (·.add 24))
    let i3 ← Zig.load (debug_SafetyLock) 8 i2
    let _i4 ← Zig.callRC (debug_SafetyLock_assertUnlocked i3)
    let i5 ← Zig.load (array_list_Aligned_u32_null) 8 p0
    let i6 ← Zig.callMC (array_list_Aligned_u32_null_allocatedSlice i5)
    let _i7 ← Zig.callC (mem_Allocator_free__anon_10fd68fdc68d p1 i6)
    let _i8 ← Zig.storeUndef (array_list_Aligned_u32_null) 8 p0
    pure .ret) : Zig.CM Tgt array_list_Aligned_u32_null_deinitLocals array_list_Aligned_u32_null_deinitExit).run' (default : array_list_Aligned_u32_null_deinitLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] array_list_Aligned_u32_null_deinit

structure array_list_Aligned_u32_null_toOwnedSliceLocals where
  deriving Inhabited

inductive array_list_Aligned_u32_null_toOwnedSliceExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br7
  | br32
  | br44

def array_list_Aligned_u32_null_toOwnedSlice (p0 : Zig.Ptr) (p1 : mem_Allocator) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.load (array_list_Aligned_u32_null) 8 p0
    let i3 ← Zig.callMC (array_list_Aligned_u32_null_allocatedSlice i2)
    let i4 ← Zig.callMC (Zig.ptrProject p0 (·.add 24))
    let i5 ← Zig.load (debug_SafetyLock) 8 i4
    let _i6 ← Zig.callRC (debug_SafetyLock_assertUnlocked i5)
    match ← ((do
      let i8 ← pure p0
      let i9 ← Zig.callMC (Zig.ptrProject i8 (·.add 8))
      let i10 ← Zig.load (BitVec 64) 8 i9
      let i11 ← Zig.callC (mem_Allocator_remap__anon_fdce5ddbfdcf p1 i3 i10)
      let i12 ← Zig.callRC (Zig.optPtrIsSome (i11.map (·.ptr)))
      if i12 then (do
        let i14 ← Zig.optPayload i11
        let _i15 ← Zig.store (α := array_list_Aligned_u32_null) 8 p0 ({ items := (⟨(⟨some 6, 0⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice), capacity := (0 : BitVec 64), pointer_stability := ({ state := debug_SafetyLock_State__enum_1.unlocked } : debug_SafetyLock) } : array_list_Aligned_u32_null)
        let i16 ← pure ((.ok i14) : Except Zig.ErrName (Zig.Slice))
        pure (.ret i16))
      else (do
        pure .br7)) : Zig.CM Tgt array_list_Aligned_u32_null_toOwnedSliceLocals array_list_Aligned_u32_null_toOwnedSliceExit) with
    | .br7 => (do
      let i19 ← pure p0
      let i20 ← Zig.callMC (Zig.ptrProject i19 (·.add 8))
      let i21 ← Zig.load (BitVec 64) 8 i20
      let i22 ← Zig.callC (mem_Allocator_alignedAlloc__anon_0b20c0554625 p1 i21)
      match i22 with
      | .error _ => (do
        let i24 ← Zig.callRC (Zig.unwrapErr i22)
        let i25 ← pure ((.error i24) : Except Zig.ErrName (Zig.Slice))
        pure (.ret i25))
      | .ok v23 => (do
        let i27 ← pure p0
        let i28 ← Zig.load (Zig.Slice) 8 i27
        let i29 ← pure v23.len
        let i30 ← pure i28.len
        let i31 ← pure (i29 == i30)
        match ← ((do
          if i31 then (do
            pure .br32)
          else (do
            throw (.site array_list_Aligned_u32_null_toOwnedSliceLocals 35 .panic))) : Zig.CM Tgt array_list_Aligned_u32_null_toOwnedSliceLocals array_list_Aligned_u32_null_toOwnedSliceExit) with
        | .br32 => (do
          let i37 ← pure i28.ptr
          let i38 ← pure v23.ptr
          let i39 ← Zig.callMC (Zig.ptrProject i37 (·.elem 4 i29))
          let i40 ← Zig.callMC (Zig.ptrProject i38 (·.elem 4 i29))
          let i41 ← Zig.callMC (Zig.ptrLe i39 i38)
          let i42 ← Zig.callMC (Zig.ptrLe i40 i37)
          let i43 ← pure (i41 || i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site array_list_Aligned_u32_null_toOwnedSliceLocals 47 .panic))) : Zig.CM Tgt array_list_Aligned_u32_null_toOwnedSliceLocals array_list_Aligned_u32_null_toOwnedSliceExit) with
          | .br44 => (do
            let _i49 ← Zig.callMC (Zig.memcpy 4 4 4 v23.ptr i37 v23.len i28.len)
            let _i50 ← Zig.callC (array_list_Aligned_u32_null_clearAndFree p0 p1)
            let i51 ← pure (v23)
            let i52 ← pure ((.ok i51) : Except Zig.ErrName (Zig.Slice))
            pure (.ret i52))
          | e => pure e)
        | e => pure e))
    | e => pure e) : Zig.CM Tgt array_list_Aligned_u32_null_toOwnedSliceLocals array_list_Aligned_u32_null_toOwnedSliceExit).run' (default : array_list_Aligned_u32_null_toOwnedSliceLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] array_list_Aligned_u32_null_toOwnedSlice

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

structure mem_Allocator_allocBytesAligned__anon_0618802aa46aLocals where
  deriving Inhabited

inductive mem_Allocator_allocBytesAligned__anon_0618802aa46aExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3
  | br10 (v : Option (Zig.Ptr))
  | br9 (v : Zig.Ptr)

def mem_Allocator_allocBytesAligned__anon_0618802aa46a (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p1)
      let i5 ← pure (i4 == (0 : BitVec 64))
      if i5 then (do
        pure (.ret (.ok (⟨none, 18446744073709551615⟩ : Zig.Ptr) : Except Zig.ErrName (Zig.Ptr))))
      else (do
        pure .br3)) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_0618802aa46aLocals mem_Allocator_allocBytesAligned__anon_0618802aa46aExit) with
    | .br3 => (do
      match ← ((do
        match ← ((do
          let i11 ← pure ((p0).vtable)
          let i12 ← pure i11
          let i13 ← Zig.load (Zig.Ptr) 8 i12
          let i14 ← pure ((p0).ptr)
          let i15 ← (if i13 == (⟨some 2, 0⟩ : Zig.Ptr) then Zig.callC (heap_PageAllocator_alloc i14 p1 mem_Alignment.«1» p2) else throw .illegal)
          pure (.br10 i15)) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_0618802aa46aLocals mem_Allocator_allocBytesAligned__anon_0618802aa46aExit) with
        | .br10 v10 => (do
          let i17 ← Zig.callRC (Zig.optPtrIsSome v10)
          if i17 then (do
            let i19 ← Zig.optPayload v10
            pure (.br9 i19))
          else (do
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Ptr)))))
        | e => pure e) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_0618802aa46aLocals mem_Allocator_allocBytesAligned__anon_0618802aa46aExit) with
      | .br9 v9 => (do
        let i22 ← pure v9
        let i23 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
        let i24 ← pure (⟨i22, i23⟩ : Zig.Slice)
        let _i25 ← pure i24.len
        let _i26 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i24.ptr i24.len none)
        let i27 ← pure (v9)
        let i28 ← pure ((.ok i27) : Except Zig.ErrName (Zig.Ptr))
        pure (.ret i28))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_0618802aa46aLocals mem_Allocator_allocBytesAligned__anon_0618802aa46aExit).run' (default : mem_Allocator_allocBytesAligned__anon_0618802aa46aLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocBytesAligned__anon_0618802aa46a

structure mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43Locals where
  deriving Inhabited

inductive mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43Exit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3 (v : BitVec 64)

def mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43 (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      let i4 ← Zig.callRC (math_mul__anon_44faaf286c79 (1 : BitVec 64) p1)
      let i5 ← pure (Zig.isNonErr i4)
      if i5 then (do
        let i7 ← Zig.callRC (Zig.unwrapPayload i4)
        pure (.br3 i7))
      else (do
        let _i9 ← Zig.callRC (Zig.unwrapErr i4)
        pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Ptr))))) : Zig.CM Tgt mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43Locals mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43Exit) with
    | .br3 v3 => (do
      let i11 ← Zig.callC (mem_Allocator_allocBytesAligned__anon_0618802aa46a p0 v3 p2)
      pure (.ret i11))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43Locals mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43Exit).run' (default : mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43

structure mem_Allocator_alloc__anon_a8254a5f2b74Locals where
  local14 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_alloc__anon_a8254a5f2b74Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br3 (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_alloc__anon_a8254a5f2b74 (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s14 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    match ← ((do
      let i4 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43 p0 p1 i2)
      match i4 with
      | .error _ => (do
        let i6 ← Zig.callRC (Zig.unwrapErr i4)
        let i7 ← pure ((.error i6) : Except Zig.ErrName (Zig.Slice))
        pure (.br3 i7))
      | .ok v5 => (do
        let i9 ← pure v5
        let i10 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
        let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
        let i12 ← pure ((.ok i11) : Except Zig.ErrName (Zig.Slice))
        pure (.br3 i12))) : Zig.CM Tgt mem_Allocator_alloc__anon_a8254a5f2b74Locals mem_Allocator_alloc__anon_a8254a5f2b74Exit) with
    | .br3 v3 => (do
      let i14 ← pure (← get).local14
      let _i15 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i14 v3)
      let i16 ← pure (i14)
      let i17 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i16)
      pure (.ret i17))
    | e => pure e) : Zig.CM Tgt mem_Allocator_alloc__anon_a8254a5f2b74Locals mem_Allocator_alloc__anon_a8254a5f2b74Exit).run' { (default : mem_Allocator_alloc__anon_a8254a5f2b74Locals) with local14 := s14 }
  Zig.free s14
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_alloc__anon_a8254a5f2b74

structure mem_Allocator_dupe__anon_63991a21d32cLocals where
  deriving Inhabited

inductive mem_Allocator_dupe__anon_63991a21d32cExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br11
  | br23

def mem_Allocator_dupe__anon_63991a21d32c (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← pure p1.len
    let i3 ← Zig.callC (mem_Allocator_alloc__anon_a8254a5f2b74 p0 i2)
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callRC (Zig.unwrapErr i3)
      let i6 ← pure ((.error i5) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i6))
    | .ok v4 => (do
      let i8 ← pure v4.len
      let i9 ← pure p1.len
      let i10 ← pure (i8 == i9)
      match ← ((do
        if i10 then (do
          pure .br11)
        else (do
          throw (.site mem_Allocator_dupe__anon_63991a21d32cLocals 14 .panic))) : Zig.CM Tgt mem_Allocator_dupe__anon_63991a21d32cLocals mem_Allocator_dupe__anon_63991a21d32cExit) with
      | .br11 => (do
        let i16 ← pure p1.ptr
        let i17 ← pure v4.ptr
        let i18 ← Zig.callMC (Zig.ptrProject i16 (·.elem 1 i8))
        let i19 ← Zig.callMC (Zig.ptrProject i17 (·.elem 1 i8))
        let i20 ← Zig.callMC (Zig.ptrLe i18 i17)
        let i21 ← Zig.callMC (Zig.ptrLe i19 i16)
        let i22 ← pure (i20 || i21)
        match ← ((do
          if i22 then (do
            pure .br23)
          else (do
            throw (.site mem_Allocator_dupe__anon_63991a21d32cLocals 26 .panic))) : Zig.CM Tgt mem_Allocator_dupe__anon_63991a21d32cLocals mem_Allocator_dupe__anon_63991a21d32cExit) with
        | .br23 => (do
          let _i28 ← Zig.callMC (Zig.memcpy 1 1 1 v4.ptr i16 v4.len p1.len)
          let i29 ← pure ((.ok v4) : Except Zig.ErrName (Zig.Slice))
          pure (.ret i29))
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt mem_Allocator_dupe__anon_63991a21d32cLocals mem_Allocator_dupe__anon_63991a21d32cExit).run' (default : mem_Allocator_dupe__anon_63991a21d32cLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_dupe__anon_63991a21d32c

structure lists_lists_dupeLocals where
  deriving Inhabited

inductive lists_lists_dupeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def lists_lists_dupe (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_dupe__anon_63991a21d32c p0 p1)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt lists_lists_dupeLocals lists_lists_dupeExit).run' (default : lists_lists_dupeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] lists_lists_dupe

structure mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals where
  deriving Inhabited

inductive mem_Allocator_dupeSentinel__anon_294b7c9823bdExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br15
  | br24
  | br36
  | br45
  | br59
  | br67

def mem_Allocator_dupeSentinel__anon_294b7c9823bd (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← pure p1.len
    let i3 ← Zig.add false i2 (1 : BitVec 64)
    let i4 ← Zig.callC (mem_Allocator_alloc__anon_a8254a5f2b74 p0 i3)
    match i4 with
    | .error _ => (do
      let i6 ← Zig.callRC (Zig.unwrapErr i4)
      let i7 ← pure ((.error i6) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i7))
    | .ok v5 => (do
      let i9 ← pure p1.len
      let i10 ← pure v5.ptr
      let i11 ← pure i10
      let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
      let i13 ← pure v5.len
      let i14 ← pure (Zig.le false i9 i13)
      match ← ((do
        if i14 then (do
          pure .br15)
        else (do
          throw (.site mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals 18 .outOfBounds))) : Zig.CM Tgt mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals mem_Allocator_dupeSentinel__anon_294b7c9823bdExit) with
      | .br15 => (do
        let i20 ← Zig.callMC (Zig.checkSliceEnd v5.len (0 : BitVec 64) i12 0 >>= fun _ => pure (⟨i11, i12⟩ : Zig.Slice))
        let i21 ← pure i20.len
        let i22 ← pure p1.len
        let i23 ← pure (i21 == i22)
        match ← ((do
          if i23 then (do
            pure .br24)
          else (do
            throw (.site mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals 27 .panic))) : Zig.CM Tgt mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals mem_Allocator_dupeSentinel__anon_294b7c9823bdExit) with
        | .br24 => (do
          let i29 ← pure p1.ptr
          let i30 ← pure i20.ptr
          let i31 ← Zig.callMC (Zig.ptrProject i29 (·.elem 1 i21))
          let i32 ← Zig.callMC (Zig.ptrProject i30 (·.elem 1 i21))
          let i33 ← Zig.callMC (Zig.ptrLe i31 i30)
          let i34 ← Zig.callMC (Zig.ptrLe i32 i29)
          let i35 ← pure (i33 || i34)
          match ← ((do
            if i35 then (do
              pure .br36)
            else (do
              throw (.site mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals 39 .panic))) : Zig.CM Tgt mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals mem_Allocator_dupeSentinel__anon_294b7c9823bdExit) with
          | .br36 => (do
            let _i41 ← Zig.callMC (Zig.memcpy 1 1 1 i20.ptr i29 i20.len p1.len)
            let i42 ← pure p1.len
            let i43 ← pure v5.len
            let i44 ← pure (Zig.lt false i42 i43)
            match ← ((do
              if i44 then (do
                pure .br45)
              else (do
                throw (.site mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals 48 .outOfBounds))) : Zig.CM Tgt mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals mem_Allocator_dupeSentinel__anon_294b7c9823bdExit) with
            | .br45 => (do
              let i50 ← Zig.callMC (Zig.checkIndex v5.len i42) >>= fun _ => Zig.callMC (Zig.ptrProject v5.ptr (·.elem 1 i42))
              let _i51 ← Zig.store (α := BitVec 8) 1 i50 (0 : BitVec 8)
              let i52 ← pure p1.len
              let i53 ← pure v5.ptr
              let i54 ← pure i53
              let i55 ← Zig.sub false i52 (0 : BitVec 64) (safe := false)
              let i56 ← pure v5.len
              let i57 ← Zig.add false i52 (1 : BitVec 64)
              let i58 ← pure (Zig.le false i57 i56)
              match ← ((do
                if i58 then (do
                  pure .br59)
                else (do
                  throw (.site mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals 62 .outOfBounds))) : Zig.CM Tgt mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals mem_Allocator_dupeSentinel__anon_294b7c9823bdExit) with
              | .br59 => (do
                let i64 ← Zig.callMC (Zig.checkSliceEnd v5.len (0 : BitVec 64) i55 1 >>= fun _ => pure (⟨i54, i55⟩ : Zig.Slice))
                let i65 ← Zig.callMC (Zig.checkSentinelIndex i64.len i55 >>= fun _ => Zig.load (BitVec 8) 1 (i64.ptr.elem 1 i55))
                let i66 ← pure ((0 : BitVec 8) == i65)
                match ← ((do
                  if i66 then (do
                    pure .br67)
                  else (do
                    throw (.site mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals 70 .panic))) : Zig.CM Tgt mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals mem_Allocator_dupeSentinel__anon_294b7c9823bdExit) with
                | .br67 => (do
                  let i72 ← pure ((.ok i64) : Except Zig.ErrName (Zig.Slice))
                  pure (.ret i72))
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals mem_Allocator_dupeSentinel__anon_294b7c9823bdExit).run' (default : mem_Allocator_dupeSentinel__anon_294b7c9823bdLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_dupeSentinel__anon_294b7c9823bd

structure mem_absorbSentinel__anon_2445b0d558b2Locals where
  local1 : Zig.Slice
  deriving Inhabited

inductive mem_absorbSentinel__anon_2445b0d558b2Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_2445b0d558b2 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i6 ← pure (((← get).local1).len)
    let i7 ← Zig.add false i6 (1 : BitVec 64)
    let i8 ← pure (((← get).local1).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM mem_absorbSentinel__anon_2445b0d558b2Locals mem_absorbSentinel__anon_2445b0d558b2Exit).run' (default : mem_absorbSentinel__anon_2445b0d558b2Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_2445b0d558b2

structure mem_Allocator_free__anon_0ba161b45e0aLocals where
  deriving Inhabited

inductive mem_Allocator_free__anon_0ba161b45e0aExit where
  | ret
  | br4
  | br15

def mem_Allocator_free__anon_0ba161b45e0a (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_2445b0d558b2 p1)
    let i3 ← pure (i2)
    match ← ((do
      let i5 ← pure i3.len
      let i6 ← pure (i5)
      let i7 ← pure (i6 == (0 : BitVec 64))
      if i7 then (do
        pure .ret)
      else (do
        pure .br4)) : Zig.CM Tgt mem_Allocator_free__anon_0ba161b45e0aLocals mem_Allocator_free__anon_0ba161b45e0aExit) with
    | .br4 => (do
      let _i11 ← pure i3.len
      let _i12 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i3.ptr i3.len none)
      let i13 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
      let i14 ← Zig.callMC Zig.returnAddress
      match ← ((do
        let i16 ← pure ((p0).vtable)
        let i17 ← Zig.callMC (Zig.ptrProject i16 (·.add 24))
        let i18 ← Zig.load (Zig.Ptr) 8 i17
        let i19 ← pure ((p0).ptr)
        let _i20 ← (if i18 == (⟨some 5, 0⟩ : Zig.Ptr) then Zig.callC (heap_PageAllocator_free i19 i3 i13 i14) else throw .illegal)
        pure .br15) : Zig.CM Tgt mem_Allocator_free__anon_0ba161b45e0aLocals mem_Allocator_free__anon_0ba161b45e0aExit) with
      | .br15 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_0ba161b45e0aLocals mem_Allocator_free__anon_0ba161b45e0aExit).run' (default : mem_Allocator_free__anon_0ba161b45e0aLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_0ba161b45e0a

structure lists_lists_dupeZLenLocals where
  n : BitVec 64
  deriving Inhabited

inductive lists_lists_dupeZLenExit where
  | ret (v : Except Zig.ErrName (BitVec 64))
  | br16
  | br12
  | br10
  | rep11

def lists_lists_dupeZLen.again11 : lists_lists_dupeZLenExit → Bool
  | .rep11 => true
  | _ => false

def lists_lists_dupeZLen.loop11 (i3 : Zig.Slice) : Zig.CM Tgt lists_lists_dupeZLenLocals lists_lists_dupeZLenExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i13 ← pure ((← get).n)
    let i14 ← pure i3.len
    let i15 ← pure (Zig.le false i13 i14)
    match ← ((do
      if i15 then (do
        pure .br16)
      else (do
        throw (.site lists_lists_dupeZLenLocals 19 .outOfBounds))) : Zig.CM Tgt lists_lists_dupeZLenLocals lists_lists_dupeZLenExit) with
    | .br16 => (do
      let i21 ← Zig.callMC (Zig.checkSentinelIndex i3.len i13 >>= fun _ => Zig.load (BitVec 8) 1 (i3.ptr.elem 1 i13))
      let i22 ← pure (i21 != (0 : BitVec 8))
      if i22 then (do
        let i24 ← pure ((← get).n)
        let i25 ← Zig.add false i24 (1 : BitVec 64)
        let _i26 ← modify (fun s => { s with n := i25 })
        pure .br12)
      else (do
        pure .br10))
    | e => pure e) : Zig.CM Tgt lists_lists_dupeZLenLocals lists_lists_dupeZLenExit) with
  | .br12 => (do
    pure .rep11)
  | e => pure e

def lists_lists_dupeZLen (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 64)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_dupeSentinel__anon_294b7c9823bd p0 p1)
    match i2 with
    | .error _ => (do
      let i4 ← Zig.callRC (Zig.unwrapErr i2)
      let i5 ← pure (i4)
      let i6 ← pure ((.error i5) : Except Zig.ErrName (BitVec 64))
      pure (.ret i6))
    | .ok v3 => (do
      let _i9 ← modify (fun s => { s with n := (0 : BitVec 64) })
      match ← ((do
        Zig.loop (lists_lists_dupeZLen.loop11 v3) lists_lists_dupeZLen.again11) : Zig.CM Tgt lists_lists_dupeZLenLocals lists_lists_dupeZLenExit) with
      | .br10 => (do
        let i30 ← pure ((← get).n)
        let _i31 ← Zig.callC (mem_Allocator_free__anon_0ba161b45e0a p0 v3)
        let i32 ← pure ((.ok i30) : Except Zig.ErrName (BitVec 64))
        pure (.ret i32))
      | e => pure e)) : Zig.CM Tgt lists_lists_dupeZLenLocals lists_lists_dupeZLenExit).run' (default : lists_lists_dupeZLenLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] lists_lists_dupeZLen.loop11 lists_lists_dupeZLen

structure lists_lists_evensLocals where
  list : Zig.Ptr
  local4 : BitVec 64
  deriving Inhabited

inductive lists_lists_evensExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br16
  | br10
  | br7
  | rep8

def lists_lists_evens.again8 : lists_lists_evensExit → Bool
  | .rep8 => true
  | _ => false

def lists_lists_evens.loop8 (p0 : mem_Allocator) (p1 : Zig.Slice) (i2 : Zig.Ptr) (i6 : BitVec 64) : Zig.CM Tgt lists_lists_evensLocals lists_lists_evensExit := do
  Zig.callMC Zig.tick
  let i9 ← pure ((← get).local4)
  match ← ((do
    let i11 ← pure (i9)
    let i12 ← pure (i6)
    let i13 ← pure (Zig.lt false i11 i12)
    if i13 then (do
      let i15 ← Zig.callMC (Zig.checkIndex p1.len i9 >>= fun _ => Zig.load (BitVec 32) 4 (p1.ptr.elem 4 i9))
      match ← ((do
        let i17 ← Zig.rem false i15 (2 : BitVec 32)
        let i18 ← pure (i17 == (0 : BitVec 32))
        if i18 then (do
          let i20 ← Zig.callC (array_list_Aligned_u32_null_append i2 p0 i15)
          match i20 with
          | .error _ => (do
            let i22 ← Zig.callRC (Zig.unwrapErr i20)
            let _i23 ← Zig.callC (array_list_Aligned_u32_null_deinit i2 p0)
            let i24 ← pure (i22)
            let i25 ← pure ((.error i24) : Except Zig.ErrName (Zig.Slice))
            pure (.ret i25))
          | .ok _v21 => (do
            pure .br16))
        else (do
          pure .br16)) : Zig.CM Tgt lists_lists_evensLocals lists_lists_evensExit) with
      | .br16 => (do
        pure .br10)
      | e => pure e)
    else (do
      pure .br7)) : Zig.CM Tgt lists_lists_evensLocals lists_lists_evensExit) with
  | .br10 => (do
    let i31 ← Zig.add false i9 (1 : BitVec 64) (safe := false)
    let _i32 ← modify (fun s => { s with local4 := i31 })
    pure .rep8)
  | e => pure e

def lists_lists_evens (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s2 ← Zig.allocStack 32 8
  let e ← ((do
    let i2 ← pure (← get).list
    let _i3 ← Zig.store (α := array_list_Aligned_u32_null) 8 i2 ({ items := (⟨(⟨some 7, 0⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice), capacity := (0 : BitVec 64), pointer_stability := ({ state := debug_SafetyLock_State__enum_1.unlocked } : debug_SafetyLock) } : array_list_Aligned_u32_null)
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    let i6 ← pure p1.len
    match ← ((do
      Zig.loop (lists_lists_evens.loop8 p0 p1 i2 i6) lists_lists_evens.again8) : Zig.CM Tgt lists_lists_evensLocals lists_lists_evensExit) with
    | .br7 => (do
      let i34 ← Zig.callC (array_list_Aligned_u32_null_toOwnedSlice i2 p0)
      let i35 ← pure (Zig.isNonErr i34)
      if i35 then (do
        let i37 ← pure (i34)
        pure (.ret i37))
      else (do
        let _i39 ← Zig.callC (array_list_Aligned_u32_null_deinit i2 p0)
        let i40 ← pure (i34)
        pure (.ret i40)))
    | e => pure e) : Zig.CM Tgt lists_lists_evensLocals lists_lists_evensExit).run' { (default : lists_lists_evensLocals) with list := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] lists_lists_evens.loop8 lists_lists_evens

structure mem_Allocator_destroy__anon_b6a2c3375a24Locals where
  deriving Inhabited

inductive mem_Allocator_destroy__anon_b6a2c3375a24Exit where
  | ret
  | br8

def mem_Allocator_destroy__anon_b6a2c3375a24 (p0 : mem_Allocator) (p1 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← pure (p1)
    let i3 ← pure i2
    let i4 ← pure (i3)
    let i5 ← pure (⟨i4, (16 : BitVec 64)⟩ : Zig.Slice)
    let i6 ← Zig.callRC (mem_Alignment_fromByteUnits (8 : BitVec 64))
    let i7 ← Zig.callMC Zig.returnAddress
    match ← ((do
      let i9 ← pure ((p0).vtable)
      let i10 ← Zig.callMC (Zig.ptrProject i9 (·.add 24))
      let i11 ← Zig.load (Zig.Ptr) 8 i10
      let i12 ← pure ((p0).ptr)
      let _i13 ← (if i11 == (⟨some 5, 0⟩ : Zig.Ptr) then Zig.callC (heap_PageAllocator_free i12 i5 i6 i7) else throw .illegal)
      pure .br8) : Zig.CM Tgt mem_Allocator_destroy__anon_b6a2c3375a24Locals mem_Allocator_destroy__anon_b6a2c3375a24Exit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt mem_Allocator_destroy__anon_b6a2c3375a24Locals mem_Allocator_destroy__anon_b6a2c3375a24Exit).run' (default : mem_Allocator_destroy__anon_b6a2c3375a24Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_destroy__anon_b6a2c3375a24

structure lists_lists_freeAllLocals where
  p : Option (Zig.Ptr)
  deriving Inhabited

inductive lists_lists_freeAllExit where
  | ret
  | br6
  | br4
  | rep5

def lists_lists_freeAll.again5 : lists_lists_freeAllExit → Bool
  | .rep5 => true
  | _ => false

def lists_lists_freeAll.loop5 (p0 : mem_Allocator) : Zig.CM Tgt lists_lists_freeAllLocals lists_lists_freeAllExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i7 ← pure ((← get).p)
    let i8 ← Zig.callRC (Zig.optPtrIsSome i7)
    if i8 then (do
      let i10 ← Zig.optPayload i7
      let i11 ← pure i10
      let i12 ← Zig.load (Option (Zig.Ptr)) 8 i11
      let _i13 ← modify (fun s => { s with p := i12 })
      let _i14 ← Zig.callC (mem_Allocator_destroy__anon_b6a2c3375a24 p0 i10)
      pure .br6)
    else (do
      pure .br4)) : Zig.CM Tgt lists_lists_freeAllLocals lists_lists_freeAllExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def lists_lists_freeAll (p0 : mem_Allocator) (p1 : Option (Zig.Ptr)) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with p := p1 })
    match ← ((do
      Zig.loop (lists_lists_freeAll.loop5 p0) lists_lists_freeAll.again5) : Zig.CM Tgt lists_lists_freeAllLocals lists_lists_freeAllExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt lists_lists_freeAllLocals lists_lists_freeAllExit).run' (default : lists_lists_freeAllLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] lists_lists_freeAll.loop5 lists_lists_freeAll

structure mem_Allocator_allocBytesAligned__anon_caf344927ceaLocals where
  deriving Inhabited

inductive mem_Allocator_allocBytesAligned__anon_caf344927ceaExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3
  | br10 (v : Option (Zig.Ptr))
  | br9 (v : Zig.Ptr)
  | br30

def mem_Allocator_allocBytesAligned__anon_caf344927cea (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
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
          let i15 ← (if i13 == (⟨some 2, 0⟩ : Zig.Ptr) then Zig.callC (heap_PageAllocator_alloc i14 p1 mem_Alignment.«8» p2) else throw .illegal)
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

attribute [zig_run] mem_Allocator_allocBytesAligned__anon_caf344927cea

structure mem_Allocator_create__anon_9bf2249c9e8cLocals where
  local11 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_create__anon_9bf2249c9e8cExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br2 (v : Except Zig.ErrName (Zig.Ptr))

def mem_Allocator_create__anon_9bf2249c9e8c (p0 : mem_Allocator) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let s11 ← Zig.allocStack 16 8
  let e ← ((do
    let i1 ← Zig.callMC Zig.returnAddress
    match ← ((do
      let i3 ← Zig.callC (mem_Allocator_allocBytesAligned__anon_caf344927cea p0 (16 : BitVec 64) i1)
      match i3 with
      | .error _ => (do
        let i5 ← Zig.callRC (Zig.unwrapErr i3)
        let i6 ← pure ((.error i5) : Except Zig.ErrName (Zig.Ptr))
        pure (.br2 i6))
      | .ok v4 => (do
        let i8 ← pure (v4)
        let i9 ← pure ((.ok i8) : Except Zig.ErrName (Zig.Ptr))
        pure (.br2 i9))) : Zig.CM Tgt mem_Allocator_create__anon_9bf2249c9e8cLocals mem_Allocator_create__anon_9bf2249c9e8cExit) with
    | .br2 v2 => (do
      let i11 ← pure (← get).local11
      let _i12 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Ptr)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Ptr))); Zig.store (α := Except Zig.ErrName (Zig.Ptr)) 8 i11 v2)
      let i13 ← pure (i11)
      let i14 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Ptr)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Ptr))); Zig.load (Except Zig.ErrName (Zig.Ptr)) 8 i13)
      pure (.ret i14))
    | e => pure e) : Zig.CM Tgt mem_Allocator_create__anon_9bf2249c9e8cLocals mem_Allocator_create__anon_9bf2249c9e8cExit).run' { (default : mem_Allocator_create__anon_9bf2249c9e8cLocals) with local11 := s11 }
  Zig.free s11
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_create__anon_9bf2249c9e8c

structure lists_lists_pushLocals where
  deriving Inhabited

inductive lists_lists_pushExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))

def lists_lists_push (p0 : mem_Allocator) (p1 : Option (Zig.Ptr)) (p2 : BitVec 32) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    let i3 ← Zig.callC (mem_Allocator_create__anon_9bf2249c9e8c p0)
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callRC (Zig.unwrapErr i3)
      let i6 ← pure (i5)
      let i7 ← pure ((.error i6) : Except Zig.ErrName (Zig.Ptr))
      pure (.ret i7))
    | .ok v4 => (do
      let i9 ← Zig.callMC (Zig.ptrProject v4 (·.add 8))
      let _i10 ← Zig.store (α := BitVec 32) 4 i9 p2
      let i11 ← pure v4
      let _i12 ← Zig.store (α := Option (Zig.Ptr)) 8 i11 p1
      let i13 ← pure ((.ok v4) : Except Zig.ErrName (Zig.Ptr))
      pure (.ret i13))) : Zig.CM Tgt lists_lists_pushLocals lists_lists_pushExit).run' (default : lists_lists_pushLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] lists_lists_push

structure lists_lists_reverseLocals where
  prev : Option (Zig.Ptr)
  cur : Option (Zig.Ptr)
  deriving Inhabited

inductive lists_lists_reverseExit where
  | ret (v : Option (Zig.Ptr))
  | br7
  | br5
  | rep6

def lists_lists_reverse.again6 : lists_lists_reverseExit → Bool
  | .rep6 => true
  | _ => false

def lists_lists_reverse.loop6  : Zig.MM lists_lists_reverseLocals lists_lists_reverseExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i8 ← pure ((← get).cur)
    let i9 ← Zig.callR (Zig.optPtrIsSome i8)
    if i9 then (do
      let i11 ← Zig.optPayload i8
      let i12 ← pure i11
      let i13 ← Zig.load (Option (Zig.Ptr)) 8 i12
      let _i14 ← modify (fun s => { s with cur := i13 })
      let i15 ← pure i11
      let i16 ← pure ((← get).prev)
      let _i17 ← Zig.store (α := Option (Zig.Ptr)) 8 i15 i16
      let i18 ← pure (some i11)
      let _i19 ← modify (fun s => { s with prev := i18 })
      pure .br7)
    else (do
      pure .br5)) : Zig.MM lists_lists_reverseLocals lists_lists_reverseExit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

def lists_lists_reverse (p0 : Option (Zig.Ptr)) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with prev := none })
    let _i4 ← modify (fun s => { s with cur := p0 })
    match ← ((do
      Zig.loop (lists_lists_reverse.loop6 ) lists_lists_reverse.again6) : Zig.MM lists_lists_reverseLocals lists_lists_reverseExit) with
    | .br5 => (do
      let i23 ← pure ((← get).prev)
      pure (.ret i23))
    | e => pure e) : Zig.MM lists_lists_reverseLocals lists_lists_reverseExit).run' (default : lists_lists_reverseLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] lists_lists_reverse.loop6 lists_lists_reverse

structure lists_lists_sumLocals where
  s : BitVec 64
  p : Option (Zig.Ptr)
  deriving Inhabited

inductive lists_lists_sumExit where
  | ret (v : BitVec 64)
  | br7
  | br5
  | rep6

def lists_lists_sum.again6 : lists_lists_sumExit → Bool
  | .rep6 => true
  | _ => false

def lists_lists_sum.loop6  : Zig.MM lists_lists_sumLocals lists_lists_sumExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i8 ← pure ((← get).p)
    let i9 ← Zig.callR (Zig.optPtrIsSome i8)
    if i9 then (do
      let i11 ← Zig.optPayload i8
      let i12 ← pure ((← get).s)
      let i13 ← Zig.callM (Zig.ptrProject i11 (·.add 8))
      let i14 ← Zig.load (BitVec 32) 4 i13
      let i15 ← Zig.intCast false false 64 i14 (safe := false)
      let i16 ← Zig.add false i12 i15
      let _i17 ← modify (fun s => { s with s := i16 })
      let i18 ← pure i11
      let i19 ← Zig.load (Option (Zig.Ptr)) 8 i18
      let i20 ← pure (i19)
      let _i21 ← modify (fun s => { s with p := i20 })
      pure .br7)
    else (do
      pure .br5)) : Zig.MM lists_lists_sumLocals lists_lists_sumExit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

def lists_lists_sum (p0 : Option (Zig.Ptr)) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with s := (0 : BitVec 64) })
    let _i4 ← modify (fun s => { s with p := p0 })
    match ← ((do
      Zig.loop (lists_lists_sum.loop6 ) lists_lists_sum.again6) : Zig.MM lists_lists_sumLocals lists_lists_sumExit) with
    | .br5 => (do
      let i25 ← pure ((← get).s)
      pure (.ret i25))
    | e => pure e) : Zig.MM lists_lists_sumLocals lists_lists_sumExit).run' (default : lists_lists_sumLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] lists_lists_sum.loop6 lists_lists_sum

structure lists_lists_listSumLocals where
  head : Option (Zig.Ptr)
  local4 : BitVec 64
  deriving Inhabited

inductive lists_lists_listSumExit where
  | ret (v : Except Zig.ErrName (BitVec 64))
  | br10
  | br7
  | br35 (v : BitVec 64)
  | rep8

def lists_lists_listSum.again8 : lists_lists_listSumExit → Bool
  | .rep8 => true
  | _ => false

def lists_lists_listSum.loop8 (p0 : mem_Allocator) (p1 : Zig.Slice) (i6 : BitVec 64) : Zig.CM Tgt lists_lists_listSumLocals lists_lists_listSumExit := do
  Zig.callMC Zig.tick
  let i9 ← pure ((← get).local4)
  match ← ((do
    let i11 ← pure (i9)
    let i12 ← pure (i6)
    let i13 ← pure (Zig.lt false i11 i12)
    if i13 then (do
      let i15 ← Zig.callMC (Zig.checkIndex p1.len i9 >>= fun _ => Zig.load (BitVec 32) 4 (p1.ptr.elem 4 i9))
      let i16 ← pure ((← get).head)
      let i17 ← Zig.callC (lists_lists_push p0 i16 i15)
      match i17 with
      | .error _ => (do
        let i19 ← Zig.callRC (Zig.unwrapErr i17)
        let i20 ← pure ((← get).head)
        let _i21 ← Zig.callC (lists_lists_freeAll p0 i20)
        let i22 ← pure (i19)
        let i23 ← pure ((.error i22) : Except Zig.ErrName (BitVec 64))
        pure (.ret i23))
      | .ok v18 => (do
        let i25 ← pure (some v18)
        let _i26 ← modify (fun s => { s with head := i25 })
        pure .br10))
    else (do
      pure .br7)) : Zig.CM Tgt lists_lists_listSumLocals lists_lists_listSumExit) with
  | .br10 => (do
    let i29 ← Zig.add false i9 (1 : BitVec 64) (safe := false)
    let _i30 ← modify (fun s => { s with local4 := i29 })
    pure .rep8)
  | e => pure e

def lists_lists_listSum (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 64)) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with head := none })
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    let i6 ← pure p1.len
    match ← ((do
      Zig.loop (lists_lists_listSum.loop8 p0 p1 i6) lists_lists_listSum.again8) : Zig.CM Tgt lists_lists_listSumLocals lists_lists_listSumExit) with
    | .br7 => (do
      let i32 ← pure ((← get).head)
      let i33 ← Zig.callMC (lists_lists_reverse i32)
      let _i34 ← modify (fun s => { s with head := i33 })
      match ← ((do
        let i36 ← pure ((← get).head)
        let i37 ← Zig.callRC (Zig.optPtrIsSome i36)
        if i37 then (do
          let i39 ← Zig.optPayload i36
          let i40 ← Zig.callMC (Zig.ptrProject i39 (·.add 8))
          let i41 ← Zig.load (BitVec 32) 4 i40
          let i42 ← Zig.intCast false false 64 i41 (safe := false)
          pure (.br35 i42))
        else (do
          pure (.br35 (0 : BitVec 64)))) : Zig.CM Tgt lists_lists_listSumLocals lists_lists_listSumExit) with
      | .br35 v35 => (do
        let i45 ← pure (Zig.shl v35 (32 : BitVec 6))
        let i46 ← pure ((← get).head)
        let i47 ← pure (i46)
        let i48 ← Zig.callMC (lists_lists_sum i47)
        let i49 ← Zig.add false i45 i48
        let i50 ← pure ((← get).head)
        let _i51 ← Zig.callC (lists_lists_freeAll p0 i50)
        let i52 ← pure ((.ok i49) : Except Zig.ErrName (BitVec 64))
        pure (.ret i52))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt lists_lists_listSumLocals lists_lists_listSumExit).run' (default : lists_lists_listSumLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] lists_lists_listSum.loop8 lists_lists_listSum

structure mem_Allocator_alloc__anon_9d65d080a5efLocals where
  local15 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_alloc__anon_9d65d080a5efExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br3 (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_alloc__anon_9d65d080a5ef (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s15 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    match ← ((do
      let i4 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810 p0 p1 i2)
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
        pure (.br3 i13))) : Zig.CM Tgt mem_Allocator_alloc__anon_9d65d080a5efLocals mem_Allocator_alloc__anon_9d65d080a5efExit) with
    | .br3 v3 => (do
      let i15 ← pure (← get).local15
      let _i16 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i15 v3)
      let i17 ← pure (i15)
      let i18 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i17)
      pure (.ret i18))
    | e => pure e) : Zig.CM Tgt mem_Allocator_alloc__anon_9d65d080a5efLocals mem_Allocator_alloc__anon_9d65d080a5efExit).run' { (default : mem_Allocator_alloc__anon_9d65d080a5efLocals) with local15 := s15 }
  Zig.free s15
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_alloc__anon_9d65d080a5ef

structure lists_lists_sumRangeLocals where
  local8 : BitVec 64
  s : BitVec 64
  local29 : BitVec 64
  deriving Inhabited

inductive lists_lists_sumRangeExit where
  | ret (v : Except Zig.ErrName (BitVec 64))
  | br14
  | br11
  | br35
  | br32
  | rep12
  | rep33

def lists_lists_sumRange.again33 : lists_lists_sumRangeExit → Bool
  | .rep33 => true
  | _ => false

def lists_lists_sumRange.again12 : lists_lists_sumRangeExit → Bool
  | .rep12 => true
  | _ => false

def lists_lists_sumRange.loop33 (i3 : Zig.Slice) (i31 : BitVec 64) : Zig.CM Tgt lists_lists_sumRangeLocals lists_lists_sumRangeExit := do
  Zig.callMC Zig.tick
  let i34 ← pure ((← get).local29)
  match ← ((do
    let i36 ← pure (i34)
    let i37 ← pure (i31)
    let i38 ← pure (Zig.lt false i36 i37)
    if i38 then (do
      let i40 ← Zig.callMC (Zig.checkIndex i3.len i34 >>= fun _ => Zig.load (BitVec 32) 4 (i3.ptr.elem 4 i34))
      let i41 ← pure ((← get).s)
      let i42 ← Zig.intCast false false 64 i40 (safe := false)
      let i43 ← Zig.add false i41 i42
      let _i44 ← modify (fun s => { s with s := i43 })
      pure .br35)
    else (do
      pure .br32)) : Zig.CM Tgt lists_lists_sumRangeLocals lists_lists_sumRangeExit) with
  | .br35 => (do
    let i47 ← Zig.add false i34 (1 : BitVec 64) (safe := false)
    let _i48 ← modify (fun s => { s with local29 := i47 })
    pure .rep33)
  | e => pure e

def lists_lists_sumRange.loop12 (i3 : Zig.Slice) (i10 : BitVec 64) : Zig.CM Tgt lists_lists_sumRangeLocals lists_lists_sumRangeExit := do
  Zig.callMC Zig.tick
  let i13 ← pure ((← get).local8)
  match ← ((do
    let i15 ← pure (i13)
    let i16 ← pure (i10)
    let i17 ← pure (Zig.lt false i15 i16)
    if i17 then (do
      let i19 ← Zig.callMC (Zig.checkIndex i3.len i13) >>= fun _ => Zig.callMC (Zig.ptrProject i3.ptr (·.elem 4 i13))
      let i20 ← pure (Zig.trunc 32 i13)
      let _i21 ← Zig.store (α := BitVec 32) 4 i19 i20
      pure .br14)
    else (do
      pure .br11)) : Zig.CM Tgt lists_lists_sumRangeLocals lists_lists_sumRangeExit) with
  | .br14 => (do
    let i24 ← Zig.add false i13 (1 : BitVec 64) (safe := false)
    let _i25 ← modify (fun s => { s with local8 := i24 })
    pure .rep12)
  | e => pure e

def lists_lists_sumRange (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 64)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_alloc__anon_9d65d080a5ef p0 p1)
    match i2 with
    | .error _ => (do
      let i4 ← Zig.callRC (Zig.unwrapErr i2)
      let i5 ← pure (i4)
      let i6 ← pure ((.error i5) : Except Zig.ErrName (BitVec 64))
      pure (.ret i6))
    | .ok v3 => (do
      let _i9 ← modify (fun s => { s with local8 := (0 : BitVec 64) })
      let i10 ← pure v3.len
      match ← ((do
        Zig.loop (lists_lists_sumRange.loop12 v3 i10) lists_lists_sumRange.again12) : Zig.CM Tgt lists_lists_sumRangeLocals lists_lists_sumRangeExit) with
      | .br11 => (do
        let _i28 ← modify (fun s => { s with s := (0 : BitVec 64) })
        let _i30 ← modify (fun s => { s with local29 := (0 : BitVec 64) })
        let i31 ← pure v3.len
        match ← ((do
          Zig.loop (lists_lists_sumRange.loop33 v3 i31) lists_lists_sumRange.again33) : Zig.CM Tgt lists_lists_sumRangeLocals lists_lists_sumRangeExit) with
        | .br32 => (do
          let i50 ← pure ((← get).s)
          let _i51 ← Zig.callC (mem_Allocator_free__anon_10fd68fdc68d p0 v3)
          let i52 ← pure ((.ok i50) : Except Zig.ErrName (BitVec 64))
          pure (.ret i52))
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt lists_lists_sumRangeLocals lists_lists_sumRangeExit).run' (default : lists_lists_sumRangeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] lists_lists_sumRange.loop33 lists_lists_sumRange.loop12 lists_lists_sumRange

structure wordLocals where
  deriving Inhabited

inductive wordExit where
  | ret (v : BitVec 32)

def word (p0 : BitVec 64) (p1 : BitVec 64) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i2 ← pure (Zig.mulWrap p0 (2654435761 : BitVec 64))
    let i3 ← pure (Zig.mulWrap p1 (40503 : BitVec 64))
    let i4 ← pure (i3)
    let i5 ← pure (Zig.addWrap i2 i4)
    let i6 ← pure (Zig.trunc 32 i5)
    pure (.ret i6)) : Zig.M wordLocals wordExit).run' (default : wordLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] word

structure mem_absorbSentinel__anon_7342b53a30edLocals where
  deriving Inhabited

inductive mem_absorbSentinel__anon_7342b53a30edExit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_7342b53a30ed (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    pure (.ret p0)) : Zig.MM mem_absorbSentinel__anon_7342b53a30edLocals mem_absorbSentinel__anon_7342b53a30edExit).run' (default : mem_absorbSentinel__anon_7342b53a30edLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_7342b53a30ed

structure mem_Allocator_free__anon_1e60e7ef40f5Locals where
  deriving Inhabited

inductive mem_Allocator_free__anon_1e60e7ef40f5Exit where
  | ret
  | br4
  | br15

def mem_Allocator_free__anon_1e60e7ef40f5 (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_7342b53a30ed p1)
    let i3 ← pure (i2)
    match ← ((do
      let i5 ← pure i3.len
      let i6 ← pure (i5)
      let i7 ← pure (i6 == (0 : BitVec 64))
      if i7 then (do
        pure .ret)
      else (do
        pure .br4)) : Zig.CM Tgt mem_Allocator_free__anon_1e60e7ef40f5Locals mem_Allocator_free__anon_1e60e7ef40f5Exit) with
    | .br4 => (do
      let _i11 ← pure i3.len
      let _i12 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i3.ptr i3.len none)
      let i13 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
      let i14 ← Zig.callMC Zig.returnAddress
      match ← ((do
        let i16 ← pure ((p0).vtable)
        let i17 ← Zig.callMC (Zig.ptrProject i16 (·.add 24))
        let i18 ← Zig.load (Zig.Ptr) 8 i17
        let i19 ← pure ((p0).ptr)
        let _i20 ← (if i18 == (⟨some 5, 0⟩ : Zig.Ptr) then Zig.callC (heap_PageAllocator_free i19 i3 i13 i14) else throw .illegal)
        pure .br15) : Zig.CM Tgt mem_Allocator_free__anon_1e60e7ef40f5Locals mem_Allocator_free__anon_1e60e7ef40f5Exit) with
      | .br15 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_1e60e7ef40f5Locals mem_Allocator_free__anon_1e60e7ef40f5Exit).run' (default : mem_Allocator_free__anon_1e60e7ef40f5Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_1e60e7ef40f5

structure lp_dupeLocals where
  xs : Zig.Ptr
  local7 : BitVec 64
  s : BitVec 64
  local62 : BitVec 64
  deriving Inhabited

inductive lp_dupeExit where
  | ret (v : BitVec 64)
  | br14
  | br24
  | br21
  | br44
  | br38 (v : Zig.Slice)
  | br68
  | br65
  | rep22
  | rep66

def lp_dupe.again66 : lp_dupeExit → Bool
  | .rep66 => true
  | _ => false

def lp_dupe.again22 : lp_dupeExit → Bool
  | .rep22 => true
  | _ => false

def lp_dupe.loop66 (i38 : Zig.Slice) (i64 : BitVec 64) : Zig.CM Tgt lp_dupeLocals lp_dupeExit := do
  Zig.callMC Zig.tick
  let i67 ← pure ((← get).local62)
  match ← ((do
    let i69 ← pure (i67)
    let i70 ← pure (i64)
    let i71 ← pure (Zig.lt false i69 i70)
    if i71 then (do
      let i73 ← Zig.callMC (Zig.checkIndex i38.len i67 >>= fun _ => Zig.load (BitVec 8) 1 (i38.ptr.elem 1 i67))
      let i74 ← pure ((← get).s)
      let i75 ← pure (Zig.mulWrap i74 (31 : BitVec 64))
      let i76 ← Zig.intCast false false 64 i73 (safe := false)
      let i77 ← pure (Zig.addWrap i75 i76)
      let _i78 ← modify (fun s => { s with s := i77 })
      pure .br68)
    else (do
      pure .br65)) : Zig.CM Tgt lp_dupeLocals lp_dupeExit) with
  | .br68 => (do
    let i81 ← Zig.add false i67 (1 : BitVec 64) (safe := false)
    let _i82 ← modify (fun s => { s with local62 := i81 })
    pure .rep66)
  | e => pure e

def lp_dupe.loop22 (p1 : BitVec 64) (i19 : Zig.Slice) (i20 : BitVec 64) : Zig.CM Tgt lp_dupeLocals lp_dupeExit := do
  Zig.callMC Zig.tick
  let i23 ← pure ((← get).local7)
  match ← ((do
    let i25 ← pure (i23)
    let i26 ← pure (i20)
    let i27 ← pure (Zig.lt false i25 i26)
    if i27 then (do
      let i29 ← Zig.callMC (Zig.checkIndex i19.len i23) >>= fun _ => Zig.callMC (Zig.ptrProject i19.ptr (·.elem 1 i23))
      let i30 ← Zig.callRC (word p1 i23)
      let i31 ← pure (Zig.trunc 8 i30)
      let _i32 ← Zig.store (α := BitVec 8) 1 i29 i31
      pure .br24)
    else (do
      pure .br21)) : Zig.CM Tgt lp_dupeLocals lp_dupeExit) with
  | .br24 => (do
    let i35 ← Zig.add false i23 (1 : BitVec 64) (safe := false)
    let _i36 ← modify (fun s => { s with local7 := i35 })
    pure .rep22)
  | e => pure e

def lp_dupe (p0 : BitVec 64) (p1 : BitVec 64) : Zig.ConcM Tgt (BitVec 64) := do
  let s2 ← Zig.allocStack 64 1
  let e ← ((do
    let i2 ← pure (← get).xs
    let _i3 ← Zig.storeUndef (Vector (BitVec 8) 64) 1 i2
    let i4 ← pure (p0)
    let i5 ← pure (Zig.min false (64 : BitVec 64) i4)
    let i6 ← Zig.intCast false false 7 i5 (safe := false)
    let _i8 ← modify (fun s => { s with local7 := (0 : BitVec 64) })
    let i9 ← pure (i2)
    let i10 ← pure i9
    let i11 ← Zig.intCast false false 64 i6 (safe := false)
    let i12 ← Zig.sub false i11 (0 : BitVec 64) (safe := false)
    let i13 ← pure (Zig.le false i11 (64 : BitVec 64))
    match ← ((do
      if i13 then (do
        pure .br14)
      else (do
        throw (.site lp_dupeLocals 17 .outOfBounds))) : Zig.CM Tgt lp_dupeLocals lp_dupeExit) with
    | .br14 => (do
      let i19 ← Zig.callMC (Zig.checkSliceEnd (64 : BitVec 64) (0 : BitVec 64) i12 0 >>= fun _ => pure (⟨i10, i12⟩ : Zig.Slice))
      let i20 ← pure i19.len
      match ← ((do
        Zig.loop (lp_dupe.loop22 p1 i19 i20) lp_dupe.again22) : Zig.CM Tgt lp_dupeLocals lp_dupeExit) with
      | .br21 => (do
        match ← ((do
          let i39 ← pure (i2)
          let i40 ← pure i39
          let i41 ← Zig.intCast false false 64 i6 (safe := false)
          let i42 ← Zig.sub false i41 (0 : BitVec 64) (safe := false)
          let i43 ← pure (Zig.le false i41 (64 : BitVec 64))
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site lp_dupeLocals 47 .outOfBounds))) : Zig.CM Tgt lp_dupeLocals lp_dupeExit) with
          | .br44 => (do
            let i49 ← Zig.callMC (Zig.checkSliceEnd (64 : BitVec 64) (0 : BitVec 64) i42 0 >>= fun _ => pure (⟨i40, i42⟩ : Zig.Slice))
            let i50 ← pure (i49)
            let i51 ← Zig.callC (lists_lists_dupe ({ ptr := (← Zig.callMC Zig.undefPtr), vtable := (⟨some 1, 0⟩ : Zig.Ptr) } : mem_Allocator) i50)
            let i52 ← pure (Zig.isNonErr i51)
            if i52 then (do
              let i54 ← Zig.callRC (Zig.unwrapPayload i51)
              pure (.br38 i54))
            else (do
              let _i56 ← Zig.callRC (Zig.unwrapErr i51)
              pure (.ret (18446744073709551615 : BitVec 64))))
          | e => pure e) : Zig.CM Tgt lp_dupeLocals lp_dupeExit) with
        | .br38 v38 => (do
          let i59 ← pure v38.len
          let i60 ← pure (i59)
          let _i61 ← modify (fun s => { s with s := i60 })
          let _i63 ← modify (fun s => { s with local62 := (0 : BitVec 64) })
          let i64 ← pure v38.len
          match ← ((do
            Zig.loop (lp_dupe.loop66 v38 i64) lp_dupe.again66) : Zig.CM Tgt lp_dupeLocals lp_dupeExit) with
          | .br65 => (do
            let i84 ← pure ((← get).s)
            let _i85 ← Zig.callC (mem_Allocator_free__anon_1e60e7ef40f5 ({ ptr := (← Zig.callMC Zig.undefPtr), vtable := (⟨some 1, 0⟩ : Zig.Ptr) } : mem_Allocator) v38)
            pure (.ret i84))
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt lp_dupeLocals lp_dupeExit).run' { (default : lp_dupeLocals) with xs := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] lp_dupe.loop66 lp_dupe.loop22 lp_dupe

structure lp_dupe_z_lenLocals where
  xs : Zig.Ptr
  local7 : BitVec 64
  deriving Inhabited

inductive lp_dupe_z_lenExit where
  | ret (v : BitVec 64)
  | br14
  | br24
  | br21
  | br44
  | br38 (v : BitVec 64)
  | rep22

def lp_dupe_z_len.again22 : lp_dupe_z_lenExit → Bool
  | .rep22 => true
  | _ => false

def lp_dupe_z_len.loop22 (p1 : BitVec 64) (i19 : Zig.Slice) (i20 : BitVec 64) : Zig.CM Tgt lp_dupe_z_lenLocals lp_dupe_z_lenExit := do
  Zig.callMC Zig.tick
  let i23 ← pure ((← get).local7)
  match ← ((do
    let i25 ← pure (i23)
    let i26 ← pure (i20)
    let i27 ← pure (Zig.lt false i25 i26)
    if i27 then (do
      let i29 ← Zig.callMC (Zig.checkIndex i19.len i23) >>= fun _ => Zig.callMC (Zig.ptrProject i19.ptr (·.elem 1 i23))
      let i30 ← Zig.callRC (word p1 i23)
      let i31 ← pure (Zig.trunc 8 i30)
      let _i32 ← Zig.store (α := BitVec 8) 1 i29 i31
      pure .br24)
    else (do
      pure .br21)) : Zig.CM Tgt lp_dupe_z_lenLocals lp_dupe_z_lenExit) with
  | .br24 => (do
    let i35 ← Zig.add false i23 (1 : BitVec 64) (safe := false)
    let _i36 ← modify (fun s => { s with local7 := i35 })
    pure .rep22)
  | e => pure e

def lp_dupe_z_len (p0 : BitVec 64) (p1 : BitVec 64) : Zig.ConcM Tgt (BitVec 64) := do
  let s2 ← Zig.allocStack 64 1
  let e ← ((do
    let i2 ← pure (← get).xs
    let _i3 ← Zig.storeUndef (Vector (BitVec 8) 64) 1 i2
    let i4 ← pure (p0)
    let i5 ← pure (Zig.min false (64 : BitVec 64) i4)
    let i6 ← Zig.intCast false false 7 i5 (safe := false)
    let _i8 ← modify (fun s => { s with local7 := (0 : BitVec 64) })
    let i9 ← pure (i2)
    let i10 ← pure i9
    let i11 ← Zig.intCast false false 64 i6 (safe := false)
    let i12 ← Zig.sub false i11 (0 : BitVec 64) (safe := false)
    let i13 ← pure (Zig.le false i11 (64 : BitVec 64))
    match ← ((do
      if i13 then (do
        pure .br14)
      else (do
        throw (.site lp_dupe_z_lenLocals 17 .outOfBounds))) : Zig.CM Tgt lp_dupe_z_lenLocals lp_dupe_z_lenExit) with
    | .br14 => (do
      let i19 ← Zig.callMC (Zig.checkSliceEnd (64 : BitVec 64) (0 : BitVec 64) i12 0 >>= fun _ => pure (⟨i10, i12⟩ : Zig.Slice))
      let i20 ← pure i19.len
      match ← ((do
        Zig.loop (lp_dupe_z_len.loop22 p1 i19 i20) lp_dupe_z_len.again22) : Zig.CM Tgt lp_dupe_z_lenLocals lp_dupe_z_lenExit) with
      | .br21 => (do
        match ← ((do
          let i39 ← pure (i2)
          let i40 ← pure i39
          let i41 ← Zig.intCast false false 64 i6 (safe := false)
          let i42 ← Zig.sub false i41 (0 : BitVec 64) (safe := false)
          let i43 ← pure (Zig.le false i41 (64 : BitVec 64))
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site lp_dupe_z_lenLocals 47 .outOfBounds))) : Zig.CM Tgt lp_dupe_z_lenLocals lp_dupe_z_lenExit) with
          | .br44 => (do
            let i49 ← Zig.callMC (Zig.checkSliceEnd (64 : BitVec 64) (0 : BitVec 64) i42 0 >>= fun _ => pure (⟨i40, i42⟩ : Zig.Slice))
            let i50 ← pure (i49)
            let i51 ← Zig.callC (lists_lists_dupeZLen ({ ptr := (← Zig.callMC Zig.undefPtr), vtable := (⟨some 1, 0⟩ : Zig.Ptr) } : mem_Allocator) i50)
            let i52 ← pure (Zig.isNonErr i51)
            if i52 then (do
              let i54 ← Zig.callRC (Zig.unwrapPayload i51)
              let i55 ← pure (i54)
              pure (.br38 i55))
            else (do
              let _i57 ← Zig.callRC (Zig.unwrapErr i51)
              pure (.br38 (18446744073709551615 : BitVec 64))))
          | e => pure e) : Zig.CM Tgt lp_dupe_z_lenLocals lp_dupe_z_lenExit) with
        | .br38 v38 => (do
          pure (.ret v38))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt lp_dupe_z_lenLocals lp_dupe_z_lenExit).run' { (default : lp_dupe_z_lenLocals) with xs := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] lp_dupe_z_len.loop22 lp_dupe_z_len

structure lp_evensLocals where
  xs : Zig.Ptr
  local7 : BitVec 64
  s : BitVec 64
  local61 : BitVec 64
  deriving Inhabited

inductive lp_evensExit where
  | ret (v : BitVec 64)
  | br14
  | br24
  | br21
  | br43
  | br37 (v : Zig.Slice)
  | br67
  | br64
  | rep22
  | rep65

def lp_evens.again65 : lp_evensExit → Bool
  | .rep65 => true
  | _ => false

def lp_evens.again22 : lp_evensExit → Bool
  | .rep22 => true
  | _ => false

def lp_evens.loop65 (i37 : Zig.Slice) (i63 : BitVec 64) : Zig.CM Tgt lp_evensLocals lp_evensExit := do
  Zig.callMC Zig.tick
  let i66 ← pure ((← get).local61)
  match ← ((do
    let i68 ← pure (i66)
    let i69 ← pure (i63)
    let i70 ← pure (Zig.lt false i68 i69)
    if i70 then (do
      let i72 ← Zig.callMC (Zig.checkIndex i37.len i66 >>= fun _ => Zig.load (BitVec 32) 4 (i37.ptr.elem 4 i66))
      let i73 ← pure ((← get).s)
      let i74 ← pure (Zig.mulWrap i73 (31 : BitVec 64))
      let i75 ← Zig.intCast false false 64 i72 (safe := false)
      let i76 ← pure (Zig.addWrap i74 i75)
      let _i77 ← modify (fun s => { s with s := i76 })
      pure .br67)
    else (do
      pure .br64)) : Zig.CM Tgt lp_evensLocals lp_evensExit) with
  | .br67 => (do
    let i80 ← Zig.add false i66 (1 : BitVec 64) (safe := false)
    let _i81 ← modify (fun s => { s with local61 := i80 })
    pure .rep65)
  | e => pure e

def lp_evens.loop22 (p1 : BitVec 64) (i19 : Zig.Slice) (i20 : BitVec 64) : Zig.CM Tgt lp_evensLocals lp_evensExit := do
  Zig.callMC Zig.tick
  let i23 ← pure ((← get).local7)
  match ← ((do
    let i25 ← pure (i23)
    let i26 ← pure (i20)
    let i27 ← pure (Zig.lt false i25 i26)
    if i27 then (do
      let i29 ← Zig.callMC (Zig.checkIndex i19.len i23) >>= fun _ => Zig.callMC (Zig.ptrProject i19.ptr (·.elem 4 i23))
      let i30 ← Zig.callRC (word p1 i23)
      let _i31 ← Zig.store (α := BitVec 32) 4 i29 i30
      pure .br24)
    else (do
      pure .br21)) : Zig.CM Tgt lp_evensLocals lp_evensExit) with
  | .br24 => (do
    let i34 ← Zig.add false i23 (1 : BitVec 64) (safe := false)
    let _i35 ← modify (fun s => { s with local7 := i34 })
    pure .rep22)
  | e => pure e

def lp_evens (p0 : BitVec 64) (p1 : BitVec 64) : Zig.ConcM Tgt (BitVec 64) := do
  let s2 ← Zig.allocStack 128 4
  let e ← ((do
    let i2 ← pure (← get).xs
    let _i3 ← Zig.storeUndef (Vector (BitVec 32) 32) 4 i2
    let i4 ← pure (p0)
    let i5 ← pure (Zig.min false (32 : BitVec 64) i4)
    let i6 ← Zig.intCast false false 6 i5 (safe := false)
    let _i8 ← modify (fun s => { s with local7 := (0 : BitVec 64) })
    let i9 ← pure (i2)
    let i10 ← pure i9
    let i11 ← Zig.intCast false false 64 i6 (safe := false)
    let i12 ← Zig.sub false i11 (0 : BitVec 64) (safe := false)
    let i13 ← pure (Zig.le false i11 (32 : BitVec 64))
    match ← ((do
      if i13 then (do
        pure .br14)
      else (do
        throw (.site lp_evensLocals 17 .outOfBounds))) : Zig.CM Tgt lp_evensLocals lp_evensExit) with
    | .br14 => (do
      let i19 ← Zig.callMC (Zig.checkSliceEnd (32 : BitVec 64) (0 : BitVec 64) i12 0 >>= fun _ => pure (⟨i10, i12⟩ : Zig.Slice))
      let i20 ← pure i19.len
      match ← ((do
        Zig.loop (lp_evens.loop22 p1 i19 i20) lp_evens.again22) : Zig.CM Tgt lp_evensLocals lp_evensExit) with
      | .br21 => (do
        match ← ((do
          let i38 ← pure (i2)
          let i39 ← pure i38
          let i40 ← Zig.intCast false false 64 i6 (safe := false)
          let i41 ← Zig.sub false i40 (0 : BitVec 64) (safe := false)
          let i42 ← pure (Zig.le false i40 (32 : BitVec 64))
          match ← ((do
            if i42 then (do
              pure .br43)
            else (do
              throw (.site lp_evensLocals 46 .outOfBounds))) : Zig.CM Tgt lp_evensLocals lp_evensExit) with
          | .br43 => (do
            let i48 ← Zig.callMC (Zig.checkSliceEnd (32 : BitVec 64) (0 : BitVec 64) i41 0 >>= fun _ => pure (⟨i39, i41⟩ : Zig.Slice))
            let i49 ← pure (i48)
            let i50 ← Zig.callC (lists_lists_evens ({ ptr := (← Zig.callMC Zig.undefPtr), vtable := (⟨some 1, 0⟩ : Zig.Ptr) } : mem_Allocator) i49)
            let i51 ← pure (Zig.isNonErr i50)
            if i51 then (do
              let i53 ← Zig.callRC (Zig.unwrapPayload i50)
              pure (.br37 i53))
            else (do
              let _i55 ← Zig.callRC (Zig.unwrapErr i50)
              pure (.ret (18446744073709551615 : BitVec 64))))
          | e => pure e) : Zig.CM Tgt lp_evensLocals lp_evensExit) with
        | .br37 v37 => (do
          let i58 ← pure v37.len
          let i59 ← pure (i58)
          let _i60 ← modify (fun s => { s with s := i59 })
          let _i62 ← modify (fun s => { s with local61 := (0 : BitVec 64) })
          let i63 ← pure v37.len
          match ← ((do
            Zig.loop (lp_evens.loop65 v37 i63) lp_evens.again65) : Zig.CM Tgt lp_evensLocals lp_evensExit) with
          | .br64 => (do
            let i83 ← pure ((← get).s)
            let _i84 ← Zig.callC (mem_Allocator_free__anon_10fd68fdc68d ({ ptr := (← Zig.callMC Zig.undefPtr), vtable := (⟨some 1, 0⟩ : Zig.Ptr) } : mem_Allocator) v37)
            pure (.ret i83))
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt lp_evensLocals lp_evensExit).run' { (default : lp_evensLocals) with xs := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] lp_evens.loop65 lp_evens.loop22 lp_evens

structure lp_list_sumLocals where
  xs : Zig.Ptr
  local7 : BitVec 64
  deriving Inhabited

inductive lp_list_sumExit where
  | ret (v : BitVec 64)
  | br14
  | br24
  | br21
  | br43
  | br37 (v : BitVec 64)
  | rep22

def lp_list_sum.again22 : lp_list_sumExit → Bool
  | .rep22 => true
  | _ => false

def lp_list_sum.loop22 (p1 : BitVec 64) (i19 : Zig.Slice) (i20 : BitVec 64) : Zig.CM Tgt lp_list_sumLocals lp_list_sumExit := do
  Zig.callMC Zig.tick
  let i23 ← pure ((← get).local7)
  match ← ((do
    let i25 ← pure (i23)
    let i26 ← pure (i20)
    let i27 ← pure (Zig.lt false i25 i26)
    if i27 then (do
      let i29 ← Zig.callMC (Zig.checkIndex i19.len i23) >>= fun _ => Zig.callMC (Zig.ptrProject i19.ptr (·.elem 4 i23))
      let i30 ← Zig.callRC (word p1 i23)
      let _i31 ← Zig.store (α := BitVec 32) 4 i29 i30
      pure .br24)
    else (do
      pure .br21)) : Zig.CM Tgt lp_list_sumLocals lp_list_sumExit) with
  | .br24 => (do
    let i34 ← Zig.add false i23 (1 : BitVec 64) (safe := false)
    let _i35 ← modify (fun s => { s with local7 := i34 })
    pure .rep22)
  | e => pure e

def lp_list_sum (p0 : BitVec 64) (p1 : BitVec 64) : Zig.ConcM Tgt (BitVec 64) := do
  let s2 ← Zig.allocStack 128 4
  let e ← ((do
    let i2 ← pure (← get).xs
    let _i3 ← Zig.storeUndef (Vector (BitVec 32) 32) 4 i2
    let i4 ← pure (p0)
    let i5 ← pure (Zig.min false (32 : BitVec 64) i4)
    let i6 ← Zig.intCast false false 6 i5 (safe := false)
    let _i8 ← modify (fun s => { s with local7 := (0 : BitVec 64) })
    let i9 ← pure (i2)
    let i10 ← pure i9
    let i11 ← Zig.intCast false false 64 i6 (safe := false)
    let i12 ← Zig.sub false i11 (0 : BitVec 64) (safe := false)
    let i13 ← pure (Zig.le false i11 (32 : BitVec 64))
    match ← ((do
      if i13 then (do
        pure .br14)
      else (do
        throw (.site lp_list_sumLocals 17 .outOfBounds))) : Zig.CM Tgt lp_list_sumLocals lp_list_sumExit) with
    | .br14 => (do
      let i19 ← Zig.callMC (Zig.checkSliceEnd (32 : BitVec 64) (0 : BitVec 64) i12 0 >>= fun _ => pure (⟨i10, i12⟩ : Zig.Slice))
      let i20 ← pure i19.len
      match ← ((do
        Zig.loop (lp_list_sum.loop22 p1 i19 i20) lp_list_sum.again22) : Zig.CM Tgt lp_list_sumLocals lp_list_sumExit) with
      | .br21 => (do
        match ← ((do
          let i38 ← pure (i2)
          let i39 ← pure i38
          let i40 ← Zig.intCast false false 64 i6 (safe := false)
          let i41 ← Zig.sub false i40 (0 : BitVec 64) (safe := false)
          let i42 ← pure (Zig.le false i40 (32 : BitVec 64))
          match ← ((do
            if i42 then (do
              pure .br43)
            else (do
              throw (.site lp_list_sumLocals 46 .outOfBounds))) : Zig.CM Tgt lp_list_sumLocals lp_list_sumExit) with
          | .br43 => (do
            let i48 ← Zig.callMC (Zig.checkSliceEnd (32 : BitVec 64) (0 : BitVec 64) i41 0 >>= fun _ => pure (⟨i39, i41⟩ : Zig.Slice))
            let i49 ← pure (i48)
            let i50 ← Zig.callC (lists_lists_listSum ({ ptr := (← Zig.callMC Zig.undefPtr), vtable := (⟨some 1, 0⟩ : Zig.Ptr) } : mem_Allocator) i49)
            let i51 ← pure (Zig.isNonErr i50)
            if i51 then (do
              let i53 ← Zig.callRC (Zig.unwrapPayload i50)
              pure (.br37 i53))
            else (do
              let _i55 ← Zig.callRC (Zig.unwrapErr i50)
              pure (.br37 (18446744073709551615 : BitVec 64))))
          | e => pure e) : Zig.CM Tgt lp_list_sumLocals lp_list_sumExit) with
        | .br37 v37 => (do
          pure (.ret v37))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt lp_list_sumLocals lp_list_sumExit).run' { (default : lp_list_sumLocals) with xs := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] lp_list_sum.loop22 lp_list_sum

structure lp_sum_rangeLocals where
  deriving Inhabited

inductive lp_sum_rangeExit where
  | ret (v : BitVec 64)
  | br1 (v : BitVec 64)

def lp_sum_range (p0 : BitVec 64) : Zig.ConcM Tgt (BitVec 64) := do
  let e ← ((do
    match ← ((do
      let i2 ← Zig.callC (lists_lists_sumRange ({ ptr := (← Zig.callMC Zig.undefPtr), vtable := (⟨some 1, 0⟩ : Zig.Ptr) } : mem_Allocator) p0)
      let i3 ← pure (Zig.isNonErr i2)
      if i3 then (do
        let i5 ← Zig.callRC (Zig.unwrapPayload i2)
        pure (.br1 i5))
      else (do
        let _i7 ← Zig.callRC (Zig.unwrapErr i2)
        pure (.br1 (18446744073709551615 : BitVec 64)))) : Zig.CM Tgt lp_sum_rangeLocals lp_sum_rangeExit) with
    | .br1 v1 => (do
      pure (.ret v1))
    | e => pure e) : Zig.CM Tgt lp_sum_rangeLocals lp_sum_rangeExit).run' (default : lp_sum_rangeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] lp_sum_range

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch : Tgt → Zig.ConcM Tgt Unit :=
  fun t => nomatch t

attribute [zig_run] dispatch

end AllocPolicy.LpLinux