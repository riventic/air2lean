-- air2lean-profile: {"allocator_model":"translated","correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
-- air2lean-interfaces: {"ext":[{"field":"call0","type":"fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8"},{"field":"call1","type":"fn (*anyopaque, []u8, mem.Alignment, usize, usize) bool"},{"field":"call2","type":"fn (*anyopaque, []u8, mem.Alignment, usize, usize) ?[*]u8"},{"field":"call3","type":"fn (*anyopaque, []u8, mem.Alignment, usize) void"}],"interfaces":[{"contract":"Zig.CAllocSpec","interface":"std.mem.Allocator","premise":"EXT-05","struct":"mem.Allocator.VTable"}]}
import ZigLean


namespace AllocWrappers.Gen

structure mem_Allocator where
  ptr : Zig.Ptr
  vtable : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc mem_Allocator :=
  Zig.Enc.record 16 8 (fun (v : mem_Allocator) => (v.ptr, v.vtable)) (fun t => ({ ptr := t.1, vtable := t.2 } : mem_Allocator)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Zig.Ptr))))

structure Twin where
  child : mem_Allocator
  id_air2lean1 : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Twin :=
  Zig.Enc.record 24 8 (fun (v : Twin) => (v.child, v.id_air2lean1)) (fun t => ({ child := t.1, id_air2lean1 := t.2 } : Twin)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (mem_Allocator)) (Zig.Enc.Parts.last 16 (inferInstance : Zig.Enc (BitVec 32))))

structure Shadow where
  child : mem_Allocator
  id_air2lean1 : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Shadow :=
  Zig.Enc.record 24 8 (fun (v : Shadow) => (v.child, v.id_air2lean1)) (fun t => ({ child := t.1, id_air2lean1 := t.2 } : Shadow)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (mem_Allocator)) (Zig.Enc.Parts.last 16 (inferInstance : Zig.Enc (BitVec 32))))

structure Quota where
  out : BitVec 64
  tag : BitVec 32
  child : mem_Allocator
  cap : BitVec 64
  seed : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Quota :=
  Zig.Enc.record 48 8 (fun (v : Quota) => (v.out, v.tag, v.child, v.cap, v.seed)) (fun t => ({ out := t.1, tag := t.2.1, child := t.2.2.1, cap := t.2.2.2.1, seed := t.2.2.2.2 } : Quota)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.cons 40 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (mem_Allocator)) (Zig.Enc.Parts.cons 24 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 32 (inferInstance : Zig.Enc (BitVec 64)))))))

structure Peak where
  child : mem_Allocator
  limit : BitVec 64
  used : BitVec 64
  peak : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Peak :=
  Zig.Enc.record 40 8 (fun (v : Peak) => (v.child, v.limit, v.used, v.peak)) (fun t => ({ child := t.1, limit := t.2.1, used := t.2.2.1, peak := t.2.2.2 } : Peak)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (mem_Allocator)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.cons 24 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 32 (inferInstance : Zig.Enc (BitVec 64))))))

structure Forward where
  largest : BitVec 64
  child : mem_Allocator
  id_air2lean1 : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Forward :=
  Zig.Enc.record 32 8 (fun (v : Forward) => (v.largest, v.child, v.id_air2lean1)) (fun t => ({ largest := t.1, child := t.2.1, id_air2lean1 := t.2.2 } : Forward)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (mem_Allocator)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (BitVec 32)))))

structure Counter where
  child : mem_Allocator
  live : BitVec 64
  owner : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Counter :=
  Zig.Enc.record 32 8 (fun (v : Counter) => (v.child, v.live, v.owner)) (fun t => ({ child := t.1, live := t.2.1, owner := t.2.2 } : Counter)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (mem_Allocator)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (BitVec 32)))))

structure mem_Allocator_VTable where
  alloc : Zig.Ptr
  resize : Zig.Ptr
  remap : Zig.Ptr
  free : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc mem_Allocator_VTable :=
  Zig.Enc.record 32 8 (fun (v : mem_Allocator_VTable) => (v.alloc, v.resize, v.remap, v.free)) (fun t => ({ alloc := t.1, resize := t.2.1, remap := t.2.2.1, free := t.2.2.2 } : mem_Allocator_VTable)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (Zig.Ptr))))))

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

structure heap_FixedBufferAllocator where
  end_index : BitVec 64
  buffer : Zig.Slice
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc heap_FixedBufferAllocator :=
  Zig.Enc.record 24 8 (fun (v : heap_FixedBufferAllocator) => (v.end_index, v.buffer)) (fun t => ({ end_index := t.1, buffer := t.2 } : heap_FixedBufferAllocator)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Zig.Slice))))

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["OutOfMemory", "ConcurrencyUnavailable", "Canceled", "InputOutput", "SystemResources", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "WouldBlock", "AccessDenied", "LockViolation", "Unexpected", "EndOfStream", "DiskQuota", "FileTooBig", "NoSpaceLeft", "DeviceBusy", "PermissionDenied", "BrokenPipe", "NotOpenForWriting", "NoDevice", "FileBusy", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "Unseekable", "Unimplemented", "CorruptedData", "ReadFailed", "NotTerminalDevice", "NonResizable", "LockedMemoryLimitExceeded", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "Unsupported", "WriteFailed", "Overflow", "InvalidDebugInfo", "MissingDebugInfo", "UnsupportedDebugInfo", "StreamTooLong", "NoSymtab", "NoStrtab", "BadSymtab", "TruncatedElfFile", "InvalidCompressedSection", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfClass", "InvalidElfEndian", "MemoryMappingNotSupported", "CrcMismatch", "MappingAlreadyExists", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "InvalidCharacter", "UnsupportedAddrSize", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidOperand", "InvalidRegister", "UnsupportedRegister", "UnsupportedDwarfVersion", "UnsupportedAugmentation", "IncompatibleRegisterSize", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "WindowTooSmall", "Closed", "ParseFailed", "UnresolvedScope", "InvalidEnd", "Incomplete", "NonCanonical", "InvalidDnsPacket", "InvalidHostName", "SectionOversize", "ThreadQuotaExceeded", "SizeTooSmall", "InvalidSyscallParameters"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: heap.FixedBufferAllocator.alloc
  (#[.undef], 1, .constGlobal),
  -- 1: heap.FixedBufferAllocator.resize
  (#[.undef], 1, .constGlobal),
  -- 2: heap.FixedBufferAllocator.remap
  (#[.undef], 1, .constGlobal),
  -- 3: heap.FixedBufferAllocator.free
  (#[.undef], 1, .constGlobal),
  -- 4: wrappers.Counter.alloc
  (#[.undef], 1, .constGlobal),
  -- 5: wrappers.Counter.resize
  (#[.undef], 1, .constGlobal),
  -- 6: mem.Allocator.noRemap
  (#[.undef], 1, .constGlobal),
  -- 7: wrappers.Counter.free
  (#[.undef], 1, .constGlobal),
  -- 8: wrappers.Forward.alloc
  (#[.undef], 1, .constGlobal),
  -- 9: wrappers.Forward.resize
  (#[.undef], 1, .constGlobal),
  -- 10: wrappers.Forward.remap
  (#[.undef], 1, .constGlobal),
  -- 11: wrappers.Forward.free
  (#[.undef], 1, .constGlobal),
  -- 12: wrappers.Peak.alloc
  (#[.undef], 1, .constGlobal),
  -- 13: mem.Allocator.noResize
  (#[.undef], 1, .constGlobal),
  -- 14: wrappers.Peak.free
  (#[.undef], 1, .constGlobal),
  -- 15: wrappers.Quota.take
  (#[.undef], 1, .constGlobal),
  -- 16: wrappers.Quota.grow
  (#[.undef], 1, .constGlobal),
  -- 17: wrappers.Quota.move
  (#[.undef], 1, .constGlobal),
  -- 18: wrappers.Quota.give
  (#[.undef], 1, .constGlobal),
  -- 19: wrappers.buffer
  (Array.replicate (Zig.Enc.size (Vector (BitVec 8) 32)) .undef, 1, .global),
  -- 20: a constant
  (Zig.Enc.encode (({ alloc := (⟨some 0, 0⟩ : Zig.Ptr), resize := (⟨some 1, 0⟩ : Zig.Ptr), remap := (⟨some 2, 0⟩ : Zig.Ptr), free := (⟨some 3, 0⟩ : Zig.Ptr) } : mem_Allocator_VTable) : mem_Allocator_VTable), 8, .constGlobal),
  -- 21: a constant
  (Zig.Enc.encode (({ alloc := (⟨some 4, 0⟩ : Zig.Ptr), resize := (⟨some 5, 0⟩ : Zig.Ptr), remap := (⟨some 6, 0⟩ : Zig.Ptr), free := (⟨some 7, 0⟩ : Zig.Ptr) } : mem_Allocator_VTable) : mem_Allocator_VTable), 8, .constGlobal),
  -- 22: a constant
  (Zig.Enc.encode (({ alloc := (⟨some 8, 0⟩ : Zig.Ptr), resize := (⟨some 9, 0⟩ : Zig.Ptr), remap := (⟨some 10, 0⟩ : Zig.Ptr), free := (⟨some 11, 0⟩ : Zig.Ptr) } : mem_Allocator_VTable) : mem_Allocator_VTable), 8, .constGlobal),
  -- 23: a constant
  (Zig.Enc.encode (({ alloc := (⟨some 12, 0⟩ : Zig.Ptr), resize := (⟨some 13, 0⟩ : Zig.Ptr), remap := (⟨some 6, 0⟩ : Zig.Ptr), free := (⟨some 14, 0⟩ : Zig.Ptr) } : mem_Allocator_VTable) : mem_Allocator_VTable), 8, .constGlobal),
  -- 24: a constant
  (Zig.Enc.encode (({ alloc := (⟨some 15, 0⟩ : Zig.Ptr), resize := (⟨some 16, 0⟩ : Zig.Ptr), remap := (⟨some 17, 0⟩ : Zig.Ptr), free := (⟨some 18, 0⟩ : Zig.Ptr) } : mem_Allocator_VTable) : mem_Allocator_VTable), 8, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. The program reads arbitrary words: query `k` of a run answers `arbitrary[k]` (`Mem.arbitrary`). -/
def mem0 (σ : Zig.Placement) (arbitrary : Array (BitVec 64)) : Zig.Mem := { Zig.Mem.ofGlobals σ globals0 with arbitrary }

/-- The spawn targets of the program. -/
inductive Tgt where

/-- The environment's implementations of the open interfaces (`docs/interfaces.md`,
premise EXT-05): `call<i> f args` runs the environment's function at `f`, a pointer that is no
function of the program. -/
class Ext where
  /-- `fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8` -/
  call0 : Zig.Ptr → (Zig.Ptr) → (BitVec 64) → (mem_Alignment) → (BitVec 64) → Zig.ConcM Tgt (Option (Zig.Ptr))
  /-- `fn (*anyopaque, []u8, mem.Alignment, usize, usize) bool` -/
  call1 : Zig.Ptr → (Zig.Ptr) → (Zig.Slice) → (mem_Alignment) → (BitVec 64) → (BitVec 64) → Zig.ConcM Tgt (Bool)
  /-- `fn (*anyopaque, []u8, mem.Alignment, usize, usize) ?[*]u8` -/
  call2 : Zig.Ptr → (Zig.Ptr) → (Zig.Slice) → (mem_Alignment) → (BitVec 64) → (BitVec 64) → Zig.ConcM Tgt (Option (Zig.Ptr))
  /-- `fn (*anyopaque, []u8, mem.Alignment, usize) void` -/
  call3 : Zig.Ptr → (Zig.Ptr) → (Zig.Slice) → (mem_Alignment) → (BitVec 64) → Zig.ConcM Tgt (Unit)

/-- The closed program's environment: no function besides the program's. -/
@[reducible] def Ext.closed : Ext where
  call0 _ _ _ _ _ := throw .illegal
  call1 _ _ _ _ _ _ := throw .illegal
  call2 _ _ _ _ _ _ := throw .illegal
  call3 _ _ _ _ _ := throw .illegal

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

structure mem_alignPointerOffset__anon_1fdb4fd23aeeLocals where
  ov : BitVec 64 × BitVec 1
  deriving Inhabited

inductive mem_alignPointerOffset__anon_1fdb4fd23aeeExit where
  | ret (v : Option (BitVec 64))
  | br4
  | br15
  | br31

def mem_alignPointerOffset__anon_1fdb4fd23aee (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Option (BitVec 64)) := do
  let e ← ((do
    let i2 ← Zig.callR (mem_isValidAlign p1)
    let _i3 ← Zig.callR (debug_assert i2)
    match ← ((do
      let i5 ← pure (p1)
      let i6 ← pure (Zig.le false i5 (1 : BitVec 64))
      if i6 then (do
        pure (.ret (some (0 : BitVec 64))))
      else (do
        pure .br4)) : Zig.MM mem_alignPointerOffset__anon_1fdb4fd23aeeLocals mem_alignPointerOffset__anon_1fdb4fd23aeeExit) with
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
          pure .br15)) : Zig.MM mem_alignPointerOffset__anon_1fdb4fd23aeeLocals mem_alignPointerOffset__anon_1fdb4fd23aeeExit) with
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
            pure .br31)) : Zig.MM mem_alignPointerOffset__anon_1fdb4fd23aeeLocals mem_alignPointerOffset__anon_1fdb4fd23aeeExit) with
        | .br31 => (do
          let i38 ← Zig.divTrunc false i30 (1 : BitVec 64)
          let i39 ← pure (some i38)
          pure (.ret i39))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM mem_alignPointerOffset__anon_1fdb4fd23aeeLocals mem_alignPointerOffset__anon_1fdb4fd23aeeExit).run' (default : mem_alignPointerOffset__anon_1fdb4fd23aeeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_alignPointerOffset__anon_1fdb4fd23aee

structure heap_FixedBufferAllocator_allocLocals where
  deriving Inhabited

inductive heap_FixedBufferAllocator_allocExit where
  | ret (v : Option (Zig.Ptr))
  | br7
  | br14 (v : BitVec 64)
  | br31

def heap_FixedBufferAllocator_alloc (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let i4 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i5 ← pure (i4 &&& (7 : BitVec 64))
    let i6 ← pure (i5 == (0 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site heap_FixedBufferAllocator_allocLocals 10 .panic))) : Zig.MM heap_FixedBufferAllocator_allocLocals heap_FixedBufferAllocator_allocExit) with
    | .br7 => (do
      let i12 ← Zig.callM (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      let i13 ← Zig.callR (mem_Alignment_toByteUnits p2)
      match ← ((do
        let i15 ← Zig.callM (Zig.ptrProject i12 (·.add 8))
        let i16 ← pure i15
        let i17 ← Zig.load (Zig.Ptr) 8 i16
        let i18 ← pure i12
        let i19 ← Zig.load (BitVec 64) 8 i18
        let i20 ← Zig.callM (Zig.ptrProject i17 (·.elem 1 i19))
        let i21 ← Zig.callM (mem_alignPointerOffset__anon_1fdb4fd23aee i20 i13)
        let i22 ← pure ((i21).isSome)
        if i22 then (do
          let i24 ← Zig.optPayload i21
          pure (.br14 i24))
        else (do
          pure (.ret none))) : Zig.MM heap_FixedBufferAllocator_allocLocals heap_FixedBufferAllocator_allocExit) with
      | .br14 v14 => (do
        let i27 ← pure i12
        let i28 ← Zig.load (BitVec 64) 8 i27
        let i29 ← Zig.add false i28 v14
        let i30 ← Zig.add false i29 p1
        match ← ((do
          let i32 ← Zig.callM (Zig.ptrProject i12 (·.add 8))
          let i33 ← Zig.callM (Zig.ptrProject i32 (·.add 8))
          let i34 ← Zig.load (BitVec 64) 8 i33
          let i35 ← pure (i30)
          let i36 ← pure (i34)
          let i37 ← pure (Zig.gt false i35 i36)
          if i37 then (do
            pure (.ret none))
          else (do
            pure .br31)) : Zig.MM heap_FixedBufferAllocator_allocLocals heap_FixedBufferAllocator_allocExit) with
        | .br31 => (do
          let i41 ← pure i12
          let _i42 ← Zig.store (α := BitVec 64) 8 i41 i30
          let i43 ← Zig.callM (Zig.ptrProject i12 (·.add 8))
          let i44 ← pure i43
          let i45 ← Zig.load (Zig.Ptr) 8 i44
          let i46 ← Zig.callM (Zig.ptrProject i45 (·.elem 1 i29))
          let i47 ← pure (some i46)
          pure (.ret i47))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM heap_FixedBufferAllocator_allocLocals heap_FixedBufferAllocator_allocExit).run' (default : heap_FixedBufferAllocator_allocLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] heap_FixedBufferAllocator_alloc

structure heap_FixedBufferAllocator_allocatorLocals where
  local1 : mem_Allocator
  deriving Inhabited

inductive heap_FixedBufferAllocator_allocatorExit where
  | ret (v : mem_Allocator)

def heap_FixedBufferAllocator_allocator (p0 : Zig.Ptr) : Zig.MemM (mem_Allocator) := do
  let e ← ((do
    let i3 ← pure (p0)
    let _i4 ← modify (fun s => { s with local1 := { s.local1 with ptr := i3 } })
    let _i6 ← modify (fun s => { s with local1 := { s.local1 with vtable := (⟨some 20, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM heap_FixedBufferAllocator_allocatorLocals heap_FixedBufferAllocator_allocatorExit).run' (default : heap_FixedBufferAllocator_allocatorLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] heap_FixedBufferAllocator_allocator

structure heap_FixedBufferAllocator_sliceContainsSliceLocals where
  local2 : Zig.Slice
  local5 : Zig.Slice
  deriving Inhabited

inductive heap_FixedBufferAllocator_sliceContainsSliceExit where
  | ret (v : Bool)
  | br17 (v : Bool)

def heap_FixedBufferAllocator_sliceContainsSlice (p0 : Zig.Slice) (p1 : Zig.Slice) : Zig.MemM (Bool) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local2 := p0 })
    let _i6 ← modify (fun s => { s with local5 := p1 })
    let i9 ← pure (((← get).local5).ptr)
    let i10 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i9)))
    let i12 ← pure (((← get).local2).ptr)
    let i13 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i12)))
    let i14 ← pure (i10)
    let i15 ← pure (i13)
    let i16 ← pure (Zig.ge false i14 i15)
    match ← ((do
      if i16 then (do
        let i20 ← pure (((← get).local5).ptr)
        let i21 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i20)))
        let i23 ← pure (((← get).local5).len)
        let i24 ← Zig.add false i21 i23
        let i26 ← pure (((← get).local2).ptr)
        let i27 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i26)))
        let i29 ← pure (((← get).local2).len)
        let i30 ← Zig.add false i27 i29
        let i31 ← pure (i24)
        let i32 ← pure (i30)
        let i33 ← pure (Zig.le false i31 i32)
        pure (.br17 i33))
      else (do
        pure (.br17 false))) : Zig.MM heap_FixedBufferAllocator_sliceContainsSliceLocals heap_FixedBufferAllocator_sliceContainsSliceExit) with
    | .br17 v17 => (do
      pure (.ret v17))
    | e => pure e) : Zig.MM heap_FixedBufferAllocator_sliceContainsSliceLocals heap_FixedBufferAllocator_sliceContainsSliceExit).run' (default : heap_FixedBufferAllocator_sliceContainsSliceLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] heap_FixedBufferAllocator_sliceContainsSlice

structure heap_FixedBufferAllocator_ownsSliceLocals where
  deriving Inhabited

inductive heap_FixedBufferAllocator_ownsSliceExit where
  | ret (v : Bool)

def heap_FixedBufferAllocator_ownsSlice (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MemM (Bool) := do
  let e ← ((do
    let i2 ← Zig.callM (Zig.ptrProject p0 (·.add 8))
    let i3 ← Zig.load (Zig.Slice) 8 i2
    let i4 ← Zig.callM (heap_FixedBufferAllocator_sliceContainsSlice i3 p1)
    pure (.ret i4)) : Zig.MM heap_FixedBufferAllocator_ownsSliceLocals heap_FixedBufferAllocator_ownsSliceExit).run' (default : heap_FixedBufferAllocator_ownsSliceLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] heap_FixedBufferAllocator_ownsSlice

structure heap_FixedBufferAllocator_isLastAllocationLocals where
  local2 : Zig.Slice
  deriving Inhabited

inductive heap_FixedBufferAllocator_isLastAllocationExit where
  | ret (v : Bool)

def heap_FixedBufferAllocator_isLastAllocation (p0 : Zig.Ptr) (p1 : Zig.Slice) : Zig.MemM (Bool) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local2 := p1 })
    let i6 ← pure (((← get).local2).ptr)
    let i8 ← pure (((← get).local2).len)
    let i9 ← Zig.callM (Zig.ptrProject i6 (·.elem 1 i8))
    let i10 ← Zig.callM (Zig.ptrProject p0 (·.add 8))
    let i11 ← pure i10
    let i12 ← Zig.load (Zig.Ptr) 8 i11
    let i13 ← pure p0
    let i14 ← Zig.load (BitVec 64) 8 i13
    let i15 ← Zig.callM (Zig.ptrProject i12 (·.elem 1 i14))
    let i16 ← Zig.callM (Zig.ptrEqAddr i9 i15)
    pure (.ret i16)) : Zig.MM heap_FixedBufferAllocator_isLastAllocationLocals heap_FixedBufferAllocator_isLastAllocationExit).run' (default : heap_FixedBufferAllocator_isLastAllocationLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] heap_FixedBufferAllocator_isLastAllocation

structure heap_FixedBufferAllocator_freeLocals where
  deriving Inhabited

inductive heap_FixedBufferAllocator_freeExit where
  | ret
  | br7
  | br15

def heap_FixedBufferAllocator_free (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i4 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i5 ← pure (i4 &&& (7 : BitVec 64))
    let i6 ← pure (i5 == (0 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site heap_FixedBufferAllocator_freeLocals 10 .panic))) : Zig.MM heap_FixedBufferAllocator_freeLocals heap_FixedBufferAllocator_freeExit) with
    | .br7 => (do
      let i12 ← Zig.callM (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      let i13 ← Zig.callM (heap_FixedBufferAllocator_ownsSlice i12 p1)
      let _i14 ← Zig.callR (debug_assert i13)
      match ← ((do
        let i16 ← Zig.callM (heap_FixedBufferAllocator_isLastAllocation i12 p1)
        if i16 then (do
          let i18 ← pure i12
          let i19 ← Zig.load (BitVec 64) 8 i18
          let i20 ← pure p1.len
          let i21 ← Zig.sub false i19 i20
          let _i22 ← Zig.store (α := BitVec 64) 8 i18 i21
          pure .br15)
        else (do
          pure .br15)) : Zig.MM heap_FixedBufferAllocator_freeLocals heap_FixedBufferAllocator_freeExit) with
      | .br15 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.MM heap_FixedBufferAllocator_freeLocals heap_FixedBufferAllocator_freeExit).run' (default : heap_FixedBufferAllocator_freeLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] heap_FixedBufferAllocator_free

structure heap_FixedBufferAllocator_initLocals where
  local1 : heap_FixedBufferAllocator
  deriving Inhabited

inductive heap_FixedBufferAllocator_initExit where
  | ret (v : heap_FixedBufferAllocator)

def heap_FixedBufferAllocator_init (p0 : Zig.Slice) : Zig.MemM (heap_FixedBufferAllocator) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local1 := { s.local1 with buffer := p0 } })
    let _i5 ← modify (fun s => { s with local1 := { s.local1 with end_index := (0 : BitVec 64) } })
    pure (.ret (← get).local1)) : Zig.MM heap_FixedBufferAllocator_initLocals heap_FixedBufferAllocator_initExit).run' (default : heap_FixedBufferAllocator_initLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] heap_FixedBufferAllocator_init

structure heap_FixedBufferAllocator_resizeLocals where
  deriving Inhabited

inductive heap_FixedBufferAllocator_resizeExit where
  | ret (v : Bool)
  | br8
  | br20
  | br16
  | br30
  | br46

def heap_FixedBufferAllocator_resize (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) (p4 : BitVec 64) : Zig.MemM (Bool) := do
  let e ← ((do
    let i5 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i6 ← pure (i5 &&& (7 : BitVec 64))
    let i7 ← pure (i6 == (0 : BitVec 64))
    match ← ((do
      if i7 then (do
        pure .br8)
      else (do
        throw (.site heap_FixedBufferAllocator_resizeLocals 11 .panic))) : Zig.MM heap_FixedBufferAllocator_resizeLocals heap_FixedBufferAllocator_resizeExit) with
    | .br8 => (do
      let i13 ← Zig.callM (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      let i14 ← Zig.callM (heap_FixedBufferAllocator_ownsSlice i13 p1)
      let _i15 ← Zig.callR (debug_assert i14)
      match ← ((do
        let i17 ← Zig.callM (heap_FixedBufferAllocator_isLastAllocation i13 p1)
        let i18 ← pure (!i17)
        if i18 then (do
          match ← ((do
            let i21 ← pure p1.len
            let i22 ← pure (p3)
            let i23 ← pure (i21)
            let i24 ← pure (Zig.gt false i22 i23)
            if i24 then (do
              pure (.ret false))
            else (do
              pure .br20)) : Zig.MM heap_FixedBufferAllocator_resizeLocals heap_FixedBufferAllocator_resizeExit) with
          | .br20 => (do
            pure (.ret true))
          | e => pure e)
        else (do
          pure .br16)) : Zig.MM heap_FixedBufferAllocator_resizeLocals heap_FixedBufferAllocator_resizeExit) with
      | .br16 => (do
        match ← ((do
          let i31 ← pure p1.len
          let i32 ← pure (p3)
          let i33 ← pure (i31)
          let i34 ← pure (Zig.le false i32 i33)
          if i34 then (do
            let i36 ← pure p1.len
            let i37 ← Zig.sub false i36 p3
            let i38 ← pure i13
            let i39 ← Zig.load (BitVec 64) 8 i38
            let i40 ← Zig.sub false i39 i37
            let _i41 ← Zig.store (α := BitVec 64) 8 i38 i40
            pure (.ret true))
          else (do
            pure .br30)) : Zig.MM heap_FixedBufferAllocator_resizeLocals heap_FixedBufferAllocator_resizeExit) with
        | .br30 => (do
          let i44 ← pure p1.len
          let i45 ← Zig.sub false p3 i44
          match ← ((do
            let i47 ← pure i13
            let i48 ← Zig.load (BitVec 64) 8 i47
            let i49 ← Zig.add false i45 i48
            let i50 ← Zig.callM (Zig.ptrProject i13 (·.add 8))
            let i51 ← Zig.callM (Zig.ptrProject i50 (·.add 8))
            let i52 ← Zig.load (BitVec 64) 8 i51
            let i53 ← pure (i49)
            let i54 ← pure (i52)
            let i55 ← pure (Zig.gt false i53 i54)
            if i55 then (do
              pure (.ret false))
            else (do
              pure .br46)) : Zig.MM heap_FixedBufferAllocator_resizeLocals heap_FixedBufferAllocator_resizeExit) with
          | .br46 => (do
            let i59 ← pure i13
            let i60 ← Zig.load (BitVec 64) 8 i59
            let i61 ← Zig.add false i60 i45
            let _i62 ← Zig.store (α := BitVec 64) 8 i59 i61
            pure (.ret true))
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM heap_FixedBufferAllocator_resizeLocals heap_FixedBufferAllocator_resizeExit).run' (default : heap_FixedBufferAllocator_resizeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] heap_FixedBufferAllocator_resize

structure heap_FixedBufferAllocator_remapLocals where
  local5 : Zig.Slice
  deriving Inhabited

inductive heap_FixedBufferAllocator_remapExit where
  | ret (v : Option (Zig.Ptr))
  | br8 (v : Option (Zig.Ptr))

def heap_FixedBufferAllocator_remap (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) (p4 : BitVec 64) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let _i6 ← modify (fun s => { s with local5 := p1 })
    match ← ((do
      let i9 ← Zig.callM (heap_FixedBufferAllocator_resize p0 p1 p2 p3 p4)
      if i9 then (do
        let i12 ← pure (((← get).local5).ptr)
        let i13 ← pure (some i12)
        pure (.br8 i13))
      else (do
        pure (.br8 none))) : Zig.MM heap_FixedBufferAllocator_remapLocals heap_FixedBufferAllocator_remapExit) with
    | .br8 v8 => (do
      pure (.ret v8))
    | e => pure e) : Zig.MM heap_FixedBufferAllocator_remapLocals heap_FixedBufferAllocator_remapExit).run' (default : heap_FixedBufferAllocator_remapLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] heap_FixedBufferAllocator_remap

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

structure Quota_takeLocals where
  deriving Inhabited

inductive Quota_takeExit where
  | ret (v : Option (Zig.Ptr))
  | br7
  | br13
  | br28 (v : Option (Zig.Ptr))
  | br25 (v : Zig.Ptr)

structure Peak_allocLocals where
  deriving Inhabited

inductive Peak_allocExit where
  | ret (v : Option (Zig.Ptr))
  | br7
  | br13
  | br28 (v : Option (Zig.Ptr))
  | br25 (v : Zig.Ptr)
  | br44

structure Forward_allocLocals where
  deriving Inhabited

inductive Forward_allocExit where
  | ret (v : Option (Zig.Ptr))
  | br7
  | br13
  | br24 (v : Option (Zig.Ptr))

structure Counter_allocLocals where
  deriving Inhabited

inductive Counter_allocExit where
  | ret (v : Option (Zig.Ptr))
  | br7
  | br13
  | br26 (v : Option (Zig.Ptr))
  | br23 (v : Zig.Ptr)

mutual

def Peak_alloc [Ext] (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.ConcM Tgt (Option (Zig.Ptr)) := do
  Zig.ConcM.liftMem Zig.tick
  let e ← ((do
    let i4 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i5 ← pure (i4 &&& (7 : BitVec 64))
    let i6 ← pure (i5 == (0 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site Peak_allocLocals 10 .panic))) : Zig.CM Tgt Peak_allocLocals Peak_allocExit) with
    | .br7 => (do
      let i12 ← Zig.callMC (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      match ← ((do
        let i14 ← Zig.callMC (Zig.ptrProject i12 (·.add 16))
        let i15 ← Zig.load (BitVec 64) 8 i14
        let i16 ← Zig.callMC (Zig.ptrProject i12 (·.add 24))
        let i17 ← Zig.load (BitVec 64) 8 i16
        let i18 ← Zig.sub false i15 i17
        let i19 ← pure (p1)
        let i20 ← pure (i18)
        let i21 ← pure (Zig.gt false i19 i20)
        if i21 then (do
          pure (.ret none))
        else (do
          pure .br13)) : Zig.CM Tgt Peak_allocLocals Peak_allocExit) with
      | .br13 => (do
        match ← ((do
          let i26 ← pure i12
          let i27 ← Zig.load (mem_Allocator) 8 i26
          match ← ((do
            let i29 ← pure ((i27).vtable)
            let i30 ← pure i29
            let i31 ← Zig.load (Zig.Ptr) 8 i30
            let i32 ← pure ((i27).ptr)
            let i33 ← (if i31 == (⟨some 0, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_alloc i32 p1 p2 p3) else if i31 == (⟨some 4, 0⟩ : Zig.Ptr) then Zig.callC (Counter_alloc i32 p1 p2 p3) else if i31 == (⟨some 8, 0⟩ : Zig.Ptr) then Zig.callC (Forward_alloc i32 p1 p2 p3) else if i31 == (⟨some 12, 0⟩ : Zig.Ptr) then Zig.callC (Peak_alloc i32 p1 p2 p3) else if i31 == (⟨some 15, 0⟩ : Zig.Ptr) then Zig.callC (Quota_take i32 p1 p2 p3) else Zig.callC (Zig.extCall (Ext.call0 i31 i32 p1 p2 p3)))
            pure (.br28 i33)) : Zig.CM Tgt Peak_allocLocals Peak_allocExit) with
          | .br28 v28 => (do
            let i35 ← Zig.callRC (Zig.optPtrIsSome v28)
            if i35 then (do
              let i37 ← Zig.optPayload v28
              pure (.br25 i37))
            else (do
              pure (.ret none)))
          | e => pure e) : Zig.CM Tgt Peak_allocLocals Peak_allocExit) with
        | .br25 v25 => (do
          let i40 ← Zig.callMC (Zig.ptrProject i12 (·.add 24))
          let i41 ← Zig.load (BitVec 64) 8 i40
          let i42 ← Zig.add false i41 p1
          let _i43 ← Zig.store (α := BitVec 64) 8 i40 i42
          match ← ((do
            let i45 ← Zig.callMC (Zig.ptrProject i12 (·.add 24))
            let i46 ← Zig.load (BitVec 64) 8 i45
            let i47 ← Zig.callMC (Zig.ptrProject i12 (·.add 32))
            let i48 ← Zig.load (BitVec 64) 8 i47
            let i49 ← pure (i46)
            let i50 ← pure (i48)
            let i51 ← pure (Zig.gt false i49 i50)
            if i51 then (do
              let i53 ← Zig.callMC (Zig.ptrProject i12 (·.add 32))
              let i54 ← Zig.callMC (Zig.ptrProject i12 (·.add 24))
              let i55 ← Zig.load (BitVec 64) 8 i54
              let _i56 ← Zig.store (α := BitVec 64) 8 i53 i55
              pure .br44)
            else (do
              pure .br44)) : Zig.CM Tgt Peak_allocLocals Peak_allocExit) with
          | .br44 => (do
            let i59 ← pure (some v25)
            pure (.ret i59))
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Peak_allocLocals Peak_allocExit).run' (default : Peak_allocLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic
partial_fixpoint

def Forward_alloc [Ext] (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.ConcM Tgt (Option (Zig.Ptr)) := do
  Zig.ConcM.liftMem Zig.tick
  let e ← ((do
    let i4 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i5 ← pure (i4 &&& (7 : BitVec 64))
    let i6 ← pure (i5 == (0 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site Forward_allocLocals 10 .panic))) : Zig.CM Tgt Forward_allocLocals Forward_allocExit) with
    | .br7 => (do
      let i12 ← Zig.callMC (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      match ← ((do
        let i14 ← pure i12
        let i15 ← Zig.load (BitVec 64) 8 i14
        let i16 ← pure (p1)
        let i17 ← pure (i15)
        let i18 ← pure (Zig.gt false i16 i17)
        if i18 then (do
          pure (.ret none))
        else (do
          pure .br13)) : Zig.CM Tgt Forward_allocLocals Forward_allocExit) with
      | .br13 => (do
        let i22 ← Zig.callMC (Zig.ptrProject i12 (·.add 8))
        let i23 ← Zig.load (mem_Allocator) 8 i22
        match ← ((do
          let i25 ← pure ((i23).vtable)
          let i26 ← pure i25
          let i27 ← Zig.load (Zig.Ptr) 8 i26
          let i28 ← pure ((i23).ptr)
          let i29 ← (if i27 == (⟨some 0, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_alloc i28 p1 p2 p3) else if i27 == (⟨some 4, 0⟩ : Zig.Ptr) then Zig.callC (Counter_alloc i28 p1 p2 p3) else if i27 == (⟨some 8, 0⟩ : Zig.Ptr) then Zig.callC (Forward_alloc i28 p1 p2 p3) else if i27 == (⟨some 12, 0⟩ : Zig.Ptr) then Zig.callC (Peak_alloc i28 p1 p2 p3) else if i27 == (⟨some 15, 0⟩ : Zig.Ptr) then Zig.callC (Quota_take i28 p1 p2 p3) else Zig.callC (Zig.extCall (Ext.call0 i27 i28 p1 p2 p3)))
          pure (.br24 i29)) : Zig.CM Tgt Forward_allocLocals Forward_allocExit) with
        | .br24 v24 => (do
          pure (.ret v24))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Forward_allocLocals Forward_allocExit).run' (default : Forward_allocLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic
partial_fixpoint

def Counter_alloc [Ext] (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.ConcM Tgt (Option (Zig.Ptr)) := do
  Zig.ConcM.liftMem Zig.tick
  let e ← ((do
    let i4 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i5 ← pure (i4 &&& (7 : BitVec 64))
    let i6 ← pure (i5 == (0 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site Counter_allocLocals 10 .panic))) : Zig.CM Tgt Counter_allocLocals Counter_allocExit) with
    | .br7 => (do
      let i12 ← Zig.callMC (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      match ← ((do
        let i14 ← Zig.callMC (Zig.ptrProject i12 (·.add 16))
        let i15 ← Zig.load (BitVec 64) 8 i14
        let i16 ← Zig.sub false (18446744073709551615 : BitVec 64) i15
        let i17 ← pure (p1)
        let i18 ← pure (i16)
        let i19 ← pure (Zig.gt false i17 i18)
        if i19 then (do
          pure (.ret none))
        else (do
          pure .br13)) : Zig.CM Tgt Counter_allocLocals Counter_allocExit) with
      | .br13 => (do
        match ← ((do
          let i24 ← pure i12
          let i25 ← Zig.load (mem_Allocator) 8 i24
          match ← ((do
            let i27 ← pure ((i25).vtable)
            let i28 ← pure i27
            let i29 ← Zig.load (Zig.Ptr) 8 i28
            let i30 ← pure ((i25).ptr)
            let i31 ← (if i29 == (⟨some 0, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_alloc i30 p1 p2 p3) else if i29 == (⟨some 4, 0⟩ : Zig.Ptr) then Zig.callC (Counter_alloc i30 p1 p2 p3) else if i29 == (⟨some 8, 0⟩ : Zig.Ptr) then Zig.callC (Forward_alloc i30 p1 p2 p3) else if i29 == (⟨some 12, 0⟩ : Zig.Ptr) then Zig.callC (Peak_alloc i30 p1 p2 p3) else if i29 == (⟨some 15, 0⟩ : Zig.Ptr) then Zig.callC (Quota_take i30 p1 p2 p3) else Zig.callC (Zig.extCall (Ext.call0 i29 i30 p1 p2 p3)))
            pure (.br26 i31)) : Zig.CM Tgt Counter_allocLocals Counter_allocExit) with
          | .br26 v26 => (do
            let i33 ← Zig.callRC (Zig.optPtrIsSome v26)
            if i33 then (do
              let i35 ← Zig.optPayload v26
              pure (.br23 i35))
            else (do
              pure (.ret none)))
          | e => pure e) : Zig.CM Tgt Counter_allocLocals Counter_allocExit) with
        | .br23 v23 => (do
          let i38 ← Zig.callMC (Zig.ptrProject i12 (·.add 16))
          let i39 ← Zig.load (BitVec 64) 8 i38
          let i40 ← Zig.add false i39 p1
          let _i41 ← Zig.store (α := BitVec 64) 8 i38 i40
          let i42 ← pure (some v23)
          pure (.ret i42))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Counter_allocLocals Counter_allocExit).run' (default : Counter_allocLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic
partial_fixpoint

def Quota_take [Ext] (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.ConcM Tgt (Option (Zig.Ptr)) := do
  Zig.ConcM.liftMem Zig.tick
  let e ← ((do
    let i4 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i5 ← pure (i4 &&& (7 : BitVec 64))
    let i6 ← pure (i5 == (0 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site Quota_takeLocals 10 .panic))) : Zig.CM Tgt Quota_takeLocals Quota_takeExit) with
    | .br7 => (do
      let i12 ← Zig.callMC (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      match ← ((do
        let i14 ← Zig.callMC (Zig.ptrProject i12 (·.add 24))
        let i15 ← Zig.load (BitVec 64) 8 i14
        let i16 ← pure i12
        let i17 ← Zig.load (BitVec 64) 8 i16
        let i18 ← Zig.sub false i15 i17
        let i19 ← pure (p1)
        let i20 ← pure (i18)
        let i21 ← pure (Zig.gt false i19 i20)
        if i21 then (do
          pure (.ret none))
        else (do
          pure .br13)) : Zig.CM Tgt Quota_takeLocals Quota_takeExit) with
      | .br13 => (do
        match ← ((do
          let i26 ← Zig.callMC (Zig.ptrProject i12 (·.add 8))
          let i27 ← Zig.load (mem_Allocator) 8 i26
          match ← ((do
            let i29 ← pure ((i27).vtable)
            let i30 ← pure i29
            let i31 ← Zig.load (Zig.Ptr) 8 i30
            let i32 ← pure ((i27).ptr)
            let i33 ← (if i31 == (⟨some 0, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_alloc i32 p1 p2 p3) else if i31 == (⟨some 4, 0⟩ : Zig.Ptr) then Zig.callC (Counter_alloc i32 p1 p2 p3) else if i31 == (⟨some 8, 0⟩ : Zig.Ptr) then Zig.callC (Forward_alloc i32 p1 p2 p3) else if i31 == (⟨some 12, 0⟩ : Zig.Ptr) then Zig.callC (Peak_alloc i32 p1 p2 p3) else if i31 == (⟨some 15, 0⟩ : Zig.Ptr) then Zig.callC (Quota_take i32 p1 p2 p3) else Zig.callC (Zig.extCall (Ext.call0 i31 i32 p1 p2 p3)))
            pure (.br28 i33)) : Zig.CM Tgt Quota_takeLocals Quota_takeExit) with
          | .br28 v28 => (do
            let i35 ← Zig.callRC (Zig.optPtrIsSome v28)
            if i35 then (do
              let i37 ← Zig.optPayload v28
              pure (.br25 i37))
            else (do
              pure (.ret none)))
          | e => pure e) : Zig.CM Tgt Quota_takeLocals Quota_takeExit) with
        | .br25 v25 => (do
          let i40 ← pure i12
          let i41 ← Zig.load (BitVec 64) 8 i40
          let i42 ← Zig.add false i41 p1
          let _i43 ← Zig.store (α := BitVec 64) 8 i40 i42
          let i44 ← pure (some v25)
          pure (.ret i44))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Quota_takeLocals Quota_takeExit).run' (default : Quota_takeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic
partial_fixpoint

end

attribute [zig_run] Peak_alloc.eq_def Forward_alloc.eq_def Counter_alloc.eq_def Quota_take.eq_def

structure mem_Allocator_allocBytesAligned__anon_0618802aa46aLocals where
  deriving Inhabited

inductive mem_Allocator_allocBytesAligned__anon_0618802aa46aExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3
  | br10 (v : Option (Zig.Ptr))
  | br9 (v : Zig.Ptr)

def mem_Allocator_allocBytesAligned__anon_0618802aa46a [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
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
          let i15 ← (if i13 == (⟨some 0, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_alloc i14 p1 mem_Alignment.«1» p2) else if i13 == (⟨some 4, 0⟩ : Zig.Ptr) then Zig.callC (Counter_alloc i14 p1 mem_Alignment.«1» p2) else if i13 == (⟨some 8, 0⟩ : Zig.Ptr) then Zig.callC (Forward_alloc i14 p1 mem_Alignment.«1» p2) else if i13 == (⟨some 12, 0⟩ : Zig.Ptr) then Zig.callC (Peak_alloc i14 p1 mem_Alignment.«1» p2) else if i13 == (⟨some 15, 0⟩ : Zig.Ptr) then Zig.callC (Quota_take i14 p1 mem_Alignment.«1» p2) else Zig.callC (Zig.extCall (Ext.call0 i13 i14 p1 mem_Alignment.«1» p2)))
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

def mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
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

def mem_Allocator_alloc__anon_a8254a5f2b74 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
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

structure Quota_giveLocals where
  deriving Inhabited

inductive Quota_giveExit where
  | ret
  | br7
  | br20

structure Peak_freeLocals where
  deriving Inhabited

inductive Peak_freeExit where
  | ret
  | br7
  | br15

structure Forward_freeLocals where
  deriving Inhabited

inductive Forward_freeExit where
  | ret
  | br7
  | br15

structure Counter_freeLocals where
  deriving Inhabited

inductive Counter_freeExit where
  | ret
  | br7
  | br15

mutual

def Peak_free [Ext] (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.ConcM Tgt (Unit) := do
  Zig.ConcM.liftMem Zig.tick
  let e ← ((do
    let i4 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i5 ← pure (i4 &&& (7 : BitVec 64))
    let i6 ← pure (i5 == (0 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site Peak_freeLocals 10 .panic))) : Zig.CM Tgt Peak_freeLocals Peak_freeExit) with
    | .br7 => (do
      let i12 ← Zig.callMC (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      let i13 ← pure i12
      let i14 ← Zig.load (mem_Allocator) 8 i13
      match ← ((do
        let i16 ← pure ((i14).vtable)
        let i17 ← Zig.callMC (Zig.ptrProject i16 (·.add 24))
        let i18 ← Zig.load (Zig.Ptr) 8 i17
        let i19 ← pure ((i14).ptr)
        let _i20 ← (if i18 == (⟨some 3, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_free i19 p1 p2 p3) else if i18 == (⟨some 7, 0⟩ : Zig.Ptr) then Zig.callC (Counter_free i19 p1 p2 p3) else if i18 == (⟨some 11, 0⟩ : Zig.Ptr) then Zig.callC (Forward_free i19 p1 p2 p3) else if i18 == (⟨some 14, 0⟩ : Zig.Ptr) then Zig.callC (Peak_free i19 p1 p2 p3) else if i18 == (⟨some 18, 0⟩ : Zig.Ptr) then Zig.callC (Quota_give i19 p1 p2 p3) else Zig.callC (Zig.extCall (Ext.call3 i18 i19 p1 p2 p3)))
        pure .br15) : Zig.CM Tgt Peak_freeLocals Peak_freeExit) with
      | .br15 => (do
        let i22 ← Zig.callMC (Zig.ptrProject i12 (·.add 24))
        let i23 ← Zig.load (BitVec 64) 8 i22
        let i24 ← pure p1.len
        let i25 ← Zig.sub false i23 i24
        let _i26 ← Zig.store (α := BitVec 64) 8 i22 i25
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Peak_freeLocals Peak_freeExit).run' (default : Peak_freeLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic
partial_fixpoint

def Forward_free [Ext] (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.ConcM Tgt (Unit) := do
  Zig.ConcM.liftMem Zig.tick
  let e ← ((do
    let i4 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i5 ← pure (i4 &&& (7 : BitVec 64))
    let i6 ← pure (i5 == (0 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site Forward_freeLocals 10 .panic))) : Zig.CM Tgt Forward_freeLocals Forward_freeExit) with
    | .br7 => (do
      let i12 ← Zig.callMC (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      let i13 ← Zig.callMC (Zig.ptrProject i12 (·.add 8))
      let i14 ← Zig.load (mem_Allocator) 8 i13
      match ← ((do
        let i16 ← pure ((i14).vtable)
        let i17 ← Zig.callMC (Zig.ptrProject i16 (·.add 24))
        let i18 ← Zig.load (Zig.Ptr) 8 i17
        let i19 ← pure ((i14).ptr)
        let _i20 ← (if i18 == (⟨some 3, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_free i19 p1 p2 p3) else if i18 == (⟨some 7, 0⟩ : Zig.Ptr) then Zig.callC (Counter_free i19 p1 p2 p3) else if i18 == (⟨some 11, 0⟩ : Zig.Ptr) then Zig.callC (Forward_free i19 p1 p2 p3) else if i18 == (⟨some 14, 0⟩ : Zig.Ptr) then Zig.callC (Peak_free i19 p1 p2 p3) else if i18 == (⟨some 18, 0⟩ : Zig.Ptr) then Zig.callC (Quota_give i19 p1 p2 p3) else Zig.callC (Zig.extCall (Ext.call3 i18 i19 p1 p2 p3)))
        pure .br15) : Zig.CM Tgt Forward_freeLocals Forward_freeExit) with
      | .br15 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Forward_freeLocals Forward_freeExit).run' (default : Forward_freeLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic
partial_fixpoint

def Counter_free [Ext] (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.ConcM Tgt (Unit) := do
  Zig.ConcM.liftMem Zig.tick
  let e ← ((do
    let i4 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i5 ← pure (i4 &&& (7 : BitVec 64))
    let i6 ← pure (i5 == (0 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site Counter_freeLocals 10 .panic))) : Zig.CM Tgt Counter_freeLocals Counter_freeExit) with
    | .br7 => (do
      let i12 ← Zig.callMC (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      let i13 ← pure i12
      let i14 ← Zig.load (mem_Allocator) 8 i13
      match ← ((do
        let i16 ← pure ((i14).vtable)
        let i17 ← Zig.callMC (Zig.ptrProject i16 (·.add 24))
        let i18 ← Zig.load (Zig.Ptr) 8 i17
        let i19 ← pure ((i14).ptr)
        let _i20 ← (if i18 == (⟨some 3, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_free i19 p1 p2 p3) else if i18 == (⟨some 7, 0⟩ : Zig.Ptr) then Zig.callC (Counter_free i19 p1 p2 p3) else if i18 == (⟨some 11, 0⟩ : Zig.Ptr) then Zig.callC (Forward_free i19 p1 p2 p3) else if i18 == (⟨some 14, 0⟩ : Zig.Ptr) then Zig.callC (Peak_free i19 p1 p2 p3) else if i18 == (⟨some 18, 0⟩ : Zig.Ptr) then Zig.callC (Quota_give i19 p1 p2 p3) else Zig.callC (Zig.extCall (Ext.call3 i18 i19 p1 p2 p3)))
        pure .br15) : Zig.CM Tgt Counter_freeLocals Counter_freeExit) with
      | .br15 => (do
        let i22 ← Zig.callMC (Zig.ptrProject i12 (·.add 16))
        let i23 ← Zig.load (BitVec 64) 8 i22
        let i24 ← pure p1.len
        let i25 ← Zig.sub false i23 i24
        let _i26 ← Zig.store (α := BitVec 64) 8 i22 i25
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Counter_freeLocals Counter_freeExit).run' (default : Counter_freeLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic
partial_fixpoint

def Quota_give [Ext] (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.ConcM Tgt (Unit) := do
  Zig.ConcM.liftMem Zig.tick
  let e ← ((do
    let i4 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i5 ← pure (i4 &&& (7 : BitVec 64))
    let i6 ← pure (i5 == (0 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site Quota_giveLocals 10 .panic))) : Zig.CM Tgt Quota_giveLocals Quota_giveExit) with
    | .br7 => (do
      let i12 ← Zig.callMC (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      let i13 ← pure i12
      let i14 ← Zig.load (BitVec 64) 8 i13
      let i15 ← pure p1.len
      let i16 ← Zig.sub false i14 i15
      let _i17 ← Zig.store (α := BitVec 64) 8 i13 i16
      let i18 ← Zig.callMC (Zig.ptrProject i12 (·.add 8))
      let i19 ← Zig.load (mem_Allocator) 8 i18
      match ← ((do
        let i21 ← pure ((i19).vtable)
        let i22 ← Zig.callMC (Zig.ptrProject i21 (·.add 24))
        let i23 ← Zig.load (Zig.Ptr) 8 i22
        let i24 ← pure ((i19).ptr)
        let _i25 ← (if i23 == (⟨some 3, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_free i24 p1 p2 p3) else if i23 == (⟨some 7, 0⟩ : Zig.Ptr) then Zig.callC (Counter_free i24 p1 p2 p3) else if i23 == (⟨some 11, 0⟩ : Zig.Ptr) then Zig.callC (Forward_free i24 p1 p2 p3) else if i23 == (⟨some 14, 0⟩ : Zig.Ptr) then Zig.callC (Peak_free i24 p1 p2 p3) else if i23 == (⟨some 18, 0⟩ : Zig.Ptr) then Zig.callC (Quota_give i24 p1 p2 p3) else Zig.callC (Zig.extCall (Ext.call3 i23 i24 p1 p2 p3)))
        pure .br20) : Zig.CM Tgt Quota_giveLocals Quota_giveExit) with
      | .br20 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Quota_giveLocals Quota_giveExit).run' (default : Quota_giveLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic
partial_fixpoint

end

attribute [zig_run] Peak_free.eq_def Forward_free.eq_def Counter_free.eq_def Quota_give.eq_def

structure mem_Allocator_free__anon_1e60e7ef40f5Locals where
  deriving Inhabited

inductive mem_Allocator_free__anon_1e60e7ef40f5Exit where
  | ret
  | br4
  | br15

def mem_Allocator_free__anon_1e60e7ef40f5 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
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
        let _i20 ← (if i18 == (⟨some 3, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_free i19 i3 i13 i14) else if i18 == (⟨some 7, 0⟩ : Zig.Ptr) then Zig.callC (Counter_free i19 i3 i13 i14) else if i18 == (⟨some 11, 0⟩ : Zig.Ptr) then Zig.callC (Forward_free i19 i3 i13 i14) else if i18 == (⟨some 14, 0⟩ : Zig.Ptr) then Zig.callC (Peak_free i19 i3 i13 i14) else if i18 == (⟨some 18, 0⟩ : Zig.Ptr) then Zig.callC (Quota_give i19 i3 i13 i14) else Zig.callC (Zig.extCall (Ext.call3 i18 i19 i3 i13 i14)))
        pure .br15) : Zig.CM Tgt mem_Allocator_free__anon_1e60e7ef40f5Locals mem_Allocator_free__anon_1e60e7ef40f5Exit) with
      | .br15 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_1e60e7ef40f5Locals mem_Allocator_free__anon_1e60e7ef40f5Exit).run' (default : mem_Allocator_free__anon_1e60e7ef40f5Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_1e60e7ef40f5

structure mem_Allocator_noRemapLocals where
  deriving Inhabited

inductive mem_Allocator_noRemapExit where
  | ret (v : Option (Zig.Ptr))

def mem_Allocator_noRemap (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) (p4 : BitVec 64) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    pure (.ret none)) : Zig.MM mem_Allocator_noRemapLocals mem_Allocator_noRemapExit).run' (default : mem_Allocator_noRemapLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_noRemap

structure mem_Allocator_noResizeLocals where
  deriving Inhabited

inductive mem_Allocator_noResizeExit where
  | ret (v : Bool)

def mem_Allocator_noResize (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) (p4 : BitVec 64) : Zig.MemM (Bool) := do
  let e ← ((do
    pure (.ret false)) : Zig.MM mem_Allocator_noResizeLocals mem_Allocator_noResizeExit).run' (default : mem_Allocator_noResizeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_noResize

structure Quota_moveLocals where
  deriving Inhabited

inductive Quota_moveExit where
  | ret (v : Option (Zig.Ptr))
  | br8
  | br18
  | br31 (v : Option (Zig.Ptr))
  | br28 (v : Zig.Ptr)

structure Forward_remapLocals where
  deriving Inhabited

inductive Forward_remapExit where
  | ret (v : Option (Zig.Ptr))
  | br8
  | br14
  | br25 (v : Option (Zig.Ptr))

mutual

def Forward_remap [Ext] (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) (p4 : BitVec 64) : Zig.ConcM Tgt (Option (Zig.Ptr)) := do
  Zig.ConcM.liftMem Zig.tick
  let e ← ((do
    let i5 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i6 ← pure (i5 &&& (7 : BitVec 64))
    let i7 ← pure (i6 == (0 : BitVec 64))
    match ← ((do
      if i7 then (do
        pure .br8)
      else (do
        throw (.site Forward_remapLocals 11 .panic))) : Zig.CM Tgt Forward_remapLocals Forward_remapExit) with
    | .br8 => (do
      let i13 ← Zig.callMC (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      match ← ((do
        let i15 ← pure i13
        let i16 ← Zig.load (BitVec 64) 8 i15
        let i17 ← pure (p3)
        let i18 ← pure (i16)
        let i19 ← pure (Zig.gt false i17 i18)
        if i19 then (do
          pure (.ret none))
        else (do
          pure .br14)) : Zig.CM Tgt Forward_remapLocals Forward_remapExit) with
      | .br14 => (do
        let i23 ← Zig.callMC (Zig.ptrProject i13 (·.add 8))
        let i24 ← Zig.load (mem_Allocator) 8 i23
        match ← ((do
          let i26 ← pure ((i24).vtable)
          let i27 ← Zig.callMC (Zig.ptrProject i26 (·.add 16))
          let i28 ← Zig.load (Zig.Ptr) 8 i27
          let i29 ← pure ((i24).ptr)
          let i30 ← (if i28 == (⟨some 2, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_remap i29 p1 p2 p3 p4) else if i28 == (⟨some 6, 0⟩ : Zig.Ptr) then Zig.callMC (mem_Allocator_noRemap i29 p1 p2 p3 p4) else if i28 == (⟨some 10, 0⟩ : Zig.Ptr) then Zig.callC (Forward_remap i29 p1 p2 p3 p4) else if i28 == (⟨some 17, 0⟩ : Zig.Ptr) then Zig.callC (Quota_move i29 p1 p2 p3 p4) else Zig.callC (Zig.extCall (Ext.call2 i28 i29 p1 p2 p3 p4)))
          pure (.br25 i30)) : Zig.CM Tgt Forward_remapLocals Forward_remapExit) with
        | .br25 v25 => (do
          pure (.ret v25))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Forward_remapLocals Forward_remapExit).run' (default : Forward_remapLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic
partial_fixpoint

def Quota_move [Ext] (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) (p4 : BitVec 64) : Zig.ConcM Tgt (Option (Zig.Ptr)) := do
  Zig.ConcM.liftMem Zig.tick
  let e ← ((do
    let i5 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i6 ← pure (i5 &&& (7 : BitVec 64))
    let i7 ← pure (i6 == (0 : BitVec 64))
    match ← ((do
      if i7 then (do
        pure .br8)
      else (do
        throw (.site Quota_moveLocals 11 .panic))) : Zig.CM Tgt Quota_moveLocals Quota_moveExit) with
    | .br8 => (do
      let i13 ← Zig.callMC (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      let i14 ← pure i13
      let i15 ← Zig.load (BitVec 64) 8 i14
      let i16 ← pure p1.len
      let i17 ← Zig.sub false i15 i16
      match ← ((do
        let i19 ← Zig.callMC (Zig.ptrProject i13 (·.add 24))
        let i20 ← Zig.load (BitVec 64) 8 i19
        let i21 ← Zig.sub false i20 i17
        let i22 ← pure (p3)
        let i23 ← pure (i21)
        let i24 ← pure (Zig.gt false i22 i23)
        if i24 then (do
          pure (.ret none))
        else (do
          pure .br18)) : Zig.CM Tgt Quota_moveLocals Quota_moveExit) with
      | .br18 => (do
        match ← ((do
          let i29 ← Zig.callMC (Zig.ptrProject i13 (·.add 8))
          let i30 ← Zig.load (mem_Allocator) 8 i29
          match ← ((do
            let i32 ← pure ((i30).vtable)
            let i33 ← Zig.callMC (Zig.ptrProject i32 (·.add 16))
            let i34 ← Zig.load (Zig.Ptr) 8 i33
            let i35 ← pure ((i30).ptr)
            let i36 ← (if i34 == (⟨some 2, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_remap i35 p1 p2 p3 p4) else if i34 == (⟨some 6, 0⟩ : Zig.Ptr) then Zig.callMC (mem_Allocator_noRemap i35 p1 p2 p3 p4) else if i34 == (⟨some 10, 0⟩ : Zig.Ptr) then Zig.callC (Forward_remap i35 p1 p2 p3 p4) else if i34 == (⟨some 17, 0⟩ : Zig.Ptr) then Zig.callC (Quota_move i35 p1 p2 p3 p4) else Zig.callC (Zig.extCall (Ext.call2 i34 i35 p1 p2 p3 p4)))
            pure (.br31 i36)) : Zig.CM Tgt Quota_moveLocals Quota_moveExit) with
          | .br31 v31 => (do
            let i38 ← Zig.callRC (Zig.optPtrIsSome v31)
            if i38 then (do
              let i40 ← Zig.optPayload v31
              pure (.br28 i40))
            else (do
              pure (.ret none)))
          | e => pure e) : Zig.CM Tgt Quota_moveLocals Quota_moveExit) with
        | .br28 v28 => (do
          let i43 ← pure i13
          let i44 ← Zig.add false i17 p3
          let _i45 ← Zig.store (α := BitVec 64) 8 i43 i44
          let i46 ← pure (some v28)
          pure (.ret i46))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Quota_moveLocals Quota_moveExit).run' (default : Quota_moveLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic
partial_fixpoint

end

attribute [zig_run] Forward_remap.eq_def Quota_move.eq_def

structure mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals where
  local20 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br9 (v : Except Zig.ErrName (Zig.Slice))
  | br4
  | br26
  | br35 (v : BitVec 64)
  | br45 (v : Option (Zig.Ptr))
  | br43
  | br64 (v : Option (Zig.Ptr))
  | br62 (v : Zig.Ptr)
  | br90
  | br99
  | br111
  | br120

def mem_Allocator_reallocAdvanced__anon_0df1ef68623e [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) (p3 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s20 ← Zig.allocStack 24 8
  let e ← ((do
    match ← ((do
      let i5 ← pure p1.len
      let i6 ← pure (i5)
      let i7 ← pure (i6 == (0 : BitVec 64))
      if i7 then (do
        match ← ((do
          let i10 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43 p0 p2 p3)
          match i10 with
          | .error _ => (do
            let i12 ← Zig.callRC (Zig.unwrapErr i10)
            let i13 ← pure ((.error i12) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i13))
          | .ok v11 => (do
            let i15 ← pure v11
            let i16 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
            let i17 ← pure (⟨i15, i16⟩ : Zig.Slice)
            let i18 ← pure ((.ok i17) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i18))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
        | .br9 v9 => (do
          let i20 ← pure (← get).local20
          let _i21 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i20 v9)
          let i22 ← pure (i20)
          let i23 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i22)
          pure (.ret i23))
        | e => pure e)
      else (do
        pure .br4)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
    | .br4 => (do
      match ← ((do
        let i27 ← pure (p2)
        let i28 ← pure (i27 == (0 : BitVec 64))
        if i28 then (do
          let _i30 ← Zig.callC (mem_Allocator_free__anon_1e60e7ef40f5 p0 p1)
          pure (.ret (.ok (⟨(⟨none, 18446744073709551615⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice) : Except Zig.ErrName (Zig.Slice))))
        else (do
          pure .br26)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
      | .br26 => (do
        let i33 ← Zig.callMC (mem_absorbSentinel__anon_7342b53a30ed p1)
        let i34 ← pure (i33)
        match ← ((do
          let i36 ← Zig.callRC (math_mul__anon_44faaf286c79 (1 : BitVec 64) p2)
          let i37 ← pure (Zig.isNonErr i36)
          if i37 then (do
            let i39 ← Zig.callRC (Zig.unwrapPayload i36)
            pure (.br35 i39))
          else (do
            let _i41 ← Zig.callRC (Zig.unwrapErr i36)
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice))))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
        | .br35 v35 => (do
          match ← ((do
            let i44 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
            match ← ((do
              let i46 ← pure ((p0).vtable)
              let i47 ← Zig.callMC (Zig.ptrProject i46 (·.add 16))
              let i48 ← Zig.load (Zig.Ptr) 8 i47
              let i49 ← pure ((p0).ptr)
              let i50 ← (if i48 == (⟨some 2, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_remap i49 i34 i44 v35 p3) else if i48 == (⟨some 6, 0⟩ : Zig.Ptr) then Zig.callMC (mem_Allocator_noRemap i49 i34 i44 v35 p3) else if i48 == (⟨some 10, 0⟩ : Zig.Ptr) then Zig.callC (Forward_remap i49 i34 i44 v35 p3) else if i48 == (⟨some 17, 0⟩ : Zig.Ptr) then Zig.callC (Quota_move i49 i34 i44 v35 p3) else Zig.callC (Zig.extCall (Ext.call2 i48 i49 i34 i44 v35 p3)))
              pure (.br45 i50)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
            | .br45 v45 => (do
              let i52 ← Zig.callRC (Zig.optPtrIsSome v45)
              if i52 then (do
                let i54 ← Zig.optPayload v45
                let i55 ← pure i54
                let i56 ← Zig.sub false v35 (0 : BitVec 64) (safe := false)
                let i57 ← pure (⟨i55, i56⟩ : Zig.Slice)
                let i58 ← pure (i57)
                let i59 ← pure ((.ok i58) : Except Zig.ErrName (Zig.Slice))
                pure (.ret i59))
              else (do
                pure .br43))
            | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
          | .br43 => (do
            match ← ((do
              let i63 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
              match ← ((do
                let i65 ← pure ((p0).vtable)
                let i66 ← pure i65
                let i67 ← Zig.load (Zig.Ptr) 8 i66
                let i68 ← pure ((p0).ptr)
                let i69 ← (if i67 == (⟨some 0, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_alloc i68 v35 i63 p3) else if i67 == (⟨some 4, 0⟩ : Zig.Ptr) then Zig.callC (Counter_alloc i68 v35 i63 p3) else if i67 == (⟨some 8, 0⟩ : Zig.Ptr) then Zig.callC (Forward_alloc i68 v35 i63 p3) else if i67 == (⟨some 12, 0⟩ : Zig.Ptr) then Zig.callC (Peak_alloc i68 v35 i63 p3) else if i67 == (⟨some 15, 0⟩ : Zig.Ptr) then Zig.callC (Quota_take i68 v35 i63 p3) else Zig.callC (Zig.extCall (Ext.call0 i67 i68 v35 i63 p3)))
                pure (.br64 i69)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
              | .br64 v64 => (do
                let i71 ← Zig.callRC (Zig.optPtrIsSome v64)
                if i71 then (do
                  let i73 ← Zig.optPayload v64
                  pure (.br62 i73))
                else (do
                  pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice)))))
              | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
            | .br62 v62 => (do
              let i76 ← pure i34.len
              let i77 ← pure (v35)
              let i78 ← pure (i76)
              let i79 ← pure (Zig.min false i77 i78)
              let i80 ← pure v62
              let i81 ← pure (i79)
              let i82 ← Zig.sub false i81 (0 : BitVec 64) (safe := false)
              let i83 ← pure (⟨i80, i82⟩ : Zig.Slice)
              let i84 ← pure i34.ptr
              let i85 ← pure i84
              let i86 ← pure (i79)
              let i87 ← Zig.sub false i86 (0 : BitVec 64) (safe := false)
              let i88 ← pure i34.len
              let i89 ← pure (Zig.le false i86 i88)
              match ← ((do
                if i89 then (do
                  pure .br90)
                else (do
                  throw (.site mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals 93 .outOfBounds))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
              | .br90 => (do
                let i95 ← Zig.callMC (Zig.checkSliceEnd i34.len (0 : BitVec 64) i87 0 >>= fun _ => pure (⟨i85, i87⟩ : Zig.Slice))
                let i96 ← pure i83.len
                let i97 ← pure i95.len
                let i98 ← pure (i96 == i97)
                match ← ((do
                  if i98 then (do
                    pure .br99)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals 102 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
                | .br99 => (do
                  let i104 ← pure i95.ptr
                  let i105 ← pure i83.ptr
                  let i106 ← Zig.callMC (Zig.ptrProject i104 (·.elem 1 i96))
                  let i107 ← Zig.callMC (Zig.ptrProject i105 (·.elem 1 i96))
                  let i108 ← Zig.callMC (Zig.ptrLe i106 i105)
                  let i109 ← Zig.callMC (Zig.ptrLe i107 i104)
                  let i110 ← pure (i108 || i109)
                  match ← ((do
                    if i110 then (do
                      pure .br111)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals 114 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
                  | .br111 => (do
                    let _i116 ← Zig.callMC (Zig.memcpy 1 1 1 i83.ptr i104 i83.len i95.len)
                    let _i117 ← pure i34.len
                    let _i118 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i34.ptr i34.len none)
                    let i119 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
                    match ← ((do
                      let i121 ← pure ((p0).vtable)
                      let i122 ← Zig.callMC (Zig.ptrProject i121 (·.add 24))
                      let i123 ← Zig.load (Zig.Ptr) 8 i122
                      let i124 ← pure ((p0).ptr)
                      let _i125 ← (if i123 == (⟨some 3, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_free i124 i34 i119 p3) else if i123 == (⟨some 7, 0⟩ : Zig.Ptr) then Zig.callC (Counter_free i124 i34 i119 p3) else if i123 == (⟨some 11, 0⟩ : Zig.Ptr) then Zig.callC (Forward_free i124 i34 i119 p3) else if i123 == (⟨some 14, 0⟩ : Zig.Ptr) then Zig.callC (Peak_free i124 i34 i119 p3) else if i123 == (⟨some 18, 0⟩ : Zig.Ptr) then Zig.callC (Quota_give i124 i34 i119 p3) else Zig.callC (Zig.extCall (Ext.call3 i123 i124 i34 i119 p3)))
                      pure .br120) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
                    | .br120 => (do
                      let i127 ← pure v62
                      let i128 ← Zig.sub false v35 (0 : BitVec 64) (safe := false)
                      let i129 ← pure (⟨i127, i128⟩ : Zig.Slice)
                      let i130 ← pure (i129)
                      let i131 ← pure ((.ok i130) : Except Zig.ErrName (Zig.Slice))
                      pure (.ret i131))
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit).run' { (default : mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals) with local20 := s20 }
  Zig.free s20
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_reallocAdvanced__anon_0df1ef68623e

structure mem_Allocator_realloc__anon_af0c43114565Locals where
  deriving Inhabited

inductive mem_Allocator_realloc__anon_af0c43114565Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_realloc__anon_af0c43114565 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.callMC Zig.returnAddress
    let i4 ← Zig.callC (mem_Allocator_reallocAdvanced__anon_0df1ef68623e p0 p1 p2 i3)
    pure (.ret i4)) : Zig.CM Tgt mem_Allocator_realloc__anon_af0c43114565Locals mem_Allocator_realloc__anon_af0c43114565Exit).run' (default : mem_Allocator_realloc__anon_af0c43114565Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_realloc__anon_af0c43114565

structure Quota_growLocals where
  deriving Inhabited

inductive Quota_growExit where
  | ret (v : Bool)
  | br8
  | br18
  | br31 (v : Bool)
  | br28

structure Forward_resizeLocals where
  deriving Inhabited

inductive Forward_resizeExit where
  | ret (v : Bool)
  | br8
  | br14
  | br25 (v : Bool)

structure Counter_resizeLocals where
  deriving Inhabited

inductive Counter_resizeExit where
  | ret (v : Bool)
  | br8
  | br18
  | br29 (v : Bool)
  | br26

mutual

def Forward_resize [Ext] (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) (p4 : BitVec 64) : Zig.ConcM Tgt (Bool) := do
  Zig.ConcM.liftMem Zig.tick
  let e ← ((do
    let i5 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i6 ← pure (i5 &&& (7 : BitVec 64))
    let i7 ← pure (i6 == (0 : BitVec 64))
    match ← ((do
      if i7 then (do
        pure .br8)
      else (do
        throw (.site Forward_resizeLocals 11 .panic))) : Zig.CM Tgt Forward_resizeLocals Forward_resizeExit) with
    | .br8 => (do
      let i13 ← Zig.callMC (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      match ← ((do
        let i15 ← pure i13
        let i16 ← Zig.load (BitVec 64) 8 i15
        let i17 ← pure (p3)
        let i18 ← pure (i16)
        let i19 ← pure (Zig.gt false i17 i18)
        if i19 then (do
          pure (.ret false))
        else (do
          pure .br14)) : Zig.CM Tgt Forward_resizeLocals Forward_resizeExit) with
      | .br14 => (do
        let i23 ← Zig.callMC (Zig.ptrProject i13 (·.add 8))
        let i24 ← Zig.load (mem_Allocator) 8 i23
        match ← ((do
          let i26 ← pure ((i24).vtable)
          let i27 ← Zig.callMC (Zig.ptrProject i26 (·.add 8))
          let i28 ← Zig.load (Zig.Ptr) 8 i27
          let i29 ← pure ((i24).ptr)
          let i30 ← (if i28 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_resize i29 p1 p2 p3 p4) else if i28 == (⟨some 5, 0⟩ : Zig.Ptr) then Zig.callC (Counter_resize i29 p1 p2 p3 p4) else if i28 == (⟨some 9, 0⟩ : Zig.Ptr) then Zig.callC (Forward_resize i29 p1 p2 p3 p4) else if i28 == (⟨some 13, 0⟩ : Zig.Ptr) then Zig.callMC (mem_Allocator_noResize i29 p1 p2 p3 p4) else if i28 == (⟨some 16, 0⟩ : Zig.Ptr) then Zig.callC (Quota_grow i29 p1 p2 p3 p4) else Zig.callC (Zig.extCall (Ext.call1 i28 i29 p1 p2 p3 p4)))
          pure (.br25 i30)) : Zig.CM Tgt Forward_resizeLocals Forward_resizeExit) with
        | .br25 v25 => (do
          pure (.ret v25))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Forward_resizeLocals Forward_resizeExit).run' (default : Forward_resizeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic
partial_fixpoint

def Counter_resize [Ext] (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) (p4 : BitVec 64) : Zig.ConcM Tgt (Bool) := do
  Zig.ConcM.liftMem Zig.tick
  let e ← ((do
    let i5 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i6 ← pure (i5 &&& (7 : BitVec 64))
    let i7 ← pure (i6 == (0 : BitVec 64))
    match ← ((do
      if i7 then (do
        pure .br8)
      else (do
        throw (.site Counter_resizeLocals 11 .panic))) : Zig.CM Tgt Counter_resizeLocals Counter_resizeExit) with
    | .br8 => (do
      let i13 ← Zig.callMC (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      let i14 ← Zig.callMC (Zig.ptrProject i13 (·.add 16))
      let i15 ← Zig.load (BitVec 64) 8 i14
      let i16 ← pure p1.len
      let i17 ← Zig.sub false i15 i16
      match ← ((do
        let i19 ← Zig.sub false (18446744073709551615 : BitVec 64) i17
        let i20 ← pure (p3)
        let i21 ← pure (i19)
        let i22 ← pure (Zig.gt false i20 i21)
        if i22 then (do
          pure (.ret false))
        else (do
          pure .br18)) : Zig.CM Tgt Counter_resizeLocals Counter_resizeExit) with
      | .br18 => (do
        match ← ((do
          let i27 ← pure i13
          let i28 ← Zig.load (mem_Allocator) 8 i27
          match ← ((do
            let i30 ← pure ((i28).vtable)
            let i31 ← Zig.callMC (Zig.ptrProject i30 (·.add 8))
            let i32 ← Zig.load (Zig.Ptr) 8 i31
            let i33 ← pure ((i28).ptr)
            let i34 ← (if i32 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_resize i33 p1 p2 p3 p4) else if i32 == (⟨some 5, 0⟩ : Zig.Ptr) then Zig.callC (Counter_resize i33 p1 p2 p3 p4) else if i32 == (⟨some 9, 0⟩ : Zig.Ptr) then Zig.callC (Forward_resize i33 p1 p2 p3 p4) else if i32 == (⟨some 13, 0⟩ : Zig.Ptr) then Zig.callMC (mem_Allocator_noResize i33 p1 p2 p3 p4) else if i32 == (⟨some 16, 0⟩ : Zig.Ptr) then Zig.callC (Quota_grow i33 p1 p2 p3 p4) else Zig.callC (Zig.extCall (Ext.call1 i32 i33 p1 p2 p3 p4)))
            pure (.br29 i34)) : Zig.CM Tgt Counter_resizeLocals Counter_resizeExit) with
          | .br29 v29 => (do
            let i36 ← pure (!v29)
            if i36 then (do
              pure (.ret false))
            else (do
              pure .br26))
          | e => pure e) : Zig.CM Tgt Counter_resizeLocals Counter_resizeExit) with
        | .br26 => (do
          let i40 ← Zig.callMC (Zig.ptrProject i13 (·.add 16))
          let i41 ← Zig.add false i17 p3
          let _i42 ← Zig.store (α := BitVec 64) 8 i40 i41
          pure (.ret true))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Counter_resizeLocals Counter_resizeExit).run' (default : Counter_resizeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic
partial_fixpoint

def Quota_grow [Ext] (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) (p4 : BitVec 64) : Zig.ConcM Tgt (Bool) := do
  Zig.ConcM.liftMem Zig.tick
  let e ← ((do
    let i5 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i6 ← pure (i5 &&& (7 : BitVec 64))
    let i7 ← pure (i6 == (0 : BitVec 64))
    match ← ((do
      if i7 then (do
        pure .br8)
      else (do
        throw (.site Quota_growLocals 11 .panic))) : Zig.CM Tgt Quota_growLocals Quota_growExit) with
    | .br8 => (do
      let i13 ← Zig.callMC (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      let i14 ← pure i13
      let i15 ← Zig.load (BitVec 64) 8 i14
      let i16 ← pure p1.len
      let i17 ← Zig.sub false i15 i16
      match ← ((do
        let i19 ← Zig.callMC (Zig.ptrProject i13 (·.add 24))
        let i20 ← Zig.load (BitVec 64) 8 i19
        let i21 ← Zig.sub false i20 i17
        let i22 ← pure (p3)
        let i23 ← pure (i21)
        let i24 ← pure (Zig.gt false i22 i23)
        if i24 then (do
          pure (.ret false))
        else (do
          pure .br18)) : Zig.CM Tgt Quota_growLocals Quota_growExit) with
      | .br18 => (do
        match ← ((do
          let i29 ← Zig.callMC (Zig.ptrProject i13 (·.add 8))
          let i30 ← Zig.load (mem_Allocator) 8 i29
          match ← ((do
            let i32 ← pure ((i30).vtable)
            let i33 ← Zig.callMC (Zig.ptrProject i32 (·.add 8))
            let i34 ← Zig.load (Zig.Ptr) 8 i33
            let i35 ← pure ((i30).ptr)
            let i36 ← (if i34 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_resize i35 p1 p2 p3 p4) else if i34 == (⟨some 5, 0⟩ : Zig.Ptr) then Zig.callC (Counter_resize i35 p1 p2 p3 p4) else if i34 == (⟨some 9, 0⟩ : Zig.Ptr) then Zig.callC (Forward_resize i35 p1 p2 p3 p4) else if i34 == (⟨some 13, 0⟩ : Zig.Ptr) then Zig.callMC (mem_Allocator_noResize i35 p1 p2 p3 p4) else if i34 == (⟨some 16, 0⟩ : Zig.Ptr) then Zig.callC (Quota_grow i35 p1 p2 p3 p4) else Zig.callC (Zig.extCall (Ext.call1 i34 i35 p1 p2 p3 p4)))
            pure (.br31 i36)) : Zig.CM Tgt Quota_growLocals Quota_growExit) with
          | .br31 v31 => (do
            let i38 ← pure (!v31)
            if i38 then (do
              pure (.ret false))
            else (do
              pure .br28))
          | e => pure e) : Zig.CM Tgt Quota_growLocals Quota_growExit) with
        | .br28 => (do
          let i42 ← pure i13
          let i43 ← Zig.add false i17 p3
          let _i44 ← Zig.store (α := BitVec 64) 8 i42 i43
          pure (.ret true))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt Quota_growLocals Quota_growExit).run' (default : Quota_growLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic
partial_fixpoint

end

attribute [zig_run] Forward_resize.eq_def Counter_resize.eq_def Quota_grow.eq_def

structure mem_Allocator_resize__anon_ec6bca265858Locals where
  deriving Inhabited

inductive mem_Allocator_resize__anon_ec6bca265858Exit where
  | ret (v : Bool)
  | br3
  | br10
  | br19 (v : BitVec 64)
  | br29 (v : Bool)

def mem_Allocator_resize__anon_ec6bca265858 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p2)
      let i5 ← pure (i4 == (0 : BitVec 64))
      if i5 then (do
        let _i7 ← Zig.callC (mem_Allocator_free__anon_1e60e7ef40f5 p0 p1)
        pure (.ret true))
      else (do
        pure .br3)) : Zig.CM Tgt mem_Allocator_resize__anon_ec6bca265858Locals mem_Allocator_resize__anon_ec6bca265858Exit) with
    | .br3 => (do
      match ← ((do
        let i11 ← pure p1.len
        let i12 ← pure (i11)
        let i13 ← pure (i12 == (0 : BitVec 64))
        if i13 then (do
          pure (.ret false))
        else (do
          pure .br10)) : Zig.CM Tgt mem_Allocator_resize__anon_ec6bca265858Locals mem_Allocator_resize__anon_ec6bca265858Exit) with
      | .br10 => (do
        let i17 ← Zig.callMC (mem_absorbSentinel__anon_7342b53a30ed p1)
        let i18 ← pure (i17)
        match ← ((do
          let i20 ← Zig.callRC (math_mul__anon_44faaf286c79 (1 : BitVec 64) p2)
          let i21 ← pure (Zig.isNonErr i20)
          if i21 then (do
            let i23 ← Zig.callRC (Zig.unwrapPayload i20)
            pure (.br19 i23))
          else (do
            let _i25 ← Zig.callRC (Zig.unwrapErr i20)
            pure (.ret false))) : Zig.CM Tgt mem_Allocator_resize__anon_ec6bca265858Locals mem_Allocator_resize__anon_ec6bca265858Exit) with
        | .br19 v19 => (do
          let i27 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
          let i28 ← Zig.callMC Zig.returnAddress
          match ← ((do
            let i30 ← pure ((p0).vtable)
            let i31 ← Zig.callMC (Zig.ptrProject i30 (·.add 8))
            let i32 ← Zig.load (Zig.Ptr) 8 i31
            let i33 ← pure ((p0).ptr)
            let i34 ← (if i32 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_resize i33 i18 i27 v19 i28) else if i32 == (⟨some 5, 0⟩ : Zig.Ptr) then Zig.callC (Counter_resize i33 i18 i27 v19 i28) else if i32 == (⟨some 9, 0⟩ : Zig.Ptr) then Zig.callC (Forward_resize i33 i18 i27 v19 i28) else if i32 == (⟨some 13, 0⟩ : Zig.Ptr) then Zig.callMC (mem_Allocator_noResize i33 i18 i27 v19 i28) else if i32 == (⟨some 16, 0⟩ : Zig.Ptr) then Zig.callC (Quota_grow i33 i18 i27 v19 i28) else Zig.callC (Zig.extCall (Ext.call1 i32 i33 i18 i27 v19 i28)))
            pure (.br29 i34)) : Zig.CM Tgt mem_Allocator_resize__anon_ec6bca265858Locals mem_Allocator_resize__anon_ec6bca265858Exit) with
          | .br29 v29 => (do
            pure (.ret v29))
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_resize__anon_ec6bca265858Locals mem_Allocator_resize__anon_ec6bca265858Exit).run' (default : mem_Allocator_resize__anon_ec6bca265858Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_resize__anon_ec6bca265858

structure Counter_allocatorLocals where
  local1 : mem_Allocator
  deriving Inhabited

inductive Counter_allocatorExit where
  | ret (v : mem_Allocator)

def Counter_allocator (p0 : Zig.Ptr) : Zig.MemM (mem_Allocator) := do
  let e ← ((do
    let i3 ← pure (p0)
    let _i4 ← modify (fun s => { s with local1 := { s.local1 with ptr := i3 } })
    let _i6 ← modify (fun s => { s with local1 := { s.local1 with vtable := (⟨some 21, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM Counter_allocatorLocals Counter_allocatorExit).run' (default : Counter_allocatorLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Counter_allocator

structure Counter_initLocals where
  local1 : Counter
  deriving Inhabited

inductive Counter_initExit where
  | ret (v : Counter)

def Counter_init (p0 : mem_Allocator) : Zig.MemM (Counter) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local1 := { s.local1 with child := p0 } })
    let _i5 ← modify (fun s => { s with local1 := { s.local1 with live := (0 : BitVec 64) } })
    let _i7 ← modify (fun s => { s with local1 := { s.local1 with owner := (3 : BitVec 32) } })
    pure (.ret (← get).local1)) : Zig.MM Counter_initLocals Counter_initExit).run' (default : Counter_initLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Counter_init

structure Forward_allocatorLocals where
  local1 : mem_Allocator
  deriving Inhabited

inductive Forward_allocatorExit where
  | ret (v : mem_Allocator)

def Forward_allocator (p0 : Zig.Ptr) : Zig.MemM (mem_Allocator) := do
  let e ← ((do
    let i3 ← pure (p0)
    let _i4 ← modify (fun s => { s with local1 := { s.local1 with ptr := i3 } })
    let _i6 ← modify (fun s => { s with local1 := { s.local1 with vtable := (⟨some 22, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM Forward_allocatorLocals Forward_allocatorExit).run' (default : Forward_allocatorLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Forward_allocator

structure Forward_initLocals where
  local2 : Forward
  deriving Inhabited

inductive Forward_initExit where
  | ret (v : Forward)

def Forward_init (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.MemM (Forward) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local2 := { s.local2 with largest := p1 } })
    let _i6 ← modify (fun s => { s with local2 := { s.local2 with child := p0 } })
    let _i8 ← modify (fun s => { s with local2 := { s.local2 with id_air2lean1 := (5 : BitVec 32) } })
    pure (.ret (← get).local2)) : Zig.MM Forward_initLocals Forward_initExit).run' (default : Forward_initLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Forward_init

structure Peak_allocatorLocals where
  local1 : mem_Allocator
  deriving Inhabited

inductive Peak_allocatorExit where
  | ret (v : mem_Allocator)

def Peak_allocator (p0 : Zig.Ptr) : Zig.MemM (mem_Allocator) := do
  let e ← ((do
    let i3 ← pure (p0)
    let _i4 ← modify (fun s => { s with local1 := { s.local1 with ptr := i3 } })
    let _i6 ← modify (fun s => { s with local1 := { s.local1 with vtable := (⟨some 23, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM Peak_allocatorLocals Peak_allocatorExit).run' (default : Peak_allocatorLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Peak_allocator

structure Peak_initLocals where
  local2 : Peak
  deriving Inhabited

inductive Peak_initExit where
  | ret (v : Peak)

def Peak_init (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.MemM (Peak) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local2 := { s.local2 with child := p0 } })
    let _i6 ← modify (fun s => { s with local2 := { s.local2 with limit := p1 } })
    let _i8 ← modify (fun s => { s with local2 := { s.local2 with used := (0 : BitVec 64) } })
    let _i10 ← modify (fun s => { s with local2 := { s.local2 with peak := (0 : BitVec 64) } })
    pure (.ret (← get).local2)) : Zig.MM Peak_initLocals Peak_initExit).run' (default : Peak_initLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Peak_init

structure Quota_allocatorLocals where
  local1 : mem_Allocator
  deriving Inhabited

inductive Quota_allocatorExit where
  | ret (v : mem_Allocator)

def Quota_allocator (p0 : Zig.Ptr) : Zig.MemM (mem_Allocator) := do
  let e ← ((do
    let i3 ← pure (p0)
    let _i4 ← modify (fun s => { s with local1 := { s.local1 with ptr := i3 } })
    let _i6 ← modify (fun s => { s with local1 := { s.local1 with vtable := (⟨some 24, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM Quota_allocatorLocals Quota_allocatorExit).run' (default : Quota_allocatorLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Quota_allocator

structure Quota_initLocals where
  local2 : Quota
  deriving Inhabited

inductive Quota_initExit where
  | ret (v : Quota)

def Quota_init (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.MemM (Quota) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local2 := { s.local2 with out := (0 : BitVec 64) } })
    let _i6 ← modify (fun s => { s with local2 := { s.local2 with tag := (7 : BitVec 32) } })
    let _i8 ← modify (fun s => { s with local2 := { s.local2 with child := p0 } })
    let _i10 ← modify (fun s => { s with local2 := { s.local2 with cap := p1 } })
    let _i12 ← modify (fun s => { s with local2 := { s.local2 with seed := (1 : BitVec 64) } })
    pure (.ret (← get).local2)) : Zig.MM Quota_initLocals Quota_initExit).run' (default : Quota_initLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Quota_init

structure Twin_allocatorLocals where
  deriving Inhabited

inductive Twin_allocatorExit where
  | ret (v : mem_Allocator)

def Twin_allocator (p0 : Zig.Ptr) : Zig.MemM (mem_Allocator) := do
  let e ← ((do
    let i1 ← pure p0
    let i2 ← Zig.load (mem_Allocator) 8 i1
    pure (.ret i2)) : Zig.MM Twin_allocatorLocals Twin_allocatorExit).run' (default : Twin_allocatorLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Twin_allocator

structure Shadow_sameChildLocals where
  deriving Inhabited

inductive Shadow_sameChildExit where
  | ret (v : Bool)
  | br8 (v : Bool)

def Shadow_sameChild (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← pure i2
    let i4 ← Zig.load (Zig.Ptr) 8 i3
    let i5 ← Zig.callM (Twin_allocator p1)
    let i6 ← pure ((i5).ptr)
    let i7 ← Zig.callM (Zig.ptrEqAddr i4 i6)
    match ← ((do
      if i7 then (do
        let i10 ← Zig.callM (Zig.ptrProject p0 (·.add 16))
        let i11 ← Zig.load (BitVec 32) 4 i10
        let i12 ← Zig.callM (Zig.ptrProject p1 (·.add 16))
        let i13 ← Zig.load (BitVec 32) 4 i12
        let i14 ← pure (i11 == i13)
        pure (.br8 i14))
      else (do
        pure (.br8 false))) : Zig.MM Shadow_sameChildLocals Shadow_sameChildExit) with
    | .br8 v8 => (do
      pure (.ret v8))
    | e => pure e) : Zig.MM Shadow_sameChildLocals Shadow_sameChildExit).run' (default : Shadow_sameChildLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Shadow_sameChild

structure clientLocals where
  s : Zig.Slice
  deriving Inhabited

inductive clientExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br12
  | br19 (v : Zig.Slice)
  | br37
  | br48
  | br58
  | br69

def client [Ext] (p0 : mem_Allocator) (p1 : BitVec 8) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let e ← ((do
    let i3 ← Zig.callC (mem_Allocator_alloc__anon_a8254a5f2b74 p0 (4 : BitVec 64))
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callRC (Zig.unwrapErr i3)
      let i6 ← pure ((.error i5) : Except Zig.ErrName (BitVec 32))
      pure (.ret i6))
    | .ok v4 => (do
      let _i8 ← modify (fun s => { s with s := v4 })
      let i9 ← pure ((← get).s)
      let _i10 ← pure i9.len
      let _i11 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i9.ptr i9.len (some p1))
      match ← ((do
        let i13 ← pure ((← get).s)
        let i14 ← Zig.callC (mem_Allocator_resize__anon_ec6bca265858 p0 i13 (8 : BitVec 64))
        if i14 then (do
          let _i17 ← modify (fun s => { s with s := { s.s with len := (8 : BitVec 64) } })
          pure .br12)
        else (do
          match ← ((do
            let i20 ← pure ((← get).s)
            let i21 ← Zig.callC (mem_Allocator_realloc__anon_af0c43114565 p0 i20 (8 : BitVec 64))
            let i22 ← pure (Zig.isNonErr i21)
            if i22 then (do
              let i24 ← Zig.callRC (Zig.unwrapPayload i21)
              pure (.br19 i24))
            else (do
              let _i26 ← Zig.callRC (Zig.unwrapErr i21)
              let i27 ← Zig.callRC (Zig.unwrapErr i21)
              let i28 ← pure ((← get).s)
              let _i29 ← Zig.callC (mem_Allocator_free__anon_1e60e7ef40f5 p0 i28)
              let i30 ← pure ((.error i27) : Except Zig.ErrName (BitVec 32))
              pure (.ret i30))) : Zig.CM Tgt clientLocals clientExit) with
          | .br19 v19 => (do
            let _i32 ← modify (fun s => { s with s := v19 })
            pure .br12)
          | e => pure e)) : Zig.CM Tgt clientLocals clientExit) with
      | .br12 => (do
        let i34 ← pure ((← get).s)
        let i35 ← pure i34.len
        let i36 ← pure (Zig.lt false (7 : BitVec 64) i35)
        match ← ((do
          if i36 then (do
            pure .br37)
          else (do
            throw (.site clientLocals 40 .outOfBounds))) : Zig.CM Tgt clientLocals clientExit) with
        | .br37 => (do
          let i42 ← Zig.callMC (Zig.checkIndex i34.len (7 : BitVec 64)) >>= fun _ => Zig.callMC (Zig.ptrProject i34.ptr (·.elem 1 (7 : BitVec 64)))
          let i43 ← pure (Zig.addWrap p1 (1 : BitVec 8))
          let _i44 ← Zig.store (α := BitVec 8) 1 i42 i43
          let i45 ← pure ((← get).s)
          let i46 ← pure i45.len
          let i47 ← pure (Zig.lt false (0 : BitVec 64) i46)
          match ← ((do
            if i47 then (do
              pure .br48)
            else (do
              throw (.site clientLocals 51 .outOfBounds))) : Zig.CM Tgt clientLocals clientExit) with
          | .br48 => (do
            let i53 ← Zig.callMC (Zig.checkIndex i45.len (0 : BitVec 64) >>= fun _ => Zig.load (BitVec 8) 1 (i45.ptr.elem 1 (0 : BitVec 64)))
            let i54 ← Zig.intCast false false 32 i53 (safe := false)
            let i55 ← pure ((← get).s)
            let i56 ← pure i55.len
            let i57 ← pure (Zig.lt false (3 : BitVec 64) i56)
            match ← ((do
              if i57 then (do
                pure .br58)
              else (do
                throw (.site clientLocals 61 .outOfBounds))) : Zig.CM Tgt clientLocals clientExit) with
            | .br58 => (do
              let i63 ← Zig.callMC (Zig.checkIndex i55.len (3 : BitVec 64) >>= fun _ => Zig.load (BitVec 8) 1 (i55.ptr.elem 1 (3 : BitVec 64)))
              let i64 ← Zig.intCast false false 32 i63 (safe := false)
              let i65 ← Zig.add false i54 i64
              let i66 ← pure ((← get).s)
              let i67 ← pure i66.len
              let i68 ← pure (Zig.lt false (7 : BitVec 64) i67)
              match ← ((do
                if i68 then (do
                  pure .br69)
                else (do
                  throw (.site clientLocals 72 .outOfBounds))) : Zig.CM Tgt clientLocals clientExit) with
              | .br69 => (do
                let i74 ← Zig.callMC (Zig.checkIndex i66.len (7 : BitVec 64) >>= fun _ => Zig.load (BitVec 8) 1 (i66.ptr.elem 1 (7 : BitVec 64)))
                let i75 ← Zig.intCast false false 32 i74 (safe := false)
                let i76 ← Zig.add false i65 i75
                let i77 ← pure ((← get).s)
                let _i78 ← Zig.callC (mem_Allocator_free__anon_1e60e7ef40f5 p0 i77)
                let i79 ← pure ((.ok i76) : Except Zig.ErrName (BitVec 32))
                pure (.ret i79))
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt clientLocals clientExit).run' (default : clientLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] client

structure wrappers_clientLocals where
  fba : Zig.Ptr
  forward : Zig.Ptr
  counter : Zig.Ptr
  quota : Zig.Ptr
  peak : Zig.Ptr
  deriving Inhabited

inductive wrappers_clientExit where
  | ret (v : BitVec 64)
  | br17 (v : BitVec 32)
  | br31 (v : Bool)
  | br26
  | br46

def wrappers_client [Ext] (p0 : BitVec 8) (p1 : BitVec 64) : Zig.ConcM Tgt (BitVec 64) := do
  let s2 ← Zig.allocStack 24 8
  let s5 ← Zig.allocStack 32 8
  let s9 ← Zig.allocStack 32 8
  let s13 ← Zig.allocStack 48 8
  let s42 ← Zig.allocStack 40 8
  let e ← ((do
    let i2 ← pure (← get).fba
    let i3 ← Zig.callMC (heap_FixedBufferAllocator_init (⟨(⟨some 19, 0⟩ : Zig.Ptr), (32 : BitVec 64)⟩ : Zig.Slice))
    let _i4 ← Zig.store (α := heap_FixedBufferAllocator) 8 i2 i3
    let i5 ← pure (← get).forward
    let i6 ← Zig.callMC (heap_FixedBufferAllocator_allocator i2)
    let i7 ← Zig.callMC (Forward_init i6 (16 : BitVec 64))
    let _i8 ← Zig.store (α := Forward) 8 i5 i7
    let i9 ← pure (← get).counter
    let i10 ← Zig.callMC (Forward_allocator i5)
    let i11 ← Zig.callMC (Counter_init i10)
    let _i12 ← Zig.store (α := Counter) 8 i9 i11
    let i13 ← pure (← get).quota
    let i14 ← Zig.callMC (Counter_allocator i9)
    let i15 ← Zig.callMC (Quota_init i14 p1)
    let _i16 ← Zig.store (α := Quota) 8 i13 i15
    match ← ((do
      let i18 ← Zig.callMC (Quota_allocator i13)
      let i19 ← Zig.callC (client i18 p0)
      let i20 ← pure (Zig.isNonErr i19)
      if i20 then (do
        let i22 ← Zig.callRC (Zig.unwrapPayload i19)
        pure (.br17 i22))
      else (do
        let _i24 ← Zig.callRC (Zig.unwrapErr i19)
        pure (.br17 (1000 : BitVec 32)))) : Zig.CM Tgt wrappers_clientLocals wrappers_clientExit) with
    | .br17 v17 => (do
      match ← ((do
        let i27 ← pure i13
        let i28 ← Zig.load (BitVec 64) 8 i27
        let i29 ← pure (i28)
        let i30 ← pure (i29 != (0 : BitVec 64))
        match ← ((do
          if i30 then (do
            pure (.br31 true))
          else (do
            let i34 ← Zig.callMC (Zig.ptrProject i9 (·.add 16))
            let i35 ← Zig.load (BitVec 64) 8 i34
            let i36 ← pure (i35)
            let i37 ← pure (i36 != (0 : BitVec 64))
            pure (.br31 i37))) : Zig.CM Tgt wrappers_clientLocals wrappers_clientExit) with
        | .br31 v31 => (do
          if v31 then (do
            pure (.ret (2000 : BitVec 64)))
          else (do
            pure .br26))
        | e => pure e) : Zig.CM Tgt wrappers_clientLocals wrappers_clientExit) with
      | .br26 => (do
        let i42 ← pure (← get).peak
        let i43 ← Zig.callMC (Quota_allocator i13)
        let i44 ← Zig.callMC (Peak_init i43 (16 : BitVec 64))
        let _i45 ← Zig.store (α := Peak) 8 i42 i44
        match ← ((do
          let i47 ← Zig.callMC (Peak_allocator i42)
          let i48 ← Zig.callC (client i47 p0)
          let i49 ← pure (Zig.isNonErr i48)
          if i49 then (do
            let _i51 ← Zig.callRC (Zig.unwrapPayload i48)
            pure .br46)
          else (do
            let _i53 ← Zig.callRC (Zig.unwrapErr i48)
            pure .br46)) : Zig.CM Tgt wrappers_clientLocals wrappers_clientExit) with
        | .br46 => (do
          let i55 ← Zig.intCast false false 64 v17 (safe := false)
          let i56 ← Zig.callMC (Zig.ptrProject i42 (·.add 32))
          let i57 ← Zig.load (BitVec 64) 8 i56
          let i58 ← pure (i57)
          let i59 ← pure (Zig.shl i58 (32 : BitVec 6))
          let i60 ← Zig.add false i55 i59
          pure (.ret i60))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt wrappers_clientLocals wrappers_clientExit).run' { (default : wrappers_clientLocals) with fba := s2, forward := s5, counter := s9, quota := s13, peak := s42 }
  Zig.free s42
  Zig.free s13
  Zig.free s9
  Zig.free s5
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] wrappers_client

structure wrappers_twinsLocals where
  fba : Zig.Ptr
  twin : Zig.Ptr
  local10 : Zig.Ptr
  deriving Inhabited

inductive wrappers_twinsExit where
  | ret (v : Bool)

def wrappers_twins (p0 : BitVec 32) : Zig.MemM (Bool) := do
  let s1 ← Zig.allocStack 24 8
  let s10 ← Zig.allocStack 24 8
  let s4 ← Zig.allocStack 24 8
  let e ← ((do
    let i1 ← pure (← get).fba
    let i2 ← Zig.callM (heap_FixedBufferAllocator_init (⟨(⟨some 19, 0⟩ : Zig.Ptr), (32 : BitVec 64)⟩ : Zig.Slice))
    let _i3 ← Zig.store (α := heap_FixedBufferAllocator) 8 i1 i2
    let i4 ← pure (← get).twin
    let i5 ← pure i4
    let i6 ← Zig.callM (heap_FixedBufferAllocator_allocator i1)
    let _i7 ← Zig.store (α := mem_Allocator) 8 i5 i6
    let i8 ← Zig.callM (Zig.ptrProject i4 (·.add 16))
    let _i9 ← Zig.store (α := BitVec 32) 4 i8 p0
    let i10 ← pure (← get).local10
    let i11 ← pure i10
    let i12 ← Zig.callM (heap_FixedBufferAllocator_allocator i1)
    let _i13 ← Zig.store (α := mem_Allocator) 8 i11 i12
    let i14 ← Zig.callM (Zig.ptrProject i10 (·.add 16))
    let _i15 ← Zig.store (α := BitVec 32) 4 i14 p0
    let i16 ← pure (i10)
    let i17 ← Zig.callM (Shadow_sameChild i16 i4)
    pure (.ret i17)) : Zig.MM wrappers_twinsLocals wrappers_twinsExit).run' { (default : wrappers_twinsLocals) with fba := s1, local10 := s10, twin := s4 }
  Zig.free s4
  Zig.free s10
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] wrappers_twins

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch [Ext] : Tgt → Zig.ConcM Tgt Unit :=
  fun t => nomatch t

attribute [zig_run] dispatch

end AllocWrappers.Gen