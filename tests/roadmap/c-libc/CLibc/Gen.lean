-- air2lean-profile: {"admission":"weak-exports","allocator_model":"translated","correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace CLibc

inductive math_Order where
  | gt
  | lt
  | eq
  deriving Repr, Inhabited, DecidableEq

def math_Order.toBits : math_Order → BitVec 2
  | .gt => (0 : BitVec 2)
  | .lt => (1 : BitVec 2)
  | .eq => (2 : BitVec 2)

def math_Order.tags : Zig.TagTree math_Order :=
  (.node (.node .nil 0 .gt .nil) 1 .lt (.node .nil 2 .eq .nil))

def math_Order.ofInt? (v : Int) : Option math_Order := Zig.TagTree.find? math_Order.tags v

def math_Order.isNamed (_ : math_Order) : Bool := true

instance : Zig.Packed math_Order 2 where
  toBits := math_Order.toBits
  ofBits b := (math_Order.ofInt? (Zig.val false b)).getD default
  valid b := (math_Order.ofInt? (Zig.val false b)).isSome

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["ConcurrencyUnavailable", "Canceled", "InputOutput", "SystemResources", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "WouldBlock", "AccessDenied", "LockViolation", "Unexpected", "EndOfStream", "DiskQuota", "FileTooBig", "NoSpaceLeft", "DeviceBusy", "PermissionDenied", "BrokenPipe", "NotOpenForWriting", "NoDevice", "FileBusy", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "Unseekable", "Unimplemented", "CorruptedData", "ReadFailed", "NotTerminalDevice", "NonResizable", "LockedMemoryLimitExceeded", "OutOfMemory", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "Unsupported", "WriteFailed", "Overflow", "InvalidDebugInfo", "MissingDebugInfo", "UnsupportedDebugInfo", "StreamTooLong", "NoSymtab", "NoStrtab", "BadSymtab", "TruncatedElfFile", "InvalidCompressedSection", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfClass", "InvalidElfEndian", "MemoryMappingNotSupported", "CrcMismatch", "MappingAlreadyExists", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "InvalidCharacter", "UnsupportedAddrSize", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidOperand", "InvalidRegister", "UnsupportedRegister", "UnsupportedDwarfVersion", "UnsupportedAugmentation", "IncompatibleRegisterSize", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "WindowTooSmall", "Closed", "ParseFailed", "UnresolvedScope", "InvalidEnd", "Incomplete", "NonCanonical", "InvalidDnsPacket", "InvalidHostName", "SectionOversize", "ThreadQuotaExceeded", "SizeTooSmall", "InvalidSyscallParameters"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: a constant
  (Zig.Enc.encode ((#v[(104 : BitVec 8), (101 : BitVec 8), (108 : BitVec 8), (108 : BitVec 8), (111 : BitVec 8), (32 : BitVec 8), (119 : BitVec 8), (111 : BitVec 8), (114 : BitVec 8), (108 : BitVec 8), (100 : BitVec 8), (0 : BitVec 8)] : Vector (BitVec 8) 12) : Vector (BitVec 8) 12), 1, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_5c5a2f757d27Locals where
  deriving Inhabited

inductive compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_5c5a2f757d27Exit where
  | ret

def compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_5c5a2f757d27 (p0 : Zig.Ptr) (p1 : BitVec 8) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← pure (i2)
    let i4 ← pure ((Vector.replicate 16 p1 : Vector (BitVec 8) 16))
    let _i5 ← Zig.store (α := Vector (BitVec 8) 16) 1 i3 i4
    pure .ret) : Zig.MM compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_5c5a2f757d27Locals compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_5c5a2f757d27Exit).run' (default : compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_5c5a2f757d27Locals)
  match e with
  | .ret => pure ()

attribute [zig_run] compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_5c5a2f757d27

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

structure compiler_rt_compiler_rt_shortMemset__anon_a9de0c1865cfLocals where
  deriving Inhabited

inductive compiler_rt_compiler_rt_shortMemset__anon_a9de0c1865cfExit where
  | ret

def compiler_rt_compiler_rt_shortMemset__anon_a9de0c1865cf (p0 : Zig.Ptr) (p1 : BitVec 8) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← Zig.callM (compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_5c5a2f757d27 p0 p1)
    let i4 ← Zig.callM (Zig.ptrProject p0 (·.elem 1 p2))
    let i5 ← Zig.callM (Zig.ptrProject i4 (·.elemSub 1 (16 : BitVec 64)))
    let _i6 ← Zig.callM (compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_5c5a2f757d27 i5 p1)
    pure .ret) : Zig.MM compiler_rt_compiler_rt_shortMemset__anon_a9de0c1865cfLocals compiler_rt_compiler_rt_shortMemset__anon_a9de0c1865cfExit).run' (default : compiler_rt_compiler_rt_shortMemset__anon_a9de0c1865cfLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] compiler_rt_compiler_rt_shortMemset__anon_a9de0c1865cf

structure compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_ed710bc5d381Locals where
  splatted : Zig.Ptr
  deriving Inhabited

inductive compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_ed710bc5d381Exit where
  | ret
  | br2

def compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_ed710bc5d381 (p0 : Zig.Ptr) (p1 : BitVec 8) : Zig.MemM (Unit) := do
  let s3 ← Zig.allocStack 8 8
  let e ← ((do
    match ← ((do
      let i3 ← pure (← get).splatted
      let _i4 ← Zig.store (α := BitVec 64) 8 i3 (0 : BitVec 64)
      let i5 ← pure (i3)
      let i6 ← pure ((Vector.replicate 8 p1 : Vector (BitVec 8) 8))
      let _i7 ← Zig.store (α := Vector (BitVec 8) 8) 1 i5 i6
      let i8 ← pure (p0)
      let i9 ← Zig.load (BitVec 64) 8 i3
      let _i10 ← Zig.store (α := BitVec 64) 1 i8 i9
      pure .br2) : Zig.MM compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_ed710bc5d381Locals compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_ed710bc5d381Exit) with
    | .br2 => (do
      pure .ret)
    | e => pure e) : Zig.MM compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_ed710bc5d381Locals compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_ed710bc5d381Exit).run' { (default : compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_ed710bc5d381Locals) with splatted := s3 }
  Zig.free s3
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_ed710bc5d381

structure compiler_rt_compiler_rt_shortMemset__anon_b1bc80751398Locals where
  deriving Inhabited

inductive compiler_rt_compiler_rt_shortMemset__anon_b1bc80751398Exit where
  | ret

def compiler_rt_compiler_rt_shortMemset__anon_b1bc80751398 (p0 : Zig.Ptr) (p1 : BitVec 8) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← Zig.callM (compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_ed710bc5d381 p0 p1)
    let i4 ← Zig.callM (Zig.ptrProject p0 (·.elem 1 p2))
    let i5 ← Zig.callM (Zig.ptrProject i4 (·.elemSub 1 (8 : BitVec 64)))
    let _i6 ← Zig.callM (compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_ed710bc5d381 i5 p1)
    pure .ret) : Zig.MM compiler_rt_compiler_rt_shortMemset__anon_b1bc80751398Locals compiler_rt_compiler_rt_shortMemset__anon_b1bc80751398Exit).run' (default : compiler_rt_compiler_rt_shortMemset__anon_b1bc80751398Locals)
  match e with
  | .ret => pure ()

attribute [zig_run] compiler_rt_compiler_rt_shortMemset__anon_b1bc80751398

structure compiler_rt_compiler_rt_shortMemset__anon_7b33ed863c23Locals where
  deriving Inhabited

inductive compiler_rt_compiler_rt_shortMemset__anon_7b33ed863c23Exit where
  | ret
  | br3

def compiler_rt_compiler_rt_shortMemset__anon_7b33ed863c23 (p0 : Zig.Ptr) (p1 : BitVec 8) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p2)
      let i5 ← pure (Zig.gt false i4 (16 : BitVec 64))
      if i5 then (do
        let _i7 ← Zig.callM (compiler_rt_compiler_rt_shortMemset__anon_a9de0c1865cf p0 p1 p2)
        pure .br3)
      else (do
        let _i9 ← Zig.callM (compiler_rt_compiler_rt_shortMemset__anon_b1bc80751398 p0 p1 p2)
        pure .br3)) : Zig.MM compiler_rt_compiler_rt_shortMemset__anon_7b33ed863c23Locals compiler_rt_compiler_rt_shortMemset__anon_7b33ed863c23Exit) with
    | .br3 => (do
      pure .ret)
    | e => pure e) : Zig.MM compiler_rt_compiler_rt_shortMemset__anon_7b33ed863c23Locals compiler_rt_compiler_rt_shortMemset__anon_7b33ed863c23Exit).run' (default : compiler_rt_compiler_rt_shortMemset__anon_7b33ed863c23Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] compiler_rt_compiler_rt_shortMemset__anon_7b33ed863c23

structure compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_c07a46811c0fLocals where
  splatted : Zig.Ptr
  deriving Inhabited

inductive compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_c07a46811c0fExit where
  | ret
  | br2

def compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_c07a46811c0f (p0 : Zig.Ptr) (p1 : BitVec 8) : Zig.MemM (Unit) := do
  let s3 ← Zig.allocStack 4 4
  let e ← ((do
    match ← ((do
      let i3 ← pure (← get).splatted
      let _i4 ← Zig.store (α := BitVec 32) 4 i3 (0 : BitVec 32)
      let i5 ← pure (i3)
      let i6 ← pure ((Vector.replicate 4 p1 : Vector (BitVec 8) 4))
      let _i7 ← Zig.store (α := Vector (BitVec 8) 4) 1 i5 i6
      let i8 ← pure (p0)
      let i9 ← Zig.load (BitVec 32) 4 i3
      let _i10 ← Zig.store (α := BitVec 32) 1 i8 i9
      pure .br2) : Zig.MM compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_c07a46811c0fLocals compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_c07a46811c0fExit) with
    | .br2 => (do
      pure .ret)
    | e => pure e) : Zig.MM compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_c07a46811c0fLocals compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_c07a46811c0fExit).run' { (default : compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_c07a46811c0fLocals) with splatted := s3 }
  Zig.free s3
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_c07a46811c0f

structure compiler_rt_compiler_rt_shortMemset__anon_246a30f7d17fLocals where
  deriving Inhabited

inductive compiler_rt_compiler_rt_shortMemset__anon_246a30f7d17fExit where
  | ret

def compiler_rt_compiler_rt_shortMemset__anon_246a30f7d17f (p0 : Zig.Ptr) (p1 : BitVec 8) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← Zig.callM (compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_c07a46811c0f p0 p1)
    let i4 ← Zig.callM (Zig.ptrProject p0 (·.elem 1 p2))
    let i5 ← Zig.callM (Zig.ptrProject i4 (·.elemSub 1 (4 : BitVec 64)))
    let _i6 ← Zig.callM (compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_c07a46811c0f i5 p1)
    pure .ret) : Zig.MM compiler_rt_compiler_rt_shortMemset__anon_246a30f7d17fLocals compiler_rt_compiler_rt_shortMemset__anon_246a30f7d17fExit).run' (default : compiler_rt_compiler_rt_shortMemset__anon_246a30f7d17fLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] compiler_rt_compiler_rt_shortMemset__anon_246a30f7d17f

structure compiler_rt_compiler_rt_shortMemset__anon_cf006845a378Locals where
  deriving Inhabited

inductive compiler_rt_compiler_rt_shortMemset__anon_cf006845a378Exit where
  | ret
  | br3

def compiler_rt_compiler_rt_shortMemset__anon_cf006845a378 (p0 : Zig.Ptr) (p1 : BitVec 8) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p2)
      let i5 ← pure (Zig.gt false i4 (8 : BitVec 64))
      if i5 then (do
        let _i7 ← Zig.callM (compiler_rt_compiler_rt_shortMemset__anon_7b33ed863c23 p0 p1 p2)
        pure .br3)
      else (do
        let _i9 ← Zig.callM (compiler_rt_compiler_rt_shortMemset__anon_246a30f7d17f p0 p1 p2)
        pure .br3)) : Zig.MM compiler_rt_compiler_rt_shortMemset__anon_cf006845a378Locals compiler_rt_compiler_rt_shortMemset__anon_cf006845a378Exit) with
    | .br3 => (do
      pure .ret)
    | e => pure e) : Zig.MM compiler_rt_compiler_rt_shortMemset__anon_cf006845a378Locals compiler_rt_compiler_rt_shortMemset__anon_cf006845a378Exit).run' (default : compiler_rt_compiler_rt_shortMemset__anon_cf006845a378Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] compiler_rt_compiler_rt_shortMemset__anon_cf006845a378

structure compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_5f6bd946e995Locals where
  splatted : Zig.Ptr
  deriving Inhabited

inductive compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_5f6bd946e995Exit where
  | ret
  | br2

def compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_5f6bd946e995 (p0 : Zig.Ptr) (p1 : BitVec 8) : Zig.MemM (Unit) := do
  let s3 ← Zig.allocStack 2 2
  let e ← ((do
    match ← ((do
      let i3 ← pure (← get).splatted
      let _i4 ← Zig.store (α := BitVec 16) 2 i3 (0 : BitVec 16)
      let i5 ← pure (i3)
      let i6 ← pure ((Vector.replicate 2 p1 : Vector (BitVec 8) 2))
      let _i7 ← Zig.store (α := Vector (BitVec 8) 2) 1 i5 i6
      let i8 ← pure (p0)
      let i9 ← Zig.load (BitVec 16) 2 i3
      let _i10 ← Zig.store (α := BitVec 16) 1 i8 i9
      pure .br2) : Zig.MM compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_5f6bd946e995Locals compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_5f6bd946e995Exit) with
    | .br2 => (do
      pure .ret)
    | e => pure e) : Zig.MM compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_5f6bd946e995Locals compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_5f6bd946e995Exit).run' { (default : compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_5f6bd946e995Locals) with splatted := s3 }
  Zig.free s3
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_5f6bd946e995

structure compiler_rt_compiler_rt_shortMemset__anon_ba0ce4f5ffe3Locals where
  deriving Inhabited

inductive compiler_rt_compiler_rt_shortMemset__anon_ba0ce4f5ffe3Exit where
  | ret

def compiler_rt_compiler_rt_shortMemset__anon_ba0ce4f5ffe3 (p0 : Zig.Ptr) (p1 : BitVec 8) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← Zig.callM (compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_5f6bd946e995 p0 p1)
    let i4 ← Zig.callM (Zig.ptrProject p0 (·.elem 1 p2))
    let i5 ← Zig.callM (Zig.ptrProject i4 (·.elemSub 1 (2 : BitVec 64)))
    let _i6 ← Zig.callM (compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_5f6bd946e995 i5 p1)
    pure .ret) : Zig.MM compiler_rt_compiler_rt_shortMemset__anon_ba0ce4f5ffe3Locals compiler_rt_compiler_rt_shortMemset__anon_ba0ce4f5ffe3Exit).run' (default : compiler_rt_compiler_rt_shortMemset__anon_ba0ce4f5ffe3Locals)
  match e with
  | .ret => pure ()

attribute [zig_run] compiler_rt_compiler_rt_shortMemset__anon_ba0ce4f5ffe3

structure compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_3f42e785ddc0Locals where
  splatted : Zig.Ptr
  deriving Inhabited

inductive compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_3f42e785ddc0Exit where
  | ret
  | br2

def compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_3f42e785ddc0 (p0 : Zig.Ptr) (p1 : BitVec 8) : Zig.MemM (Unit) := do
  let s3 ← Zig.allocStack 1 1
  let e ← ((do
    match ← ((do
      let i3 ← pure (← get).splatted
      let _i4 ← Zig.store (α := BitVec 8) 1 i3 (0 : BitVec 8)
      let i5 ← pure (i3)
      let i6 ← pure ((Vector.replicate 1 p1 : Vector (BitVec 8) 1))
      let _i7 ← Zig.store (α := Vector (BitVec 8) 1) 1 i5 i6
      let i8 ← pure (p0)
      let i9 ← Zig.load (BitVec 8) 1 i3
      let _i10 ← Zig.store (α := BitVec 8) 1 i8 i9
      pure .br2) : Zig.MM compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_3f42e785ddc0Locals compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_3f42e785ddc0Exit) with
    | .br2 => (do
      pure .ret)
    | e => pure e) : Zig.MM compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_3f42e785ddc0Locals compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_3f42e785ddc0Exit).run' { (default : compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_3f42e785ddc0Locals) with splatted := s3 }
  Zig.free s3
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_3f42e785ddc0

structure compiler_rt_compiler_rt_shortMemset__anon_489e2668c13fLocals where
  deriving Inhabited

inductive compiler_rt_compiler_rt_shortMemset__anon_489e2668c13fExit where
  | ret

def compiler_rt_compiler_rt_shortMemset__anon_489e2668c13f (p0 : Zig.Ptr) (p1 : BitVec 8) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← Zig.callM (compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_3f42e785ddc0 p0 p1)
    let i4 ← Zig.callM (Zig.ptrProject p0 (·.elem 1 p2))
    let i5 ← Zig.callM (Zig.ptrProject i4 (·.elemSub 1 (1 : BitVec 64)))
    let _i6 ← Zig.callM (compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_3f42e785ddc0 i5 p1)
    pure .ret) : Zig.MM compiler_rt_compiler_rt_shortMemset__anon_489e2668c13fLocals compiler_rt_compiler_rt_shortMemset__anon_489e2668c13fExit).run' (default : compiler_rt_compiler_rt_shortMemset__anon_489e2668c13fLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] compiler_rt_compiler_rt_shortMemset__anon_489e2668c13f

structure compiler_rt_compiler_rt_shortMemset__anon_94bc8873b621Locals where
  deriving Inhabited

inductive compiler_rt_compiler_rt_shortMemset__anon_94bc8873b621Exit where
  | ret
  | br3

def compiler_rt_compiler_rt_shortMemset__anon_94bc8873b621 (p0 : Zig.Ptr) (p1 : BitVec 8) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p2)
      let i5 ← pure (Zig.gt false i4 (2 : BitVec 64))
      if i5 then (do
        let _i7 ← Zig.callM (compiler_rt_compiler_rt_shortMemset__anon_ba0ce4f5ffe3 p0 p1 p2)
        pure .br3)
      else (do
        let _i9 ← Zig.callM (compiler_rt_compiler_rt_shortMemset__anon_489e2668c13f p0 p1 p2)
        pure .br3)) : Zig.MM compiler_rt_compiler_rt_shortMemset__anon_94bc8873b621Locals compiler_rt_compiler_rt_shortMemset__anon_94bc8873b621Exit) with
    | .br3 => (do
      pure .ret)
    | e => pure e) : Zig.MM compiler_rt_compiler_rt_shortMemset__anon_94bc8873b621Locals compiler_rt_compiler_rt_shortMemset__anon_94bc8873b621Exit).run' (default : compiler_rt_compiler_rt_shortMemset__anon_94bc8873b621Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] compiler_rt_compiler_rt_shortMemset__anon_94bc8873b621

structure compiler_rt_compiler_rt_shortMemset__anon_86317c451731Locals where
  deriving Inhabited

inductive compiler_rt_compiler_rt_shortMemset__anon_86317c451731Exit where
  | ret
  | br3

def compiler_rt_compiler_rt_shortMemset__anon_86317c451731 (p0 : Zig.Ptr) (p1 : BitVec 8) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p2)
      let i5 ← pure (Zig.gt false i4 (4 : BitVec 64))
      if i5 then (do
        let _i7 ← Zig.callM (compiler_rt_compiler_rt_shortMemset__anon_cf006845a378 p0 p1 p2)
        pure .br3)
      else (do
        let _i9 ← Zig.callM (compiler_rt_compiler_rt_shortMemset__anon_94bc8873b621 p0 p1 p2)
        pure .br3)) : Zig.MM compiler_rt_compiler_rt_shortMemset__anon_86317c451731Locals compiler_rt_compiler_rt_shortMemset__anon_86317c451731Exit) with
    | .br3 => (do
      pure .ret)
    | e => pure e) : Zig.MM compiler_rt_compiler_rt_shortMemset__anon_86317c451731Locals compiler_rt_compiler_rt_shortMemset__anon_86317c451731Exit).run' (default : compiler_rt_compiler_rt_shortMemset__anon_86317c451731Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] compiler_rt_compiler_rt_shortMemset__anon_86317c451731

structure compiler_rt_compiler_rt_fastMemsetLocals where
  i : BitVec 64
  deriving Inhabited

inductive compiler_rt_compiler_rt_fastMemsetExit where
  | ret (v : Option (Zig.Ptr))
  | br6
  | br25
  | br32
  | br56
  | br40
  | br50
  | br12
  | br72
  | rep41

def compiler_rt_compiler_rt_fastMemset.again41 : compiler_rt_compiler_rt_fastMemsetExit → Bool
  | .rep41 => true
  | _ => false

def compiler_rt_compiler_rt_fastMemset.loop41 (i4 : BitVec 8) (i19 : BitVec 64) (i23 : BitVec 64) (i37 : Zig.Ptr) : Zig.MM compiler_rt_compiler_rt_fastMemsetLocals compiler_rt_compiler_rt_fastMemsetExit := do
  Zig.callM Zig.tick
  let i42 ← pure ((← get).i)
  let i43 ← Zig.mul false (16 : BitVec 64) i42
  let i44 ← Zig.callM (Zig.ptrProject i37 (·.elem 1 i43))
  let i45 ← pure (i44)
  let _i46 ← Zig.callM (compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_5c5a2f757d27 i45 i4)
  let i47 ← pure ((← get).i)
  let i48 ← Zig.add false i47 (1 : BitVec 64)
  let _i49 ← modify (fun s => { s with i := i48 })
  match ← ((do
    let i51 ← pure ((← get).i)
    let i52 ← Zig.sub false i23 i19
    let i53 ← Zig.divTrunc false i52 (16 : BitVec 64)
    let i54 ← Zig.rem false i52 (16 : BitVec 64)
    let i55 ← pure (i54 == (0 : BitVec 64))
    match ← ((do
      if i55 then (do
        pure .br56)
      else (do
        throw (.site compiler_rt_compiler_rt_fastMemsetLocals 59 .panic))) : Zig.MM compiler_rt_compiler_rt_fastMemsetLocals compiler_rt_compiler_rt_fastMemsetExit) with
    | .br56 => (do
      let i61 ← pure (i51)
      let i62 ← pure (i53)
      let i63 ← pure (i61 == i62)
      if i63 then (do
        pure .br40)
      else (do
        pure .br50))
    | e => pure e) : Zig.MM compiler_rt_compiler_rt_fastMemsetLocals compiler_rt_compiler_rt_fastMemsetExit) with
  | .br50 => (do
    pure .rep41)
  | e => pure e

def compiler_rt_compiler_rt_fastMemset (p0 : Option (Zig.Ptr)) (p1 : BitVec 32) (p2 : BitVec 64) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let i3 ← pure (p1)
    let i4 ← pure (Zig.trunc 8 i3)
    let i5 ← Zig.callR (Zig.optPtrIsSome p0)
    match ← ((do
      if i5 then (do
        pure .br6)
      else (do
        throw (.site compiler_rt_compiler_rt_fastMemsetLocals 9 .panic))) : Zig.MM compiler_rt_compiler_rt_fastMemsetLocals compiler_rt_compiler_rt_fastMemsetExit) with
    | .br6 => (do
      let i11 ← Zig.optPayload p0
      match ← ((do
        let i13 ← pure (p2)
        let i14 ← pure (Zig.gt false i13 (32 : BitVec 64))
        if i14 then (do
          let _i16 ← Zig.callM (compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_5c5a2f757d27 i11 i4)
          let i17 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i11)))
          let i18 ← Zig.add false i17 (16 : BitVec 64)
          let i19 ← Zig.callR (mem_alignBackward__anon_f056e98f6fd2 i18 (16 : BitVec 64))
          let i20 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i11)))
          let i21 ← Zig.add false i20 p2
          let i22 ← Zig.sub false i21 (16 : BitVec 64)
          let i23 ← Zig.callR (mem_alignForward__anon_589277751031 i22 (16 : BitVec 64))
          let i24 ← pure (i19 != (0 : BitVec 64))
          match ← ((do
            if i24 then (do
              pure .br25)
            else (do
              throw (.site compiler_rt_compiler_rt_fastMemsetLocals 28 .panic))) : Zig.MM compiler_rt_compiler_rt_fastMemsetLocals compiler_rt_compiler_rt_fastMemsetExit) with
          | .br25 => (do
            let i30 ← pure (i19 &&& (15 : BitVec 64))
            let i31 ← pure (i30 == (0 : BitVec 64))
            match ← ((do
              if i31 then (do
                pure .br32)
              else (do
                throw (.site compiler_rt_compiler_rt_fastMemsetLocals 35 .panic))) : Zig.MM compiler_rt_compiler_rt_fastMemsetLocals compiler_rt_compiler_rt_fastMemsetExit) with
            | .br32 => (do
              let i37 ← Zig.callM (Zig.checkAddr 16 true (i19).toNat >>= fun _ => Zig.ptrFromAddr (i19).toNat)
              let _i39 ← modify (fun s => { s with i := (0 : BitVec 64) })
              match ← ((do
                Zig.loop (compiler_rt_compiler_rt_fastMemset.loop41 i4 i19 i23 i37) compiler_rt_compiler_rt_fastMemset.again41) : Zig.MM compiler_rt_compiler_rt_fastMemsetLocals compiler_rt_compiler_rt_fastMemsetExit) with
              | .br40 => (do
                let i68 ← Zig.callM (Zig.ptrProject i11 (·.elem 1 p2))
                let i69 ← Zig.callM (Zig.ptrProject i68 (·.elemSub 1 (16 : BitVec 64)))
                let _i70 ← Zig.callM (compiler_rt_compiler_rt_memsetSmallPowerOf2__anon_5c5a2f757d27 i69 i4)
                pure .br12)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        else (do
          match ← ((do
            let i73 ← pure (p2)
            let i74 ← pure (i73 == (0 : BitVec 64))
            if i74 then (do
              pure (.ret p0))
            else (do
              pure .br72)) : Zig.MM compiler_rt_compiler_rt_fastMemsetLocals compiler_rt_compiler_rt_fastMemsetExit) with
          | .br72 => (do
            let _i78 ← Zig.callM (compiler_rt_compiler_rt_shortMemset__anon_86317c451731 i11 i4 p2)
            pure .br12)
          | e => pure e)) : Zig.MM compiler_rt_compiler_rt_fastMemsetLocals compiler_rt_compiler_rt_fastMemsetExit) with
      | .br12 => (do
        pure (.ret p0))
      | e => pure e)
    | e => pure e) : Zig.MM compiler_rt_compiler_rt_fastMemsetLocals compiler_rt_compiler_rt_fastMemsetExit).run' (default : compiler_rt_compiler_rt_fastMemsetLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] compiler_rt_compiler_rt_fastMemset.loop41 compiler_rt_compiler_rt_fastMemset

structure compiler_rt_compiler_rt_memcmpLocals where
  i : BitVec 64
  deriving Inhabited

inductive compiler_rt_compiler_rt_memcmpExit where
  | ret (v : BitVec 32)
  | br21
  | br13
  | br7
  | br5
  | rep6

def compiler_rt_compiler_rt_memcmp.again6 : compiler_rt_compiler_rt_memcmpExit → Bool
  | .rep6 => true
  | _ => false

def compiler_rt_compiler_rt_memcmp.loop6 (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MM compiler_rt_compiler_rt_memcmpLocals compiler_rt_compiler_rt_memcmpExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i8 ← pure ((← get).i)
    let i9 ← pure (i8)
    let i10 ← pure (p2)
    let i11 ← pure (Zig.lt false i9 i10)
    if i11 then (do
      match ← ((do
        let i14 ← pure ((← get).i)
        let i15 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 i14))
        let i16 ← Zig.intCast false true 32 i15 (safe := false)
        let i17 ← pure ((← get).i)
        let i18 ← Zig.callM (Zig.load (BitVec 8) 1 (p1.elem 1 i17))
        let i19 ← Zig.intCast false true 32 i18 (safe := false)
        let i20 ← pure (Zig.subWrap i16 i19)
        match ← ((do
          let i22 ← pure (i20)
          let i23 ← pure (i22 != (0 : BitVec 32))
          if i23 then (do
            pure (.ret i20))
          else (do
            pure .br21)) : Zig.MM compiler_rt_compiler_rt_memcmpLocals compiler_rt_compiler_rt_memcmpExit) with
        | .br21 => (do
          pure .br13)
        | e => pure e) : Zig.MM compiler_rt_compiler_rt_memcmpLocals compiler_rt_compiler_rt_memcmpExit) with
      | .br13 => (do
        let i28 ← pure ((← get).i)
        let i29 ← Zig.add false i28 (1 : BitVec 64)
        let _i30 ← modify (fun s => { s with i := i29 })
        pure .br7)
      | e => pure e)
    else (do
      pure .br5)) : Zig.MM compiler_rt_compiler_rt_memcmpLocals compiler_rt_compiler_rt_memcmpExit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

def compiler_rt_compiler_rt_memcmp (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (compiler_rt_compiler_rt_memcmp.loop6 p0 p1 p2) compiler_rt_compiler_rt_memcmp.again6) : Zig.MM compiler_rt_compiler_rt_memcmpLocals compiler_rt_compiler_rt_memcmpExit) with
    | .br5 => (do
      pure (.ret (0 : BitVec 32)))
    | e => pure e) : Zig.MM compiler_rt_compiler_rt_memcmpLocals compiler_rt_compiler_rt_memcmpExit).run' (default : compiler_rt_compiler_rt_memcmpLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] compiler_rt_compiler_rt_memcmp.loop6 compiler_rt_compiler_rt_memcmp

structure mem_findSentinel__anon_c5028da4a68aLocals where
  i : BitVec 64
  deriving Inhabited

inductive mem_findSentinel__anon_c5028da4a68aExit where
  | ret (v : BitVec 64)
  | br5
  | br3
  | rep4

def mem_findSentinel__anon_c5028da4a68a.again4 : mem_findSentinel__anon_c5028da4a68aExit → Bool
  | .rep4 => true
  | _ => false

def mem_findSentinel__anon_c5028da4a68a.loop4 (p0 : Zig.Ptr) : Zig.MM mem_findSentinel__anon_c5028da4a68aLocals mem_findSentinel__anon_c5028da4a68aExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i6 ← pure ((← get).i)
    let i7 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 i6))
    let i8 ← pure (i7)
    let i9 ← pure (i8 != (0 : BitVec 8))
    if i9 then (do
      let i11 ← pure ((← get).i)
      let i12 ← Zig.add false i11 (1 : BitVec 64)
      let _i13 ← modify (fun s => { s with i := i12 })
      pure .br5)
    else (do
      pure .br3)) : Zig.MM mem_findSentinel__anon_c5028da4a68aLocals mem_findSentinel__anon_c5028da4a68aExit) with
  | .br5 => (do
    pure .rep4)
  | e => pure e

def mem_findSentinel__anon_c5028da4a68a (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (mem_findSentinel__anon_c5028da4a68a.loop4 p0) mem_findSentinel__anon_c5028da4a68a.again4) : Zig.MM mem_findSentinel__anon_c5028da4a68aLocals mem_findSentinel__anon_c5028da4a68aExit) with
    | .br3 => (do
      let i17 ← pure ((← get).i)
      pure (.ret i17))
    | e => pure e) : Zig.MM mem_findSentinel__anon_c5028da4a68aLocals mem_findSentinel__anon_c5028da4a68aExit).run' (default : mem_findSentinel__anon_c5028da4a68aLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_findSentinel__anon_c5028da4a68a.loop4 mem_findSentinel__anon_c5028da4a68a

structure mem_len__anon_00b19f3357ebLocals where
  deriving Inhabited

inductive mem_len__anon_00b19f3357ebExit where
  | ret (v : BitVec 64)
  | br1

def mem_len__anon_00b19f3357eb (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    match ← ((do
      pure .br1) : Zig.MM mem_len__anon_00b19f3357ebLocals mem_len__anon_00b19f3357ebExit) with
    | .br1 => (do
      let i3 ← Zig.callM (mem_findSentinel__anon_c5028da4a68a p0)
      pure (.ret i3))
    | e => pure e) : Zig.MM mem_len__anon_00b19f3357ebLocals mem_len__anon_00b19f3357ebExit).run' (default : mem_len__anon_00b19f3357ebLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_len__anon_00b19f3357eb

structure compiler_rt_compiler_rt_strlenLocals where
  deriving Inhabited

inductive compiler_rt_compiler_rt_strlenExit where
  | ret (v : BitVec 64)

def compiler_rt_compiler_rt_strlen (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.callM (mem_len__anon_00b19f3357eb p0)
    pure (.ret i1)) : Zig.MM compiler_rt_compiler_rt_strlenLocals compiler_rt_compiler_rt_strlenExit).run' (default : compiler_rt_compiler_rt_strlenLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] compiler_rt_compiler_rt_strlen

structure math_isPowerOfTwo__anon_cfc81e977e46Locals where
  deriving Inhabited

inductive math_isPowerOfTwo__anon_cfc81e977e46Exit where
  | ret (v : Bool)

def math_isPowerOfTwo__anon_cfc81e977e46  : Zig.Result (Bool) := do
  let e ← ((do
    let _i0 ← Zig.call (debug_assert true)
    pure (.ret true)) : Zig.M math_isPowerOfTwo__anon_cfc81e977e46Locals math_isPowerOfTwo__anon_cfc81e977e46Exit).run' (default : math_isPowerOfTwo__anon_cfc81e977e46Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_isPowerOfTwo__anon_cfc81e977e46

structure math_order__anon_bc8ac1e4f1baLocals where
  deriving Inhabited

inductive math_order__anon_bc8ac1e4f1baExit where
  | ret (v : math_Order)

def math_order__anon_bc8ac1e4f1ba (p0 : BitVec 8) (p1 : BitVec 8) : Zig.Result (math_Order) := do
  let e ← ((do
    let i2 ← pure (p0 == p1)
    if i2 then (do
      pure (.ret math_Order.eq))
    else (do
      let i5 ← pure (Zig.lt false p0 p1)
      if i5 then (do
        pure (.ret math_Order.lt))
      else (do
        let i8 ← pure (Zig.gt false p0 p1)
        if i8 then (do
          pure (.ret math_Order.gt))
        else (do
          throw (.site math_order__anon_bc8ac1e4f1baLocals 11 .unreachable))))) : Zig.M math_order__anon_bc8ac1e4f1baLocals math_order__anon_bc8ac1e4f1baExit).run' (default : math_order__anon_bc8ac1e4f1baLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_order__anon_bc8ac1e4f1ba

structure mem_boundedOrderZ__anon_c47d7be5de32Locals where
  i : BitVec 64
  deriving Inhabited

inductive mem_boundedOrderZ__anon_c47d7be5de32Exit where
  | ret (v : math_Order)
  | br3
  | br18 (v : Bool)
  | br25 (v : Bool)
  | br12
  | br10
  | br40 (v : math_Order)
  | rep11

def mem_boundedOrderZ__anon_c47d7be5de32.again11 : mem_boundedOrderZ__anon_c47d7be5de32Exit → Bool
  | .rep11 => true
  | _ => false

def mem_boundedOrderZ__anon_c47d7be5de32.loop11 (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MM mem_boundedOrderZ__anon_c47d7be5de32Locals mem_boundedOrderZ__anon_c47d7be5de32Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i13 ← pure ((← get).i)
    let i14 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 i13))
    let i15 ← pure ((← get).i)
    let i16 ← Zig.callM (Zig.load (BitVec 8) 1 (p1.elem 1 i15))
    let i17 ← pure (i14 == i16)
    match ← ((do
      if i17 then (do
        let i20 ← pure ((← get).i)
        let i21 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 i20))
        let i22 ← pure (i21 != (0 : BitVec 8))
        pure (.br18 i22))
      else (do
        pure (.br18 false))) : Zig.MM mem_boundedOrderZ__anon_c47d7be5de32Locals mem_boundedOrderZ__anon_c47d7be5de32Exit) with
    | .br18 v18 => (do
      match ← ((do
        if v18 then (do
          let i27 ← pure ((← get).i)
          let i28 ← pure (i27)
          let i29 ← pure (p2)
          let i30 ← pure (Zig.lt false i28 i29)
          pure (.br25 i30))
        else (do
          pure (.br25 false))) : Zig.MM mem_boundedOrderZ__anon_c47d7be5de32Locals mem_boundedOrderZ__anon_c47d7be5de32Exit) with
      | .br25 v25 => (do
        if v25 then (do
          let i34 ← pure ((← get).i)
          let i35 ← Zig.add false i34 (1 : BitVec 64)
          let _i36 ← modify (fun s => { s with i := i35 })
          pure .br12)
        else (do
          pure .br10))
      | e => pure e)
    | e => pure e) : Zig.MM mem_boundedOrderZ__anon_c47d7be5de32Locals mem_boundedOrderZ__anon_c47d7be5de32Exit) with
  | .br12 => (do
    pure .rep11)
  | e => pure e

def mem_boundedOrderZ__anon_c47d7be5de32 (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (math_Order) := do
  let e ← ((do
    match ← ((do
      let i4 ← Zig.callM (Zig.ptrEqAddr p0 p1)
      if i4 then (do
        pure (.ret math_Order.eq))
      else (do
        pure .br3)) : Zig.MM mem_boundedOrderZ__anon_c47d7be5de32Locals mem_boundedOrderZ__anon_c47d7be5de32Exit) with
    | .br3 => (do
      let _i9 ← modify (fun s => { s with i := (0 : BitVec 64) })
      match ← ((do
        Zig.loop (mem_boundedOrderZ__anon_c47d7be5de32.loop11 p0 p1 p2) mem_boundedOrderZ__anon_c47d7be5de32.again11) : Zig.MM mem_boundedOrderZ__anon_c47d7be5de32Locals mem_boundedOrderZ__anon_c47d7be5de32Exit) with
      | .br10 => (do
        match ← ((do
          let i41 ← pure ((← get).i)
          let i42 ← pure (i41)
          let i43 ← pure (p2)
          let i44 ← pure (Zig.lt false i42 i43)
          if i44 then (do
            let i46 ← pure ((← get).i)
            let i47 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 i46))
            let i48 ← pure ((← get).i)
            let i49 ← Zig.callM (Zig.load (BitVec 8) 1 (p1.elem 1 i48))
            let i50 ← Zig.callR (math_order__anon_bc8ac1e4f1ba i47 i49)
            pure (.br40 i50))
          else (do
            pure (.br40 math_Order.eq))) : Zig.MM mem_boundedOrderZ__anon_c47d7be5de32Locals mem_boundedOrderZ__anon_c47d7be5de32Exit) with
        | .br40 v40 => (do
          pure (.ret v40))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM mem_boundedOrderZ__anon_c47d7be5de32Locals mem_boundedOrderZ__anon_c47d7be5de32Exit).run' (default : mem_boundedOrderZ__anon_c47d7be5de32Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_boundedOrderZ__anon_c47d7be5de32.loop11 mem_boundedOrderZ__anon_c47d7be5de32

structure simd_firstTrue__anon_428f4c99ae4bLocals where
  deriving Inhabited

inductive simd_firstTrue__anon_428f4c99ae4bExit where
  | ret (v : Option (BitVec 4))
  | br1

def simd_firstTrue__anon_428f4c99ae4b (p0 : Zig.Vec (Bool) 16) : Zig.Result (Option (BitVec 4)) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (Zig.Vec.reduce (· || ·) p0)
      let i3 ← pure (!i2)
      if i3 then (do
        pure (.ret none))
      else (do
        pure .br1)) : Zig.M simd_firstTrue__anon_428f4c99ae4bLocals simd_firstTrue__anon_428f4c99ae4bExit) with
    | .br1 => (do
      let i7 ← pure (Zig.Vec.select p0 ((⟨#v[(0 : BitVec 4), (1 : BitVec 4), (2 : BitVec 4), (3 : BitVec 4), (4 : BitVec 4), (5 : BitVec 4), (6 : BitVec 4), (7 : BitVec 4), (8 : BitVec 4), (9 : BitVec 4), (10 : BitVec 4), (11 : BitVec 4), (12 : BitVec 4), (13 : BitVec 4), (14 : BitVec 4), (15 : BitVec 4)]⟩) : Zig.Vec (BitVec 4) 16) ((⟨#v[(15 : BitVec 4), (15 : BitVec 4), (15 : BitVec 4), (15 : BitVec 4), (15 : BitVec 4), (15 : BitVec 4), (15 : BitVec 4), (15 : BitVec 4), (15 : BitVec 4), (15 : BitVec 4), (15 : BitVec 4), (15 : BitVec 4), (15 : BitVec 4), (15 : BitVec 4), (15 : BitVec 4), (15 : BitVec 4)]⟩) : Zig.Vec (BitVec 4) 16))
      let i8 ← pure (Zig.Vec.reduce (Zig.min false) i7)
      let i9 ← pure (some i8)
      pure (.ret i9))
    | e => pure e) : Zig.M simd_firstTrue__anon_428f4c99ae4bLocals simd_firstTrue__anon_428f4c99ae4bExit).run' (default : simd_firstTrue__anon_428f4c99ae4bLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] simd_firstTrue__anon_428f4c99ae4b

structure simd_firstTrue__anon_ce9453d97a8aLocals where
  deriving Inhabited

inductive simd_firstTrue__anon_ce9453d97a8aExit where
  | ret (v : Option (BitVec 3))
  | br1

def simd_firstTrue__anon_ce9453d97a8a (p0 : Zig.Vec (Bool) 8) : Zig.Result (Option (BitVec 3)) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (Zig.Vec.reduce (· || ·) p0)
      let i3 ← pure (!i2)
      if i3 then (do
        pure (.ret none))
      else (do
        pure .br1)) : Zig.M simd_firstTrue__anon_ce9453d97a8aLocals simd_firstTrue__anon_ce9453d97a8aExit) with
    | .br1 => (do
      let i7 ← pure (Zig.Vec.select p0 ((⟨#v[(0 : BitVec 3), (1 : BitVec 3), (2 : BitVec 3), (3 : BitVec 3), (4 : BitVec 3), (5 : BitVec 3), (6 : BitVec 3), (7 : BitVec 3)]⟩) : Zig.Vec (BitVec 3) 8) ((⟨#v[(7 : BitVec 3), (7 : BitVec 3), (7 : BitVec 3), (7 : BitVec 3), (7 : BitVec 3), (7 : BitVec 3), (7 : BitVec 3), (7 : BitVec 3)]⟩) : Zig.Vec (BitVec 3) 8))
      let i8 ← pure (Zig.Vec.reduce (Zig.min false) i7)
      let i9 ← pure (some i8)
      pure (.ret i9))
    | e => pure e) : Zig.M simd_firstTrue__anon_ce9453d97a8aLocals simd_firstTrue__anon_ce9453d97a8aExit).run' (default : simd_firstTrue__anon_ce9453d97a8aLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] simd_firstTrue__anon_ce9453d97a8a

structure mem_findScalarPos__anon_cb7245b9af75Locals where
  i : BitVec 64
  local214 : BitVec 64
  deriving Inhabited

inductive mem_findScalarPos__anon_cb7245b9af75Exit where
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
  | br133
  | br147
  | br141
  | br117
  | br116
  | br181
  | br195
  | br189
  | br165
  | br164
  | br13
  | br221
  | br229
  | br247
  | br240
  | br237
  | rep28
  | rep238

def mem_findScalarPos__anon_cb7245b9af75.again238 : mem_findScalarPos__anon_cb7245b9af75Exit → Bool
  | .rep238 => true
  | _ => false

def mem_findScalarPos__anon_cb7245b9af75.again28 : mem_findScalarPos__anon_cb7245b9af75Exit → Bool
  | .rep28 => true
  | _ => false

def mem_findScalarPos__anon_cb7245b9af75.loop238 (p2 : BitVec 8) (i234 : Zig.Slice) (i235 : BitVec 64) (i236 : BitVec 64) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit := do
  Zig.callM Zig.tick
  let i239 ← pure ((← get).local214)
  match ← ((do
    let i241 ← pure (i239)
    let i242 ← pure (i236)
    let i243 ← pure (Zig.lt false i241 i242)
    if i243 then (do
      let i245 ← Zig.callM (Zig.checkIndex i234.len i239 >>= fun _ => Zig.load (BitVec 8) 1 (i234.ptr.elem 1 i239))
      let i246 ← Zig.add false i235 i239
      match ← ((do
        let i248 ← pure (i245 == p2)
        if i248 then (do
          let i250 ← pure (some i246)
          pure (.ret i250))
        else (do
          pure .br247)) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
      | .br247 => (do
        pure .br240)
      | e => pure e)
    else (do
      pure .br237)) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
  | .br240 => (do
    let i255 ← Zig.add false i239 (1 : BitVec 64) (safe := false)
    let _i256 ← modify (fun s => { s with local214 := i255 })
    pure .rep238)
  | e => pure e

def mem_findScalarPos__anon_cb7245b9af75.loop28 (p0 : Zig.Slice) (i26 : Zig.Vec (BitVec 8) 16) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i30 ← pure ((← get).i)
    let i31 ← pure p0.ptr
    let i32 ← Zig.callM (Zig.ptrProject i31 (·.elem 1 i30))
    let i33 ← Zig.add false i30 (16 : BitVec 64) (safe := false)
    let i34 ← pure (i32)
    let i35 ← pure p0.len
    let i36 ← pure (Zig.le false i33 i35)
    match ← ((do
      if i36 then (do
        pure .br37)
      else (do
        throw (.site mem_findScalarPos__anon_cb7245b9af75Locals 40 .outOfBounds))) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
    | .br37 => (do
      let i42 ← Zig.load (Vector (BitVec 8) 16) 1 i34
      let i43 ← pure (⟨i42⟩ : Zig.Vec (BitVec 8) 16)
      let i44 ← Zig.Vec.map2M (fun x0 x1 => pure (x0 == x1)) i43 i26
      match ← ((do
        let i46 ← pure (Zig.Vec.reduce (· || ·) i44)
        if i46 then (do
          let i48 ← pure ((← get).i)
          let i49 ← Zig.callR (simd_firstTrue__anon_428f4c99ae4b i44)
          let i50 ← pure ((i49).isSome)
          match ← ((do
            if i50 then (do
              pure .br51)
            else (do
              throw (.site mem_findScalarPos__anon_cb7245b9af75Locals 54 .panic))) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
          | .br51 => (do
            let i56 ← Zig.optPayload i49
            let i57 ← Zig.intCast false false 64 i56 (safe := false)
            let i58 ← Zig.add false i48 i57
            let i59 ← pure (some i58)
            pure (.ret i59))
          | e => pure e)
        else (do
          pure .br45)) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
      | .br45 => (do
        let i62 ← pure ((← get).i)
        let i63 ← Zig.add false i62 (16 : BitVec 64)
        let _i64 ← modify (fun s => { s with i := i63 })
        pure .br29)
      | e => pure e)
    | e => pure e) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
  | .br29 => (do
    match ← ((do
      let i67 ← pure ((← get).i)
      let i68 ← pure p0.ptr
      let i69 ← Zig.callM (Zig.ptrProject i68 (·.elem 1 i67))
      let i70 ← Zig.add false i67 (16 : BitVec 64) (safe := false)
      let i71 ← pure (i69)
      let i72 ← pure p0.len
      let i73 ← pure (Zig.le false i70 i72)
      match ← ((do
        if i73 then (do
          pure .br74)
        else (do
          throw (.site mem_findScalarPos__anon_cb7245b9af75Locals 77 .outOfBounds))) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
      | .br74 => (do
        let i79 ← Zig.load (Vector (BitVec 8) 16) 1 i71
        let i80 ← pure (⟨i79⟩ : Zig.Vec (BitVec 8) 16)
        let i81 ← Zig.Vec.map2M (fun x0 x1 => pure (x0 == x1)) i80 i26
        match ← ((do
          let i83 ← pure (Zig.Vec.reduce (· || ·) i81)
          if i83 then (do
            let i85 ← pure ((← get).i)
            let i86 ← Zig.callR (simd_firstTrue__anon_428f4c99ae4b i81)
            let i87 ← pure ((i86).isSome)
            match ← ((do
              if i87 then (do
                pure .br88)
              else (do
                throw (.site mem_findScalarPos__anon_cb7245b9af75Locals 91 .panic))) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
            | .br88 => (do
              let i93 ← Zig.optPayload i86
              let i94 ← Zig.intCast false false 64 i93 (safe := false)
              let i95 ← Zig.add false i85 i94
              let i96 ← pure (some i95)
              pure (.ret i96))
            | e => pure e)
          else (do
            pure .br82)) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
        | .br82 => (do
          let i99 ← pure ((← get).i)
          let i100 ← Zig.add false i99 (16 : BitVec 64)
          let _i101 ← modify (fun s => { s with i := i100 })
          pure .br66)
        | e => pure e)
      | e => pure e) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
    | .br66 => (do
      match ← ((do
        let i104 ← pure ((← get).i)
        let i105 ← Zig.add false i104 (32 : BitVec 64)
        let i106 ← pure p0.len
        let i107 ← pure (i105)
        let i108 ← pure (i106)
        let i109 ← pure (Zig.ge false i107 i108)
        if i109 then (do
          pure .br27)
        else (do
          pure .br103)) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
      | .br103 => (do
        pure .rep28)
      | e => pure e)
    | e => pure e)
  | e => pure e

def mem_findScalarPos__anon_cb7245b9af75 (p0 : Zig.Slice) (p1 : BitVec 64) (p2 : BitVec 8) : Zig.MemM (Option (BitVec 64)) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure p0.len
      let i5 ← pure (p1)
      let i6 ← pure (i4)
      let i7 ← pure (Zig.ge false i5 i6)
      if i7 then (do
        pure (.ret none))
      else (do
        pure .br3)) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
    | .br3 => (do
      let _i12 ← modify (fun s => { s with i := p1 })
      match ← ((do
        match ← ((do
          pure .br14) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
        | .br14 => (do
          let i16 ← Zig.callR (math_isPowerOfTwo__anon_cfc81e977e46 )
          if i16 then (do
            match ← ((do
              let i19 ← pure ((← get).i)
              let i20 ← Zig.add false i19 (32 : BitVec 64)
              let i21 ← pure p0.len
              let i22 ← pure (i20)
              let i23 ← pure (i21)
              let i24 ← pure (Zig.lt false i22 i23)
              if i24 then (do
                let i26 ← pure ((Zig.Vec.splat p2 : Zig.Vec (BitVec 8) 16))
                match ← ((do
                  Zig.loop (mem_findScalarPos__anon_cb7245b9af75.loop28 p0 i26) mem_findScalarPos__anon_cb7245b9af75.again28) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
                | .br27 => (do
                  pure .br18)
                | e => pure e)
              else (do
                pure .br18)) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
            | .br18 => (do
              match ← ((do
                match ← ((do
                  let i118 ← pure ((← get).i)
                  let i119 ← Zig.add false i118 (16 : BitVec 64)
                  let i120 ← pure p0.len
                  let i121 ← pure (i119)
                  let i122 ← pure (i120)
                  let i123 ← pure (Zig.lt false i121 i122)
                  if i123 then (do
                    let i125 ← pure ((Zig.Vec.splat p2 : Zig.Vec (BitVec 8) 16))
                    let i126 ← pure ((← get).i)
                    let i127 ← pure p0.ptr
                    let i128 ← Zig.callM (Zig.ptrProject i127 (·.elem 1 i126))
                    let i129 ← Zig.add false i126 (16 : BitVec 64) (safe := false)
                    let i130 ← pure (i128)
                    let i131 ← pure p0.len
                    let i132 ← pure (Zig.le false i129 i131)
                    match ← ((do
                      if i132 then (do
                        pure .br133)
                      else (do
                        throw (.site mem_findScalarPos__anon_cb7245b9af75Locals 136 .outOfBounds))) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
                    | .br133 => (do
                      let i138 ← Zig.load (Vector (BitVec 8) 16) 1 i130
                      let i139 ← pure (⟨i138⟩ : Zig.Vec (BitVec 8) 16)
                      let i140 ← Zig.Vec.map2M (fun x0 x1 => pure (x0 == x1)) i139 i125
                      match ← ((do
                        let i142 ← pure (Zig.Vec.reduce (· || ·) i140)
                        if i142 then (do
                          let i144 ← pure ((← get).i)
                          let i145 ← Zig.callR (simd_firstTrue__anon_428f4c99ae4b i140)
                          let i146 ← pure ((i145).isSome)
                          match ← ((do
                            if i146 then (do
                              pure .br147)
                            else (do
                              throw (.site mem_findScalarPos__anon_cb7245b9af75Locals 150 .panic))) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
                          | .br147 => (do
                            let i152 ← Zig.optPayload i145
                            let i153 ← Zig.intCast false false 64 i152 (safe := false)
                            let i154 ← Zig.add false i144 i153
                            let i155 ← pure (some i154)
                            pure (.ret i155))
                          | e => pure e)
                        else (do
                          pure .br141)) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
                      | .br141 => (do
                        let i158 ← pure ((← get).i)
                        let i159 ← Zig.add false i158 (16 : BitVec 64)
                        let _i160 ← modify (fun s => { s with i := i159 })
                        pure .br117)
                      | e => pure e)
                    | e => pure e)
                  else (do
                    pure .br117)) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
                | .br117 => (do
                  pure .br116)
                | e => pure e) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
              | .br116 => (do
                match ← ((do
                  match ← ((do
                    let i166 ← pure ((← get).i)
                    let i167 ← Zig.add false i166 (8 : BitVec 64)
                    let i168 ← pure p0.len
                    let i169 ← pure (i167)
                    let i170 ← pure (i168)
                    let i171 ← pure (Zig.lt false i169 i170)
                    if i171 then (do
                      let i173 ← pure ((Zig.Vec.splat p2 : Zig.Vec (BitVec 8) 8))
                      let i174 ← pure ((← get).i)
                      let i175 ← pure p0.ptr
                      let i176 ← Zig.callM (Zig.ptrProject i175 (·.elem 1 i174))
                      let i177 ← Zig.add false i174 (8 : BitVec 64) (safe := false)
                      let i178 ← pure (i176)
                      let i179 ← pure p0.len
                      let i180 ← pure (Zig.le false i177 i179)
                      match ← ((do
                        if i180 then (do
                          pure .br181)
                        else (do
                          throw (.site mem_findScalarPos__anon_cb7245b9af75Locals 184 .outOfBounds))) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
                      | .br181 => (do
                        let i186 ← Zig.load (Vector (BitVec 8) 8) 1 i178
                        let i187 ← pure (⟨i186⟩ : Zig.Vec (BitVec 8) 8)
                        let i188 ← Zig.Vec.map2M (fun x0 x1 => pure (x0 == x1)) i187 i173
                        match ← ((do
                          let i190 ← pure (Zig.Vec.reduce (· || ·) i188)
                          if i190 then (do
                            let i192 ← pure ((← get).i)
                            let i193 ← Zig.callR (simd_firstTrue__anon_ce9453d97a8a i188)
                            let i194 ← pure ((i193).isSome)
                            match ← ((do
                              if i194 then (do
                                pure .br195)
                              else (do
                                throw (.site mem_findScalarPos__anon_cb7245b9af75Locals 198 .panic))) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
                            | .br195 => (do
                              let i200 ← Zig.optPayload i193
                              let i201 ← Zig.intCast false false 64 i200 (safe := false)
                              let i202 ← Zig.add false i192 i201
                              let i203 ← pure (some i202)
                              pure (.ret i203))
                            | e => pure e)
                          else (do
                            pure .br189)) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
                        | .br189 => (do
                          let i206 ← pure ((← get).i)
                          let i207 ← Zig.add false i206 (8 : BitVec 64)
                          let _i208 ← modify (fun s => { s with i := i207 })
                          pure .br165)
                        | e => pure e)
                      | e => pure e)
                    else (do
                      pure .br165)) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
                  | .br165 => (do
                    pure .br164)
                  | e => pure e) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
                | .br164 => (do
                  pure .br13)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          else (do
            pure .br13))
        | e => pure e) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
      | .br13 => (do
        let _i215 ← modify (fun s => { s with local214 := (0 : BitVec 64) })
        let i216 ← pure ((← get).i)
        let i217 ← pure p0.ptr
        let i218 ← Zig.callM (Zig.ptrProject i217 (·.elem 1 i216))
        let i219 ← pure p0.len
        let i220 ← pure (Zig.le false i216 i219)
        match ← ((do
          if i220 then (do
            pure .br221)
          else (do
            throw (.site mem_findScalarPos__anon_cb7245b9af75Locals 224 .outOfBounds))) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
        | .br221 => (do
          let i226 ← Zig.sub false i219 i216 (safe := false)
          let i227 ← pure p0.len
          let i228 ← pure (Zig.le false i219 i227)
          match ← ((do
            if i228 then (do
              pure .br229)
            else (do
              throw (.site mem_findScalarPos__anon_cb7245b9af75Locals 232 .outOfBounds))) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
          | .br229 => (do
            let i234 ← Zig.callM (Zig.checkSliceEnd p0.len i216 i226 0 >>= fun _ => pure (⟨i218, i226⟩ : Zig.Slice))
            let i235 ← pure ((← get).i)
            let i236 ← pure i234.len
            match ← ((do
              Zig.loop (mem_findScalarPos__anon_cb7245b9af75.loop238 p2 i234 i235 i236) mem_findScalarPos__anon_cb7245b9af75.again238) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit) with
            | .br237 => (do
              pure (.ret none))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM mem_findScalarPos__anon_cb7245b9af75Locals mem_findScalarPos__anon_cb7245b9af75Exit).run' (default : mem_findScalarPos__anon_cb7245b9af75Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_findScalarPos__anon_cb7245b9af75.loop238 mem_findScalarPos__anon_cb7245b9af75.loop28 mem_findScalarPos__anon_cb7245b9af75

structure mem_findScalar__anon_dd601c4a8a93Locals where
  deriving Inhabited

inductive mem_findScalar__anon_dd601c4a8a93Exit where
  | ret (v : Option (BitVec 64))

def mem_findScalar__anon_dd601c4a8a93 (p0 : Zig.Slice) (p1 : BitVec 8) : Zig.MemM (Option (BitVec 64)) := do
  let e ← ((do
    let i2 ← Zig.callM (mem_findScalarPos__anon_cb7245b9af75 p0 (0 : BitVec 64) p1)
    pure (.ret i2)) : Zig.MM mem_findScalar__anon_dd601c4a8a93Locals mem_findScalar__anon_dd601c4a8a93Exit).run' (default : mem_findScalar__anon_dd601c4a8a93Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_findScalar__anon_dd601c4a8a93

structure mem_findSentinel__anon_583bd97c811cLocals where
  i : BitVec 64
  deriving Inhabited

inductive mem_findSentinel__anon_583bd97c811cExit where
  | ret (v : BitVec 64)
  | br5
  | br3
  | rep4

def mem_findSentinel__anon_583bd97c811c.again4 : mem_findSentinel__anon_583bd97c811cExit → Bool
  | .rep4 => true
  | _ => false

def mem_findSentinel__anon_583bd97c811c.loop4 (p0 : Zig.Ptr) : Zig.MM mem_findSentinel__anon_583bd97c811cLocals mem_findSentinel__anon_583bd97c811cExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i6 ← pure ((← get).i)
    let i7 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 i6))
    let i8 ← pure (i7 != (0 : BitVec 8))
    if i8 then (do
      let i10 ← pure ((← get).i)
      let i11 ← Zig.add false i10 (1 : BitVec 64)
      let _i12 ← modify (fun s => { s with i := i11 })
      pure .br5)
    else (do
      pure .br3)) : Zig.MM mem_findSentinel__anon_583bd97c811cLocals mem_findSentinel__anon_583bd97c811cExit) with
  | .br5 => (do
    pure .rep4)
  | e => pure e

def mem_findSentinel__anon_583bd97c811c (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (mem_findSentinel__anon_583bd97c811c.loop4 p0) mem_findSentinel__anon_583bd97c811c.again4) : Zig.MM mem_findSentinel__anon_583bd97c811cLocals mem_findSentinel__anon_583bd97c811cExit) with
    | .br3 => (do
      let i16 ← pure ((← get).i)
      pure (.ret i16))
    | e => pure e) : Zig.MM mem_findSentinel__anon_583bd97c811cLocals mem_findSentinel__anon_583bd97c811cExit).run' (default : mem_findSentinel__anon_583bd97c811cLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_findSentinel__anon_583bd97c811c.loop4 mem_findSentinel__anon_583bd97c811c

structure mem_len__anon_7a568c628d23Locals where
  deriving Inhabited

inductive mem_len__anon_7a568c628d23Exit where
  | ret (v : BitVec 64)
  | br1

def mem_len__anon_7a568c628d23 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    match ← ((do
      pure .br1) : Zig.MM mem_len__anon_7a568c628d23Locals mem_len__anon_7a568c628d23Exit) with
    | .br1 => (do
      let i3 ← Zig.callM (mem_findSentinel__anon_583bd97c811c p0)
      pure (.ret i3))
    | e => pure e) : Zig.MM mem_len__anon_7a568c628d23Locals mem_len__anon_7a568c628d23Exit).run' (default : mem_len__anon_7a568c628d23Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_len__anon_7a568c628d23

structure zigc_c_string_strncmpLocals where
  deriving Inhabited

inductive zigc_c_string_strncmpExit where
  | ret (v : BitVec 32)
  | br6 (v : BitVec 32)

def zigc_c_string_strncmp (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i3 ← pure (p0)
    let i4 ← pure (p1)
    let i5 ← Zig.callM (mem_boundedOrderZ__anon_c47d7be5de32 i3 i4 p2)
    match ← ((do
      match i5 with
      | .eq => (do
        pure (.br6 (0 : BitVec 32)))
      | .gt => (do
        pure (.br6 (1 : BitVec 32)))
      | .lt => (do
        pure (.br6 (-(1 : BitVec 32))))) : Zig.MM zigc_c_string_strncmpLocals zigc_c_string_strncmpExit) with
    | .br6 v6 => (do
      pure (.ret v6))
    | e => pure e) : Zig.MM zigc_c_string_strncmpLocals zigc_c_string_strncmpExit).run' (default : zigc_c_string_strncmpLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] zigc_c_string_strncmp

structure zigc_c_string_strcmpLocals where
  deriving Inhabited

inductive zigc_c_string_strcmpExit where
  | ret (v : BitVec 32)

def zigc_c_string_strcmp (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i2 ← Zig.callM (zigc_c_string_strncmp p0 p1 (18446744073709551615 : BitVec 64))
    pure (.ret i2)) : Zig.MM zigc_c_string_strcmpLocals zigc_c_string_strcmpExit).run' (default : zigc_c_string_strcmpLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] zigc_c_string_strcmp

structure zigc_c_string_strchrLocals where
  deriving Inhabited

inductive zigc_c_string_strchrExit where
  | ret (v : Option (Zig.Ptr))
  | br4
  | br13 (v : BitVec 64)

def zigc_c_string_strchr (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let i2 ← pure (p0)
    let i3 ← Zig.callM (mem_len__anon_7a568c628d23 i2)
    match ← ((do
      let i5 ← pure (p1)
      let i6 ← pure (i5 == (0 : BitVec 32))
      if i6 then (do
        let i8 ← Zig.callM (Zig.ptrProject p0 (·.elem 1 i3))
        let i9 ← pure (i8)
        let i10 ← pure (some i9)
        pure (.ret i10))
      else (do
        pure .br4)) : Zig.MM zigc_c_string_strchrLocals zigc_c_string_strchrExit) with
    | .br4 => (do
      match ← ((do
        let i14 ← pure i2
        let i15 ← Zig.sub false i3 (0 : BitVec 64) (safe := false)
        let i16 ← pure (⟨i14, i15⟩ : Zig.Slice)
        let i17 ← pure (p1)
        let i18 ← pure (Zig.trunc 8 i17)
        let i19 ← Zig.callM (mem_findScalar__anon_dd601c4a8a93 i16 i18)
        let i20 ← pure ((i19).isSome)
        if i20 then (do
          let i22 ← Zig.optPayload i19
          pure (.br13 i22))
        else (do
          pure (.ret none))) : Zig.MM zigc_c_string_strchrLocals zigc_c_string_strchrExit) with
      | .br13 v13 => (do
        let _i25 ← Zig.callM (Zig.ptrProject p0 (·.elem 1 v13))
        let i26 ← Zig.callM (Zig.ptrProject p0 (·.elem 1 v13))
        let i27 ← pure (i26)
        let i28 ← pure (some i27)
        pure (.ret i28))
      | e => pure e)
    | e => pure e) : Zig.MM zigc_c_string_strchrLocals zigc_c_string_strchrExit).run' (default : zigc_c_string_strchrLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] zigc_c_string_strchr

structure entryLocals where
  a : BitVec 32
  b : BitVec 32
  buf : Zig.Ptr
  r : BitVec 32
  src : Zig.Ptr
  o : Zig.Ptr
  deriving Inhabited

inductive entryExit where
  | ret (v : BitVec 32)
  | br19
  | br88
  | br75 (v : BitVec 32)

def entry (p0 : BitVec 32) (p1 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let s6 ← Zig.allocStack 16 1
  let e ← ((do
    let _i3 ← modify (fun s => { s with a := p0 })
    let _i5 ← modify (fun s => { s with b := p1 })
    let i6 ← pure (← get).buf
    let _i7 ← Zig.storeUndef (Vector (BitVec 8) 16) 1 i6
    let i8 ← pure (i6)
    let i9 ← Zig.callM (Zig.ptrToOptional i8)
    let i10 ← pure ((← get).b)
    let i11 ← Zig.rem false i10 (26 : BitVec 32)
    let i12 ← pure (i11)
    let i13 ← Zig.add true (97 : BitVec 32) i12
    let _i14 ← (Zig.callM (compiler_rt_compiler_rt_fastMemset (← Zig.callM (pure i9)) i13 (16 : BitVec 64)) >>= fun r => Zig.callM (pure r))
    let i15 ← pure ((← get).a)
    let i16 ← Zig.rem false i15 (16 : BitVec 32)
    let i17 ← Zig.intCast false false 64 i16 (safe := false)
    let i18 ← pure (Zig.lt false i17 (16 : BitVec 64))
    match ← ((do
      if i18 then (do
        pure .br19)
      else (do
        throw (.site entryLocals 22 .outOfBounds))) : Zig.MM entryLocals entryExit) with
    | .br19 => (do
      let i24 ← Zig.callM (Zig.checkIndex (16 : BitVec 64) i17) >>= fun _ => Zig.callM (Zig.ptrProject i6 (·.elem 1 i17))
      let _i25 ← Zig.store (α := BitVec 8) 1 i24 (0 : BitVec 8)
      let i27 ← pure (i6)
      let i28 ← Zig.callM (compiler_rt_compiler_rt_strlen (← Zig.callM (Zig.abiPtr ({ nonNull := true, align := 1, sentinel := some (0 : BitVec 8) } : Zig.AbiPtrReq) i27)))
      let i29 ← pure (Zig.trunc 32 i28)
      let _i30 ← modify (fun s => { s with r := i29 })
      let _i32 ← modify (fun s => { s with src := (⟨some 0, 0⟩ : Zig.Ptr) })
      let i33 ← pure ((← get).r)
      let i34 ← pure ((← get).src)
      let i35 ← Zig.callM (compiler_rt_compiler_rt_strlen (← Zig.callM (Zig.abiPtr ({ nonNull := true, align := 1, sentinel := some (0 : BitVec 8) } : Zig.AbiPtrReq) i34)))
      let i36 ← pure (Zig.trunc 32 i35)
      let i37 ← pure (Zig.mulWrap i36 (100 : BitVec 32))
      let i38 ← pure (Zig.addWrap i33 i37)
      let _i39 ← modify (fun s => { s with r := i38 })
      let i40 ← pure ((← get).r)
      let i41 ← pure (i6)
      let i42 ← pure ((← get).src)
      let i43 ← Zig.callM (zigc_c_string_strcmp (← Zig.callM (Zig.abiPtr ({ nonNull := true, align := 1, sentinel := some (0 : BitVec 8) } : Zig.AbiPtrReq) i41)) (← Zig.callM (Zig.abiPtr ({ nonNull := true, align := 1, sentinel := some (0 : BitVec 8) } : Zig.AbiPtrReq) i42)))
      let i44 ← pure (i43)
      let i45 ← pure (Zig.lt true i44 (0 : BitVec 32))
      let i46 ← pure (if i45 then 1 else 0 : BitVec 1)
      let i47 ← Zig.intCast false true 32 i46 (safe := false)
      let i48 ← pure (i47)
      let i49 ← pure (Zig.mulWrap i48 (10000 : BitVec 32))
      let i50 ← pure (Zig.addWrap i40 i49)
      let _i51 ← modify (fun s => { s with r := i50 })
      let i52 ← pure ((← get).r)
      let i53 ← pure ((← get).src)
      let i54 ← Zig.callM (Zig.ptrToOptional i53)
      let i55 ← pure (i6)
      let i56 ← Zig.callM (Zig.ptrToOptional i55)
      let i57 ← pure ((← get).a)
      let i58 ← Zig.rem false i57 (4 : BitVec 32)
      let i59 ← Zig.intCast false false 64 i58 (safe := false)
      let i60 ← Zig.callM (compiler_rt_compiler_rt_memcmp (← Zig.callM (Zig.abiPtr ({ nonNull := true, align := 1, sentinel := none } : Zig.AbiPtrReq) (Zig.ptrOfOptional i54))) (← Zig.callM (Zig.abiPtr ({ nonNull := true, align := 1, sentinel := none } : Zig.AbiPtrReq) (Zig.ptrOfOptional i56))) i59)
      let i61 ← pure (i60)
      let i62 ← pure (i61 == (0 : BitVec 32))
      let i63 ← pure (if i62 then 1 else 0 : BitVec 1)
      let i64 ← Zig.intCast false true 32 i63 (safe := false)
      let i65 ← pure (i64)
      let i66 ← pure (Zig.mulWrap i65 (100000 : BitVec 32))
      let i67 ← pure (Zig.addWrap i52 i66)
      let _i68 ← modify (fun s => { s with r := i67 })
      let i70 ← pure ((← get).src)
      let i71 ← (Zig.callM (zigc_c_string_strchr (← Zig.callM (Zig.abiPtr ({ nonNull := true, align := 1, sentinel := some (0 : BitVec 8) } : Zig.AbiPtrReq) i70)) (119 : BitVec 32)) >>= fun r => Zig.callM (Zig.abiPtr ({ nonNull := false, align := 1, sentinel := none } : Zig.AbiPtrReq) (Zig.ptrOfOptional r)))
      let i72 ← pure (i71)
      let _i73 ← modify (fun s => { s with o := i72 })
      let i74 ← pure ((← get).r)
      match ← ((do
        let i76 ← pure ((← get).o)
        let i77 ← Zig.callM (do pure (!(← Zig.ptrIsNull i76)))
        if i77 then (do
          let i79 ← pure ((← get).o)
          let i80 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i79)))
          let i81 ← pure ((← get).src)
          let i82 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i81)))
          let i83 ← pure (Zig.subWrap i80 i82)
          let i84 ← pure (i83)
          let i85 ← Zig.divTrunc true i84 (1 : BitVec 64)
          let i86 ← Zig.rem true i84 (1 : BitVec 64)
          let i87 ← pure (i86 == (0 : BitVec 64))
          match ← ((do
            if i87 then (do
              pure .br88)
            else (do
              throw (.site entryLocals 91 .panic))) : Zig.MM entryLocals entryExit) with
          | .br88 => (do
            let i93 ← pure (Zig.trunc 32 i85)
            let i94 ← pure (i93)
            let i95 ← pure (Zig.mulWrap i94 (1000000 : BitVec 32))
            pure (.br75 i95))
          | e => pure e)
        else (do
          pure (.br75 (7 : BitVec 32)))) : Zig.MM entryLocals entryExit) with
      | .br75 v75 => (do
        let i98 ← pure (Zig.addWrap i74 v75)
        let _i99 ← modify (fun s => { s with r := i98 })
        let i100 ← pure ((← get).r)
        pure (.ret i100))
      | e => pure e)
    | e => pure e) : Zig.MM entryLocals entryExit).run' { (default : entryLocals) with buf := s6 }
  Zig.free s6
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] entry

structure zigc_c_malloc_nomemLocals where
  deriving Inhabited

inductive zigc_c_malloc_nomemExit where
  | ret (v : Option (Zig.Ptr))

def zigc_c_malloc_nomem  : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let i0 ← Zig.callM (Zig.Os.Linux.__errno_location)
    let _i1 ← Zig.store (α := BitVec 32) 4 i0 (12 : BitVec 32)
    pure (.ret none)) : Zig.MM zigc_c_malloc_nomemLocals zigc_c_malloc_nomemExit).run' (default : zigc_c_malloc_nomemLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] zigc_c_malloc_nomem

end CLibc