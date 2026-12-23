-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace Search

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["ConcurrencyUnavailable", "Canceled", "InputOutput", "SystemResources", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "WouldBlock", "AccessDenied", "LockViolation", "Unexpected", "EndOfStream", "DiskQuota", "FileTooBig", "NoSpaceLeft", "DeviceBusy", "PermissionDenied", "BrokenPipe", "NotOpenForWriting", "NoDevice", "FileBusy", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "Unseekable", "Unimplemented", "CorruptedData", "ReadFailed", "NotTerminalDevice", "NonResizable", "LockedMemoryLimitExceeded", "OutOfMemory", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "Unsupported", "WriteFailed", "Overflow", "InvalidDebugInfo", "MissingDebugInfo", "UnsupportedDebugInfo", "StreamTooLong", "NoSymtab", "NoStrtab", "BadSymtab", "TruncatedElfFile", "InvalidCompressedSection", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfClass", "InvalidElfEndian", "MemoryMappingNotSupported", "CrcMismatch", "MappingAlreadyExists", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "InvalidCharacter", "UnsupportedAddrSize", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidOperand", "InvalidRegister", "UnsupportedRegister", "UnsupportedDwarfVersion", "UnsupportedAugmentation", "IncompatibleRegisterSize", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "WindowTooSmall", "Closed", "ParseFailed", "UnresolvedScope", "InvalidEnd", "Incomplete", "NonCanonical", "InvalidDnsPacket", "InvalidHostName", "SectionOversize", "ThreadQuotaExceeded", "SizeTooSmall", "InvalidSyscallParameters"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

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

structure mem_findSentinel__anon_7119662e8cbdLocals where
  i : BitVec 64
  deriving Inhabited

inductive mem_findSentinel__anon_7119662e8cbdExit where
  | ret (v : BitVec 64)
  | br5
  | br3
  | rep4

def mem_findSentinel__anon_7119662e8cbd.again4 : mem_findSentinel__anon_7119662e8cbdExit → Bool
  | .rep4 => true
  | _ => false

def mem_findSentinel__anon_7119662e8cbd.loop4 (p0 : Zig.Ptr) : Zig.MM mem_findSentinel__anon_7119662e8cbdLocals mem_findSentinel__anon_7119662e8cbdExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i6 ← pure ((← get).i)
    let i7 ← Zig.callM (Zig.load (BitVec 16) 2 (p0.elem 2 i6))
    let i8 ← pure (i7 != (0 : BitVec 16))
    if i8 then (do
      let i10 ← pure ((← get).i)
      let i11 ← Zig.add false i10 (1 : BitVec 64)
      let _i12 ← modify (fun s => { s with i := i11 })
      pure .br5)
    else (do
      pure .br3)) : Zig.MM mem_findSentinel__anon_7119662e8cbdLocals mem_findSentinel__anon_7119662e8cbdExit) with
  | .br5 => (do
    pure .rep4)
  | e => pure e

def mem_findSentinel__anon_7119662e8cbd (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (mem_findSentinel__anon_7119662e8cbd.loop4 p0) mem_findSentinel__anon_7119662e8cbd.again4) : Zig.MM mem_findSentinel__anon_7119662e8cbdLocals mem_findSentinel__anon_7119662e8cbdExit) with
    | .br3 => (do
      let i16 ← pure ((← get).i)
      pure (.ret i16))
    | e => pure e) : Zig.MM mem_findSentinel__anon_7119662e8cbdLocals mem_findSentinel__anon_7119662e8cbdExit).run' (default : mem_findSentinel__anon_7119662e8cbdLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_findSentinel__anon_7119662e8cbd.loop4 mem_findSentinel__anon_7119662e8cbd

structure mem_findSentinel__anon_bffb17295bb9Locals where
  i : BitVec 64
  deriving Inhabited

inductive mem_findSentinel__anon_bffb17295bb9Exit where
  | ret (v : BitVec 64)
  | br5
  | br3
  | rep4

def mem_findSentinel__anon_bffb17295bb9.again4 : mem_findSentinel__anon_bffb17295bb9Exit → Bool
  | .rep4 => true
  | _ => false

def mem_findSentinel__anon_bffb17295bb9.loop4 (p0 : Zig.Ptr) : Zig.MM mem_findSentinel__anon_bffb17295bb9Locals mem_findSentinel__anon_bffb17295bb9Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i6 ← pure ((← get).i)
    let i7 ← Zig.callM (Zig.load (BitVec 32) 4 (p0.elem 4 i6))
    let i8 ← pure (i7 != (0 : BitVec 32))
    if i8 then (do
      let i10 ← pure ((← get).i)
      let i11 ← Zig.add false i10 (1 : BitVec 64)
      let _i12 ← modify (fun s => { s with i := i11 })
      pure .br5)
    else (do
      pure .br3)) : Zig.MM mem_findSentinel__anon_bffb17295bb9Locals mem_findSentinel__anon_bffb17295bb9Exit) with
  | .br5 => (do
    pure .rep4)
  | e => pure e

def mem_findSentinel__anon_bffb17295bb9 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (mem_findSentinel__anon_bffb17295bb9.loop4 p0) mem_findSentinel__anon_bffb17295bb9.again4) : Zig.MM mem_findSentinel__anon_bffb17295bb9Locals mem_findSentinel__anon_bffb17295bb9Exit) with
    | .br3 => (do
      let i16 ← pure ((← get).i)
      pure (.ret i16))
    | e => pure e) : Zig.MM mem_findSentinel__anon_bffb17295bb9Locals mem_findSentinel__anon_bffb17295bb9Exit).run' (default : mem_findSentinel__anon_bffb17295bb9Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_findSentinel__anon_bffb17295bb9.loop4 mem_findSentinel__anon_bffb17295bb9

structure mem_len__anon_7a43e7f2fcd6Locals where
  deriving Inhabited

inductive mem_len__anon_7a43e7f2fcd6Exit where
  | ret (v : BitVec 64)
  | br1

def mem_len__anon_7a43e7f2fcd6 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    match ← ((do
      pure .br1) : Zig.MM mem_len__anon_7a43e7f2fcd6Locals mem_len__anon_7a43e7f2fcd6Exit) with
    | .br1 => (do
      let i3 ← Zig.callM (mem_findSentinel__anon_7119662e8cbd p0)
      pure (.ret i3))
    | e => pure e) : Zig.MM mem_len__anon_7a43e7f2fcd6Locals mem_len__anon_7a43e7f2fcd6Exit).run' (default : mem_len__anon_7a43e7f2fcd6Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_len__anon_7a43e7f2fcd6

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

structure mem_len__anon_cbcc1937d7f7Locals where
  deriving Inhabited

inductive mem_len__anon_cbcc1937d7f7Exit where
  | ret (v : BitVec 64)
  | br1

def mem_len__anon_cbcc1937d7f7 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    match ← ((do
      pure .br1) : Zig.MM mem_len__anon_cbcc1937d7f7Locals mem_len__anon_cbcc1937d7f7Exit) with
    | .br1 => (do
      let i3 ← Zig.callM (mem_findSentinel__anon_bffb17295bb9 p0)
      pure (.ret i3))
    | e => pure e) : Zig.MM mem_len__anon_cbcc1937d7f7Locals mem_len__anon_cbcc1937d7f7Exit).run' (default : mem_len__anon_cbcc1937d7f7Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_len__anon_cbcc1937d7f7

structure cmp8Locals where
  i : BitVec 64
  deriving Inhabited

inductive cmp8Exit where
  | ret (v : BitVec 32)
  | br21
  | br13
  | br7
  | br5
  | rep6

def cmp8.again6 : cmp8Exit → Bool
  | .rep6 => true
  | _ => false

def cmp8.loop6 (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MM cmp8Locals cmp8Exit := do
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
            pure .br21)) : Zig.MM cmp8Locals cmp8Exit) with
        | .br21 => (do
          pure .br13)
        | e => pure e) : Zig.MM cmp8Locals cmp8Exit) with
      | .br13 => (do
        let i28 ← pure ((← get).i)
        let i29 ← Zig.add false i28 (1 : BitVec 64)
        let _i30 ← modify (fun s => { s with i := i29 })
        pure .br7)
      | e => pure e)
    else (do
      pure .br5)) : Zig.MM cmp8Locals cmp8Exit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

def cmp8 (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (cmp8.loop6 p0 p1 p2) cmp8.again6) : Zig.MM cmp8Locals cmp8Exit) with
    | .br5 => (do
      pure (.ret (0 : BitVec 32)))
    | e => pure e) : Zig.MM cmp8Locals cmp8Exit).run' (default : cmp8Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] cmp8.loop6 cmp8

structure eql16Locals where
  local3 : BitVec 64
  deriving Inhabited

inductive eql16Exit where
  | ret (v : Bool)
  | br14
  | br29
  | br22
  | br19
  | rep20

def eql16.again20 : eql16Exit → Bool
  | .rep20 => true
  | _ => false

def eql16.loop20 (i7 : Zig.Slice) (i10 : Zig.Slice) (i11 : BitVec 64) : Zig.MM eql16Locals eql16Exit := do
  Zig.callM Zig.tick
  let i21 ← pure ((← get).local3)
  match ← ((do
    let i23 ← pure (i21)
    let i24 ← pure (i11)
    let i25 ← pure (Zig.lt false i23 i24)
    if i25 then (do
      let i27 ← Zig.callM (Zig.checkIndex i7.len i21 >>= fun _ => Zig.load (BitVec 16) 2 (i7.ptr.elem 2 i21))
      let i28 ← Zig.callM (Zig.checkIndex i10.len i21 >>= fun _ => Zig.load (BitVec 16) 2 (i10.ptr.elem 2 i21))
      match ← ((do
        let i30 ← pure (i27 != i28)
        if i30 then (do
          pure (.ret false))
        else (do
          pure .br29)) : Zig.MM eql16Locals eql16Exit) with
      | .br29 => (do
        pure .br22)
      | e => pure e)
    else (do
      pure .br19)) : Zig.MM eql16Locals eql16Exit) with
  | .br22 => (do
    let i36 ← Zig.add false i21 (1 : BitVec 64) (safe := false)
    let _i37 ← modify (fun s => { s with local3 := i36 })
    pure .rep20)
  | e => pure e

def eql16 (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Bool) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 64) })
    let i5 ← pure p0
    let i6 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i7 ← pure (⟨i5, i6⟩ : Zig.Slice)
    let i8 ← pure p1
    let i9 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i10 ← pure (⟨i8, i9⟩ : Zig.Slice)
    let i11 ← pure i7.len
    let i12 ← pure i10.len
    let i13 ← pure (i11 == i12)
    match ← ((do
      if i13 then (do
        pure .br14)
      else (do
        throw (.site eql16Locals 17 .panic))) : Zig.MM eql16Locals eql16Exit) with
    | .br14 => (do
      match ← ((do
        Zig.loop (eql16.loop20 i7 i10 i11) eql16.again20) : Zig.MM eql16Locals eql16Exit) with
      | .br19 => (do
        pure (.ret true))
      | e => pure e)
    | e => pure e) : Zig.MM eql16Locals eql16Exit).run' (default : eql16Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] eql16.loop20 eql16

structure find32Locals where
  i : BitVec 64
  deriving Inhabited

inductive find32Exit where
  | ret (v : BitVec 64)
  | br5
  | br13
  | br7
  | rep6

def find32.again6 : find32Exit → Bool
  | .rep6 => true
  | _ => false

def find32.loop6 (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 32) : Zig.MM find32Locals find32Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i8 ← pure ((← get).i)
    let i9 ← pure (i8)
    let i10 ← pure (p1)
    let i11 ← pure (Zig.lt false i9 i10)
    if i11 then (do
      match ← ((do
        let i14 ← pure ((← get).i)
        let i15 ← Zig.callM (Zig.load (BitVec 32) 4 (p0.elem 4 i14))
        let i16 ← pure (i15 == p2)
        if i16 then (do
          pure .br5)
        else (do
          pure .br13)) : Zig.MM find32Locals find32Exit) with
      | .br13 => (do
        let i20 ← pure ((← get).i)
        let i21 ← Zig.add false i20 (1 : BitVec 64)
        let _i22 ← modify (fun s => { s with i := i21 })
        pure .br7)
      | e => pure e)
    else (do
      pure .br5)) : Zig.MM find32Locals find32Exit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

def find32 (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 32) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (find32.loop6 p0 p1 p2) find32.again6) : Zig.MM find32Locals find32Exit) with
    | .br5 => (do
      let i26 ← pure ((← get).i)
      pure (.ret i26))
    | e => pure e) : Zig.MM find32Locals find32Exit).run' (default : find32Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] find32.loop6 find32

structure len16Locals where
  deriving Inhabited

inductive len16Exit where
  | ret (v : BitVec 64)

def len16 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.callM (mem_len__anon_7a43e7f2fcd6 p0)
    pure (.ret i1)) : Zig.MM len16Locals len16Exit).run' (default : len16Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] len16

structure len32Locals where
  deriving Inhabited

inductive len32Exit where
  | ret (v : BitVec 64)

def len32 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.callM (mem_len__anon_cbcc1937d7f7 p0)
    pure (.ret i1)) : Zig.MM len32Locals len32Exit).run' (default : len32Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] len32

structure len8Locals where
  deriving Inhabited

inductive len8Exit where
  | ret (v : BitVec 64)

def len8 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.callM (mem_len__anon_7a568c628d23 p0)
    pure (.ret i1)) : Zig.MM len8Locals len8Exit).run' (default : len8Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] len8

end Search