-- air2lean-profile: {"allocator_model":"translated","correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace AllocFba.Gen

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

structure heap_FixedBufferAllocator where
  end_index : BitVec 64
  buffer : Zig.Slice
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc heap_FixedBufferAllocator :=
  Zig.Enc.record 24 8 (fun (v : heap_FixedBufferAllocator) => (v.end_index, v.buffer)) (fun t => ({ end_index := t.1, buffer := t.2 } : heap_FixedBufferAllocator)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Zig.Slice))))

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["OutOfMemory", "Overflow", "WriteFailed", "ConcurrencyUnavailable", "Canceled", "InputOutput", "SystemResources", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "WouldBlock", "AccessDenied", "LockViolation", "Unexpected", "EndOfStream", "DiskQuota", "FileTooBig", "NoSpaceLeft", "DeviceBusy", "PermissionDenied", "BrokenPipe", "NotOpenForWriting", "NoDevice", "FileBusy", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "Unseekable", "Unimplemented", "CorruptedData", "ReadFailed", "NotTerminalDevice", "NonResizable", "LockedMemoryLimitExceeded", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "Unsupported", "InvalidDebugInfo", "MissingDebugInfo", "UnsupportedDebugInfo", "StreamTooLong", "NoSymtab", "NoStrtab", "BadSymtab", "TruncatedElfFile", "InvalidCompressedSection", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfClass", "InvalidElfEndian", "MemoryMappingNotSupported", "CrcMismatch", "MappingAlreadyExists", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "InvalidCharacter", "UnsupportedAddrSize", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidOperand", "InvalidRegister", "UnsupportedRegister", "UnsupportedDwarfVersion", "UnsupportedAugmentation", "IncompatibleRegisterSize", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "WindowTooSmall", "Closed", "ParseFailed", "UnresolvedScope", "InvalidEnd", "Incomplete", "NonCanonical", "InvalidDnsPacket", "InvalidHostName", "SectionOversize", "ThreadQuotaExceeded", "SizeTooSmall", "InvalidSyscallParameters"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: client.buffer
  (Array.replicate (Zig.Enc.size (Vector (BitVec 8) 16)) .undef, 1, .global),
  -- 1: heap.FixedBufferAllocator.alloc
  (#[.undef], 1, .constGlobal),
  -- 2: heap.FixedBufferAllocator.resize
  (#[.undef], 1, .constGlobal),
  -- 3: heap.FixedBufferAllocator.remap
  (#[.undef], 1, .constGlobal),
  -- 4: heap.FixedBufferAllocator.free
  (#[.undef], 1, .constGlobal),
  -- 5: a constant
  (Zig.Enc.encode (({ alloc := (⟨some 1, 0⟩ : Zig.Ptr), resize := (⟨some 2, 0⟩ : Zig.Ptr), remap := (⟨some 3, 0⟩ : Zig.Ptr), free := (⟨some 4, 0⟩ : Zig.Ptr) } : mem_Allocator_VTable) : mem_Allocator_VTable), 8, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. The words of `@returnAddress()` and of `undefined` pointers are `arbitrary` (`Mem.arbitrary`). -/
def mem0 (σ : Zig.Placement) (arbitrary : Array (BitVec 64) := #[]) : Zig.Mem := { Zig.Mem.ofGlobals σ globals0 with arbitrary }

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

structure heap_FixedBufferAllocator_allocatorLocals where
  local1 : mem_Allocator
  deriving Inhabited

inductive heap_FixedBufferAllocator_allocatorExit where
  | ret (v : mem_Allocator)

def heap_FixedBufferAllocator_allocator (p0 : Zig.Ptr) : Zig.MemM (mem_Allocator) := do
  let e ← ((do
    let i3 ← pure (p0)
    let _i4 ← modify (fun s => { s with local1 := { s.local1 with ptr := i3 } })
    let _i6 ← modify (fun s => { s with local1 := { s.local1 with vtable := (⟨some 5, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM heap_FixedBufferAllocator_allocatorLocals heap_FixedBufferAllocator_allocatorExit).run' (default : heap_FixedBufferAllocator_allocatorLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] heap_FixedBufferAllocator_allocator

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

structure mem_Allocator_allocBytesAligned__anon_0618802aa46aLocals where
  deriving Inhabited

inductive mem_Allocator_allocBytesAligned__anon_0618802aa46aExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3
  | br10 (v : Option (Zig.Ptr))
  | br9 (v : Zig.Ptr)

def mem_Allocator_allocBytesAligned__anon_0618802aa46a (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p1)
      let i5 ← pure (i4 == (0 : BitVec 64))
      if i5 then (do
        pure (.ret (.ok (⟨none, 18446744073709551615⟩ : Zig.Ptr) : Except Zig.ErrName (Zig.Ptr))))
      else (do
        pure .br3)) : Zig.MM mem_Allocator_allocBytesAligned__anon_0618802aa46aLocals mem_Allocator_allocBytesAligned__anon_0618802aa46aExit) with
    | .br3 => (do
      match ← ((do
        match ← ((do
          let i11 ← pure ((p0).vtable)
          let i12 ← pure i11
          let i13 ← Zig.load (Zig.Ptr) 8 i12
          let i14 ← pure ((p0).ptr)
          let i15 ← (if i13 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callM (heap_FixedBufferAllocator_alloc i14 p1 mem_Alignment.«1» p2) else throw .illegal)
          pure (.br10 i15)) : Zig.MM mem_Allocator_allocBytesAligned__anon_0618802aa46aLocals mem_Allocator_allocBytesAligned__anon_0618802aa46aExit) with
        | .br10 v10 => (do
          let i17 ← Zig.callR (Zig.optPtrIsSome v10)
          if i17 then (do
            let i19 ← Zig.optPayload v10
            pure (.br9 i19))
          else (do
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Ptr)))))
        | e => pure e) : Zig.MM mem_Allocator_allocBytesAligned__anon_0618802aa46aLocals mem_Allocator_allocBytesAligned__anon_0618802aa46aExit) with
      | .br9 v9 => (do
        let i22 ← pure v9
        let i23 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
        let i24 ← pure (⟨i22, i23⟩ : Zig.Slice)
        let _i25 ← pure i24.len
        let _i26 ← Zig.callM (Zig.memset (α := BitVec 8) 1 i24.ptr i24.len none)
        let i27 ← pure (v9)
        let i28 ← pure ((.ok i27) : Except Zig.ErrName (Zig.Ptr))
        pure (.ret i28))
      | e => pure e)
    | e => pure e) : Zig.MM mem_Allocator_allocBytesAligned__anon_0618802aa46aLocals mem_Allocator_allocBytesAligned__anon_0618802aa46aExit).run' (default : mem_Allocator_allocBytesAligned__anon_0618802aa46aLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocBytesAligned__anon_0618802aa46a

structure mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43Locals where
  deriving Inhabited

inductive mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43Exit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3 (v : BitVec 64)

def mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43 (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      let i4 ← Zig.callR (math_mul__anon_44faaf286c79 (1 : BitVec 64) p1)
      let i5 ← pure (Zig.isNonErr i4)
      if i5 then (do
        let i7 ← Zig.callR (Zig.unwrapPayload i4)
        pure (.br3 i7))
      else (do
        let _i9 ← Zig.callR (Zig.unwrapErr i4)
        pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Ptr))))) : Zig.MM mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43Locals mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43Exit) with
    | .br3 v3 => (do
      let i11 ← Zig.callM (mem_Allocator_allocBytesAligned__anon_0618802aa46a p0 v3 p2)
      pure (.ret i11))
    | e => pure e) : Zig.MM mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43Locals mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43Exit).run' (default : mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43Locals)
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

def mem_Allocator_alloc__anon_a8254a5f2b74 (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.MemM (Except Zig.ErrName (Zig.Slice)) := do
  let s14 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callM Zig.returnAddress
    match ← ((do
      let i4 ← Zig.callM (mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43 p0 p1 i2)
      match i4 with
      | .error _ => (do
        let i6 ← Zig.callR (Zig.unwrapErr i4)
        let i7 ← pure ((.error i6) : Except Zig.ErrName (Zig.Slice))
        pure (.br3 i7))
      | .ok v5 => (do
        let i9 ← pure v5
        let i10 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
        let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
        let i12 ← pure ((.ok i11) : Except Zig.ErrName (Zig.Slice))
        pure (.br3 i12))) : Zig.MM mem_Allocator_alloc__anon_a8254a5f2b74Locals mem_Allocator_alloc__anon_a8254a5f2b74Exit) with
    | .br3 v3 => (do
      let i14 ← pure (← get).local14
      let _i15 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i14 v3)
      let i16 ← pure (i14)
      let i17 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i16)
      pure (.ret i17))
    | e => pure e) : Zig.MM mem_Allocator_alloc__anon_a8254a5f2b74Locals mem_Allocator_alloc__anon_a8254a5f2b74Exit).run' { (default : mem_Allocator_alloc__anon_a8254a5f2b74Locals) with local14 := s14 }
  Zig.free s14
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_alloc__anon_a8254a5f2b74

structure mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals where
  deriving Inhabited

inductive mem_Allocator_allocBytesAligned__anon_c9141768de1aExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3
  | br10 (v : Option (Zig.Ptr))
  | br9 (v : Zig.Ptr)
  | br30

def mem_Allocator_allocBytesAligned__anon_c9141768de1a (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p1)
      let i5 ← pure (i4 == (0 : BitVec 64))
      if i5 then (do
        pure (.ret (.ok (⟨none, 18446744073709551612⟩ : Zig.Ptr) : Except Zig.ErrName (Zig.Ptr))))
      else (do
        pure .br3)) : Zig.MM mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals mem_Allocator_allocBytesAligned__anon_c9141768de1aExit) with
    | .br3 => (do
      match ← ((do
        match ← ((do
          let i11 ← pure ((p0).vtable)
          let i12 ← pure i11
          let i13 ← Zig.load (Zig.Ptr) 8 i12
          let i14 ← pure ((p0).ptr)
          let i15 ← (if i13 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callM (heap_FixedBufferAllocator_alloc i14 p1 mem_Alignment.«4» p2) else throw .illegal)
          pure (.br10 i15)) : Zig.MM mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals mem_Allocator_allocBytesAligned__anon_c9141768de1aExit) with
        | .br10 v10 => (do
          let i17 ← Zig.callR (Zig.optPtrIsSome v10)
          if i17 then (do
            let i19 ← Zig.optPayload v10
            pure (.br9 i19))
          else (do
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Ptr)))))
        | e => pure e) : Zig.MM mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals mem_Allocator_allocBytesAligned__anon_c9141768de1aExit) with
      | .br9 v9 => (do
        let i22 ← pure v9
        let i23 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
        let i24 ← pure (⟨i22, i23⟩ : Zig.Slice)
        let _i25 ← pure i24.len
        let _i26 ← Zig.callM (Zig.memset (α := BitVec 8) 1 i24.ptr i24.len none)
        let i27 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr v9)))
        let i28 ← pure (i27 &&& (3 : BitVec 64))
        let i29 ← pure (i28 == (0 : BitVec 64))
        match ← ((do
          if i29 then (do
            pure .br30)
          else (do
            throw (.site mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals 33 .panic))) : Zig.MM mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals mem_Allocator_allocBytesAligned__anon_c9141768de1aExit) with
        | .br30 => (do
          let i35 ← Zig.callM (Zig.checkAlign 4 v9 >>= fun _ => pure v9)
          let i36 ← pure ((.ok i35) : Except Zig.ErrName (Zig.Ptr))
          pure (.ret i36))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals mem_Allocator_allocBytesAligned__anon_c9141768de1aExit).run' (default : mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocBytesAligned__anon_c9141768de1a

structure mem_Allocator_allocWithSizeAndAlignment__anon_5c898506c1d8Locals where
  deriving Inhabited

inductive mem_Allocator_allocWithSizeAndAlignment__anon_5c898506c1d8Exit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3 (v : BitVec 64)

def mem_Allocator_allocWithSizeAndAlignment__anon_5c898506c1d8 (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      let i4 ← Zig.callR (math_mul__anon_44faaf286c79 (1 : BitVec 64) p1)
      let i5 ← pure (Zig.isNonErr i4)
      if i5 then (do
        let i7 ← Zig.callR (Zig.unwrapPayload i4)
        pure (.br3 i7))
      else (do
        let _i9 ← Zig.callR (Zig.unwrapErr i4)
        pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Ptr))))) : Zig.MM mem_Allocator_allocWithSizeAndAlignment__anon_5c898506c1d8Locals mem_Allocator_allocWithSizeAndAlignment__anon_5c898506c1d8Exit) with
    | .br3 v3 => (do
      let i11 ← Zig.callM (mem_Allocator_allocBytesAligned__anon_c9141768de1a p0 v3 p2)
      pure (.ret i11))
    | e => pure e) : Zig.MM mem_Allocator_allocWithSizeAndAlignment__anon_5c898506c1d8Locals mem_Allocator_allocWithSizeAndAlignment__anon_5c898506c1d8Exit).run' (default : mem_Allocator_allocWithSizeAndAlignment__anon_5c898506c1d8Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithSizeAndAlignment__anon_5c898506c1d8

structure mem_Allocator_alignedAlloc__anon_48ad47c7aa48Locals where
  deriving Inhabited

inductive mem_Allocator_alignedAlloc__anon_48ad47c7aa48Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br3 (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_alignedAlloc__anon_48ad47c7aa48 (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.MemM (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callM Zig.returnAddress
    match ← ((do
      let i4 ← Zig.callM (mem_Allocator_allocWithSizeAndAlignment__anon_5c898506c1d8 p0 p1 i2)
      match i4 with
      | .error _ => (do
        let i6 ← Zig.callR (Zig.unwrapErr i4)
        let i7 ← pure ((.error i6) : Except Zig.ErrName (Zig.Slice))
        pure (.br3 i7))
      | .ok v5 => (do
        let i9 ← pure v5
        let i10 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
        let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
        let i12 ← pure ((.ok i11) : Except Zig.ErrName (Zig.Slice))
        pure (.br3 i12))) : Zig.MM mem_Allocator_alignedAlloc__anon_48ad47c7aa48Locals mem_Allocator_alignedAlloc__anon_48ad47c7aa48Exit) with
    | .br3 v3 => (do
      pure (.ret v3))
    | e => pure e) : Zig.MM mem_Allocator_alignedAlloc__anon_48ad47c7aa48Locals mem_Allocator_alignedAlloc__anon_48ad47c7aa48Exit).run' (default : mem_Allocator_alignedAlloc__anon_48ad47c7aa48Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_alignedAlloc__anon_48ad47c7aa48

structure mem_absorbSentinel__anon_7d261968039cLocals where
  deriving Inhabited

inductive mem_absorbSentinel__anon_7d261968039cExit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_7d261968039c (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    pure (.ret p0)) : Zig.MM mem_absorbSentinel__anon_7d261968039cLocals mem_absorbSentinel__anon_7d261968039cExit).run' (default : mem_absorbSentinel__anon_7d261968039cLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_7d261968039c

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

structure mem_Allocator_free__anon_fde0a0a56281Locals where
  deriving Inhabited

inductive mem_Allocator_free__anon_fde0a0a56281Exit where
  | ret
  | br4
  | br15

def mem_Allocator_free__anon_fde0a0a56281 (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← Zig.callM (mem_absorbSentinel__anon_7d261968039c p1)
    let i3 ← pure (i2)
    match ← ((do
      let i5 ← pure i3.len
      let i6 ← pure (i5)
      let i7 ← pure (i6 == (0 : BitVec 64))
      if i7 then (do
        pure .ret)
      else (do
        pure .br4)) : Zig.MM mem_Allocator_free__anon_fde0a0a56281Locals mem_Allocator_free__anon_fde0a0a56281Exit) with
    | .br4 => (do
      let _i11 ← pure i3.len
      let _i12 ← Zig.callM (Zig.memset (α := BitVec 8) 1 i3.ptr i3.len none)
      let i13 ← Zig.callR (mem_Alignment_fromByteUnits (4 : BitVec 64))
      let i14 ← Zig.callM Zig.returnAddress
      match ← ((do
        let i16 ← pure ((p0).vtable)
        let i17 ← Zig.callM (Zig.ptrProject i16 (·.add 24))
        let i18 ← Zig.load (Zig.Ptr) 8 i17
        let i19 ← pure ((p0).ptr)
        let _i20 ← (if i18 == (⟨some 4, 0⟩ : Zig.Ptr) then Zig.callM (heap_FixedBufferAllocator_free i19 i3 i13 i14) else throw .illegal)
        pure .br15) : Zig.MM mem_Allocator_free__anon_fde0a0a56281Locals mem_Allocator_free__anon_fde0a0a56281Exit) with
      | .br15 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.MM mem_Allocator_free__anon_fde0a0a56281Locals mem_Allocator_free__anon_fde0a0a56281Exit).run' (default : mem_Allocator_free__anon_fde0a0a56281Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_fde0a0a56281

structure fba_alignedLocals where
  fba : Zig.Ptr
  local21 : Zig.Slice
  deriving Inhabited

inductive fba_alignedExit where
  | ret (v : BitVec 64)
  | br5
  | br13 (v : Zig.Slice)

def fba_aligned (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let s1 ← Zig.allocStack 24 8
  let e ← ((do
    let i1 ← pure (← get).fba
    let i2 ← Zig.callM (heap_FixedBufferAllocator_init (⟨(⟨some 0, 0⟩ : Zig.Ptr), (12 : BitVec 64)⟩ : Zig.Slice))
    let _i3 ← Zig.store (α := heap_FixedBufferAllocator) 8 i1 i2
    let i4 ← Zig.callM (heap_FixedBufferAllocator_allocator i1)
    match ← ((do
      let i6 ← Zig.callM (mem_Allocator_alloc__anon_a8254a5f2b74 i4 (1 : BitVec 64))
      let i7 ← pure (Zig.isNonErr i6)
      if i7 then (do
        let _i9 ← Zig.callR (Zig.unwrapPayload i6)
        pure .br5)
      else (do
        let _i11 ← Zig.callR (Zig.unwrapErr i6)
        pure (.ret (0 : BitVec 64)))) : Zig.MM fba_alignedLocals fba_alignedExit) with
    | .br5 => (do
      match ← ((do
        let i14 ← Zig.callM (mem_Allocator_alignedAlloc__anon_48ad47c7aa48 i4 p0)
        let i15 ← pure (Zig.isNonErr i14)
        if i15 then (do
          let i17 ← Zig.callR (Zig.unwrapPayload i14)
          pure (.br13 i17))
        else (do
          let _i19 ← Zig.callR (Zig.unwrapErr i14)
          pure (.ret (1 : BitVec 64)))) : Zig.MM fba_alignedLocals fba_alignedExit) with
      | .br13 v13 => (do
        let _i22 ← modify (fun s => { s with local21 := v13 })
        let i25 ← pure (((← get).local21).ptr)
        let i26 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i25)))
        let i27 ← Zig.rem false i26 (4 : BitVec 64)
        let _i28 ← Zig.callM (mem_Allocator_free__anon_fde0a0a56281 i4 v13)
        let i30 ← pure (((← get).local21).len)
        let i31 ← Zig.add false i27 i30
        pure (.ret i31))
      | e => pure e)
    | e => pure e) : Zig.MM fba_alignedLocals fba_alignedExit).run' { (default : fba_alignedLocals) with fba := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] fba_aligned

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

def mem_Allocator_free__anon_1e60e7ef40f5 (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← Zig.callM (mem_absorbSentinel__anon_7342b53a30ed p1)
    let i3 ← pure (i2)
    match ← ((do
      let i5 ← pure i3.len
      let i6 ← pure (i5)
      let i7 ← pure (i6 == (0 : BitVec 64))
      if i7 then (do
        pure .ret)
      else (do
        pure .br4)) : Zig.MM mem_Allocator_free__anon_1e60e7ef40f5Locals mem_Allocator_free__anon_1e60e7ef40f5Exit) with
    | .br4 => (do
      let _i11 ← pure i3.len
      let _i12 ← Zig.callM (Zig.memset (α := BitVec 8) 1 i3.ptr i3.len none)
      let i13 ← Zig.callR (mem_Alignment_fromByteUnits (1 : BitVec 64))
      let i14 ← Zig.callM Zig.returnAddress
      match ← ((do
        let i16 ← pure ((p0).vtable)
        let i17 ← Zig.callM (Zig.ptrProject i16 (·.add 24))
        let i18 ← Zig.load (Zig.Ptr) 8 i17
        let i19 ← pure ((p0).ptr)
        let _i20 ← (if i18 == (⟨some 4, 0⟩ : Zig.Ptr) then Zig.callM (heap_FixedBufferAllocator_free i19 i3 i13 i14) else throw .illegal)
        pure .br15) : Zig.MM mem_Allocator_free__anon_1e60e7ef40f5Locals mem_Allocator_free__anon_1e60e7ef40f5Exit) with
      | .br15 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.MM mem_Allocator_free__anon_1e60e7ef40f5Locals mem_Allocator_free__anon_1e60e7ef40f5Exit).run' (default : mem_Allocator_free__anon_1e60e7ef40f5Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_1e60e7ef40f5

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

def mem_Allocator_reallocAdvanced__anon_0df1ef68623e (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) (p3 : BitVec 64) : Zig.MemM (Except Zig.ErrName (Zig.Slice)) := do
  let s20 ← Zig.allocStack 24 8
  let e ← ((do
    match ← ((do
      let i5 ← pure p1.len
      let i6 ← pure (i5)
      let i7 ← pure (i6 == (0 : BitVec 64))
      if i7 then (do
        match ← ((do
          let i10 ← Zig.callM (mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43 p0 p2 p3)
          match i10 with
          | .error _ => (do
            let i12 ← Zig.callR (Zig.unwrapErr i10)
            let i13 ← pure ((.error i12) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i13))
          | .ok v11 => (do
            let i15 ← pure v11
            let i16 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
            let i17 ← pure (⟨i15, i16⟩ : Zig.Slice)
            let i18 ← pure ((.ok i17) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i18))) : Zig.MM mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
        | .br9 v9 => (do
          let i20 ← pure (← get).local20
          let _i21 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i20 v9)
          let i22 ← pure (i20)
          let i23 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i22)
          pure (.ret i23))
        | e => pure e)
      else (do
        pure .br4)) : Zig.MM mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
    | .br4 => (do
      match ← ((do
        let i27 ← pure (p2)
        let i28 ← pure (i27 == (0 : BitVec 64))
        if i28 then (do
          let _i30 ← Zig.callM (mem_Allocator_free__anon_1e60e7ef40f5 p0 p1)
          pure (.ret (.ok (⟨(⟨none, 18446744073709551615⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice) : Except Zig.ErrName (Zig.Slice))))
        else (do
          pure .br26)) : Zig.MM mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
      | .br26 => (do
        let i33 ← Zig.callM (mem_absorbSentinel__anon_7342b53a30ed p1)
        let i34 ← pure (i33)
        match ← ((do
          let i36 ← Zig.callR (math_mul__anon_44faaf286c79 (1 : BitVec 64) p2)
          let i37 ← pure (Zig.isNonErr i36)
          if i37 then (do
            let i39 ← Zig.callR (Zig.unwrapPayload i36)
            pure (.br35 i39))
          else (do
            let _i41 ← Zig.callR (Zig.unwrapErr i36)
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice))))) : Zig.MM mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
        | .br35 v35 => (do
          match ← ((do
            let i44 ← Zig.callR (mem_Alignment_fromByteUnits (1 : BitVec 64))
            match ← ((do
              let i46 ← pure ((p0).vtable)
              let i47 ← Zig.callM (Zig.ptrProject i46 (·.add 16))
              let i48 ← Zig.load (Zig.Ptr) 8 i47
              let i49 ← pure ((p0).ptr)
              let i50 ← (if i48 == (⟨some 3, 0⟩ : Zig.Ptr) then Zig.callM (heap_FixedBufferAllocator_remap i49 i34 i44 v35 p3) else throw .illegal)
              pure (.br45 i50)) : Zig.MM mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
            | .br45 v45 => (do
              let i52 ← Zig.callR (Zig.optPtrIsSome v45)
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
            | e => pure e) : Zig.MM mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
          | .br43 => (do
            match ← ((do
              let i63 ← Zig.callR (mem_Alignment_fromByteUnits (1 : BitVec 64))
              match ← ((do
                let i65 ← pure ((p0).vtable)
                let i66 ← pure i65
                let i67 ← Zig.load (Zig.Ptr) 8 i66
                let i68 ← pure ((p0).ptr)
                let i69 ← (if i67 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callM (heap_FixedBufferAllocator_alloc i68 v35 i63 p3) else throw .illegal)
                pure (.br64 i69)) : Zig.MM mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
              | .br64 v64 => (do
                let i71 ← Zig.callR (Zig.optPtrIsSome v64)
                if i71 then (do
                  let i73 ← Zig.optPayload v64
                  pure (.br62 i73))
                else (do
                  pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice)))))
              | e => pure e) : Zig.MM mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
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
                  throw (.site mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals 93 .outOfBounds))) : Zig.MM mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
              | .br90 => (do
                let i95 ← Zig.callM (Zig.checkSliceEnd i34.len (0 : BitVec 64) i87 0 >>= fun _ => pure (⟨i85, i87⟩ : Zig.Slice))
                let i96 ← pure i83.len
                let i97 ← pure i95.len
                let i98 ← pure (i96 == i97)
                match ← ((do
                  if i98 then (do
                    pure .br99)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals 102 .panic))) : Zig.MM mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
                | .br99 => (do
                  let i104 ← pure i95.ptr
                  let i105 ← pure i83.ptr
                  let i106 ← Zig.callM (Zig.ptrProject i104 (·.elem 1 i96))
                  let i107 ← Zig.callM (Zig.ptrProject i105 (·.elem 1 i96))
                  let i108 ← Zig.callM (Zig.ptrLe i106 i105)
                  let i109 ← Zig.callM (Zig.ptrLe i107 i104)
                  let i110 ← pure (i108 || i109)
                  match ← ((do
                    if i110 then (do
                      pure .br111)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals 114 .panic))) : Zig.MM mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
                  | .br111 => (do
                    let _i116 ← Zig.callM (Zig.memcpy 1 1 1 i83.ptr i104 i83.len i95.len)
                    let _i117 ← pure i34.len
                    let _i118 ← Zig.callM (Zig.memset (α := BitVec 8) 1 i34.ptr i34.len none)
                    let i119 ← Zig.callR (mem_Alignment_fromByteUnits (1 : BitVec 64))
                    match ← ((do
                      let i121 ← pure ((p0).vtable)
                      let i122 ← Zig.callM (Zig.ptrProject i121 (·.add 24))
                      let i123 ← Zig.load (Zig.Ptr) 8 i122
                      let i124 ← pure ((p0).ptr)
                      let _i125 ← (if i123 == (⟨some 4, 0⟩ : Zig.Ptr) then Zig.callM (heap_FixedBufferAllocator_free i124 i34 i119 p3) else throw .illegal)
                      pure .br120) : Zig.MM mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit) with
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
    | e => pure e) : Zig.MM mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals mem_Allocator_reallocAdvanced__anon_0df1ef68623eExit).run' { (default : mem_Allocator_reallocAdvanced__anon_0df1ef68623eLocals) with local20 := s20 }
  Zig.free s20
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_reallocAdvanced__anon_0df1ef68623e

structure mem_Allocator_realloc__anon_af0c43114565Locals where
  deriving Inhabited

inductive mem_Allocator_realloc__anon_af0c43114565Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_realloc__anon_af0c43114565 (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.MemM (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.callM Zig.returnAddress
    let i4 ← Zig.callM (mem_Allocator_reallocAdvanced__anon_0df1ef68623e p0 p1 p2 i3)
    pure (.ret i4)) : Zig.MM mem_Allocator_realloc__anon_af0c43114565Locals mem_Allocator_realloc__anon_af0c43114565Exit).run' (default : mem_Allocator_realloc__anon_af0c43114565Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_realloc__anon_af0c43114565

structure heap_FixedBufferAllocator_resetLocals where
  deriving Inhabited

inductive heap_FixedBufferAllocator_resetExit where
  | ret

def heap_FixedBufferAllocator_reset (p0 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let _i2 ← Zig.store (α := BitVec 64) 8 i1 (0 : BitVec 64)
    pure .ret) : Zig.MM heap_FixedBufferAllocator_resetLocals heap_FixedBufferAllocator_resetExit).run' (default : heap_FixedBufferAllocator_resetLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] heap_FixedBufferAllocator_reset

structure fba_clientLocals where
  fba : Zig.Ptr
  deriving Inhabited

inductive fba_clientExit where
  | ret (v : BitVec 32)
  | br5 (v : Zig.Slice)
  | br15 (v : Zig.Slice)
  | br25
  | br33
  | br45
  | br54
  | br64
  | br74 (v : Zig.Slice)
  | br84
  | br93

def fba_client (p0 : BitVec 8) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 24 8
  let e ← ((do
    let i1 ← pure (← get).fba
    let i2 ← Zig.callM (heap_FixedBufferAllocator_init (⟨(⟨some 0, 0⟩ : Zig.Ptr), (12 : BitVec 64)⟩ : Zig.Slice))
    let _i3 ← Zig.store (α := heap_FixedBufferAllocator) 8 i1 i2
    let i4 ← Zig.callM (heap_FixedBufferAllocator_allocator i1)
    match ← ((do
      let i6 ← Zig.callM (mem_Allocator_alloc__anon_a8254a5f2b74 i4 (4 : BitVec 64))
      let i7 ← pure (Zig.isNonErr i6)
      if i7 then (do
        let i9 ← Zig.callR (Zig.unwrapPayload i6)
        pure (.br5 i9))
      else (do
        let _i11 ← Zig.callR (Zig.unwrapErr i6)
        pure (.ret (1 : BitVec 32)))) : Zig.MM fba_clientLocals fba_clientExit) with
    | .br5 v5 => (do
      let _i13 ← pure v5.len
      let _i14 ← Zig.callM (Zig.memset (α := BitVec 8) 1 v5.ptr v5.len (some p0))
      match ← ((do
        let i16 ← Zig.callM (mem_Allocator_realloc__anon_af0c43114565 i4 v5 (8 : BitVec 64))
        let i17 ← pure (Zig.isNonErr i16)
        if i17 then (do
          let i19 ← Zig.callR (Zig.unwrapPayload i16)
          pure (.br15 i19))
        else (do
          let _i21 ← Zig.callR (Zig.unwrapErr i16)
          pure (.ret (2 : BitVec 32)))) : Zig.MM fba_clientLocals fba_clientExit) with
      | .br15 v15 => (do
        let i23 ← pure v15.len
        let i24 ← pure (Zig.lt false (7 : BitVec 64) i23)
        match ← ((do
          if i24 then (do
            pure .br25)
          else (do
            throw (.site fba_clientLocals 28 .outOfBounds))) : Zig.MM fba_clientLocals fba_clientExit) with
        | .br25 => (do
          let i30 ← Zig.callM (Zig.checkIndex v15.len (7 : BitVec 64)) >>= fun _ => Zig.callM (Zig.ptrProject v15.ptr (·.elem 1 (7 : BitVec 64)))
          let i31 ← pure (Zig.addWrap p0 (1 : BitVec 8))
          let _i32 ← Zig.store (α := BitVec 8) 1 i30 i31
          match ← ((do
            let i34 ← Zig.callM (mem_Allocator_alloc__anon_a8254a5f2b74 i4 (64 : BitVec 64))
            let i35 ← pure (Zig.isNonErr i34)
            if i35 then (do
              let i37 ← Zig.callR (Zig.unwrapPayload i34)
              let _i38 ← Zig.callM (mem_Allocator_free__anon_1e60e7ef40f5 i4 i37)
              pure (.ret (3 : BitVec 32)))
            else (do
              let _i40 ← Zig.callR (Zig.unwrapErr i34)
              let _i41 ← Zig.callR (Zig.unwrapErr i34)
              pure .br33)) : Zig.MM fba_clientLocals fba_clientExit) with
          | .br33 => (do
            let i43 ← pure v15.len
            let i44 ← pure (Zig.lt false (0 : BitVec 64) i43)
            match ← ((do
              if i44 then (do
                pure .br45)
              else (do
                throw (.site fba_clientLocals 48 .outOfBounds))) : Zig.MM fba_clientLocals fba_clientExit) with
            | .br45 => (do
              let i50 ← Zig.callM (Zig.checkIndex v15.len (0 : BitVec 64) >>= fun _ => Zig.load (BitVec 8) 1 (v15.ptr.elem 1 (0 : BitVec 64)))
              let i51 ← Zig.intCast false false 32 i50 (safe := false)
              let i52 ← pure v15.len
              let i53 ← pure (Zig.lt false (3 : BitVec 64) i52)
              match ← ((do
                if i53 then (do
                  pure .br54)
                else (do
                  throw (.site fba_clientLocals 57 .outOfBounds))) : Zig.MM fba_clientLocals fba_clientExit) with
              | .br54 => (do
                let i59 ← Zig.callM (Zig.checkIndex v15.len (3 : BitVec 64) >>= fun _ => Zig.load (BitVec 8) 1 (v15.ptr.elem 1 (3 : BitVec 64)))
                let i60 ← Zig.intCast false false 32 i59 (safe := false)
                let i61 ← Zig.add false i51 i60
                let i62 ← pure v15.len
                let i63 ← pure (Zig.lt false (7 : BitVec 64) i62)
                match ← ((do
                  if i63 then (do
                    pure .br64)
                  else (do
                    throw (.site fba_clientLocals 67 .outOfBounds))) : Zig.MM fba_clientLocals fba_clientExit) with
                | .br64 => (do
                  let i69 ← Zig.callM (Zig.checkIndex v15.len (7 : BitVec 64) >>= fun _ => Zig.load (BitVec 8) 1 (v15.ptr.elem 1 (7 : BitVec 64)))
                  let i70 ← Zig.intCast false false 32 i69 (safe := false)
                  let i71 ← Zig.add false i61 i70
                  let _i72 ← Zig.callM (mem_Allocator_free__anon_1e60e7ef40f5 i4 v15)
                  let _i73 ← Zig.callM (heap_FixedBufferAllocator_reset i1)
                  match ← ((do
                    let i75 ← Zig.callM (mem_Allocator_alloc__anon_a8254a5f2b74 i4 (12 : BitVec 64))
                    let i76 ← pure (Zig.isNonErr i75)
                    if i76 then (do
                      let i78 ← Zig.callR (Zig.unwrapPayload i75)
                      pure (.br74 i78))
                    else (do
                      let _i80 ← Zig.callR (Zig.unwrapErr i75)
                      pure (.ret (4 : BitVec 32)))) : Zig.MM fba_clientLocals fba_clientExit) with
                  | .br74 v74 => (do
                    let i82 ← pure v74.len
                    let i83 ← pure (Zig.lt false (11 : BitVec 64) i82)
                    match ← ((do
                      if i83 then (do
                        pure .br84)
                      else (do
                        throw (.site fba_clientLocals 87 .outOfBounds))) : Zig.MM fba_clientLocals fba_clientExit) with
                    | .br84 => (do
                      let i89 ← Zig.callM (Zig.checkIndex v74.len (11 : BitVec 64)) >>= fun _ => Zig.callM (Zig.ptrProject v74.ptr (·.elem 1 (11 : BitVec 64)))
                      let _i90 ← Zig.store (α := BitVec 8) 1 i89 p0
                      let i91 ← pure v74.len
                      let i92 ← pure (Zig.lt false (11 : BitVec 64) i91)
                      match ← ((do
                        if i92 then (do
                          pure .br93)
                        else (do
                          throw (.site fba_clientLocals 96 .outOfBounds))) : Zig.MM fba_clientLocals fba_clientExit) with
                      | .br93 => (do
                        let i98 ← Zig.callM (Zig.checkIndex v74.len (11 : BitVec 64) >>= fun _ => Zig.load (BitVec 8) 1 (v74.ptr.elem 1 (11 : BitVec 64)))
                        let _i99 ← Zig.store (α := BitVec 8) 1 (⟨some 0, 15⟩ : Zig.Ptr) i98
                        let _i100 ← Zig.callM (mem_Allocator_free__anon_1e60e7ef40f5 i4 v74)
                        pure (.ret i71))
                      | e => pure e)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM fba_clientLocals fba_clientExit).run' { (default : fba_clientLocals) with fba := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] fba_client

structure mem_Allocator_create__anon_8f6a81b88324Locals where
  local11 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_create__anon_8f6a81b88324Exit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br2 (v : Except Zig.ErrName (Zig.Ptr))

def mem_Allocator_create__anon_8f6a81b88324 (p0 : mem_Allocator) : Zig.MemM (Except Zig.ErrName (Zig.Ptr)) := do
  let s11 ← Zig.allocStack 16 8
  let e ← ((do
    let i1 ← Zig.callM Zig.returnAddress
    match ← ((do
      let i3 ← Zig.callM (mem_Allocator_allocBytesAligned__anon_c9141768de1a p0 (4 : BitVec 64) i1)
      match i3 with
      | .error _ => (do
        let i5 ← Zig.callR (Zig.unwrapErr i3)
        let i6 ← pure ((.error i5) : Except Zig.ErrName (Zig.Ptr))
        pure (.br2 i6))
      | .ok v4 => (do
        let i8 ← pure (v4)
        let i9 ← pure ((.ok i8) : Except Zig.ErrName (Zig.Ptr))
        pure (.br2 i9))) : Zig.MM mem_Allocator_create__anon_8f6a81b88324Locals mem_Allocator_create__anon_8f6a81b88324Exit) with
    | .br2 v2 => (do
      let i11 ← pure (← get).local11
      let _i12 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Ptr)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Ptr))); Zig.store (α := Except Zig.ErrName (Zig.Ptr)) 8 i11 v2)
      let i13 ← pure (i11)
      let i14 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Ptr)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Ptr))); Zig.load (Except Zig.ErrName (Zig.Ptr)) 8 i13)
      pure (.ret i14))
    | e => pure e) : Zig.MM mem_Allocator_create__anon_8f6a81b88324Locals mem_Allocator_create__anon_8f6a81b88324Exit).run' { (default : mem_Allocator_create__anon_8f6a81b88324Locals) with local11 := s11 }
  Zig.free s11
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_create__anon_8f6a81b88324

structure mem_Allocator_destroy__anon_7fa4accb9a56Locals where
  deriving Inhabited

inductive mem_Allocator_destroy__anon_7fa4accb9a56Exit where
  | ret
  | br8

def mem_Allocator_destroy__anon_7fa4accb9a56 (p0 : mem_Allocator) (p1 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← pure (p1)
    let i3 ← pure i2
    let i4 ← pure (i3)
    let i5 ← pure (⟨i4, (4 : BitVec 64)⟩ : Zig.Slice)
    let i6 ← Zig.callR (mem_Alignment_fromByteUnits (4 : BitVec 64))
    let i7 ← Zig.callM Zig.returnAddress
    match ← ((do
      let i9 ← pure ((p0).vtable)
      let i10 ← Zig.callM (Zig.ptrProject i9 (·.add 24))
      let i11 ← Zig.load (Zig.Ptr) 8 i10
      let i12 ← pure ((p0).ptr)
      let _i13 ← (if i11 == (⟨some 4, 0⟩ : Zig.Ptr) then Zig.callM (heap_FixedBufferAllocator_free i12 i5 i6 i7) else throw .illegal)
      pure .br8) : Zig.MM mem_Allocator_destroy__anon_7fa4accb9a56Locals mem_Allocator_destroy__anon_7fa4accb9a56Exit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM mem_Allocator_destroy__anon_7fa4accb9a56Locals mem_Allocator_destroy__anon_7fa4accb9a56Exit).run' (default : mem_Allocator_destroy__anon_7fa4accb9a56Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_destroy__anon_7fa4accb9a56

structure fba_createLocals where
  fba : Zig.Ptr
  deriving Inhabited

inductive fba_createExit where
  | ret (v : BitVec 32)
  | br5 (v : Zig.Ptr)

def fba_create (p0 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 24 8
  let e ← ((do
    let i1 ← pure (← get).fba
    let i2 ← Zig.callM (heap_FixedBufferAllocator_init (⟨(⟨some 0, 0⟩ : Zig.Ptr), (12 : BitVec 64)⟩ : Zig.Slice))
    let _i3 ← Zig.store (α := heap_FixedBufferAllocator) 8 i1 i2
    let i4 ← Zig.callM (heap_FixedBufferAllocator_allocator i1)
    match ← ((do
      let i6 ← Zig.callM (mem_Allocator_create__anon_8f6a81b88324 i4)
      let i7 ← pure (Zig.isNonErr i6)
      if i7 then (do
        let i9 ← Zig.callR (Zig.unwrapPayload i6)
        pure (.br5 i9))
      else (do
        let _i11 ← Zig.callR (Zig.unwrapErr i6)
        pure (.ret (0 : BitVec 32)))) : Zig.MM fba_createLocals fba_createExit) with
    | .br5 v5 => (do
      let _i13 ← Zig.store (α := BitVec 32) 4 v5 p0
      let i14 ← Zig.load (BitVec 32) 4 v5
      let _i15 ← Zig.callM (mem_Allocator_destroy__anon_7fa4accb9a56 i4 v5)
      pure (.ret i14))
    | e => pure e) : Zig.MM fba_createLocals fba_createExit).run' { (default : fba_createLocals) with fba := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] fba_create

structure mem_Allocator_dupe__anon_63991a21d32cLocals where
  deriving Inhabited

inductive mem_Allocator_dupe__anon_63991a21d32cExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br11
  | br23

def mem_Allocator_dupe__anon_63991a21d32c (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.MemM (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← pure p1.len
    let i3 ← Zig.callM (mem_Allocator_alloc__anon_a8254a5f2b74 p0 i2)
    match i3 with
    | .error _ => (do
      let i5 ← Zig.callR (Zig.unwrapErr i3)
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
          throw (.site mem_Allocator_dupe__anon_63991a21d32cLocals 14 .panic))) : Zig.MM mem_Allocator_dupe__anon_63991a21d32cLocals mem_Allocator_dupe__anon_63991a21d32cExit) with
      | .br11 => (do
        let i16 ← pure p1.ptr
        let i17 ← pure v4.ptr
        let i18 ← Zig.callM (Zig.ptrProject i16 (·.elem 1 i8))
        let i19 ← Zig.callM (Zig.ptrProject i17 (·.elem 1 i8))
        let i20 ← Zig.callM (Zig.ptrLe i18 i17)
        let i21 ← Zig.callM (Zig.ptrLe i19 i16)
        let i22 ← pure (i20 || i21)
        match ← ((do
          if i22 then (do
            pure .br23)
          else (do
            throw (.site mem_Allocator_dupe__anon_63991a21d32cLocals 26 .panic))) : Zig.MM mem_Allocator_dupe__anon_63991a21d32cLocals mem_Allocator_dupe__anon_63991a21d32cExit) with
        | .br23 => (do
          let _i28 ← Zig.callM (Zig.memcpy 1 1 1 v4.ptr i16 v4.len p1.len)
          let i29 ← pure ((.ok v4) : Except Zig.ErrName (Zig.Slice))
          pure (.ret i29))
        | e => pure e)
      | e => pure e)) : Zig.MM mem_Allocator_dupe__anon_63991a21d32cLocals mem_Allocator_dupe__anon_63991a21d32cExit).run' (default : mem_Allocator_dupe__anon_63991a21d32cLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_dupe__anon_63991a21d32c

structure fba_dupeLocals where
  fba : Zig.Ptr
  local8 : Zig.Ptr
  deriving Inhabited

inductive fba_dupeExit where
  | ret (v : BitVec 8)
  | br11 (v : Zig.Slice)
  | br22

def fba_dupe (p0 : BitVec 8) : Zig.MemM (BitVec 8) := do
  let s1 ← Zig.allocStack 24 8
  let s8 ← Zig.allocStack 3 1
  let e ← ((do
    let i1 ← pure (← get).fba
    let i2 ← Zig.callM (heap_FixedBufferAllocator_init (⟨(⟨some 0, 0⟩ : Zig.Ptr), (12 : BitVec 64)⟩ : Zig.Slice))
    let _i3 ← Zig.store (α := heap_FixedBufferAllocator) 8 i1 i2
    let i4 ← Zig.callM (heap_FixedBufferAllocator_allocator i1)
    let i5 ← pure (Zig.addWrap p0 (1 : BitVec 8))
    let i6 ← pure (Zig.addWrap p0 (2 : BitVec 8))
    let i7 ← pure (#v[p0, i5, i6] : Vector (BitVec 8) 3)
    let i8 ← pure (← get).local8
    let _i9 ← Zig.store (α := Vector (BitVec 8) 3) 1 i8 i7
    let i10 ← pure (i8)
    match ← ((do
      let i12 ← pure (⟨i10, (3 : BitVec 64)⟩ : Zig.Slice)
      let i13 ← Zig.callM (mem_Allocator_dupe__anon_63991a21d32c i4 i12)
      let i14 ← pure (Zig.isNonErr i13)
      if i14 then (do
        let i16 ← Zig.callR (Zig.unwrapPayload i13)
        pure (.br11 i16))
      else (do
        let _i18 ← Zig.callR (Zig.unwrapErr i13)
        pure (.ret (0 : BitVec 8)))) : Zig.MM fba_dupeLocals fba_dupeExit) with
    | .br11 v11 => (do
      let i20 ← pure v11.len
      let i21 ← pure (Zig.lt false (2 : BitVec 64) i20)
      match ← ((do
        if i21 then (do
          pure .br22)
        else (do
          throw (.site fba_dupeLocals 25 .outOfBounds))) : Zig.MM fba_dupeLocals fba_dupeExit) with
      | .br22 => (do
        let i27 ← Zig.callM (Zig.checkIndex v11.len (2 : BitVec 64) >>= fun _ => Zig.load (BitVec 8) 1 (v11.ptr.elem 1 (2 : BitVec 64)))
        let _i28 ← Zig.callM (mem_Allocator_free__anon_1e60e7ef40f5 i4 v11)
        pure (.ret i27))
      | e => pure e)
    | e => pure e) : Zig.MM fba_dupeLocals fba_dupeExit).run' { (default : fba_dupeLocals) with fba := s1, local8 := s8 }
  Zig.free s8
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] fba_dupe

structure fba_realloc_moveLocals where
  fba : Zig.Ptr
  deriving Inhabited

inductive fba_realloc_moveExit where
  | ret (v : BitVec 8)
  | br5 (v : Zig.Slice)
  | br15
  | br22
  | br30 (v : Zig.Slice)
  | br40

def fba_realloc_move (p0 : BitVec 8) : Zig.MemM (BitVec 8) := do
  let s1 ← Zig.allocStack 24 8
  let e ← ((do
    let i1 ← pure (← get).fba
    let i2 ← Zig.callM (heap_FixedBufferAllocator_init (⟨(⟨some 0, 0⟩ : Zig.Ptr), (12 : BitVec 64)⟩ : Zig.Slice))
    let _i3 ← Zig.store (α := heap_FixedBufferAllocator) 8 i1 i2
    let i4 ← Zig.callM (heap_FixedBufferAllocator_allocator i1)
    match ← ((do
      let i6 ← Zig.callM (mem_Allocator_alloc__anon_a8254a5f2b74 i4 (2 : BitVec 64))
      let i7 ← pure (Zig.isNonErr i6)
      if i7 then (do
        let i9 ← Zig.callR (Zig.unwrapPayload i6)
        pure (.br5 i9))
      else (do
        let _i11 ← Zig.callR (Zig.unwrapErr i6)
        pure (.ret (0 : BitVec 8)))) : Zig.MM fba_realloc_moveLocals fba_realloc_moveExit) with
    | .br5 v5 => (do
      let i13 ← pure v5.len
      let i14 ← pure (Zig.lt false (0 : BitVec 64) i13)
      match ← ((do
        if i14 then (do
          pure .br15)
        else (do
          throw (.site fba_realloc_moveLocals 18 .outOfBounds))) : Zig.MM fba_realloc_moveLocals fba_realloc_moveExit) with
      | .br15 => (do
        let i20 ← Zig.callM (Zig.checkIndex v5.len (0 : BitVec 64)) >>= fun _ => pure v5.ptr
        let _i21 ← Zig.store (α := BitVec 8) 1 i20 p0
        match ← ((do
          let i23 ← Zig.callM (mem_Allocator_alloc__anon_a8254a5f2b74 i4 (1 : BitVec 64))
          let i24 ← pure (Zig.isNonErr i23)
          if i24 then (do
            let _i26 ← Zig.callR (Zig.unwrapPayload i23)
            pure .br22)
          else (do
            let _i28 ← Zig.callR (Zig.unwrapErr i23)
            pure (.ret (1 : BitVec 8)))) : Zig.MM fba_realloc_moveLocals fba_realloc_moveExit) with
        | .br22 => (do
          match ← ((do
            let i31 ← Zig.callM (mem_Allocator_realloc__anon_af0c43114565 i4 v5 (4 : BitVec 64))
            let i32 ← pure (Zig.isNonErr i31)
            if i32 then (do
              let i34 ← Zig.callR (Zig.unwrapPayload i31)
              pure (.br30 i34))
            else (do
              let _i36 ← Zig.callR (Zig.unwrapErr i31)
              pure (.ret (2 : BitVec 8)))) : Zig.MM fba_realloc_moveLocals fba_realloc_moveExit) with
          | .br30 v30 => (do
            let i38 ← pure v30.len
            let i39 ← pure (Zig.lt false (0 : BitVec 64) i38)
            match ← ((do
              if i39 then (do
                pure .br40)
              else (do
                throw (.site fba_realloc_moveLocals 43 .outOfBounds))) : Zig.MM fba_realloc_moveLocals fba_realloc_moveExit) with
            | .br40 => (do
              let i45 ← Zig.callM (Zig.checkIndex v30.len (0 : BitVec 64) >>= fun _ => Zig.load (BitVec 8) 1 (v30.ptr.elem 1 (0 : BitVec 64)))
              pure (.ret i45))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM fba_realloc_moveLocals fba_realloc_moveExit).run' { (default : fba_realloc_moveLocals) with fba := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] fba_realloc_move

structure mem_Allocator_allocWithOptionsRetAddr__anon_f1027707f9a6Locals where
  deriving Inhabited

inductive mem_Allocator_allocWithOptionsRetAddr__anon_f1027707f9a6Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br4 (v : Except Zig.ErrName (Zig.Slice))
  | br21
  | br34
  | br42

def mem_Allocator_allocWithOptionsRetAddr__anon_f1027707f9a6 (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.add false p1 (1 : BitVec 64)
    match ← ((do
      let i5 ← Zig.callM (mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43 p0 i3 p2)
      match i5 with
      | .error _ => (do
        let i7 ← Zig.callR (Zig.unwrapErr i5)
        let i8 ← pure ((.error i7) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i8))
      | .ok v6 => (do
        let i10 ← pure v6
        let i11 ← Zig.sub false i3 (0 : BitVec 64) (safe := false)
        let i12 ← pure (⟨i10, i11⟩ : Zig.Slice)
        let i13 ← pure ((.ok i12) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i13))) : Zig.MM mem_Allocator_allocWithOptionsRetAddr__anon_f1027707f9a6Locals mem_Allocator_allocWithOptionsRetAddr__anon_f1027707f9a6Exit) with
    | .br4 v4 => (do
      match v4 with
      | .error _ => (do
        let i16 ← Zig.callR (Zig.unwrapErr v4)
        let i17 ← pure ((.error i16) : Except Zig.ErrName (Zig.Slice))
        pure (.ret i17))
      | .ok v15 => (do
        let i19 ← pure v15.len
        let i20 ← pure (Zig.lt false p1 i19)
        match ← ((do
          if i20 then (do
            pure .br21)
          else (do
            throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_f1027707f9a6Locals 24 .outOfBounds))) : Zig.MM mem_Allocator_allocWithOptionsRetAddr__anon_f1027707f9a6Locals mem_Allocator_allocWithOptionsRetAddr__anon_f1027707f9a6Exit) with
        | .br21 => (do
          let i26 ← Zig.callM (Zig.checkIndex v15.len p1) >>= fun _ => Zig.callM (Zig.ptrProject v15.ptr (·.elem 1 p1))
          let _i27 ← Zig.store (α := BitVec 8) 1 i26 (7 : BitVec 8)
          let i28 ← pure v15.ptr
          let i29 ← pure i28
          let i30 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
          let i31 ← pure v15.len
          let i32 ← Zig.add false p1 (1 : BitVec 64)
          let i33 ← pure (Zig.le false i32 i31)
          match ← ((do
            if i33 then (do
              pure .br34)
            else (do
              throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_f1027707f9a6Locals 37 .outOfBounds))) : Zig.MM mem_Allocator_allocWithOptionsRetAddr__anon_f1027707f9a6Locals mem_Allocator_allocWithOptionsRetAddr__anon_f1027707f9a6Exit) with
          | .br34 => (do
            let i39 ← Zig.callM (Zig.checkSliceEnd v15.len (0 : BitVec 64) i30 1 >>= fun _ => pure (⟨i29, i30⟩ : Zig.Slice))
            let i40 ← Zig.callM (Zig.checkSentinelIndex i39.len i30 >>= fun _ => Zig.load (BitVec 8) 1 (i39.ptr.elem 1 i30))
            let i41 ← pure ((7 : BitVec 8) == i40)
            match ← ((do
              if i41 then (do
                pure .br42)
              else (do
                throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_f1027707f9a6Locals 45 .panic))) : Zig.MM mem_Allocator_allocWithOptionsRetAddr__anon_f1027707f9a6Locals mem_Allocator_allocWithOptionsRetAddr__anon_f1027707f9a6Exit) with
            | .br42 => (do
              let i47 ← pure ((.ok i39) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i47))
            | e => pure e)
          | e => pure e)
        | e => pure e))
    | e => pure e) : Zig.MM mem_Allocator_allocWithOptionsRetAddr__anon_f1027707f9a6Locals mem_Allocator_allocWithOptionsRetAddr__anon_f1027707f9a6Exit).run' (default : mem_Allocator_allocWithOptionsRetAddr__anon_f1027707f9a6Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithOptionsRetAddr__anon_f1027707f9a6

structure mem_Allocator_allocSentinel__anon_79cb42d26607Locals where
  local4 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_allocSentinel__anon_79cb42d26607Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_allocSentinel__anon_79cb42d26607 (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.MemM (Except Zig.ErrName (Zig.Slice)) := do
  let s4 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callM Zig.returnAddress
    let i3 ← Zig.callM (mem_Allocator_allocWithOptionsRetAddr__anon_f1027707f9a6 p0 p1 i2)
    let i4 ← pure (← get).local4
    let _i5 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i4 i3)
    let i6 ← pure (i4)
    let i7 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i6)
    pure (.ret i7)) : Zig.MM mem_Allocator_allocSentinel__anon_79cb42d26607Locals mem_Allocator_allocSentinel__anon_79cb42d26607Exit).run' { (default : mem_Allocator_allocSentinel__anon_79cb42d26607Locals) with local4 := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_allocSentinel__anon_79cb42d26607

structure mem_absorbSentinel__anon_5ea1d913f4ddLocals where
  local1 : Zig.Slice
  deriving Inhabited

inductive mem_absorbSentinel__anon_5ea1d913f4ddExit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_5ea1d913f4dd (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i6 ← pure (((← get).local1).len)
    let i7 ← Zig.add false i6 (1 : BitVec 64)
    let i8 ← pure (((← get).local1).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM mem_absorbSentinel__anon_5ea1d913f4ddLocals mem_absorbSentinel__anon_5ea1d913f4ddExit).run' (default : mem_absorbSentinel__anon_5ea1d913f4ddLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_5ea1d913f4dd

structure mem_Allocator_free__anon_4cd0e3a7c1bfLocals where
  deriving Inhabited

inductive mem_Allocator_free__anon_4cd0e3a7c1bfExit where
  | ret
  | br4
  | br15

def mem_Allocator_free__anon_4cd0e3a7c1bf (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← Zig.callM (mem_absorbSentinel__anon_5ea1d913f4dd p1)
    let i3 ← pure (i2)
    match ← ((do
      let i5 ← pure i3.len
      let i6 ← pure (i5)
      let i7 ← pure (i6 == (0 : BitVec 64))
      if i7 then (do
        pure .ret)
      else (do
        pure .br4)) : Zig.MM mem_Allocator_free__anon_4cd0e3a7c1bfLocals mem_Allocator_free__anon_4cd0e3a7c1bfExit) with
    | .br4 => (do
      let _i11 ← pure i3.len
      let _i12 ← Zig.callM (Zig.memset (α := BitVec 8) 1 i3.ptr i3.len none)
      let i13 ← Zig.callR (mem_Alignment_fromByteUnits (1 : BitVec 64))
      let i14 ← Zig.callM Zig.returnAddress
      match ← ((do
        let i16 ← pure ((p0).vtable)
        let i17 ← Zig.callM (Zig.ptrProject i16 (·.add 24))
        let i18 ← Zig.load (Zig.Ptr) 8 i17
        let i19 ← pure ((p0).ptr)
        let _i20 ← (if i18 == (⟨some 4, 0⟩ : Zig.Ptr) then Zig.callM (heap_FixedBufferAllocator_free i19 i3 i13 i14) else throw .illegal)
        pure .br15) : Zig.MM mem_Allocator_free__anon_4cd0e3a7c1bfLocals mem_Allocator_free__anon_4cd0e3a7c1bfExit) with
      | .br15 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.MM mem_Allocator_free__anon_4cd0e3a7c1bfLocals mem_Allocator_free__anon_4cd0e3a7c1bfExit).run' (default : mem_Allocator_free__anon_4cd0e3a7c1bfLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_4cd0e3a7c1bf

structure fba_sentinelLocals where
  fba : Zig.Ptr
  deriving Inhabited

inductive fba_sentinelExit where
  | ret (v : BitVec 8)
  | br5 (v : Zig.Slice)
  | br15

def fba_sentinel (p0 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s1 ← Zig.allocStack 24 8
  let e ← ((do
    let i1 ← pure (← get).fba
    let i2 ← Zig.callM (heap_FixedBufferAllocator_init (⟨(⟨some 0, 0⟩ : Zig.Ptr), (12 : BitVec 64)⟩ : Zig.Slice))
    let _i3 ← Zig.store (α := heap_FixedBufferAllocator) 8 i1 i2
    let i4 ← Zig.callM (heap_FixedBufferAllocator_allocator i1)
    match ← ((do
      let i6 ← Zig.callM (mem_Allocator_allocSentinel__anon_79cb42d26607 i4 p0)
      let i7 ← pure (Zig.isNonErr i6)
      if i7 then (do
        let i9 ← Zig.callR (Zig.unwrapPayload i6)
        pure (.br5 i9))
      else (do
        let _i11 ← Zig.callR (Zig.unwrapErr i6)
        pure (.ret (0 : BitVec 8)))) : Zig.MM fba_sentinelLocals fba_sentinelExit) with
    | .br5 v5 => (do
      let i13 ← pure v5.len
      let i14 ← pure (Zig.le false p0 i13)
      match ← ((do
        if i14 then (do
          pure .br15)
        else (do
          throw (.site fba_sentinelLocals 18 .outOfBounds))) : Zig.MM fba_sentinelLocals fba_sentinelExit) with
      | .br15 => (do
        let i20 ← Zig.callM (Zig.checkSentinelIndex v5.len p0 >>= fun _ => Zig.load (BitVec 8) 1 (v5.ptr.elem 1 p0))
        let _i21 ← Zig.callM (mem_Allocator_free__anon_4cd0e3a7c1bf i4 v5)
        pure (.ret i20))
      | e => pure e)
    | e => pure e) : Zig.MM fba_sentinelLocals fba_sentinelExit).run' { (default : fba_sentinelLocals) with fba := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] fba_sentinel

end AllocFba.Gen