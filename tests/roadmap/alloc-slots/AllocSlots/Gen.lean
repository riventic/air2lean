-- air2lean-profile: {"allocator_model":"translated","correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
-- air2lean-interfaces: {"ext":[{"field":"call0","type":"fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8"},{"field":"call1","type":"fn (*anyopaque, []u8, mem.Alignment, usize, usize) ?[*]u8"},{"field":"call2","type":"fn (*anyopaque, []u8, mem.Alignment, usize) void"}],"interfaces":[{"contract":"Zig.CAllocSpec","interface":"std.mem.Allocator","premise":"EXT-05","struct":"mem.Allocator.VTable"}]}
import ZigLean


namespace AllocSlots.Gen

structure Slot where
  bytes : Vector Zig.Byte 16
  deriving Repr, Inhabited, DecidableEq

def Slot.get_next (u : Slot) : Zig.Result (Option (Zig.Ptr)) := Zig.Raw.get (Option (Zig.Ptr)) u.bytes

def Slot.set_next (v : Option (Zig.Ptr)) (u : Slot) : Slot :=
  ⟨Zig.Raw.set u.bytes v⟩

def Slot.get_bytes (u : Slot) : Zig.Result (Vector (BitVec 8) 16) := Zig.Raw.get (Vector (BitVec 8) 16) u.bytes

def Slot.set_bytes (v : Vector (BitVec 8) 16) (u : Slot) : Slot :=
  ⟨Zig.Raw.set u.bytes v⟩

instance : Zig.Enc Slot where
  size := 16
  align := 8
  encode v := v.bytes.toArray
  decode bs := pure ⟨Zig.Raw.ofArray 16 bs⟩

structure Pool where
  slots : Zig.Slice
  cut : BitVec 64
  free_list : Option (Zig.Ptr)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Pool :=
  Zig.Enc.record 32 8 (fun (v : Pool) => (v.slots, v.cut, v.free_list)) (fun t => ({ slots := t.1, cut := t.2.1, free_list := t.2.2 } : Pool)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Slice)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (Option (Zig.Ptr))))))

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

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["OutOfMemory", "WriteFailed", "ConcurrencyUnavailable", "Canceled", "InputOutput", "SystemResources", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "WouldBlock", "AccessDenied", "LockViolation", "Unexpected", "EndOfStream", "DiskQuota", "FileTooBig", "NoSpaceLeft", "DeviceBusy", "PermissionDenied", "BrokenPipe", "NotOpenForWriting", "NoDevice", "FileBusy", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "Unseekable", "Unimplemented", "CorruptedData", "ReadFailed", "NotTerminalDevice", "NonResizable", "LockedMemoryLimitExceeded", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "Unsupported", "Overflow", "InvalidDebugInfo", "MissingDebugInfo", "UnsupportedDebugInfo", "StreamTooLong", "NoSymtab", "NoStrtab", "BadSymtab", "TruncatedElfFile", "InvalidCompressedSection", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfClass", "InvalidElfEndian", "MemoryMappingNotSupported", "CrcMismatch", "MappingAlreadyExists", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "InvalidCharacter", "UnsupportedAddrSize", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidOperand", "InvalidRegister", "UnsupportedRegister", "UnsupportedDwarfVersion", "UnsupportedAugmentation", "IncompatibleRegisterSize", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "WindowTooSmall", "Closed", "ParseFailed", "UnresolvedScope", "InvalidEnd", "Incomplete", "NonCanonical", "InvalidDnsPacket", "InvalidHostName", "SectionOversize", "ThreadQuotaExceeded", "SizeTooSmall", "InvalidSyscallParameters"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: slots.Pool.vtable
  (Zig.Enc.encode (({ alloc := (⟨some 1, 0⟩ : Zig.Ptr), resize := (⟨some 2, 0⟩ : Zig.Ptr), remap := (⟨some 3, 0⟩ : Zig.Ptr), free := (⟨some 4, 0⟩ : Zig.Ptr) } : mem_Allocator_VTable) : mem_Allocator_VTable), 8, .constGlobal),
  -- 1: slots.Pool.alloc
  (#[.undef], 1, .constGlobal),
  -- 2: slots.Pool.resize
  (#[.undef], 1, .constGlobal),
  -- 3: slots.Pool.remap
  (#[.undef], 1, .constGlobal),
  -- 4: slots.Pool.free
  (#[.undef], 1, .constGlobal),
  -- 5: slots.buffer
  (Array.replicate (Zig.Enc.size (Vector (Slot) 4)) .undef, 8, .global)]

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
  /-- `fn (*anyopaque, []u8, mem.Alignment, usize, usize) ?[*]u8` -/
  call1 : Zig.Ptr → (Zig.Ptr) → (Zig.Slice) → (mem_Alignment) → (BitVec 64) → (BitVec 64) → Zig.ConcM Tgt (Option (Zig.Ptr))
  /-- `fn (*anyopaque, []u8, mem.Alignment, usize) void` -/
  call2 : Zig.Ptr → (Zig.Ptr) → (Zig.Slice) → (mem_Alignment) → (BitVec 64) → Zig.ConcM Tgt (Unit)

/-- The closed program's environment: no function besides the program's. -/
@[reducible] def Ext.closed : Ext where
  call0 _ _ _ _ _ := throw .illegal
  call1 _ _ _ _ _ _ := throw .illegal
  call2 _ _ _ _ _ := throw .illegal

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

structure Pool_fitsLocals where
  deriving Inhabited

inductive Pool_fitsExit where
  | ret (v : Bool)
  | br4 (v : Bool)

def Pool_fits (p0 : BitVec 64) (p1 : mem_Alignment) : Zig.Result (Bool) := do
  let e ← ((do
    let i2 ← pure (p0)
    let i3 ← pure (Zig.le false i2 (16 : BitVec 64))
    match ← ((do
      if i3 then (do
        let i6 ← Zig.call (mem_Alignment_toByteUnits p1)
        let i7 ← pure (i6)
        let i8 ← pure (Zig.le false i7 (8 : BitVec 64))
        pure (.br4 i8))
      else (do
        pure (.br4 false))) : Zig.M Pool_fitsLocals Pool_fitsExit) with
    | .br4 v4 => (do
      pure (.ret v4))
    | e => pure e) : Zig.M Pool_fitsLocals Pool_fitsExit).run' (default : Pool_fitsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Pool_fits

structure Pool_allocLocals where
  deriving Inhabited

inductive Pool_allocExit where
  | ret (v : Option (Zig.Ptr))
  | br7
  | br13
  | br19
  | br32
  | br50

def Pool_alloc (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let i4 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i5 ← pure (i4 &&& (7 : BitVec 64))
    let i6 ← pure (i5 == (0 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site Pool_allocLocals 10 .panic))) : Zig.MM Pool_allocLocals Pool_allocExit) with
    | .br7 => (do
      let i12 ← Zig.callM (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      match ← ((do
        let i14 ← Zig.callR (Pool_fits p1 p2)
        let i15 ← pure (!i14)
        if i15 then (do
          pure (.ret none))
        else (do
          pure .br13)) : Zig.MM Pool_allocLocals Pool_allocExit) with
      | .br13 => (do
        match ← ((do
          let i20 ← Zig.callM (Zig.ptrProject i12 (·.add 24))
          let i21 ← Zig.load (Option (Zig.Ptr)) 8 i20
          let i22 ← Zig.callR (Zig.optPtrIsSome i21)
          if i22 then (do
            let i24 ← Zig.optPayload i21
            let i25 ← Zig.callM (Zig.ptrProject i12 (·.add 24))
            let i26 ← pure i24
            let i27 ← Zig.load (Option (Zig.Ptr)) 8 i26
            let _i28 ← Zig.store (α := Option (Zig.Ptr)) 8 i25 i27
            let i29 ← pure (some i24)
            pure (.ret i29))
          else (do
            pure .br19)) : Zig.MM Pool_allocLocals Pool_allocExit) with
        | .br19 => (do
          match ← ((do
            let i33 ← Zig.callM (Zig.ptrProject i12 (·.add 16))
            let i34 ← Zig.load (BitVec 64) 8 i33
            let i35 ← pure i12
            let i36 ← Zig.callM (Zig.ptrProject i35 (·.add 8))
            let i37 ← Zig.load (BitVec 64) 8 i36
            let i38 ← pure (i34)
            let i39 ← pure (i37)
            let i40 ← pure (i38 == i39)
            if i40 then (do
              pure (.ret none))
            else (do
              pure .br32)) : Zig.MM Pool_allocLocals Pool_allocExit) with
          | .br32 => (do
            let i44 ← pure i12
            let i45 ← Zig.callM (Zig.ptrProject i12 (·.add 16))
            let i46 ← Zig.load (BitVec 64) 8 i45
            let i47 ← Zig.load (Zig.Slice) 8 i44
            let i48 ← pure i47.len
            let i49 ← pure (Zig.lt false i46 i48)
            match ← ((do
              if i49 then (do
                pure .br50)
              else (do
                throw (.site Pool_allocLocals 53 .outOfBounds))) : Zig.MM Pool_allocLocals Pool_allocExit) with
            | .br50 => (do
              let i55 ← Zig.callM (Zig.checkIndex i47.len i46) >>= fun _ => Zig.callM (Zig.ptrProject i47.ptr (·.elem 16 i46))
              let i56 ← Zig.callM (Zig.ptrProject i12 (·.add 16))
              let i57 ← Zig.load (BitVec 64) 8 i56
              let i58 ← Zig.add false i57 (1 : BitVec 64)
              let _i59 ← Zig.store (α := BitVec 64) 8 i56 i58
              let i60 ← pure (some i55)
              pure (.ret i60))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM Pool_allocLocals Pool_allocExit).run' (default : Pool_allocLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Pool_alloc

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
          let i15 ← (if i13 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callMC (Pool_alloc i14 p1 mem_Alignment.«1» p2) else Zig.callC (Zig.extCall (Ext.call0 i13 i14 p1 mem_Alignment.«1» p2)))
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

structure Pool_ownsLocals where
  deriving Inhabited

inductive Pool_ownsExit where
  | ret (v : Bool)
  | br14 (v : Bool)

def Pool_owns (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i2 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p1)))
    let i3 ← pure p0
    let i4 ← pure i3
    let i5 ← Zig.load (Zig.Ptr) 8 i4
    let i6 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i5)))
    let i7 ← pure (Zig.subWrap i2 i6)
    let i8 ← Zig.callM (Zig.ptrProject p0 (·.add 16))
    let i9 ← Zig.load (BitVec 64) 8 i8
    let i10 ← Zig.mul false i9 (16 : BitVec 64)
    let i11 ← pure (i7)
    let i12 ← pure (i10)
    let i13 ← pure (Zig.lt false i11 i12)
    match ← ((do
      if i13 then (do
        let i16 ← Zig.rem false i7 (16 : BitVec 64)
        let i17 ← pure (i16)
        let i18 ← pure (i17 == (0 : BitVec 64))
        pure (.br14 i18))
      else (do
        pure (.br14 false))) : Zig.MM Pool_ownsLocals Pool_ownsExit) with
    | .br14 v14 => (do
      pure (.ret v14))
    | e => pure e) : Zig.MM Pool_ownsLocals Pool_ownsExit).run' (default : Pool_ownsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Pool_owns

structure Pool_freeLocals where
  local4 : Zig.Slice
  deriving Inhabited

inductive Pool_freeExit where
  | ret
  | br10
  | br27

def Pool_free (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i5 ← modify (fun s => { s with local4 := p1 })
    let i7 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i8 ← pure (i7 &&& (7 : BitVec 64))
    let i9 ← pure (i8 == (0 : BitVec 64))
    match ← ((do
      if i9 then (do
        pure .br10)
      else (do
        throw (.site Pool_freeLocals 13 .panic))) : Zig.MM Pool_freeLocals Pool_freeExit) with
    | .br10 => (do
      let i15 ← Zig.callM (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      let i16 ← pure (i15)
      let i18 ← pure (((← get).local4).ptr)
      let i19 ← pure (i18)
      let i20 ← Zig.callM (Pool_owns i16 i19)
      let _i21 ← Zig.callR (debug_assert i20)
      let i23 ← pure (((← get).local4).ptr)
      let i24 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i23)))
      let i25 ← pure (i24 &&& (7 : BitVec 64))
      let i26 ← pure (i25 == (0 : BitVec 64))
      match ← ((do
        if i26 then (do
          pure .br27)
        else (do
          throw (.site Pool_freeLocals 30 .panic))) : Zig.MM Pool_freeLocals Pool_freeExit) with
      | .br27 => (do
        let i32 ← Zig.callM (Zig.checkAlign 8 i23 >>= fun _ => pure i23)
        let i33 ← pure i32
        let i34 ← Zig.callM (Zig.ptrProject i15 (·.add 24))
        let i35 ← Zig.load (Option (Zig.Ptr)) 8 i34
        let _i36 ← Zig.store (α := Option (Zig.Ptr)) 8 i33 i35
        let i37 ← Zig.callM (Zig.ptrProject i15 (·.add 24))
        let i38 ← pure (some i32)
        let _i39 ← Zig.store (α := Option (Zig.Ptr)) 8 i37 i38
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.MM Pool_freeLocals Pool_freeExit).run' (default : Pool_freeLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Pool_free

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
        let _i20 ← (if i18 == (⟨some 4, 0⟩ : Zig.Ptr) then Zig.callMC (Pool_free i19 i3 i13 i14) else Zig.callC (Zig.extCall (Ext.call2 i18 i19 i3 i13 i14)))
        pure .br15) : Zig.CM Tgt mem_Allocator_free__anon_1e60e7ef40f5Locals mem_Allocator_free__anon_1e60e7ef40f5Exit) with
      | .br15 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_1e60e7ef40f5Locals mem_Allocator_free__anon_1e60e7ef40f5Exit).run' (default : mem_Allocator_free__anon_1e60e7ef40f5Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_1e60e7ef40f5

structure Pool_remapLocals where
  local5 : Zig.Slice
  deriving Inhabited

inductive Pool_remapExit where
  | ret (v : Option (Zig.Ptr))
  | br8 (v : Option (Zig.Ptr))

def Pool_remap (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) (p4 : BitVec 64) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let _i6 ← modify (fun s => { s with local5 := p1 })
    match ← ((do
      let i9 ← Zig.callR (Pool_fits p3 p2)
      if i9 then (do
        let i12 ← pure (((← get).local5).ptr)
        let i13 ← pure (some i12)
        pure (.br8 i13))
      else (do
        pure (.br8 none))) : Zig.MM Pool_remapLocals Pool_remapExit) with
    | .br8 v8 => (do
      pure (.ret v8))
    | e => pure e) : Zig.MM Pool_remapLocals Pool_remapExit).run' (default : Pool_remapLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Pool_remap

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
              let i50 ← (if i48 == (⟨some 3, 0⟩ : Zig.Ptr) then Zig.callMC (Pool_remap i49 i34 i44 v35 p3) else Zig.callC (Zig.extCall (Ext.call1 i48 i49 i34 i44 v35 p3)))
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
                let i69 ← (if i67 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callMC (Pool_alloc i68 v35 i63 p3) else Zig.callC (Zig.extCall (Ext.call0 i67 i68 v35 i63 p3)))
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
                      let _i125 ← (if i123 == (⟨some 4, 0⟩ : Zig.Ptr) then Zig.callMC (Pool_free i124 i34 i119 p3) else Zig.callC (Zig.extCall (Ext.call2 i123 i124 i34 i119 p3)))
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

structure budget_budget_clientLocals where
  deriving Inhabited

inductive budget_budget_clientExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br9 (v : Zig.Slice)
  | br22
  | br32
  | br41
  | br51

def budget_budget_client [Ext] (p0 : mem_Allocator) (p1 : BitVec 8) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_alloc__anon_a8254a5f2b74 p0 (4 : BitVec 64))
    match i2 with
    | .error _ => (do
      let i4 ← Zig.callRC (Zig.unwrapErr i2)
      let i5 ← pure ((.error i4) : Except Zig.ErrName (BitVec 32))
      pure (.ret i5))
    | .ok v3 => (do
      let _i7 ← pure v3.len
      let _i8 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 v3.ptr v3.len (some p1))
      match ← ((do
        let i10 ← Zig.callC (mem_Allocator_realloc__anon_af0c43114565 p0 v3 (8 : BitVec 64))
        let i11 ← pure (Zig.isNonErr i10)
        if i11 then (do
          let i13 ← Zig.callRC (Zig.unwrapPayload i10)
          pure (.br9 i13))
        else (do
          let _i15 ← Zig.callRC (Zig.unwrapErr i10)
          let i16 ← Zig.callRC (Zig.unwrapErr i10)
          let _i17 ← Zig.callC (mem_Allocator_free__anon_1e60e7ef40f5 p0 v3)
          let i18 ← pure ((.error i16) : Except Zig.ErrName (BitVec 32))
          pure (.ret i18))) : Zig.CM Tgt budget_budget_clientLocals budget_budget_clientExit) with
      | .br9 v9 => (do
        let i20 ← pure v9.len
        let i21 ← pure (Zig.lt false (7 : BitVec 64) i20)
        match ← ((do
          if i21 then (do
            pure .br22)
          else (do
            throw (.site budget_budget_clientLocals 25 .outOfBounds))) : Zig.CM Tgt budget_budget_clientLocals budget_budget_clientExit) with
        | .br22 => (do
          let i27 ← Zig.callMC (Zig.checkIndex v9.len (7 : BitVec 64)) >>= fun _ => Zig.callMC (Zig.ptrProject v9.ptr (·.elem 1 (7 : BitVec 64)))
          let i28 ← pure (Zig.addWrap p1 (1 : BitVec 8))
          let _i29 ← Zig.store (α := BitVec 8) 1 i27 i28
          let i30 ← pure v9.len
          let i31 ← pure (Zig.lt false (0 : BitVec 64) i30)
          match ← ((do
            if i31 then (do
              pure .br32)
            else (do
              throw (.site budget_budget_clientLocals 35 .outOfBounds))) : Zig.CM Tgt budget_budget_clientLocals budget_budget_clientExit) with
          | .br32 => (do
            let i37 ← Zig.callMC (Zig.checkIndex v9.len (0 : BitVec 64) >>= fun _ => Zig.load (BitVec 8) 1 (v9.ptr.elem 1 (0 : BitVec 64)))
            let i38 ← Zig.intCast false false 32 i37 (safe := false)
            let i39 ← pure v9.len
            let i40 ← pure (Zig.lt false (3 : BitVec 64) i39)
            match ← ((do
              if i40 then (do
                pure .br41)
              else (do
                throw (.site budget_budget_clientLocals 44 .outOfBounds))) : Zig.CM Tgt budget_budget_clientLocals budget_budget_clientExit) with
            | .br41 => (do
              let i46 ← Zig.callMC (Zig.checkIndex v9.len (3 : BitVec 64) >>= fun _ => Zig.load (BitVec 8) 1 (v9.ptr.elem 1 (3 : BitVec 64)))
              let i47 ← Zig.intCast false false 32 i46 (safe := false)
              let i48 ← Zig.add false i38 i47
              let i49 ← pure v9.len
              let i50 ← pure (Zig.lt false (7 : BitVec 64) i49)
              match ← ((do
                if i50 then (do
                  pure .br51)
                else (do
                  throw (.site budget_budget_clientLocals 54 .outOfBounds))) : Zig.CM Tgt budget_budget_clientLocals budget_budget_clientExit) with
              | .br51 => (do
                let i56 ← Zig.callMC (Zig.checkIndex v9.len (7 : BitVec 64) >>= fun _ => Zig.load (BitVec 8) 1 (v9.ptr.elem 1 (7 : BitVec 64)))
                let i57 ← Zig.intCast false false 32 i56 (safe := false)
                let i58 ← Zig.add false i48 i57
                let _i59 ← Zig.callC (mem_Allocator_free__anon_1e60e7ef40f5 p0 v9)
                let i60 ← pure ((.ok i58) : Except Zig.ErrName (BitVec 32))
                pure (.ret i60))
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt budget_budget_clientLocals budget_budget_clientExit).run' (default : budget_budget_clientLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] budget_budget_client

structure Pool_allocatorLocals where
  local1 : mem_Allocator
  deriving Inhabited

inductive Pool_allocatorExit where
  | ret (v : mem_Allocator)

def Pool_allocator (p0 : Zig.Ptr) : Zig.MemM (mem_Allocator) := do
  let e ← ((do
    let i3 ← pure (p0)
    let _i4 ← modify (fun s => { s with local1 := { s.local1 with ptr := i3 } })
    let _i6 ← modify (fun s => { s with local1 := { s.local1 with vtable := (⟨some 0, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM Pool_allocatorLocals Pool_allocatorExit).run' (default : Pool_allocatorLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Pool_allocator

structure Pool_initLocals where
  local1 : Pool
  deriving Inhabited

inductive Pool_initExit where
  | ret (v : Pool)

def Pool_init (p0 : Zig.Slice) : Zig.MemM (Pool) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local1 := { s.local1 with slots := p0 } })
    let _i5 ← modify (fun s => { s with local1 := { s.local1 with cut := (0 : BitVec 64) } })
    let _i7 ← modify (fun s => { s with local1 := { s.local1 with free_list := none } })
    pure (.ret (← get).local1)) : Zig.MM Pool_initLocals Pool_initExit).run' (default : Pool_initLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Pool_init

structure Pool_resizeLocals where
  deriving Inhabited

inductive Pool_resizeExit where
  | ret (v : Bool)

def Pool_resize (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) (p4 : BitVec 64) : Zig.MemM (Bool) := do
  let e ← ((do
    let i5 ← Zig.callR (Pool_fits p3 p2)
    pure (.ret i5)) : Zig.MM Pool_resizeLocals Pool_resizeExit).run' (default : Pool_resizeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Pool_resize

structure slots_clientLocals where
  pool : Zig.Ptr
  deriving Inhabited

inductive slots_clientExit where
  | ret (v : BitVec 32)
  | br9
  | br17 (v : BitVec 32)

def slots_client [Ext] (p0 : BitVec 8) (p1 : BitVec 64) : Zig.ConcM Tgt (BitVec 32) := do
  let s2 ← Zig.allocStack 32 8
  let e ← ((do
    let i2 ← pure (← get).pool
    let i3 ← pure (p1)
    let i4 ← pure (Zig.min false (4 : BitVec 64) i3)
    let i5 ← Zig.intCast false false 3 i4 (safe := false)
    let i6 ← Zig.intCast false false 64 i5 (safe := false)
    let i7 ← Zig.sub false i6 (0 : BitVec 64) (safe := false)
    let i8 ← pure (Zig.le false i6 (4 : BitVec 64))
    match ← ((do
      if i8 then (do
        pure .br9)
      else (do
        throw (.site slots_clientLocals 12 .outOfBounds))) : Zig.CM Tgt slots_clientLocals slots_clientExit) with
    | .br9 => (do
      let i14 ← pure (⟨(⟨some 5, 0⟩ : Zig.Ptr), i7⟩ : Zig.Slice)
      let i15 ← Zig.callMC (Pool_init i14)
      let _i16 ← Zig.store (α := Pool) 8 i2 i15
      match ← ((do
        let i18 ← Zig.callMC (Pool_allocator i2)
        let i19 ← Zig.callC (budget_budget_client i18 p0)
        let i20 ← pure (Zig.isNonErr i19)
        if i20 then (do
          let i22 ← Zig.callRC (Zig.unwrapPayload i19)
          pure (.br17 i22))
        else (do
          let _i24 ← Zig.callRC (Zig.unwrapErr i19)
          pure (.br17 (1000 : BitVec 32)))) : Zig.CM Tgt slots_clientLocals slots_clientExit) with
      | .br17 v17 => (do
        pure (.ret v17))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt slots_clientLocals slots_clientExit).run' { (default : slots_clientLocals) with pool := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] slots_client

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch [Ext] : Tgt → Zig.ConcM Tgt Unit :=
  fun t => nomatch t

attribute [zig_run] dispatch

end AllocSlots.Gen