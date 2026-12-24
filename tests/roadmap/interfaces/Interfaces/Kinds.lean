-- air2lean-profile: {"allocator_model":"translated","correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
-- air2lean-interfaces: {"ext":[{"field":"call0","type":"fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8"},{"field":"call1","type":"fn (*anyopaque, []u8, mem.Alignment, usize, usize) ?[*]u8"},{"field":"call2","type":"fn (*anyopaque, []u8, mem.Alignment, usize) void"}],"interfaces":[{"contract":"Zig.CAllocSpec","interface":"std.mem.Allocator","premise":"EXT-05","struct":"mem.Allocator.VTable"}]}
import ZigLean


namespace Interfaces.Kinds

/-- How this translation stores a `bool`. -/
abbrev boolEnc : Zig.Enc Bool := inferInstance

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

inductive E where
  | a
  | b
  | «end»
  deriving Repr, Inhabited, DecidableEq

def E.toBits : E → BitVec 8
  | .a => (0 : BitVec 8)
  | .b => (1 : BitVec 8)
  | .«end» => (2 : BitVec 8)

def E.tags : Zig.TagTree E :=
  (.node (.node .nil 0 .a .nil) 1 .b (.node .nil 2 .«end» .nil))

def E.ofInt? (v : Int) : Option E := Zig.TagTree.find? E.tags v

def E.isNamed (_ : E) : Bool := true

instance : Zig.Packed E 8 where
  toBits := E.toBits
  ofBits b := (E.ofInt? (Zig.val false b)).getD default
  valid b := (E.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc E where
  size := 1
  align := 1
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 8 ← Zig.Enc.decode bs
    match E.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["OutOfMemory", "Overflow", "WriteFailed", "ConcurrencyUnavailable", "Canceled", "InputOutput", "SystemResources", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "WouldBlock", "AccessDenied", "LockViolation", "Unexpected", "EndOfStream", "DiskQuota", "FileTooBig", "NoSpaceLeft", "DeviceBusy", "PermissionDenied", "BrokenPipe", "NotOpenForWriting", "NoDevice", "FileBusy", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "Unseekable", "Unimplemented", "CorruptedData", "ReadFailed", "NotTerminalDevice", "NonResizable", "LockedMemoryLimitExceeded", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "Unsupported", "InvalidDebugInfo", "MissingDebugInfo", "UnsupportedDebugInfo", "StreamTooLong", "NoSymtab", "NoStrtab", "BadSymtab", "TruncatedElfFile", "InvalidCompressedSection", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfClass", "InvalidElfEndian", "MemoryMappingNotSupported", "CrcMismatch", "MappingAlreadyExists", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "InvalidCharacter", "UnsupportedAddrSize", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidOperand", "InvalidRegister", "UnsupportedRegister", "UnsupportedDwarfVersion", "UnsupportedAugmentation", "IncompatibleRegisterSize", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "WindowTooSmall", "Closed", "ParseFailed", "UnresolvedScope", "InvalidEnd", "Incomplete", "NonCanonical", "InvalidDnsPacket", "InvalidHostName", "SectionOversize", "ThreadQuotaExceeded", "SizeTooSmall", "InvalidVersion", "BufferTooSmall", "InvalidSyscallParameters"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. The words of `@returnAddress()` and of `undefined` pointers are `arbitrary` (`Mem.arbitrary`). -/
def mem0 (σ : Zig.Placement) (arbitrary : Array (BitVec 64) := #[]) : Zig.Mem := { Zig.Mem.ofGlobals σ globals0 with arbitrary }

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

structure mem_Allocator_allocBytesAligned__anon_caf344927ceaLocals where
  deriving Inhabited

inductive mem_Allocator_allocBytesAligned__anon_caf344927ceaExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3
  | br10 (v : Option (Zig.Ptr))
  | br9 (v : Zig.Ptr)
  | br30

def mem_Allocator_allocBytesAligned__anon_caf344927cea [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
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
          let i15 ← (Zig.callC (Zig.extCall (Ext.call0 i13 i14 p1 mem_Alignment.«8» p2)))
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

structure mem_Allocator_allocWithSizeAndAlignment__anon_9971196370c5Locals where
  deriving Inhabited

inductive mem_Allocator_allocWithSizeAndAlignment__anon_9971196370c5Exit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3 (v : BitVec 64)

def mem_Allocator_allocWithSizeAndAlignment__anon_9971196370c5 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      let i4 ← Zig.callRC (math_mul__anon_44faaf286c79 (8 : BitVec 64) p1)
      let i5 ← pure (Zig.isNonErr i4)
      if i5 then (do
        let i7 ← Zig.callRC (Zig.unwrapPayload i4)
        pure (.br3 i7))
      else (do
        let _i9 ← Zig.callRC (Zig.unwrapErr i4)
        pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Ptr))))) : Zig.CM Tgt mem_Allocator_allocWithSizeAndAlignment__anon_9971196370c5Locals mem_Allocator_allocWithSizeAndAlignment__anon_9971196370c5Exit) with
    | .br3 v3 => (do
      let i11 ← Zig.callC (mem_Allocator_allocBytesAligned__anon_caf344927cea p0 v3 p2)
      pure (.ret i11))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithSizeAndAlignment__anon_9971196370c5Locals mem_Allocator_allocWithSizeAndAlignment__anon_9971196370c5Exit).run' (default : mem_Allocator_allocWithSizeAndAlignment__anon_9971196370c5Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithSizeAndAlignment__anon_9971196370c5

structure mem_absorbSentinel__anon_6a06058c226aLocals where
  deriving Inhabited

inductive mem_absorbSentinel__anon_6a06058c226aExit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_6a06058c226a (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    pure (.ret p0)) : Zig.MM mem_absorbSentinel__anon_6a06058c226aLocals mem_absorbSentinel__anon_6a06058c226aExit).run' (default : mem_absorbSentinel__anon_6a06058c226aLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_6a06058c226a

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

structure mem_Allocator_free__anon_f3a890f4b1d1Locals where
  deriving Inhabited

inductive mem_Allocator_free__anon_f3a890f4b1d1Exit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_f3a890f4b1d1 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_6a06058c226a p1)
    let i3 ← pure i2.ptr
    let i4 ← pure i2.len
    let i5 ← Zig.mul false i4 (8 : BitVec 64) (safe := false)
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, i5⟩ : Zig.Slice)
    match ← ((do
      let i9 ← pure i7.len
      let i10 ← pure (i9)
      let i11 ← pure (i10 == (0 : BitVec 64))
      if i11 then (do
        pure .ret)
      else (do
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_f3a890f4b1d1Locals mem_Allocator_free__anon_f3a890f4b1d1Exit) with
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
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_f3a890f4b1d1Locals mem_Allocator_free__anon_f3a890f4b1d1Exit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_f3a890f4b1d1Locals mem_Allocator_free__anon_f3a890f4b1d1Exit).run' (default : mem_Allocator_free__anon_f3a890f4b1d1Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_f3a890f4b1d1

structure mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals where
  local21 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br9 (v : Except Zig.ErrName (Zig.Slice))
  | br4
  | br27
  | br40 (v : BitVec 64)
  | br50 (v : Option (Zig.Ptr))
  | br70
  | br77
  | br48
  | br90 (v : Option (Zig.Ptr))
  | br88 (v : Zig.Ptr)
  | br116
  | br125
  | br137
  | br146
  | br163
  | br170

def mem_Allocator_reallocAdvanced__anon_8367c9b39ce8 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) (p3 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s21 ← Zig.allocStack 24 8
  let e ← ((do
    match ← ((do
      let i5 ← pure p1.len
      let i6 ← pure (i5)
      let i7 ← pure (i6 == (0 : BitVec 64))
      if i7 then (do
        match ← ((do
          let i10 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_9971196370c5 p0 p2 p3)
          match i10 with
          | .error _ => (do
            let i12 ← Zig.callRC (Zig.unwrapErr i10)
            let i13 ← pure ((.error i12) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i13))
          | .ok v11 => (do
            let i15 ← pure (v11)
            let i16 ← pure i15
            let i17 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
            let i18 ← pure (⟨i16, i17⟩ : Zig.Slice)
            let i19 ← pure ((.ok i18) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i19))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Exit) with
        | .br9 v9 => (do
          let i21 ← pure (← get).local21
          let _i22 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i21 v9)
          let i23 ← pure (i21)
          let i24 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i23)
          pure (.ret i24))
        | e => pure e)
      else (do
        pure .br4)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Exit) with
    | .br4 => (do
      match ← ((do
        let i28 ← pure (p2)
        let i29 ← pure (i28 == (0 : BitVec 64))
        if i29 then (do
          let _i31 ← Zig.callC (mem_Allocator_free__anon_f3a890f4b1d1 p0 p1)
          pure (.ret (.ok (⟨(⟨none, 18446744073709551608⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice) : Except Zig.ErrName (Zig.Slice))))
        else (do
          pure .br27)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Exit) with
      | .br27 => (do
        let i34 ← Zig.callMC (mem_absorbSentinel__anon_6a06058c226a p1)
        let i35 ← pure i34.ptr
        let i36 ← pure i34.len
        let i37 ← Zig.mul false i36 (8 : BitVec 64) (safe := false)
        let i38 ← pure (i35)
        let i39 ← pure (⟨i38, i37⟩ : Zig.Slice)
        match ← ((do
          let i41 ← Zig.callRC (math_mul__anon_44faaf286c79 (8 : BitVec 64) p2)
          let i42 ← pure (Zig.isNonErr i41)
          if i42 then (do
            let i44 ← Zig.callRC (Zig.unwrapPayload i41)
            pure (.br40 i44))
          else (do
            let _i46 ← Zig.callRC (Zig.unwrapErr i41)
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice))))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Exit) with
        | .br40 v40 => (do
          match ← ((do
            let i49 ← Zig.callRC (mem_Alignment_fromByteUnits (8 : BitVec 64))
            match ← ((do
              let i51 ← pure ((p0).vtable)
              let i52 ← Zig.callMC (Zig.ptrProject i51 (·.add 16))
              let i53 ← Zig.load (Zig.Ptr) 8 i52
              let i54 ← pure ((p0).ptr)
              let i55 ← (Zig.callC (Zig.extCall (Ext.call1 i53 i54 i39 i49 v40 p3)))
              pure (.br50 i55)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Exit) with
            | .br50 v50 => (do
              let i57 ← Zig.callRC (Zig.optPtrIsSome v50)
              if i57 then (do
                let i59 ← Zig.optPayload v50
                let i60 ← pure i59
                let i61 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                let i62 ← pure (⟨i60, i61⟩ : Zig.Slice)
                let i63 ← pure i62.ptr
                let i64 ← pure i62.len
                let i65 ← pure (i64 == (0 : BitVec 64))
                let i66 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i63)))
                let i67 ← pure (i66 &&& (7 : BitVec 64))
                let i68 ← pure (i67 == (0 : BitVec 64))
                let i69 ← pure (i65 || i68)
                match ← ((do
                  if i69 then (do
                    pure .br70)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals 73 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Exit) with
                | .br70 => (do
                  let i75 ← Zig.rem false i64 (8 : BitVec 64)
                  let i76 ← pure (i75 == (0 : BitVec 64))
                  match ← ((do
                    if i76 then (do
                      pure .br77)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals 80 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Exit) with
                  | .br77 => (do
                    let i82 ← Zig.divExact false i64 (8 : BitVec 64)
                    let i83 ← Zig.callMC (Zig.checkAlign 8 i63 >>= fun _ => pure i63)
                    let i84 ← pure (⟨i83, i82⟩ : Zig.Slice)
                    let i85 ← pure ((.ok i84) : Except Zig.ErrName (Zig.Slice))
                    pure (.ret i85))
                  | e => pure e)
                | e => pure e)
              else (do
                pure .br48))
            | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Exit) with
          | .br48 => (do
            match ← ((do
              let i89 ← Zig.callRC (mem_Alignment_fromByteUnits (8 : BitVec 64))
              match ← ((do
                let i91 ← pure ((p0).vtable)
                let i92 ← pure i91
                let i93 ← Zig.load (Zig.Ptr) 8 i92
                let i94 ← pure ((p0).ptr)
                let i95 ← (Zig.callC (Zig.extCall (Ext.call0 i93 i94 v40 i89 p3)))
                pure (.br90 i95)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Exit) with
              | .br90 v90 => (do
                let i97 ← Zig.callRC (Zig.optPtrIsSome v90)
                if i97 then (do
                  let i99 ← Zig.optPayload v90
                  pure (.br88 i99))
                else (do
                  pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice)))))
              | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Exit) with
            | .br88 v88 => (do
              let i102 ← pure i39.len
              let i103 ← pure (v40)
              let i104 ← pure (i102)
              let i105 ← pure (Zig.min false i103 i104)
              let i106 ← pure v88
              let i107 ← pure (i105)
              let i108 ← Zig.sub false i107 (0 : BitVec 64) (safe := false)
              let i109 ← pure (⟨i106, i108⟩ : Zig.Slice)
              let i110 ← pure i39.ptr
              let i111 ← pure i110
              let i112 ← pure (i105)
              let i113 ← Zig.sub false i112 (0 : BitVec 64) (safe := false)
              let i114 ← pure i39.len
              let i115 ← pure (Zig.le false i112 i114)
              match ← ((do
                if i115 then (do
                  pure .br116)
                else (do
                  throw (.site mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals 119 .outOfBounds))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Exit) with
              | .br116 => (do
                let i121 ← Zig.callMC (Zig.checkSliceEnd i39.len (0 : BitVec 64) i113 0 >>= fun _ => pure (⟨i111, i113⟩ : Zig.Slice))
                let i122 ← pure i109.len
                let i123 ← pure i121.len
                let i124 ← pure (i122 == i123)
                match ← ((do
                  if i124 then (do
                    pure .br125)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals 128 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Exit) with
                | .br125 => (do
                  let i130 ← pure i121.ptr
                  let i131 ← pure i109.ptr
                  let i132 ← Zig.callMC (Zig.ptrProject i130 (·.elem 1 i122))
                  let i133 ← Zig.callMC (Zig.ptrProject i131 (·.elem 1 i122))
                  let i134 ← Zig.callMC (Zig.ptrLe i132 i131)
                  let i135 ← Zig.callMC (Zig.ptrLe i133 i130)
                  let i136 ← pure (i134 || i135)
                  match ← ((do
                    if i136 then (do
                      pure .br137)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals 140 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Exit) with
                  | .br137 => (do
                    let _i142 ← Zig.callMC (Zig.memcpy 1 1 1 i109.ptr i130 i109.len i121.len)
                    let _i143 ← pure i39.len
                    let _i144 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i39.ptr i39.len none)
                    let i145 ← Zig.callRC (mem_Alignment_fromByteUnits (8 : BitVec 64))
                    match ← ((do
                      let i147 ← pure ((p0).vtable)
                      let i148 ← Zig.callMC (Zig.ptrProject i147 (·.add 24))
                      let i149 ← Zig.load (Zig.Ptr) 8 i148
                      let i150 ← pure ((p0).ptr)
                      let _i151 ← (Zig.callC (Zig.extCall (Ext.call2 i149 i150 i39 i145 p3)))
                      pure .br146) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Exit) with
                    | .br146 => (do
                      let i153 ← pure v88
                      let i154 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                      let i155 ← pure (⟨i153, i154⟩ : Zig.Slice)
                      let i156 ← pure i155.ptr
                      let i157 ← pure i155.len
                      let i158 ← pure (i157 == (0 : BitVec 64))
                      let i159 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i156)))
                      let i160 ← pure (i159 &&& (7 : BitVec 64))
                      let i161 ← pure (i160 == (0 : BitVec 64))
                      let i162 ← pure (i158 || i161)
                      match ← ((do
                        if i162 then (do
                          pure .br163)
                        else (do
                          throw (.site mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals 166 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Exit) with
                      | .br163 => (do
                        let i168 ← Zig.rem false i157 (8 : BitVec 64)
                        let i169 ← pure (i168 == (0 : BitVec 64))
                        match ← ((do
                          if i169 then (do
                            pure .br170)
                          else (do
                            throw (.site mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals 173 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Exit) with
                        | .br170 => (do
                          let i175 ← Zig.divExact false i157 (8 : BitVec 64)
                          let i176 ← Zig.callMC (Zig.checkAlign 8 i156 >>= fun _ => pure i156)
                          let i177 ← pure (⟨i176, i175⟩ : Zig.Slice)
                          let i178 ← pure ((.ok i177) : Except Zig.ErrName (Zig.Slice))
                          pure (.ret i178))
                        | e => pure e)
                      | e => pure e)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Exit).run' { (default : mem_Allocator_reallocAdvanced__anon_8367c9b39ce8Locals) with local21 := s21 }
  Zig.free s21
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_reallocAdvanced__anon_8367c9b39ce8

structure mem_Allocator_realloc__anon_a4f13023a362Locals where
  deriving Inhabited

inductive mem_Allocator_realloc__anon_a4f13023a362Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_realloc__anon_a4f13023a362 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.callMC Zig.returnAddress
    let i4 ← Zig.callC (mem_Allocator_reallocAdvanced__anon_8367c9b39ce8 p0 p1 p2 i3)
    pure (.ret i4)) : Zig.CM Tgt mem_Allocator_realloc__anon_a4f13023a362Locals mem_Allocator_realloc__anon_a4f13023a362Exit).run' (default : mem_Allocator_realloc__anon_a4f13023a362Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_realloc__anon_a4f13023a362

structure Buf___u8_8_null_appendLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf___u8_8_null_appendExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br27
  | br39
  | br55
  | br63

def Buf___u8_8_null_append [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : Option (Zig.Ptr)) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i15 ← pure (((← get).local3).len)
    let i16 ← Zig.add false i15 (2 : BitVec 64)
    let i17 ← Zig.callC (mem_Allocator_realloc__anon_a4f13023a362 p0 i13 i16)
    match i17 with
    | .error _ => (do
      let i19 ← Zig.callRC (Zig.unwrapErr i17)
      let i20 ← pure (i19)
      let i21 ← pure ((.error i20) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i21))
    | .ok v18 => (do
      let i24 ← pure (((← get).local3).len)
      let i25 ← pure v18.len
      let i26 ← pure (Zig.lt false i24 i25)
      match ← ((do
        if i26 then (do
          pure .br27)
        else (do
          throw (.site Buf___u8_8_null_appendLocals 30 .outOfBounds))) : Zig.CM Tgt Buf___u8_8_null_appendLocals Buf___u8_8_null_appendExit) with
      | .br27 => (do
        let i32 ← Zig.callMC (Zig.checkIndex v18.len i24) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 8 i24))
        let _i33 ← Zig.store (α := Option (Zig.Ptr)) 8 i32 p2
        let i35 ← pure (((← get).local3).len)
        let i36 ← Zig.add false i35 (1 : BitVec 64)
        let i37 ← pure v18.len
        let i38 ← pure (Zig.lt false i36 i37)
        match ← ((do
          if i38 then (do
            pure .br39)
          else (do
            throw (.site Buf___u8_8_null_appendLocals 42 .outOfBounds))) : Zig.CM Tgt Buf___u8_8_null_appendLocals Buf___u8_8_null_appendExit) with
        | .br39 => (do
          let i44 ← Zig.callMC (Zig.checkIndex v18.len i36) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 8 i36))
          let _i45 ← Zig.store (α := Option (Zig.Ptr)) 8 i44 none
          let i47 ← pure (((← get).local3).len)
          let i48 ← Zig.add false i47 (1 : BitVec 64)
          let i49 ← pure v18.ptr
          let i50 ← pure i49
          let i51 ← Zig.sub false i48 (0 : BitVec 64) (safe := false)
          let i52 ← pure v18.len
          let i53 ← Zig.add false i48 (1 : BitVec 64)
          let i54 ← pure (Zig.le false i53 i52)
          match ← ((do
            if i54 then (do
              pure .br55)
            else (do
              throw (.site Buf___u8_8_null_appendLocals 58 .outOfBounds))) : Zig.CM Tgt Buf___u8_8_null_appendLocals Buf___u8_8_null_appendExit) with
          | .br55 => (do
            let i60 ← Zig.callMC (Zig.checkSliceEnd v18.len (0 : BitVec 64) i51 1 >>= fun _ => pure (⟨i50, i51⟩ : Zig.Slice))
            let i61 ← Zig.callMC (Zig.checkSentinelIndex i60.len i51 >>= fun _ => Zig.load (Option (Zig.Ptr)) 8 (i60.ptr.elem 8 i51))
            let i62 ← Zig.callMC (Zig.optPtrEqAddr none i61)
            match ← ((do
              if i62 then (do
                pure .br63)
              else (do
                throw (.site Buf___u8_8_null_appendLocals 66 .panic))) : Zig.CM Tgt Buf___u8_8_null_appendLocals Buf___u8_8_null_appendExit) with
            | .br63 => (do
              let i68 ← pure ((.ok i60) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i68))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf___u8_8_null_appendLocals Buf___u8_8_null_appendExit).run' (default : Buf___u8_8_null_appendLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf___u8_8_null_append

structure mem_Allocator_allocWithOptionsRetAddr__anon_c43d30dd137eLocals where
  deriving Inhabited

inductive mem_Allocator_allocWithOptionsRetAddr__anon_c43d30dd137eExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br4 (v : Except Zig.ErrName (Zig.Slice))
  | br22
  | br35
  | br43

def mem_Allocator_allocWithOptionsRetAddr__anon_c43d30dd137e [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.add false p1 (1 : BitVec 64)
    match ← ((do
      let i5 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_9971196370c5 p0 i3 p2)
      match i5 with
      | .error _ => (do
        let i7 ← Zig.callRC (Zig.unwrapErr i5)
        let i8 ← pure ((.error i7) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i8))
      | .ok v6 => (do
        let i10 ← pure (v6)
        let i11 ← pure i10
        let i12 ← Zig.sub false i3 (0 : BitVec 64) (safe := false)
        let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
        let i14 ← pure ((.ok i13) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i14))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_c43d30dd137eLocals mem_Allocator_allocWithOptionsRetAddr__anon_c43d30dd137eExit) with
    | .br4 v4 => (do
      match v4 with
      | .error _ => (do
        let i17 ← Zig.callRC (Zig.unwrapErr v4)
        let i18 ← pure ((.error i17) : Except Zig.ErrName (Zig.Slice))
        pure (.ret i18))
      | .ok v16 => (do
        let i20 ← pure v16.len
        let i21 ← pure (Zig.lt false p1 i20)
        match ← ((do
          if i21 then (do
            pure .br22)
          else (do
            throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_c43d30dd137eLocals 25 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_c43d30dd137eLocals mem_Allocator_allocWithOptionsRetAddr__anon_c43d30dd137eExit) with
        | .br22 => (do
          let i27 ← Zig.callMC (Zig.checkIndex v16.len p1) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 8 p1))
          let _i28 ← Zig.store (α := Option (Zig.Ptr)) 8 i27 none
          let i29 ← pure v16.ptr
          let i30 ← pure i29
          let i31 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
          let i32 ← pure v16.len
          let i33 ← Zig.add false p1 (1 : BitVec 64)
          let i34 ← pure (Zig.le false i33 i32)
          match ← ((do
            if i34 then (do
              pure .br35)
            else (do
              throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_c43d30dd137eLocals 38 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_c43d30dd137eLocals mem_Allocator_allocWithOptionsRetAddr__anon_c43d30dd137eExit) with
          | .br35 => (do
            let i40 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i31 1 >>= fun _ => pure (⟨i30, i31⟩ : Zig.Slice))
            let i41 ← Zig.callMC (Zig.checkSentinelIndex i40.len i31 >>= fun _ => Zig.load (Option (Zig.Ptr)) 8 (i40.ptr.elem 8 i31))
            let i42 ← Zig.callMC (Zig.optPtrEqAddr none i41)
            match ← ((do
              if i42 then (do
                pure .br43)
              else (do
                throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_c43d30dd137eLocals 46 .panic))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_c43d30dd137eLocals mem_Allocator_allocWithOptionsRetAddr__anon_c43d30dd137eExit) with
            | .br43 => (do
              let i48 ← pure ((.ok i40) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i48))
            | e => pure e)
          | e => pure e)
        | e => pure e))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_c43d30dd137eLocals mem_Allocator_allocWithOptionsRetAddr__anon_c43d30dd137eExit).run' (default : mem_Allocator_allocWithOptionsRetAddr__anon_c43d30dd137eLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithOptionsRetAddr__anon_c43d30dd137e

structure mem_Allocator_allocSentinel__anon_131423843e79Locals where
  local4 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_allocSentinel__anon_131423843e79Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_allocSentinel__anon_131423843e79 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s4 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    let i3 ← Zig.callC (mem_Allocator_allocWithOptionsRetAddr__anon_c43d30dd137e p0 p1 i2)
    let i4 ← pure (← get).local4
    let _i5 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i4 i3)
    let i6 ← pure (i4)
    let i7 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i6)
    pure (.ret i7)) : Zig.CM Tgt mem_Allocator_allocSentinel__anon_131423843e79Locals mem_Allocator_allocSentinel__anon_131423843e79Exit).run' { (default : mem_Allocator_allocSentinel__anon_131423843e79Locals) with local4 := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_allocSentinel__anon_131423843e79

structure Buf___u8_8_null_makeLocals where
  deriving Inhabited

inductive Buf___u8_8_null_makeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def Buf___u8_8_null_make [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_allocSentinel__anon_131423843e79 p0 p1)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt Buf___u8_8_null_makeLocals Buf___u8_8_null_makeExit).run' (default : Buf___u8_8_null_makeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Buf___u8_8_null_make

structure mem_absorbSentinel__anon_e98252750482Locals where
  local1 : Zig.Slice
  deriving Inhabited

inductive mem_absorbSentinel__anon_e98252750482Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_e98252750482 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i6 ← pure (((← get).local1).len)
    let i7 ← Zig.add false i6 (1 : BitVec 64)
    let i8 ← pure (((← get).local1).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM mem_absorbSentinel__anon_e98252750482Locals mem_absorbSentinel__anon_e98252750482Exit).run' (default : mem_absorbSentinel__anon_e98252750482Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_e98252750482

structure mem_Allocator_free__anon_79b5404fb5ecLocals where
  deriving Inhabited

inductive mem_Allocator_free__anon_79b5404fb5ecExit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_79b5404fb5ec [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_e98252750482 p1)
    let i3 ← pure i2.ptr
    let i4 ← pure i2.len
    let i5 ← Zig.mul false i4 (8 : BitVec 64) (safe := false)
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, i5⟩ : Zig.Slice)
    match ← ((do
      let i9 ← pure i7.len
      let i10 ← pure (i9)
      let i11 ← pure (i10 == (0 : BitVec 64))
      if i11 then (do
        pure .ret)
      else (do
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_79b5404fb5ecLocals mem_Allocator_free__anon_79b5404fb5ecExit) with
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
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_79b5404fb5ecLocals mem_Allocator_free__anon_79b5404fb5ecExit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_79b5404fb5ecLocals mem_Allocator_free__anon_79b5404fb5ecExit).run' (default : mem_Allocator_free__anon_79b5404fb5ecLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_79b5404fb5ec

structure Buf___u8_8_null_releaseLocals where
  deriving Inhabited

inductive Buf___u8_8_null_releaseExit where
  | ret

def Buf___u8_8_null_release [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← Zig.callC (mem_Allocator_free__anon_79b5404fb5ec p0 p1)
    pure .ret) : Zig.CM Tgt Buf___u8_8_null_releaseLocals Buf___u8_8_null_releaseExit).run' (default : Buf___u8_8_null_releaseLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Buf___u8_8_null_release

structure Buf___u8_8_null_resizeLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf___u8_8_null_resizeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br23
  | br36
  | br44

def Buf___u8_8_null_resize [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i14 ← Zig.add false p2 (1 : BitVec 64)
    let i15 ← Zig.callC (mem_Allocator_realloc__anon_a4f13023a362 p0 i13 i14)
    match i15 with
    | .error _ => (do
      let i17 ← Zig.callRC (Zig.unwrapErr i15)
      let i18 ← pure (i17)
      let i19 ← pure ((.error i18) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i19))
    | .ok v16 => (do
      let i21 ← pure v16.len
      let i22 ← pure (Zig.lt false p2 i21)
      match ← ((do
        if i22 then (do
          pure .br23)
        else (do
          throw (.site Buf___u8_8_null_resizeLocals 26 .outOfBounds))) : Zig.CM Tgt Buf___u8_8_null_resizeLocals Buf___u8_8_null_resizeExit) with
      | .br23 => (do
        let i28 ← Zig.callMC (Zig.checkIndex v16.len p2) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 8 p2))
        let _i29 ← Zig.store (α := Option (Zig.Ptr)) 8 i28 none
        let i30 ← pure v16.ptr
        let i31 ← pure i30
        let i32 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
        let i33 ← pure v16.len
        let i34 ← Zig.add false p2 (1 : BitVec 64)
        let i35 ← pure (Zig.le false i34 i33)
        match ← ((do
          if i35 then (do
            pure .br36)
          else (do
            throw (.site Buf___u8_8_null_resizeLocals 39 .outOfBounds))) : Zig.CM Tgt Buf___u8_8_null_resizeLocals Buf___u8_8_null_resizeExit) with
        | .br36 => (do
          let i41 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i32 1 >>= fun _ => pure (⟨i31, i32⟩ : Zig.Slice))
          let i42 ← Zig.callMC (Zig.checkSentinelIndex i41.len i32 >>= fun _ => Zig.load (Option (Zig.Ptr)) 8 (i41.ptr.elem 8 i32))
          let i43 ← Zig.callMC (Zig.optPtrEqAddr none i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site Buf___u8_8_null_resizeLocals 47 .panic))) : Zig.CM Tgt Buf___u8_8_null_resizeLocals Buf___u8_8_null_resizeExit) with
          | .br44 => (do
            let i49 ← pure ((.ok i41) : Except Zig.ErrName (Zig.Slice))
            pure (.ret i49))
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf___u8_8_null_resizeLocals Buf___u8_8_null_resizeExit).run' (default : Buf___u8_8_null_resizeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf___u8_8_null_resize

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
          let i15 ← (Zig.callC (Zig.extCall (Ext.call0 i13 i14 p1 mem_Alignment.«1» p2)))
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

structure mem_absorbSentinel__anon_c3e6fe58e46cLocals where
  deriving Inhabited

inductive mem_absorbSentinel__anon_c3e6fe58e46cExit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_c3e6fe58e46c (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    pure (.ret p0)) : Zig.MM mem_absorbSentinel__anon_c3e6fe58e46cLocals mem_absorbSentinel__anon_c3e6fe58e46cExit).run' (default : mem_absorbSentinel__anon_c3e6fe58e46cLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_c3e6fe58e46c

structure mem_Allocator_free__anon_3755d367f2bcLocals where
  deriving Inhabited

inductive mem_Allocator_free__anon_3755d367f2bcExit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_3755d367f2bc [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_c3e6fe58e46c p1)
    let i3 ← pure i2.ptr
    let i4 ← pure i2.len
    let i5 ← Zig.mul false i4 (1 : BitVec 64) (safe := false)
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, i5⟩ : Zig.Slice)
    match ← ((do
      let i9 ← pure i7.len
      let i10 ← pure (i9)
      let i11 ← pure (i10 == (0 : BitVec 64))
      if i11 then (do
        pure .ret)
      else (do
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_3755d367f2bcLocals mem_Allocator_free__anon_3755d367f2bcExit) with
    | .br8 => (do
      let _i15 ← pure i7.len
      let _i16 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i7.ptr i7.len none)
      let i17 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
      let i18 ← Zig.callMC Zig.returnAddress
      match ← ((do
        let i20 ← pure ((p0).vtable)
        let i21 ← Zig.callMC (Zig.ptrProject i20 (·.add 24))
        let i22 ← Zig.load (Zig.Ptr) 8 i21
        let i23 ← pure ((p0).ptr)
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_3755d367f2bcLocals mem_Allocator_free__anon_3755d367f2bcExit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_3755d367f2bcLocals mem_Allocator_free__anon_3755d367f2bcExit).run' (default : mem_Allocator_free__anon_3755d367f2bcLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_3755d367f2bc

structure mem_Allocator_reallocAdvanced__anon_f958147233afLocals where
  local21 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_reallocAdvanced__anon_f958147233afExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br9 (v : Except Zig.ErrName (Zig.Slice))
  | br4
  | br27
  | br40 (v : BitVec 64)
  | br50 (v : Option (Zig.Ptr))
  | br48
  | br73 (v : Option (Zig.Ptr))
  | br71 (v : Zig.Ptr)
  | br99
  | br108
  | br120
  | br129

def mem_Allocator_reallocAdvanced__anon_f958147233af [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) (p3 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s21 ← Zig.allocStack 24 8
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
            let i15 ← pure (v11)
            let i16 ← pure i15
            let i17 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
            let i18 ← pure (⟨i16, i17⟩ : Zig.Slice)
            let i19 ← pure ((.ok i18) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i19))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f958147233afLocals mem_Allocator_reallocAdvanced__anon_f958147233afExit) with
        | .br9 v9 => (do
          let i21 ← pure (← get).local21
          let _i22 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i21 v9)
          let i23 ← pure (i21)
          let i24 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i23)
          pure (.ret i24))
        | e => pure e)
      else (do
        pure .br4)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f958147233afLocals mem_Allocator_reallocAdvanced__anon_f958147233afExit) with
    | .br4 => (do
      match ← ((do
        let i28 ← pure (p2)
        let i29 ← pure (i28 == (0 : BitVec 64))
        if i29 then (do
          let _i31 ← Zig.callC (mem_Allocator_free__anon_3755d367f2bc p0 p1)
          pure (.ret (.ok (⟨(⟨none, 18446744073709551615⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice) : Except Zig.ErrName (Zig.Slice))))
        else (do
          pure .br27)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f958147233afLocals mem_Allocator_reallocAdvanced__anon_f958147233afExit) with
      | .br27 => (do
        let i34 ← Zig.callMC (mem_absorbSentinel__anon_c3e6fe58e46c p1)
        let i35 ← pure i34.ptr
        let i36 ← pure i34.len
        let i37 ← Zig.mul false i36 (1 : BitVec 64) (safe := false)
        let i38 ← pure (i35)
        let i39 ← pure (⟨i38, i37⟩ : Zig.Slice)
        match ← ((do
          let i41 ← Zig.callRC (math_mul__anon_44faaf286c79 (1 : BitVec 64) p2)
          let i42 ← pure (Zig.isNonErr i41)
          if i42 then (do
            let i44 ← Zig.callRC (Zig.unwrapPayload i41)
            pure (.br40 i44))
          else (do
            let _i46 ← Zig.callRC (Zig.unwrapErr i41)
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice))))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f958147233afLocals mem_Allocator_reallocAdvanced__anon_f958147233afExit) with
        | .br40 v40 => (do
          match ← ((do
            let i49 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
            match ← ((do
              let i51 ← pure ((p0).vtable)
              let i52 ← Zig.callMC (Zig.ptrProject i51 (·.add 16))
              let i53 ← Zig.load (Zig.Ptr) 8 i52
              let i54 ← pure ((p0).ptr)
              let i55 ← (Zig.callC (Zig.extCall (Ext.call1 i53 i54 i39 i49 v40 p3)))
              pure (.br50 i55)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f958147233afLocals mem_Allocator_reallocAdvanced__anon_f958147233afExit) with
            | .br50 v50 => (do
              let i57 ← Zig.callRC (Zig.optPtrIsSome v50)
              if i57 then (do
                let i59 ← Zig.optPayload v50
                let i60 ← pure i59
                let i61 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                let i62 ← pure (⟨i60, i61⟩ : Zig.Slice)
                let i63 ← pure i62.ptr
                let i64 ← pure i62.len
                let i65 ← Zig.mul false i64 (1 : BitVec 64) (safe := false)
                let i66 ← pure (i63)
                let i67 ← pure (⟨i66, i65⟩ : Zig.Slice)
                let i68 ← pure ((.ok i67) : Except Zig.ErrName (Zig.Slice))
                pure (.ret i68))
              else (do
                pure .br48))
            | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f958147233afLocals mem_Allocator_reallocAdvanced__anon_f958147233afExit) with
          | .br48 => (do
            match ← ((do
              let i72 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
              match ← ((do
                let i74 ← pure ((p0).vtable)
                let i75 ← pure i74
                let i76 ← Zig.load (Zig.Ptr) 8 i75
                let i77 ← pure ((p0).ptr)
                let i78 ← (Zig.callC (Zig.extCall (Ext.call0 i76 i77 v40 i72 p3)))
                pure (.br73 i78)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f958147233afLocals mem_Allocator_reallocAdvanced__anon_f958147233afExit) with
              | .br73 v73 => (do
                let i80 ← Zig.callRC (Zig.optPtrIsSome v73)
                if i80 then (do
                  let i82 ← Zig.optPayload v73
                  pure (.br71 i82))
                else (do
                  pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice)))))
              | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f958147233afLocals mem_Allocator_reallocAdvanced__anon_f958147233afExit) with
            | .br71 v71 => (do
              let i85 ← pure i39.len
              let i86 ← pure (v40)
              let i87 ← pure (i85)
              let i88 ← pure (Zig.min false i86 i87)
              let i89 ← pure v71
              let i90 ← pure (i88)
              let i91 ← Zig.sub false i90 (0 : BitVec 64) (safe := false)
              let i92 ← pure (⟨i89, i91⟩ : Zig.Slice)
              let i93 ← pure i39.ptr
              let i94 ← pure i93
              let i95 ← pure (i88)
              let i96 ← Zig.sub false i95 (0 : BitVec 64) (safe := false)
              let i97 ← pure i39.len
              let i98 ← pure (Zig.le false i95 i97)
              match ← ((do
                if i98 then (do
                  pure .br99)
                else (do
                  throw (.site mem_Allocator_reallocAdvanced__anon_f958147233afLocals 102 .outOfBounds))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f958147233afLocals mem_Allocator_reallocAdvanced__anon_f958147233afExit) with
              | .br99 => (do
                let i104 ← Zig.callMC (Zig.checkSliceEnd i39.len (0 : BitVec 64) i96 0 >>= fun _ => pure (⟨i94, i96⟩ : Zig.Slice))
                let i105 ← pure i92.len
                let i106 ← pure i104.len
                let i107 ← pure (i105 == i106)
                match ← ((do
                  if i107 then (do
                    pure .br108)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_f958147233afLocals 111 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f958147233afLocals mem_Allocator_reallocAdvanced__anon_f958147233afExit) with
                | .br108 => (do
                  let i113 ← pure i104.ptr
                  let i114 ← pure i92.ptr
                  let i115 ← Zig.callMC (Zig.ptrProject i113 (·.elem 1 i105))
                  let i116 ← Zig.callMC (Zig.ptrProject i114 (·.elem 1 i105))
                  let i117 ← Zig.callMC (Zig.ptrLe i115 i114)
                  let i118 ← Zig.callMC (Zig.ptrLe i116 i113)
                  let i119 ← pure (i117 || i118)
                  match ← ((do
                    if i119 then (do
                      pure .br120)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_f958147233afLocals 123 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f958147233afLocals mem_Allocator_reallocAdvanced__anon_f958147233afExit) with
                  | .br120 => (do
                    let _i125 ← Zig.callMC (Zig.memcpy 1 1 1 i92.ptr i113 i92.len i104.len)
                    let _i126 ← pure i39.len
                    let _i127 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i39.ptr i39.len none)
                    let i128 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
                    match ← ((do
                      let i130 ← pure ((p0).vtable)
                      let i131 ← Zig.callMC (Zig.ptrProject i130 (·.add 24))
                      let i132 ← Zig.load (Zig.Ptr) 8 i131
                      let i133 ← pure ((p0).ptr)
                      let _i134 ← (Zig.callC (Zig.extCall (Ext.call2 i132 i133 i39 i128 p3)))
                      pure .br129) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f958147233afLocals mem_Allocator_reallocAdvanced__anon_f958147233afExit) with
                    | .br129 => (do
                      let i136 ← pure v71
                      let i137 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                      let i138 ← pure (⟨i136, i137⟩ : Zig.Slice)
                      let i139 ← pure i138.ptr
                      let i140 ← pure i138.len
                      let i141 ← Zig.mul false i140 (1 : BitVec 64) (safe := false)
                      let i142 ← pure (i139)
                      let i143 ← pure (⟨i142, i141⟩ : Zig.Slice)
                      let i144 ← pure ((.ok i143) : Except Zig.ErrName (Zig.Slice))
                      pure (.ret i144))
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f958147233afLocals mem_Allocator_reallocAdvanced__anon_f958147233afExit).run' { (default : mem_Allocator_reallocAdvanced__anon_f958147233afLocals) with local21 := s21 }
  Zig.free s21
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_reallocAdvanced__anon_f958147233af

structure mem_Allocator_realloc__anon_70ee111124c9Locals where
  deriving Inhabited

inductive mem_Allocator_realloc__anon_70ee111124c9Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_realloc__anon_70ee111124c9 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.callMC Zig.returnAddress
    let i4 ← Zig.callC (mem_Allocator_reallocAdvanced__anon_f958147233af p0 p1 p2 i3)
    pure (.ret i4)) : Zig.CM Tgt mem_Allocator_realloc__anon_70ee111124c9Locals mem_Allocator_realloc__anon_70ee111124c9Exit).run' (default : mem_Allocator_realloc__anon_70ee111124c9Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_realloc__anon_70ee111124c9

structure Buf_bool_1_false_appendLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_bool_1_false_appendExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br27
  | br39
  | br55
  | br63

def Buf_bool_1_false_append [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : Bool) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i15 ← pure (((← get).local3).len)
    let i16 ← Zig.add false i15 (2 : BitVec 64)
    let i17 ← Zig.callC (mem_Allocator_realloc__anon_70ee111124c9 p0 i13 i16)
    match i17 with
    | .error _ => (do
      let i19 ← Zig.callRC (Zig.unwrapErr i17)
      let i20 ← pure (i19)
      let i21 ← pure ((.error i20) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i21))
    | .ok v18 => (do
      let i24 ← pure (((← get).local3).len)
      let i25 ← pure v18.len
      let i26 ← pure (Zig.lt false i24 i25)
      match ← ((do
        if i26 then (do
          pure .br27)
        else (do
          throw (.site Buf_bool_1_false_appendLocals 30 .outOfBounds))) : Zig.CM Tgt Buf_bool_1_false_appendLocals Buf_bool_1_false_appendExit) with
      | .br27 => (do
        let i32 ← Zig.callMC (Zig.checkIndex v18.len i24) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 1 i24))
        let _i33 ← Zig.store (α := Bool) 1 i32 p2
        let i35 ← pure (((← get).local3).len)
        let i36 ← Zig.add false i35 (1 : BitVec 64)
        let i37 ← pure v18.len
        let i38 ← pure (Zig.lt false i36 i37)
        match ← ((do
          if i38 then (do
            pure .br39)
          else (do
            throw (.site Buf_bool_1_false_appendLocals 42 .outOfBounds))) : Zig.CM Tgt Buf_bool_1_false_appendLocals Buf_bool_1_false_appendExit) with
        | .br39 => (do
          let i44 ← Zig.callMC (Zig.checkIndex v18.len i36) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 1 i36))
          let _i45 ← Zig.store (α := Bool) 1 i44 false
          let i47 ← pure (((← get).local3).len)
          let i48 ← Zig.add false i47 (1 : BitVec 64)
          let i49 ← pure v18.ptr
          let i50 ← pure i49
          let i51 ← Zig.sub false i48 (0 : BitVec 64) (safe := false)
          let i52 ← pure v18.len
          let i53 ← Zig.add false i48 (1 : BitVec 64)
          let i54 ← pure (Zig.le false i53 i52)
          match ← ((do
            if i54 then (do
              pure .br55)
            else (do
              throw (.site Buf_bool_1_false_appendLocals 58 .outOfBounds))) : Zig.CM Tgt Buf_bool_1_false_appendLocals Buf_bool_1_false_appendExit) with
          | .br55 => (do
            let i60 ← Zig.callMC (Zig.checkSliceEnd v18.len (0 : BitVec 64) i51 1 >>= fun _ => pure (⟨i50, i51⟩ : Zig.Slice))
            let i61 ← Zig.callMC (Zig.checkSentinelIndex i60.len i51 >>= fun _ => Zig.load (Bool) 1 (i60.ptr.elem 1 i51))
            let i62 ← pure (false == i61)
            match ← ((do
              if i62 then (do
                pure .br63)
              else (do
                throw (.site Buf_bool_1_false_appendLocals 66 .panic))) : Zig.CM Tgt Buf_bool_1_false_appendLocals Buf_bool_1_false_appendExit) with
            | .br63 => (do
              let i68 ← pure ((.ok i60) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i68))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_bool_1_false_appendLocals Buf_bool_1_false_appendExit).run' (default : Buf_bool_1_false_appendLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_bool_1_false_append

structure mem_Allocator_allocWithOptionsRetAddr__anon_a153a61f5c23Locals where
  deriving Inhabited

inductive mem_Allocator_allocWithOptionsRetAddr__anon_a153a61f5c23Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br4 (v : Except Zig.ErrName (Zig.Slice))
  | br22
  | br35
  | br43

def mem_Allocator_allocWithOptionsRetAddr__anon_a153a61f5c23 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.add false p1 (1 : BitVec 64)
    match ← ((do
      let i5 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43 p0 i3 p2)
      match i5 with
      | .error _ => (do
        let i7 ← Zig.callRC (Zig.unwrapErr i5)
        let i8 ← pure ((.error i7) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i8))
      | .ok v6 => (do
        let i10 ← pure (v6)
        let i11 ← pure i10
        let i12 ← Zig.sub false i3 (0 : BitVec 64) (safe := false)
        let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
        let i14 ← pure ((.ok i13) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i14))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_a153a61f5c23Locals mem_Allocator_allocWithOptionsRetAddr__anon_a153a61f5c23Exit) with
    | .br4 v4 => (do
      match v4 with
      | .error _ => (do
        let i17 ← Zig.callRC (Zig.unwrapErr v4)
        let i18 ← pure ((.error i17) : Except Zig.ErrName (Zig.Slice))
        pure (.ret i18))
      | .ok v16 => (do
        let i20 ← pure v16.len
        let i21 ← pure (Zig.lt false p1 i20)
        match ← ((do
          if i21 then (do
            pure .br22)
          else (do
            throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_a153a61f5c23Locals 25 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_a153a61f5c23Locals mem_Allocator_allocWithOptionsRetAddr__anon_a153a61f5c23Exit) with
        | .br22 => (do
          let i27 ← Zig.callMC (Zig.checkIndex v16.len p1) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 1 p1))
          let _i28 ← Zig.store (α := Bool) 1 i27 false
          let i29 ← pure v16.ptr
          let i30 ← pure i29
          let i31 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
          let i32 ← pure v16.len
          let i33 ← Zig.add false p1 (1 : BitVec 64)
          let i34 ← pure (Zig.le false i33 i32)
          match ← ((do
            if i34 then (do
              pure .br35)
            else (do
              throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_a153a61f5c23Locals 38 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_a153a61f5c23Locals mem_Allocator_allocWithOptionsRetAddr__anon_a153a61f5c23Exit) with
          | .br35 => (do
            let i40 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i31 1 >>= fun _ => pure (⟨i30, i31⟩ : Zig.Slice))
            let i41 ← Zig.callMC (Zig.checkSentinelIndex i40.len i31 >>= fun _ => Zig.load (Bool) 1 (i40.ptr.elem 1 i31))
            let i42 ← pure (false == i41)
            match ← ((do
              if i42 then (do
                pure .br43)
              else (do
                throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_a153a61f5c23Locals 46 .panic))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_a153a61f5c23Locals mem_Allocator_allocWithOptionsRetAddr__anon_a153a61f5c23Exit) with
            | .br43 => (do
              let i48 ← pure ((.ok i40) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i48))
            | e => pure e)
          | e => pure e)
        | e => pure e))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_a153a61f5c23Locals mem_Allocator_allocWithOptionsRetAddr__anon_a153a61f5c23Exit).run' (default : mem_Allocator_allocWithOptionsRetAddr__anon_a153a61f5c23Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithOptionsRetAddr__anon_a153a61f5c23

structure mem_Allocator_allocSentinel__anon_04513b03a377Locals where
  local4 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_allocSentinel__anon_04513b03a377Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_allocSentinel__anon_04513b03a377 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s4 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    let i3 ← Zig.callC (mem_Allocator_allocWithOptionsRetAddr__anon_a153a61f5c23 p0 p1 i2)
    let i4 ← pure (← get).local4
    let _i5 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i4 i3)
    let i6 ← pure (i4)
    let i7 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i6)
    pure (.ret i7)) : Zig.CM Tgt mem_Allocator_allocSentinel__anon_04513b03a377Locals mem_Allocator_allocSentinel__anon_04513b03a377Exit).run' { (default : mem_Allocator_allocSentinel__anon_04513b03a377Locals) with local4 := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_allocSentinel__anon_04513b03a377

structure Buf_bool_1_false_makeLocals where
  deriving Inhabited

inductive Buf_bool_1_false_makeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def Buf_bool_1_false_make [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_allocSentinel__anon_04513b03a377 p0 p1)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt Buf_bool_1_false_makeLocals Buf_bool_1_false_makeExit).run' (default : Buf_bool_1_false_makeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Buf_bool_1_false_make

structure mem_absorbSentinel__anon_89313067cdceLocals where
  local1 : Zig.Slice
  deriving Inhabited

inductive mem_absorbSentinel__anon_89313067cdceExit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_89313067cdce (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i6 ← pure (((← get).local1).len)
    let i7 ← Zig.add false i6 (1 : BitVec 64)
    let i8 ← pure (((← get).local1).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM mem_absorbSentinel__anon_89313067cdceLocals mem_absorbSentinel__anon_89313067cdceExit).run' (default : mem_absorbSentinel__anon_89313067cdceLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_89313067cdce

structure mem_Allocator_free__anon_feae2fbd6468Locals where
  deriving Inhabited

inductive mem_Allocator_free__anon_feae2fbd6468Exit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_feae2fbd6468 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_89313067cdce p1)
    let i3 ← pure i2.ptr
    let i4 ← pure i2.len
    let i5 ← Zig.mul false i4 (1 : BitVec 64) (safe := false)
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, i5⟩ : Zig.Slice)
    match ← ((do
      let i9 ← pure i7.len
      let i10 ← pure (i9)
      let i11 ← pure (i10 == (0 : BitVec 64))
      if i11 then (do
        pure .ret)
      else (do
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_feae2fbd6468Locals mem_Allocator_free__anon_feae2fbd6468Exit) with
    | .br8 => (do
      let _i15 ← pure i7.len
      let _i16 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i7.ptr i7.len none)
      let i17 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
      let i18 ← Zig.callMC Zig.returnAddress
      match ← ((do
        let i20 ← pure ((p0).vtable)
        let i21 ← Zig.callMC (Zig.ptrProject i20 (·.add 24))
        let i22 ← Zig.load (Zig.Ptr) 8 i21
        let i23 ← pure ((p0).ptr)
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_feae2fbd6468Locals mem_Allocator_free__anon_feae2fbd6468Exit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_feae2fbd6468Locals mem_Allocator_free__anon_feae2fbd6468Exit).run' (default : mem_Allocator_free__anon_feae2fbd6468Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_feae2fbd6468

structure Buf_bool_1_false_releaseLocals where
  deriving Inhabited

inductive Buf_bool_1_false_releaseExit where
  | ret

def Buf_bool_1_false_release [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← Zig.callC (mem_Allocator_free__anon_feae2fbd6468 p0 p1)
    pure .ret) : Zig.CM Tgt Buf_bool_1_false_releaseLocals Buf_bool_1_false_releaseExit).run' (default : Buf_bool_1_false_releaseLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Buf_bool_1_false_release

structure Buf_bool_1_false_resizeLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_bool_1_false_resizeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br23
  | br36
  | br44

def Buf_bool_1_false_resize [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i14 ← Zig.add false p2 (1 : BitVec 64)
    let i15 ← Zig.callC (mem_Allocator_realloc__anon_70ee111124c9 p0 i13 i14)
    match i15 with
    | .error _ => (do
      let i17 ← Zig.callRC (Zig.unwrapErr i15)
      let i18 ← pure (i17)
      let i19 ← pure ((.error i18) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i19))
    | .ok v16 => (do
      let i21 ← pure v16.len
      let i22 ← pure (Zig.lt false p2 i21)
      match ← ((do
        if i22 then (do
          pure .br23)
        else (do
          throw (.site Buf_bool_1_false_resizeLocals 26 .outOfBounds))) : Zig.CM Tgt Buf_bool_1_false_resizeLocals Buf_bool_1_false_resizeExit) with
      | .br23 => (do
        let i28 ← Zig.callMC (Zig.checkIndex v16.len p2) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 1 p2))
        let _i29 ← Zig.store (α := Bool) 1 i28 false
        let i30 ← pure v16.ptr
        let i31 ← pure i30
        let i32 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
        let i33 ← pure v16.len
        let i34 ← Zig.add false p2 (1 : BitVec 64)
        let i35 ← pure (Zig.le false i34 i33)
        match ← ((do
          if i35 then (do
            pure .br36)
          else (do
            throw (.site Buf_bool_1_false_resizeLocals 39 .outOfBounds))) : Zig.CM Tgt Buf_bool_1_false_resizeLocals Buf_bool_1_false_resizeExit) with
        | .br36 => (do
          let i41 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i32 1 >>= fun _ => pure (⟨i31, i32⟩ : Zig.Slice))
          let i42 ← Zig.callMC (Zig.checkSentinelIndex i41.len i32 >>= fun _ => Zig.load (Bool) 1 (i41.ptr.elem 1 i32))
          let i43 ← pure (false == i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site Buf_bool_1_false_resizeLocals 47 .panic))) : Zig.CM Tgt Buf_bool_1_false_resizeLocals Buf_bool_1_false_resizeExit) with
          | .br44 => (do
            let i49 ← pure ((.ok i41) : Except Zig.ErrName (Zig.Slice))
            pure (.ret i49))
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_bool_1_false_resizeLocals Buf_bool_1_false_resizeExit).run' (default : Buf_bool_1_false_resizeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_bool_1_false_resize

structure mem_Allocator_allocBytesAligned__anon_c9141768de1aLocals where
  deriving Inhabited

inductive mem_Allocator_allocBytesAligned__anon_c9141768de1aExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3
  | br10 (v : Option (Zig.Ptr))
  | br9 (v : Zig.Ptr)
  | br30

def mem_Allocator_allocBytesAligned__anon_c9141768de1a [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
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
          let i15 ← (Zig.callC (Zig.extCall (Ext.call0 i13 i14 p1 mem_Alignment.«4» p2)))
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

def mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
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

structure mem_absorbSentinel__anon_8278c29c5446Locals where
  deriving Inhabited

inductive mem_absorbSentinel__anon_8278c29c5446Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_8278c29c5446 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    pure (.ret p0)) : Zig.MM mem_absorbSentinel__anon_8278c29c5446Locals mem_absorbSentinel__anon_8278c29c5446Exit).run' (default : mem_absorbSentinel__anon_8278c29c5446Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_8278c29c5446

structure mem_Allocator_free__anon_370a618e6221Locals where
  deriving Inhabited

inductive mem_Allocator_free__anon_370a618e6221Exit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_370a618e6221 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_8278c29c5446 p1)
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
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_370a618e6221Locals mem_Allocator_free__anon_370a618e6221Exit) with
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
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_370a618e6221Locals mem_Allocator_free__anon_370a618e6221Exit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_370a618e6221Locals mem_Allocator_free__anon_370a618e6221Exit).run' (default : mem_Allocator_free__anon_370a618e6221Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_370a618e6221

structure mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals where
  local21 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_reallocAdvanced__anon_49dee7edffe7Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br9 (v : Except Zig.ErrName (Zig.Slice))
  | br4
  | br27
  | br40 (v : BitVec 64)
  | br50 (v : Option (Zig.Ptr))
  | br70
  | br77
  | br48
  | br90 (v : Option (Zig.Ptr))
  | br88 (v : Zig.Ptr)
  | br116
  | br125
  | br137
  | br146
  | br163
  | br170

def mem_Allocator_reallocAdvanced__anon_49dee7edffe7 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) (p3 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s21 ← Zig.allocStack 24 8
  let e ← ((do
    match ← ((do
      let i5 ← pure p1.len
      let i6 ← pure (i5)
      let i7 ← pure (i6 == (0 : BitVec 64))
      if i7 then (do
        match ← ((do
          let i10 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810 p0 p2 p3)
          match i10 with
          | .error _ => (do
            let i12 ← Zig.callRC (Zig.unwrapErr i10)
            let i13 ← pure ((.error i12) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i13))
          | .ok v11 => (do
            let i15 ← pure (v11)
            let i16 ← pure i15
            let i17 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
            let i18 ← pure (⟨i16, i17⟩ : Zig.Slice)
            let i19 ← pure ((.ok i18) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i19))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals mem_Allocator_reallocAdvanced__anon_49dee7edffe7Exit) with
        | .br9 v9 => (do
          let i21 ← pure (← get).local21
          let _i22 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i21 v9)
          let i23 ← pure (i21)
          let i24 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i23)
          pure (.ret i24))
        | e => pure e)
      else (do
        pure .br4)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals mem_Allocator_reallocAdvanced__anon_49dee7edffe7Exit) with
    | .br4 => (do
      match ← ((do
        let i28 ← pure (p2)
        let i29 ← pure (i28 == (0 : BitVec 64))
        if i29 then (do
          let _i31 ← Zig.callC (mem_Allocator_free__anon_370a618e6221 p0 p1)
          pure (.ret (.ok (⟨(⟨none, 18446744073709551612⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice) : Except Zig.ErrName (Zig.Slice))))
        else (do
          pure .br27)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals mem_Allocator_reallocAdvanced__anon_49dee7edffe7Exit) with
      | .br27 => (do
        let i34 ← Zig.callMC (mem_absorbSentinel__anon_8278c29c5446 p1)
        let i35 ← pure i34.ptr
        let i36 ← pure i34.len
        let i37 ← Zig.mul false i36 (4 : BitVec 64) (safe := false)
        let i38 ← pure (i35)
        let i39 ← pure (⟨i38, i37⟩ : Zig.Slice)
        match ← ((do
          let i41 ← Zig.callRC (math_mul__anon_44faaf286c79 (4 : BitVec 64) p2)
          let i42 ← pure (Zig.isNonErr i41)
          if i42 then (do
            let i44 ← Zig.callRC (Zig.unwrapPayload i41)
            pure (.br40 i44))
          else (do
            let _i46 ← Zig.callRC (Zig.unwrapErr i41)
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice))))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals mem_Allocator_reallocAdvanced__anon_49dee7edffe7Exit) with
        | .br40 v40 => (do
          match ← ((do
            let i49 ← Zig.callRC (mem_Alignment_fromByteUnits (4 : BitVec 64))
            match ← ((do
              let i51 ← pure ((p0).vtable)
              let i52 ← Zig.callMC (Zig.ptrProject i51 (·.add 16))
              let i53 ← Zig.load (Zig.Ptr) 8 i52
              let i54 ← pure ((p0).ptr)
              let i55 ← (Zig.callC (Zig.extCall (Ext.call1 i53 i54 i39 i49 v40 p3)))
              pure (.br50 i55)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals mem_Allocator_reallocAdvanced__anon_49dee7edffe7Exit) with
            | .br50 v50 => (do
              let i57 ← Zig.callRC (Zig.optPtrIsSome v50)
              if i57 then (do
                let i59 ← Zig.optPayload v50
                let i60 ← pure i59
                let i61 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                let i62 ← pure (⟨i60, i61⟩ : Zig.Slice)
                let i63 ← pure i62.ptr
                let i64 ← pure i62.len
                let i65 ← pure (i64 == (0 : BitVec 64))
                let i66 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i63)))
                let i67 ← pure (i66 &&& (3 : BitVec 64))
                let i68 ← pure (i67 == (0 : BitVec 64))
                let i69 ← pure (i65 || i68)
                match ← ((do
                  if i69 then (do
                    pure .br70)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals 73 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals mem_Allocator_reallocAdvanced__anon_49dee7edffe7Exit) with
                | .br70 => (do
                  let i75 ← Zig.rem false i64 (4 : BitVec 64)
                  let i76 ← pure (i75 == (0 : BitVec 64))
                  match ← ((do
                    if i76 then (do
                      pure .br77)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals 80 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals mem_Allocator_reallocAdvanced__anon_49dee7edffe7Exit) with
                  | .br77 => (do
                    let i82 ← Zig.divExact false i64 (4 : BitVec 64)
                    let i83 ← Zig.callMC (Zig.checkAlign 4 i63 >>= fun _ => pure i63)
                    let i84 ← pure (⟨i83, i82⟩ : Zig.Slice)
                    let i85 ← pure ((.ok i84) : Except Zig.ErrName (Zig.Slice))
                    pure (.ret i85))
                  | e => pure e)
                | e => pure e)
              else (do
                pure .br48))
            | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals mem_Allocator_reallocAdvanced__anon_49dee7edffe7Exit) with
          | .br48 => (do
            match ← ((do
              let i89 ← Zig.callRC (mem_Alignment_fromByteUnits (4 : BitVec 64))
              match ← ((do
                let i91 ← pure ((p0).vtable)
                let i92 ← pure i91
                let i93 ← Zig.load (Zig.Ptr) 8 i92
                let i94 ← pure ((p0).ptr)
                let i95 ← (Zig.callC (Zig.extCall (Ext.call0 i93 i94 v40 i89 p3)))
                pure (.br90 i95)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals mem_Allocator_reallocAdvanced__anon_49dee7edffe7Exit) with
              | .br90 v90 => (do
                let i97 ← Zig.callRC (Zig.optPtrIsSome v90)
                if i97 then (do
                  let i99 ← Zig.optPayload v90
                  pure (.br88 i99))
                else (do
                  pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice)))))
              | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals mem_Allocator_reallocAdvanced__anon_49dee7edffe7Exit) with
            | .br88 v88 => (do
              let i102 ← pure i39.len
              let i103 ← pure (v40)
              let i104 ← pure (i102)
              let i105 ← pure (Zig.min false i103 i104)
              let i106 ← pure v88
              let i107 ← pure (i105)
              let i108 ← Zig.sub false i107 (0 : BitVec 64) (safe := false)
              let i109 ← pure (⟨i106, i108⟩ : Zig.Slice)
              let i110 ← pure i39.ptr
              let i111 ← pure i110
              let i112 ← pure (i105)
              let i113 ← Zig.sub false i112 (0 : BitVec 64) (safe := false)
              let i114 ← pure i39.len
              let i115 ← pure (Zig.le false i112 i114)
              match ← ((do
                if i115 then (do
                  pure .br116)
                else (do
                  throw (.site mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals 119 .outOfBounds))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals mem_Allocator_reallocAdvanced__anon_49dee7edffe7Exit) with
              | .br116 => (do
                let i121 ← Zig.callMC (Zig.checkSliceEnd i39.len (0 : BitVec 64) i113 0 >>= fun _ => pure (⟨i111, i113⟩ : Zig.Slice))
                let i122 ← pure i109.len
                let i123 ← pure i121.len
                let i124 ← pure (i122 == i123)
                match ← ((do
                  if i124 then (do
                    pure .br125)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals 128 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals mem_Allocator_reallocAdvanced__anon_49dee7edffe7Exit) with
                | .br125 => (do
                  let i130 ← pure i121.ptr
                  let i131 ← pure i109.ptr
                  let i132 ← Zig.callMC (Zig.ptrProject i130 (·.elem 1 i122))
                  let i133 ← Zig.callMC (Zig.ptrProject i131 (·.elem 1 i122))
                  let i134 ← Zig.callMC (Zig.ptrLe i132 i131)
                  let i135 ← Zig.callMC (Zig.ptrLe i133 i130)
                  let i136 ← pure (i134 || i135)
                  match ← ((do
                    if i136 then (do
                      pure .br137)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals 140 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals mem_Allocator_reallocAdvanced__anon_49dee7edffe7Exit) with
                  | .br137 => (do
                    let _i142 ← Zig.callMC (Zig.memcpy 1 1 1 i109.ptr i130 i109.len i121.len)
                    let _i143 ← pure i39.len
                    let _i144 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i39.ptr i39.len none)
                    let i145 ← Zig.callRC (mem_Alignment_fromByteUnits (4 : BitVec 64))
                    match ← ((do
                      let i147 ← pure ((p0).vtable)
                      let i148 ← Zig.callMC (Zig.ptrProject i147 (·.add 24))
                      let i149 ← Zig.load (Zig.Ptr) 8 i148
                      let i150 ← pure ((p0).ptr)
                      let _i151 ← (Zig.callC (Zig.extCall (Ext.call2 i149 i150 i39 i145 p3)))
                      pure .br146) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals mem_Allocator_reallocAdvanced__anon_49dee7edffe7Exit) with
                    | .br146 => (do
                      let i153 ← pure v88
                      let i154 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                      let i155 ← pure (⟨i153, i154⟩ : Zig.Slice)
                      let i156 ← pure i155.ptr
                      let i157 ← pure i155.len
                      let i158 ← pure (i157 == (0 : BitVec 64))
                      let i159 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i156)))
                      let i160 ← pure (i159 &&& (3 : BitVec 64))
                      let i161 ← pure (i160 == (0 : BitVec 64))
                      let i162 ← pure (i158 || i161)
                      match ← ((do
                        if i162 then (do
                          pure .br163)
                        else (do
                          throw (.site mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals 166 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals mem_Allocator_reallocAdvanced__anon_49dee7edffe7Exit) with
                      | .br163 => (do
                        let i168 ← Zig.rem false i157 (4 : BitVec 64)
                        let i169 ← pure (i168 == (0 : BitVec 64))
                        match ← ((do
                          if i169 then (do
                            pure .br170)
                          else (do
                            throw (.site mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals 173 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals mem_Allocator_reallocAdvanced__anon_49dee7edffe7Exit) with
                        | .br170 => (do
                          let i175 ← Zig.divExact false i157 (4 : BitVec 64)
                          let i176 ← Zig.callMC (Zig.checkAlign 4 i156 >>= fun _ => pure i156)
                          let i177 ← pure (⟨i176, i175⟩ : Zig.Slice)
                          let i178 ← pure ((.ok i177) : Except Zig.ErrName (Zig.Slice))
                          pure (.ret i178))
                        | e => pure e)
                      | e => pure e)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals mem_Allocator_reallocAdvanced__anon_49dee7edffe7Exit).run' { (default : mem_Allocator_reallocAdvanced__anon_49dee7edffe7Locals) with local21 := s21 }
  Zig.free s21
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_reallocAdvanced__anon_49dee7edffe7

structure mem_Allocator_realloc__anon_b0aac85a3215Locals where
  deriving Inhabited

inductive mem_Allocator_realloc__anon_b0aac85a3215Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_realloc__anon_b0aac85a3215 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.callMC Zig.returnAddress
    let i4 ← Zig.callC (mem_Allocator_reallocAdvanced__anon_49dee7edffe7 p0 p1 p2 i3)
    pure (.ret i4)) : Zig.CM Tgt mem_Allocator_realloc__anon_b0aac85a3215Locals mem_Allocator_realloc__anon_b0aac85a3215Exit).run' (default : mem_Allocator_realloc__anon_b0aac85a3215Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_realloc__anon_b0aac85a3215

structure Buf_f32_4_0_appendLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_f32_4_0_appendExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br27
  | br39
  | br55
  | br63

def Buf_f32_4_0_append [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : Zig.F32) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i15 ← pure (((← get).local3).len)
    let i16 ← Zig.add false i15 (2 : BitVec 64)
    let i17 ← Zig.callC (mem_Allocator_realloc__anon_b0aac85a3215 p0 i13 i16)
    match i17 with
    | .error _ => (do
      let i19 ← Zig.callRC (Zig.unwrapErr i17)
      let i20 ← pure (i19)
      let i21 ← pure ((.error i20) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i21))
    | .ok v18 => (do
      let i24 ← pure (((← get).local3).len)
      let i25 ← pure v18.len
      let i26 ← pure (Zig.lt false i24 i25)
      match ← ((do
        if i26 then (do
          pure .br27)
        else (do
          throw (.site Buf_f32_4_0_appendLocals 30 .outOfBounds))) : Zig.CM Tgt Buf_f32_4_0_appendLocals Buf_f32_4_0_appendExit) with
      | .br27 => (do
        let i32 ← Zig.callMC (Zig.checkIndex v18.len i24) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 4 i24))
        let _i33 ← Zig.store (α := Zig.F32) 4 i32 p2
        let i35 ← pure (((← get).local3).len)
        let i36 ← Zig.add false i35 (1 : BitVec 64)
        let i37 ← pure v18.len
        let i38 ← pure (Zig.lt false i36 i37)
        match ← ((do
          if i38 then (do
            pure .br39)
          else (do
            throw (.site Buf_f32_4_0_appendLocals 42 .outOfBounds))) : Zig.CM Tgt Buf_f32_4_0_appendLocals Buf_f32_4_0_appendExit) with
        | .br39 => (do
          let i44 ← Zig.callMC (Zig.checkIndex v18.len i36) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 4 i36))
          let _i45 ← Zig.store (α := Zig.F32) 4 i44 (Zig.Float.ofBits (0 : BitVec 32) : Zig.F32)
          let i47 ← pure (((← get).local3).len)
          let i48 ← Zig.add false i47 (1 : BitVec 64)
          let i49 ← pure v18.ptr
          let i50 ← pure i49
          let i51 ← Zig.sub false i48 (0 : BitVec 64) (safe := false)
          let i52 ← pure v18.len
          let i53 ← Zig.add false i48 (1 : BitVec 64)
          let i54 ← pure (Zig.le false i53 i52)
          match ← ((do
            if i54 then (do
              pure .br55)
            else (do
              throw (.site Buf_f32_4_0_appendLocals 58 .outOfBounds))) : Zig.CM Tgt Buf_f32_4_0_appendLocals Buf_f32_4_0_appendExit) with
          | .br55 => (do
            let i60 ← Zig.callMC (Zig.checkSliceEnd v18.len (0 : BitVec 64) i51 1 >>= fun _ => pure (⟨i50, i51⟩ : Zig.Slice))
            let i61 ← Zig.callMC (Zig.checkSentinelIndex i60.len i51 >>= fun _ => Zig.load (Zig.F32) 4 (i60.ptr.elem 4 i51))
            let i62 ← pure (Zig.Float.eq (Zig.Float.ofBits (0 : BitVec 32) : Zig.F32) i61)
            match ← ((do
              if i62 then (do
                pure .br63)
              else (do
                throw (.site Buf_f32_4_0_appendLocals 66 .panic))) : Zig.CM Tgt Buf_f32_4_0_appendLocals Buf_f32_4_0_appendExit) with
            | .br63 => (do
              let i68 ← pure ((.ok i60) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i68))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_f32_4_0_appendLocals Buf_f32_4_0_appendExit).run' (default : Buf_f32_4_0_appendLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_f32_4_0_append

structure mem_Allocator_allocWithOptionsRetAddr__anon_8dadbb0f7e6eLocals where
  deriving Inhabited

inductive mem_Allocator_allocWithOptionsRetAddr__anon_8dadbb0f7e6eExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br4 (v : Except Zig.ErrName (Zig.Slice))
  | br22
  | br35
  | br43

def mem_Allocator_allocWithOptionsRetAddr__anon_8dadbb0f7e6e [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.add false p1 (1 : BitVec 64)
    match ← ((do
      let i5 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810 p0 i3 p2)
      match i5 with
      | .error _ => (do
        let i7 ← Zig.callRC (Zig.unwrapErr i5)
        let i8 ← pure ((.error i7) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i8))
      | .ok v6 => (do
        let i10 ← pure (v6)
        let i11 ← pure i10
        let i12 ← Zig.sub false i3 (0 : BitVec 64) (safe := false)
        let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
        let i14 ← pure ((.ok i13) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i14))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_8dadbb0f7e6eLocals mem_Allocator_allocWithOptionsRetAddr__anon_8dadbb0f7e6eExit) with
    | .br4 v4 => (do
      match v4 with
      | .error _ => (do
        let i17 ← Zig.callRC (Zig.unwrapErr v4)
        let i18 ← pure ((.error i17) : Except Zig.ErrName (Zig.Slice))
        pure (.ret i18))
      | .ok v16 => (do
        let i20 ← pure v16.len
        let i21 ← pure (Zig.lt false p1 i20)
        match ← ((do
          if i21 then (do
            pure .br22)
          else (do
            throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_8dadbb0f7e6eLocals 25 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_8dadbb0f7e6eLocals mem_Allocator_allocWithOptionsRetAddr__anon_8dadbb0f7e6eExit) with
        | .br22 => (do
          let i27 ← Zig.callMC (Zig.checkIndex v16.len p1) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 4 p1))
          let _i28 ← Zig.store (α := Zig.F32) 4 i27 (Zig.Float.ofBits (0 : BitVec 32) : Zig.F32)
          let i29 ← pure v16.ptr
          let i30 ← pure i29
          let i31 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
          let i32 ← pure v16.len
          let i33 ← Zig.add false p1 (1 : BitVec 64)
          let i34 ← pure (Zig.le false i33 i32)
          match ← ((do
            if i34 then (do
              pure .br35)
            else (do
              throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_8dadbb0f7e6eLocals 38 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_8dadbb0f7e6eLocals mem_Allocator_allocWithOptionsRetAddr__anon_8dadbb0f7e6eExit) with
          | .br35 => (do
            let i40 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i31 1 >>= fun _ => pure (⟨i30, i31⟩ : Zig.Slice))
            let i41 ← Zig.callMC (Zig.checkSentinelIndex i40.len i31 >>= fun _ => Zig.load (Zig.F32) 4 (i40.ptr.elem 4 i31))
            let i42 ← pure (Zig.Float.eq (Zig.Float.ofBits (0 : BitVec 32) : Zig.F32) i41)
            match ← ((do
              if i42 then (do
                pure .br43)
              else (do
                throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_8dadbb0f7e6eLocals 46 .panic))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_8dadbb0f7e6eLocals mem_Allocator_allocWithOptionsRetAddr__anon_8dadbb0f7e6eExit) with
            | .br43 => (do
              let i48 ← pure ((.ok i40) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i48))
            | e => pure e)
          | e => pure e)
        | e => pure e))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_8dadbb0f7e6eLocals mem_Allocator_allocWithOptionsRetAddr__anon_8dadbb0f7e6eExit).run' (default : mem_Allocator_allocWithOptionsRetAddr__anon_8dadbb0f7e6eLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithOptionsRetAddr__anon_8dadbb0f7e6e

structure mem_Allocator_allocSentinel__anon_39ca3fb2a5a4Locals where
  local4 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_allocSentinel__anon_39ca3fb2a5a4Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_allocSentinel__anon_39ca3fb2a5a4 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s4 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    let i3 ← Zig.callC (mem_Allocator_allocWithOptionsRetAddr__anon_8dadbb0f7e6e p0 p1 i2)
    let i4 ← pure (← get).local4
    let _i5 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i4 i3)
    let i6 ← pure (i4)
    let i7 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i6)
    pure (.ret i7)) : Zig.CM Tgt mem_Allocator_allocSentinel__anon_39ca3fb2a5a4Locals mem_Allocator_allocSentinel__anon_39ca3fb2a5a4Exit).run' { (default : mem_Allocator_allocSentinel__anon_39ca3fb2a5a4Locals) with local4 := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_allocSentinel__anon_39ca3fb2a5a4

structure Buf_f32_4_0_makeLocals where
  deriving Inhabited

inductive Buf_f32_4_0_makeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def Buf_f32_4_0_make [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_allocSentinel__anon_39ca3fb2a5a4 p0 p1)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt Buf_f32_4_0_makeLocals Buf_f32_4_0_makeExit).run' (default : Buf_f32_4_0_makeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Buf_f32_4_0_make

structure mem_absorbSentinel__anon_48ce364b33cfLocals where
  local1 : Zig.Slice
  deriving Inhabited

inductive mem_absorbSentinel__anon_48ce364b33cfExit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_48ce364b33cf (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i6 ← pure (((← get).local1).len)
    let i7 ← Zig.add false i6 (1 : BitVec 64)
    let i8 ← pure (((← get).local1).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM mem_absorbSentinel__anon_48ce364b33cfLocals mem_absorbSentinel__anon_48ce364b33cfExit).run' (default : mem_absorbSentinel__anon_48ce364b33cfLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_48ce364b33cf

structure mem_Allocator_free__anon_0f60a910cb1eLocals where
  deriving Inhabited

inductive mem_Allocator_free__anon_0f60a910cb1eExit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_0f60a910cb1e [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_48ce364b33cf p1)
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
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_0f60a910cb1eLocals mem_Allocator_free__anon_0f60a910cb1eExit) with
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
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_0f60a910cb1eLocals mem_Allocator_free__anon_0f60a910cb1eExit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_0f60a910cb1eLocals mem_Allocator_free__anon_0f60a910cb1eExit).run' (default : mem_Allocator_free__anon_0f60a910cb1eLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_0f60a910cb1e

structure Buf_f32_4_0_releaseLocals where
  deriving Inhabited

inductive Buf_f32_4_0_releaseExit where
  | ret

def Buf_f32_4_0_release [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← Zig.callC (mem_Allocator_free__anon_0f60a910cb1e p0 p1)
    pure .ret) : Zig.CM Tgt Buf_f32_4_0_releaseLocals Buf_f32_4_0_releaseExit).run' (default : Buf_f32_4_0_releaseLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Buf_f32_4_0_release

structure Buf_f32_4_0_resizeLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_f32_4_0_resizeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br23
  | br36
  | br44

def Buf_f32_4_0_resize [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i14 ← Zig.add false p2 (1 : BitVec 64)
    let i15 ← Zig.callC (mem_Allocator_realloc__anon_b0aac85a3215 p0 i13 i14)
    match i15 with
    | .error _ => (do
      let i17 ← Zig.callRC (Zig.unwrapErr i15)
      let i18 ← pure (i17)
      let i19 ← pure ((.error i18) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i19))
    | .ok v16 => (do
      let i21 ← pure v16.len
      let i22 ← pure (Zig.lt false p2 i21)
      match ← ((do
        if i22 then (do
          pure .br23)
        else (do
          throw (.site Buf_f32_4_0_resizeLocals 26 .outOfBounds))) : Zig.CM Tgt Buf_f32_4_0_resizeLocals Buf_f32_4_0_resizeExit) with
      | .br23 => (do
        let i28 ← Zig.callMC (Zig.checkIndex v16.len p2) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 4 p2))
        let _i29 ← Zig.store (α := Zig.F32) 4 i28 (Zig.Float.ofBits (0 : BitVec 32) : Zig.F32)
        let i30 ← pure v16.ptr
        let i31 ← pure i30
        let i32 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
        let i33 ← pure v16.len
        let i34 ← Zig.add false p2 (1 : BitVec 64)
        let i35 ← pure (Zig.le false i34 i33)
        match ← ((do
          if i35 then (do
            pure .br36)
          else (do
            throw (.site Buf_f32_4_0_resizeLocals 39 .outOfBounds))) : Zig.CM Tgt Buf_f32_4_0_resizeLocals Buf_f32_4_0_resizeExit) with
        | .br36 => (do
          let i41 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i32 1 >>= fun _ => pure (⟨i31, i32⟩ : Zig.Slice))
          let i42 ← Zig.callMC (Zig.checkSentinelIndex i41.len i32 >>= fun _ => Zig.load (Zig.F32) 4 (i41.ptr.elem 4 i32))
          let i43 ← pure (Zig.Float.eq (Zig.Float.ofBits (0 : BitVec 32) : Zig.F32) i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site Buf_f32_4_0_resizeLocals 47 .panic))) : Zig.CM Tgt Buf_f32_4_0_resizeLocals Buf_f32_4_0_resizeExit) with
          | .br44 => (do
            let i49 ← pure ((.ok i41) : Except Zig.ErrName (Zig.Slice))
            pure (.ret i49))
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_f32_4_0_resizeLocals Buf_f32_4_0_resizeExit).run' (default : Buf_f32_4_0_resizeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_f32_4_0_resize

structure mem_Allocator_allocBytesAligned__anon_332dbb1df1a8Locals where
  deriving Inhabited

inductive mem_Allocator_allocBytesAligned__anon_332dbb1df1a8Exit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3
  | br10 (v : Option (Zig.Ptr))
  | br9 (v : Zig.Ptr)
  | br30

def mem_Allocator_allocBytesAligned__anon_332dbb1df1a8 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p1)
      let i5 ← pure (i4 == (0 : BitVec 64))
      if i5 then (do
        pure (.ret (.ok (⟨none, 18446744073709551600⟩ : Zig.Ptr) : Except Zig.ErrName (Zig.Ptr))))
      else (do
        pure .br3)) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_332dbb1df1a8Locals mem_Allocator_allocBytesAligned__anon_332dbb1df1a8Exit) with
    | .br3 => (do
      match ← ((do
        match ← ((do
          let i11 ← pure ((p0).vtable)
          let i12 ← pure i11
          let i13 ← Zig.load (Zig.Ptr) 8 i12
          let i14 ← pure ((p0).ptr)
          let i15 ← (Zig.callC (Zig.extCall (Ext.call0 i13 i14 p1 mem_Alignment.«16» p2)))
          pure (.br10 i15)) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_332dbb1df1a8Locals mem_Allocator_allocBytesAligned__anon_332dbb1df1a8Exit) with
        | .br10 v10 => (do
          let i17 ← Zig.callRC (Zig.optPtrIsSome v10)
          if i17 then (do
            let i19 ← Zig.optPayload v10
            pure (.br9 i19))
          else (do
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Ptr)))))
        | e => pure e) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_332dbb1df1a8Locals mem_Allocator_allocBytesAligned__anon_332dbb1df1a8Exit) with
      | .br9 v9 => (do
        let i22 ← pure v9
        let i23 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
        let i24 ← pure (⟨i22, i23⟩ : Zig.Slice)
        let _i25 ← pure i24.len
        let _i26 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i24.ptr i24.len none)
        let i27 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr v9)))
        let i28 ← pure (i27 &&& (15 : BitVec 64))
        let i29 ← pure (i28 == (0 : BitVec 64))
        match ← ((do
          if i29 then (do
            pure .br30)
          else (do
            throw (.site mem_Allocator_allocBytesAligned__anon_332dbb1df1a8Locals 33 .panic))) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_332dbb1df1a8Locals mem_Allocator_allocBytesAligned__anon_332dbb1df1a8Exit) with
        | .br30 => (do
          let i35 ← Zig.callMC (Zig.checkAlign 16 v9 >>= fun _ => pure v9)
          let i36 ← pure ((.ok i35) : Except Zig.ErrName (Zig.Ptr))
          pure (.ret i36))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_332dbb1df1a8Locals mem_Allocator_allocBytesAligned__anon_332dbb1df1a8Exit).run' (default : mem_Allocator_allocBytesAligned__anon_332dbb1df1a8Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocBytesAligned__anon_332dbb1df1a8

structure mem_Allocator_allocWithSizeAndAlignment__anon_9e5db765a28cLocals where
  deriving Inhabited

inductive mem_Allocator_allocWithSizeAndAlignment__anon_9e5db765a28cExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3 (v : BitVec 64)

def mem_Allocator_allocWithSizeAndAlignment__anon_9e5db765a28c [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      let i4 ← Zig.callRC (math_mul__anon_44faaf286c79 (16 : BitVec 64) p1)
      let i5 ← pure (Zig.isNonErr i4)
      if i5 then (do
        let i7 ← Zig.callRC (Zig.unwrapPayload i4)
        pure (.br3 i7))
      else (do
        let _i9 ← Zig.callRC (Zig.unwrapErr i4)
        pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Ptr))))) : Zig.CM Tgt mem_Allocator_allocWithSizeAndAlignment__anon_9e5db765a28cLocals mem_Allocator_allocWithSizeAndAlignment__anon_9e5db765a28cExit) with
    | .br3 v3 => (do
      let i11 ← Zig.callC (mem_Allocator_allocBytesAligned__anon_332dbb1df1a8 p0 v3 p2)
      pure (.ret i11))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithSizeAndAlignment__anon_9e5db765a28cLocals mem_Allocator_allocWithSizeAndAlignment__anon_9e5db765a28cExit).run' (default : mem_Allocator_allocWithSizeAndAlignment__anon_9e5db765a28cLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithSizeAndAlignment__anon_9e5db765a28c

structure mem_absorbSentinel__anon_57d203b13763Locals where
  deriving Inhabited

inductive mem_absorbSentinel__anon_57d203b13763Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_57d203b13763 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    pure (.ret p0)) : Zig.MM mem_absorbSentinel__anon_57d203b13763Locals mem_absorbSentinel__anon_57d203b13763Exit).run' (default : mem_absorbSentinel__anon_57d203b13763Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_57d203b13763

structure mem_Allocator_free__anon_470e9043a15fLocals where
  deriving Inhabited

inductive mem_Allocator_free__anon_470e9043a15fExit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_470e9043a15f [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_57d203b13763 p1)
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
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_470e9043a15fLocals mem_Allocator_free__anon_470e9043a15fExit) with
    | .br8 => (do
      let _i15 ← pure i7.len
      let _i16 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i7.ptr i7.len none)
      let i17 ← Zig.callRC (mem_Alignment_fromByteUnits (16 : BitVec 64))
      let i18 ← Zig.callMC Zig.returnAddress
      match ← ((do
        let i20 ← pure ((p0).vtable)
        let i21 ← Zig.callMC (Zig.ptrProject i20 (·.add 24))
        let i22 ← Zig.load (Zig.Ptr) 8 i21
        let i23 ← pure ((p0).ptr)
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_470e9043a15fLocals mem_Allocator_free__anon_470e9043a15fExit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_470e9043a15fLocals mem_Allocator_free__anon_470e9043a15fExit).run' (default : mem_Allocator_free__anon_470e9043a15fLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_470e9043a15f

structure mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals where
  local21 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_reallocAdvanced__anon_734f5ab190d6Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br9 (v : Except Zig.ErrName (Zig.Slice))
  | br4
  | br27
  | br40 (v : BitVec 64)
  | br50 (v : Option (Zig.Ptr))
  | br70
  | br77
  | br48
  | br90 (v : Option (Zig.Ptr))
  | br88 (v : Zig.Ptr)
  | br116
  | br125
  | br137
  | br146
  | br163
  | br170

def mem_Allocator_reallocAdvanced__anon_734f5ab190d6 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) (p3 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s21 ← Zig.allocStack 24 8
  let e ← ((do
    match ← ((do
      let i5 ← pure p1.len
      let i6 ← pure (i5)
      let i7 ← pure (i6 == (0 : BitVec 64))
      if i7 then (do
        match ← ((do
          let i10 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_9e5db765a28c p0 p2 p3)
          match i10 with
          | .error _ => (do
            let i12 ← Zig.callRC (Zig.unwrapErr i10)
            let i13 ← pure ((.error i12) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i13))
          | .ok v11 => (do
            let i15 ← pure (v11)
            let i16 ← pure i15
            let i17 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
            let i18 ← pure (⟨i16, i17⟩ : Zig.Slice)
            let i19 ← pure ((.ok i18) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i19))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals mem_Allocator_reallocAdvanced__anon_734f5ab190d6Exit) with
        | .br9 v9 => (do
          let i21 ← pure (← get).local21
          let _i22 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i21 v9)
          let i23 ← pure (i21)
          let i24 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i23)
          pure (.ret i24))
        | e => pure e)
      else (do
        pure .br4)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals mem_Allocator_reallocAdvanced__anon_734f5ab190d6Exit) with
    | .br4 => (do
      match ← ((do
        let i28 ← pure (p2)
        let i29 ← pure (i28 == (0 : BitVec 64))
        if i29 then (do
          let _i31 ← Zig.callC (mem_Allocator_free__anon_470e9043a15f p0 p1)
          pure (.ret (.ok (⟨(⟨none, 18446744073709551600⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice) : Except Zig.ErrName (Zig.Slice))))
        else (do
          pure .br27)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals mem_Allocator_reallocAdvanced__anon_734f5ab190d6Exit) with
      | .br27 => (do
        let i34 ← Zig.callMC (mem_absorbSentinel__anon_57d203b13763 p1)
        let i35 ← pure i34.ptr
        let i36 ← pure i34.len
        let i37 ← Zig.mul false i36 (16 : BitVec 64) (safe := false)
        let i38 ← pure (i35)
        let i39 ← pure (⟨i38, i37⟩ : Zig.Slice)
        match ← ((do
          let i41 ← Zig.callRC (math_mul__anon_44faaf286c79 (16 : BitVec 64) p2)
          let i42 ← pure (Zig.isNonErr i41)
          if i42 then (do
            let i44 ← Zig.callRC (Zig.unwrapPayload i41)
            pure (.br40 i44))
          else (do
            let _i46 ← Zig.callRC (Zig.unwrapErr i41)
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice))))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals mem_Allocator_reallocAdvanced__anon_734f5ab190d6Exit) with
        | .br40 v40 => (do
          match ← ((do
            let i49 ← Zig.callRC (mem_Alignment_fromByteUnits (16 : BitVec 64))
            match ← ((do
              let i51 ← pure ((p0).vtable)
              let i52 ← Zig.callMC (Zig.ptrProject i51 (·.add 16))
              let i53 ← Zig.load (Zig.Ptr) 8 i52
              let i54 ← pure ((p0).ptr)
              let i55 ← (Zig.callC (Zig.extCall (Ext.call1 i53 i54 i39 i49 v40 p3)))
              pure (.br50 i55)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals mem_Allocator_reallocAdvanced__anon_734f5ab190d6Exit) with
            | .br50 v50 => (do
              let i57 ← Zig.callRC (Zig.optPtrIsSome v50)
              if i57 then (do
                let i59 ← Zig.optPayload v50
                let i60 ← pure i59
                let i61 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                let i62 ← pure (⟨i60, i61⟩ : Zig.Slice)
                let i63 ← pure i62.ptr
                let i64 ← pure i62.len
                let i65 ← pure (i64 == (0 : BitVec 64))
                let i66 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i63)))
                let i67 ← pure (i66 &&& (15 : BitVec 64))
                let i68 ← pure (i67 == (0 : BitVec 64))
                let i69 ← pure (i65 || i68)
                match ← ((do
                  if i69 then (do
                    pure .br70)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals 73 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals mem_Allocator_reallocAdvanced__anon_734f5ab190d6Exit) with
                | .br70 => (do
                  let i75 ← Zig.rem false i64 (16 : BitVec 64)
                  let i76 ← pure (i75 == (0 : BitVec 64))
                  match ← ((do
                    if i76 then (do
                      pure .br77)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals 80 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals mem_Allocator_reallocAdvanced__anon_734f5ab190d6Exit) with
                  | .br77 => (do
                    let i82 ← Zig.divExact false i64 (16 : BitVec 64)
                    let i83 ← Zig.callMC (Zig.checkAlign 16 i63 >>= fun _ => pure i63)
                    let i84 ← pure (⟨i83, i82⟩ : Zig.Slice)
                    let i85 ← pure ((.ok i84) : Except Zig.ErrName (Zig.Slice))
                    pure (.ret i85))
                  | e => pure e)
                | e => pure e)
              else (do
                pure .br48))
            | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals mem_Allocator_reallocAdvanced__anon_734f5ab190d6Exit) with
          | .br48 => (do
            match ← ((do
              let i89 ← Zig.callRC (mem_Alignment_fromByteUnits (16 : BitVec 64))
              match ← ((do
                let i91 ← pure ((p0).vtable)
                let i92 ← pure i91
                let i93 ← Zig.load (Zig.Ptr) 8 i92
                let i94 ← pure ((p0).ptr)
                let i95 ← (Zig.callC (Zig.extCall (Ext.call0 i93 i94 v40 i89 p3)))
                pure (.br90 i95)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals mem_Allocator_reallocAdvanced__anon_734f5ab190d6Exit) with
              | .br90 v90 => (do
                let i97 ← Zig.callRC (Zig.optPtrIsSome v90)
                if i97 then (do
                  let i99 ← Zig.optPayload v90
                  pure (.br88 i99))
                else (do
                  pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice)))))
              | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals mem_Allocator_reallocAdvanced__anon_734f5ab190d6Exit) with
            | .br88 v88 => (do
              let i102 ← pure i39.len
              let i103 ← pure (v40)
              let i104 ← pure (i102)
              let i105 ← pure (Zig.min false i103 i104)
              let i106 ← pure v88
              let i107 ← pure (i105)
              let i108 ← Zig.sub false i107 (0 : BitVec 64) (safe := false)
              let i109 ← pure (⟨i106, i108⟩ : Zig.Slice)
              let i110 ← pure i39.ptr
              let i111 ← pure i110
              let i112 ← pure (i105)
              let i113 ← Zig.sub false i112 (0 : BitVec 64) (safe := false)
              let i114 ← pure i39.len
              let i115 ← pure (Zig.le false i112 i114)
              match ← ((do
                if i115 then (do
                  pure .br116)
                else (do
                  throw (.site mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals 119 .outOfBounds))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals mem_Allocator_reallocAdvanced__anon_734f5ab190d6Exit) with
              | .br116 => (do
                let i121 ← Zig.callMC (Zig.checkSliceEnd i39.len (0 : BitVec 64) i113 0 >>= fun _ => pure (⟨i111, i113⟩ : Zig.Slice))
                let i122 ← pure i109.len
                let i123 ← pure i121.len
                let i124 ← pure (i122 == i123)
                match ← ((do
                  if i124 then (do
                    pure .br125)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals 128 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals mem_Allocator_reallocAdvanced__anon_734f5ab190d6Exit) with
                | .br125 => (do
                  let i130 ← pure i121.ptr
                  let i131 ← pure i109.ptr
                  let i132 ← Zig.callMC (Zig.ptrProject i130 (·.elem 1 i122))
                  let i133 ← Zig.callMC (Zig.ptrProject i131 (·.elem 1 i122))
                  let i134 ← Zig.callMC (Zig.ptrLe i132 i131)
                  let i135 ← Zig.callMC (Zig.ptrLe i133 i130)
                  let i136 ← pure (i134 || i135)
                  match ← ((do
                    if i136 then (do
                      pure .br137)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals 140 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals mem_Allocator_reallocAdvanced__anon_734f5ab190d6Exit) with
                  | .br137 => (do
                    let _i142 ← Zig.callMC (Zig.memcpy 1 1 1 i109.ptr i130 i109.len i121.len)
                    let _i143 ← pure i39.len
                    let _i144 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i39.ptr i39.len none)
                    let i145 ← Zig.callRC (mem_Alignment_fromByteUnits (16 : BitVec 64))
                    match ← ((do
                      let i147 ← pure ((p0).vtable)
                      let i148 ← Zig.callMC (Zig.ptrProject i147 (·.add 24))
                      let i149 ← Zig.load (Zig.Ptr) 8 i148
                      let i150 ← pure ((p0).ptr)
                      let _i151 ← (Zig.callC (Zig.extCall (Ext.call2 i149 i150 i39 i145 p3)))
                      pure .br146) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals mem_Allocator_reallocAdvanced__anon_734f5ab190d6Exit) with
                    | .br146 => (do
                      let i153 ← pure v88
                      let i154 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                      let i155 ← pure (⟨i153, i154⟩ : Zig.Slice)
                      let i156 ← pure i155.ptr
                      let i157 ← pure i155.len
                      let i158 ← pure (i157 == (0 : BitVec 64))
                      let i159 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i156)))
                      let i160 ← pure (i159 &&& (15 : BitVec 64))
                      let i161 ← pure (i160 == (0 : BitVec 64))
                      let i162 ← pure (i158 || i161)
                      match ← ((do
                        if i162 then (do
                          pure .br163)
                        else (do
                          throw (.site mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals 166 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals mem_Allocator_reallocAdvanced__anon_734f5ab190d6Exit) with
                      | .br163 => (do
                        let i168 ← Zig.rem false i157 (16 : BitVec 64)
                        let i169 ← pure (i168 == (0 : BitVec 64))
                        match ← ((do
                          if i169 then (do
                            pure .br170)
                          else (do
                            throw (.site mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals 173 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals mem_Allocator_reallocAdvanced__anon_734f5ab190d6Exit) with
                        | .br170 => (do
                          let i175 ← Zig.divExact false i157 (16 : BitVec 64)
                          let i176 ← Zig.callMC (Zig.checkAlign 16 i156 >>= fun _ => pure i156)
                          let i177 ← pure (⟨i176, i175⟩ : Zig.Slice)
                          let i178 ← pure ((.ok i177) : Except Zig.ErrName (Zig.Slice))
                          pure (.ret i178))
                        | e => pure e)
                      | e => pure e)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals mem_Allocator_reallocAdvanced__anon_734f5ab190d6Exit).run' { (default : mem_Allocator_reallocAdvanced__anon_734f5ab190d6Locals) with local21 := s21 }
  Zig.free s21
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_reallocAdvanced__anon_734f5ab190d6

structure mem_Allocator_realloc__anon_dbf165fdbc9eLocals where
  deriving Inhabited

inductive mem_Allocator_realloc__anon_dbf165fdbc9eExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_realloc__anon_dbf165fdbc9e [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.callMC Zig.returnAddress
    let i4 ← Zig.callC (mem_Allocator_reallocAdvanced__anon_734f5ab190d6 p0 p1 p2 i3)
    pure (.ret i4)) : Zig.CM Tgt mem_Allocator_realloc__anon_dbf165fdbc9eLocals mem_Allocator_realloc__anon_dbf165fdbc9eExit).run' (default : mem_Allocator_realloc__anon_dbf165fdbc9eLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_realloc__anon_dbf165fdbc9e

structure Buf_i128_16__1_appendLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_i128_16__1_appendExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br27
  | br39
  | br55
  | br63

def Buf_i128_16__1_append [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 128) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i15 ← pure (((← get).local3).len)
    let i16 ← Zig.add false i15 (2 : BitVec 64)
    let i17 ← Zig.callC (mem_Allocator_realloc__anon_dbf165fdbc9e p0 i13 i16)
    match i17 with
    | .error _ => (do
      let i19 ← Zig.callRC (Zig.unwrapErr i17)
      let i20 ← pure (i19)
      let i21 ← pure ((.error i20) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i21))
    | .ok v18 => (do
      let i24 ← pure (((← get).local3).len)
      let i25 ← pure v18.len
      let i26 ← pure (Zig.lt false i24 i25)
      match ← ((do
        if i26 then (do
          pure .br27)
        else (do
          throw (.site Buf_i128_16__1_appendLocals 30 .outOfBounds))) : Zig.CM Tgt Buf_i128_16__1_appendLocals Buf_i128_16__1_appendExit) with
      | .br27 => (do
        let i32 ← Zig.callMC (Zig.checkIndex v18.len i24) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 16 i24))
        let _i33 ← Zig.store (α := BitVec 128) 16 i32 p2
        let i35 ← pure (((← get).local3).len)
        let i36 ← Zig.add false i35 (1 : BitVec 64)
        let i37 ← pure v18.len
        let i38 ← pure (Zig.lt false i36 i37)
        match ← ((do
          if i38 then (do
            pure .br39)
          else (do
            throw (.site Buf_i128_16__1_appendLocals 42 .outOfBounds))) : Zig.CM Tgt Buf_i128_16__1_appendLocals Buf_i128_16__1_appendExit) with
        | .br39 => (do
          let i44 ← Zig.callMC (Zig.checkIndex v18.len i36) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 16 i36))
          let _i45 ← Zig.store (α := BitVec 128) 16 i44 (-(1 : BitVec 128))
          let i47 ← pure (((← get).local3).len)
          let i48 ← Zig.add false i47 (1 : BitVec 64)
          let i49 ← pure v18.ptr
          let i50 ← pure i49
          let i51 ← Zig.sub false i48 (0 : BitVec 64) (safe := false)
          let i52 ← pure v18.len
          let i53 ← Zig.add false i48 (1 : BitVec 64)
          let i54 ← pure (Zig.le false i53 i52)
          match ← ((do
            if i54 then (do
              pure .br55)
            else (do
              throw (.site Buf_i128_16__1_appendLocals 58 .outOfBounds))) : Zig.CM Tgt Buf_i128_16__1_appendLocals Buf_i128_16__1_appendExit) with
          | .br55 => (do
            let i60 ← Zig.callMC (Zig.checkSliceEnd v18.len (0 : BitVec 64) i51 1 >>= fun _ => pure (⟨i50, i51⟩ : Zig.Slice))
            let i61 ← Zig.callMC (Zig.checkSentinelIndex i60.len i51 >>= fun _ => Zig.load (BitVec 128) 16 (i60.ptr.elem 16 i51))
            let i62 ← pure ((-(1 : BitVec 128)) == i61)
            match ← ((do
              if i62 then (do
                pure .br63)
              else (do
                throw (.site Buf_i128_16__1_appendLocals 66 .panic))) : Zig.CM Tgt Buf_i128_16__1_appendLocals Buf_i128_16__1_appendExit) with
            | .br63 => (do
              let i68 ← pure ((.ok i60) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i68))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_i128_16__1_appendLocals Buf_i128_16__1_appendExit).run' (default : Buf_i128_16__1_appendLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_i128_16__1_append

structure mem_Allocator_allocWithOptionsRetAddr__anon_9687ab7a510fLocals where
  deriving Inhabited

inductive mem_Allocator_allocWithOptionsRetAddr__anon_9687ab7a510fExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br4 (v : Except Zig.ErrName (Zig.Slice))
  | br22
  | br35
  | br43

def mem_Allocator_allocWithOptionsRetAddr__anon_9687ab7a510f [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.add false p1 (1 : BitVec 64)
    match ← ((do
      let i5 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_9e5db765a28c p0 i3 p2)
      match i5 with
      | .error _ => (do
        let i7 ← Zig.callRC (Zig.unwrapErr i5)
        let i8 ← pure ((.error i7) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i8))
      | .ok v6 => (do
        let i10 ← pure (v6)
        let i11 ← pure i10
        let i12 ← Zig.sub false i3 (0 : BitVec 64) (safe := false)
        let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
        let i14 ← pure ((.ok i13) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i14))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_9687ab7a510fLocals mem_Allocator_allocWithOptionsRetAddr__anon_9687ab7a510fExit) with
    | .br4 v4 => (do
      match v4 with
      | .error _ => (do
        let i17 ← Zig.callRC (Zig.unwrapErr v4)
        let i18 ← pure ((.error i17) : Except Zig.ErrName (Zig.Slice))
        pure (.ret i18))
      | .ok v16 => (do
        let i20 ← pure v16.len
        let i21 ← pure (Zig.lt false p1 i20)
        match ← ((do
          if i21 then (do
            pure .br22)
          else (do
            throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_9687ab7a510fLocals 25 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_9687ab7a510fLocals mem_Allocator_allocWithOptionsRetAddr__anon_9687ab7a510fExit) with
        | .br22 => (do
          let i27 ← Zig.callMC (Zig.checkIndex v16.len p1) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 16 p1))
          let _i28 ← Zig.store (α := BitVec 128) 16 i27 (-(1 : BitVec 128))
          let i29 ← pure v16.ptr
          let i30 ← pure i29
          let i31 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
          let i32 ← pure v16.len
          let i33 ← Zig.add false p1 (1 : BitVec 64)
          let i34 ← pure (Zig.le false i33 i32)
          match ← ((do
            if i34 then (do
              pure .br35)
            else (do
              throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_9687ab7a510fLocals 38 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_9687ab7a510fLocals mem_Allocator_allocWithOptionsRetAddr__anon_9687ab7a510fExit) with
          | .br35 => (do
            let i40 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i31 1 >>= fun _ => pure (⟨i30, i31⟩ : Zig.Slice))
            let i41 ← Zig.callMC (Zig.checkSentinelIndex i40.len i31 >>= fun _ => Zig.load (BitVec 128) 16 (i40.ptr.elem 16 i31))
            let i42 ← pure ((-(1 : BitVec 128)) == i41)
            match ← ((do
              if i42 then (do
                pure .br43)
              else (do
                throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_9687ab7a510fLocals 46 .panic))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_9687ab7a510fLocals mem_Allocator_allocWithOptionsRetAddr__anon_9687ab7a510fExit) with
            | .br43 => (do
              let i48 ← pure ((.ok i40) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i48))
            | e => pure e)
          | e => pure e)
        | e => pure e))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_9687ab7a510fLocals mem_Allocator_allocWithOptionsRetAddr__anon_9687ab7a510fExit).run' (default : mem_Allocator_allocWithOptionsRetAddr__anon_9687ab7a510fLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithOptionsRetAddr__anon_9687ab7a510f

structure mem_Allocator_allocSentinel__anon_6dc476cf086eLocals where
  local4 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_allocSentinel__anon_6dc476cf086eExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_allocSentinel__anon_6dc476cf086e [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s4 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    let i3 ← Zig.callC (mem_Allocator_allocWithOptionsRetAddr__anon_9687ab7a510f p0 p1 i2)
    let i4 ← pure (← get).local4
    let _i5 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i4 i3)
    let i6 ← pure (i4)
    let i7 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i6)
    pure (.ret i7)) : Zig.CM Tgt mem_Allocator_allocSentinel__anon_6dc476cf086eLocals mem_Allocator_allocSentinel__anon_6dc476cf086eExit).run' { (default : mem_Allocator_allocSentinel__anon_6dc476cf086eLocals) with local4 := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_allocSentinel__anon_6dc476cf086e

structure Buf_i128_16__1_makeLocals where
  deriving Inhabited

inductive Buf_i128_16__1_makeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def Buf_i128_16__1_make [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_allocSentinel__anon_6dc476cf086e p0 p1)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt Buf_i128_16__1_makeLocals Buf_i128_16__1_makeExit).run' (default : Buf_i128_16__1_makeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Buf_i128_16__1_make

structure mem_absorbSentinel__anon_3b4073a851e8Locals where
  local1 : Zig.Slice
  deriving Inhabited

inductive mem_absorbSentinel__anon_3b4073a851e8Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_3b4073a851e8 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i6 ← pure (((← get).local1).len)
    let i7 ← Zig.add false i6 (1 : BitVec 64)
    let i8 ← pure (((← get).local1).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM mem_absorbSentinel__anon_3b4073a851e8Locals mem_absorbSentinel__anon_3b4073a851e8Exit).run' (default : mem_absorbSentinel__anon_3b4073a851e8Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_3b4073a851e8

structure mem_Allocator_free__anon_d0b1b8e98e08Locals where
  deriving Inhabited

inductive mem_Allocator_free__anon_d0b1b8e98e08Exit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_d0b1b8e98e08 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_3b4073a851e8 p1)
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
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_d0b1b8e98e08Locals mem_Allocator_free__anon_d0b1b8e98e08Exit) with
    | .br8 => (do
      let _i15 ← pure i7.len
      let _i16 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i7.ptr i7.len none)
      let i17 ← Zig.callRC (mem_Alignment_fromByteUnits (16 : BitVec 64))
      let i18 ← Zig.callMC Zig.returnAddress
      match ← ((do
        let i20 ← pure ((p0).vtable)
        let i21 ← Zig.callMC (Zig.ptrProject i20 (·.add 24))
        let i22 ← Zig.load (Zig.Ptr) 8 i21
        let i23 ← pure ((p0).ptr)
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_d0b1b8e98e08Locals mem_Allocator_free__anon_d0b1b8e98e08Exit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_d0b1b8e98e08Locals mem_Allocator_free__anon_d0b1b8e98e08Exit).run' (default : mem_Allocator_free__anon_d0b1b8e98e08Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_d0b1b8e98e08

structure Buf_i128_16__1_releaseLocals where
  deriving Inhabited

inductive Buf_i128_16__1_releaseExit where
  | ret

def Buf_i128_16__1_release [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← Zig.callC (mem_Allocator_free__anon_d0b1b8e98e08 p0 p1)
    pure .ret) : Zig.CM Tgt Buf_i128_16__1_releaseLocals Buf_i128_16__1_releaseExit).run' (default : Buf_i128_16__1_releaseLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Buf_i128_16__1_release

structure Buf_i128_16__1_resizeLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_i128_16__1_resizeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br23
  | br36
  | br44

def Buf_i128_16__1_resize [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i14 ← Zig.add false p2 (1 : BitVec 64)
    let i15 ← Zig.callC (mem_Allocator_realloc__anon_dbf165fdbc9e p0 i13 i14)
    match i15 with
    | .error _ => (do
      let i17 ← Zig.callRC (Zig.unwrapErr i15)
      let i18 ← pure (i17)
      let i19 ← pure ((.error i18) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i19))
    | .ok v16 => (do
      let i21 ← pure v16.len
      let i22 ← pure (Zig.lt false p2 i21)
      match ← ((do
        if i22 then (do
          pure .br23)
        else (do
          throw (.site Buf_i128_16__1_resizeLocals 26 .outOfBounds))) : Zig.CM Tgt Buf_i128_16__1_resizeLocals Buf_i128_16__1_resizeExit) with
      | .br23 => (do
        let i28 ← Zig.callMC (Zig.checkIndex v16.len p2) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 16 p2))
        let _i29 ← Zig.store (α := BitVec 128) 16 i28 (-(1 : BitVec 128))
        let i30 ← pure v16.ptr
        let i31 ← pure i30
        let i32 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
        let i33 ← pure v16.len
        let i34 ← Zig.add false p2 (1 : BitVec 64)
        let i35 ← pure (Zig.le false i34 i33)
        match ← ((do
          if i35 then (do
            pure .br36)
          else (do
            throw (.site Buf_i128_16__1_resizeLocals 39 .outOfBounds))) : Zig.CM Tgt Buf_i128_16__1_resizeLocals Buf_i128_16__1_resizeExit) with
        | .br36 => (do
          let i41 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i32 1 >>= fun _ => pure (⟨i31, i32⟩ : Zig.Slice))
          let i42 ← Zig.callMC (Zig.checkSentinelIndex i41.len i32 >>= fun _ => Zig.load (BitVec 128) 16 (i41.ptr.elem 16 i32))
          let i43 ← pure ((-(1 : BitVec 128)) == i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site Buf_i128_16__1_resizeLocals 47 .panic))) : Zig.CM Tgt Buf_i128_16__1_resizeLocals Buf_i128_16__1_resizeExit) with
          | .br44 => (do
            let i49 ← pure ((.ok i41) : Except Zig.ErrName (Zig.Slice))
            pure (.ret i49))
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_i128_16__1_resizeLocals Buf_i128_16__1_resizeExit).run' (default : Buf_i128_16__1_resizeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_i128_16__1_resize

structure mem_Allocator_allocBytesAligned__anon_99a2f0789fbdLocals where
  deriving Inhabited

inductive mem_Allocator_allocBytesAligned__anon_99a2f0789fbdExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3
  | br10 (v : Option (Zig.Ptr))
  | br9 (v : Zig.Ptr)
  | br30

def mem_Allocator_allocBytesAligned__anon_99a2f0789fbd [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p1)
      let i5 ← pure (i4 == (0 : BitVec 64))
      if i5 then (do
        pure (.ret (.ok (⟨none, 18446744073709551614⟩ : Zig.Ptr) : Except Zig.ErrName (Zig.Ptr))))
      else (do
        pure .br3)) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_99a2f0789fbdLocals mem_Allocator_allocBytesAligned__anon_99a2f0789fbdExit) with
    | .br3 => (do
      match ← ((do
        match ← ((do
          let i11 ← pure ((p0).vtable)
          let i12 ← pure i11
          let i13 ← Zig.load (Zig.Ptr) 8 i12
          let i14 ← pure ((p0).ptr)
          let i15 ← (Zig.callC (Zig.extCall (Ext.call0 i13 i14 p1 mem_Alignment.«2» p2)))
          pure (.br10 i15)) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_99a2f0789fbdLocals mem_Allocator_allocBytesAligned__anon_99a2f0789fbdExit) with
        | .br10 v10 => (do
          let i17 ← Zig.callRC (Zig.optPtrIsSome v10)
          if i17 then (do
            let i19 ← Zig.optPayload v10
            pure (.br9 i19))
          else (do
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Ptr)))))
        | e => pure e) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_99a2f0789fbdLocals mem_Allocator_allocBytesAligned__anon_99a2f0789fbdExit) with
      | .br9 v9 => (do
        let i22 ← pure v9
        let i23 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
        let i24 ← pure (⟨i22, i23⟩ : Zig.Slice)
        let _i25 ← pure i24.len
        let _i26 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i24.ptr i24.len none)
        let i27 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr v9)))
        let i28 ← pure (i27 &&& (1 : BitVec 64))
        let i29 ← pure (i28 == (0 : BitVec 64))
        match ← ((do
          if i29 then (do
            pure .br30)
          else (do
            throw (.site mem_Allocator_allocBytesAligned__anon_99a2f0789fbdLocals 33 .panic))) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_99a2f0789fbdLocals mem_Allocator_allocBytesAligned__anon_99a2f0789fbdExit) with
        | .br30 => (do
          let i35 ← Zig.callMC (Zig.checkAlign 2 v9 >>= fun _ => pure v9)
          let i36 ← pure ((.ok i35) : Except Zig.ErrName (Zig.Ptr))
          pure (.ret i36))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_99a2f0789fbdLocals mem_Allocator_allocBytesAligned__anon_99a2f0789fbdExit).run' (default : mem_Allocator_allocBytesAligned__anon_99a2f0789fbdLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocBytesAligned__anon_99a2f0789fbd

structure mem_Allocator_allocWithSizeAndAlignment__anon_e3d53c154a1bLocals where
  deriving Inhabited

inductive mem_Allocator_allocWithSizeAndAlignment__anon_e3d53c154a1bExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3 (v : BitVec 64)

def mem_Allocator_allocWithSizeAndAlignment__anon_e3d53c154a1b [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      let i4 ← Zig.callRC (math_mul__anon_44faaf286c79 (2 : BitVec 64) p1)
      let i5 ← pure (Zig.isNonErr i4)
      if i5 then (do
        let i7 ← Zig.callRC (Zig.unwrapPayload i4)
        pure (.br3 i7))
      else (do
        let _i9 ← Zig.callRC (Zig.unwrapErr i4)
        pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Ptr))))) : Zig.CM Tgt mem_Allocator_allocWithSizeAndAlignment__anon_e3d53c154a1bLocals mem_Allocator_allocWithSizeAndAlignment__anon_e3d53c154a1bExit) with
    | .br3 v3 => (do
      let i11 ← Zig.callC (mem_Allocator_allocBytesAligned__anon_99a2f0789fbd p0 v3 p2)
      pure (.ret i11))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithSizeAndAlignment__anon_e3d53c154a1bLocals mem_Allocator_allocWithSizeAndAlignment__anon_e3d53c154a1bExit).run' (default : mem_Allocator_allocWithSizeAndAlignment__anon_e3d53c154a1bLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithSizeAndAlignment__anon_e3d53c154a1b

structure mem_absorbSentinel__anon_8d07b4618440Locals where
  deriving Inhabited

inductive mem_absorbSentinel__anon_8d07b4618440Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_8d07b4618440 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    pure (.ret p0)) : Zig.MM mem_absorbSentinel__anon_8d07b4618440Locals mem_absorbSentinel__anon_8d07b4618440Exit).run' (default : mem_absorbSentinel__anon_8d07b4618440Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_8d07b4618440

structure mem_Allocator_free__anon_9db5f86be5f2Locals where
  deriving Inhabited

inductive mem_Allocator_free__anon_9db5f86be5f2Exit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_9db5f86be5f2 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_8d07b4618440 p1)
    let i3 ← pure i2.ptr
    let i4 ← pure i2.len
    let i5 ← Zig.mul false i4 (2 : BitVec 64) (safe := false)
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, i5⟩ : Zig.Slice)
    match ← ((do
      let i9 ← pure i7.len
      let i10 ← pure (i9)
      let i11 ← pure (i10 == (0 : BitVec 64))
      if i11 then (do
        pure .ret)
      else (do
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_9db5f86be5f2Locals mem_Allocator_free__anon_9db5f86be5f2Exit) with
    | .br8 => (do
      let _i15 ← pure i7.len
      let _i16 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i7.ptr i7.len none)
      let i17 ← Zig.callRC (mem_Alignment_fromByteUnits (2 : BitVec 64))
      let i18 ← Zig.callMC Zig.returnAddress
      match ← ((do
        let i20 ← pure ((p0).vtable)
        let i21 ← Zig.callMC (Zig.ptrProject i20 (·.add 24))
        let i22 ← Zig.load (Zig.Ptr) 8 i21
        let i23 ← pure ((p0).ptr)
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_9db5f86be5f2Locals mem_Allocator_free__anon_9db5f86be5f2Exit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_9db5f86be5f2Locals mem_Allocator_free__anon_9db5f86be5f2Exit).run' (default : mem_Allocator_free__anon_9db5f86be5f2Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_9db5f86be5f2

structure mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals where
  local21 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br9 (v : Except Zig.ErrName (Zig.Slice))
  | br4
  | br27
  | br40 (v : BitVec 64)
  | br50 (v : Option (Zig.Ptr))
  | br70
  | br77
  | br48
  | br90 (v : Option (Zig.Ptr))
  | br88 (v : Zig.Ptr)
  | br116
  | br125
  | br137
  | br146
  | br163
  | br170

def mem_Allocator_reallocAdvanced__anon_2fa18b5dd269 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) (p3 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s21 ← Zig.allocStack 24 8
  let e ← ((do
    match ← ((do
      let i5 ← pure p1.len
      let i6 ← pure (i5)
      let i7 ← pure (i6 == (0 : BitVec 64))
      if i7 then (do
        match ← ((do
          let i10 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_e3d53c154a1b p0 p2 p3)
          match i10 with
          | .error _ => (do
            let i12 ← Zig.callRC (Zig.unwrapErr i10)
            let i13 ← pure ((.error i12) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i13))
          | .ok v11 => (do
            let i15 ← pure (v11)
            let i16 ← pure i15
            let i17 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
            let i18 ← pure (⟨i16, i17⟩ : Zig.Slice)
            let i19 ← pure ((.ok i18) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i19))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Exit) with
        | .br9 v9 => (do
          let i21 ← pure (← get).local21
          let _i22 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i21 v9)
          let i23 ← pure (i21)
          let i24 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i23)
          pure (.ret i24))
        | e => pure e)
      else (do
        pure .br4)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Exit) with
    | .br4 => (do
      match ← ((do
        let i28 ← pure (p2)
        let i29 ← pure (i28 == (0 : BitVec 64))
        if i29 then (do
          let _i31 ← Zig.callC (mem_Allocator_free__anon_9db5f86be5f2 p0 p1)
          pure (.ret (.ok (⟨(⟨none, 18446744073709551614⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice) : Except Zig.ErrName (Zig.Slice))))
        else (do
          pure .br27)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Exit) with
      | .br27 => (do
        let i34 ← Zig.callMC (mem_absorbSentinel__anon_8d07b4618440 p1)
        let i35 ← pure i34.ptr
        let i36 ← pure i34.len
        let i37 ← Zig.mul false i36 (2 : BitVec 64) (safe := false)
        let i38 ← pure (i35)
        let i39 ← pure (⟨i38, i37⟩ : Zig.Slice)
        match ← ((do
          let i41 ← Zig.callRC (math_mul__anon_44faaf286c79 (2 : BitVec 64) p2)
          let i42 ← pure (Zig.isNonErr i41)
          if i42 then (do
            let i44 ← Zig.callRC (Zig.unwrapPayload i41)
            pure (.br40 i44))
          else (do
            let _i46 ← Zig.callRC (Zig.unwrapErr i41)
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice))))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Exit) with
        | .br40 v40 => (do
          match ← ((do
            let i49 ← Zig.callRC (mem_Alignment_fromByteUnits (2 : BitVec 64))
            match ← ((do
              let i51 ← pure ((p0).vtable)
              let i52 ← Zig.callMC (Zig.ptrProject i51 (·.add 16))
              let i53 ← Zig.load (Zig.Ptr) 8 i52
              let i54 ← pure ((p0).ptr)
              let i55 ← (Zig.callC (Zig.extCall (Ext.call1 i53 i54 i39 i49 v40 p3)))
              pure (.br50 i55)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Exit) with
            | .br50 v50 => (do
              let i57 ← Zig.callRC (Zig.optPtrIsSome v50)
              if i57 then (do
                let i59 ← Zig.optPayload v50
                let i60 ← pure i59
                let i61 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                let i62 ← pure (⟨i60, i61⟩ : Zig.Slice)
                let i63 ← pure i62.ptr
                let i64 ← pure i62.len
                let i65 ← pure (i64 == (0 : BitVec 64))
                let i66 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i63)))
                let i67 ← pure (i66 &&& (1 : BitVec 64))
                let i68 ← pure (i67 == (0 : BitVec 64))
                let i69 ← pure (i65 || i68)
                match ← ((do
                  if i69 then (do
                    pure .br70)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals 73 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Exit) with
                | .br70 => (do
                  let i75 ← Zig.rem false i64 (2 : BitVec 64)
                  let i76 ← pure (i75 == (0 : BitVec 64))
                  match ← ((do
                    if i76 then (do
                      pure .br77)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals 80 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Exit) with
                  | .br77 => (do
                    let i82 ← Zig.divExact false i64 (2 : BitVec 64)
                    let i83 ← Zig.callMC (Zig.checkAlign 2 i63 >>= fun _ => pure i63)
                    let i84 ← pure (⟨i83, i82⟩ : Zig.Slice)
                    let i85 ← pure ((.ok i84) : Except Zig.ErrName (Zig.Slice))
                    pure (.ret i85))
                  | e => pure e)
                | e => pure e)
              else (do
                pure .br48))
            | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Exit) with
          | .br48 => (do
            match ← ((do
              let i89 ← Zig.callRC (mem_Alignment_fromByteUnits (2 : BitVec 64))
              match ← ((do
                let i91 ← pure ((p0).vtable)
                let i92 ← pure i91
                let i93 ← Zig.load (Zig.Ptr) 8 i92
                let i94 ← pure ((p0).ptr)
                let i95 ← (Zig.callC (Zig.extCall (Ext.call0 i93 i94 v40 i89 p3)))
                pure (.br90 i95)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Exit) with
              | .br90 v90 => (do
                let i97 ← Zig.callRC (Zig.optPtrIsSome v90)
                if i97 then (do
                  let i99 ← Zig.optPayload v90
                  pure (.br88 i99))
                else (do
                  pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice)))))
              | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Exit) with
            | .br88 v88 => (do
              let i102 ← pure i39.len
              let i103 ← pure (v40)
              let i104 ← pure (i102)
              let i105 ← pure (Zig.min false i103 i104)
              let i106 ← pure v88
              let i107 ← pure (i105)
              let i108 ← Zig.sub false i107 (0 : BitVec 64) (safe := false)
              let i109 ← pure (⟨i106, i108⟩ : Zig.Slice)
              let i110 ← pure i39.ptr
              let i111 ← pure i110
              let i112 ← pure (i105)
              let i113 ← Zig.sub false i112 (0 : BitVec 64) (safe := false)
              let i114 ← pure i39.len
              let i115 ← pure (Zig.le false i112 i114)
              match ← ((do
                if i115 then (do
                  pure .br116)
                else (do
                  throw (.site mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals 119 .outOfBounds))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Exit) with
              | .br116 => (do
                let i121 ← Zig.callMC (Zig.checkSliceEnd i39.len (0 : BitVec 64) i113 0 >>= fun _ => pure (⟨i111, i113⟩ : Zig.Slice))
                let i122 ← pure i109.len
                let i123 ← pure i121.len
                let i124 ← pure (i122 == i123)
                match ← ((do
                  if i124 then (do
                    pure .br125)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals 128 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Exit) with
                | .br125 => (do
                  let i130 ← pure i121.ptr
                  let i131 ← pure i109.ptr
                  let i132 ← Zig.callMC (Zig.ptrProject i130 (·.elem 1 i122))
                  let i133 ← Zig.callMC (Zig.ptrProject i131 (·.elem 1 i122))
                  let i134 ← Zig.callMC (Zig.ptrLe i132 i131)
                  let i135 ← Zig.callMC (Zig.ptrLe i133 i130)
                  let i136 ← pure (i134 || i135)
                  match ← ((do
                    if i136 then (do
                      pure .br137)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals 140 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Exit) with
                  | .br137 => (do
                    let _i142 ← Zig.callMC (Zig.memcpy 1 1 1 i109.ptr i130 i109.len i121.len)
                    let _i143 ← pure i39.len
                    let _i144 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i39.ptr i39.len none)
                    let i145 ← Zig.callRC (mem_Alignment_fromByteUnits (2 : BitVec 64))
                    match ← ((do
                      let i147 ← pure ((p0).vtable)
                      let i148 ← Zig.callMC (Zig.ptrProject i147 (·.add 24))
                      let i149 ← Zig.load (Zig.Ptr) 8 i148
                      let i150 ← pure ((p0).ptr)
                      let _i151 ← (Zig.callC (Zig.extCall (Ext.call2 i149 i150 i39 i145 p3)))
                      pure .br146) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Exit) with
                    | .br146 => (do
                      let i153 ← pure v88
                      let i154 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                      let i155 ← pure (⟨i153, i154⟩ : Zig.Slice)
                      let i156 ← pure i155.ptr
                      let i157 ← pure i155.len
                      let i158 ← pure (i157 == (0 : BitVec 64))
                      let i159 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i156)))
                      let i160 ← pure (i159 &&& (1 : BitVec 64))
                      let i161 ← pure (i160 == (0 : BitVec 64))
                      let i162 ← pure (i158 || i161)
                      match ← ((do
                        if i162 then (do
                          pure .br163)
                        else (do
                          throw (.site mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals 166 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Exit) with
                      | .br163 => (do
                        let i168 ← Zig.rem false i157 (2 : BitVec 64)
                        let i169 ← pure (i168 == (0 : BitVec 64))
                        match ← ((do
                          if i169 then (do
                            pure .br170)
                          else (do
                            throw (.site mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals 173 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Exit) with
                        | .br170 => (do
                          let i175 ← Zig.divExact false i157 (2 : BitVec 64)
                          let i176 ← Zig.callMC (Zig.checkAlign 2 i156 >>= fun _ => pure i156)
                          let i177 ← pure (⟨i176, i175⟩ : Zig.Slice)
                          let i178 ← pure ((.ok i177) : Except Zig.ErrName (Zig.Slice))
                          pure (.ret i178))
                        | e => pure e)
                      | e => pure e)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Exit).run' { (default : mem_Allocator_reallocAdvanced__anon_2fa18b5dd269Locals) with local21 := s21 }
  Zig.free s21
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_reallocAdvanced__anon_2fa18b5dd269

structure mem_Allocator_realloc__anon_a050deda60a2Locals where
  deriving Inhabited

inductive mem_Allocator_realloc__anon_a050deda60a2Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_realloc__anon_a050deda60a2 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.callMC Zig.returnAddress
    let i4 ← Zig.callC (mem_Allocator_reallocAdvanced__anon_2fa18b5dd269 p0 p1 p2 i3)
    pure (.ret i4)) : Zig.CM Tgt mem_Allocator_realloc__anon_a050deda60a2Locals mem_Allocator_realloc__anon_a050deda60a2Exit).run' (default : mem_Allocator_realloc__anon_a050deda60a2Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_realloc__anon_a050deda60a2

structure Buf_i16_2__32768_appendLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_i16_2__32768_appendExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br27
  | br39
  | br55
  | br63

def Buf_i16_2__32768_append [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 16) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i15 ← pure (((← get).local3).len)
    let i16 ← Zig.add false i15 (2 : BitVec 64)
    let i17 ← Zig.callC (mem_Allocator_realloc__anon_a050deda60a2 p0 i13 i16)
    match i17 with
    | .error _ => (do
      let i19 ← Zig.callRC (Zig.unwrapErr i17)
      let i20 ← pure (i19)
      let i21 ← pure ((.error i20) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i21))
    | .ok v18 => (do
      let i24 ← pure (((← get).local3).len)
      let i25 ← pure v18.len
      let i26 ← pure (Zig.lt false i24 i25)
      match ← ((do
        if i26 then (do
          pure .br27)
        else (do
          throw (.site Buf_i16_2__32768_appendLocals 30 .outOfBounds))) : Zig.CM Tgt Buf_i16_2__32768_appendLocals Buf_i16_2__32768_appendExit) with
      | .br27 => (do
        let i32 ← Zig.callMC (Zig.checkIndex v18.len i24) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 2 i24))
        let _i33 ← Zig.store (α := BitVec 16) 2 i32 p2
        let i35 ← pure (((← get).local3).len)
        let i36 ← Zig.add false i35 (1 : BitVec 64)
        let i37 ← pure v18.len
        let i38 ← pure (Zig.lt false i36 i37)
        match ← ((do
          if i38 then (do
            pure .br39)
          else (do
            throw (.site Buf_i16_2__32768_appendLocals 42 .outOfBounds))) : Zig.CM Tgt Buf_i16_2__32768_appendLocals Buf_i16_2__32768_appendExit) with
        | .br39 => (do
          let i44 ← Zig.callMC (Zig.checkIndex v18.len i36) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 2 i36))
          let _i45 ← Zig.store (α := BitVec 16) 2 i44 (-(32768 : BitVec 16))
          let i47 ← pure (((← get).local3).len)
          let i48 ← Zig.add false i47 (1 : BitVec 64)
          let i49 ← pure v18.ptr
          let i50 ← pure i49
          let i51 ← Zig.sub false i48 (0 : BitVec 64) (safe := false)
          let i52 ← pure v18.len
          let i53 ← Zig.add false i48 (1 : BitVec 64)
          let i54 ← pure (Zig.le false i53 i52)
          match ← ((do
            if i54 then (do
              pure .br55)
            else (do
              throw (.site Buf_i16_2__32768_appendLocals 58 .outOfBounds))) : Zig.CM Tgt Buf_i16_2__32768_appendLocals Buf_i16_2__32768_appendExit) with
          | .br55 => (do
            let i60 ← Zig.callMC (Zig.checkSliceEnd v18.len (0 : BitVec 64) i51 1 >>= fun _ => pure (⟨i50, i51⟩ : Zig.Slice))
            let i61 ← Zig.callMC (Zig.checkSentinelIndex i60.len i51 >>= fun _ => Zig.load (BitVec 16) 2 (i60.ptr.elem 2 i51))
            let i62 ← pure ((-(32768 : BitVec 16)) == i61)
            match ← ((do
              if i62 then (do
                pure .br63)
              else (do
                throw (.site Buf_i16_2__32768_appendLocals 66 .panic))) : Zig.CM Tgt Buf_i16_2__32768_appendLocals Buf_i16_2__32768_appendExit) with
            | .br63 => (do
              let i68 ← pure ((.ok i60) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i68))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_i16_2__32768_appendLocals Buf_i16_2__32768_appendExit).run' (default : Buf_i16_2__32768_appendLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_i16_2__32768_append

structure mem_Allocator_allocWithOptionsRetAddr__anon_6c69b9932c15Locals where
  deriving Inhabited

inductive mem_Allocator_allocWithOptionsRetAddr__anon_6c69b9932c15Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br4 (v : Except Zig.ErrName (Zig.Slice))
  | br22
  | br35
  | br43

def mem_Allocator_allocWithOptionsRetAddr__anon_6c69b9932c15 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.add false p1 (1 : BitVec 64)
    match ← ((do
      let i5 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_e3d53c154a1b p0 i3 p2)
      match i5 with
      | .error _ => (do
        let i7 ← Zig.callRC (Zig.unwrapErr i5)
        let i8 ← pure ((.error i7) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i8))
      | .ok v6 => (do
        let i10 ← pure (v6)
        let i11 ← pure i10
        let i12 ← Zig.sub false i3 (0 : BitVec 64) (safe := false)
        let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
        let i14 ← pure ((.ok i13) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i14))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_6c69b9932c15Locals mem_Allocator_allocWithOptionsRetAddr__anon_6c69b9932c15Exit) with
    | .br4 v4 => (do
      match v4 with
      | .error _ => (do
        let i17 ← Zig.callRC (Zig.unwrapErr v4)
        let i18 ← pure ((.error i17) : Except Zig.ErrName (Zig.Slice))
        pure (.ret i18))
      | .ok v16 => (do
        let i20 ← pure v16.len
        let i21 ← pure (Zig.lt false p1 i20)
        match ← ((do
          if i21 then (do
            pure .br22)
          else (do
            throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_6c69b9932c15Locals 25 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_6c69b9932c15Locals mem_Allocator_allocWithOptionsRetAddr__anon_6c69b9932c15Exit) with
        | .br22 => (do
          let i27 ← Zig.callMC (Zig.checkIndex v16.len p1) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 2 p1))
          let _i28 ← Zig.store (α := BitVec 16) 2 i27 (-(32768 : BitVec 16))
          let i29 ← pure v16.ptr
          let i30 ← pure i29
          let i31 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
          let i32 ← pure v16.len
          let i33 ← Zig.add false p1 (1 : BitVec 64)
          let i34 ← pure (Zig.le false i33 i32)
          match ← ((do
            if i34 then (do
              pure .br35)
            else (do
              throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_6c69b9932c15Locals 38 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_6c69b9932c15Locals mem_Allocator_allocWithOptionsRetAddr__anon_6c69b9932c15Exit) with
          | .br35 => (do
            let i40 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i31 1 >>= fun _ => pure (⟨i30, i31⟩ : Zig.Slice))
            let i41 ← Zig.callMC (Zig.checkSentinelIndex i40.len i31 >>= fun _ => Zig.load (BitVec 16) 2 (i40.ptr.elem 2 i31))
            let i42 ← pure ((-(32768 : BitVec 16)) == i41)
            match ← ((do
              if i42 then (do
                pure .br43)
              else (do
                throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_6c69b9932c15Locals 46 .panic))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_6c69b9932c15Locals mem_Allocator_allocWithOptionsRetAddr__anon_6c69b9932c15Exit) with
            | .br43 => (do
              let i48 ← pure ((.ok i40) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i48))
            | e => pure e)
          | e => pure e)
        | e => pure e))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_6c69b9932c15Locals mem_Allocator_allocWithOptionsRetAddr__anon_6c69b9932c15Exit).run' (default : mem_Allocator_allocWithOptionsRetAddr__anon_6c69b9932c15Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithOptionsRetAddr__anon_6c69b9932c15

structure mem_Allocator_allocSentinel__anon_ef9a1a549325Locals where
  local4 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_allocSentinel__anon_ef9a1a549325Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_allocSentinel__anon_ef9a1a549325 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s4 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    let i3 ← Zig.callC (mem_Allocator_allocWithOptionsRetAddr__anon_6c69b9932c15 p0 p1 i2)
    let i4 ← pure (← get).local4
    let _i5 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i4 i3)
    let i6 ← pure (i4)
    let i7 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i6)
    pure (.ret i7)) : Zig.CM Tgt mem_Allocator_allocSentinel__anon_ef9a1a549325Locals mem_Allocator_allocSentinel__anon_ef9a1a549325Exit).run' { (default : mem_Allocator_allocSentinel__anon_ef9a1a549325Locals) with local4 := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_allocSentinel__anon_ef9a1a549325

structure Buf_i16_2__32768_makeLocals where
  deriving Inhabited

inductive Buf_i16_2__32768_makeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def Buf_i16_2__32768_make [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_allocSentinel__anon_ef9a1a549325 p0 p1)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt Buf_i16_2__32768_makeLocals Buf_i16_2__32768_makeExit).run' (default : Buf_i16_2__32768_makeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Buf_i16_2__32768_make

structure mem_absorbSentinel__anon_a0d59f5a0663Locals where
  local1 : Zig.Slice
  deriving Inhabited

inductive mem_absorbSentinel__anon_a0d59f5a0663Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_a0d59f5a0663 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i6 ← pure (((← get).local1).len)
    let i7 ← Zig.add false i6 (1 : BitVec 64)
    let i8 ← pure (((← get).local1).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM mem_absorbSentinel__anon_a0d59f5a0663Locals mem_absorbSentinel__anon_a0d59f5a0663Exit).run' (default : mem_absorbSentinel__anon_a0d59f5a0663Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_a0d59f5a0663

structure mem_Allocator_free__anon_66e3414a9b2bLocals where
  deriving Inhabited

inductive mem_Allocator_free__anon_66e3414a9b2bExit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_66e3414a9b2b [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_a0d59f5a0663 p1)
    let i3 ← pure i2.ptr
    let i4 ← pure i2.len
    let i5 ← Zig.mul false i4 (2 : BitVec 64) (safe := false)
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, i5⟩ : Zig.Slice)
    match ← ((do
      let i9 ← pure i7.len
      let i10 ← pure (i9)
      let i11 ← pure (i10 == (0 : BitVec 64))
      if i11 then (do
        pure .ret)
      else (do
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_66e3414a9b2bLocals mem_Allocator_free__anon_66e3414a9b2bExit) with
    | .br8 => (do
      let _i15 ← pure i7.len
      let _i16 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i7.ptr i7.len none)
      let i17 ← Zig.callRC (mem_Alignment_fromByteUnits (2 : BitVec 64))
      let i18 ← Zig.callMC Zig.returnAddress
      match ← ((do
        let i20 ← pure ((p0).vtable)
        let i21 ← Zig.callMC (Zig.ptrProject i20 (·.add 24))
        let i22 ← Zig.load (Zig.Ptr) 8 i21
        let i23 ← pure ((p0).ptr)
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_66e3414a9b2bLocals mem_Allocator_free__anon_66e3414a9b2bExit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_66e3414a9b2bLocals mem_Allocator_free__anon_66e3414a9b2bExit).run' (default : mem_Allocator_free__anon_66e3414a9b2bLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_66e3414a9b2b

structure Buf_i16_2__32768_releaseLocals where
  deriving Inhabited

inductive Buf_i16_2__32768_releaseExit where
  | ret

def Buf_i16_2__32768_release [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← Zig.callC (mem_Allocator_free__anon_66e3414a9b2b p0 p1)
    pure .ret) : Zig.CM Tgt Buf_i16_2__32768_releaseLocals Buf_i16_2__32768_releaseExit).run' (default : Buf_i16_2__32768_releaseLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Buf_i16_2__32768_release

structure Buf_i16_2__32768_resizeLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_i16_2__32768_resizeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br23
  | br36
  | br44

def Buf_i16_2__32768_resize [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i14 ← Zig.add false p2 (1 : BitVec 64)
    let i15 ← Zig.callC (mem_Allocator_realloc__anon_a050deda60a2 p0 i13 i14)
    match i15 with
    | .error _ => (do
      let i17 ← Zig.callRC (Zig.unwrapErr i15)
      let i18 ← pure (i17)
      let i19 ← pure ((.error i18) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i19))
    | .ok v16 => (do
      let i21 ← pure v16.len
      let i22 ← pure (Zig.lt false p2 i21)
      match ← ((do
        if i22 then (do
          pure .br23)
        else (do
          throw (.site Buf_i16_2__32768_resizeLocals 26 .outOfBounds))) : Zig.CM Tgt Buf_i16_2__32768_resizeLocals Buf_i16_2__32768_resizeExit) with
      | .br23 => (do
        let i28 ← Zig.callMC (Zig.checkIndex v16.len p2) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 2 p2))
        let _i29 ← Zig.store (α := BitVec 16) 2 i28 (-(32768 : BitVec 16))
        let i30 ← pure v16.ptr
        let i31 ← pure i30
        let i32 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
        let i33 ← pure v16.len
        let i34 ← Zig.add false p2 (1 : BitVec 64)
        let i35 ← pure (Zig.le false i34 i33)
        match ← ((do
          if i35 then (do
            pure .br36)
          else (do
            throw (.site Buf_i16_2__32768_resizeLocals 39 .outOfBounds))) : Zig.CM Tgt Buf_i16_2__32768_resizeLocals Buf_i16_2__32768_resizeExit) with
        | .br36 => (do
          let i41 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i32 1 >>= fun _ => pure (⟨i31, i32⟩ : Zig.Slice))
          let i42 ← Zig.callMC (Zig.checkSentinelIndex i41.len i32 >>= fun _ => Zig.load (BitVec 16) 2 (i41.ptr.elem 2 i32))
          let i43 ← pure ((-(32768 : BitVec 16)) == i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site Buf_i16_2__32768_resizeLocals 47 .panic))) : Zig.CM Tgt Buf_i16_2__32768_resizeLocals Buf_i16_2__32768_resizeExit) with
          | .br44 => (do
            let i49 ← pure ((.ok i41) : Except Zig.ErrName (Zig.Slice))
            pure (.ret i49))
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_i16_2__32768_resizeLocals Buf_i16_2__32768_resizeExit).run' (default : Buf_i16_2__32768_resizeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_i16_2__32768_resize

structure mem_absorbSentinel__anon_bd942dcb8668Locals where
  deriving Inhabited

inductive mem_absorbSentinel__anon_bd942dcb8668Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_bd942dcb8668 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    pure (.ret p0)) : Zig.MM mem_absorbSentinel__anon_bd942dcb8668Locals mem_absorbSentinel__anon_bd942dcb8668Exit).run' (default : mem_absorbSentinel__anon_bd942dcb8668Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_bd942dcb8668

structure mem_Allocator_free__anon_e343becfd75aLocals where
  deriving Inhabited

inductive mem_Allocator_free__anon_e343becfd75aExit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_e343becfd75a [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_bd942dcb8668 p1)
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
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_e343becfd75aLocals mem_Allocator_free__anon_e343becfd75aExit) with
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
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_e343becfd75aLocals mem_Allocator_free__anon_e343becfd75aExit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_e343becfd75aLocals mem_Allocator_free__anon_e343becfd75aExit).run' (default : mem_Allocator_free__anon_e343becfd75aLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_e343becfd75a

structure mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals where
  local21 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br9 (v : Except Zig.ErrName (Zig.Slice))
  | br4
  | br27
  | br40 (v : BitVec 64)
  | br50 (v : Option (Zig.Ptr))
  | br70
  | br77
  | br48
  | br90 (v : Option (Zig.Ptr))
  | br88 (v : Zig.Ptr)
  | br116
  | br125
  | br137
  | br146
  | br163
  | br170

def mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) (p3 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s21 ← Zig.allocStack 24 8
  let e ← ((do
    match ← ((do
      let i5 ← pure p1.len
      let i6 ← pure (i5)
      let i7 ← pure (i6 == (0 : BitVec 64))
      if i7 then (do
        match ← ((do
          let i10 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810 p0 p2 p3)
          match i10 with
          | .error _ => (do
            let i12 ← Zig.callRC (Zig.unwrapErr i10)
            let i13 ← pure ((.error i12) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i13))
          | .ok v11 => (do
            let i15 ← pure (v11)
            let i16 ← pure i15
            let i17 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
            let i18 ← pure (⟨i16, i17⟩ : Zig.Slice)
            let i19 ← pure ((.ok i18) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i19))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Exit) with
        | .br9 v9 => (do
          let i21 ← pure (← get).local21
          let _i22 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i21 v9)
          let i23 ← pure (i21)
          let i24 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i23)
          pure (.ret i24))
        | e => pure e)
      else (do
        pure .br4)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Exit) with
    | .br4 => (do
      match ← ((do
        let i28 ← pure (p2)
        let i29 ← pure (i28 == (0 : BitVec 64))
        if i29 then (do
          let _i31 ← Zig.callC (mem_Allocator_free__anon_e343becfd75a p0 p1)
          pure (.ret (.ok (⟨(⟨none, 18446744073709551612⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice) : Except Zig.ErrName (Zig.Slice))))
        else (do
          pure .br27)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Exit) with
      | .br27 => (do
        let i34 ← Zig.callMC (mem_absorbSentinel__anon_bd942dcb8668 p1)
        let i35 ← pure i34.ptr
        let i36 ← pure i34.len
        let i37 ← Zig.mul false i36 (4 : BitVec 64) (safe := false)
        let i38 ← pure (i35)
        let i39 ← pure (⟨i38, i37⟩ : Zig.Slice)
        match ← ((do
          let i41 ← Zig.callRC (math_mul__anon_44faaf286c79 (4 : BitVec 64) p2)
          let i42 ← pure (Zig.isNonErr i41)
          if i42 then (do
            let i44 ← Zig.callRC (Zig.unwrapPayload i41)
            pure (.br40 i44))
          else (do
            let _i46 ← Zig.callRC (Zig.unwrapErr i41)
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice))))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Exit) with
        | .br40 v40 => (do
          match ← ((do
            let i49 ← Zig.callRC (mem_Alignment_fromByteUnits (4 : BitVec 64))
            match ← ((do
              let i51 ← pure ((p0).vtable)
              let i52 ← Zig.callMC (Zig.ptrProject i51 (·.add 16))
              let i53 ← Zig.load (Zig.Ptr) 8 i52
              let i54 ← pure ((p0).ptr)
              let i55 ← (Zig.callC (Zig.extCall (Ext.call1 i53 i54 i39 i49 v40 p3)))
              pure (.br50 i55)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Exit) with
            | .br50 v50 => (do
              let i57 ← Zig.callRC (Zig.optPtrIsSome v50)
              if i57 then (do
                let i59 ← Zig.optPayload v50
                let i60 ← pure i59
                let i61 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                let i62 ← pure (⟨i60, i61⟩ : Zig.Slice)
                let i63 ← pure i62.ptr
                let i64 ← pure i62.len
                let i65 ← pure (i64 == (0 : BitVec 64))
                let i66 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i63)))
                let i67 ← pure (i66 &&& (3 : BitVec 64))
                let i68 ← pure (i67 == (0 : BitVec 64))
                let i69 ← pure (i65 || i68)
                match ← ((do
                  if i69 then (do
                    pure .br70)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals 73 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Exit) with
                | .br70 => (do
                  let i75 ← Zig.rem false i64 (4 : BitVec 64)
                  let i76 ← pure (i75 == (0 : BitVec 64))
                  match ← ((do
                    if i76 then (do
                      pure .br77)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals 80 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Exit) with
                  | .br77 => (do
                    let i82 ← Zig.divExact false i64 (4 : BitVec 64)
                    let i83 ← Zig.callMC (Zig.checkAlign 4 i63 >>= fun _ => pure i63)
                    let i84 ← pure (⟨i83, i82⟩ : Zig.Slice)
                    let i85 ← pure ((.ok i84) : Except Zig.ErrName (Zig.Slice))
                    pure (.ret i85))
                  | e => pure e)
                | e => pure e)
              else (do
                pure .br48))
            | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Exit) with
          | .br48 => (do
            match ← ((do
              let i89 ← Zig.callRC (mem_Alignment_fromByteUnits (4 : BitVec 64))
              match ← ((do
                let i91 ← pure ((p0).vtable)
                let i92 ← pure i91
                let i93 ← Zig.load (Zig.Ptr) 8 i92
                let i94 ← pure ((p0).ptr)
                let i95 ← (Zig.callC (Zig.extCall (Ext.call0 i93 i94 v40 i89 p3)))
                pure (.br90 i95)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Exit) with
              | .br90 v90 => (do
                let i97 ← Zig.callRC (Zig.optPtrIsSome v90)
                if i97 then (do
                  let i99 ← Zig.optPayload v90
                  pure (.br88 i99))
                else (do
                  pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice)))))
              | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Exit) with
            | .br88 v88 => (do
              let i102 ← pure i39.len
              let i103 ← pure (v40)
              let i104 ← pure (i102)
              let i105 ← pure (Zig.min false i103 i104)
              let i106 ← pure v88
              let i107 ← pure (i105)
              let i108 ← Zig.sub false i107 (0 : BitVec 64) (safe := false)
              let i109 ← pure (⟨i106, i108⟩ : Zig.Slice)
              let i110 ← pure i39.ptr
              let i111 ← pure i110
              let i112 ← pure (i105)
              let i113 ← Zig.sub false i112 (0 : BitVec 64) (safe := false)
              let i114 ← pure i39.len
              let i115 ← pure (Zig.le false i112 i114)
              match ← ((do
                if i115 then (do
                  pure .br116)
                else (do
                  throw (.site mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals 119 .outOfBounds))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Exit) with
              | .br116 => (do
                let i121 ← Zig.callMC (Zig.checkSliceEnd i39.len (0 : BitVec 64) i113 0 >>= fun _ => pure (⟨i111, i113⟩ : Zig.Slice))
                let i122 ← pure i109.len
                let i123 ← pure i121.len
                let i124 ← pure (i122 == i123)
                match ← ((do
                  if i124 then (do
                    pure .br125)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals 128 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Exit) with
                | .br125 => (do
                  let i130 ← pure i121.ptr
                  let i131 ← pure i109.ptr
                  let i132 ← Zig.callMC (Zig.ptrProject i130 (·.elem 1 i122))
                  let i133 ← Zig.callMC (Zig.ptrProject i131 (·.elem 1 i122))
                  let i134 ← Zig.callMC (Zig.ptrLe i132 i131)
                  let i135 ← Zig.callMC (Zig.ptrLe i133 i130)
                  let i136 ← pure (i134 || i135)
                  match ← ((do
                    if i136 then (do
                      pure .br137)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals 140 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Exit) with
                  | .br137 => (do
                    let _i142 ← Zig.callMC (Zig.memcpy 1 1 1 i109.ptr i130 i109.len i121.len)
                    let _i143 ← pure i39.len
                    let _i144 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i39.ptr i39.len none)
                    let i145 ← Zig.callRC (mem_Alignment_fromByteUnits (4 : BitVec 64))
                    match ← ((do
                      let i147 ← pure ((p0).vtable)
                      let i148 ← Zig.callMC (Zig.ptrProject i147 (·.add 24))
                      let i149 ← Zig.load (Zig.Ptr) 8 i148
                      let i150 ← pure ((p0).ptr)
                      let _i151 ← (Zig.callC (Zig.extCall (Ext.call2 i149 i150 i39 i145 p3)))
                      pure .br146) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Exit) with
                    | .br146 => (do
                      let i153 ← pure v88
                      let i154 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                      let i155 ← pure (⟨i153, i154⟩ : Zig.Slice)
                      let i156 ← pure i155.ptr
                      let i157 ← pure i155.len
                      let i158 ← pure (i157 == (0 : BitVec 64))
                      let i159 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i156)))
                      let i160 ← pure (i159 &&& (3 : BitVec 64))
                      let i161 ← pure (i160 == (0 : BitVec 64))
                      let i162 ← pure (i158 || i161)
                      match ← ((do
                        if i162 then (do
                          pure .br163)
                        else (do
                          throw (.site mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals 166 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Exit) with
                      | .br163 => (do
                        let i168 ← Zig.rem false i157 (4 : BitVec 64)
                        let i169 ← pure (i168 == (0 : BitVec 64))
                        match ← ((do
                          if i169 then (do
                            pure .br170)
                          else (do
                            throw (.site mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals 173 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Exit) with
                        | .br170 => (do
                          let i175 ← Zig.divExact false i157 (4 : BitVec 64)
                          let i176 ← Zig.callMC (Zig.checkAlign 4 i156 >>= fun _ => pure i156)
                          let i177 ← pure (⟨i176, i175⟩ : Zig.Slice)
                          let i178 ← pure ((.ok i177) : Except Zig.ErrName (Zig.Slice))
                          pure (.ret i178))
                        | e => pure e)
                      | e => pure e)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Exit).run' { (default : mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2Locals) with local21 := s21 }
  Zig.free s21
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2

structure mem_Allocator_realloc__anon_4df5eb566d50Locals where
  deriving Inhabited

inductive mem_Allocator_realloc__anon_4df5eb566d50Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_realloc__anon_4df5eb566d50 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.callMC Zig.returnAddress
    let i4 ← Zig.callC (mem_Allocator_reallocAdvanced__anon_a0c8e47c70a2 p0 p1 p2 i3)
    pure (.ret i4)) : Zig.CM Tgt mem_Allocator_realloc__anon_4df5eb566d50Locals mem_Allocator_realloc__anon_4df5eb566d50Exit).run' (default : mem_Allocator_realloc__anon_4df5eb566d50Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_realloc__anon_4df5eb566d50

structure Buf_i32_4__2147483648_appendLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_i32_4__2147483648_appendExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br27
  | br39
  | br55
  | br63

def Buf_i32_4__2147483648_append [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 32) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i15 ← pure (((← get).local3).len)
    let i16 ← Zig.add false i15 (2 : BitVec 64)
    let i17 ← Zig.callC (mem_Allocator_realloc__anon_4df5eb566d50 p0 i13 i16)
    match i17 with
    | .error _ => (do
      let i19 ← Zig.callRC (Zig.unwrapErr i17)
      let i20 ← pure (i19)
      let i21 ← pure ((.error i20) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i21))
    | .ok v18 => (do
      let i24 ← pure (((← get).local3).len)
      let i25 ← pure v18.len
      let i26 ← pure (Zig.lt false i24 i25)
      match ← ((do
        if i26 then (do
          pure .br27)
        else (do
          throw (.site Buf_i32_4__2147483648_appendLocals 30 .outOfBounds))) : Zig.CM Tgt Buf_i32_4__2147483648_appendLocals Buf_i32_4__2147483648_appendExit) with
      | .br27 => (do
        let i32 ← Zig.callMC (Zig.checkIndex v18.len i24) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 4 i24))
        let _i33 ← Zig.store (α := BitVec 32) 4 i32 p2
        let i35 ← pure (((← get).local3).len)
        let i36 ← Zig.add false i35 (1 : BitVec 64)
        let i37 ← pure v18.len
        let i38 ← pure (Zig.lt false i36 i37)
        match ← ((do
          if i38 then (do
            pure .br39)
          else (do
            throw (.site Buf_i32_4__2147483648_appendLocals 42 .outOfBounds))) : Zig.CM Tgt Buf_i32_4__2147483648_appendLocals Buf_i32_4__2147483648_appendExit) with
        | .br39 => (do
          let i44 ← Zig.callMC (Zig.checkIndex v18.len i36) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 4 i36))
          let _i45 ← Zig.store (α := BitVec 32) 4 i44 (-(2147483648 : BitVec 32))
          let i47 ← pure (((← get).local3).len)
          let i48 ← Zig.add false i47 (1 : BitVec 64)
          let i49 ← pure v18.ptr
          let i50 ← pure i49
          let i51 ← Zig.sub false i48 (0 : BitVec 64) (safe := false)
          let i52 ← pure v18.len
          let i53 ← Zig.add false i48 (1 : BitVec 64)
          let i54 ← pure (Zig.le false i53 i52)
          match ← ((do
            if i54 then (do
              pure .br55)
            else (do
              throw (.site Buf_i32_4__2147483648_appendLocals 58 .outOfBounds))) : Zig.CM Tgt Buf_i32_4__2147483648_appendLocals Buf_i32_4__2147483648_appendExit) with
          | .br55 => (do
            let i60 ← Zig.callMC (Zig.checkSliceEnd v18.len (0 : BitVec 64) i51 1 >>= fun _ => pure (⟨i50, i51⟩ : Zig.Slice))
            let i61 ← Zig.callMC (Zig.checkSentinelIndex i60.len i51 >>= fun _ => Zig.load (BitVec 32) 4 (i60.ptr.elem 4 i51))
            let i62 ← pure ((-(2147483648 : BitVec 32)) == i61)
            match ← ((do
              if i62 then (do
                pure .br63)
              else (do
                throw (.site Buf_i32_4__2147483648_appendLocals 66 .panic))) : Zig.CM Tgt Buf_i32_4__2147483648_appendLocals Buf_i32_4__2147483648_appendExit) with
            | .br63 => (do
              let i68 ← pure ((.ok i60) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i68))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_i32_4__2147483648_appendLocals Buf_i32_4__2147483648_appendExit).run' (default : Buf_i32_4__2147483648_appendLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_i32_4__2147483648_append

structure mem_Allocator_allocWithOptionsRetAddr__anon_64d1df0ddd3eLocals where
  deriving Inhabited

inductive mem_Allocator_allocWithOptionsRetAddr__anon_64d1df0ddd3eExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br4 (v : Except Zig.ErrName (Zig.Slice))
  | br22
  | br35
  | br43

def mem_Allocator_allocWithOptionsRetAddr__anon_64d1df0ddd3e [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.add false p1 (1 : BitVec 64)
    match ← ((do
      let i5 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810 p0 i3 p2)
      match i5 with
      | .error _ => (do
        let i7 ← Zig.callRC (Zig.unwrapErr i5)
        let i8 ← pure ((.error i7) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i8))
      | .ok v6 => (do
        let i10 ← pure (v6)
        let i11 ← pure i10
        let i12 ← Zig.sub false i3 (0 : BitVec 64) (safe := false)
        let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
        let i14 ← pure ((.ok i13) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i14))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_64d1df0ddd3eLocals mem_Allocator_allocWithOptionsRetAddr__anon_64d1df0ddd3eExit) with
    | .br4 v4 => (do
      match v4 with
      | .error _ => (do
        let i17 ← Zig.callRC (Zig.unwrapErr v4)
        let i18 ← pure ((.error i17) : Except Zig.ErrName (Zig.Slice))
        pure (.ret i18))
      | .ok v16 => (do
        let i20 ← pure v16.len
        let i21 ← pure (Zig.lt false p1 i20)
        match ← ((do
          if i21 then (do
            pure .br22)
          else (do
            throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_64d1df0ddd3eLocals 25 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_64d1df0ddd3eLocals mem_Allocator_allocWithOptionsRetAddr__anon_64d1df0ddd3eExit) with
        | .br22 => (do
          let i27 ← Zig.callMC (Zig.checkIndex v16.len p1) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 4 p1))
          let _i28 ← Zig.store (α := BitVec 32) 4 i27 (-(2147483648 : BitVec 32))
          let i29 ← pure v16.ptr
          let i30 ← pure i29
          let i31 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
          let i32 ← pure v16.len
          let i33 ← Zig.add false p1 (1 : BitVec 64)
          let i34 ← pure (Zig.le false i33 i32)
          match ← ((do
            if i34 then (do
              pure .br35)
            else (do
              throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_64d1df0ddd3eLocals 38 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_64d1df0ddd3eLocals mem_Allocator_allocWithOptionsRetAddr__anon_64d1df0ddd3eExit) with
          | .br35 => (do
            let i40 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i31 1 >>= fun _ => pure (⟨i30, i31⟩ : Zig.Slice))
            let i41 ← Zig.callMC (Zig.checkSentinelIndex i40.len i31 >>= fun _ => Zig.load (BitVec 32) 4 (i40.ptr.elem 4 i31))
            let i42 ← pure ((-(2147483648 : BitVec 32)) == i41)
            match ← ((do
              if i42 then (do
                pure .br43)
              else (do
                throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_64d1df0ddd3eLocals 46 .panic))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_64d1df0ddd3eLocals mem_Allocator_allocWithOptionsRetAddr__anon_64d1df0ddd3eExit) with
            | .br43 => (do
              let i48 ← pure ((.ok i40) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i48))
            | e => pure e)
          | e => pure e)
        | e => pure e))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_64d1df0ddd3eLocals mem_Allocator_allocWithOptionsRetAddr__anon_64d1df0ddd3eExit).run' (default : mem_Allocator_allocWithOptionsRetAddr__anon_64d1df0ddd3eLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithOptionsRetAddr__anon_64d1df0ddd3e

structure mem_Allocator_allocSentinel__anon_3e10f7014698Locals where
  local4 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_allocSentinel__anon_3e10f7014698Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_allocSentinel__anon_3e10f7014698 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s4 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    let i3 ← Zig.callC (mem_Allocator_allocWithOptionsRetAddr__anon_64d1df0ddd3e p0 p1 i2)
    let i4 ← pure (← get).local4
    let _i5 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i4 i3)
    let i6 ← pure (i4)
    let i7 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i6)
    pure (.ret i7)) : Zig.CM Tgt mem_Allocator_allocSentinel__anon_3e10f7014698Locals mem_Allocator_allocSentinel__anon_3e10f7014698Exit).run' { (default : mem_Allocator_allocSentinel__anon_3e10f7014698Locals) with local4 := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_allocSentinel__anon_3e10f7014698

structure Buf_i32_4__2147483648_makeLocals where
  deriving Inhabited

inductive Buf_i32_4__2147483648_makeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def Buf_i32_4__2147483648_make [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_allocSentinel__anon_3e10f7014698 p0 p1)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt Buf_i32_4__2147483648_makeLocals Buf_i32_4__2147483648_makeExit).run' (default : Buf_i32_4__2147483648_makeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Buf_i32_4__2147483648_make

structure mem_absorbSentinel__anon_2839fe346244Locals where
  local1 : Zig.Slice
  deriving Inhabited

inductive mem_absorbSentinel__anon_2839fe346244Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_2839fe346244 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i6 ← pure (((← get).local1).len)
    let i7 ← Zig.add false i6 (1 : BitVec 64)
    let i8 ← pure (((← get).local1).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM mem_absorbSentinel__anon_2839fe346244Locals mem_absorbSentinel__anon_2839fe346244Exit).run' (default : mem_absorbSentinel__anon_2839fe346244Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_2839fe346244

structure mem_Allocator_free__anon_2ddfa828071bLocals where
  deriving Inhabited

inductive mem_Allocator_free__anon_2ddfa828071bExit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_2ddfa828071b [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_2839fe346244 p1)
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
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_2ddfa828071bLocals mem_Allocator_free__anon_2ddfa828071bExit) with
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
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_2ddfa828071bLocals mem_Allocator_free__anon_2ddfa828071bExit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_2ddfa828071bLocals mem_Allocator_free__anon_2ddfa828071bExit).run' (default : mem_Allocator_free__anon_2ddfa828071bLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_2ddfa828071b

structure Buf_i32_4__2147483648_releaseLocals where
  deriving Inhabited

inductive Buf_i32_4__2147483648_releaseExit where
  | ret

def Buf_i32_4__2147483648_release [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← Zig.callC (mem_Allocator_free__anon_2ddfa828071b p0 p1)
    pure .ret) : Zig.CM Tgt Buf_i32_4__2147483648_releaseLocals Buf_i32_4__2147483648_releaseExit).run' (default : Buf_i32_4__2147483648_releaseLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Buf_i32_4__2147483648_release

structure Buf_i32_4__2147483648_resizeLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_i32_4__2147483648_resizeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br23
  | br36
  | br44

def Buf_i32_4__2147483648_resize [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i14 ← Zig.add false p2 (1 : BitVec 64)
    let i15 ← Zig.callC (mem_Allocator_realloc__anon_4df5eb566d50 p0 i13 i14)
    match i15 with
    | .error _ => (do
      let i17 ← Zig.callRC (Zig.unwrapErr i15)
      let i18 ← pure (i17)
      let i19 ← pure ((.error i18) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i19))
    | .ok v16 => (do
      let i21 ← pure v16.len
      let i22 ← pure (Zig.lt false p2 i21)
      match ← ((do
        if i22 then (do
          pure .br23)
        else (do
          throw (.site Buf_i32_4__2147483648_resizeLocals 26 .outOfBounds))) : Zig.CM Tgt Buf_i32_4__2147483648_resizeLocals Buf_i32_4__2147483648_resizeExit) with
      | .br23 => (do
        let i28 ← Zig.callMC (Zig.checkIndex v16.len p2) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 4 p2))
        let _i29 ← Zig.store (α := BitVec 32) 4 i28 (-(2147483648 : BitVec 32))
        let i30 ← pure v16.ptr
        let i31 ← pure i30
        let i32 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
        let i33 ← pure v16.len
        let i34 ← Zig.add false p2 (1 : BitVec 64)
        let i35 ← pure (Zig.le false i34 i33)
        match ← ((do
          if i35 then (do
            pure .br36)
          else (do
            throw (.site Buf_i32_4__2147483648_resizeLocals 39 .outOfBounds))) : Zig.CM Tgt Buf_i32_4__2147483648_resizeLocals Buf_i32_4__2147483648_resizeExit) with
        | .br36 => (do
          let i41 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i32 1 >>= fun _ => pure (⟨i31, i32⟩ : Zig.Slice))
          let i42 ← Zig.callMC (Zig.checkSentinelIndex i41.len i32 >>= fun _ => Zig.load (BitVec 32) 4 (i41.ptr.elem 4 i32))
          let i43 ← pure ((-(2147483648 : BitVec 32)) == i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site Buf_i32_4__2147483648_resizeLocals 47 .panic))) : Zig.CM Tgt Buf_i32_4__2147483648_resizeLocals Buf_i32_4__2147483648_resizeExit) with
          | .br44 => (do
            let i49 ← pure ((.ok i41) : Except Zig.ErrName (Zig.Slice))
            pure (.ret i49))
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_i32_4__2147483648_resizeLocals Buf_i32_4__2147483648_resizeExit).run' (default : Buf_i32_4__2147483648_resizeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_i32_4__2147483648_resize

structure mem_absorbSentinel__anon_4fe2980e32ddLocals where
  deriving Inhabited

inductive mem_absorbSentinel__anon_4fe2980e32ddExit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_4fe2980e32dd (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    pure (.ret p0)) : Zig.MM mem_absorbSentinel__anon_4fe2980e32ddLocals mem_absorbSentinel__anon_4fe2980e32ddExit).run' (default : mem_absorbSentinel__anon_4fe2980e32ddLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_4fe2980e32dd

structure mem_Allocator_free__anon_6dcd890982eaLocals where
  deriving Inhabited

inductive mem_Allocator_free__anon_6dcd890982eaExit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_6dcd890982ea [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_4fe2980e32dd p1)
    let i3 ← pure i2.ptr
    let i4 ← pure i2.len
    let i5 ← Zig.mul false i4 (8 : BitVec 64) (safe := false)
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, i5⟩ : Zig.Slice)
    match ← ((do
      let i9 ← pure i7.len
      let i10 ← pure (i9)
      let i11 ← pure (i10 == (0 : BitVec 64))
      if i11 then (do
        pure .ret)
      else (do
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_6dcd890982eaLocals mem_Allocator_free__anon_6dcd890982eaExit) with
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
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_6dcd890982eaLocals mem_Allocator_free__anon_6dcd890982eaExit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_6dcd890982eaLocals mem_Allocator_free__anon_6dcd890982eaExit).run' (default : mem_Allocator_free__anon_6dcd890982eaLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_6dcd890982ea

structure mem_Allocator_reallocAdvanced__anon_de801945ea38Locals where
  local21 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_reallocAdvanced__anon_de801945ea38Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br9 (v : Except Zig.ErrName (Zig.Slice))
  | br4
  | br27
  | br40 (v : BitVec 64)
  | br50 (v : Option (Zig.Ptr))
  | br70
  | br77
  | br48
  | br90 (v : Option (Zig.Ptr))
  | br88 (v : Zig.Ptr)
  | br116
  | br125
  | br137
  | br146
  | br163
  | br170

def mem_Allocator_reallocAdvanced__anon_de801945ea38 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) (p3 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s21 ← Zig.allocStack 24 8
  let e ← ((do
    match ← ((do
      let i5 ← pure p1.len
      let i6 ← pure (i5)
      let i7 ← pure (i6 == (0 : BitVec 64))
      if i7 then (do
        match ← ((do
          let i10 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_9971196370c5 p0 p2 p3)
          match i10 with
          | .error _ => (do
            let i12 ← Zig.callRC (Zig.unwrapErr i10)
            let i13 ← pure ((.error i12) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i13))
          | .ok v11 => (do
            let i15 ← pure (v11)
            let i16 ← pure i15
            let i17 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
            let i18 ← pure (⟨i16, i17⟩ : Zig.Slice)
            let i19 ← pure ((.ok i18) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i19))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_de801945ea38Locals mem_Allocator_reallocAdvanced__anon_de801945ea38Exit) with
        | .br9 v9 => (do
          let i21 ← pure (← get).local21
          let _i22 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i21 v9)
          let i23 ← pure (i21)
          let i24 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i23)
          pure (.ret i24))
        | e => pure e)
      else (do
        pure .br4)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_de801945ea38Locals mem_Allocator_reallocAdvanced__anon_de801945ea38Exit) with
    | .br4 => (do
      match ← ((do
        let i28 ← pure (p2)
        let i29 ← pure (i28 == (0 : BitVec 64))
        if i29 then (do
          let _i31 ← Zig.callC (mem_Allocator_free__anon_6dcd890982ea p0 p1)
          pure (.ret (.ok (⟨(⟨none, 18446744073709551608⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice) : Except Zig.ErrName (Zig.Slice))))
        else (do
          pure .br27)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_de801945ea38Locals mem_Allocator_reallocAdvanced__anon_de801945ea38Exit) with
      | .br27 => (do
        let i34 ← Zig.callMC (mem_absorbSentinel__anon_4fe2980e32dd p1)
        let i35 ← pure i34.ptr
        let i36 ← pure i34.len
        let i37 ← Zig.mul false i36 (8 : BitVec 64) (safe := false)
        let i38 ← pure (i35)
        let i39 ← pure (⟨i38, i37⟩ : Zig.Slice)
        match ← ((do
          let i41 ← Zig.callRC (math_mul__anon_44faaf286c79 (8 : BitVec 64) p2)
          let i42 ← pure (Zig.isNonErr i41)
          if i42 then (do
            let i44 ← Zig.callRC (Zig.unwrapPayload i41)
            pure (.br40 i44))
          else (do
            let _i46 ← Zig.callRC (Zig.unwrapErr i41)
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice))))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_de801945ea38Locals mem_Allocator_reallocAdvanced__anon_de801945ea38Exit) with
        | .br40 v40 => (do
          match ← ((do
            let i49 ← Zig.callRC (mem_Alignment_fromByteUnits (8 : BitVec 64))
            match ← ((do
              let i51 ← pure ((p0).vtable)
              let i52 ← Zig.callMC (Zig.ptrProject i51 (·.add 16))
              let i53 ← Zig.load (Zig.Ptr) 8 i52
              let i54 ← pure ((p0).ptr)
              let i55 ← (Zig.callC (Zig.extCall (Ext.call1 i53 i54 i39 i49 v40 p3)))
              pure (.br50 i55)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_de801945ea38Locals mem_Allocator_reallocAdvanced__anon_de801945ea38Exit) with
            | .br50 v50 => (do
              let i57 ← Zig.callRC (Zig.optPtrIsSome v50)
              if i57 then (do
                let i59 ← Zig.optPayload v50
                let i60 ← pure i59
                let i61 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                let i62 ← pure (⟨i60, i61⟩ : Zig.Slice)
                let i63 ← pure i62.ptr
                let i64 ← pure i62.len
                let i65 ← pure (i64 == (0 : BitVec 64))
                let i66 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i63)))
                let i67 ← pure (i66 &&& (7 : BitVec 64))
                let i68 ← pure (i67 == (0 : BitVec 64))
                let i69 ← pure (i65 || i68)
                match ← ((do
                  if i69 then (do
                    pure .br70)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_de801945ea38Locals 73 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_de801945ea38Locals mem_Allocator_reallocAdvanced__anon_de801945ea38Exit) with
                | .br70 => (do
                  let i75 ← Zig.rem false i64 (8 : BitVec 64)
                  let i76 ← pure (i75 == (0 : BitVec 64))
                  match ← ((do
                    if i76 then (do
                      pure .br77)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_de801945ea38Locals 80 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_de801945ea38Locals mem_Allocator_reallocAdvanced__anon_de801945ea38Exit) with
                  | .br77 => (do
                    let i82 ← Zig.divExact false i64 (8 : BitVec 64)
                    let i83 ← Zig.callMC (Zig.checkAlign 8 i63 >>= fun _ => pure i63)
                    let i84 ← pure (⟨i83, i82⟩ : Zig.Slice)
                    let i85 ← pure ((.ok i84) : Except Zig.ErrName (Zig.Slice))
                    pure (.ret i85))
                  | e => pure e)
                | e => pure e)
              else (do
                pure .br48))
            | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_de801945ea38Locals mem_Allocator_reallocAdvanced__anon_de801945ea38Exit) with
          | .br48 => (do
            match ← ((do
              let i89 ← Zig.callRC (mem_Alignment_fromByteUnits (8 : BitVec 64))
              match ← ((do
                let i91 ← pure ((p0).vtable)
                let i92 ← pure i91
                let i93 ← Zig.load (Zig.Ptr) 8 i92
                let i94 ← pure ((p0).ptr)
                let i95 ← (Zig.callC (Zig.extCall (Ext.call0 i93 i94 v40 i89 p3)))
                pure (.br90 i95)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_de801945ea38Locals mem_Allocator_reallocAdvanced__anon_de801945ea38Exit) with
              | .br90 v90 => (do
                let i97 ← Zig.callRC (Zig.optPtrIsSome v90)
                if i97 then (do
                  let i99 ← Zig.optPayload v90
                  pure (.br88 i99))
                else (do
                  pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice)))))
              | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_de801945ea38Locals mem_Allocator_reallocAdvanced__anon_de801945ea38Exit) with
            | .br88 v88 => (do
              let i102 ← pure i39.len
              let i103 ← pure (v40)
              let i104 ← pure (i102)
              let i105 ← pure (Zig.min false i103 i104)
              let i106 ← pure v88
              let i107 ← pure (i105)
              let i108 ← Zig.sub false i107 (0 : BitVec 64) (safe := false)
              let i109 ← pure (⟨i106, i108⟩ : Zig.Slice)
              let i110 ← pure i39.ptr
              let i111 ← pure i110
              let i112 ← pure (i105)
              let i113 ← Zig.sub false i112 (0 : BitVec 64) (safe := false)
              let i114 ← pure i39.len
              let i115 ← pure (Zig.le false i112 i114)
              match ← ((do
                if i115 then (do
                  pure .br116)
                else (do
                  throw (.site mem_Allocator_reallocAdvanced__anon_de801945ea38Locals 119 .outOfBounds))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_de801945ea38Locals mem_Allocator_reallocAdvanced__anon_de801945ea38Exit) with
              | .br116 => (do
                let i121 ← Zig.callMC (Zig.checkSliceEnd i39.len (0 : BitVec 64) i113 0 >>= fun _ => pure (⟨i111, i113⟩ : Zig.Slice))
                let i122 ← pure i109.len
                let i123 ← pure i121.len
                let i124 ← pure (i122 == i123)
                match ← ((do
                  if i124 then (do
                    pure .br125)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_de801945ea38Locals 128 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_de801945ea38Locals mem_Allocator_reallocAdvanced__anon_de801945ea38Exit) with
                | .br125 => (do
                  let i130 ← pure i121.ptr
                  let i131 ← pure i109.ptr
                  let i132 ← Zig.callMC (Zig.ptrProject i130 (·.elem 1 i122))
                  let i133 ← Zig.callMC (Zig.ptrProject i131 (·.elem 1 i122))
                  let i134 ← Zig.callMC (Zig.ptrLe i132 i131)
                  let i135 ← Zig.callMC (Zig.ptrLe i133 i130)
                  let i136 ← pure (i134 || i135)
                  match ← ((do
                    if i136 then (do
                      pure .br137)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_de801945ea38Locals 140 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_de801945ea38Locals mem_Allocator_reallocAdvanced__anon_de801945ea38Exit) with
                  | .br137 => (do
                    let _i142 ← Zig.callMC (Zig.memcpy 1 1 1 i109.ptr i130 i109.len i121.len)
                    let _i143 ← pure i39.len
                    let _i144 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i39.ptr i39.len none)
                    let i145 ← Zig.callRC (mem_Alignment_fromByteUnits (8 : BitVec 64))
                    match ← ((do
                      let i147 ← pure ((p0).vtable)
                      let i148 ← Zig.callMC (Zig.ptrProject i147 (·.add 24))
                      let i149 ← Zig.load (Zig.Ptr) 8 i148
                      let i150 ← pure ((p0).ptr)
                      let _i151 ← (Zig.callC (Zig.extCall (Ext.call2 i149 i150 i39 i145 p3)))
                      pure .br146) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_de801945ea38Locals mem_Allocator_reallocAdvanced__anon_de801945ea38Exit) with
                    | .br146 => (do
                      let i153 ← pure v88
                      let i154 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                      let i155 ← pure (⟨i153, i154⟩ : Zig.Slice)
                      let i156 ← pure i155.ptr
                      let i157 ← pure i155.len
                      let i158 ← pure (i157 == (0 : BitVec 64))
                      let i159 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i156)))
                      let i160 ← pure (i159 &&& (7 : BitVec 64))
                      let i161 ← pure (i160 == (0 : BitVec 64))
                      let i162 ← pure (i158 || i161)
                      match ← ((do
                        if i162 then (do
                          pure .br163)
                        else (do
                          throw (.site mem_Allocator_reallocAdvanced__anon_de801945ea38Locals 166 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_de801945ea38Locals mem_Allocator_reallocAdvanced__anon_de801945ea38Exit) with
                      | .br163 => (do
                        let i168 ← Zig.rem false i157 (8 : BitVec 64)
                        let i169 ← pure (i168 == (0 : BitVec 64))
                        match ← ((do
                          if i169 then (do
                            pure .br170)
                          else (do
                            throw (.site mem_Allocator_reallocAdvanced__anon_de801945ea38Locals 173 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_de801945ea38Locals mem_Allocator_reallocAdvanced__anon_de801945ea38Exit) with
                        | .br170 => (do
                          let i175 ← Zig.divExact false i157 (8 : BitVec 64)
                          let i176 ← Zig.callMC (Zig.checkAlign 8 i156 >>= fun _ => pure i156)
                          let i177 ← pure (⟨i176, i175⟩ : Zig.Slice)
                          let i178 ← pure ((.ok i177) : Except Zig.ErrName (Zig.Slice))
                          pure (.ret i178))
                        | e => pure e)
                      | e => pure e)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_de801945ea38Locals mem_Allocator_reallocAdvanced__anon_de801945ea38Exit).run' { (default : mem_Allocator_reallocAdvanced__anon_de801945ea38Locals) with local21 := s21 }
  Zig.free s21
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_reallocAdvanced__anon_de801945ea38

structure mem_Allocator_realloc__anon_6b9ac43c6455Locals where
  deriving Inhabited

inductive mem_Allocator_realloc__anon_6b9ac43c6455Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_realloc__anon_6b9ac43c6455 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.callMC Zig.returnAddress
    let i4 ← Zig.callC (mem_Allocator_reallocAdvanced__anon_de801945ea38 p0 p1 p2 i3)
    pure (.ret i4)) : Zig.CM Tgt mem_Allocator_realloc__anon_6b9ac43c6455Locals mem_Allocator_realloc__anon_6b9ac43c6455Exit).run' (default : mem_Allocator_realloc__anon_6b9ac43c6455Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_realloc__anon_6b9ac43c6455

structure Buf_i48_8__1_appendLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_i48_8__1_appendExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br27
  | br39
  | br55
  | br63

def Buf_i48_8__1_append [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 48) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i15 ← pure (((← get).local3).len)
    let i16 ← Zig.add false i15 (2 : BitVec 64)
    let i17 ← Zig.callC (mem_Allocator_realloc__anon_6b9ac43c6455 p0 i13 i16)
    match i17 with
    | .error _ => (do
      let i19 ← Zig.callRC (Zig.unwrapErr i17)
      let i20 ← pure (i19)
      let i21 ← pure ((.error i20) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i21))
    | .ok v18 => (do
      let i24 ← pure (((← get).local3).len)
      let i25 ← pure v18.len
      let i26 ← pure (Zig.lt false i24 i25)
      match ← ((do
        if i26 then (do
          pure .br27)
        else (do
          throw (.site Buf_i48_8__1_appendLocals 30 .outOfBounds))) : Zig.CM Tgt Buf_i48_8__1_appendLocals Buf_i48_8__1_appendExit) with
      | .br27 => (do
        let i32 ← Zig.callMC (Zig.checkIndex v18.len i24) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 8 i24))
        let _i33 ← (letI : Zig.Enc (BitVec 48) := Zig.intEncExt .little true 48; Zig.store (α := BitVec 48) 8 i32 p2)
        let i35 ← pure (((← get).local3).len)
        let i36 ← Zig.add false i35 (1 : BitVec 64)
        let i37 ← pure v18.len
        let i38 ← pure (Zig.lt false i36 i37)
        match ← ((do
          if i38 then (do
            pure .br39)
          else (do
            throw (.site Buf_i48_8__1_appendLocals 42 .outOfBounds))) : Zig.CM Tgt Buf_i48_8__1_appendLocals Buf_i48_8__1_appendExit) with
        | .br39 => (do
          let i44 ← Zig.callMC (Zig.checkIndex v18.len i36) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 8 i36))
          let _i45 ← (letI : Zig.Enc (BitVec 48) := Zig.intEncExt .little true 48; Zig.store (α := BitVec 48) 8 i44 (-(1 : BitVec 48)))
          let i47 ← pure (((← get).local3).len)
          let i48 ← Zig.add false i47 (1 : BitVec 64)
          let i49 ← pure v18.ptr
          let i50 ← pure i49
          let i51 ← Zig.sub false i48 (0 : BitVec 64) (safe := false)
          let i52 ← pure v18.len
          let i53 ← Zig.add false i48 (1 : BitVec 64)
          let i54 ← pure (Zig.le false i53 i52)
          match ← ((do
            if i54 then (do
              pure .br55)
            else (do
              throw (.site Buf_i48_8__1_appendLocals 58 .outOfBounds))) : Zig.CM Tgt Buf_i48_8__1_appendLocals Buf_i48_8__1_appendExit) with
          | .br55 => (do
            let i60 ← Zig.callMC (Zig.checkSliceEnd v18.len (0 : BitVec 64) i51 1 >>= fun _ => pure (⟨i50, i51⟩ : Zig.Slice))
            let i61 ← Zig.callMC (Zig.checkSentinelIndex i60.len i51 >>= fun _ => (letI : Zig.Enc (BitVec 48) := Zig.intEncExt .little true 48; Zig.load (BitVec 48) 8 (i60.ptr.elem 8 i51)))
            let i62 ← pure ((-(1 : BitVec 48)) == i61)
            match ← ((do
              if i62 then (do
                pure .br63)
              else (do
                throw (.site Buf_i48_8__1_appendLocals 66 .panic))) : Zig.CM Tgt Buf_i48_8__1_appendLocals Buf_i48_8__1_appendExit) with
            | .br63 => (do
              let i68 ← pure ((.ok i60) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i68))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_i48_8__1_appendLocals Buf_i48_8__1_appendExit).run' (default : Buf_i48_8__1_appendLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_i48_8__1_append

structure mem_Allocator_allocWithOptionsRetAddr__anon_477ad816574dLocals where
  deriving Inhabited

inductive mem_Allocator_allocWithOptionsRetAddr__anon_477ad816574dExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br4 (v : Except Zig.ErrName (Zig.Slice))
  | br22
  | br35
  | br43

def mem_Allocator_allocWithOptionsRetAddr__anon_477ad816574d [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.add false p1 (1 : BitVec 64)
    match ← ((do
      let i5 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_9971196370c5 p0 i3 p2)
      match i5 with
      | .error _ => (do
        let i7 ← Zig.callRC (Zig.unwrapErr i5)
        let i8 ← pure ((.error i7) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i8))
      | .ok v6 => (do
        let i10 ← pure (v6)
        let i11 ← pure i10
        let i12 ← Zig.sub false i3 (0 : BitVec 64) (safe := false)
        let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
        let i14 ← pure ((.ok i13) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i14))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_477ad816574dLocals mem_Allocator_allocWithOptionsRetAddr__anon_477ad816574dExit) with
    | .br4 v4 => (do
      match v4 with
      | .error _ => (do
        let i17 ← Zig.callRC (Zig.unwrapErr v4)
        let i18 ← pure ((.error i17) : Except Zig.ErrName (Zig.Slice))
        pure (.ret i18))
      | .ok v16 => (do
        let i20 ← pure v16.len
        let i21 ← pure (Zig.lt false p1 i20)
        match ← ((do
          if i21 then (do
            pure .br22)
          else (do
            throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_477ad816574dLocals 25 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_477ad816574dLocals mem_Allocator_allocWithOptionsRetAddr__anon_477ad816574dExit) with
        | .br22 => (do
          let i27 ← Zig.callMC (Zig.checkIndex v16.len p1) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 8 p1))
          let _i28 ← (letI : Zig.Enc (BitVec 48) := Zig.intEncExt .little true 48; Zig.store (α := BitVec 48) 8 i27 (-(1 : BitVec 48)))
          let i29 ← pure v16.ptr
          let i30 ← pure i29
          let i31 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
          let i32 ← pure v16.len
          let i33 ← Zig.add false p1 (1 : BitVec 64)
          let i34 ← pure (Zig.le false i33 i32)
          match ← ((do
            if i34 then (do
              pure .br35)
            else (do
              throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_477ad816574dLocals 38 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_477ad816574dLocals mem_Allocator_allocWithOptionsRetAddr__anon_477ad816574dExit) with
          | .br35 => (do
            let i40 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i31 1 >>= fun _ => pure (⟨i30, i31⟩ : Zig.Slice))
            let i41 ← Zig.callMC (Zig.checkSentinelIndex i40.len i31 >>= fun _ => (letI : Zig.Enc (BitVec 48) := Zig.intEncExt .little true 48; Zig.load (BitVec 48) 8 (i40.ptr.elem 8 i31)))
            let i42 ← pure ((-(1 : BitVec 48)) == i41)
            match ← ((do
              if i42 then (do
                pure .br43)
              else (do
                throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_477ad816574dLocals 46 .panic))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_477ad816574dLocals mem_Allocator_allocWithOptionsRetAddr__anon_477ad816574dExit) with
            | .br43 => (do
              let i48 ← pure ((.ok i40) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i48))
            | e => pure e)
          | e => pure e)
        | e => pure e))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_477ad816574dLocals mem_Allocator_allocWithOptionsRetAddr__anon_477ad816574dExit).run' (default : mem_Allocator_allocWithOptionsRetAddr__anon_477ad816574dLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithOptionsRetAddr__anon_477ad816574d

structure mem_Allocator_allocSentinel__anon_a3b82e7f8cc8Locals where
  local4 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_allocSentinel__anon_a3b82e7f8cc8Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_allocSentinel__anon_a3b82e7f8cc8 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s4 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    let i3 ← Zig.callC (mem_Allocator_allocWithOptionsRetAddr__anon_477ad816574d p0 p1 i2)
    let i4 ← pure (← get).local4
    let _i5 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i4 i3)
    let i6 ← pure (i4)
    let i7 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i6)
    pure (.ret i7)) : Zig.CM Tgt mem_Allocator_allocSentinel__anon_a3b82e7f8cc8Locals mem_Allocator_allocSentinel__anon_a3b82e7f8cc8Exit).run' { (default : mem_Allocator_allocSentinel__anon_a3b82e7f8cc8Locals) with local4 := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_allocSentinel__anon_a3b82e7f8cc8

structure Buf_i48_8__1_makeLocals where
  deriving Inhabited

inductive Buf_i48_8__1_makeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def Buf_i48_8__1_make [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_allocSentinel__anon_a3b82e7f8cc8 p0 p1)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt Buf_i48_8__1_makeLocals Buf_i48_8__1_makeExit).run' (default : Buf_i48_8__1_makeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Buf_i48_8__1_make

structure mem_absorbSentinel__anon_c05d9e4f79b1Locals where
  local1 : Zig.Slice
  deriving Inhabited

inductive mem_absorbSentinel__anon_c05d9e4f79b1Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_c05d9e4f79b1 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i6 ← pure (((← get).local1).len)
    let i7 ← Zig.add false i6 (1 : BitVec 64)
    let i8 ← pure (((← get).local1).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM mem_absorbSentinel__anon_c05d9e4f79b1Locals mem_absorbSentinel__anon_c05d9e4f79b1Exit).run' (default : mem_absorbSentinel__anon_c05d9e4f79b1Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_c05d9e4f79b1

structure mem_Allocator_free__anon_4e49f828ac1fLocals where
  deriving Inhabited

inductive mem_Allocator_free__anon_4e49f828ac1fExit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_4e49f828ac1f [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_c05d9e4f79b1 p1)
    let i3 ← pure i2.ptr
    let i4 ← pure i2.len
    let i5 ← Zig.mul false i4 (8 : BitVec 64) (safe := false)
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, i5⟩ : Zig.Slice)
    match ← ((do
      let i9 ← pure i7.len
      let i10 ← pure (i9)
      let i11 ← pure (i10 == (0 : BitVec 64))
      if i11 then (do
        pure .ret)
      else (do
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_4e49f828ac1fLocals mem_Allocator_free__anon_4e49f828ac1fExit) with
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
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_4e49f828ac1fLocals mem_Allocator_free__anon_4e49f828ac1fExit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_4e49f828ac1fLocals mem_Allocator_free__anon_4e49f828ac1fExit).run' (default : mem_Allocator_free__anon_4e49f828ac1fLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_4e49f828ac1f

structure Buf_i48_8__1_releaseLocals where
  deriving Inhabited

inductive Buf_i48_8__1_releaseExit where
  | ret

def Buf_i48_8__1_release [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← Zig.callC (mem_Allocator_free__anon_4e49f828ac1f p0 p1)
    pure .ret) : Zig.CM Tgt Buf_i48_8__1_releaseLocals Buf_i48_8__1_releaseExit).run' (default : Buf_i48_8__1_releaseLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Buf_i48_8__1_release

structure Buf_i48_8__1_resizeLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_i48_8__1_resizeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br23
  | br36
  | br44

def Buf_i48_8__1_resize [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i14 ← Zig.add false p2 (1 : BitVec 64)
    let i15 ← Zig.callC (mem_Allocator_realloc__anon_6b9ac43c6455 p0 i13 i14)
    match i15 with
    | .error _ => (do
      let i17 ← Zig.callRC (Zig.unwrapErr i15)
      let i18 ← pure (i17)
      let i19 ← pure ((.error i18) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i19))
    | .ok v16 => (do
      let i21 ← pure v16.len
      let i22 ← pure (Zig.lt false p2 i21)
      match ← ((do
        if i22 then (do
          pure .br23)
        else (do
          throw (.site Buf_i48_8__1_resizeLocals 26 .outOfBounds))) : Zig.CM Tgt Buf_i48_8__1_resizeLocals Buf_i48_8__1_resizeExit) with
      | .br23 => (do
        let i28 ← Zig.callMC (Zig.checkIndex v16.len p2) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 8 p2))
        let _i29 ← (letI : Zig.Enc (BitVec 48) := Zig.intEncExt .little true 48; Zig.store (α := BitVec 48) 8 i28 (-(1 : BitVec 48)))
        let i30 ← pure v16.ptr
        let i31 ← pure i30
        let i32 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
        let i33 ← pure v16.len
        let i34 ← Zig.add false p2 (1 : BitVec 64)
        let i35 ← pure (Zig.le false i34 i33)
        match ← ((do
          if i35 then (do
            pure .br36)
          else (do
            throw (.site Buf_i48_8__1_resizeLocals 39 .outOfBounds))) : Zig.CM Tgt Buf_i48_8__1_resizeLocals Buf_i48_8__1_resizeExit) with
        | .br36 => (do
          let i41 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i32 1 >>= fun _ => pure (⟨i31, i32⟩ : Zig.Slice))
          let i42 ← Zig.callMC (Zig.checkSentinelIndex i41.len i32 >>= fun _ => (letI : Zig.Enc (BitVec 48) := Zig.intEncExt .little true 48; Zig.load (BitVec 48) 8 (i41.ptr.elem 8 i32)))
          let i43 ← pure ((-(1 : BitVec 48)) == i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site Buf_i48_8__1_resizeLocals 47 .panic))) : Zig.CM Tgt Buf_i48_8__1_resizeLocals Buf_i48_8__1_resizeExit) with
          | .br44 => (do
            let i49 ← pure ((.ok i41) : Except Zig.ErrName (Zig.Slice))
            pure (.ret i49))
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_i48_8__1_resizeLocals Buf_i48_8__1_resizeExit).run' (default : Buf_i48_8__1_resizeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_i48_8__1_resize

structure mem_absorbSentinel__anon_a3c9005c2ceeLocals where
  deriving Inhabited

inductive mem_absorbSentinel__anon_a3c9005c2ceeExit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_a3c9005c2cee (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    pure (.ret p0)) : Zig.MM mem_absorbSentinel__anon_a3c9005c2ceeLocals mem_absorbSentinel__anon_a3c9005c2ceeExit).run' (default : mem_absorbSentinel__anon_a3c9005c2ceeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_a3c9005c2cee

structure mem_Allocator_free__anon_9170b95486c6Locals where
  deriving Inhabited

inductive mem_Allocator_free__anon_9170b95486c6Exit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_9170b95486c6 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_a3c9005c2cee p1)
    let i3 ← pure i2.ptr
    let i4 ← pure i2.len
    let i5 ← Zig.mul false i4 (8 : BitVec 64) (safe := false)
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, i5⟩ : Zig.Slice)
    match ← ((do
      let i9 ← pure i7.len
      let i10 ← pure (i9)
      let i11 ← pure (i10 == (0 : BitVec 64))
      if i11 then (do
        pure .ret)
      else (do
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_9170b95486c6Locals mem_Allocator_free__anon_9170b95486c6Exit) with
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
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_9170b95486c6Locals mem_Allocator_free__anon_9170b95486c6Exit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_9170b95486c6Locals mem_Allocator_free__anon_9170b95486c6Exit).run' (default : mem_Allocator_free__anon_9170b95486c6Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_9170b95486c6

structure mem_Allocator_reallocAdvanced__anon_5e9267942072Locals where
  local21 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_reallocAdvanced__anon_5e9267942072Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br9 (v : Except Zig.ErrName (Zig.Slice))
  | br4
  | br27
  | br40 (v : BitVec 64)
  | br50 (v : Option (Zig.Ptr))
  | br70
  | br77
  | br48
  | br90 (v : Option (Zig.Ptr))
  | br88 (v : Zig.Ptr)
  | br116
  | br125
  | br137
  | br146
  | br163
  | br170

def mem_Allocator_reallocAdvanced__anon_5e9267942072 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) (p3 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s21 ← Zig.allocStack 24 8
  let e ← ((do
    match ← ((do
      let i5 ← pure p1.len
      let i6 ← pure (i5)
      let i7 ← pure (i6 == (0 : BitVec 64))
      if i7 then (do
        match ← ((do
          let i10 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_9971196370c5 p0 p2 p3)
          match i10 with
          | .error _ => (do
            let i12 ← Zig.callRC (Zig.unwrapErr i10)
            let i13 ← pure ((.error i12) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i13))
          | .ok v11 => (do
            let i15 ← pure (v11)
            let i16 ← pure i15
            let i17 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
            let i18 ← pure (⟨i16, i17⟩ : Zig.Slice)
            let i19 ← pure ((.ok i18) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i19))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_5e9267942072Locals mem_Allocator_reallocAdvanced__anon_5e9267942072Exit) with
        | .br9 v9 => (do
          let i21 ← pure (← get).local21
          let _i22 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i21 v9)
          let i23 ← pure (i21)
          let i24 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i23)
          pure (.ret i24))
        | e => pure e)
      else (do
        pure .br4)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_5e9267942072Locals mem_Allocator_reallocAdvanced__anon_5e9267942072Exit) with
    | .br4 => (do
      match ← ((do
        let i28 ← pure (p2)
        let i29 ← pure (i28 == (0 : BitVec 64))
        if i29 then (do
          let _i31 ← Zig.callC (mem_Allocator_free__anon_9170b95486c6 p0 p1)
          pure (.ret (.ok (⟨(⟨none, 18446744073709551608⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice) : Except Zig.ErrName (Zig.Slice))))
        else (do
          pure .br27)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_5e9267942072Locals mem_Allocator_reallocAdvanced__anon_5e9267942072Exit) with
      | .br27 => (do
        let i34 ← Zig.callMC (mem_absorbSentinel__anon_a3c9005c2cee p1)
        let i35 ← pure i34.ptr
        let i36 ← pure i34.len
        let i37 ← Zig.mul false i36 (8 : BitVec 64) (safe := false)
        let i38 ← pure (i35)
        let i39 ← pure (⟨i38, i37⟩ : Zig.Slice)
        match ← ((do
          let i41 ← Zig.callRC (math_mul__anon_44faaf286c79 (8 : BitVec 64) p2)
          let i42 ← pure (Zig.isNonErr i41)
          if i42 then (do
            let i44 ← Zig.callRC (Zig.unwrapPayload i41)
            pure (.br40 i44))
          else (do
            let _i46 ← Zig.callRC (Zig.unwrapErr i41)
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice))))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_5e9267942072Locals mem_Allocator_reallocAdvanced__anon_5e9267942072Exit) with
        | .br40 v40 => (do
          match ← ((do
            let i49 ← Zig.callRC (mem_Alignment_fromByteUnits (8 : BitVec 64))
            match ← ((do
              let i51 ← pure ((p0).vtable)
              let i52 ← Zig.callMC (Zig.ptrProject i51 (·.add 16))
              let i53 ← Zig.load (Zig.Ptr) 8 i52
              let i54 ← pure ((p0).ptr)
              let i55 ← (Zig.callC (Zig.extCall (Ext.call1 i53 i54 i39 i49 v40 p3)))
              pure (.br50 i55)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_5e9267942072Locals mem_Allocator_reallocAdvanced__anon_5e9267942072Exit) with
            | .br50 v50 => (do
              let i57 ← Zig.callRC (Zig.optPtrIsSome v50)
              if i57 then (do
                let i59 ← Zig.optPayload v50
                let i60 ← pure i59
                let i61 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                let i62 ← pure (⟨i60, i61⟩ : Zig.Slice)
                let i63 ← pure i62.ptr
                let i64 ← pure i62.len
                let i65 ← pure (i64 == (0 : BitVec 64))
                let i66 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i63)))
                let i67 ← pure (i66 &&& (7 : BitVec 64))
                let i68 ← pure (i67 == (0 : BitVec 64))
                let i69 ← pure (i65 || i68)
                match ← ((do
                  if i69 then (do
                    pure .br70)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_5e9267942072Locals 73 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_5e9267942072Locals mem_Allocator_reallocAdvanced__anon_5e9267942072Exit) with
                | .br70 => (do
                  let i75 ← Zig.rem false i64 (8 : BitVec 64)
                  let i76 ← pure (i75 == (0 : BitVec 64))
                  match ← ((do
                    if i76 then (do
                      pure .br77)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_5e9267942072Locals 80 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_5e9267942072Locals mem_Allocator_reallocAdvanced__anon_5e9267942072Exit) with
                  | .br77 => (do
                    let i82 ← Zig.divExact false i64 (8 : BitVec 64)
                    let i83 ← Zig.callMC (Zig.checkAlign 8 i63 >>= fun _ => pure i63)
                    let i84 ← pure (⟨i83, i82⟩ : Zig.Slice)
                    let i85 ← pure ((.ok i84) : Except Zig.ErrName (Zig.Slice))
                    pure (.ret i85))
                  | e => pure e)
                | e => pure e)
              else (do
                pure .br48))
            | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_5e9267942072Locals mem_Allocator_reallocAdvanced__anon_5e9267942072Exit) with
          | .br48 => (do
            match ← ((do
              let i89 ← Zig.callRC (mem_Alignment_fromByteUnits (8 : BitVec 64))
              match ← ((do
                let i91 ← pure ((p0).vtable)
                let i92 ← pure i91
                let i93 ← Zig.load (Zig.Ptr) 8 i92
                let i94 ← pure ((p0).ptr)
                let i95 ← (Zig.callC (Zig.extCall (Ext.call0 i93 i94 v40 i89 p3)))
                pure (.br90 i95)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_5e9267942072Locals mem_Allocator_reallocAdvanced__anon_5e9267942072Exit) with
              | .br90 v90 => (do
                let i97 ← Zig.callRC (Zig.optPtrIsSome v90)
                if i97 then (do
                  let i99 ← Zig.optPayload v90
                  pure (.br88 i99))
                else (do
                  pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice)))))
              | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_5e9267942072Locals mem_Allocator_reallocAdvanced__anon_5e9267942072Exit) with
            | .br88 v88 => (do
              let i102 ← pure i39.len
              let i103 ← pure (v40)
              let i104 ← pure (i102)
              let i105 ← pure (Zig.min false i103 i104)
              let i106 ← pure v88
              let i107 ← pure (i105)
              let i108 ← Zig.sub false i107 (0 : BitVec 64) (safe := false)
              let i109 ← pure (⟨i106, i108⟩ : Zig.Slice)
              let i110 ← pure i39.ptr
              let i111 ← pure i110
              let i112 ← pure (i105)
              let i113 ← Zig.sub false i112 (0 : BitVec 64) (safe := false)
              let i114 ← pure i39.len
              let i115 ← pure (Zig.le false i112 i114)
              match ← ((do
                if i115 then (do
                  pure .br116)
                else (do
                  throw (.site mem_Allocator_reallocAdvanced__anon_5e9267942072Locals 119 .outOfBounds))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_5e9267942072Locals mem_Allocator_reallocAdvanced__anon_5e9267942072Exit) with
              | .br116 => (do
                let i121 ← Zig.callMC (Zig.checkSliceEnd i39.len (0 : BitVec 64) i113 0 >>= fun _ => pure (⟨i111, i113⟩ : Zig.Slice))
                let i122 ← pure i109.len
                let i123 ← pure i121.len
                let i124 ← pure (i122 == i123)
                match ← ((do
                  if i124 then (do
                    pure .br125)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_5e9267942072Locals 128 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_5e9267942072Locals mem_Allocator_reallocAdvanced__anon_5e9267942072Exit) with
                | .br125 => (do
                  let i130 ← pure i121.ptr
                  let i131 ← pure i109.ptr
                  let i132 ← Zig.callMC (Zig.ptrProject i130 (·.elem 1 i122))
                  let i133 ← Zig.callMC (Zig.ptrProject i131 (·.elem 1 i122))
                  let i134 ← Zig.callMC (Zig.ptrLe i132 i131)
                  let i135 ← Zig.callMC (Zig.ptrLe i133 i130)
                  let i136 ← pure (i134 || i135)
                  match ← ((do
                    if i136 then (do
                      pure .br137)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_5e9267942072Locals 140 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_5e9267942072Locals mem_Allocator_reallocAdvanced__anon_5e9267942072Exit) with
                  | .br137 => (do
                    let _i142 ← Zig.callMC (Zig.memcpy 1 1 1 i109.ptr i130 i109.len i121.len)
                    let _i143 ← pure i39.len
                    let _i144 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i39.ptr i39.len none)
                    let i145 ← Zig.callRC (mem_Alignment_fromByteUnits (8 : BitVec 64))
                    match ← ((do
                      let i147 ← pure ((p0).vtable)
                      let i148 ← Zig.callMC (Zig.ptrProject i147 (·.add 24))
                      let i149 ← Zig.load (Zig.Ptr) 8 i148
                      let i150 ← pure ((p0).ptr)
                      let _i151 ← (Zig.callC (Zig.extCall (Ext.call2 i149 i150 i39 i145 p3)))
                      pure .br146) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_5e9267942072Locals mem_Allocator_reallocAdvanced__anon_5e9267942072Exit) with
                    | .br146 => (do
                      let i153 ← pure v88
                      let i154 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                      let i155 ← pure (⟨i153, i154⟩ : Zig.Slice)
                      let i156 ← pure i155.ptr
                      let i157 ← pure i155.len
                      let i158 ← pure (i157 == (0 : BitVec 64))
                      let i159 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i156)))
                      let i160 ← pure (i159 &&& (7 : BitVec 64))
                      let i161 ← pure (i160 == (0 : BitVec 64))
                      let i162 ← pure (i158 || i161)
                      match ← ((do
                        if i162 then (do
                          pure .br163)
                        else (do
                          throw (.site mem_Allocator_reallocAdvanced__anon_5e9267942072Locals 166 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_5e9267942072Locals mem_Allocator_reallocAdvanced__anon_5e9267942072Exit) with
                      | .br163 => (do
                        let i168 ← Zig.rem false i157 (8 : BitVec 64)
                        let i169 ← pure (i168 == (0 : BitVec 64))
                        match ← ((do
                          if i169 then (do
                            pure .br170)
                          else (do
                            throw (.site mem_Allocator_reallocAdvanced__anon_5e9267942072Locals 173 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_5e9267942072Locals mem_Allocator_reallocAdvanced__anon_5e9267942072Exit) with
                        | .br170 => (do
                          let i175 ← Zig.divExact false i157 (8 : BitVec 64)
                          let i176 ← Zig.callMC (Zig.checkAlign 8 i156 >>= fun _ => pure i156)
                          let i177 ← pure (⟨i176, i175⟩ : Zig.Slice)
                          let i178 ← pure ((.ok i177) : Except Zig.ErrName (Zig.Slice))
                          pure (.ret i178))
                        | e => pure e)
                      | e => pure e)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_5e9267942072Locals mem_Allocator_reallocAdvanced__anon_5e9267942072Exit).run' { (default : mem_Allocator_reallocAdvanced__anon_5e9267942072Locals) with local21 := s21 }
  Zig.free s21
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_reallocAdvanced__anon_5e9267942072

structure mem_Allocator_realloc__anon_c3de44ad626fLocals where
  deriving Inhabited

inductive mem_Allocator_realloc__anon_c3de44ad626fExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_realloc__anon_c3de44ad626f [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.callMC Zig.returnAddress
    let i4 ← Zig.callC (mem_Allocator_reallocAdvanced__anon_5e9267942072 p0 p1 p2 i3)
    pure (.ret i4)) : Zig.CM Tgt mem_Allocator_realloc__anon_c3de44ad626fLocals mem_Allocator_realloc__anon_c3de44ad626fExit).run' (default : mem_Allocator_realloc__anon_c3de44ad626fLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_realloc__anon_c3de44ad626f

structure Buf_i64_8_9223372036854775807_appendLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_i64_8_9223372036854775807_appendExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br27
  | br39
  | br55
  | br63

def Buf_i64_8_9223372036854775807_append [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i15 ← pure (((← get).local3).len)
    let i16 ← Zig.add false i15 (2 : BitVec 64)
    let i17 ← Zig.callC (mem_Allocator_realloc__anon_c3de44ad626f p0 i13 i16)
    match i17 with
    | .error _ => (do
      let i19 ← Zig.callRC (Zig.unwrapErr i17)
      let i20 ← pure (i19)
      let i21 ← pure ((.error i20) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i21))
    | .ok v18 => (do
      let i24 ← pure (((← get).local3).len)
      let i25 ← pure v18.len
      let i26 ← pure (Zig.lt false i24 i25)
      match ← ((do
        if i26 then (do
          pure .br27)
        else (do
          throw (.site Buf_i64_8_9223372036854775807_appendLocals 30 .outOfBounds))) : Zig.CM Tgt Buf_i64_8_9223372036854775807_appendLocals Buf_i64_8_9223372036854775807_appendExit) with
      | .br27 => (do
        let i32 ← Zig.callMC (Zig.checkIndex v18.len i24) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 8 i24))
        let _i33 ← Zig.store (α := BitVec 64) 8 i32 p2
        let i35 ← pure (((← get).local3).len)
        let i36 ← Zig.add false i35 (1 : BitVec 64)
        let i37 ← pure v18.len
        let i38 ← pure (Zig.lt false i36 i37)
        match ← ((do
          if i38 then (do
            pure .br39)
          else (do
            throw (.site Buf_i64_8_9223372036854775807_appendLocals 42 .outOfBounds))) : Zig.CM Tgt Buf_i64_8_9223372036854775807_appendLocals Buf_i64_8_9223372036854775807_appendExit) with
        | .br39 => (do
          let i44 ← Zig.callMC (Zig.checkIndex v18.len i36) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 8 i36))
          let _i45 ← Zig.store (α := BitVec 64) 8 i44 (9223372036854775807 : BitVec 64)
          let i47 ← pure (((← get).local3).len)
          let i48 ← Zig.add false i47 (1 : BitVec 64)
          let i49 ← pure v18.ptr
          let i50 ← pure i49
          let i51 ← Zig.sub false i48 (0 : BitVec 64) (safe := false)
          let i52 ← pure v18.len
          let i53 ← Zig.add false i48 (1 : BitVec 64)
          let i54 ← pure (Zig.le false i53 i52)
          match ← ((do
            if i54 then (do
              pure .br55)
            else (do
              throw (.site Buf_i64_8_9223372036854775807_appendLocals 58 .outOfBounds))) : Zig.CM Tgt Buf_i64_8_9223372036854775807_appendLocals Buf_i64_8_9223372036854775807_appendExit) with
          | .br55 => (do
            let i60 ← Zig.callMC (Zig.checkSliceEnd v18.len (0 : BitVec 64) i51 1 >>= fun _ => pure (⟨i50, i51⟩ : Zig.Slice))
            let i61 ← Zig.callMC (Zig.checkSentinelIndex i60.len i51 >>= fun _ => Zig.load (BitVec 64) 8 (i60.ptr.elem 8 i51))
            let i62 ← pure ((9223372036854775807 : BitVec 64) == i61)
            match ← ((do
              if i62 then (do
                pure .br63)
              else (do
                throw (.site Buf_i64_8_9223372036854775807_appendLocals 66 .panic))) : Zig.CM Tgt Buf_i64_8_9223372036854775807_appendLocals Buf_i64_8_9223372036854775807_appendExit) with
            | .br63 => (do
              let i68 ← pure ((.ok i60) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i68))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_i64_8_9223372036854775807_appendLocals Buf_i64_8_9223372036854775807_appendExit).run' (default : Buf_i64_8_9223372036854775807_appendLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_i64_8_9223372036854775807_append

structure mem_Allocator_allocWithOptionsRetAddr__anon_1cf4491b436cLocals where
  deriving Inhabited

inductive mem_Allocator_allocWithOptionsRetAddr__anon_1cf4491b436cExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br4 (v : Except Zig.ErrName (Zig.Slice))
  | br22
  | br35
  | br43

def mem_Allocator_allocWithOptionsRetAddr__anon_1cf4491b436c [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.add false p1 (1 : BitVec 64)
    match ← ((do
      let i5 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_9971196370c5 p0 i3 p2)
      match i5 with
      | .error _ => (do
        let i7 ← Zig.callRC (Zig.unwrapErr i5)
        let i8 ← pure ((.error i7) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i8))
      | .ok v6 => (do
        let i10 ← pure (v6)
        let i11 ← pure i10
        let i12 ← Zig.sub false i3 (0 : BitVec 64) (safe := false)
        let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
        let i14 ← pure ((.ok i13) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i14))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_1cf4491b436cLocals mem_Allocator_allocWithOptionsRetAddr__anon_1cf4491b436cExit) with
    | .br4 v4 => (do
      match v4 with
      | .error _ => (do
        let i17 ← Zig.callRC (Zig.unwrapErr v4)
        let i18 ← pure ((.error i17) : Except Zig.ErrName (Zig.Slice))
        pure (.ret i18))
      | .ok v16 => (do
        let i20 ← pure v16.len
        let i21 ← pure (Zig.lt false p1 i20)
        match ← ((do
          if i21 then (do
            pure .br22)
          else (do
            throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_1cf4491b436cLocals 25 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_1cf4491b436cLocals mem_Allocator_allocWithOptionsRetAddr__anon_1cf4491b436cExit) with
        | .br22 => (do
          let i27 ← Zig.callMC (Zig.checkIndex v16.len p1) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 8 p1))
          let _i28 ← Zig.store (α := BitVec 64) 8 i27 (9223372036854775807 : BitVec 64)
          let i29 ← pure v16.ptr
          let i30 ← pure i29
          let i31 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
          let i32 ← pure v16.len
          let i33 ← Zig.add false p1 (1 : BitVec 64)
          let i34 ← pure (Zig.le false i33 i32)
          match ← ((do
            if i34 then (do
              pure .br35)
            else (do
              throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_1cf4491b436cLocals 38 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_1cf4491b436cLocals mem_Allocator_allocWithOptionsRetAddr__anon_1cf4491b436cExit) with
          | .br35 => (do
            let i40 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i31 1 >>= fun _ => pure (⟨i30, i31⟩ : Zig.Slice))
            let i41 ← Zig.callMC (Zig.checkSentinelIndex i40.len i31 >>= fun _ => Zig.load (BitVec 64) 8 (i40.ptr.elem 8 i31))
            let i42 ← pure ((9223372036854775807 : BitVec 64) == i41)
            match ← ((do
              if i42 then (do
                pure .br43)
              else (do
                throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_1cf4491b436cLocals 46 .panic))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_1cf4491b436cLocals mem_Allocator_allocWithOptionsRetAddr__anon_1cf4491b436cExit) with
            | .br43 => (do
              let i48 ← pure ((.ok i40) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i48))
            | e => pure e)
          | e => pure e)
        | e => pure e))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_1cf4491b436cLocals mem_Allocator_allocWithOptionsRetAddr__anon_1cf4491b436cExit).run' (default : mem_Allocator_allocWithOptionsRetAddr__anon_1cf4491b436cLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithOptionsRetAddr__anon_1cf4491b436c

structure mem_Allocator_allocSentinel__anon_6047ee670bafLocals where
  local4 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_allocSentinel__anon_6047ee670bafExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_allocSentinel__anon_6047ee670baf [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s4 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    let i3 ← Zig.callC (mem_Allocator_allocWithOptionsRetAddr__anon_1cf4491b436c p0 p1 i2)
    let i4 ← pure (← get).local4
    let _i5 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i4 i3)
    let i6 ← pure (i4)
    let i7 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i6)
    pure (.ret i7)) : Zig.CM Tgt mem_Allocator_allocSentinel__anon_6047ee670bafLocals mem_Allocator_allocSentinel__anon_6047ee670bafExit).run' { (default : mem_Allocator_allocSentinel__anon_6047ee670bafLocals) with local4 := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_allocSentinel__anon_6047ee670baf

structure Buf_i64_8_9223372036854775807_makeLocals where
  deriving Inhabited

inductive Buf_i64_8_9223372036854775807_makeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def Buf_i64_8_9223372036854775807_make [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_allocSentinel__anon_6047ee670baf p0 p1)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt Buf_i64_8_9223372036854775807_makeLocals Buf_i64_8_9223372036854775807_makeExit).run' (default : Buf_i64_8_9223372036854775807_makeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Buf_i64_8_9223372036854775807_make

structure mem_absorbSentinel__anon_1fab5cbafbc8Locals where
  local1 : Zig.Slice
  deriving Inhabited

inductive mem_absorbSentinel__anon_1fab5cbafbc8Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_1fab5cbafbc8 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i6 ← pure (((← get).local1).len)
    let i7 ← Zig.add false i6 (1 : BitVec 64)
    let i8 ← pure (((← get).local1).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM mem_absorbSentinel__anon_1fab5cbafbc8Locals mem_absorbSentinel__anon_1fab5cbafbc8Exit).run' (default : mem_absorbSentinel__anon_1fab5cbafbc8Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_1fab5cbafbc8

structure mem_Allocator_free__anon_7a37d5e062a6Locals where
  deriving Inhabited

inductive mem_Allocator_free__anon_7a37d5e062a6Exit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_7a37d5e062a6 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_1fab5cbafbc8 p1)
    let i3 ← pure i2.ptr
    let i4 ← pure i2.len
    let i5 ← Zig.mul false i4 (8 : BitVec 64) (safe := false)
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, i5⟩ : Zig.Slice)
    match ← ((do
      let i9 ← pure i7.len
      let i10 ← pure (i9)
      let i11 ← pure (i10 == (0 : BitVec 64))
      if i11 then (do
        pure .ret)
      else (do
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_7a37d5e062a6Locals mem_Allocator_free__anon_7a37d5e062a6Exit) with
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
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_7a37d5e062a6Locals mem_Allocator_free__anon_7a37d5e062a6Exit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_7a37d5e062a6Locals mem_Allocator_free__anon_7a37d5e062a6Exit).run' (default : mem_Allocator_free__anon_7a37d5e062a6Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_7a37d5e062a6

structure Buf_i64_8_9223372036854775807_releaseLocals where
  deriving Inhabited

inductive Buf_i64_8_9223372036854775807_releaseExit where
  | ret

def Buf_i64_8_9223372036854775807_release [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← Zig.callC (mem_Allocator_free__anon_7a37d5e062a6 p0 p1)
    pure .ret) : Zig.CM Tgt Buf_i64_8_9223372036854775807_releaseLocals Buf_i64_8_9223372036854775807_releaseExit).run' (default : Buf_i64_8_9223372036854775807_releaseLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Buf_i64_8_9223372036854775807_release

structure Buf_i64_8_9223372036854775807_resizeLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_i64_8_9223372036854775807_resizeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br23
  | br36
  | br44

def Buf_i64_8_9223372036854775807_resize [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i14 ← Zig.add false p2 (1 : BitVec 64)
    let i15 ← Zig.callC (mem_Allocator_realloc__anon_c3de44ad626f p0 i13 i14)
    match i15 with
    | .error _ => (do
      let i17 ← Zig.callRC (Zig.unwrapErr i15)
      let i18 ← pure (i17)
      let i19 ← pure ((.error i18) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i19))
    | .ok v16 => (do
      let i21 ← pure v16.len
      let i22 ← pure (Zig.lt false p2 i21)
      match ← ((do
        if i22 then (do
          pure .br23)
        else (do
          throw (.site Buf_i64_8_9223372036854775807_resizeLocals 26 .outOfBounds))) : Zig.CM Tgt Buf_i64_8_9223372036854775807_resizeLocals Buf_i64_8_9223372036854775807_resizeExit) with
      | .br23 => (do
        let i28 ← Zig.callMC (Zig.checkIndex v16.len p2) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 8 p2))
        let _i29 ← Zig.store (α := BitVec 64) 8 i28 (9223372036854775807 : BitVec 64)
        let i30 ← pure v16.ptr
        let i31 ← pure i30
        let i32 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
        let i33 ← pure v16.len
        let i34 ← Zig.add false p2 (1 : BitVec 64)
        let i35 ← pure (Zig.le false i34 i33)
        match ← ((do
          if i35 then (do
            pure .br36)
          else (do
            throw (.site Buf_i64_8_9223372036854775807_resizeLocals 39 .outOfBounds))) : Zig.CM Tgt Buf_i64_8_9223372036854775807_resizeLocals Buf_i64_8_9223372036854775807_resizeExit) with
        | .br36 => (do
          let i41 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i32 1 >>= fun _ => pure (⟨i31, i32⟩ : Zig.Slice))
          let i42 ← Zig.callMC (Zig.checkSentinelIndex i41.len i32 >>= fun _ => Zig.load (BitVec 64) 8 (i41.ptr.elem 8 i32))
          let i43 ← pure ((9223372036854775807 : BitVec 64) == i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site Buf_i64_8_9223372036854775807_resizeLocals 47 .panic))) : Zig.CM Tgt Buf_i64_8_9223372036854775807_resizeLocals Buf_i64_8_9223372036854775807_resizeExit) with
          | .br44 => (do
            let i49 ← pure ((.ok i41) : Except Zig.ErrName (Zig.Slice))
            pure (.ret i49))
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_i64_8_9223372036854775807_resizeLocals Buf_i64_8_9223372036854775807_resizeExit).run' (default : Buf_i64_8_9223372036854775807_resizeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_i64_8_9223372036854775807_resize

structure mem_absorbSentinel__anon_8b6677a127b4Locals where
  deriving Inhabited

inductive mem_absorbSentinel__anon_8b6677a127b4Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_8b6677a127b4 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    pure (.ret p0)) : Zig.MM mem_absorbSentinel__anon_8b6677a127b4Locals mem_absorbSentinel__anon_8b6677a127b4Exit).run' (default : mem_absorbSentinel__anon_8b6677a127b4Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_8b6677a127b4

structure mem_Allocator_free__anon_fcd8d69c9aacLocals where
  deriving Inhabited

inductive mem_Allocator_free__anon_fcd8d69c9aacExit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_fcd8d69c9aac [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_8b6677a127b4 p1)
    let i3 ← pure i2.ptr
    let i4 ← pure i2.len
    let i5 ← Zig.mul false i4 (1 : BitVec 64) (safe := false)
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, i5⟩ : Zig.Slice)
    match ← ((do
      let i9 ← pure i7.len
      let i10 ← pure (i9)
      let i11 ← pure (i10 == (0 : BitVec 64))
      if i11 then (do
        pure .ret)
      else (do
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_fcd8d69c9aacLocals mem_Allocator_free__anon_fcd8d69c9aacExit) with
    | .br8 => (do
      let _i15 ← pure i7.len
      let _i16 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i7.ptr i7.len none)
      let i17 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
      let i18 ← Zig.callMC Zig.returnAddress
      match ← ((do
        let i20 ← pure ((p0).vtable)
        let i21 ← Zig.callMC (Zig.ptrProject i20 (·.add 24))
        let i22 ← Zig.load (Zig.Ptr) 8 i21
        let i23 ← pure ((p0).ptr)
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_fcd8d69c9aacLocals mem_Allocator_free__anon_fcd8d69c9aacExit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_fcd8d69c9aacLocals mem_Allocator_free__anon_fcd8d69c9aacExit).run' (default : mem_Allocator_free__anon_fcd8d69c9aacLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_fcd8d69c9aac

structure mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Locals where
  local21 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br9 (v : Except Zig.ErrName (Zig.Slice))
  | br4
  | br27
  | br40 (v : BitVec 64)
  | br50 (v : Option (Zig.Ptr))
  | br48
  | br73 (v : Option (Zig.Ptr))
  | br71 (v : Zig.Ptr)
  | br99
  | br108
  | br120
  | br129

def mem_Allocator_reallocAdvanced__anon_ae504a75f4f5 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) (p3 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s21 ← Zig.allocStack 24 8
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
            let i15 ← pure (v11)
            let i16 ← pure i15
            let i17 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
            let i18 ← pure (⟨i16, i17⟩ : Zig.Slice)
            let i19 ← pure ((.ok i18) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i19))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Locals mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Exit) with
        | .br9 v9 => (do
          let i21 ← pure (← get).local21
          let _i22 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i21 v9)
          let i23 ← pure (i21)
          let i24 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i23)
          pure (.ret i24))
        | e => pure e)
      else (do
        pure .br4)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Locals mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Exit) with
    | .br4 => (do
      match ← ((do
        let i28 ← pure (p2)
        let i29 ← pure (i28 == (0 : BitVec 64))
        if i29 then (do
          let _i31 ← Zig.callC (mem_Allocator_free__anon_fcd8d69c9aac p0 p1)
          pure (.ret (.ok (⟨(⟨none, 18446744073709551615⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice) : Except Zig.ErrName (Zig.Slice))))
        else (do
          pure .br27)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Locals mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Exit) with
      | .br27 => (do
        let i34 ← Zig.callMC (mem_absorbSentinel__anon_8b6677a127b4 p1)
        let i35 ← pure i34.ptr
        let i36 ← pure i34.len
        let i37 ← Zig.mul false i36 (1 : BitVec 64) (safe := false)
        let i38 ← pure (i35)
        let i39 ← pure (⟨i38, i37⟩ : Zig.Slice)
        match ← ((do
          let i41 ← Zig.callRC (math_mul__anon_44faaf286c79 (1 : BitVec 64) p2)
          let i42 ← pure (Zig.isNonErr i41)
          if i42 then (do
            let i44 ← Zig.callRC (Zig.unwrapPayload i41)
            pure (.br40 i44))
          else (do
            let _i46 ← Zig.callRC (Zig.unwrapErr i41)
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice))))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Locals mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Exit) with
        | .br40 v40 => (do
          match ← ((do
            let i49 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
            match ← ((do
              let i51 ← pure ((p0).vtable)
              let i52 ← Zig.callMC (Zig.ptrProject i51 (·.add 16))
              let i53 ← Zig.load (Zig.Ptr) 8 i52
              let i54 ← pure ((p0).ptr)
              let i55 ← (Zig.callC (Zig.extCall (Ext.call1 i53 i54 i39 i49 v40 p3)))
              pure (.br50 i55)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Locals mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Exit) with
            | .br50 v50 => (do
              let i57 ← Zig.callRC (Zig.optPtrIsSome v50)
              if i57 then (do
                let i59 ← Zig.optPayload v50
                let i60 ← pure i59
                let i61 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                let i62 ← pure (⟨i60, i61⟩ : Zig.Slice)
                let i63 ← pure i62.ptr
                let i64 ← pure i62.len
                let i65 ← Zig.mul false i64 (1 : BitVec 64) (safe := false)
                let i66 ← pure (i63)
                let i67 ← pure (⟨i66, i65⟩ : Zig.Slice)
                let i68 ← pure ((.ok i67) : Except Zig.ErrName (Zig.Slice))
                pure (.ret i68))
              else (do
                pure .br48))
            | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Locals mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Exit) with
          | .br48 => (do
            match ← ((do
              let i72 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
              match ← ((do
                let i74 ← pure ((p0).vtable)
                let i75 ← pure i74
                let i76 ← Zig.load (Zig.Ptr) 8 i75
                let i77 ← pure ((p0).ptr)
                let i78 ← (Zig.callC (Zig.extCall (Ext.call0 i76 i77 v40 i72 p3)))
                pure (.br73 i78)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Locals mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Exit) with
              | .br73 v73 => (do
                let i80 ← Zig.callRC (Zig.optPtrIsSome v73)
                if i80 then (do
                  let i82 ← Zig.optPayload v73
                  pure (.br71 i82))
                else (do
                  pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice)))))
              | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Locals mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Exit) with
            | .br71 v71 => (do
              let i85 ← pure i39.len
              let i86 ← pure (v40)
              let i87 ← pure (i85)
              let i88 ← pure (Zig.min false i86 i87)
              let i89 ← pure v71
              let i90 ← pure (i88)
              let i91 ← Zig.sub false i90 (0 : BitVec 64) (safe := false)
              let i92 ← pure (⟨i89, i91⟩ : Zig.Slice)
              let i93 ← pure i39.ptr
              let i94 ← pure i93
              let i95 ← pure (i88)
              let i96 ← Zig.sub false i95 (0 : BitVec 64) (safe := false)
              let i97 ← pure i39.len
              let i98 ← pure (Zig.le false i95 i97)
              match ← ((do
                if i98 then (do
                  pure .br99)
                else (do
                  throw (.site mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Locals 102 .outOfBounds))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Locals mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Exit) with
              | .br99 => (do
                let i104 ← Zig.callMC (Zig.checkSliceEnd i39.len (0 : BitVec 64) i96 0 >>= fun _ => pure (⟨i94, i96⟩ : Zig.Slice))
                let i105 ← pure i92.len
                let i106 ← pure i104.len
                let i107 ← pure (i105 == i106)
                match ← ((do
                  if i107 then (do
                    pure .br108)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Locals 111 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Locals mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Exit) with
                | .br108 => (do
                  let i113 ← pure i104.ptr
                  let i114 ← pure i92.ptr
                  let i115 ← Zig.callMC (Zig.ptrProject i113 (·.elem 1 i105))
                  let i116 ← Zig.callMC (Zig.ptrProject i114 (·.elem 1 i105))
                  let i117 ← Zig.callMC (Zig.ptrLe i115 i114)
                  let i118 ← Zig.callMC (Zig.ptrLe i116 i113)
                  let i119 ← pure (i117 || i118)
                  match ← ((do
                    if i119 then (do
                      pure .br120)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Locals 123 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Locals mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Exit) with
                  | .br120 => (do
                    let _i125 ← Zig.callMC (Zig.memcpy 1 1 1 i92.ptr i113 i92.len i104.len)
                    let _i126 ← pure i39.len
                    let _i127 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i39.ptr i39.len none)
                    let i128 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
                    match ← ((do
                      let i130 ← pure ((p0).vtable)
                      let i131 ← Zig.callMC (Zig.ptrProject i130 (·.add 24))
                      let i132 ← Zig.load (Zig.Ptr) 8 i131
                      let i133 ← pure ((p0).ptr)
                      let _i134 ← (Zig.callC (Zig.extCall (Ext.call2 i132 i133 i39 i128 p3)))
                      pure .br129) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Locals mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Exit) with
                    | .br129 => (do
                      let i136 ← pure v71
                      let i137 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                      let i138 ← pure (⟨i136, i137⟩ : Zig.Slice)
                      let i139 ← pure i138.ptr
                      let i140 ← pure i138.len
                      let i141 ← Zig.mul false i140 (1 : BitVec 64) (safe := false)
                      let i142 ← pure (i139)
                      let i143 ← pure (⟨i142, i141⟩ : Zig.Slice)
                      let i144 ← pure ((.ok i143) : Except Zig.ErrName (Zig.Slice))
                      pure (.ret i144))
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Locals mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Exit).run' { (default : mem_Allocator_reallocAdvanced__anon_ae504a75f4f5Locals) with local21 := s21 }
  Zig.free s21
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_reallocAdvanced__anon_ae504a75f4f5

structure mem_Allocator_realloc__anon_030d00bc5ec1Locals where
  deriving Inhabited

inductive mem_Allocator_realloc__anon_030d00bc5ec1Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_realloc__anon_030d00bc5ec1 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.callMC Zig.returnAddress
    let i4 ← Zig.callC (mem_Allocator_reallocAdvanced__anon_ae504a75f4f5 p0 p1 p2 i3)
    pure (.ret i4)) : Zig.CM Tgt mem_Allocator_realloc__anon_030d00bc5ec1Locals mem_Allocator_realloc__anon_030d00bc5ec1Exit).run' (default : mem_Allocator_realloc__anon_030d00bc5ec1Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_realloc__anon_030d00bc5ec1

structure Buf_i8_1__1_appendLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_i8_1__1_appendExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br27
  | br39
  | br55
  | br63

def Buf_i8_1__1_append [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 8) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i15 ← pure (((← get).local3).len)
    let i16 ← Zig.add false i15 (2 : BitVec 64)
    let i17 ← Zig.callC (mem_Allocator_realloc__anon_030d00bc5ec1 p0 i13 i16)
    match i17 with
    | .error _ => (do
      let i19 ← Zig.callRC (Zig.unwrapErr i17)
      let i20 ← pure (i19)
      let i21 ← pure ((.error i20) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i21))
    | .ok v18 => (do
      let i24 ← pure (((← get).local3).len)
      let i25 ← pure v18.len
      let i26 ← pure (Zig.lt false i24 i25)
      match ← ((do
        if i26 then (do
          pure .br27)
        else (do
          throw (.site Buf_i8_1__1_appendLocals 30 .outOfBounds))) : Zig.CM Tgt Buf_i8_1__1_appendLocals Buf_i8_1__1_appendExit) with
      | .br27 => (do
        let i32 ← Zig.callMC (Zig.checkIndex v18.len i24) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 1 i24))
        let _i33 ← Zig.store (α := BitVec 8) 1 i32 p2
        let i35 ← pure (((← get).local3).len)
        let i36 ← Zig.add false i35 (1 : BitVec 64)
        let i37 ← pure v18.len
        let i38 ← pure (Zig.lt false i36 i37)
        match ← ((do
          if i38 then (do
            pure .br39)
          else (do
            throw (.site Buf_i8_1__1_appendLocals 42 .outOfBounds))) : Zig.CM Tgt Buf_i8_1__1_appendLocals Buf_i8_1__1_appendExit) with
        | .br39 => (do
          let i44 ← Zig.callMC (Zig.checkIndex v18.len i36) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 1 i36))
          let _i45 ← Zig.store (α := BitVec 8) 1 i44 (-(1 : BitVec 8))
          let i47 ← pure (((← get).local3).len)
          let i48 ← Zig.add false i47 (1 : BitVec 64)
          let i49 ← pure v18.ptr
          let i50 ← pure i49
          let i51 ← Zig.sub false i48 (0 : BitVec 64) (safe := false)
          let i52 ← pure v18.len
          let i53 ← Zig.add false i48 (1 : BitVec 64)
          let i54 ← pure (Zig.le false i53 i52)
          match ← ((do
            if i54 then (do
              pure .br55)
            else (do
              throw (.site Buf_i8_1__1_appendLocals 58 .outOfBounds))) : Zig.CM Tgt Buf_i8_1__1_appendLocals Buf_i8_1__1_appendExit) with
          | .br55 => (do
            let i60 ← Zig.callMC (Zig.checkSliceEnd v18.len (0 : BitVec 64) i51 1 >>= fun _ => pure (⟨i50, i51⟩ : Zig.Slice))
            let i61 ← Zig.callMC (Zig.checkSentinelIndex i60.len i51 >>= fun _ => Zig.load (BitVec 8) 1 (i60.ptr.elem 1 i51))
            let i62 ← pure ((-(1 : BitVec 8)) == i61)
            match ← ((do
              if i62 then (do
                pure .br63)
              else (do
                throw (.site Buf_i8_1__1_appendLocals 66 .panic))) : Zig.CM Tgt Buf_i8_1__1_appendLocals Buf_i8_1__1_appendExit) with
            | .br63 => (do
              let i68 ← pure ((.ok i60) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i68))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_i8_1__1_appendLocals Buf_i8_1__1_appendExit).run' (default : Buf_i8_1__1_appendLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_i8_1__1_append

structure mem_Allocator_allocWithOptionsRetAddr__anon_70ae4c65c7ecLocals where
  deriving Inhabited

inductive mem_Allocator_allocWithOptionsRetAddr__anon_70ae4c65c7ecExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br4 (v : Except Zig.ErrName (Zig.Slice))
  | br22
  | br35
  | br43

def mem_Allocator_allocWithOptionsRetAddr__anon_70ae4c65c7ec [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.add false p1 (1 : BitVec 64)
    match ← ((do
      let i5 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43 p0 i3 p2)
      match i5 with
      | .error _ => (do
        let i7 ← Zig.callRC (Zig.unwrapErr i5)
        let i8 ← pure ((.error i7) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i8))
      | .ok v6 => (do
        let i10 ← pure (v6)
        let i11 ← pure i10
        let i12 ← Zig.sub false i3 (0 : BitVec 64) (safe := false)
        let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
        let i14 ← pure ((.ok i13) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i14))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_70ae4c65c7ecLocals mem_Allocator_allocWithOptionsRetAddr__anon_70ae4c65c7ecExit) with
    | .br4 v4 => (do
      match v4 with
      | .error _ => (do
        let i17 ← Zig.callRC (Zig.unwrapErr v4)
        let i18 ← pure ((.error i17) : Except Zig.ErrName (Zig.Slice))
        pure (.ret i18))
      | .ok v16 => (do
        let i20 ← pure v16.len
        let i21 ← pure (Zig.lt false p1 i20)
        match ← ((do
          if i21 then (do
            pure .br22)
          else (do
            throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_70ae4c65c7ecLocals 25 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_70ae4c65c7ecLocals mem_Allocator_allocWithOptionsRetAddr__anon_70ae4c65c7ecExit) with
        | .br22 => (do
          let i27 ← Zig.callMC (Zig.checkIndex v16.len p1) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 1 p1))
          let _i28 ← Zig.store (α := BitVec 8) 1 i27 (-(1 : BitVec 8))
          let i29 ← pure v16.ptr
          let i30 ← pure i29
          let i31 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
          let i32 ← pure v16.len
          let i33 ← Zig.add false p1 (1 : BitVec 64)
          let i34 ← pure (Zig.le false i33 i32)
          match ← ((do
            if i34 then (do
              pure .br35)
            else (do
              throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_70ae4c65c7ecLocals 38 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_70ae4c65c7ecLocals mem_Allocator_allocWithOptionsRetAddr__anon_70ae4c65c7ecExit) with
          | .br35 => (do
            let i40 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i31 1 >>= fun _ => pure (⟨i30, i31⟩ : Zig.Slice))
            let i41 ← Zig.callMC (Zig.checkSentinelIndex i40.len i31 >>= fun _ => Zig.load (BitVec 8) 1 (i40.ptr.elem 1 i31))
            let i42 ← pure ((-(1 : BitVec 8)) == i41)
            match ← ((do
              if i42 then (do
                pure .br43)
              else (do
                throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_70ae4c65c7ecLocals 46 .panic))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_70ae4c65c7ecLocals mem_Allocator_allocWithOptionsRetAddr__anon_70ae4c65c7ecExit) with
            | .br43 => (do
              let i48 ← pure ((.ok i40) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i48))
            | e => pure e)
          | e => pure e)
        | e => pure e))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_70ae4c65c7ecLocals mem_Allocator_allocWithOptionsRetAddr__anon_70ae4c65c7ecExit).run' (default : mem_Allocator_allocWithOptionsRetAddr__anon_70ae4c65c7ecLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithOptionsRetAddr__anon_70ae4c65c7ec

structure mem_Allocator_allocSentinel__anon_1de84b22aa48Locals where
  local4 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_allocSentinel__anon_1de84b22aa48Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_allocSentinel__anon_1de84b22aa48 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s4 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    let i3 ← Zig.callC (mem_Allocator_allocWithOptionsRetAddr__anon_70ae4c65c7ec p0 p1 i2)
    let i4 ← pure (← get).local4
    let _i5 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i4 i3)
    let i6 ← pure (i4)
    let i7 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i6)
    pure (.ret i7)) : Zig.CM Tgt mem_Allocator_allocSentinel__anon_1de84b22aa48Locals mem_Allocator_allocSentinel__anon_1de84b22aa48Exit).run' { (default : mem_Allocator_allocSentinel__anon_1de84b22aa48Locals) with local4 := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_allocSentinel__anon_1de84b22aa48

structure Buf_i8_1__1_makeLocals where
  deriving Inhabited

inductive Buf_i8_1__1_makeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def Buf_i8_1__1_make [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_allocSentinel__anon_1de84b22aa48 p0 p1)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt Buf_i8_1__1_makeLocals Buf_i8_1__1_makeExit).run' (default : Buf_i8_1__1_makeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Buf_i8_1__1_make

structure mem_absorbSentinel__anon_53d9256d67e0Locals where
  local1 : Zig.Slice
  deriving Inhabited

inductive mem_absorbSentinel__anon_53d9256d67e0Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_53d9256d67e0 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i6 ← pure (((← get).local1).len)
    let i7 ← Zig.add false i6 (1 : BitVec 64)
    let i8 ← pure (((← get).local1).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM mem_absorbSentinel__anon_53d9256d67e0Locals mem_absorbSentinel__anon_53d9256d67e0Exit).run' (default : mem_absorbSentinel__anon_53d9256d67e0Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_53d9256d67e0

structure mem_Allocator_free__anon_cdb54049ab07Locals where
  deriving Inhabited

inductive mem_Allocator_free__anon_cdb54049ab07Exit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_cdb54049ab07 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_53d9256d67e0 p1)
    let i3 ← pure i2.ptr
    let i4 ← pure i2.len
    let i5 ← Zig.mul false i4 (1 : BitVec 64) (safe := false)
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, i5⟩ : Zig.Slice)
    match ← ((do
      let i9 ← pure i7.len
      let i10 ← pure (i9)
      let i11 ← pure (i10 == (0 : BitVec 64))
      if i11 then (do
        pure .ret)
      else (do
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_cdb54049ab07Locals mem_Allocator_free__anon_cdb54049ab07Exit) with
    | .br8 => (do
      let _i15 ← pure i7.len
      let _i16 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i7.ptr i7.len none)
      let i17 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
      let i18 ← Zig.callMC Zig.returnAddress
      match ← ((do
        let i20 ← pure ((p0).vtable)
        let i21 ← Zig.callMC (Zig.ptrProject i20 (·.add 24))
        let i22 ← Zig.load (Zig.Ptr) 8 i21
        let i23 ← pure ((p0).ptr)
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_cdb54049ab07Locals mem_Allocator_free__anon_cdb54049ab07Exit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_cdb54049ab07Locals mem_Allocator_free__anon_cdb54049ab07Exit).run' (default : mem_Allocator_free__anon_cdb54049ab07Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_cdb54049ab07

structure Buf_i8_1__1_releaseLocals where
  deriving Inhabited

inductive Buf_i8_1__1_releaseExit where
  | ret

def Buf_i8_1__1_release [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← Zig.callC (mem_Allocator_free__anon_cdb54049ab07 p0 p1)
    pure .ret) : Zig.CM Tgt Buf_i8_1__1_releaseLocals Buf_i8_1__1_releaseExit).run' (default : Buf_i8_1__1_releaseLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Buf_i8_1__1_release

structure Buf_i8_1__1_resizeLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_i8_1__1_resizeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br23
  | br36
  | br44

def Buf_i8_1__1_resize [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i14 ← Zig.add false p2 (1 : BitVec 64)
    let i15 ← Zig.callC (mem_Allocator_realloc__anon_030d00bc5ec1 p0 i13 i14)
    match i15 with
    | .error _ => (do
      let i17 ← Zig.callRC (Zig.unwrapErr i15)
      let i18 ← pure (i17)
      let i19 ← pure ((.error i18) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i19))
    | .ok v16 => (do
      let i21 ← pure v16.len
      let i22 ← pure (Zig.lt false p2 i21)
      match ← ((do
        if i22 then (do
          pure .br23)
        else (do
          throw (.site Buf_i8_1__1_resizeLocals 26 .outOfBounds))) : Zig.CM Tgt Buf_i8_1__1_resizeLocals Buf_i8_1__1_resizeExit) with
      | .br23 => (do
        let i28 ← Zig.callMC (Zig.checkIndex v16.len p2) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 1 p2))
        let _i29 ← Zig.store (α := BitVec 8) 1 i28 (-(1 : BitVec 8))
        let i30 ← pure v16.ptr
        let i31 ← pure i30
        let i32 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
        let i33 ← pure v16.len
        let i34 ← Zig.add false p2 (1 : BitVec 64)
        let i35 ← pure (Zig.le false i34 i33)
        match ← ((do
          if i35 then (do
            pure .br36)
          else (do
            throw (.site Buf_i8_1__1_resizeLocals 39 .outOfBounds))) : Zig.CM Tgt Buf_i8_1__1_resizeLocals Buf_i8_1__1_resizeExit) with
        | .br36 => (do
          let i41 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i32 1 >>= fun _ => pure (⟨i31, i32⟩ : Zig.Slice))
          let i42 ← Zig.callMC (Zig.checkSentinelIndex i41.len i32 >>= fun _ => Zig.load (BitVec 8) 1 (i41.ptr.elem 1 i32))
          let i43 ← pure ((-(1 : BitVec 8)) == i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site Buf_i8_1__1_resizeLocals 47 .panic))) : Zig.CM Tgt Buf_i8_1__1_resizeLocals Buf_i8_1__1_resizeExit) with
          | .br44 => (do
            let i49 ← pure ((.ok i41) : Except Zig.ErrName (Zig.Slice))
            pure (.ret i49))
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_i8_1__1_resizeLocals Buf_i8_1__1_resizeExit).run' (default : Buf_i8_1__1_resizeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_i8_1__1_resize

structure mem_absorbSentinel__anon_0c852f05c071Locals where
  deriving Inhabited

inductive mem_absorbSentinel__anon_0c852f05c071Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_0c852f05c071 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    pure (.ret p0)) : Zig.MM mem_absorbSentinel__anon_0c852f05c071Locals mem_absorbSentinel__anon_0c852f05c071Exit).run' (default : mem_absorbSentinel__anon_0c852f05c071Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_0c852f05c071

structure mem_Allocator_free__anon_e6c80aa8026aLocals where
  deriving Inhabited

inductive mem_Allocator_free__anon_e6c80aa8026aExit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_e6c80aa8026a [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_0c852f05c071 p1)
    let i3 ← pure i2.ptr
    let i4 ← pure i2.len
    let i5 ← Zig.mul false i4 (1 : BitVec 64) (safe := false)
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, i5⟩ : Zig.Slice)
    match ← ((do
      let i9 ← pure i7.len
      let i10 ← pure (i9)
      let i11 ← pure (i10 == (0 : BitVec 64))
      if i11 then (do
        pure .ret)
      else (do
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_e6c80aa8026aLocals mem_Allocator_free__anon_e6c80aa8026aExit) with
    | .br8 => (do
      let _i15 ← pure i7.len
      let _i16 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i7.ptr i7.len none)
      let i17 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
      let i18 ← Zig.callMC Zig.returnAddress
      match ← ((do
        let i20 ← pure ((p0).vtable)
        let i21 ← Zig.callMC (Zig.ptrProject i20 (·.add 24))
        let i22 ← Zig.load (Zig.Ptr) 8 i21
        let i23 ← pure ((p0).ptr)
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_e6c80aa8026aLocals mem_Allocator_free__anon_e6c80aa8026aExit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_e6c80aa8026aLocals mem_Allocator_free__anon_e6c80aa8026aExit).run' (default : mem_Allocator_free__anon_e6c80aa8026aLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_e6c80aa8026a

structure mem_Allocator_reallocAdvanced__anon_a5efb66bea65Locals where
  local21 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_reallocAdvanced__anon_a5efb66bea65Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br9 (v : Except Zig.ErrName (Zig.Slice))
  | br4
  | br27
  | br40 (v : BitVec 64)
  | br50 (v : Option (Zig.Ptr))
  | br48
  | br73 (v : Option (Zig.Ptr))
  | br71 (v : Zig.Ptr)
  | br99
  | br108
  | br120
  | br129

def mem_Allocator_reallocAdvanced__anon_a5efb66bea65 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) (p3 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s21 ← Zig.allocStack 24 8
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
            let i15 ← pure (v11)
            let i16 ← pure i15
            let i17 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
            let i18 ← pure (⟨i16, i17⟩ : Zig.Slice)
            let i19 ← pure ((.ok i18) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i19))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a5efb66bea65Locals mem_Allocator_reallocAdvanced__anon_a5efb66bea65Exit) with
        | .br9 v9 => (do
          let i21 ← pure (← get).local21
          let _i22 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i21 v9)
          let i23 ← pure (i21)
          let i24 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i23)
          pure (.ret i24))
        | e => pure e)
      else (do
        pure .br4)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a5efb66bea65Locals mem_Allocator_reallocAdvanced__anon_a5efb66bea65Exit) with
    | .br4 => (do
      match ← ((do
        let i28 ← pure (p2)
        let i29 ← pure (i28 == (0 : BitVec 64))
        if i29 then (do
          let _i31 ← Zig.callC (mem_Allocator_free__anon_e6c80aa8026a p0 p1)
          pure (.ret (.ok (⟨(⟨none, 18446744073709551615⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice) : Except Zig.ErrName (Zig.Slice))))
        else (do
          pure .br27)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a5efb66bea65Locals mem_Allocator_reallocAdvanced__anon_a5efb66bea65Exit) with
      | .br27 => (do
        let i34 ← Zig.callMC (mem_absorbSentinel__anon_0c852f05c071 p1)
        let i35 ← pure i34.ptr
        let i36 ← pure i34.len
        let i37 ← Zig.mul false i36 (1 : BitVec 64) (safe := false)
        let i38 ← pure (i35)
        let i39 ← pure (⟨i38, i37⟩ : Zig.Slice)
        match ← ((do
          let i41 ← Zig.callRC (math_mul__anon_44faaf286c79 (1 : BitVec 64) p2)
          let i42 ← pure (Zig.isNonErr i41)
          if i42 then (do
            let i44 ← Zig.callRC (Zig.unwrapPayload i41)
            pure (.br40 i44))
          else (do
            let _i46 ← Zig.callRC (Zig.unwrapErr i41)
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice))))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a5efb66bea65Locals mem_Allocator_reallocAdvanced__anon_a5efb66bea65Exit) with
        | .br40 v40 => (do
          match ← ((do
            let i49 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
            match ← ((do
              let i51 ← pure ((p0).vtable)
              let i52 ← Zig.callMC (Zig.ptrProject i51 (·.add 16))
              let i53 ← Zig.load (Zig.Ptr) 8 i52
              let i54 ← pure ((p0).ptr)
              let i55 ← (Zig.callC (Zig.extCall (Ext.call1 i53 i54 i39 i49 v40 p3)))
              pure (.br50 i55)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a5efb66bea65Locals mem_Allocator_reallocAdvanced__anon_a5efb66bea65Exit) with
            | .br50 v50 => (do
              let i57 ← Zig.callRC (Zig.optPtrIsSome v50)
              if i57 then (do
                let i59 ← Zig.optPayload v50
                let i60 ← pure i59
                let i61 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                let i62 ← pure (⟨i60, i61⟩ : Zig.Slice)
                let i63 ← pure i62.ptr
                let i64 ← pure i62.len
                let i65 ← Zig.mul false i64 (1 : BitVec 64) (safe := false)
                let i66 ← pure (i63)
                let i67 ← pure (⟨i66, i65⟩ : Zig.Slice)
                let i68 ← pure ((.ok i67) : Except Zig.ErrName (Zig.Slice))
                pure (.ret i68))
              else (do
                pure .br48))
            | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a5efb66bea65Locals mem_Allocator_reallocAdvanced__anon_a5efb66bea65Exit) with
          | .br48 => (do
            match ← ((do
              let i72 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
              match ← ((do
                let i74 ← pure ((p0).vtable)
                let i75 ← pure i74
                let i76 ← Zig.load (Zig.Ptr) 8 i75
                let i77 ← pure ((p0).ptr)
                let i78 ← (Zig.callC (Zig.extCall (Ext.call0 i76 i77 v40 i72 p3)))
                pure (.br73 i78)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a5efb66bea65Locals mem_Allocator_reallocAdvanced__anon_a5efb66bea65Exit) with
              | .br73 v73 => (do
                let i80 ← Zig.callRC (Zig.optPtrIsSome v73)
                if i80 then (do
                  let i82 ← Zig.optPayload v73
                  pure (.br71 i82))
                else (do
                  pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice)))))
              | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a5efb66bea65Locals mem_Allocator_reallocAdvanced__anon_a5efb66bea65Exit) with
            | .br71 v71 => (do
              let i85 ← pure i39.len
              let i86 ← pure (v40)
              let i87 ← pure (i85)
              let i88 ← pure (Zig.min false i86 i87)
              let i89 ← pure v71
              let i90 ← pure (i88)
              let i91 ← Zig.sub false i90 (0 : BitVec 64) (safe := false)
              let i92 ← pure (⟨i89, i91⟩ : Zig.Slice)
              let i93 ← pure i39.ptr
              let i94 ← pure i93
              let i95 ← pure (i88)
              let i96 ← Zig.sub false i95 (0 : BitVec 64) (safe := false)
              let i97 ← pure i39.len
              let i98 ← pure (Zig.le false i95 i97)
              match ← ((do
                if i98 then (do
                  pure .br99)
                else (do
                  throw (.site mem_Allocator_reallocAdvanced__anon_a5efb66bea65Locals 102 .outOfBounds))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a5efb66bea65Locals mem_Allocator_reallocAdvanced__anon_a5efb66bea65Exit) with
              | .br99 => (do
                let i104 ← Zig.callMC (Zig.checkSliceEnd i39.len (0 : BitVec 64) i96 0 >>= fun _ => pure (⟨i94, i96⟩ : Zig.Slice))
                let i105 ← pure i92.len
                let i106 ← pure i104.len
                let i107 ← pure (i105 == i106)
                match ← ((do
                  if i107 then (do
                    pure .br108)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_a5efb66bea65Locals 111 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a5efb66bea65Locals mem_Allocator_reallocAdvanced__anon_a5efb66bea65Exit) with
                | .br108 => (do
                  let i113 ← pure i104.ptr
                  let i114 ← pure i92.ptr
                  let i115 ← Zig.callMC (Zig.ptrProject i113 (·.elem 1 i105))
                  let i116 ← Zig.callMC (Zig.ptrProject i114 (·.elem 1 i105))
                  let i117 ← Zig.callMC (Zig.ptrLe i115 i114)
                  let i118 ← Zig.callMC (Zig.ptrLe i116 i113)
                  let i119 ← pure (i117 || i118)
                  match ← ((do
                    if i119 then (do
                      pure .br120)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_a5efb66bea65Locals 123 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a5efb66bea65Locals mem_Allocator_reallocAdvanced__anon_a5efb66bea65Exit) with
                  | .br120 => (do
                    let _i125 ← Zig.callMC (Zig.memcpy 1 1 1 i92.ptr i113 i92.len i104.len)
                    let _i126 ← pure i39.len
                    let _i127 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i39.ptr i39.len none)
                    let i128 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
                    match ← ((do
                      let i130 ← pure ((p0).vtable)
                      let i131 ← Zig.callMC (Zig.ptrProject i130 (·.add 24))
                      let i132 ← Zig.load (Zig.Ptr) 8 i131
                      let i133 ← pure ((p0).ptr)
                      let _i134 ← (Zig.callC (Zig.extCall (Ext.call2 i132 i133 i39 i128 p3)))
                      pure .br129) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a5efb66bea65Locals mem_Allocator_reallocAdvanced__anon_a5efb66bea65Exit) with
                    | .br129 => (do
                      let i136 ← pure v71
                      let i137 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                      let i138 ← pure (⟨i136, i137⟩ : Zig.Slice)
                      let i139 ← pure i138.ptr
                      let i140 ← pure i138.len
                      let i141 ← Zig.mul false i140 (1 : BitVec 64) (safe := false)
                      let i142 ← pure (i139)
                      let i143 ← pure (⟨i142, i141⟩ : Zig.Slice)
                      let i144 ← pure ((.ok i143) : Except Zig.ErrName (Zig.Slice))
                      pure (.ret i144))
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_a5efb66bea65Locals mem_Allocator_reallocAdvanced__anon_a5efb66bea65Exit).run' { (default : mem_Allocator_reallocAdvanced__anon_a5efb66bea65Locals) with local21 := s21 }
  Zig.free s21
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_reallocAdvanced__anon_a5efb66bea65

structure mem_Allocator_realloc__anon_d5c4b65dc169Locals where
  deriving Inhabited

inductive mem_Allocator_realloc__anon_d5c4b65dc169Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_realloc__anon_d5c4b65dc169 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.callMC Zig.returnAddress
    let i4 ← Zig.callC (mem_Allocator_reallocAdvanced__anon_a5efb66bea65 p0 p1 p2 i3)
    pure (.ret i4)) : Zig.CM Tgt mem_Allocator_realloc__anon_d5c4b65dc169Locals mem_Allocator_realloc__anon_d5c4b65dc169Exit).run' (default : mem_Allocator_realloc__anon_d5c4b65dc169Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_realloc__anon_d5c4b65dc169

structure Buf_kinds_E_1__end_appendLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_kinds_E_1__end_appendExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br27
  | br39
  | br55
  | br63

def Buf_kinds_E_1__end_append [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : E) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i15 ← pure (((← get).local3).len)
    let i16 ← Zig.add false i15 (2 : BitVec 64)
    let i17 ← Zig.callC (mem_Allocator_realloc__anon_d5c4b65dc169 p0 i13 i16)
    match i17 with
    | .error _ => (do
      let i19 ← Zig.callRC (Zig.unwrapErr i17)
      let i20 ← pure (i19)
      let i21 ← pure ((.error i20) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i21))
    | .ok v18 => (do
      let i24 ← pure (((← get).local3).len)
      let i25 ← pure v18.len
      let i26 ← pure (Zig.lt false i24 i25)
      match ← ((do
        if i26 then (do
          pure .br27)
        else (do
          throw (.site Buf_kinds_E_1__end_appendLocals 30 .outOfBounds))) : Zig.CM Tgt Buf_kinds_E_1__end_appendLocals Buf_kinds_E_1__end_appendExit) with
      | .br27 => (do
        let i32 ← Zig.callMC (Zig.checkIndex v18.len i24) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 1 i24))
        let _i33 ← Zig.store (α := E) 1 i32 p2
        let i35 ← pure (((← get).local3).len)
        let i36 ← Zig.add false i35 (1 : BitVec 64)
        let i37 ← pure v18.len
        let i38 ← pure (Zig.lt false i36 i37)
        match ← ((do
          if i38 then (do
            pure .br39)
          else (do
            throw (.site Buf_kinds_E_1__end_appendLocals 42 .outOfBounds))) : Zig.CM Tgt Buf_kinds_E_1__end_appendLocals Buf_kinds_E_1__end_appendExit) with
        | .br39 => (do
          let i44 ← Zig.callMC (Zig.checkIndex v18.len i36) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 1 i36))
          let _i45 ← Zig.store (α := E) 1 i44 E.«end»
          let i47 ← pure (((← get).local3).len)
          let i48 ← Zig.add false i47 (1 : BitVec 64)
          let i49 ← pure v18.ptr
          let i50 ← pure i49
          let i51 ← Zig.sub false i48 (0 : BitVec 64) (safe := false)
          let i52 ← pure v18.len
          let i53 ← Zig.add false i48 (1 : BitVec 64)
          let i54 ← pure (Zig.le false i53 i52)
          match ← ((do
            if i54 then (do
              pure .br55)
            else (do
              throw (.site Buf_kinds_E_1__end_appendLocals 58 .outOfBounds))) : Zig.CM Tgt Buf_kinds_E_1__end_appendLocals Buf_kinds_E_1__end_appendExit) with
          | .br55 => (do
            let i60 ← Zig.callMC (Zig.checkSliceEnd v18.len (0 : BitVec 64) i51 1 >>= fun _ => pure (⟨i50, i51⟩ : Zig.Slice))
            let i61 ← Zig.callMC (Zig.checkSentinelIndex i60.len i51 >>= fun _ => Zig.load (E) 1 (i60.ptr.elem 1 i51))
            let i62 ← pure (E.«end» == i61)
            match ← ((do
              if i62 then (do
                pure .br63)
              else (do
                throw (.site Buf_kinds_E_1__end_appendLocals 66 .panic))) : Zig.CM Tgt Buf_kinds_E_1__end_appendLocals Buf_kinds_E_1__end_appendExit) with
            | .br63 => (do
              let i68 ← pure ((.ok i60) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i68))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_kinds_E_1__end_appendLocals Buf_kinds_E_1__end_appendExit).run' (default : Buf_kinds_E_1__end_appendLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_kinds_E_1__end_append

structure mem_Allocator_allocWithOptionsRetAddr__anon_19af97abb17bLocals where
  deriving Inhabited

inductive mem_Allocator_allocWithOptionsRetAddr__anon_19af97abb17bExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br4 (v : Except Zig.ErrName (Zig.Slice))
  | br22
  | br35
  | br43

def mem_Allocator_allocWithOptionsRetAddr__anon_19af97abb17b [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.add false p1 (1 : BitVec 64)
    match ← ((do
      let i5 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43 p0 i3 p2)
      match i5 with
      | .error _ => (do
        let i7 ← Zig.callRC (Zig.unwrapErr i5)
        let i8 ← pure ((.error i7) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i8))
      | .ok v6 => (do
        let i10 ← pure (v6)
        let i11 ← pure i10
        let i12 ← Zig.sub false i3 (0 : BitVec 64) (safe := false)
        let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
        let i14 ← pure ((.ok i13) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i14))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_19af97abb17bLocals mem_Allocator_allocWithOptionsRetAddr__anon_19af97abb17bExit) with
    | .br4 v4 => (do
      match v4 with
      | .error _ => (do
        let i17 ← Zig.callRC (Zig.unwrapErr v4)
        let i18 ← pure ((.error i17) : Except Zig.ErrName (Zig.Slice))
        pure (.ret i18))
      | .ok v16 => (do
        let i20 ← pure v16.len
        let i21 ← pure (Zig.lt false p1 i20)
        match ← ((do
          if i21 then (do
            pure .br22)
          else (do
            throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_19af97abb17bLocals 25 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_19af97abb17bLocals mem_Allocator_allocWithOptionsRetAddr__anon_19af97abb17bExit) with
        | .br22 => (do
          let i27 ← Zig.callMC (Zig.checkIndex v16.len p1) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 1 p1))
          let _i28 ← Zig.store (α := E) 1 i27 E.«end»
          let i29 ← pure v16.ptr
          let i30 ← pure i29
          let i31 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
          let i32 ← pure v16.len
          let i33 ← Zig.add false p1 (1 : BitVec 64)
          let i34 ← pure (Zig.le false i33 i32)
          match ← ((do
            if i34 then (do
              pure .br35)
            else (do
              throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_19af97abb17bLocals 38 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_19af97abb17bLocals mem_Allocator_allocWithOptionsRetAddr__anon_19af97abb17bExit) with
          | .br35 => (do
            let i40 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i31 1 >>= fun _ => pure (⟨i30, i31⟩ : Zig.Slice))
            let i41 ← Zig.callMC (Zig.checkSentinelIndex i40.len i31 >>= fun _ => Zig.load (E) 1 (i40.ptr.elem 1 i31))
            let i42 ← pure (E.«end» == i41)
            match ← ((do
              if i42 then (do
                pure .br43)
              else (do
                throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_19af97abb17bLocals 46 .panic))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_19af97abb17bLocals mem_Allocator_allocWithOptionsRetAddr__anon_19af97abb17bExit) with
            | .br43 => (do
              let i48 ← pure ((.ok i40) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i48))
            | e => pure e)
          | e => pure e)
        | e => pure e))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_19af97abb17bLocals mem_Allocator_allocWithOptionsRetAddr__anon_19af97abb17bExit).run' (default : mem_Allocator_allocWithOptionsRetAddr__anon_19af97abb17bLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithOptionsRetAddr__anon_19af97abb17b

structure mem_Allocator_allocSentinel__anon_8f9c9a7e8d92Locals where
  local4 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_allocSentinel__anon_8f9c9a7e8d92Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_allocSentinel__anon_8f9c9a7e8d92 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s4 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    let i3 ← Zig.callC (mem_Allocator_allocWithOptionsRetAddr__anon_19af97abb17b p0 p1 i2)
    let i4 ← pure (← get).local4
    let _i5 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i4 i3)
    let i6 ← pure (i4)
    let i7 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i6)
    pure (.ret i7)) : Zig.CM Tgt mem_Allocator_allocSentinel__anon_8f9c9a7e8d92Locals mem_Allocator_allocSentinel__anon_8f9c9a7e8d92Exit).run' { (default : mem_Allocator_allocSentinel__anon_8f9c9a7e8d92Locals) with local4 := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_allocSentinel__anon_8f9c9a7e8d92

structure Buf_kinds_E_1__end_makeLocals where
  deriving Inhabited

inductive Buf_kinds_E_1__end_makeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def Buf_kinds_E_1__end_make [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_allocSentinel__anon_8f9c9a7e8d92 p0 p1)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt Buf_kinds_E_1__end_makeLocals Buf_kinds_E_1__end_makeExit).run' (default : Buf_kinds_E_1__end_makeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Buf_kinds_E_1__end_make

structure mem_absorbSentinel__anon_821a84e84158Locals where
  local1 : Zig.Slice
  deriving Inhabited

inductive mem_absorbSentinel__anon_821a84e84158Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_821a84e84158 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i6 ← pure (((← get).local1).len)
    let i7 ← Zig.add false i6 (1 : BitVec 64)
    let i8 ← pure (((← get).local1).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM mem_absorbSentinel__anon_821a84e84158Locals mem_absorbSentinel__anon_821a84e84158Exit).run' (default : mem_absorbSentinel__anon_821a84e84158Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_821a84e84158

structure mem_Allocator_free__anon_66c26d72bb76Locals where
  deriving Inhabited

inductive mem_Allocator_free__anon_66c26d72bb76Exit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_66c26d72bb76 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_821a84e84158 p1)
    let i3 ← pure i2.ptr
    let i4 ← pure i2.len
    let i5 ← Zig.mul false i4 (1 : BitVec 64) (safe := false)
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, i5⟩ : Zig.Slice)
    match ← ((do
      let i9 ← pure i7.len
      let i10 ← pure (i9)
      let i11 ← pure (i10 == (0 : BitVec 64))
      if i11 then (do
        pure .ret)
      else (do
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_66c26d72bb76Locals mem_Allocator_free__anon_66c26d72bb76Exit) with
    | .br8 => (do
      let _i15 ← pure i7.len
      let _i16 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i7.ptr i7.len none)
      let i17 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
      let i18 ← Zig.callMC Zig.returnAddress
      match ← ((do
        let i20 ← pure ((p0).vtable)
        let i21 ← Zig.callMC (Zig.ptrProject i20 (·.add 24))
        let i22 ← Zig.load (Zig.Ptr) 8 i21
        let i23 ← pure ((p0).ptr)
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_66c26d72bb76Locals mem_Allocator_free__anon_66c26d72bb76Exit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_66c26d72bb76Locals mem_Allocator_free__anon_66c26d72bb76Exit).run' (default : mem_Allocator_free__anon_66c26d72bb76Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_66c26d72bb76

structure Buf_kinds_E_1__end_releaseLocals where
  deriving Inhabited

inductive Buf_kinds_E_1__end_releaseExit where
  | ret

def Buf_kinds_E_1__end_release [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← Zig.callC (mem_Allocator_free__anon_66c26d72bb76 p0 p1)
    pure .ret) : Zig.CM Tgt Buf_kinds_E_1__end_releaseLocals Buf_kinds_E_1__end_releaseExit).run' (default : Buf_kinds_E_1__end_releaseLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Buf_kinds_E_1__end_release

structure Buf_kinds_E_1__end_resizeLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_kinds_E_1__end_resizeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br23
  | br36
  | br44

def Buf_kinds_E_1__end_resize [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i14 ← Zig.add false p2 (1 : BitVec 64)
    let i15 ← Zig.callC (mem_Allocator_realloc__anon_d5c4b65dc169 p0 i13 i14)
    match i15 with
    | .error _ => (do
      let i17 ← Zig.callRC (Zig.unwrapErr i15)
      let i18 ← pure (i17)
      let i19 ← pure ((.error i18) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i19))
    | .ok v16 => (do
      let i21 ← pure v16.len
      let i22 ← pure (Zig.lt false p2 i21)
      match ← ((do
        if i22 then (do
          pure .br23)
        else (do
          throw (.site Buf_kinds_E_1__end_resizeLocals 26 .outOfBounds))) : Zig.CM Tgt Buf_kinds_E_1__end_resizeLocals Buf_kinds_E_1__end_resizeExit) with
      | .br23 => (do
        let i28 ← Zig.callMC (Zig.checkIndex v16.len p2) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 1 p2))
        let _i29 ← Zig.store (α := E) 1 i28 E.«end»
        let i30 ← pure v16.ptr
        let i31 ← pure i30
        let i32 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
        let i33 ← pure v16.len
        let i34 ← Zig.add false p2 (1 : BitVec 64)
        let i35 ← pure (Zig.le false i34 i33)
        match ← ((do
          if i35 then (do
            pure .br36)
          else (do
            throw (.site Buf_kinds_E_1__end_resizeLocals 39 .outOfBounds))) : Zig.CM Tgt Buf_kinds_E_1__end_resizeLocals Buf_kinds_E_1__end_resizeExit) with
        | .br36 => (do
          let i41 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i32 1 >>= fun _ => pure (⟨i31, i32⟩ : Zig.Slice))
          let i42 ← Zig.callMC (Zig.checkSentinelIndex i41.len i32 >>= fun _ => Zig.load (E) 1 (i41.ptr.elem 1 i32))
          let i43 ← pure (E.«end» == i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site Buf_kinds_E_1__end_resizeLocals 47 .panic))) : Zig.CM Tgt Buf_kinds_E_1__end_resizeLocals Buf_kinds_E_1__end_resizeExit) with
          | .br44 => (do
            let i49 ← pure ((.ok i41) : Except Zig.ErrName (Zig.Slice))
            pure (.ret i49))
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_kinds_E_1__end_resizeLocals Buf_kinds_E_1__end_resizeExit).run' (default : Buf_kinds_E_1__end_resizeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_kinds_E_1__end_resize

structure mem_absorbSentinel__anon_480b47a90e89Locals where
  deriving Inhabited

inductive mem_absorbSentinel__anon_480b47a90e89Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_480b47a90e89 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    pure (.ret p0)) : Zig.MM mem_absorbSentinel__anon_480b47a90e89Locals mem_absorbSentinel__anon_480b47a90e89Exit).run' (default : mem_absorbSentinel__anon_480b47a90e89Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_480b47a90e89

structure mem_Allocator_free__anon_ad43369655ffLocals where
  deriving Inhabited

inductive mem_Allocator_free__anon_ad43369655ffExit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_ad43369655ff [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_480b47a90e89 p1)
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
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_ad43369655ffLocals mem_Allocator_free__anon_ad43369655ffExit) with
    | .br8 => (do
      let _i15 ← pure i7.len
      let _i16 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i7.ptr i7.len none)
      let i17 ← Zig.callRC (mem_Alignment_fromByteUnits (16 : BitVec 64))
      let i18 ← Zig.callMC Zig.returnAddress
      match ← ((do
        let i20 ← pure ((p0).vtable)
        let i21 ← Zig.callMC (Zig.ptrProject i20 (·.add 24))
        let i22 ← Zig.load (Zig.Ptr) 8 i21
        let i23 ← pure ((p0).ptr)
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_ad43369655ffLocals mem_Allocator_free__anon_ad43369655ffExit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_ad43369655ffLocals mem_Allocator_free__anon_ad43369655ffExit).run' (default : mem_Allocator_free__anon_ad43369655ffLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_ad43369655ff

structure mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals where
  local21 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_reallocAdvanced__anon_0443de9e7f45Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br9 (v : Except Zig.ErrName (Zig.Slice))
  | br4
  | br27
  | br40 (v : BitVec 64)
  | br50 (v : Option (Zig.Ptr))
  | br70
  | br77
  | br48
  | br90 (v : Option (Zig.Ptr))
  | br88 (v : Zig.Ptr)
  | br116
  | br125
  | br137
  | br146
  | br163
  | br170

def mem_Allocator_reallocAdvanced__anon_0443de9e7f45 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) (p3 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s21 ← Zig.allocStack 24 8
  let e ← ((do
    match ← ((do
      let i5 ← pure p1.len
      let i6 ← pure (i5)
      let i7 ← pure (i6 == (0 : BitVec 64))
      if i7 then (do
        match ← ((do
          let i10 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_9e5db765a28c p0 p2 p3)
          match i10 with
          | .error _ => (do
            let i12 ← Zig.callRC (Zig.unwrapErr i10)
            let i13 ← pure ((.error i12) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i13))
          | .ok v11 => (do
            let i15 ← pure (v11)
            let i16 ← pure i15
            let i17 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
            let i18 ← pure (⟨i16, i17⟩ : Zig.Slice)
            let i19 ← pure ((.ok i18) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i19))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals mem_Allocator_reallocAdvanced__anon_0443de9e7f45Exit) with
        | .br9 v9 => (do
          let i21 ← pure (← get).local21
          let _i22 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i21 v9)
          let i23 ← pure (i21)
          let i24 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i23)
          pure (.ret i24))
        | e => pure e)
      else (do
        pure .br4)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals mem_Allocator_reallocAdvanced__anon_0443de9e7f45Exit) with
    | .br4 => (do
      match ← ((do
        let i28 ← pure (p2)
        let i29 ← pure (i28 == (0 : BitVec 64))
        if i29 then (do
          let _i31 ← Zig.callC (mem_Allocator_free__anon_ad43369655ff p0 p1)
          pure (.ret (.ok (⟨(⟨none, 18446744073709551600⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice) : Except Zig.ErrName (Zig.Slice))))
        else (do
          pure .br27)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals mem_Allocator_reallocAdvanced__anon_0443de9e7f45Exit) with
      | .br27 => (do
        let i34 ← Zig.callMC (mem_absorbSentinel__anon_480b47a90e89 p1)
        let i35 ← pure i34.ptr
        let i36 ← pure i34.len
        let i37 ← Zig.mul false i36 (16 : BitVec 64) (safe := false)
        let i38 ← pure (i35)
        let i39 ← pure (⟨i38, i37⟩ : Zig.Slice)
        match ← ((do
          let i41 ← Zig.callRC (math_mul__anon_44faaf286c79 (16 : BitVec 64) p2)
          let i42 ← pure (Zig.isNonErr i41)
          if i42 then (do
            let i44 ← Zig.callRC (Zig.unwrapPayload i41)
            pure (.br40 i44))
          else (do
            let _i46 ← Zig.callRC (Zig.unwrapErr i41)
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice))))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals mem_Allocator_reallocAdvanced__anon_0443de9e7f45Exit) with
        | .br40 v40 => (do
          match ← ((do
            let i49 ← Zig.callRC (mem_Alignment_fromByteUnits (16 : BitVec 64))
            match ← ((do
              let i51 ← pure ((p0).vtable)
              let i52 ← Zig.callMC (Zig.ptrProject i51 (·.add 16))
              let i53 ← Zig.load (Zig.Ptr) 8 i52
              let i54 ← pure ((p0).ptr)
              let i55 ← (Zig.callC (Zig.extCall (Ext.call1 i53 i54 i39 i49 v40 p3)))
              pure (.br50 i55)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals mem_Allocator_reallocAdvanced__anon_0443de9e7f45Exit) with
            | .br50 v50 => (do
              let i57 ← Zig.callRC (Zig.optPtrIsSome v50)
              if i57 then (do
                let i59 ← Zig.optPayload v50
                let i60 ← pure i59
                let i61 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                let i62 ← pure (⟨i60, i61⟩ : Zig.Slice)
                let i63 ← pure i62.ptr
                let i64 ← pure i62.len
                let i65 ← pure (i64 == (0 : BitVec 64))
                let i66 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i63)))
                let i67 ← pure (i66 &&& (15 : BitVec 64))
                let i68 ← pure (i67 == (0 : BitVec 64))
                let i69 ← pure (i65 || i68)
                match ← ((do
                  if i69 then (do
                    pure .br70)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals 73 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals mem_Allocator_reallocAdvanced__anon_0443de9e7f45Exit) with
                | .br70 => (do
                  let i75 ← Zig.rem false i64 (16 : BitVec 64)
                  let i76 ← pure (i75 == (0 : BitVec 64))
                  match ← ((do
                    if i76 then (do
                      pure .br77)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals 80 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals mem_Allocator_reallocAdvanced__anon_0443de9e7f45Exit) with
                  | .br77 => (do
                    let i82 ← Zig.divExact false i64 (16 : BitVec 64)
                    let i83 ← Zig.callMC (Zig.checkAlign 16 i63 >>= fun _ => pure i63)
                    let i84 ← pure (⟨i83, i82⟩ : Zig.Slice)
                    let i85 ← pure ((.ok i84) : Except Zig.ErrName (Zig.Slice))
                    pure (.ret i85))
                  | e => pure e)
                | e => pure e)
              else (do
                pure .br48))
            | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals mem_Allocator_reallocAdvanced__anon_0443de9e7f45Exit) with
          | .br48 => (do
            match ← ((do
              let i89 ← Zig.callRC (mem_Alignment_fromByteUnits (16 : BitVec 64))
              match ← ((do
                let i91 ← pure ((p0).vtable)
                let i92 ← pure i91
                let i93 ← Zig.load (Zig.Ptr) 8 i92
                let i94 ← pure ((p0).ptr)
                let i95 ← (Zig.callC (Zig.extCall (Ext.call0 i93 i94 v40 i89 p3)))
                pure (.br90 i95)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals mem_Allocator_reallocAdvanced__anon_0443de9e7f45Exit) with
              | .br90 v90 => (do
                let i97 ← Zig.callRC (Zig.optPtrIsSome v90)
                if i97 then (do
                  let i99 ← Zig.optPayload v90
                  pure (.br88 i99))
                else (do
                  pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice)))))
              | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals mem_Allocator_reallocAdvanced__anon_0443de9e7f45Exit) with
            | .br88 v88 => (do
              let i102 ← pure i39.len
              let i103 ← pure (v40)
              let i104 ← pure (i102)
              let i105 ← pure (Zig.min false i103 i104)
              let i106 ← pure v88
              let i107 ← pure (i105)
              let i108 ← Zig.sub false i107 (0 : BitVec 64) (safe := false)
              let i109 ← pure (⟨i106, i108⟩ : Zig.Slice)
              let i110 ← pure i39.ptr
              let i111 ← pure i110
              let i112 ← pure (i105)
              let i113 ← Zig.sub false i112 (0 : BitVec 64) (safe := false)
              let i114 ← pure i39.len
              let i115 ← pure (Zig.le false i112 i114)
              match ← ((do
                if i115 then (do
                  pure .br116)
                else (do
                  throw (.site mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals 119 .outOfBounds))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals mem_Allocator_reallocAdvanced__anon_0443de9e7f45Exit) with
              | .br116 => (do
                let i121 ← Zig.callMC (Zig.checkSliceEnd i39.len (0 : BitVec 64) i113 0 >>= fun _ => pure (⟨i111, i113⟩ : Zig.Slice))
                let i122 ← pure i109.len
                let i123 ← pure i121.len
                let i124 ← pure (i122 == i123)
                match ← ((do
                  if i124 then (do
                    pure .br125)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals 128 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals mem_Allocator_reallocAdvanced__anon_0443de9e7f45Exit) with
                | .br125 => (do
                  let i130 ← pure i121.ptr
                  let i131 ← pure i109.ptr
                  let i132 ← Zig.callMC (Zig.ptrProject i130 (·.elem 1 i122))
                  let i133 ← Zig.callMC (Zig.ptrProject i131 (·.elem 1 i122))
                  let i134 ← Zig.callMC (Zig.ptrLe i132 i131)
                  let i135 ← Zig.callMC (Zig.ptrLe i133 i130)
                  let i136 ← pure (i134 || i135)
                  match ← ((do
                    if i136 then (do
                      pure .br137)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals 140 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals mem_Allocator_reallocAdvanced__anon_0443de9e7f45Exit) with
                  | .br137 => (do
                    let _i142 ← Zig.callMC (Zig.memcpy 1 1 1 i109.ptr i130 i109.len i121.len)
                    let _i143 ← pure i39.len
                    let _i144 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i39.ptr i39.len none)
                    let i145 ← Zig.callRC (mem_Alignment_fromByteUnits (16 : BitVec 64))
                    match ← ((do
                      let i147 ← pure ((p0).vtable)
                      let i148 ← Zig.callMC (Zig.ptrProject i147 (·.add 24))
                      let i149 ← Zig.load (Zig.Ptr) 8 i148
                      let i150 ← pure ((p0).ptr)
                      let _i151 ← (Zig.callC (Zig.extCall (Ext.call2 i149 i150 i39 i145 p3)))
                      pure .br146) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals mem_Allocator_reallocAdvanced__anon_0443de9e7f45Exit) with
                    | .br146 => (do
                      let i153 ← pure v88
                      let i154 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                      let i155 ← pure (⟨i153, i154⟩ : Zig.Slice)
                      let i156 ← pure i155.ptr
                      let i157 ← pure i155.len
                      let i158 ← pure (i157 == (0 : BitVec 64))
                      let i159 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i156)))
                      let i160 ← pure (i159 &&& (15 : BitVec 64))
                      let i161 ← pure (i160 == (0 : BitVec 64))
                      let i162 ← pure (i158 || i161)
                      match ← ((do
                        if i162 then (do
                          pure .br163)
                        else (do
                          throw (.site mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals 166 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals mem_Allocator_reallocAdvanced__anon_0443de9e7f45Exit) with
                      | .br163 => (do
                        let i168 ← Zig.rem false i157 (16 : BitVec 64)
                        let i169 ← pure (i168 == (0 : BitVec 64))
                        match ← ((do
                          if i169 then (do
                            pure .br170)
                          else (do
                            throw (.site mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals 173 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals mem_Allocator_reallocAdvanced__anon_0443de9e7f45Exit) with
                        | .br170 => (do
                          let i175 ← Zig.divExact false i157 (16 : BitVec 64)
                          let i176 ← Zig.callMC (Zig.checkAlign 16 i156 >>= fun _ => pure i156)
                          let i177 ← pure (⟨i176, i175⟩ : Zig.Slice)
                          let i178 ← pure ((.ok i177) : Except Zig.ErrName (Zig.Slice))
                          pure (.ret i178))
                        | e => pure e)
                      | e => pure e)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals mem_Allocator_reallocAdvanced__anon_0443de9e7f45Exit).run' { (default : mem_Allocator_reallocAdvanced__anon_0443de9e7f45Locals) with local21 := s21 }
  Zig.free s21
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_reallocAdvanced__anon_0443de9e7f45

structure mem_Allocator_realloc__anon_7d7a796977d4Locals where
  deriving Inhabited

inductive mem_Allocator_realloc__anon_7d7a796977d4Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_realloc__anon_7d7a796977d4 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.callMC Zig.returnAddress
    let i4 ← Zig.callC (mem_Allocator_reallocAdvanced__anon_0443de9e7f45 p0 p1 p2 i3)
    pure (.ret i4)) : Zig.CM Tgt mem_Allocator_realloc__anon_7d7a796977d4Locals mem_Allocator_realloc__anon_7d7a796977d4Exit).run' (default : mem_Allocator_realloc__anon_7d7a796977d4Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_realloc__anon_7d7a796977d4

structure Buf_u128_16_0_appendLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_u128_16_0_appendExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br27
  | br39
  | br55
  | br63

def Buf_u128_16_0_append [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 128) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i15 ← pure (((← get).local3).len)
    let i16 ← Zig.add false i15 (2 : BitVec 64)
    let i17 ← Zig.callC (mem_Allocator_realloc__anon_7d7a796977d4 p0 i13 i16)
    match i17 with
    | .error _ => (do
      let i19 ← Zig.callRC (Zig.unwrapErr i17)
      let i20 ← pure (i19)
      let i21 ← pure ((.error i20) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i21))
    | .ok v18 => (do
      let i24 ← pure (((← get).local3).len)
      let i25 ← pure v18.len
      let i26 ← pure (Zig.lt false i24 i25)
      match ← ((do
        if i26 then (do
          pure .br27)
        else (do
          throw (.site Buf_u128_16_0_appendLocals 30 .outOfBounds))) : Zig.CM Tgt Buf_u128_16_0_appendLocals Buf_u128_16_0_appendExit) with
      | .br27 => (do
        let i32 ← Zig.callMC (Zig.checkIndex v18.len i24) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 16 i24))
        let _i33 ← Zig.store (α := BitVec 128) 16 i32 p2
        let i35 ← pure (((← get).local3).len)
        let i36 ← Zig.add false i35 (1 : BitVec 64)
        let i37 ← pure v18.len
        let i38 ← pure (Zig.lt false i36 i37)
        match ← ((do
          if i38 then (do
            pure .br39)
          else (do
            throw (.site Buf_u128_16_0_appendLocals 42 .outOfBounds))) : Zig.CM Tgt Buf_u128_16_0_appendLocals Buf_u128_16_0_appendExit) with
        | .br39 => (do
          let i44 ← Zig.callMC (Zig.checkIndex v18.len i36) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 16 i36))
          let _i45 ← Zig.store (α := BitVec 128) 16 i44 (0 : BitVec 128)
          let i47 ← pure (((← get).local3).len)
          let i48 ← Zig.add false i47 (1 : BitVec 64)
          let i49 ← pure v18.ptr
          let i50 ← pure i49
          let i51 ← Zig.sub false i48 (0 : BitVec 64) (safe := false)
          let i52 ← pure v18.len
          let i53 ← Zig.add false i48 (1 : BitVec 64)
          let i54 ← pure (Zig.le false i53 i52)
          match ← ((do
            if i54 then (do
              pure .br55)
            else (do
              throw (.site Buf_u128_16_0_appendLocals 58 .outOfBounds))) : Zig.CM Tgt Buf_u128_16_0_appendLocals Buf_u128_16_0_appendExit) with
          | .br55 => (do
            let i60 ← Zig.callMC (Zig.checkSliceEnd v18.len (0 : BitVec 64) i51 1 >>= fun _ => pure (⟨i50, i51⟩ : Zig.Slice))
            let i61 ← Zig.callMC (Zig.checkSentinelIndex i60.len i51 >>= fun _ => Zig.load (BitVec 128) 16 (i60.ptr.elem 16 i51))
            let i62 ← pure ((0 : BitVec 128) == i61)
            match ← ((do
              if i62 then (do
                pure .br63)
              else (do
                throw (.site Buf_u128_16_0_appendLocals 66 .panic))) : Zig.CM Tgt Buf_u128_16_0_appendLocals Buf_u128_16_0_appendExit) with
            | .br63 => (do
              let i68 ← pure ((.ok i60) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i68))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_u128_16_0_appendLocals Buf_u128_16_0_appendExit).run' (default : Buf_u128_16_0_appendLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_u128_16_0_append

structure mem_Allocator_allocWithOptionsRetAddr__anon_71c38fd62bc0Locals where
  deriving Inhabited

inductive mem_Allocator_allocWithOptionsRetAddr__anon_71c38fd62bc0Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br4 (v : Except Zig.ErrName (Zig.Slice))
  | br22
  | br35
  | br43

def mem_Allocator_allocWithOptionsRetAddr__anon_71c38fd62bc0 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.add false p1 (1 : BitVec 64)
    match ← ((do
      let i5 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_9e5db765a28c p0 i3 p2)
      match i5 with
      | .error _ => (do
        let i7 ← Zig.callRC (Zig.unwrapErr i5)
        let i8 ← pure ((.error i7) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i8))
      | .ok v6 => (do
        let i10 ← pure (v6)
        let i11 ← pure i10
        let i12 ← Zig.sub false i3 (0 : BitVec 64) (safe := false)
        let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
        let i14 ← pure ((.ok i13) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i14))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_71c38fd62bc0Locals mem_Allocator_allocWithOptionsRetAddr__anon_71c38fd62bc0Exit) with
    | .br4 v4 => (do
      match v4 with
      | .error _ => (do
        let i17 ← Zig.callRC (Zig.unwrapErr v4)
        let i18 ← pure ((.error i17) : Except Zig.ErrName (Zig.Slice))
        pure (.ret i18))
      | .ok v16 => (do
        let i20 ← pure v16.len
        let i21 ← pure (Zig.lt false p1 i20)
        match ← ((do
          if i21 then (do
            pure .br22)
          else (do
            throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_71c38fd62bc0Locals 25 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_71c38fd62bc0Locals mem_Allocator_allocWithOptionsRetAddr__anon_71c38fd62bc0Exit) with
        | .br22 => (do
          let i27 ← Zig.callMC (Zig.checkIndex v16.len p1) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 16 p1))
          let _i28 ← Zig.store (α := BitVec 128) 16 i27 (0 : BitVec 128)
          let i29 ← pure v16.ptr
          let i30 ← pure i29
          let i31 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
          let i32 ← pure v16.len
          let i33 ← Zig.add false p1 (1 : BitVec 64)
          let i34 ← pure (Zig.le false i33 i32)
          match ← ((do
            if i34 then (do
              pure .br35)
            else (do
              throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_71c38fd62bc0Locals 38 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_71c38fd62bc0Locals mem_Allocator_allocWithOptionsRetAddr__anon_71c38fd62bc0Exit) with
          | .br35 => (do
            let i40 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i31 1 >>= fun _ => pure (⟨i30, i31⟩ : Zig.Slice))
            let i41 ← Zig.callMC (Zig.checkSentinelIndex i40.len i31 >>= fun _ => Zig.load (BitVec 128) 16 (i40.ptr.elem 16 i31))
            let i42 ← pure ((0 : BitVec 128) == i41)
            match ← ((do
              if i42 then (do
                pure .br43)
              else (do
                throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_71c38fd62bc0Locals 46 .panic))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_71c38fd62bc0Locals mem_Allocator_allocWithOptionsRetAddr__anon_71c38fd62bc0Exit) with
            | .br43 => (do
              let i48 ← pure ((.ok i40) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i48))
            | e => pure e)
          | e => pure e)
        | e => pure e))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_71c38fd62bc0Locals mem_Allocator_allocWithOptionsRetAddr__anon_71c38fd62bc0Exit).run' (default : mem_Allocator_allocWithOptionsRetAddr__anon_71c38fd62bc0Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithOptionsRetAddr__anon_71c38fd62bc0

structure mem_Allocator_allocSentinel__anon_9ce9cdfe1a02Locals where
  local4 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_allocSentinel__anon_9ce9cdfe1a02Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_allocSentinel__anon_9ce9cdfe1a02 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s4 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    let i3 ← Zig.callC (mem_Allocator_allocWithOptionsRetAddr__anon_71c38fd62bc0 p0 p1 i2)
    let i4 ← pure (← get).local4
    let _i5 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i4 i3)
    let i6 ← pure (i4)
    let i7 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i6)
    pure (.ret i7)) : Zig.CM Tgt mem_Allocator_allocSentinel__anon_9ce9cdfe1a02Locals mem_Allocator_allocSentinel__anon_9ce9cdfe1a02Exit).run' { (default : mem_Allocator_allocSentinel__anon_9ce9cdfe1a02Locals) with local4 := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_allocSentinel__anon_9ce9cdfe1a02

structure Buf_u128_16_0_makeLocals where
  deriving Inhabited

inductive Buf_u128_16_0_makeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def Buf_u128_16_0_make [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_allocSentinel__anon_9ce9cdfe1a02 p0 p1)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt Buf_u128_16_0_makeLocals Buf_u128_16_0_makeExit).run' (default : Buf_u128_16_0_makeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Buf_u128_16_0_make

structure mem_absorbSentinel__anon_560f2ddefdf3Locals where
  local1 : Zig.Slice
  deriving Inhabited

inductive mem_absorbSentinel__anon_560f2ddefdf3Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_560f2ddefdf3 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i6 ← pure (((← get).local1).len)
    let i7 ← Zig.add false i6 (1 : BitVec 64)
    let i8 ← pure (((← get).local1).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM mem_absorbSentinel__anon_560f2ddefdf3Locals mem_absorbSentinel__anon_560f2ddefdf3Exit).run' (default : mem_absorbSentinel__anon_560f2ddefdf3Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_560f2ddefdf3

structure mem_Allocator_free__anon_9d3957f3cea1Locals where
  deriving Inhabited

inductive mem_Allocator_free__anon_9d3957f3cea1Exit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_9d3957f3cea1 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_560f2ddefdf3 p1)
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
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_9d3957f3cea1Locals mem_Allocator_free__anon_9d3957f3cea1Exit) with
    | .br8 => (do
      let _i15 ← pure i7.len
      let _i16 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i7.ptr i7.len none)
      let i17 ← Zig.callRC (mem_Alignment_fromByteUnits (16 : BitVec 64))
      let i18 ← Zig.callMC Zig.returnAddress
      match ← ((do
        let i20 ← pure ((p0).vtable)
        let i21 ← Zig.callMC (Zig.ptrProject i20 (·.add 24))
        let i22 ← Zig.load (Zig.Ptr) 8 i21
        let i23 ← pure ((p0).ptr)
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_9d3957f3cea1Locals mem_Allocator_free__anon_9d3957f3cea1Exit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_9d3957f3cea1Locals mem_Allocator_free__anon_9d3957f3cea1Exit).run' (default : mem_Allocator_free__anon_9d3957f3cea1Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_9d3957f3cea1

structure Buf_u128_16_0_releaseLocals where
  deriving Inhabited

inductive Buf_u128_16_0_releaseExit where
  | ret

def Buf_u128_16_0_release [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← Zig.callC (mem_Allocator_free__anon_9d3957f3cea1 p0 p1)
    pure .ret) : Zig.CM Tgt Buf_u128_16_0_releaseLocals Buf_u128_16_0_releaseExit).run' (default : Buf_u128_16_0_releaseLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Buf_u128_16_0_release

structure Buf_u128_16_0_resizeLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_u128_16_0_resizeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br23
  | br36
  | br44

def Buf_u128_16_0_resize [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i14 ← Zig.add false p2 (1 : BitVec 64)
    let i15 ← Zig.callC (mem_Allocator_realloc__anon_7d7a796977d4 p0 i13 i14)
    match i15 with
    | .error _ => (do
      let i17 ← Zig.callRC (Zig.unwrapErr i15)
      let i18 ← pure (i17)
      let i19 ← pure ((.error i18) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i19))
    | .ok v16 => (do
      let i21 ← pure v16.len
      let i22 ← pure (Zig.lt false p2 i21)
      match ← ((do
        if i22 then (do
          pure .br23)
        else (do
          throw (.site Buf_u128_16_0_resizeLocals 26 .outOfBounds))) : Zig.CM Tgt Buf_u128_16_0_resizeLocals Buf_u128_16_0_resizeExit) with
      | .br23 => (do
        let i28 ← Zig.callMC (Zig.checkIndex v16.len p2) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 16 p2))
        let _i29 ← Zig.store (α := BitVec 128) 16 i28 (0 : BitVec 128)
        let i30 ← pure v16.ptr
        let i31 ← pure i30
        let i32 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
        let i33 ← pure v16.len
        let i34 ← Zig.add false p2 (1 : BitVec 64)
        let i35 ← pure (Zig.le false i34 i33)
        match ← ((do
          if i35 then (do
            pure .br36)
          else (do
            throw (.site Buf_u128_16_0_resizeLocals 39 .outOfBounds))) : Zig.CM Tgt Buf_u128_16_0_resizeLocals Buf_u128_16_0_resizeExit) with
        | .br36 => (do
          let i41 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i32 1 >>= fun _ => pure (⟨i31, i32⟩ : Zig.Slice))
          let i42 ← Zig.callMC (Zig.checkSentinelIndex i41.len i32 >>= fun _ => Zig.load (BitVec 128) 16 (i41.ptr.elem 16 i32))
          let i43 ← pure ((0 : BitVec 128) == i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site Buf_u128_16_0_resizeLocals 47 .panic))) : Zig.CM Tgt Buf_u128_16_0_resizeLocals Buf_u128_16_0_resizeExit) with
          | .br44 => (do
            let i49 ← pure ((.ok i41) : Except Zig.ErrName (Zig.Slice))
            pure (.ret i49))
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_u128_16_0_resizeLocals Buf_u128_16_0_resizeExit).run' (default : Buf_u128_16_0_resizeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_u128_16_0_resize

structure mem_Allocator_allocWithSizeAndAlignment__anon_de1f00c497caLocals where
  deriving Inhabited

inductive mem_Allocator_allocWithSizeAndAlignment__anon_de1f00c497caExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3 (v : BitVec 64)

def mem_Allocator_allocWithSizeAndAlignment__anon_de1f00c497ca [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      let i4 ← Zig.callRC (math_mul__anon_44faaf286c79 (2 : BitVec 64) p1)
      let i5 ← pure (Zig.isNonErr i4)
      if i5 then (do
        let i7 ← Zig.callRC (Zig.unwrapPayload i4)
        pure (.br3 i7))
      else (do
        let _i9 ← Zig.callRC (Zig.unwrapErr i4)
        pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Ptr))))) : Zig.CM Tgt mem_Allocator_allocWithSizeAndAlignment__anon_de1f00c497caLocals mem_Allocator_allocWithSizeAndAlignment__anon_de1f00c497caExit) with
    | .br3 v3 => (do
      let i11 ← Zig.callC (mem_Allocator_allocBytesAligned__anon_332dbb1df1a8 p0 v3 p2)
      pure (.ret i11))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithSizeAndAlignment__anon_de1f00c497caLocals mem_Allocator_allocWithSizeAndAlignment__anon_de1f00c497caExit).run' (default : mem_Allocator_allocWithSizeAndAlignment__anon_de1f00c497caLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithSizeAndAlignment__anon_de1f00c497ca

structure mem_absorbSentinel__anon_30541d8bf7f7Locals where
  deriving Inhabited

inductive mem_absorbSentinel__anon_30541d8bf7f7Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_30541d8bf7f7 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    pure (.ret p0)) : Zig.MM mem_absorbSentinel__anon_30541d8bf7f7Locals mem_absorbSentinel__anon_30541d8bf7f7Exit).run' (default : mem_absorbSentinel__anon_30541d8bf7f7Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_30541d8bf7f7

structure mem_Allocator_free__anon_41d335cc856aLocals where
  deriving Inhabited

inductive mem_Allocator_free__anon_41d335cc856aExit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_41d335cc856a [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_30541d8bf7f7 p1)
    let i3 ← pure i2.ptr
    let i4 ← pure i2.len
    let i5 ← Zig.mul false i4 (2 : BitVec 64) (safe := false)
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, i5⟩ : Zig.Slice)
    match ← ((do
      let i9 ← pure i7.len
      let i10 ← pure (i9)
      let i11 ← pure (i10 == (0 : BitVec 64))
      if i11 then (do
        pure .ret)
      else (do
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_41d335cc856aLocals mem_Allocator_free__anon_41d335cc856aExit) with
    | .br8 => (do
      let _i15 ← pure i7.len
      let _i16 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i7.ptr i7.len none)
      let i17 ← Zig.callRC (mem_Alignment_fromByteUnits (16 : BitVec 64))
      let i18 ← Zig.callMC Zig.returnAddress
      match ← ((do
        let i20 ← pure ((p0).vtable)
        let i21 ← Zig.callMC (Zig.ptrProject i20 (·.add 24))
        let i22 ← Zig.load (Zig.Ptr) 8 i21
        let i23 ← pure ((p0).ptr)
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_41d335cc856aLocals mem_Allocator_free__anon_41d335cc856aExit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_41d335cc856aLocals mem_Allocator_free__anon_41d335cc856aExit).run' (default : mem_Allocator_free__anon_41d335cc856aLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_41d335cc856a

structure mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals where
  deriving Inhabited

inductive mem_Allocator_reallocAdvanced__anon_bbf7731c5936Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br9 (v : Except Zig.ErrName (Zig.Slice))
  | br4
  | br23
  | br36 (v : BitVec 64)
  | br46 (v : Option (Zig.Ptr))
  | br66
  | br73
  | br44
  | br86 (v : Option (Zig.Ptr))
  | br84 (v : Zig.Ptr)
  | br112
  | br121
  | br133
  | br142
  | br159
  | br166

def mem_Allocator_reallocAdvanced__anon_bbf7731c5936 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) (p3 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    match ← ((do
      let i5 ← pure p1.len
      let i6 ← pure (i5)
      let i7 ← pure (i6 == (0 : BitVec 64))
      if i7 then (do
        match ← ((do
          let i10 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_de1f00c497ca p0 p2 p3)
          match i10 with
          | .error _ => (do
            let i12 ← Zig.callRC (Zig.unwrapErr i10)
            let i13 ← pure ((.error i12) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i13))
          | .ok v11 => (do
            let i15 ← pure (v11)
            let i16 ← pure i15
            let i17 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
            let i18 ← pure (⟨i16, i17⟩ : Zig.Slice)
            let i19 ← pure ((.ok i18) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i19))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals mem_Allocator_reallocAdvanced__anon_bbf7731c5936Exit) with
        | .br9 v9 => (do
          pure (.ret v9))
        | e => pure e)
      else (do
        pure .br4)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals mem_Allocator_reallocAdvanced__anon_bbf7731c5936Exit) with
    | .br4 => (do
      match ← ((do
        let i24 ← pure (p2)
        let i25 ← pure (i24 == (0 : BitVec 64))
        if i25 then (do
          let _i27 ← Zig.callC (mem_Allocator_free__anon_41d335cc856a p0 p1)
          pure (.ret (.ok (⟨(⟨none, 18446744073709551600⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice) : Except Zig.ErrName (Zig.Slice))))
        else (do
          pure .br23)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals mem_Allocator_reallocAdvanced__anon_bbf7731c5936Exit) with
      | .br23 => (do
        let i30 ← Zig.callMC (mem_absorbSentinel__anon_30541d8bf7f7 p1)
        let i31 ← pure i30.ptr
        let i32 ← pure i30.len
        let i33 ← Zig.mul false i32 (2 : BitVec 64) (safe := false)
        let i34 ← pure (i31)
        let i35 ← pure (⟨i34, i33⟩ : Zig.Slice)
        match ← ((do
          let i37 ← Zig.callRC (math_mul__anon_44faaf286c79 (2 : BitVec 64) p2)
          let i38 ← pure (Zig.isNonErr i37)
          if i38 then (do
            let i40 ← Zig.callRC (Zig.unwrapPayload i37)
            pure (.br36 i40))
          else (do
            let _i42 ← Zig.callRC (Zig.unwrapErr i37)
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice))))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals mem_Allocator_reallocAdvanced__anon_bbf7731c5936Exit) with
        | .br36 v36 => (do
          match ← ((do
            let i45 ← Zig.callRC (mem_Alignment_fromByteUnits (16 : BitVec 64))
            match ← ((do
              let i47 ← pure ((p0).vtable)
              let i48 ← Zig.callMC (Zig.ptrProject i47 (·.add 16))
              let i49 ← Zig.load (Zig.Ptr) 8 i48
              let i50 ← pure ((p0).ptr)
              let i51 ← (Zig.callC (Zig.extCall (Ext.call1 i49 i50 i35 i45 v36 p3)))
              pure (.br46 i51)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals mem_Allocator_reallocAdvanced__anon_bbf7731c5936Exit) with
            | .br46 v46 => (do
              let i53 ← Zig.callRC (Zig.optPtrIsSome v46)
              if i53 then (do
                let i55 ← Zig.optPayload v46
                let i56 ← pure i55
                let i57 ← Zig.sub false v36 (0 : BitVec 64) (safe := false)
                let i58 ← pure (⟨i56, i57⟩ : Zig.Slice)
                let i59 ← pure i58.ptr
                let i60 ← pure i58.len
                let i61 ← pure (i60 == (0 : BitVec 64))
                let i62 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i59)))
                let i63 ← pure (i62 &&& (15 : BitVec 64))
                let i64 ← pure (i63 == (0 : BitVec 64))
                let i65 ← pure (i61 || i64)
                match ← ((do
                  if i65 then (do
                    pure .br66)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals 69 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals mem_Allocator_reallocAdvanced__anon_bbf7731c5936Exit) with
                | .br66 => (do
                  let i71 ← Zig.rem false i60 (2 : BitVec 64)
                  let i72 ← pure (i71 == (0 : BitVec 64))
                  match ← ((do
                    if i72 then (do
                      pure .br73)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals 76 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals mem_Allocator_reallocAdvanced__anon_bbf7731c5936Exit) with
                  | .br73 => (do
                    let i78 ← Zig.divExact false i60 (2 : BitVec 64)
                    let i79 ← Zig.callMC (Zig.checkAlign 16 i59 >>= fun _ => pure i59)
                    let i80 ← pure (⟨i79, i78⟩ : Zig.Slice)
                    let i81 ← pure ((.ok i80) : Except Zig.ErrName (Zig.Slice))
                    pure (.ret i81))
                  | e => pure e)
                | e => pure e)
              else (do
                pure .br44))
            | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals mem_Allocator_reallocAdvanced__anon_bbf7731c5936Exit) with
          | .br44 => (do
            match ← ((do
              let i85 ← Zig.callRC (mem_Alignment_fromByteUnits (16 : BitVec 64))
              match ← ((do
                let i87 ← pure ((p0).vtable)
                let i88 ← pure i87
                let i89 ← Zig.load (Zig.Ptr) 8 i88
                let i90 ← pure ((p0).ptr)
                let i91 ← (Zig.callC (Zig.extCall (Ext.call0 i89 i90 v36 i85 p3)))
                pure (.br86 i91)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals mem_Allocator_reallocAdvanced__anon_bbf7731c5936Exit) with
              | .br86 v86 => (do
                let i93 ← Zig.callRC (Zig.optPtrIsSome v86)
                if i93 then (do
                  let i95 ← Zig.optPayload v86
                  pure (.br84 i95))
                else (do
                  pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice)))))
              | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals mem_Allocator_reallocAdvanced__anon_bbf7731c5936Exit) with
            | .br84 v84 => (do
              let i98 ← pure i35.len
              let i99 ← pure (v36)
              let i100 ← pure (i98)
              let i101 ← pure (Zig.min false i99 i100)
              let i102 ← pure v84
              let i103 ← pure (i101)
              let i104 ← Zig.sub false i103 (0 : BitVec 64) (safe := false)
              let i105 ← pure (⟨i102, i104⟩ : Zig.Slice)
              let i106 ← pure i35.ptr
              let i107 ← pure i106
              let i108 ← pure (i101)
              let i109 ← Zig.sub false i108 (0 : BitVec 64) (safe := false)
              let i110 ← pure i35.len
              let i111 ← pure (Zig.le false i108 i110)
              match ← ((do
                if i111 then (do
                  pure .br112)
                else (do
                  throw (.site mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals 115 .outOfBounds))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals mem_Allocator_reallocAdvanced__anon_bbf7731c5936Exit) with
              | .br112 => (do
                let i117 ← Zig.callMC (Zig.checkSliceEnd i35.len (0 : BitVec 64) i109 0 >>= fun _ => pure (⟨i107, i109⟩ : Zig.Slice))
                let i118 ← pure i105.len
                let i119 ← pure i117.len
                let i120 ← pure (i118 == i119)
                match ← ((do
                  if i120 then (do
                    pure .br121)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals 124 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals mem_Allocator_reallocAdvanced__anon_bbf7731c5936Exit) with
                | .br121 => (do
                  let i126 ← pure i117.ptr
                  let i127 ← pure i105.ptr
                  let i128 ← Zig.callMC (Zig.ptrProject i126 (·.elem 1 i118))
                  let i129 ← Zig.callMC (Zig.ptrProject i127 (·.elem 1 i118))
                  let i130 ← Zig.callMC (Zig.ptrLe i128 i127)
                  let i131 ← Zig.callMC (Zig.ptrLe i129 i126)
                  let i132 ← pure (i130 || i131)
                  match ← ((do
                    if i132 then (do
                      pure .br133)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals 136 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals mem_Allocator_reallocAdvanced__anon_bbf7731c5936Exit) with
                  | .br133 => (do
                    let _i138 ← Zig.callMC (Zig.memcpy 1 1 1 i105.ptr i126 i105.len i117.len)
                    let _i139 ← pure i35.len
                    let _i140 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i35.ptr i35.len none)
                    let i141 ← Zig.callRC (mem_Alignment_fromByteUnits (16 : BitVec 64))
                    match ← ((do
                      let i143 ← pure ((p0).vtable)
                      let i144 ← Zig.callMC (Zig.ptrProject i143 (·.add 24))
                      let i145 ← Zig.load (Zig.Ptr) 8 i144
                      let i146 ← pure ((p0).ptr)
                      let _i147 ← (Zig.callC (Zig.extCall (Ext.call2 i145 i146 i35 i141 p3)))
                      pure .br142) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals mem_Allocator_reallocAdvanced__anon_bbf7731c5936Exit) with
                    | .br142 => (do
                      let i149 ← pure v84
                      let i150 ← Zig.sub false v36 (0 : BitVec 64) (safe := false)
                      let i151 ← pure (⟨i149, i150⟩ : Zig.Slice)
                      let i152 ← pure i151.ptr
                      let i153 ← pure i151.len
                      let i154 ← pure (i153 == (0 : BitVec 64))
                      let i155 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i152)))
                      let i156 ← pure (i155 &&& (15 : BitVec 64))
                      let i157 ← pure (i156 == (0 : BitVec 64))
                      let i158 ← pure (i154 || i157)
                      match ← ((do
                        if i158 then (do
                          pure .br159)
                        else (do
                          throw (.site mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals 162 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals mem_Allocator_reallocAdvanced__anon_bbf7731c5936Exit) with
                      | .br159 => (do
                        let i164 ← Zig.rem false i153 (2 : BitVec 64)
                        let i165 ← pure (i164 == (0 : BitVec 64))
                        match ← ((do
                          if i165 then (do
                            pure .br166)
                          else (do
                            throw (.site mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals 169 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals mem_Allocator_reallocAdvanced__anon_bbf7731c5936Exit) with
                        | .br166 => (do
                          let i171 ← Zig.divExact false i153 (2 : BitVec 64)
                          let i172 ← Zig.callMC (Zig.checkAlign 16 i152 >>= fun _ => pure i152)
                          let i173 ← pure (⟨i172, i171⟩ : Zig.Slice)
                          let i174 ← pure ((.ok i173) : Except Zig.ErrName (Zig.Slice))
                          pure (.ret i174))
                        | e => pure e)
                      | e => pure e)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals mem_Allocator_reallocAdvanced__anon_bbf7731c5936Exit).run' (default : mem_Allocator_reallocAdvanced__anon_bbf7731c5936Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_reallocAdvanced__anon_bbf7731c5936

structure mem_Allocator_realloc__anon_c129341ebc17Locals where
  deriving Inhabited

inductive mem_Allocator_realloc__anon_c129341ebc17Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_realloc__anon_c129341ebc17 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.callMC Zig.returnAddress
    let i4 ← Zig.callC (mem_Allocator_reallocAdvanced__anon_bbf7731c5936 p0 p1 p2 i3)
    pure (.ret i4)) : Zig.CM Tgt mem_Allocator_realloc__anon_c129341ebc17Locals mem_Allocator_realloc__anon_c129341ebc17Exit).run' (default : mem_Allocator_realloc__anon_c129341ebc17Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_realloc__anon_c129341ebc17

structure Buf_u16_16_0_appendLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_u16_16_0_appendExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br27
  | br39
  | br55
  | br63

def Buf_u16_16_0_append [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 16) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i15 ← pure (((← get).local3).len)
    let i16 ← Zig.add false i15 (2 : BitVec 64)
    let i17 ← Zig.callC (mem_Allocator_realloc__anon_c129341ebc17 p0 i13 i16)
    match i17 with
    | .error _ => (do
      let i19 ← Zig.callRC (Zig.unwrapErr i17)
      let i20 ← pure (i19)
      let i21 ← pure ((.error i20) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i21))
    | .ok v18 => (do
      let i24 ← pure (((← get).local3).len)
      let i25 ← pure v18.len
      let i26 ← pure (Zig.lt false i24 i25)
      match ← ((do
        if i26 then (do
          pure .br27)
        else (do
          throw (.site Buf_u16_16_0_appendLocals 30 .outOfBounds))) : Zig.CM Tgt Buf_u16_16_0_appendLocals Buf_u16_16_0_appendExit) with
      | .br27 => (do
        let i32 ← Zig.callMC (Zig.checkIndex v18.len i24) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 2 i24))
        let _i33 ← Zig.store (α := BitVec 16) 2 i32 p2
        let i35 ← pure (((← get).local3).len)
        let i36 ← Zig.add false i35 (1 : BitVec 64)
        let i37 ← pure v18.len
        let i38 ← pure (Zig.lt false i36 i37)
        match ← ((do
          if i38 then (do
            pure .br39)
          else (do
            throw (.site Buf_u16_16_0_appendLocals 42 .outOfBounds))) : Zig.CM Tgt Buf_u16_16_0_appendLocals Buf_u16_16_0_appendExit) with
        | .br39 => (do
          let i44 ← Zig.callMC (Zig.checkIndex v18.len i36) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 2 i36))
          let _i45 ← Zig.store (α := BitVec 16) 2 i44 (0 : BitVec 16)
          let i47 ← pure (((← get).local3).len)
          let i48 ← Zig.add false i47 (1 : BitVec 64)
          let i49 ← pure v18.ptr
          let i50 ← pure i49
          let i51 ← Zig.sub false i48 (0 : BitVec 64) (safe := false)
          let i52 ← pure v18.len
          let i53 ← Zig.add false i48 (1 : BitVec 64)
          let i54 ← pure (Zig.le false i53 i52)
          match ← ((do
            if i54 then (do
              pure .br55)
            else (do
              throw (.site Buf_u16_16_0_appendLocals 58 .outOfBounds))) : Zig.CM Tgt Buf_u16_16_0_appendLocals Buf_u16_16_0_appendExit) with
          | .br55 => (do
            let i60 ← Zig.callMC (Zig.checkSliceEnd v18.len (0 : BitVec 64) i51 1 >>= fun _ => pure (⟨i50, i51⟩ : Zig.Slice))
            let i61 ← Zig.callMC (Zig.checkSentinelIndex i60.len i51 >>= fun _ => Zig.load (BitVec 16) 2 (i60.ptr.elem 2 i51))
            let i62 ← pure ((0 : BitVec 16) == i61)
            match ← ((do
              if i62 then (do
                pure .br63)
              else (do
                throw (.site Buf_u16_16_0_appendLocals 66 .panic))) : Zig.CM Tgt Buf_u16_16_0_appendLocals Buf_u16_16_0_appendExit) with
            | .br63 => (do
              let i68 ← pure ((.ok i60) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i68))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_u16_16_0_appendLocals Buf_u16_16_0_appendExit).run' (default : Buf_u16_16_0_appendLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_u16_16_0_append

structure mem_Allocator_allocWithOptionsRetAddr__anon_375b6fbf2ca8Locals where
  deriving Inhabited

inductive mem_Allocator_allocWithOptionsRetAddr__anon_375b6fbf2ca8Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br4 (v : Except Zig.ErrName (Zig.Slice))
  | br22
  | br35
  | br43

def mem_Allocator_allocWithOptionsRetAddr__anon_375b6fbf2ca8 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.add false p1 (1 : BitVec 64)
    match ← ((do
      let i5 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_de1f00c497ca p0 i3 p2)
      match i5 with
      | .error _ => (do
        let i7 ← Zig.callRC (Zig.unwrapErr i5)
        let i8 ← pure ((.error i7) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i8))
      | .ok v6 => (do
        let i10 ← pure (v6)
        let i11 ← pure i10
        let i12 ← Zig.sub false i3 (0 : BitVec 64) (safe := false)
        let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
        let i14 ← pure ((.ok i13) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i14))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_375b6fbf2ca8Locals mem_Allocator_allocWithOptionsRetAddr__anon_375b6fbf2ca8Exit) with
    | .br4 v4 => (do
      match v4 with
      | .error _ => (do
        let i17 ← Zig.callRC (Zig.unwrapErr v4)
        let i18 ← pure ((.error i17) : Except Zig.ErrName (Zig.Slice))
        pure (.ret i18))
      | .ok v16 => (do
        let i20 ← pure v16.len
        let i21 ← pure (Zig.lt false p1 i20)
        match ← ((do
          if i21 then (do
            pure .br22)
          else (do
            throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_375b6fbf2ca8Locals 25 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_375b6fbf2ca8Locals mem_Allocator_allocWithOptionsRetAddr__anon_375b6fbf2ca8Exit) with
        | .br22 => (do
          let i27 ← Zig.callMC (Zig.checkIndex v16.len p1) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 2 p1))
          let _i28 ← Zig.store (α := BitVec 16) 2 i27 (0 : BitVec 16)
          let i29 ← pure v16.ptr
          let i30 ← pure i29
          let i31 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
          let i32 ← pure v16.len
          let i33 ← Zig.add false p1 (1 : BitVec 64)
          let i34 ← pure (Zig.le false i33 i32)
          match ← ((do
            if i34 then (do
              pure .br35)
            else (do
              throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_375b6fbf2ca8Locals 38 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_375b6fbf2ca8Locals mem_Allocator_allocWithOptionsRetAddr__anon_375b6fbf2ca8Exit) with
          | .br35 => (do
            let i40 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i31 1 >>= fun _ => pure (⟨i30, i31⟩ : Zig.Slice))
            let i41 ← Zig.callMC (Zig.checkSentinelIndex i40.len i31 >>= fun _ => Zig.load (BitVec 16) 2 (i40.ptr.elem 2 i31))
            let i42 ← pure ((0 : BitVec 16) == i41)
            match ← ((do
              if i42 then (do
                pure .br43)
              else (do
                throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_375b6fbf2ca8Locals 46 .panic))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_375b6fbf2ca8Locals mem_Allocator_allocWithOptionsRetAddr__anon_375b6fbf2ca8Exit) with
            | .br43 => (do
              let i48 ← pure ((.ok i40) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i48))
            | e => pure e)
          | e => pure e)
        | e => pure e))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_375b6fbf2ca8Locals mem_Allocator_allocWithOptionsRetAddr__anon_375b6fbf2ca8Exit).run' (default : mem_Allocator_allocWithOptionsRetAddr__anon_375b6fbf2ca8Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithOptionsRetAddr__anon_375b6fbf2ca8

structure mem_Allocator_allocWithOptions__anon_6a25d32edb06Locals where
  deriving Inhabited

inductive mem_Allocator_allocWithOptions__anon_6a25d32edb06Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_allocWithOptions__anon_6a25d32edb06 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    let i3 ← Zig.callC (mem_Allocator_allocWithOptionsRetAddr__anon_375b6fbf2ca8 p0 p1 i2)
    pure (.ret i3)) : Zig.CM Tgt mem_Allocator_allocWithOptions__anon_6a25d32edb06Locals mem_Allocator_allocWithOptions__anon_6a25d32edb06Exit).run' (default : mem_Allocator_allocWithOptions__anon_6a25d32edb06Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_allocWithOptions__anon_6a25d32edb06

structure Buf_u16_16_0_makeLocals where
  deriving Inhabited

inductive Buf_u16_16_0_makeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def Buf_u16_16_0_make [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_allocWithOptions__anon_6a25d32edb06 p0 p1)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt Buf_u16_16_0_makeLocals Buf_u16_16_0_makeExit).run' (default : Buf_u16_16_0_makeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Buf_u16_16_0_make

structure mem_absorbSentinel__anon_da87bd5769a8Locals where
  local1 : Zig.Slice
  deriving Inhabited

inductive mem_absorbSentinel__anon_da87bd5769a8Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_da87bd5769a8 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i6 ← pure (((← get).local1).len)
    let i7 ← Zig.add false i6 (1 : BitVec 64)
    let i8 ← pure (((← get).local1).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM mem_absorbSentinel__anon_da87bd5769a8Locals mem_absorbSentinel__anon_da87bd5769a8Exit).run' (default : mem_absorbSentinel__anon_da87bd5769a8Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_da87bd5769a8

structure mem_Allocator_free__anon_a2c4c1310d94Locals where
  deriving Inhabited

inductive mem_Allocator_free__anon_a2c4c1310d94Exit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_a2c4c1310d94 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_da87bd5769a8 p1)
    let i3 ← pure i2.ptr
    let i4 ← pure i2.len
    let i5 ← Zig.mul false i4 (2 : BitVec 64) (safe := false)
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, i5⟩ : Zig.Slice)
    match ← ((do
      let i9 ← pure i7.len
      let i10 ← pure (i9)
      let i11 ← pure (i10 == (0 : BitVec 64))
      if i11 then (do
        pure .ret)
      else (do
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_a2c4c1310d94Locals mem_Allocator_free__anon_a2c4c1310d94Exit) with
    | .br8 => (do
      let _i15 ← pure i7.len
      let _i16 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i7.ptr i7.len none)
      let i17 ← Zig.callRC (mem_Alignment_fromByteUnits (16 : BitVec 64))
      let i18 ← Zig.callMC Zig.returnAddress
      match ← ((do
        let i20 ← pure ((p0).vtable)
        let i21 ← Zig.callMC (Zig.ptrProject i20 (·.add 24))
        let i22 ← Zig.load (Zig.Ptr) 8 i21
        let i23 ← pure ((p0).ptr)
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_a2c4c1310d94Locals mem_Allocator_free__anon_a2c4c1310d94Exit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_a2c4c1310d94Locals mem_Allocator_free__anon_a2c4c1310d94Exit).run' (default : mem_Allocator_free__anon_a2c4c1310d94Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_a2c4c1310d94

structure Buf_u16_16_0_releaseLocals where
  deriving Inhabited

inductive Buf_u16_16_0_releaseExit where
  | ret

def Buf_u16_16_0_release [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← Zig.callC (mem_Allocator_free__anon_a2c4c1310d94 p0 p1)
    pure .ret) : Zig.CM Tgt Buf_u16_16_0_releaseLocals Buf_u16_16_0_releaseExit).run' (default : Buf_u16_16_0_releaseLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Buf_u16_16_0_release

structure Buf_u16_16_0_resizeLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_u16_16_0_resizeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br23
  | br36
  | br44

def Buf_u16_16_0_resize [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i14 ← Zig.add false p2 (1 : BitVec 64)
    let i15 ← Zig.callC (mem_Allocator_realloc__anon_c129341ebc17 p0 i13 i14)
    match i15 with
    | .error _ => (do
      let i17 ← Zig.callRC (Zig.unwrapErr i15)
      let i18 ← pure (i17)
      let i19 ← pure ((.error i18) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i19))
    | .ok v16 => (do
      let i21 ← pure v16.len
      let i22 ← pure (Zig.lt false p2 i21)
      match ← ((do
        if i22 then (do
          pure .br23)
        else (do
          throw (.site Buf_u16_16_0_resizeLocals 26 .outOfBounds))) : Zig.CM Tgt Buf_u16_16_0_resizeLocals Buf_u16_16_0_resizeExit) with
      | .br23 => (do
        let i28 ← Zig.callMC (Zig.checkIndex v16.len p2) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 2 p2))
        let _i29 ← Zig.store (α := BitVec 16) 2 i28 (0 : BitVec 16)
        let i30 ← pure v16.ptr
        let i31 ← pure i30
        let i32 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
        let i33 ← pure v16.len
        let i34 ← Zig.add false p2 (1 : BitVec 64)
        let i35 ← pure (Zig.le false i34 i33)
        match ← ((do
          if i35 then (do
            pure .br36)
          else (do
            throw (.site Buf_u16_16_0_resizeLocals 39 .outOfBounds))) : Zig.CM Tgt Buf_u16_16_0_resizeLocals Buf_u16_16_0_resizeExit) with
        | .br36 => (do
          let i41 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i32 1 >>= fun _ => pure (⟨i31, i32⟩ : Zig.Slice))
          let i42 ← Zig.callMC (Zig.checkSentinelIndex i41.len i32 >>= fun _ => Zig.load (BitVec 16) 2 (i41.ptr.elem 2 i32))
          let i43 ← pure ((0 : BitVec 16) == i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site Buf_u16_16_0_resizeLocals 47 .panic))) : Zig.CM Tgt Buf_u16_16_0_resizeLocals Buf_u16_16_0_resizeExit) with
          | .br44 => (do
            let i49 ← pure ((.ok i41) : Except Zig.ErrName (Zig.Slice))
            pure (.ret i49))
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_u16_16_0_resizeLocals Buf_u16_16_0_resizeExit).run' (default : Buf_u16_16_0_resizeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_u16_16_0_resize

structure mem_absorbSentinel__anon_a004c188b8eeLocals where
  deriving Inhabited

inductive mem_absorbSentinel__anon_a004c188b8eeExit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_a004c188b8ee (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    pure (.ret p0)) : Zig.MM mem_absorbSentinel__anon_a004c188b8eeLocals mem_absorbSentinel__anon_a004c188b8eeExit).run' (default : mem_absorbSentinel__anon_a004c188b8eeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_a004c188b8ee

structure mem_Allocator_free__anon_2e5dc35cf367Locals where
  deriving Inhabited

inductive mem_Allocator_free__anon_2e5dc35cf367Exit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_2e5dc35cf367 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_a004c188b8ee p1)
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
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_2e5dc35cf367Locals mem_Allocator_free__anon_2e5dc35cf367Exit) with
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
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_2e5dc35cf367Locals mem_Allocator_free__anon_2e5dc35cf367Exit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_2e5dc35cf367Locals mem_Allocator_free__anon_2e5dc35cf367Exit).run' (default : mem_Allocator_free__anon_2e5dc35cf367Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_2e5dc35cf367

structure mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals where
  local21 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_reallocAdvanced__anon_44dffe82e527Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br9 (v : Except Zig.ErrName (Zig.Slice))
  | br4
  | br27
  | br40 (v : BitVec 64)
  | br50 (v : Option (Zig.Ptr))
  | br70
  | br77
  | br48
  | br90 (v : Option (Zig.Ptr))
  | br88 (v : Zig.Ptr)
  | br116
  | br125
  | br137
  | br146
  | br163
  | br170

def mem_Allocator_reallocAdvanced__anon_44dffe82e527 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) (p3 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s21 ← Zig.allocStack 24 8
  let e ← ((do
    match ← ((do
      let i5 ← pure p1.len
      let i6 ← pure (i5)
      let i7 ← pure (i6 == (0 : BitVec 64))
      if i7 then (do
        match ← ((do
          let i10 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810 p0 p2 p3)
          match i10 with
          | .error _ => (do
            let i12 ← Zig.callRC (Zig.unwrapErr i10)
            let i13 ← pure ((.error i12) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i13))
          | .ok v11 => (do
            let i15 ← pure (v11)
            let i16 ← pure i15
            let i17 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
            let i18 ← pure (⟨i16, i17⟩ : Zig.Slice)
            let i19 ← pure ((.ok i18) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i19))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals mem_Allocator_reallocAdvanced__anon_44dffe82e527Exit) with
        | .br9 v9 => (do
          let i21 ← pure (← get).local21
          let _i22 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i21 v9)
          let i23 ← pure (i21)
          let i24 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i23)
          pure (.ret i24))
        | e => pure e)
      else (do
        pure .br4)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals mem_Allocator_reallocAdvanced__anon_44dffe82e527Exit) with
    | .br4 => (do
      match ← ((do
        let i28 ← pure (p2)
        let i29 ← pure (i28 == (0 : BitVec 64))
        if i29 then (do
          let _i31 ← Zig.callC (mem_Allocator_free__anon_2e5dc35cf367 p0 p1)
          pure (.ret (.ok (⟨(⟨none, 18446744073709551612⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice) : Except Zig.ErrName (Zig.Slice))))
        else (do
          pure .br27)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals mem_Allocator_reallocAdvanced__anon_44dffe82e527Exit) with
      | .br27 => (do
        let i34 ← Zig.callMC (mem_absorbSentinel__anon_a004c188b8ee p1)
        let i35 ← pure i34.ptr
        let i36 ← pure i34.len
        let i37 ← Zig.mul false i36 (4 : BitVec 64) (safe := false)
        let i38 ← pure (i35)
        let i39 ← pure (⟨i38, i37⟩ : Zig.Slice)
        match ← ((do
          let i41 ← Zig.callRC (math_mul__anon_44faaf286c79 (4 : BitVec 64) p2)
          let i42 ← pure (Zig.isNonErr i41)
          if i42 then (do
            let i44 ← Zig.callRC (Zig.unwrapPayload i41)
            pure (.br40 i44))
          else (do
            let _i46 ← Zig.callRC (Zig.unwrapErr i41)
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice))))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals mem_Allocator_reallocAdvanced__anon_44dffe82e527Exit) with
        | .br40 v40 => (do
          match ← ((do
            let i49 ← Zig.callRC (mem_Alignment_fromByteUnits (4 : BitVec 64))
            match ← ((do
              let i51 ← pure ((p0).vtable)
              let i52 ← Zig.callMC (Zig.ptrProject i51 (·.add 16))
              let i53 ← Zig.load (Zig.Ptr) 8 i52
              let i54 ← pure ((p0).ptr)
              let i55 ← (Zig.callC (Zig.extCall (Ext.call1 i53 i54 i39 i49 v40 p3)))
              pure (.br50 i55)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals mem_Allocator_reallocAdvanced__anon_44dffe82e527Exit) with
            | .br50 v50 => (do
              let i57 ← Zig.callRC (Zig.optPtrIsSome v50)
              if i57 then (do
                let i59 ← Zig.optPayload v50
                let i60 ← pure i59
                let i61 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                let i62 ← pure (⟨i60, i61⟩ : Zig.Slice)
                let i63 ← pure i62.ptr
                let i64 ← pure i62.len
                let i65 ← pure (i64 == (0 : BitVec 64))
                let i66 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i63)))
                let i67 ← pure (i66 &&& (3 : BitVec 64))
                let i68 ← pure (i67 == (0 : BitVec 64))
                let i69 ← pure (i65 || i68)
                match ← ((do
                  if i69 then (do
                    pure .br70)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals 73 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals mem_Allocator_reallocAdvanced__anon_44dffe82e527Exit) with
                | .br70 => (do
                  let i75 ← Zig.rem false i64 (4 : BitVec 64)
                  let i76 ← pure (i75 == (0 : BitVec 64))
                  match ← ((do
                    if i76 then (do
                      pure .br77)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals 80 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals mem_Allocator_reallocAdvanced__anon_44dffe82e527Exit) with
                  | .br77 => (do
                    let i82 ← Zig.divExact false i64 (4 : BitVec 64)
                    let i83 ← Zig.callMC (Zig.checkAlign 4 i63 >>= fun _ => pure i63)
                    let i84 ← pure (⟨i83, i82⟩ : Zig.Slice)
                    let i85 ← pure ((.ok i84) : Except Zig.ErrName (Zig.Slice))
                    pure (.ret i85))
                  | e => pure e)
                | e => pure e)
              else (do
                pure .br48))
            | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals mem_Allocator_reallocAdvanced__anon_44dffe82e527Exit) with
          | .br48 => (do
            match ← ((do
              let i89 ← Zig.callRC (mem_Alignment_fromByteUnits (4 : BitVec 64))
              match ← ((do
                let i91 ← pure ((p0).vtable)
                let i92 ← pure i91
                let i93 ← Zig.load (Zig.Ptr) 8 i92
                let i94 ← pure ((p0).ptr)
                let i95 ← (Zig.callC (Zig.extCall (Ext.call0 i93 i94 v40 i89 p3)))
                pure (.br90 i95)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals mem_Allocator_reallocAdvanced__anon_44dffe82e527Exit) with
              | .br90 v90 => (do
                let i97 ← Zig.callRC (Zig.optPtrIsSome v90)
                if i97 then (do
                  let i99 ← Zig.optPayload v90
                  pure (.br88 i99))
                else (do
                  pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice)))))
              | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals mem_Allocator_reallocAdvanced__anon_44dffe82e527Exit) with
            | .br88 v88 => (do
              let i102 ← pure i39.len
              let i103 ← pure (v40)
              let i104 ← pure (i102)
              let i105 ← pure (Zig.min false i103 i104)
              let i106 ← pure v88
              let i107 ← pure (i105)
              let i108 ← Zig.sub false i107 (0 : BitVec 64) (safe := false)
              let i109 ← pure (⟨i106, i108⟩ : Zig.Slice)
              let i110 ← pure i39.ptr
              let i111 ← pure i110
              let i112 ← pure (i105)
              let i113 ← Zig.sub false i112 (0 : BitVec 64) (safe := false)
              let i114 ← pure i39.len
              let i115 ← pure (Zig.le false i112 i114)
              match ← ((do
                if i115 then (do
                  pure .br116)
                else (do
                  throw (.site mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals 119 .outOfBounds))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals mem_Allocator_reallocAdvanced__anon_44dffe82e527Exit) with
              | .br116 => (do
                let i121 ← Zig.callMC (Zig.checkSliceEnd i39.len (0 : BitVec 64) i113 0 >>= fun _ => pure (⟨i111, i113⟩ : Zig.Slice))
                let i122 ← pure i109.len
                let i123 ← pure i121.len
                let i124 ← pure (i122 == i123)
                match ← ((do
                  if i124 then (do
                    pure .br125)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals 128 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals mem_Allocator_reallocAdvanced__anon_44dffe82e527Exit) with
                | .br125 => (do
                  let i130 ← pure i121.ptr
                  let i131 ← pure i109.ptr
                  let i132 ← Zig.callMC (Zig.ptrProject i130 (·.elem 1 i122))
                  let i133 ← Zig.callMC (Zig.ptrProject i131 (·.elem 1 i122))
                  let i134 ← Zig.callMC (Zig.ptrLe i132 i131)
                  let i135 ← Zig.callMC (Zig.ptrLe i133 i130)
                  let i136 ← pure (i134 || i135)
                  match ← ((do
                    if i136 then (do
                      pure .br137)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals 140 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals mem_Allocator_reallocAdvanced__anon_44dffe82e527Exit) with
                  | .br137 => (do
                    let _i142 ← Zig.callMC (Zig.memcpy 1 1 1 i109.ptr i130 i109.len i121.len)
                    let _i143 ← pure i39.len
                    let _i144 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i39.ptr i39.len none)
                    let i145 ← Zig.callRC (mem_Alignment_fromByteUnits (4 : BitVec 64))
                    match ← ((do
                      let i147 ← pure ((p0).vtable)
                      let i148 ← Zig.callMC (Zig.ptrProject i147 (·.add 24))
                      let i149 ← Zig.load (Zig.Ptr) 8 i148
                      let i150 ← pure ((p0).ptr)
                      let _i151 ← (Zig.callC (Zig.extCall (Ext.call2 i149 i150 i39 i145 p3)))
                      pure .br146) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals mem_Allocator_reallocAdvanced__anon_44dffe82e527Exit) with
                    | .br146 => (do
                      let i153 ← pure v88
                      let i154 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                      let i155 ← pure (⟨i153, i154⟩ : Zig.Slice)
                      let i156 ← pure i155.ptr
                      let i157 ← pure i155.len
                      let i158 ← pure (i157 == (0 : BitVec 64))
                      let i159 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i156)))
                      let i160 ← pure (i159 &&& (3 : BitVec 64))
                      let i161 ← pure (i160 == (0 : BitVec 64))
                      let i162 ← pure (i158 || i161)
                      match ← ((do
                        if i162 then (do
                          pure .br163)
                        else (do
                          throw (.site mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals 166 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals mem_Allocator_reallocAdvanced__anon_44dffe82e527Exit) with
                      | .br163 => (do
                        let i168 ← Zig.rem false i157 (4 : BitVec 64)
                        let i169 ← pure (i168 == (0 : BitVec 64))
                        match ← ((do
                          if i169 then (do
                            pure .br170)
                          else (do
                            throw (.site mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals 173 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals mem_Allocator_reallocAdvanced__anon_44dffe82e527Exit) with
                        | .br170 => (do
                          let i175 ← Zig.divExact false i157 (4 : BitVec 64)
                          let i176 ← Zig.callMC (Zig.checkAlign 4 i156 >>= fun _ => pure i156)
                          let i177 ← pure (⟨i176, i175⟩ : Zig.Slice)
                          let i178 ← pure ((.ok i177) : Except Zig.ErrName (Zig.Slice))
                          pure (.ret i178))
                        | e => pure e)
                      | e => pure e)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals mem_Allocator_reallocAdvanced__anon_44dffe82e527Exit).run' { (default : mem_Allocator_reallocAdvanced__anon_44dffe82e527Locals) with local21 := s21 }
  Zig.free s21
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_reallocAdvanced__anon_44dffe82e527

structure mem_Allocator_realloc__anon_bb94af15299aLocals where
  deriving Inhabited

inductive mem_Allocator_realloc__anon_bb94af15299aExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_realloc__anon_bb94af15299a [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.callMC Zig.returnAddress
    let i4 ← Zig.callC (mem_Allocator_reallocAdvanced__anon_44dffe82e527 p0 p1 p2 i3)
    pure (.ret i4)) : Zig.CM Tgt mem_Allocator_realloc__anon_bb94af15299aLocals mem_Allocator_realloc__anon_bb94af15299aExit).run' (default : mem_Allocator_realloc__anon_bb94af15299aLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_realloc__anon_bb94af15299a

structure Buf_u24_4_16777215_appendLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_u24_4_16777215_appendExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br27
  | br39
  | br55
  | br63

def Buf_u24_4_16777215_append [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 24) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i15 ← pure (((← get).local3).len)
    let i16 ← Zig.add false i15 (2 : BitVec 64)
    let i17 ← Zig.callC (mem_Allocator_realloc__anon_bb94af15299a p0 i13 i16)
    match i17 with
    | .error _ => (do
      let i19 ← Zig.callRC (Zig.unwrapErr i17)
      let i20 ← pure (i19)
      let i21 ← pure ((.error i20) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i21))
    | .ok v18 => (do
      let i24 ← pure (((← get).local3).len)
      let i25 ← pure v18.len
      let i26 ← pure (Zig.lt false i24 i25)
      match ← ((do
        if i26 then (do
          pure .br27)
        else (do
          throw (.site Buf_u24_4_16777215_appendLocals 30 .outOfBounds))) : Zig.CM Tgt Buf_u24_4_16777215_appendLocals Buf_u24_4_16777215_appendExit) with
      | .br27 => (do
        let i32 ← Zig.callMC (Zig.checkIndex v18.len i24) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 4 i24))
        let _i33 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.store (α := BitVec 24) 4 i32 p2)
        let i35 ← pure (((← get).local3).len)
        let i36 ← Zig.add false i35 (1 : BitVec 64)
        let i37 ← pure v18.len
        let i38 ← pure (Zig.lt false i36 i37)
        match ← ((do
          if i38 then (do
            pure .br39)
          else (do
            throw (.site Buf_u24_4_16777215_appendLocals 42 .outOfBounds))) : Zig.CM Tgt Buf_u24_4_16777215_appendLocals Buf_u24_4_16777215_appendExit) with
        | .br39 => (do
          let i44 ← Zig.callMC (Zig.checkIndex v18.len i36) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 4 i36))
          let _i45 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.store (α := BitVec 24) 4 i44 (16777215 : BitVec 24))
          let i47 ← pure (((← get).local3).len)
          let i48 ← Zig.add false i47 (1 : BitVec 64)
          let i49 ← pure v18.ptr
          let i50 ← pure i49
          let i51 ← Zig.sub false i48 (0 : BitVec 64) (safe := false)
          let i52 ← pure v18.len
          let i53 ← Zig.add false i48 (1 : BitVec 64)
          let i54 ← pure (Zig.le false i53 i52)
          match ← ((do
            if i54 then (do
              pure .br55)
            else (do
              throw (.site Buf_u24_4_16777215_appendLocals 58 .outOfBounds))) : Zig.CM Tgt Buf_u24_4_16777215_appendLocals Buf_u24_4_16777215_appendExit) with
          | .br55 => (do
            let i60 ← Zig.callMC (Zig.checkSliceEnd v18.len (0 : BitVec 64) i51 1 >>= fun _ => pure (⟨i50, i51⟩ : Zig.Slice))
            let i61 ← Zig.callMC (Zig.checkSentinelIndex i60.len i51 >>= fun _ => (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.load (BitVec 24) 4 (i60.ptr.elem 4 i51)))
            let i62 ← pure ((16777215 : BitVec 24) == i61)
            match ← ((do
              if i62 then (do
                pure .br63)
              else (do
                throw (.site Buf_u24_4_16777215_appendLocals 66 .panic))) : Zig.CM Tgt Buf_u24_4_16777215_appendLocals Buf_u24_4_16777215_appendExit) with
            | .br63 => (do
              let i68 ← pure ((.ok i60) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i68))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_u24_4_16777215_appendLocals Buf_u24_4_16777215_appendExit).run' (default : Buf_u24_4_16777215_appendLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_u24_4_16777215_append

structure mem_Allocator_allocWithOptionsRetAddr__anon_847522082955Locals where
  deriving Inhabited

inductive mem_Allocator_allocWithOptionsRetAddr__anon_847522082955Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br4 (v : Except Zig.ErrName (Zig.Slice))
  | br22
  | br35
  | br43

def mem_Allocator_allocWithOptionsRetAddr__anon_847522082955 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.add false p1 (1 : BitVec 64)
    match ← ((do
      let i5 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_7f4b76fbd810 p0 i3 p2)
      match i5 with
      | .error _ => (do
        let i7 ← Zig.callRC (Zig.unwrapErr i5)
        let i8 ← pure ((.error i7) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i8))
      | .ok v6 => (do
        let i10 ← pure (v6)
        let i11 ← pure i10
        let i12 ← Zig.sub false i3 (0 : BitVec 64) (safe := false)
        let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
        let i14 ← pure ((.ok i13) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i14))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_847522082955Locals mem_Allocator_allocWithOptionsRetAddr__anon_847522082955Exit) with
    | .br4 v4 => (do
      match v4 with
      | .error _ => (do
        let i17 ← Zig.callRC (Zig.unwrapErr v4)
        let i18 ← pure ((.error i17) : Except Zig.ErrName (Zig.Slice))
        pure (.ret i18))
      | .ok v16 => (do
        let i20 ← pure v16.len
        let i21 ← pure (Zig.lt false p1 i20)
        match ← ((do
          if i21 then (do
            pure .br22)
          else (do
            throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_847522082955Locals 25 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_847522082955Locals mem_Allocator_allocWithOptionsRetAddr__anon_847522082955Exit) with
        | .br22 => (do
          let i27 ← Zig.callMC (Zig.checkIndex v16.len p1) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 4 p1))
          let _i28 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.store (α := BitVec 24) 4 i27 (16777215 : BitVec 24))
          let i29 ← pure v16.ptr
          let i30 ← pure i29
          let i31 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
          let i32 ← pure v16.len
          let i33 ← Zig.add false p1 (1 : BitVec 64)
          let i34 ← pure (Zig.le false i33 i32)
          match ← ((do
            if i34 then (do
              pure .br35)
            else (do
              throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_847522082955Locals 38 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_847522082955Locals mem_Allocator_allocWithOptionsRetAddr__anon_847522082955Exit) with
          | .br35 => (do
            let i40 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i31 1 >>= fun _ => pure (⟨i30, i31⟩ : Zig.Slice))
            let i41 ← Zig.callMC (Zig.checkSentinelIndex i40.len i31 >>= fun _ => (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.load (BitVec 24) 4 (i40.ptr.elem 4 i31)))
            let i42 ← pure ((16777215 : BitVec 24) == i41)
            match ← ((do
              if i42 then (do
                pure .br43)
              else (do
                throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_847522082955Locals 46 .panic))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_847522082955Locals mem_Allocator_allocWithOptionsRetAddr__anon_847522082955Exit) with
            | .br43 => (do
              let i48 ← pure ((.ok i40) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i48))
            | e => pure e)
          | e => pure e)
        | e => pure e))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_847522082955Locals mem_Allocator_allocWithOptionsRetAddr__anon_847522082955Exit).run' (default : mem_Allocator_allocWithOptionsRetAddr__anon_847522082955Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithOptionsRetAddr__anon_847522082955

structure mem_Allocator_allocSentinel__anon_a33157083169Locals where
  local4 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_allocSentinel__anon_a33157083169Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_allocSentinel__anon_a33157083169 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s4 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    let i3 ← Zig.callC (mem_Allocator_allocWithOptionsRetAddr__anon_847522082955 p0 p1 i2)
    let i4 ← pure (← get).local4
    let _i5 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i4 i3)
    let i6 ← pure (i4)
    let i7 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i6)
    pure (.ret i7)) : Zig.CM Tgt mem_Allocator_allocSentinel__anon_a33157083169Locals mem_Allocator_allocSentinel__anon_a33157083169Exit).run' { (default : mem_Allocator_allocSentinel__anon_a33157083169Locals) with local4 := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_allocSentinel__anon_a33157083169

structure Buf_u24_4_16777215_makeLocals where
  deriving Inhabited

inductive Buf_u24_4_16777215_makeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def Buf_u24_4_16777215_make [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_allocSentinel__anon_a33157083169 p0 p1)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt Buf_u24_4_16777215_makeLocals Buf_u24_4_16777215_makeExit).run' (default : Buf_u24_4_16777215_makeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Buf_u24_4_16777215_make

structure mem_absorbSentinel__anon_ee55c54f47dbLocals where
  local1 : Zig.Slice
  deriving Inhabited

inductive mem_absorbSentinel__anon_ee55c54f47dbExit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_ee55c54f47db (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i6 ← pure (((← get).local1).len)
    let i7 ← Zig.add false i6 (1 : BitVec 64)
    let i8 ← pure (((← get).local1).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM mem_absorbSentinel__anon_ee55c54f47dbLocals mem_absorbSentinel__anon_ee55c54f47dbExit).run' (default : mem_absorbSentinel__anon_ee55c54f47dbLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_ee55c54f47db

structure mem_Allocator_free__anon_234da70d82c3Locals where
  deriving Inhabited

inductive mem_Allocator_free__anon_234da70d82c3Exit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_234da70d82c3 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_ee55c54f47db p1)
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
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_234da70d82c3Locals mem_Allocator_free__anon_234da70d82c3Exit) with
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
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_234da70d82c3Locals mem_Allocator_free__anon_234da70d82c3Exit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_234da70d82c3Locals mem_Allocator_free__anon_234da70d82c3Exit).run' (default : mem_Allocator_free__anon_234da70d82c3Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_234da70d82c3

structure Buf_u24_4_16777215_releaseLocals where
  deriving Inhabited

inductive Buf_u24_4_16777215_releaseExit where
  | ret

def Buf_u24_4_16777215_release [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← Zig.callC (mem_Allocator_free__anon_234da70d82c3 p0 p1)
    pure .ret) : Zig.CM Tgt Buf_u24_4_16777215_releaseLocals Buf_u24_4_16777215_releaseExit).run' (default : Buf_u24_4_16777215_releaseLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Buf_u24_4_16777215_release

structure Buf_u24_4_16777215_resizeLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_u24_4_16777215_resizeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br23
  | br36
  | br44

def Buf_u24_4_16777215_resize [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i14 ← Zig.add false p2 (1 : BitVec 64)
    let i15 ← Zig.callC (mem_Allocator_realloc__anon_bb94af15299a p0 i13 i14)
    match i15 with
    | .error _ => (do
      let i17 ← Zig.callRC (Zig.unwrapErr i15)
      let i18 ← pure (i17)
      let i19 ← pure ((.error i18) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i19))
    | .ok v16 => (do
      let i21 ← pure v16.len
      let i22 ← pure (Zig.lt false p2 i21)
      match ← ((do
        if i22 then (do
          pure .br23)
        else (do
          throw (.site Buf_u24_4_16777215_resizeLocals 26 .outOfBounds))) : Zig.CM Tgt Buf_u24_4_16777215_resizeLocals Buf_u24_4_16777215_resizeExit) with
      | .br23 => (do
        let i28 ← Zig.callMC (Zig.checkIndex v16.len p2) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 4 p2))
        let _i29 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.store (α := BitVec 24) 4 i28 (16777215 : BitVec 24))
        let i30 ← pure v16.ptr
        let i31 ← pure i30
        let i32 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
        let i33 ← pure v16.len
        let i34 ← Zig.add false p2 (1 : BitVec 64)
        let i35 ← pure (Zig.le false i34 i33)
        match ← ((do
          if i35 then (do
            pure .br36)
          else (do
            throw (.site Buf_u24_4_16777215_resizeLocals 39 .outOfBounds))) : Zig.CM Tgt Buf_u24_4_16777215_resizeLocals Buf_u24_4_16777215_resizeExit) with
        | .br36 => (do
          let i41 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i32 1 >>= fun _ => pure (⟨i31, i32⟩ : Zig.Slice))
          let i42 ← Zig.callMC (Zig.checkSentinelIndex i41.len i32 >>= fun _ => (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.load (BitVec 24) 4 (i41.ptr.elem 4 i32)))
          let i43 ← pure ((16777215 : BitVec 24) == i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site Buf_u24_4_16777215_resizeLocals 47 .panic))) : Zig.CM Tgt Buf_u24_4_16777215_resizeLocals Buf_u24_4_16777215_resizeExit) with
          | .br44 => (do
            let i49 ← pure ((.ok i41) : Except Zig.ErrName (Zig.Slice))
            pure (.ret i49))
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_u24_4_16777215_resizeLocals Buf_u24_4_16777215_resizeExit).run' (default : Buf_u24_4_16777215_resizeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_u24_4_16777215_resize

structure mem_absorbSentinel__anon_13f01a73e2c7Locals where
  deriving Inhabited

inductive mem_absorbSentinel__anon_13f01a73e2c7Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_13f01a73e2c7 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    pure (.ret p0)) : Zig.MM mem_absorbSentinel__anon_13f01a73e2c7Locals mem_absorbSentinel__anon_13f01a73e2c7Exit).run' (default : mem_absorbSentinel__anon_13f01a73e2c7Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_13f01a73e2c7

structure mem_Allocator_free__anon_4356578e8ef5Locals where
  deriving Inhabited

inductive mem_Allocator_free__anon_4356578e8ef5Exit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_4356578e8ef5 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_13f01a73e2c7 p1)
    let i3 ← pure i2.ptr
    let i4 ← pure i2.len
    let i5 ← Zig.mul false i4 (1 : BitVec 64) (safe := false)
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, i5⟩ : Zig.Slice)
    match ← ((do
      let i9 ← pure i7.len
      let i10 ← pure (i9)
      let i11 ← pure (i10 == (0 : BitVec 64))
      if i11 then (do
        pure .ret)
      else (do
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_4356578e8ef5Locals mem_Allocator_free__anon_4356578e8ef5Exit) with
    | .br8 => (do
      let _i15 ← pure i7.len
      let _i16 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i7.ptr i7.len none)
      let i17 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
      let i18 ← Zig.callMC Zig.returnAddress
      match ← ((do
        let i20 ← pure ((p0).vtable)
        let i21 ← Zig.callMC (Zig.ptrProject i20 (·.add 24))
        let i22 ← Zig.load (Zig.Ptr) 8 i21
        let i23 ← pure ((p0).ptr)
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_4356578e8ef5Locals mem_Allocator_free__anon_4356578e8ef5Exit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_4356578e8ef5Locals mem_Allocator_free__anon_4356578e8ef5Exit).run' (default : mem_Allocator_free__anon_4356578e8ef5Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_4356578e8ef5

structure mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Locals where
  local21 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br9 (v : Except Zig.ErrName (Zig.Slice))
  | br4
  | br27
  | br40 (v : BitVec 64)
  | br50 (v : Option (Zig.Ptr))
  | br48
  | br73 (v : Option (Zig.Ptr))
  | br71 (v : Zig.Ptr)
  | br99
  | br108
  | br120
  | br129

def mem_Allocator_reallocAdvanced__anon_f6df9f9552d0 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) (p3 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s21 ← Zig.allocStack 24 8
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
            let i15 ← pure (v11)
            let i16 ← pure i15
            let i17 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
            let i18 ← pure (⟨i16, i17⟩ : Zig.Slice)
            let i19 ← pure ((.ok i18) : Except Zig.ErrName (Zig.Slice))
            pure (.br9 i19))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Locals mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Exit) with
        | .br9 v9 => (do
          let i21 ← pure (← get).local21
          let _i22 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i21 v9)
          let i23 ← pure (i21)
          let i24 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i23)
          pure (.ret i24))
        | e => pure e)
      else (do
        pure .br4)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Locals mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Exit) with
    | .br4 => (do
      match ← ((do
        let i28 ← pure (p2)
        let i29 ← pure (i28 == (0 : BitVec 64))
        if i29 then (do
          let _i31 ← Zig.callC (mem_Allocator_free__anon_4356578e8ef5 p0 p1)
          pure (.ret (.ok (⟨(⟨none, 18446744073709551615⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice) : Except Zig.ErrName (Zig.Slice))))
        else (do
          pure .br27)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Locals mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Exit) with
      | .br27 => (do
        let i34 ← Zig.callMC (mem_absorbSentinel__anon_13f01a73e2c7 p1)
        let i35 ← pure i34.ptr
        let i36 ← pure i34.len
        let i37 ← Zig.mul false i36 (1 : BitVec 64) (safe := false)
        let i38 ← pure (i35)
        let i39 ← pure (⟨i38, i37⟩ : Zig.Slice)
        match ← ((do
          let i41 ← Zig.callRC (math_mul__anon_44faaf286c79 (1 : BitVec 64) p2)
          let i42 ← pure (Zig.isNonErr i41)
          if i42 then (do
            let i44 ← Zig.callRC (Zig.unwrapPayload i41)
            pure (.br40 i44))
          else (do
            let _i46 ← Zig.callRC (Zig.unwrapErr i41)
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice))))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Locals mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Exit) with
        | .br40 v40 => (do
          match ← ((do
            let i49 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
            match ← ((do
              let i51 ← pure ((p0).vtable)
              let i52 ← Zig.callMC (Zig.ptrProject i51 (·.add 16))
              let i53 ← Zig.load (Zig.Ptr) 8 i52
              let i54 ← pure ((p0).ptr)
              let i55 ← (Zig.callC (Zig.extCall (Ext.call1 i53 i54 i39 i49 v40 p3)))
              pure (.br50 i55)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Locals mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Exit) with
            | .br50 v50 => (do
              let i57 ← Zig.callRC (Zig.optPtrIsSome v50)
              if i57 then (do
                let i59 ← Zig.optPayload v50
                let i60 ← pure i59
                let i61 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                let i62 ← pure (⟨i60, i61⟩ : Zig.Slice)
                let i63 ← pure i62.ptr
                let i64 ← pure i62.len
                let i65 ← Zig.mul false i64 (1 : BitVec 64) (safe := false)
                let i66 ← pure (i63)
                let i67 ← pure (⟨i66, i65⟩ : Zig.Slice)
                let i68 ← pure ((.ok i67) : Except Zig.ErrName (Zig.Slice))
                pure (.ret i68))
              else (do
                pure .br48))
            | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Locals mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Exit) with
          | .br48 => (do
            match ← ((do
              let i72 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
              match ← ((do
                let i74 ← pure ((p0).vtable)
                let i75 ← pure i74
                let i76 ← Zig.load (Zig.Ptr) 8 i75
                let i77 ← pure ((p0).ptr)
                let i78 ← (Zig.callC (Zig.extCall (Ext.call0 i76 i77 v40 i72 p3)))
                pure (.br73 i78)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Locals mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Exit) with
              | .br73 v73 => (do
                let i80 ← Zig.callRC (Zig.optPtrIsSome v73)
                if i80 then (do
                  let i82 ← Zig.optPayload v73
                  pure (.br71 i82))
                else (do
                  pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice)))))
              | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Locals mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Exit) with
            | .br71 v71 => (do
              let i85 ← pure i39.len
              let i86 ← pure (v40)
              let i87 ← pure (i85)
              let i88 ← pure (Zig.min false i86 i87)
              let i89 ← pure v71
              let i90 ← pure (i88)
              let i91 ← Zig.sub false i90 (0 : BitVec 64) (safe := false)
              let i92 ← pure (⟨i89, i91⟩ : Zig.Slice)
              let i93 ← pure i39.ptr
              let i94 ← pure i93
              let i95 ← pure (i88)
              let i96 ← Zig.sub false i95 (0 : BitVec 64) (safe := false)
              let i97 ← pure i39.len
              let i98 ← pure (Zig.le false i95 i97)
              match ← ((do
                if i98 then (do
                  pure .br99)
                else (do
                  throw (.site mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Locals 102 .outOfBounds))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Locals mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Exit) with
              | .br99 => (do
                let i104 ← Zig.callMC (Zig.checkSliceEnd i39.len (0 : BitVec 64) i96 0 >>= fun _ => pure (⟨i94, i96⟩ : Zig.Slice))
                let i105 ← pure i92.len
                let i106 ← pure i104.len
                let i107 ← pure (i105 == i106)
                match ← ((do
                  if i107 then (do
                    pure .br108)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Locals 111 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Locals mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Exit) with
                | .br108 => (do
                  let i113 ← pure i104.ptr
                  let i114 ← pure i92.ptr
                  let i115 ← Zig.callMC (Zig.ptrProject i113 (·.elem 1 i105))
                  let i116 ← Zig.callMC (Zig.ptrProject i114 (·.elem 1 i105))
                  let i117 ← Zig.callMC (Zig.ptrLe i115 i114)
                  let i118 ← Zig.callMC (Zig.ptrLe i116 i113)
                  let i119 ← pure (i117 || i118)
                  match ← ((do
                    if i119 then (do
                      pure .br120)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Locals 123 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Locals mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Exit) with
                  | .br120 => (do
                    let _i125 ← Zig.callMC (Zig.memcpy 1 1 1 i92.ptr i113 i92.len i104.len)
                    let _i126 ← pure i39.len
                    let _i127 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i39.ptr i39.len none)
                    let i128 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
                    match ← ((do
                      let i130 ← pure ((p0).vtable)
                      let i131 ← Zig.callMC (Zig.ptrProject i130 (·.add 24))
                      let i132 ← Zig.load (Zig.Ptr) 8 i131
                      let i133 ← pure ((p0).ptr)
                      let _i134 ← (Zig.callC (Zig.extCall (Ext.call2 i132 i133 i39 i128 p3)))
                      pure .br129) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Locals mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Exit) with
                    | .br129 => (do
                      let i136 ← pure v71
                      let i137 ← Zig.sub false v40 (0 : BitVec 64) (safe := false)
                      let i138 ← pure (⟨i136, i137⟩ : Zig.Slice)
                      let i139 ← pure i138.ptr
                      let i140 ← pure i138.len
                      let i141 ← Zig.mul false i140 (1 : BitVec 64) (safe := false)
                      let i142 ← pure (i139)
                      let i143 ← pure (⟨i142, i141⟩ : Zig.Slice)
                      let i144 ← pure ((.ok i143) : Except Zig.ErrName (Zig.Slice))
                      pure (.ret i144))
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Locals mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Exit).run' { (default : mem_Allocator_reallocAdvanced__anon_f6df9f9552d0Locals) with local21 := s21 }
  Zig.free s21
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_reallocAdvanced__anon_f6df9f9552d0

structure mem_Allocator_realloc__anon_ea72cd375cd9Locals where
  deriving Inhabited

inductive mem_Allocator_realloc__anon_ea72cd375cd9Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_realloc__anon_ea72cd375cd9 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.callMC Zig.returnAddress
    let i4 ← Zig.callC (mem_Allocator_reallocAdvanced__anon_f6df9f9552d0 p0 p1 p2 i3)
    pure (.ret i4)) : Zig.CM Tgt mem_Allocator_realloc__anon_ea72cd375cd9Locals mem_Allocator_realloc__anon_ea72cd375cd9Exit).run' (default : mem_Allocator_realloc__anon_ea72cd375cd9Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_realloc__anon_ea72cd375cd9

structure Buf_u7_1_127_appendLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_u7_1_127_appendExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br27
  | br39
  | br55
  | br63

def Buf_u7_1_127_append [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 7) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i15 ← pure (((← get).local3).len)
    let i16 ← Zig.add false i15 (2 : BitVec 64)
    let i17 ← Zig.callC (mem_Allocator_realloc__anon_ea72cd375cd9 p0 i13 i16)
    match i17 with
    | .error _ => (do
      let i19 ← Zig.callRC (Zig.unwrapErr i17)
      let i20 ← pure (i19)
      let i21 ← pure ((.error i20) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i21))
    | .ok v18 => (do
      let i24 ← pure (((← get).local3).len)
      let i25 ← pure v18.len
      let i26 ← pure (Zig.lt false i24 i25)
      match ← ((do
        if i26 then (do
          pure .br27)
        else (do
          throw (.site Buf_u7_1_127_appendLocals 30 .outOfBounds))) : Zig.CM Tgt Buf_u7_1_127_appendLocals Buf_u7_1_127_appendExit) with
      | .br27 => (do
        let i32 ← Zig.callMC (Zig.checkIndex v18.len i24) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 1 i24))
        let _i33 ← (letI : Zig.Enc (BitVec 7) := Zig.intEncExt .little false 7; Zig.store (α := BitVec 7) 1 i32 p2)
        let i35 ← pure (((← get).local3).len)
        let i36 ← Zig.add false i35 (1 : BitVec 64)
        let i37 ← pure v18.len
        let i38 ← pure (Zig.lt false i36 i37)
        match ← ((do
          if i38 then (do
            pure .br39)
          else (do
            throw (.site Buf_u7_1_127_appendLocals 42 .outOfBounds))) : Zig.CM Tgt Buf_u7_1_127_appendLocals Buf_u7_1_127_appendExit) with
        | .br39 => (do
          let i44 ← Zig.callMC (Zig.checkIndex v18.len i36) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 1 i36))
          let _i45 ← (letI : Zig.Enc (BitVec 7) := Zig.intEncExt .little false 7; Zig.store (α := BitVec 7) 1 i44 (127 : BitVec 7))
          let i47 ← pure (((← get).local3).len)
          let i48 ← Zig.add false i47 (1 : BitVec 64)
          let i49 ← pure v18.ptr
          let i50 ← pure i49
          let i51 ← Zig.sub false i48 (0 : BitVec 64) (safe := false)
          let i52 ← pure v18.len
          let i53 ← Zig.add false i48 (1 : BitVec 64)
          let i54 ← pure (Zig.le false i53 i52)
          match ← ((do
            if i54 then (do
              pure .br55)
            else (do
              throw (.site Buf_u7_1_127_appendLocals 58 .outOfBounds))) : Zig.CM Tgt Buf_u7_1_127_appendLocals Buf_u7_1_127_appendExit) with
          | .br55 => (do
            let i60 ← Zig.callMC (Zig.checkSliceEnd v18.len (0 : BitVec 64) i51 1 >>= fun _ => pure (⟨i50, i51⟩ : Zig.Slice))
            let i61 ← Zig.callMC (Zig.checkSentinelIndex i60.len i51 >>= fun _ => (letI : Zig.Enc (BitVec 7) := Zig.intEncExt .little false 7; Zig.load (BitVec 7) 1 (i60.ptr.elem 1 i51)))
            let i62 ← pure ((127 : BitVec 7) == i61)
            match ← ((do
              if i62 then (do
                pure .br63)
              else (do
                throw (.site Buf_u7_1_127_appendLocals 66 .panic))) : Zig.CM Tgt Buf_u7_1_127_appendLocals Buf_u7_1_127_appendExit) with
            | .br63 => (do
              let i68 ← pure ((.ok i60) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i68))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_u7_1_127_appendLocals Buf_u7_1_127_appendExit).run' (default : Buf_u7_1_127_appendLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_u7_1_127_append

structure mem_Allocator_allocWithOptionsRetAddr__anon_e594177c5411Locals where
  deriving Inhabited

inductive mem_Allocator_allocWithOptionsRetAddr__anon_e594177c5411Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br4 (v : Except Zig.ErrName (Zig.Slice))
  | br22
  | br35
  | br43

def mem_Allocator_allocWithOptionsRetAddr__anon_e594177c5411 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.add false p1 (1 : BitVec 64)
    match ← ((do
      let i5 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43 p0 i3 p2)
      match i5 with
      | .error _ => (do
        let i7 ← Zig.callRC (Zig.unwrapErr i5)
        let i8 ← pure ((.error i7) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i8))
      | .ok v6 => (do
        let i10 ← pure (v6)
        let i11 ← pure i10
        let i12 ← Zig.sub false i3 (0 : BitVec 64) (safe := false)
        let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
        let i14 ← pure ((.ok i13) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i14))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_e594177c5411Locals mem_Allocator_allocWithOptionsRetAddr__anon_e594177c5411Exit) with
    | .br4 v4 => (do
      match v4 with
      | .error _ => (do
        let i17 ← Zig.callRC (Zig.unwrapErr v4)
        let i18 ← pure ((.error i17) : Except Zig.ErrName (Zig.Slice))
        pure (.ret i18))
      | .ok v16 => (do
        let i20 ← pure v16.len
        let i21 ← pure (Zig.lt false p1 i20)
        match ← ((do
          if i21 then (do
            pure .br22)
          else (do
            throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_e594177c5411Locals 25 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_e594177c5411Locals mem_Allocator_allocWithOptionsRetAddr__anon_e594177c5411Exit) with
        | .br22 => (do
          let i27 ← Zig.callMC (Zig.checkIndex v16.len p1) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 1 p1))
          let _i28 ← (letI : Zig.Enc (BitVec 7) := Zig.intEncExt .little false 7; Zig.store (α := BitVec 7) 1 i27 (127 : BitVec 7))
          let i29 ← pure v16.ptr
          let i30 ← pure i29
          let i31 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
          let i32 ← pure v16.len
          let i33 ← Zig.add false p1 (1 : BitVec 64)
          let i34 ← pure (Zig.le false i33 i32)
          match ← ((do
            if i34 then (do
              pure .br35)
            else (do
              throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_e594177c5411Locals 38 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_e594177c5411Locals mem_Allocator_allocWithOptionsRetAddr__anon_e594177c5411Exit) with
          | .br35 => (do
            let i40 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i31 1 >>= fun _ => pure (⟨i30, i31⟩ : Zig.Slice))
            let i41 ← Zig.callMC (Zig.checkSentinelIndex i40.len i31 >>= fun _ => (letI : Zig.Enc (BitVec 7) := Zig.intEncExt .little false 7; Zig.load (BitVec 7) 1 (i40.ptr.elem 1 i31)))
            let i42 ← pure ((127 : BitVec 7) == i41)
            match ← ((do
              if i42 then (do
                pure .br43)
              else (do
                throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_e594177c5411Locals 46 .panic))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_e594177c5411Locals mem_Allocator_allocWithOptionsRetAddr__anon_e594177c5411Exit) with
            | .br43 => (do
              let i48 ← pure ((.ok i40) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i48))
            | e => pure e)
          | e => pure e)
        | e => pure e))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_e594177c5411Locals mem_Allocator_allocWithOptionsRetAddr__anon_e594177c5411Exit).run' (default : mem_Allocator_allocWithOptionsRetAddr__anon_e594177c5411Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithOptionsRetAddr__anon_e594177c5411

structure mem_Allocator_allocSentinel__anon_b8c4008cb15bLocals where
  local4 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_allocSentinel__anon_b8c4008cb15bExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_allocSentinel__anon_b8c4008cb15b [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s4 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    let i3 ← Zig.callC (mem_Allocator_allocWithOptionsRetAddr__anon_e594177c5411 p0 p1 i2)
    let i4 ← pure (← get).local4
    let _i5 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i4 i3)
    let i6 ← pure (i4)
    let i7 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i6)
    pure (.ret i7)) : Zig.CM Tgt mem_Allocator_allocSentinel__anon_b8c4008cb15bLocals mem_Allocator_allocSentinel__anon_b8c4008cb15bExit).run' { (default : mem_Allocator_allocSentinel__anon_b8c4008cb15bLocals) with local4 := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_allocSentinel__anon_b8c4008cb15b

structure Buf_u7_1_127_makeLocals where
  deriving Inhabited

inductive Buf_u7_1_127_makeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def Buf_u7_1_127_make [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_allocSentinel__anon_b8c4008cb15b p0 p1)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt Buf_u7_1_127_makeLocals Buf_u7_1_127_makeExit).run' (default : Buf_u7_1_127_makeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Buf_u7_1_127_make

structure mem_absorbSentinel__anon_c47fcff1014dLocals where
  local1 : Zig.Slice
  deriving Inhabited

inductive mem_absorbSentinel__anon_c47fcff1014dExit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_c47fcff1014d (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i6 ← pure (((← get).local1).len)
    let i7 ← Zig.add false i6 (1 : BitVec 64)
    let i8 ← pure (((← get).local1).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM mem_absorbSentinel__anon_c47fcff1014dLocals mem_absorbSentinel__anon_c47fcff1014dExit).run' (default : mem_absorbSentinel__anon_c47fcff1014dLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_c47fcff1014d

structure mem_Allocator_free__anon_79fa222c6d4fLocals where
  deriving Inhabited

inductive mem_Allocator_free__anon_79fa222c6d4fExit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_79fa222c6d4f [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_c47fcff1014d p1)
    let i3 ← pure i2.ptr
    let i4 ← pure i2.len
    let i5 ← Zig.mul false i4 (1 : BitVec 64) (safe := false)
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, i5⟩ : Zig.Slice)
    match ← ((do
      let i9 ← pure i7.len
      let i10 ← pure (i9)
      let i11 ← pure (i10 == (0 : BitVec 64))
      if i11 then (do
        pure .ret)
      else (do
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_79fa222c6d4fLocals mem_Allocator_free__anon_79fa222c6d4fExit) with
    | .br8 => (do
      let _i15 ← pure i7.len
      let _i16 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i7.ptr i7.len none)
      let i17 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
      let i18 ← Zig.callMC Zig.returnAddress
      match ← ((do
        let i20 ← pure ((p0).vtable)
        let i21 ← Zig.callMC (Zig.ptrProject i20 (·.add 24))
        let i22 ← Zig.load (Zig.Ptr) 8 i21
        let i23 ← pure ((p0).ptr)
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call2 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_79fa222c6d4fLocals mem_Allocator_free__anon_79fa222c6d4fExit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_79fa222c6d4fLocals mem_Allocator_free__anon_79fa222c6d4fExit).run' (default : mem_Allocator_free__anon_79fa222c6d4fLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_79fa222c6d4f

structure Buf_u7_1_127_releaseLocals where
  deriving Inhabited

inductive Buf_u7_1_127_releaseExit where
  | ret

def Buf_u7_1_127_release [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← Zig.callC (mem_Allocator_free__anon_79fa222c6d4f p0 p1)
    pure .ret) : Zig.CM Tgt Buf_u7_1_127_releaseLocals Buf_u7_1_127_releaseExit).run' (default : Buf_u7_1_127_releaseLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Buf_u7_1_127_release

structure Buf_u7_1_127_resizeLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_u7_1_127_resizeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br23
  | br36
  | br44

def Buf_u7_1_127_resize [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i14 ← Zig.add false p2 (1 : BitVec 64)
    let i15 ← Zig.callC (mem_Allocator_realloc__anon_ea72cd375cd9 p0 i13 i14)
    match i15 with
    | .error _ => (do
      let i17 ← Zig.callRC (Zig.unwrapErr i15)
      let i18 ← pure (i17)
      let i19 ← pure ((.error i18) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i19))
    | .ok v16 => (do
      let i21 ← pure v16.len
      let i22 ← pure (Zig.lt false p2 i21)
      match ← ((do
        if i22 then (do
          pure .br23)
        else (do
          throw (.site Buf_u7_1_127_resizeLocals 26 .outOfBounds))) : Zig.CM Tgt Buf_u7_1_127_resizeLocals Buf_u7_1_127_resizeExit) with
      | .br23 => (do
        let i28 ← Zig.callMC (Zig.checkIndex v16.len p2) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 1 p2))
        let _i29 ← (letI : Zig.Enc (BitVec 7) := Zig.intEncExt .little false 7; Zig.store (α := BitVec 7) 1 i28 (127 : BitVec 7))
        let i30 ← pure v16.ptr
        let i31 ← pure i30
        let i32 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
        let i33 ← pure v16.len
        let i34 ← Zig.add false p2 (1 : BitVec 64)
        let i35 ← pure (Zig.le false i34 i33)
        match ← ((do
          if i35 then (do
            pure .br36)
          else (do
            throw (.site Buf_u7_1_127_resizeLocals 39 .outOfBounds))) : Zig.CM Tgt Buf_u7_1_127_resizeLocals Buf_u7_1_127_resizeExit) with
        | .br36 => (do
          let i41 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i32 1 >>= fun _ => pure (⟨i31, i32⟩ : Zig.Slice))
          let i42 ← Zig.callMC (Zig.checkSentinelIndex i41.len i32 >>= fun _ => (letI : Zig.Enc (BitVec 7) := Zig.intEncExt .little false 7; Zig.load (BitVec 7) 1 (i41.ptr.elem 1 i32)))
          let i43 ← pure ((127 : BitVec 7) == i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site Buf_u7_1_127_resizeLocals 47 .panic))) : Zig.CM Tgt Buf_u7_1_127_resizeLocals Buf_u7_1_127_resizeExit) with
          | .br44 => (do
            let i49 ← pure ((.ok i41) : Except Zig.ErrName (Zig.Slice))
            pure (.ret i49))
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_u7_1_127_resizeLocals Buf_u7_1_127_resizeExit).run' (default : Buf_u7_1_127_resizeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_u7_1_127_resize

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
        let _i20 ← (Zig.callC (Zig.extCall (Ext.call2 i18 i19 i3 i13 i14)))
        pure .br15) : Zig.CM Tgt mem_Allocator_free__anon_1e60e7ef40f5Locals mem_Allocator_free__anon_1e60e7ef40f5Exit) with
      | .br15 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_1e60e7ef40f5Locals mem_Allocator_free__anon_1e60e7ef40f5Exit).run' (default : mem_Allocator_free__anon_1e60e7ef40f5Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_1e60e7ef40f5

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
              let i50 ← (Zig.callC (Zig.extCall (Ext.call1 i48 i49 i34 i44 v35 p3)))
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
                let i69 ← (Zig.callC (Zig.extCall (Ext.call0 i67 i68 v35 i63 p3)))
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
                      let _i125 ← (Zig.callC (Zig.extCall (Ext.call2 i123 i124 i34 i119 p3)))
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

structure Buf_u8_1_255_appendLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_u8_1_255_appendExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br27
  | br39
  | br55
  | br63

def Buf_u8_1_255_append [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 8) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i15 ← pure (((← get).local3).len)
    let i16 ← Zig.add false i15 (2 : BitVec 64)
    let i17 ← Zig.callC (mem_Allocator_realloc__anon_af0c43114565 p0 i13 i16)
    match i17 with
    | .error _ => (do
      let i19 ← Zig.callRC (Zig.unwrapErr i17)
      let i20 ← pure (i19)
      let i21 ← pure ((.error i20) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i21))
    | .ok v18 => (do
      let i24 ← pure (((← get).local3).len)
      let i25 ← pure v18.len
      let i26 ← pure (Zig.lt false i24 i25)
      match ← ((do
        if i26 then (do
          pure .br27)
        else (do
          throw (.site Buf_u8_1_255_appendLocals 30 .outOfBounds))) : Zig.CM Tgt Buf_u8_1_255_appendLocals Buf_u8_1_255_appendExit) with
      | .br27 => (do
        let i32 ← Zig.callMC (Zig.checkIndex v18.len i24) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 1 i24))
        let _i33 ← Zig.store (α := BitVec 8) 1 i32 p2
        let i35 ← pure (((← get).local3).len)
        let i36 ← Zig.add false i35 (1 : BitVec 64)
        let i37 ← pure v18.len
        let i38 ← pure (Zig.lt false i36 i37)
        match ← ((do
          if i38 then (do
            pure .br39)
          else (do
            throw (.site Buf_u8_1_255_appendLocals 42 .outOfBounds))) : Zig.CM Tgt Buf_u8_1_255_appendLocals Buf_u8_1_255_appendExit) with
        | .br39 => (do
          let i44 ← Zig.callMC (Zig.checkIndex v18.len i36) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 1 i36))
          let _i45 ← Zig.store (α := BitVec 8) 1 i44 (255 : BitVec 8)
          let i47 ← pure (((← get).local3).len)
          let i48 ← Zig.add false i47 (1 : BitVec 64)
          let i49 ← pure v18.ptr
          let i50 ← pure i49
          let i51 ← Zig.sub false i48 (0 : BitVec 64) (safe := false)
          let i52 ← pure v18.len
          let i53 ← Zig.add false i48 (1 : BitVec 64)
          let i54 ← pure (Zig.le false i53 i52)
          match ← ((do
            if i54 then (do
              pure .br55)
            else (do
              throw (.site Buf_u8_1_255_appendLocals 58 .outOfBounds))) : Zig.CM Tgt Buf_u8_1_255_appendLocals Buf_u8_1_255_appendExit) with
          | .br55 => (do
            let i60 ← Zig.callMC (Zig.checkSliceEnd v18.len (0 : BitVec 64) i51 1 >>= fun _ => pure (⟨i50, i51⟩ : Zig.Slice))
            let i61 ← Zig.callMC (Zig.checkSentinelIndex i60.len i51 >>= fun _ => Zig.load (BitVec 8) 1 (i60.ptr.elem 1 i51))
            let i62 ← pure ((255 : BitVec 8) == i61)
            match ← ((do
              if i62 then (do
                pure .br63)
              else (do
                throw (.site Buf_u8_1_255_appendLocals 66 .panic))) : Zig.CM Tgt Buf_u8_1_255_appendLocals Buf_u8_1_255_appendExit) with
            | .br63 => (do
              let i68 ← pure ((.ok i60) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i68))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_u8_1_255_appendLocals Buf_u8_1_255_appendExit).run' (default : Buf_u8_1_255_appendLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_u8_1_255_append

structure mem_Allocator_allocWithOptionsRetAddr__anon_207db0a67bb1Locals where
  deriving Inhabited

inductive mem_Allocator_allocWithOptionsRetAddr__anon_207db0a67bb1Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br4 (v : Except Zig.ErrName (Zig.Slice))
  | br21
  | br34
  | br42

def mem_Allocator_allocWithOptionsRetAddr__anon_207db0a67bb1 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.add false p1 (1 : BitVec 64)
    match ← ((do
      let i5 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_0aadb2616c43 p0 i3 p2)
      match i5 with
      | .error _ => (do
        let i7 ← Zig.callRC (Zig.unwrapErr i5)
        let i8 ← pure ((.error i7) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i8))
      | .ok v6 => (do
        let i10 ← pure v6
        let i11 ← Zig.sub false i3 (0 : BitVec 64) (safe := false)
        let i12 ← pure (⟨i10, i11⟩ : Zig.Slice)
        let i13 ← pure ((.ok i12) : Except Zig.ErrName (Zig.Slice))
        pure (.br4 i13))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_207db0a67bb1Locals mem_Allocator_allocWithOptionsRetAddr__anon_207db0a67bb1Exit) with
    | .br4 v4 => (do
      match v4 with
      | .error _ => (do
        let i16 ← Zig.callRC (Zig.unwrapErr v4)
        let i17 ← pure ((.error i16) : Except Zig.ErrName (Zig.Slice))
        pure (.ret i17))
      | .ok v15 => (do
        let i19 ← pure v15.len
        let i20 ← pure (Zig.lt false p1 i19)
        match ← ((do
          if i20 then (do
            pure .br21)
          else (do
            throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_207db0a67bb1Locals 24 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_207db0a67bb1Locals mem_Allocator_allocWithOptionsRetAddr__anon_207db0a67bb1Exit) with
        | .br21 => (do
          let i26 ← Zig.callMC (Zig.checkIndex v15.len p1) >>= fun _ => Zig.callMC (Zig.ptrProject v15.ptr (·.elem 1 p1))
          let _i27 ← Zig.store (α := BitVec 8) 1 i26 (255 : BitVec 8)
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
              throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_207db0a67bb1Locals 37 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_207db0a67bb1Locals mem_Allocator_allocWithOptionsRetAddr__anon_207db0a67bb1Exit) with
          | .br34 => (do
            let i39 ← Zig.callMC (Zig.checkSliceEnd v15.len (0 : BitVec 64) i30 1 >>= fun _ => pure (⟨i29, i30⟩ : Zig.Slice))
            let i40 ← Zig.callMC (Zig.checkSentinelIndex i39.len i30 >>= fun _ => Zig.load (BitVec 8) 1 (i39.ptr.elem 1 i30))
            let i41 ← pure ((255 : BitVec 8) == i40)
            match ← ((do
              if i41 then (do
                pure .br42)
              else (do
                throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_207db0a67bb1Locals 45 .panic))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_207db0a67bb1Locals mem_Allocator_allocWithOptionsRetAddr__anon_207db0a67bb1Exit) with
            | .br42 => (do
              let i47 ← pure ((.ok i39) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i47))
            | e => pure e)
          | e => pure e)
        | e => pure e))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_207db0a67bb1Locals mem_Allocator_allocWithOptionsRetAddr__anon_207db0a67bb1Exit).run' (default : mem_Allocator_allocWithOptionsRetAddr__anon_207db0a67bb1Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithOptionsRetAddr__anon_207db0a67bb1

structure mem_Allocator_allocSentinel__anon_97678a214f72Locals where
  local4 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_allocSentinel__anon_97678a214f72Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_allocSentinel__anon_97678a214f72 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s4 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    let i3 ← Zig.callC (mem_Allocator_allocWithOptionsRetAddr__anon_207db0a67bb1 p0 p1 i2)
    let i4 ← pure (← get).local4
    let _i5 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i4 i3)
    let i6 ← pure (i4)
    let i7 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i6)
    pure (.ret i7)) : Zig.CM Tgt mem_Allocator_allocSentinel__anon_97678a214f72Locals mem_Allocator_allocSentinel__anon_97678a214f72Exit).run' { (default : mem_Allocator_allocSentinel__anon_97678a214f72Locals) with local4 := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_allocSentinel__anon_97678a214f72

structure Buf_u8_1_255_makeLocals where
  deriving Inhabited

inductive Buf_u8_1_255_makeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def Buf_u8_1_255_make [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_allocSentinel__anon_97678a214f72 p0 p1)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt Buf_u8_1_255_makeLocals Buf_u8_1_255_makeExit).run' (default : Buf_u8_1_255_makeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Buf_u8_1_255_make

structure mem_absorbSentinel__anon_e92a0aa65bdcLocals where
  local1 : Zig.Slice
  deriving Inhabited

inductive mem_absorbSentinel__anon_e92a0aa65bdcExit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_e92a0aa65bdc (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i6 ← pure (((← get).local1).len)
    let i7 ← Zig.add false i6 (1 : BitVec 64)
    let i8 ← pure (((← get).local1).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM mem_absorbSentinel__anon_e92a0aa65bdcLocals mem_absorbSentinel__anon_e92a0aa65bdcExit).run' (default : mem_absorbSentinel__anon_e92a0aa65bdcLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_e92a0aa65bdc

structure mem_Allocator_free__anon_ec26f105dbd9Locals where
  deriving Inhabited

inductive mem_Allocator_free__anon_ec26f105dbd9Exit where
  | ret
  | br4
  | br15

def mem_Allocator_free__anon_ec26f105dbd9 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_e92a0aa65bdc p1)
    let i3 ← pure (i2)
    match ← ((do
      let i5 ← pure i3.len
      let i6 ← pure (i5)
      let i7 ← pure (i6 == (0 : BitVec 64))
      if i7 then (do
        pure .ret)
      else (do
        pure .br4)) : Zig.CM Tgt mem_Allocator_free__anon_ec26f105dbd9Locals mem_Allocator_free__anon_ec26f105dbd9Exit) with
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
        let _i20 ← (Zig.callC (Zig.extCall (Ext.call2 i18 i19 i3 i13 i14)))
        pure .br15) : Zig.CM Tgt mem_Allocator_free__anon_ec26f105dbd9Locals mem_Allocator_free__anon_ec26f105dbd9Exit) with
      | .br15 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_ec26f105dbd9Locals mem_Allocator_free__anon_ec26f105dbd9Exit).run' (default : mem_Allocator_free__anon_ec26f105dbd9Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_ec26f105dbd9

structure Buf_u8_1_255_releaseLocals where
  deriving Inhabited

inductive Buf_u8_1_255_releaseExit where
  | ret

def Buf_u8_1_255_release [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← Zig.callC (mem_Allocator_free__anon_ec26f105dbd9 p0 p1)
    pure .ret) : Zig.CM Tgt Buf_u8_1_255_releaseLocals Buf_u8_1_255_releaseExit).run' (default : Buf_u8_1_255_releaseLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Buf_u8_1_255_release

structure Buf_u8_1_255_resizeLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_u8_1_255_resizeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br23
  | br36
  | br44

def Buf_u8_1_255_resize [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i14 ← Zig.add false p2 (1 : BitVec 64)
    let i15 ← Zig.callC (mem_Allocator_realloc__anon_af0c43114565 p0 i13 i14)
    match i15 with
    | .error _ => (do
      let i17 ← Zig.callRC (Zig.unwrapErr i15)
      let i18 ← pure (i17)
      let i19 ← pure ((.error i18) : Except Zig.ErrName (Zig.Slice))
      pure (.ret i19))
    | .ok v16 => (do
      let i21 ← pure v16.len
      let i22 ← pure (Zig.lt false p2 i21)
      match ← ((do
        if i22 then (do
          pure .br23)
        else (do
          throw (.site Buf_u8_1_255_resizeLocals 26 .outOfBounds))) : Zig.CM Tgt Buf_u8_1_255_resizeLocals Buf_u8_1_255_resizeExit) with
      | .br23 => (do
        let i28 ← Zig.callMC (Zig.checkIndex v16.len p2) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 1 p2))
        let _i29 ← Zig.store (α := BitVec 8) 1 i28 (255 : BitVec 8)
        let i30 ← pure v16.ptr
        let i31 ← pure i30
        let i32 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
        let i33 ← pure v16.len
        let i34 ← Zig.add false p2 (1 : BitVec 64)
        let i35 ← pure (Zig.le false i34 i33)
        match ← ((do
          if i35 then (do
            pure .br36)
          else (do
            throw (.site Buf_u8_1_255_resizeLocals 39 .outOfBounds))) : Zig.CM Tgt Buf_u8_1_255_resizeLocals Buf_u8_1_255_resizeExit) with
        | .br36 => (do
          let i41 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i32 1 >>= fun _ => pure (⟨i31, i32⟩ : Zig.Slice))
          let i42 ← Zig.callMC (Zig.checkSentinelIndex i41.len i32 >>= fun _ => Zig.load (BitVec 8) 1 (i41.ptr.elem 1 i32))
          let i43 ← pure ((255 : BitVec 8) == i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site Buf_u8_1_255_resizeLocals 47 .panic))) : Zig.CM Tgt Buf_u8_1_255_resizeLocals Buf_u8_1_255_resizeExit) with
          | .br44 => (do
            let i49 ← pure ((.ok i41) : Except Zig.ErrName (Zig.Slice))
            pure (.ret i49))
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_u8_1_255_resizeLocals Buf_u8_1_255_resizeExit).run' (default : Buf_u8_1_255_resizeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_u8_1_255_resize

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

def mem_Allocator_dupeSentinel__anon_294b7c9823bd [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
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

structure copyLocals where
  deriving Inhabited

inductive copyExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def copy [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_dupeSentinel__anon_294b7c9823bd p0 p1)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt copyLocals copyExit).run' (default : copyLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] copy

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch [Ext] : Tgt → Zig.ConcM Tgt Unit :=
  fun t => nomatch t

attribute [zig_run] dispatch

end Interfaces.Kinds