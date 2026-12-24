-- air2lean-profile: {"allocator_model":"translated","correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
-- air2lean-interfaces: {"ext":[{"field":"call0","type":"fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8"},{"field":"call1","type":"fn (*anyopaque, []u8, mem.Alignment, usize, usize) ?[*]u8"},{"field":"call2","type":"fn (*anyopaque, []u8, mem.Alignment, usize) void"}],"interfaces":[{"contract":"Zig.CAllocSpec","interface":"std.mem.Allocator","premise":"EXT-05","struct":"mem.Allocator.VTable"}]}
import ZigLean


namespace Interfaces.Scalars

structure P where
  a : BitVec 8
  b : BitVec 24
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed P 32 where
  toBits v := ((Zig.Packed.toBits v.a).setWidth 32 <<< 0) ||| ((Zig.Packed.toBits v.b).setWidth 32 <<< 8)
  ofBits b := { a := Zig.Packed.get b 0, b := Zig.Packed.get b 8 }

instance : Zig.Enc P where
  size := 4
  align := 4
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 32 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

structure N where
  bits : BitVec 16
  deriving Repr, Inhabited, DecidableEq

def N.a : N := ⟨(0 : BitVec 16)⟩
def N.b : N := ⟨(1 : BitVec 16)⟩

def N.toBits (e : N) : BitVec 16 := e.bits

def N.ofInt? (v : Int) : Option N :=
  if 0 ≤ v ∧ v ≤ 65535 then Option.some ⟨BitVec.ofInt 16 v⟩ else Option.none

def N.tags : Zig.TagTree N :=
  (.node (.node .nil 0 .a .nil) 1 .b .nil)

def N.isNamed (e : N) : Bool :=
  (Zig.TagTree.find? N.tags (Zig.val false e.bits)).isSome

instance : Zig.Packed N 16 where
  toBits := N.toBits
  ofBits b := ⟨b⟩

instance : Zig.Enc N where
  size := 2
  align := 2
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 16 ← Zig.Enc.decode bs
    pure ⟨b⟩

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
def errorTable : Array Zig.ErrName := #["OutOfMemory", "WriteFailed", "ConcurrencyUnavailable", "Canceled", "InputOutput", "SystemResources", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "WouldBlock", "AccessDenied", "LockViolation", "Unexpected", "EndOfStream", "DiskQuota", "FileTooBig", "NoSpaceLeft", "DeviceBusy", "PermissionDenied", "BrokenPipe", "NotOpenForWriting", "NoDevice", "FileBusy", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "Unseekable", "Unimplemented", "CorruptedData", "ReadFailed", "NotTerminalDevice", "NonResizable", "LockedMemoryLimitExceeded", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "Unsupported", "Overflow", "InvalidDebugInfo", "MissingDebugInfo", "UnsupportedDebugInfo", "StreamTooLong", "NoSymtab", "NoStrtab", "BadSymtab", "TruncatedElfFile", "InvalidCompressedSection", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfClass", "InvalidElfEndian", "MemoryMappingNotSupported", "CrcMismatch", "MappingAlreadyExists", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "InvalidCharacter", "UnsupportedAddrSize", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidOperand", "InvalidRegister", "UnsupportedRegister", "UnsupportedDwarfVersion", "UnsupportedAugmentation", "IncompatibleRegisterSize", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "WindowTooSmall", "Closed", "ParseFailed", "UnresolvedScope", "InvalidEnd", "Incomplete", "NonCanonical", "InvalidDnsPacket", "InvalidHostName", "SectionOversize", "ThreadQuotaExceeded", "SizeTooSmall", "BufferTooSmall", "InvalidSyscallParameters"]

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

structure mem_Allocator_allocWithOptionsRetAddr__anon_0556537cecb4Locals where
  deriving Inhabited

inductive mem_Allocator_allocWithOptionsRetAddr__anon_0556537cecb4Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br4 (v : Except Zig.ErrName (Zig.Slice))
  | br22
  | br35
  | br43

def mem_Allocator_allocWithOptionsRetAddr__anon_0556537cecb4 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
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
        pure (.br4 i14))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_0556537cecb4Locals mem_Allocator_allocWithOptionsRetAddr__anon_0556537cecb4Exit) with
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
            throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_0556537cecb4Locals 25 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_0556537cecb4Locals mem_Allocator_allocWithOptionsRetAddr__anon_0556537cecb4Exit) with
        | .br22 => (do
          let i27 ← Zig.callMC (Zig.checkIndex v16.len p1) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 4 p1))
          let _i28 ← Zig.store (α := P) 4 i27 (Zig.Packed.ofBits (4294967041 : BitVec 32) : P)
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
              throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_0556537cecb4Locals 38 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_0556537cecb4Locals mem_Allocator_allocWithOptionsRetAddr__anon_0556537cecb4Exit) with
          | .br35 => (do
            let i40 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i31 1 >>= fun _ => pure (⟨i30, i31⟩ : Zig.Slice))
            let i41 ← Zig.callMC (Zig.checkSentinelIndex i40.len i31 >>= fun _ => Zig.load (P) 4 (i40.ptr.elem 4 i31))
            let i42 ← pure ((Zig.Packed.ofBits (4294967041 : BitVec 32) : P) == i41)
            match ← ((do
              if i42 then (do
                pure .br43)
              else (do
                throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_0556537cecb4Locals 46 .panic))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_0556537cecb4Locals mem_Allocator_allocWithOptionsRetAddr__anon_0556537cecb4Exit) with
            | .br43 => (do
              let i48 ← pure ((.ok i40) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i48))
            | e => pure e)
          | e => pure e)
        | e => pure e))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_0556537cecb4Locals mem_Allocator_allocWithOptionsRetAddr__anon_0556537cecb4Exit).run' (default : mem_Allocator_allocWithOptionsRetAddr__anon_0556537cecb4Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithOptionsRetAddr__anon_0556537cecb4

structure mem_Allocator_allocSentinel__anon_0a71c1ad8f7dLocals where
  local4 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_allocSentinel__anon_0a71c1ad8f7dExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_allocSentinel__anon_0a71c1ad8f7d [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s4 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    let i3 ← Zig.callC (mem_Allocator_allocWithOptionsRetAddr__anon_0556537cecb4 p0 p1 i2)
    let i4 ← pure (← get).local4
    let _i5 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i4 i3)
    let i6 ← pure (i4)
    let i7 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i6)
    pure (.ret i7)) : Zig.CM Tgt mem_Allocator_allocSentinel__anon_0a71c1ad8f7dLocals mem_Allocator_allocSentinel__anon_0a71c1ad8f7dExit).run' { (default : mem_Allocator_allocSentinel__anon_0a71c1ad8f7dLocals) with local4 := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_allocSentinel__anon_0a71c1ad8f7d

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

structure mem_Allocator_allocWithOptionsRetAddr__anon_128183504383Locals where
  deriving Inhabited

inductive mem_Allocator_allocWithOptionsRetAddr__anon_128183504383Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br4 (v : Except Zig.ErrName (Zig.Slice))
  | br22
  | br35
  | br43

def mem_Allocator_allocWithOptionsRetAddr__anon_128183504383 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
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
        pure (.br4 i14))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_128183504383Locals mem_Allocator_allocWithOptionsRetAddr__anon_128183504383Exit) with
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
            throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_128183504383Locals 25 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_128183504383Locals mem_Allocator_allocWithOptionsRetAddr__anon_128183504383Exit) with
        | .br22 => (do
          let i27 ← Zig.callMC (Zig.checkIndex v16.len p1) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 2 p1))
          let _i28 ← Zig.store (α := N) 2 i27 (N.mk (BitVec.ofInt 16 (9)))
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
              throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_128183504383Locals 38 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_128183504383Locals mem_Allocator_allocWithOptionsRetAddr__anon_128183504383Exit) with
          | .br35 => (do
            let i40 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i31 1 >>= fun _ => pure (⟨i30, i31⟩ : Zig.Slice))
            let i41 ← Zig.callMC (Zig.checkSentinelIndex i40.len i31 >>= fun _ => Zig.load (N) 2 (i40.ptr.elem 2 i31))
            let i42 ← pure ((N.mk (BitVec.ofInt 16 (9))) == i41)
            match ← ((do
              if i42 then (do
                pure .br43)
              else (do
                throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_128183504383Locals 46 .panic))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_128183504383Locals mem_Allocator_allocWithOptionsRetAddr__anon_128183504383Exit) with
            | .br43 => (do
              let i48 ← pure ((.ok i40) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i48))
            | e => pure e)
          | e => pure e)
        | e => pure e))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_128183504383Locals mem_Allocator_allocWithOptionsRetAddr__anon_128183504383Exit).run' (default : mem_Allocator_allocWithOptionsRetAddr__anon_128183504383Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithOptionsRetAddr__anon_128183504383

structure mem_Allocator_allocSentinel__anon_d1011bf1dd94Locals where
  local4 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_allocSentinel__anon_d1011bf1dd94Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_allocSentinel__anon_d1011bf1dd94 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s4 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    let i3 ← Zig.callC (mem_Allocator_allocWithOptionsRetAddr__anon_128183504383 p0 p1 i2)
    let i4 ← pure (← get).local4
    let _i5 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i4 i3)
    let i6 ← pure (i4)
    let i7 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i6)
    pure (.ret i7)) : Zig.CM Tgt mem_Allocator_allocSentinel__anon_d1011bf1dd94Locals mem_Allocator_allocSentinel__anon_d1011bf1dd94Exit).run' { (default : mem_Allocator_allocSentinel__anon_d1011bf1dd94Locals) with local4 := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_allocSentinel__anon_d1011bf1dd94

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

structure mem_Allocator_allocWithOptionsRetAddr__anon_3fe5c05e3ed0Locals where
  deriving Inhabited

inductive mem_Allocator_allocWithOptionsRetAddr__anon_3fe5c05e3ed0Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br4 (v : Except Zig.ErrName (Zig.Slice))
  | br22
  | br35
  | br43

def mem_Allocator_allocWithOptionsRetAddr__anon_3fe5c05e3ed0 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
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
        pure (.br4 i14))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_3fe5c05e3ed0Locals mem_Allocator_allocWithOptionsRetAddr__anon_3fe5c05e3ed0Exit) with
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
            throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_3fe5c05e3ed0Locals 25 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_3fe5c05e3ed0Locals mem_Allocator_allocWithOptionsRetAddr__anon_3fe5c05e3ed0Exit) with
        | .br22 => (do
          let i27 ← Zig.callMC (Zig.checkIndex v16.len p1) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 16 p1))
          let _i28 ← Zig.store (α := Zig.F80) 16 i27 (Zig.Float.ofBits (302222231531620438900736 : BitVec 80) : Zig.F80)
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
              throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_3fe5c05e3ed0Locals 38 .outOfBounds))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_3fe5c05e3ed0Locals mem_Allocator_allocWithOptionsRetAddr__anon_3fe5c05e3ed0Exit) with
          | .br35 => (do
            let i40 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i31 1 >>= fun _ => pure (⟨i30, i31⟩ : Zig.Slice))
            let i41 ← Zig.callMC (Zig.checkSentinelIndex i40.len i31 >>= fun _ => Zig.load (Zig.F80) 16 (i40.ptr.elem 16 i31))
            let i42 ← pure (Zig.Float.eq (Zig.Float.ofBits (302222231531620438900736 : BitVec 80) : Zig.F80) i41)
            match ← ((do
              if i42 then (do
                pure .br43)
              else (do
                throw (.site mem_Allocator_allocWithOptionsRetAddr__anon_3fe5c05e3ed0Locals 46 .panic))) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_3fe5c05e3ed0Locals mem_Allocator_allocWithOptionsRetAddr__anon_3fe5c05e3ed0Exit) with
            | .br43 => (do
              let i48 ← pure ((.ok i40) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i48))
            | e => pure e)
          | e => pure e)
        | e => pure e))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithOptionsRetAddr__anon_3fe5c05e3ed0Locals mem_Allocator_allocWithOptionsRetAddr__anon_3fe5c05e3ed0Exit).run' (default : mem_Allocator_allocWithOptionsRetAddr__anon_3fe5c05e3ed0Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithOptionsRetAddr__anon_3fe5c05e3ed0

structure mem_Allocator_allocSentinel__anon_e2a3c7ae4b73Locals where
  local4 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_allocSentinel__anon_e2a3c7ae4b73Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_allocSentinel__anon_e2a3c7ae4b73 [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let s4 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callMC Zig.returnAddress
    let i3 ← Zig.callC (mem_Allocator_allocWithOptionsRetAddr__anon_3fe5c05e3ed0 p0 p1 i2)
    let i4 ← pure (← get).local4
    let _i5 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i4 i3)
    let i6 ← pure (i4)
    let i7 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i6)
    pure (.ret i7)) : Zig.CM Tgt mem_Allocator_allocSentinel__anon_e2a3c7ae4b73Locals mem_Allocator_allocSentinel__anon_e2a3c7ae4b73Exit).run' { (default : mem_Allocator_allocSentinel__anon_e2a3c7ae4b73Locals) with local4 := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_allocSentinel__anon_e2a3c7ae4b73

structure mem_absorbSentinel__anon_de399bbd3dafLocals where
  local1 : Zig.Slice
  deriving Inhabited

inductive mem_absorbSentinel__anon_de399bbd3dafExit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_de399bbd3daf (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i6 ← pure (((← get).local1).len)
    let i7 ← Zig.add false i6 (1 : BitVec 64)
    let i8 ← pure (((← get).local1).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM mem_absorbSentinel__anon_de399bbd3dafLocals mem_absorbSentinel__anon_de399bbd3dafExit).run' (default : mem_absorbSentinel__anon_de399bbd3dafLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_de399bbd3daf

structure mem_Allocator_free__anon_115a14639a04Locals where
  deriving Inhabited

inductive mem_Allocator_free__anon_115a14639a04Exit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_115a14639a04 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_de399bbd3daf p1)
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
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_115a14639a04Locals mem_Allocator_free__anon_115a14639a04Exit) with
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
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_115a14639a04Locals mem_Allocator_free__anon_115a14639a04Exit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_115a14639a04Locals mem_Allocator_free__anon_115a14639a04Exit).run' (default : mem_Allocator_free__anon_115a14639a04Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_115a14639a04

structure mem_absorbSentinel__anon_4bbbca2e1a55Locals where
  deriving Inhabited

inductive mem_absorbSentinel__anon_4bbbca2e1a55Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_4bbbca2e1a55 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    pure (.ret p0)) : Zig.MM mem_absorbSentinel__anon_4bbbca2e1a55Locals mem_absorbSentinel__anon_4bbbca2e1a55Exit).run' (default : mem_absorbSentinel__anon_4bbbca2e1a55Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_4bbbca2e1a55

structure mem_Allocator_free__anon_28d2432bbbc6Locals where
  deriving Inhabited

inductive mem_Allocator_free__anon_28d2432bbbc6Exit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_28d2432bbbc6 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_4bbbca2e1a55 p1)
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
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_28d2432bbbc6Locals mem_Allocator_free__anon_28d2432bbbc6Exit) with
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
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_28d2432bbbc6Locals mem_Allocator_free__anon_28d2432bbbc6Exit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_28d2432bbbc6Locals mem_Allocator_free__anon_28d2432bbbc6Exit).run' (default : mem_Allocator_free__anon_28d2432bbbc6Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_28d2432bbbc6

structure mem_absorbSentinel__anon_17ac3ef2280aLocals where
  deriving Inhabited

inductive mem_absorbSentinel__anon_17ac3ef2280aExit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_17ac3ef2280a (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    pure (.ret p0)) : Zig.MM mem_absorbSentinel__anon_17ac3ef2280aLocals mem_absorbSentinel__anon_17ac3ef2280aExit).run' (default : mem_absorbSentinel__anon_17ac3ef2280aLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_17ac3ef2280a

structure mem_Allocator_free__anon_48a64dfad6e0Locals where
  deriving Inhabited

inductive mem_Allocator_free__anon_48a64dfad6e0Exit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_48a64dfad6e0 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_17ac3ef2280a p1)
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
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_48a64dfad6e0Locals mem_Allocator_free__anon_48a64dfad6e0Exit) with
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
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_48a64dfad6e0Locals mem_Allocator_free__anon_48a64dfad6e0Exit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_48a64dfad6e0Locals mem_Allocator_free__anon_48a64dfad6e0Exit).run' (default : mem_Allocator_free__anon_48a64dfad6e0Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_48a64dfad6e0

structure mem_absorbSentinel__anon_d73c3abb2731Locals where
  local1 : Zig.Slice
  deriving Inhabited

inductive mem_absorbSentinel__anon_d73c3abb2731Exit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_d73c3abb2731 (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i6 ← pure (((← get).local1).len)
    let i7 ← Zig.add false i6 (1 : BitVec 64)
    let i8 ← pure (((← get).local1).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM mem_absorbSentinel__anon_d73c3abb2731Locals mem_absorbSentinel__anon_d73c3abb2731Exit).run' (default : mem_absorbSentinel__anon_d73c3abb2731Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_d73c3abb2731

structure mem_Allocator_free__anon_5d506e3ea517Locals where
  deriving Inhabited

inductive mem_Allocator_free__anon_5d506e3ea517Exit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_5d506e3ea517 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_d73c3abb2731 p1)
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
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_5d506e3ea517Locals mem_Allocator_free__anon_5d506e3ea517Exit) with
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
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_5d506e3ea517Locals mem_Allocator_free__anon_5d506e3ea517Exit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_5d506e3ea517Locals mem_Allocator_free__anon_5d506e3ea517Exit).run' (default : mem_Allocator_free__anon_5d506e3ea517Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_5d506e3ea517

structure mem_absorbSentinel__anon_93c6c92580abLocals where
  local1 : Zig.Slice
  deriving Inhabited

inductive mem_absorbSentinel__anon_93c6c92580abExit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_93c6c92580ab (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i6 ← pure (((← get).local1).len)
    let i7 ← Zig.add false i6 (1 : BitVec 64)
    let i8 ← pure (((← get).local1).ptr)
    let i9 ← pure i8
    let i10 ← Zig.sub false i7 (0 : BitVec 64) (safe := false)
    let i11 ← pure (⟨i9, i10⟩ : Zig.Slice)
    pure (.ret i11)) : Zig.MM mem_absorbSentinel__anon_93c6c92580abLocals mem_absorbSentinel__anon_93c6c92580abExit).run' (default : mem_absorbSentinel__anon_93c6c92580abLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_93c6c92580ab

structure mem_Allocator_free__anon_7197da50887fLocals where
  deriving Inhabited

inductive mem_Allocator_free__anon_7197da50887fExit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_7197da50887f [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_93c6c92580ab p1)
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
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_7197da50887fLocals mem_Allocator_free__anon_7197da50887fExit) with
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
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_7197da50887fLocals mem_Allocator_free__anon_7197da50887fExit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_7197da50887fLocals mem_Allocator_free__anon_7197da50887fExit).run' (default : mem_Allocator_free__anon_7197da50887fLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_7197da50887f

structure mem_absorbSentinel__anon_a047469092dbLocals where
  deriving Inhabited

inductive mem_absorbSentinel__anon_a047469092dbExit where
  | ret (v : Zig.Slice)

def mem_absorbSentinel__anon_a047469092db (p0 : Zig.Slice) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    pure (.ret p0)) : Zig.MM mem_absorbSentinel__anon_a047469092dbLocals mem_absorbSentinel__anon_a047469092dbExit).run' (default : mem_absorbSentinel__anon_a047469092dbLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_a047469092db

structure mem_Allocator_free__anon_da32a549ae7dLocals where
  deriving Inhabited

inductive mem_Allocator_free__anon_da32a549ae7dExit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_da32a549ae7d [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_a047469092db p1)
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
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_da32a549ae7dLocals mem_Allocator_free__anon_da32a549ae7dExit) with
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
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_da32a549ae7dLocals mem_Allocator_free__anon_da32a549ae7dExit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_da32a549ae7dLocals mem_Allocator_free__anon_da32a549ae7dExit).run' (default : mem_Allocator_free__anon_da32a549ae7dLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_da32a549ae7d

structure mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals where
  local21 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Exit where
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

def mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) (p3 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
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
            pure (.br9 i19))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Exit) with
        | .br9 v9 => (do
          let i21 ← pure (← get).local21
          let _i22 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i21 v9)
          let i23 ← pure (i21)
          let i24 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i23)
          pure (.ret i24))
        | e => pure e)
      else (do
        pure .br4)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Exit) with
    | .br4 => (do
      match ← ((do
        let i28 ← pure (p2)
        let i29 ← pure (i28 == (0 : BitVec 64))
        if i29 then (do
          let _i31 ← Zig.callC (mem_Allocator_free__anon_da32a549ae7d p0 p1)
          pure (.ret (.ok (⟨(⟨none, 18446744073709551612⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice) : Except Zig.ErrName (Zig.Slice))))
        else (do
          pure .br27)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Exit) with
      | .br27 => (do
        let i34 ← Zig.callMC (mem_absorbSentinel__anon_a047469092db p1)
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
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice))))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Exit) with
        | .br40 v40 => (do
          match ← ((do
            let i49 ← Zig.callRC (mem_Alignment_fromByteUnits (4 : BitVec 64))
            match ← ((do
              let i51 ← pure ((p0).vtable)
              let i52 ← Zig.callMC (Zig.ptrProject i51 (·.add 16))
              let i53 ← Zig.load (Zig.Ptr) 8 i52
              let i54 ← pure ((p0).ptr)
              let i55 ← (Zig.callC (Zig.extCall (Ext.call1 i53 i54 i39 i49 v40 p3)))
              pure (.br50 i55)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Exit) with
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
                    throw (.site mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals 73 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Exit) with
                | .br70 => (do
                  let i75 ← Zig.rem false i64 (4 : BitVec 64)
                  let i76 ← pure (i75 == (0 : BitVec 64))
                  match ← ((do
                    if i76 then (do
                      pure .br77)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals 80 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Exit) with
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
            | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Exit) with
          | .br48 => (do
            match ← ((do
              let i89 ← Zig.callRC (mem_Alignment_fromByteUnits (4 : BitVec 64))
              match ← ((do
                let i91 ← pure ((p0).vtable)
                let i92 ← pure i91
                let i93 ← Zig.load (Zig.Ptr) 8 i92
                let i94 ← pure ((p0).ptr)
                let i95 ← (Zig.callC (Zig.extCall (Ext.call0 i93 i94 v40 i89 p3)))
                pure (.br90 i95)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Exit) with
              | .br90 v90 => (do
                let i97 ← Zig.callRC (Zig.optPtrIsSome v90)
                if i97 then (do
                  let i99 ← Zig.optPayload v90
                  pure (.br88 i99))
                else (do
                  pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice)))))
              | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Exit) with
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
                  throw (.site mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals 119 .outOfBounds))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Exit) with
              | .br116 => (do
                let i121 ← Zig.callMC (Zig.checkSliceEnd i39.len (0 : BitVec 64) i113 0 >>= fun _ => pure (⟨i111, i113⟩ : Zig.Slice))
                let i122 ← pure i109.len
                let i123 ← pure i121.len
                let i124 ← pure (i122 == i123)
                match ← ((do
                  if i124 then (do
                    pure .br125)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals 128 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Exit) with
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
                      throw (.site mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals 140 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Exit) with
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
                      pure .br146) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Exit) with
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
                          throw (.site mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals 166 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Exit) with
                      | .br163 => (do
                        let i168 ← Zig.rem false i157 (4 : BitVec 64)
                        let i169 ← pure (i168 == (0 : BitVec 64))
                        match ← ((do
                          if i169 then (do
                            pure .br170)
                          else (do
                            throw (.site mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals 173 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Exit) with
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
    | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Exit).run' { (default : mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9Locals) with local21 := s21 }
  Zig.free s21
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9

structure mem_Allocator_reallocAdvanced__anon_450c54463002Locals where
  local21 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_reallocAdvanced__anon_450c54463002Exit where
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

def mem_Allocator_reallocAdvanced__anon_450c54463002 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) (p3 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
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
            pure (.br9 i19))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_450c54463002Locals mem_Allocator_reallocAdvanced__anon_450c54463002Exit) with
        | .br9 v9 => (do
          let i21 ← pure (← get).local21
          let _i22 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i21 v9)
          let i23 ← pure (i21)
          let i24 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i23)
          pure (.ret i24))
        | e => pure e)
      else (do
        pure .br4)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_450c54463002Locals mem_Allocator_reallocAdvanced__anon_450c54463002Exit) with
    | .br4 => (do
      match ← ((do
        let i28 ← pure (p2)
        let i29 ← pure (i28 == (0 : BitVec 64))
        if i29 then (do
          let _i31 ← Zig.callC (mem_Allocator_free__anon_28d2432bbbc6 p0 p1)
          pure (.ret (.ok (⟨(⟨none, 18446744073709551600⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice) : Except Zig.ErrName (Zig.Slice))))
        else (do
          pure .br27)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_450c54463002Locals mem_Allocator_reallocAdvanced__anon_450c54463002Exit) with
      | .br27 => (do
        let i34 ← Zig.callMC (mem_absorbSentinel__anon_4bbbca2e1a55 p1)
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
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice))))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_450c54463002Locals mem_Allocator_reallocAdvanced__anon_450c54463002Exit) with
        | .br40 v40 => (do
          match ← ((do
            let i49 ← Zig.callRC (mem_Alignment_fromByteUnits (16 : BitVec 64))
            match ← ((do
              let i51 ← pure ((p0).vtable)
              let i52 ← Zig.callMC (Zig.ptrProject i51 (·.add 16))
              let i53 ← Zig.load (Zig.Ptr) 8 i52
              let i54 ← pure ((p0).ptr)
              let i55 ← (Zig.callC (Zig.extCall (Ext.call1 i53 i54 i39 i49 v40 p3)))
              pure (.br50 i55)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_450c54463002Locals mem_Allocator_reallocAdvanced__anon_450c54463002Exit) with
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
                    throw (.site mem_Allocator_reallocAdvanced__anon_450c54463002Locals 73 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_450c54463002Locals mem_Allocator_reallocAdvanced__anon_450c54463002Exit) with
                | .br70 => (do
                  let i75 ← Zig.rem false i64 (16 : BitVec 64)
                  let i76 ← pure (i75 == (0 : BitVec 64))
                  match ← ((do
                    if i76 then (do
                      pure .br77)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_450c54463002Locals 80 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_450c54463002Locals mem_Allocator_reallocAdvanced__anon_450c54463002Exit) with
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
            | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_450c54463002Locals mem_Allocator_reallocAdvanced__anon_450c54463002Exit) with
          | .br48 => (do
            match ← ((do
              let i89 ← Zig.callRC (mem_Alignment_fromByteUnits (16 : BitVec 64))
              match ← ((do
                let i91 ← pure ((p0).vtable)
                let i92 ← pure i91
                let i93 ← Zig.load (Zig.Ptr) 8 i92
                let i94 ← pure ((p0).ptr)
                let i95 ← (Zig.callC (Zig.extCall (Ext.call0 i93 i94 v40 i89 p3)))
                pure (.br90 i95)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_450c54463002Locals mem_Allocator_reallocAdvanced__anon_450c54463002Exit) with
              | .br90 v90 => (do
                let i97 ← Zig.callRC (Zig.optPtrIsSome v90)
                if i97 then (do
                  let i99 ← Zig.optPayload v90
                  pure (.br88 i99))
                else (do
                  pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice)))))
              | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_450c54463002Locals mem_Allocator_reallocAdvanced__anon_450c54463002Exit) with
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
                  throw (.site mem_Allocator_reallocAdvanced__anon_450c54463002Locals 119 .outOfBounds))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_450c54463002Locals mem_Allocator_reallocAdvanced__anon_450c54463002Exit) with
              | .br116 => (do
                let i121 ← Zig.callMC (Zig.checkSliceEnd i39.len (0 : BitVec 64) i113 0 >>= fun _ => pure (⟨i111, i113⟩ : Zig.Slice))
                let i122 ← pure i109.len
                let i123 ← pure i121.len
                let i124 ← pure (i122 == i123)
                match ← ((do
                  if i124 then (do
                    pure .br125)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_450c54463002Locals 128 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_450c54463002Locals mem_Allocator_reallocAdvanced__anon_450c54463002Exit) with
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
                      throw (.site mem_Allocator_reallocAdvanced__anon_450c54463002Locals 140 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_450c54463002Locals mem_Allocator_reallocAdvanced__anon_450c54463002Exit) with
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
                      pure .br146) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_450c54463002Locals mem_Allocator_reallocAdvanced__anon_450c54463002Exit) with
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
                          throw (.site mem_Allocator_reallocAdvanced__anon_450c54463002Locals 166 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_450c54463002Locals mem_Allocator_reallocAdvanced__anon_450c54463002Exit) with
                      | .br163 => (do
                        let i168 ← Zig.rem false i157 (16 : BitVec 64)
                        let i169 ← pure (i168 == (0 : BitVec 64))
                        match ← ((do
                          if i169 then (do
                            pure .br170)
                          else (do
                            throw (.site mem_Allocator_reallocAdvanced__anon_450c54463002Locals 173 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_450c54463002Locals mem_Allocator_reallocAdvanced__anon_450c54463002Exit) with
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
    | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_450c54463002Locals mem_Allocator_reallocAdvanced__anon_450c54463002Exit).run' { (default : mem_Allocator_reallocAdvanced__anon_450c54463002Locals) with local21 := s21 }
  Zig.free s21
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_reallocAdvanced__anon_450c54463002

structure mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals where
  local21 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_reallocAdvanced__anon_ea5d41924525Exit where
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

def mem_Allocator_reallocAdvanced__anon_ea5d41924525 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) (p3 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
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
            pure (.br9 i19))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals mem_Allocator_reallocAdvanced__anon_ea5d41924525Exit) with
        | .br9 v9 => (do
          let i21 ← pure (← get).local21
          let _i22 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i21 v9)
          let i23 ← pure (i21)
          let i24 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i23)
          pure (.ret i24))
        | e => pure e)
      else (do
        pure .br4)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals mem_Allocator_reallocAdvanced__anon_ea5d41924525Exit) with
    | .br4 => (do
      match ← ((do
        let i28 ← pure (p2)
        let i29 ← pure (i28 == (0 : BitVec 64))
        if i29 then (do
          let _i31 ← Zig.callC (mem_Allocator_free__anon_48a64dfad6e0 p0 p1)
          pure (.ret (.ok (⟨(⟨none, 18446744073709551614⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice) : Except Zig.ErrName (Zig.Slice))))
        else (do
          pure .br27)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals mem_Allocator_reallocAdvanced__anon_ea5d41924525Exit) with
      | .br27 => (do
        let i34 ← Zig.callMC (mem_absorbSentinel__anon_17ac3ef2280a p1)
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
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice))))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals mem_Allocator_reallocAdvanced__anon_ea5d41924525Exit) with
        | .br40 v40 => (do
          match ← ((do
            let i49 ← Zig.callRC (mem_Alignment_fromByteUnits (2 : BitVec 64))
            match ← ((do
              let i51 ← pure ((p0).vtable)
              let i52 ← Zig.callMC (Zig.ptrProject i51 (·.add 16))
              let i53 ← Zig.load (Zig.Ptr) 8 i52
              let i54 ← pure ((p0).ptr)
              let i55 ← (Zig.callC (Zig.extCall (Ext.call1 i53 i54 i39 i49 v40 p3)))
              pure (.br50 i55)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals mem_Allocator_reallocAdvanced__anon_ea5d41924525Exit) with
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
                    throw (.site mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals 73 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals mem_Allocator_reallocAdvanced__anon_ea5d41924525Exit) with
                | .br70 => (do
                  let i75 ← Zig.rem false i64 (2 : BitVec 64)
                  let i76 ← pure (i75 == (0 : BitVec 64))
                  match ← ((do
                    if i76 then (do
                      pure .br77)
                    else (do
                      throw (.site mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals 80 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals mem_Allocator_reallocAdvanced__anon_ea5d41924525Exit) with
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
            | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals mem_Allocator_reallocAdvanced__anon_ea5d41924525Exit) with
          | .br48 => (do
            match ← ((do
              let i89 ← Zig.callRC (mem_Alignment_fromByteUnits (2 : BitVec 64))
              match ← ((do
                let i91 ← pure ((p0).vtable)
                let i92 ← pure i91
                let i93 ← Zig.load (Zig.Ptr) 8 i92
                let i94 ← pure ((p0).ptr)
                let i95 ← (Zig.callC (Zig.extCall (Ext.call0 i93 i94 v40 i89 p3)))
                pure (.br90 i95)) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals mem_Allocator_reallocAdvanced__anon_ea5d41924525Exit) with
              | .br90 v90 => (do
                let i97 ← Zig.callRC (Zig.optPtrIsSome v90)
                if i97 then (do
                  let i99 ← Zig.optPayload v90
                  pure (.br88 i99))
                else (do
                  pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Slice)))))
              | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals mem_Allocator_reallocAdvanced__anon_ea5d41924525Exit) with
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
                  throw (.site mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals 119 .outOfBounds))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals mem_Allocator_reallocAdvanced__anon_ea5d41924525Exit) with
              | .br116 => (do
                let i121 ← Zig.callMC (Zig.checkSliceEnd i39.len (0 : BitVec 64) i113 0 >>= fun _ => pure (⟨i111, i113⟩ : Zig.Slice))
                let i122 ← pure i109.len
                let i123 ← pure i121.len
                let i124 ← pure (i122 == i123)
                match ← ((do
                  if i124 then (do
                    pure .br125)
                  else (do
                    throw (.site mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals 128 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals mem_Allocator_reallocAdvanced__anon_ea5d41924525Exit) with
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
                      throw (.site mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals 140 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals mem_Allocator_reallocAdvanced__anon_ea5d41924525Exit) with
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
                      pure .br146) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals mem_Allocator_reallocAdvanced__anon_ea5d41924525Exit) with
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
                          throw (.site mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals 166 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals mem_Allocator_reallocAdvanced__anon_ea5d41924525Exit) with
                      | .br163 => (do
                        let i168 ← Zig.rem false i157 (2 : BitVec 64)
                        let i169 ← pure (i168 == (0 : BitVec 64))
                        match ← ((do
                          if i169 then (do
                            pure .br170)
                          else (do
                            throw (.site mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals 173 .panic))) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals mem_Allocator_reallocAdvanced__anon_ea5d41924525Exit) with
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
    | e => pure e) : Zig.CM Tgt mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals mem_Allocator_reallocAdvanced__anon_ea5d41924525Exit).run' { (default : mem_Allocator_reallocAdvanced__anon_ea5d41924525Locals) with local21 := s21 }
  Zig.free s21
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_reallocAdvanced__anon_ea5d41924525

structure mem_Allocator_realloc__anon_38beeadc48b3Locals where
  deriving Inhabited

inductive mem_Allocator_realloc__anon_38beeadc48b3Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_realloc__anon_38beeadc48b3 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.callMC Zig.returnAddress
    let i4 ← Zig.callC (mem_Allocator_reallocAdvanced__anon_1d6fa413c2f9 p0 p1 p2 i3)
    pure (.ret i4)) : Zig.CM Tgt mem_Allocator_realloc__anon_38beeadc48b3Locals mem_Allocator_realloc__anon_38beeadc48b3Exit).run' (default : mem_Allocator_realloc__anon_38beeadc48b3Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_realloc__anon_38beeadc48b3

structure mem_Allocator_realloc__anon_49eb03f5a3c3Locals where
  deriving Inhabited

inductive mem_Allocator_realloc__anon_49eb03f5a3c3Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_realloc__anon_49eb03f5a3c3 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.callMC Zig.returnAddress
    let i4 ← Zig.callC (mem_Allocator_reallocAdvanced__anon_450c54463002 p0 p1 p2 i3)
    pure (.ret i4)) : Zig.CM Tgt mem_Allocator_realloc__anon_49eb03f5a3c3Locals mem_Allocator_realloc__anon_49eb03f5a3c3Exit).run' (default : mem_Allocator_realloc__anon_49eb03f5a3c3Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_realloc__anon_49eb03f5a3c3

structure mem_Allocator_realloc__anon_4c9ead001301Locals where
  deriving Inhabited

inductive mem_Allocator_realloc__anon_4c9ead001301Exit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def mem_Allocator_realloc__anon_4c9ead001301 [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.callMC Zig.returnAddress
    let i4 ← Zig.callC (mem_Allocator_reallocAdvanced__anon_ea5d41924525 p0 p1 p2 i3)
    pure (.ret i4)) : Zig.CM Tgt mem_Allocator_realloc__anon_4c9ead001301Locals mem_Allocator_realloc__anon_4c9ead001301Exit).run' (default : mem_Allocator_realloc__anon_4c9ead001301Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_realloc__anon_4c9ead001301

structure Buf_scalars_Ext80_appendLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_scalars_Ext80_appendExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br27
  | br39
  | br55
  | br63

def Buf_scalars_Ext80_append [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : Zig.F80) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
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
    let i17 ← Zig.callC (mem_Allocator_realloc__anon_49eb03f5a3c3 p0 i13 i16)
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
          throw (.site Buf_scalars_Ext80_appendLocals 30 .outOfBounds))) : Zig.CM Tgt Buf_scalars_Ext80_appendLocals Buf_scalars_Ext80_appendExit) with
      | .br27 => (do
        let i32 ← Zig.callMC (Zig.checkIndex v18.len i24) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 16 i24))
        let _i33 ← Zig.store (α := Zig.F80) 16 i32 p2
        let i35 ← pure (((← get).local3).len)
        let i36 ← Zig.add false i35 (1 : BitVec 64)
        let i37 ← pure v18.len
        let i38 ← pure (Zig.lt false i36 i37)
        match ← ((do
          if i38 then (do
            pure .br39)
          else (do
            throw (.site Buf_scalars_Ext80_appendLocals 42 .outOfBounds))) : Zig.CM Tgt Buf_scalars_Ext80_appendLocals Buf_scalars_Ext80_appendExit) with
        | .br39 => (do
          let i44 ← Zig.callMC (Zig.checkIndex v18.len i36) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 16 i36))
          let _i45 ← Zig.store (α := Zig.F80) 16 i44 (Zig.Float.ofBits (302222231531620438900736 : BitVec 80) : Zig.F80)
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
              throw (.site Buf_scalars_Ext80_appendLocals 58 .outOfBounds))) : Zig.CM Tgt Buf_scalars_Ext80_appendLocals Buf_scalars_Ext80_appendExit) with
          | .br55 => (do
            let i60 ← Zig.callMC (Zig.checkSliceEnd v18.len (0 : BitVec 64) i51 1 >>= fun _ => pure (⟨i50, i51⟩ : Zig.Slice))
            let i61 ← Zig.callMC (Zig.checkSentinelIndex i60.len i51 >>= fun _ => Zig.load (Zig.F80) 16 (i60.ptr.elem 16 i51))
            let i62 ← pure (Zig.Float.eq (Zig.Float.ofBits (302222231531620438900736 : BitVec 80) : Zig.F80) i61)
            match ← ((do
              if i62 then (do
                pure .br63)
              else (do
                throw (.site Buf_scalars_Ext80_appendLocals 66 .panic))) : Zig.CM Tgt Buf_scalars_Ext80_appendLocals Buf_scalars_Ext80_appendExit) with
            | .br63 => (do
              let i68 ← pure ((.ok i60) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i68))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_scalars_Ext80_appendLocals Buf_scalars_Ext80_appendExit).run' (default : Buf_scalars_Ext80_appendLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_scalars_Ext80_append

structure Buf_scalars_Ext80_makeLocals where
  deriving Inhabited

inductive Buf_scalars_Ext80_makeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def Buf_scalars_Ext80_make [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_allocSentinel__anon_e2a3c7ae4b73 p0 p1)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt Buf_scalars_Ext80_makeLocals Buf_scalars_Ext80_makeExit).run' (default : Buf_scalars_Ext80_makeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Buf_scalars_Ext80_make

structure Buf_scalars_Ext80_releaseLocals where
  deriving Inhabited

inductive Buf_scalars_Ext80_releaseExit where
  | ret

def Buf_scalars_Ext80_release [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← Zig.callC (mem_Allocator_free__anon_7197da50887f p0 p1)
    pure .ret) : Zig.CM Tgt Buf_scalars_Ext80_releaseLocals Buf_scalars_Ext80_releaseExit).run' (default : Buf_scalars_Ext80_releaseLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Buf_scalars_Ext80_release

structure Buf_scalars_Ext80_resizeLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_scalars_Ext80_resizeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br23
  | br36
  | br44

def Buf_scalars_Ext80_resize [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i14 ← Zig.add false p2 (1 : BitVec 64)
    let i15 ← Zig.callC (mem_Allocator_realloc__anon_49eb03f5a3c3 p0 i13 i14)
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
          throw (.site Buf_scalars_Ext80_resizeLocals 26 .outOfBounds))) : Zig.CM Tgt Buf_scalars_Ext80_resizeLocals Buf_scalars_Ext80_resizeExit) with
      | .br23 => (do
        let i28 ← Zig.callMC (Zig.checkIndex v16.len p2) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 16 p2))
        let _i29 ← Zig.store (α := Zig.F80) 16 i28 (Zig.Float.ofBits (302222231531620438900736 : BitVec 80) : Zig.F80)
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
            throw (.site Buf_scalars_Ext80_resizeLocals 39 .outOfBounds))) : Zig.CM Tgt Buf_scalars_Ext80_resizeLocals Buf_scalars_Ext80_resizeExit) with
        | .br36 => (do
          let i41 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i32 1 >>= fun _ => pure (⟨i31, i32⟩ : Zig.Slice))
          let i42 ← Zig.callMC (Zig.checkSentinelIndex i41.len i32 >>= fun _ => Zig.load (Zig.F80) 16 (i41.ptr.elem 16 i32))
          let i43 ← pure (Zig.Float.eq (Zig.Float.ofBits (302222231531620438900736 : BitVec 80) : Zig.F80) i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site Buf_scalars_Ext80_resizeLocals 47 .panic))) : Zig.CM Tgt Buf_scalars_Ext80_resizeLocals Buf_scalars_Ext80_resizeExit) with
          | .br44 => (do
            let i49 ← pure ((.ok i41) : Except Zig.ErrName (Zig.Slice))
            pure (.ret i49))
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_scalars_Ext80_resizeLocals Buf_scalars_Ext80_resizeExit).run' (default : Buf_scalars_Ext80_resizeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_scalars_Ext80_resize

structure Buf_scalars_Open_appendLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_scalars_Open_appendExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br27
  | br39
  | br55
  | br63

def Buf_scalars_Open_append [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : N) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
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
    let i17 ← Zig.callC (mem_Allocator_realloc__anon_4c9ead001301 p0 i13 i16)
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
          throw (.site Buf_scalars_Open_appendLocals 30 .outOfBounds))) : Zig.CM Tgt Buf_scalars_Open_appendLocals Buf_scalars_Open_appendExit) with
      | .br27 => (do
        let i32 ← Zig.callMC (Zig.checkIndex v18.len i24) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 2 i24))
        let _i33 ← Zig.store (α := N) 2 i32 p2
        let i35 ← pure (((← get).local3).len)
        let i36 ← Zig.add false i35 (1 : BitVec 64)
        let i37 ← pure v18.len
        let i38 ← pure (Zig.lt false i36 i37)
        match ← ((do
          if i38 then (do
            pure .br39)
          else (do
            throw (.site Buf_scalars_Open_appendLocals 42 .outOfBounds))) : Zig.CM Tgt Buf_scalars_Open_appendLocals Buf_scalars_Open_appendExit) with
        | .br39 => (do
          let i44 ← Zig.callMC (Zig.checkIndex v18.len i36) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 2 i36))
          let _i45 ← Zig.store (α := N) 2 i44 (N.mk (BitVec.ofInt 16 (9)))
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
              throw (.site Buf_scalars_Open_appendLocals 58 .outOfBounds))) : Zig.CM Tgt Buf_scalars_Open_appendLocals Buf_scalars_Open_appendExit) with
          | .br55 => (do
            let i60 ← Zig.callMC (Zig.checkSliceEnd v18.len (0 : BitVec 64) i51 1 >>= fun _ => pure (⟨i50, i51⟩ : Zig.Slice))
            let i61 ← Zig.callMC (Zig.checkSentinelIndex i60.len i51 >>= fun _ => Zig.load (N) 2 (i60.ptr.elem 2 i51))
            let i62 ← pure ((N.mk (BitVec.ofInt 16 (9))) == i61)
            match ← ((do
              if i62 then (do
                pure .br63)
              else (do
                throw (.site Buf_scalars_Open_appendLocals 66 .panic))) : Zig.CM Tgt Buf_scalars_Open_appendLocals Buf_scalars_Open_appendExit) with
            | .br63 => (do
              let i68 ← pure ((.ok i60) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i68))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_scalars_Open_appendLocals Buf_scalars_Open_appendExit).run' (default : Buf_scalars_Open_appendLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_scalars_Open_append

structure Buf_scalars_Open_makeLocals where
  deriving Inhabited

inductive Buf_scalars_Open_makeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def Buf_scalars_Open_make [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_allocSentinel__anon_d1011bf1dd94 p0 p1)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt Buf_scalars_Open_makeLocals Buf_scalars_Open_makeExit).run' (default : Buf_scalars_Open_makeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Buf_scalars_Open_make

structure Buf_scalars_Open_releaseLocals where
  deriving Inhabited

inductive Buf_scalars_Open_releaseExit where
  | ret

def Buf_scalars_Open_release [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← Zig.callC (mem_Allocator_free__anon_115a14639a04 p0 p1)
    pure .ret) : Zig.CM Tgt Buf_scalars_Open_releaseLocals Buf_scalars_Open_releaseExit).run' (default : Buf_scalars_Open_releaseLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Buf_scalars_Open_release

structure Buf_scalars_Open_resizeLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_scalars_Open_resizeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br23
  | br36
  | br44

def Buf_scalars_Open_resize [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i14 ← Zig.add false p2 (1 : BitVec 64)
    let i15 ← Zig.callC (mem_Allocator_realloc__anon_4c9ead001301 p0 i13 i14)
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
          throw (.site Buf_scalars_Open_resizeLocals 26 .outOfBounds))) : Zig.CM Tgt Buf_scalars_Open_resizeLocals Buf_scalars_Open_resizeExit) with
      | .br23 => (do
        let i28 ← Zig.callMC (Zig.checkIndex v16.len p2) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 2 p2))
        let _i29 ← Zig.store (α := N) 2 i28 (N.mk (BitVec.ofInt 16 (9)))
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
            throw (.site Buf_scalars_Open_resizeLocals 39 .outOfBounds))) : Zig.CM Tgt Buf_scalars_Open_resizeLocals Buf_scalars_Open_resizeExit) with
        | .br36 => (do
          let i41 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i32 1 >>= fun _ => pure (⟨i31, i32⟩ : Zig.Slice))
          let i42 ← Zig.callMC (Zig.checkSentinelIndex i41.len i32 >>= fun _ => Zig.load (N) 2 (i41.ptr.elem 2 i32))
          let i43 ← pure ((N.mk (BitVec.ofInt 16 (9))) == i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site Buf_scalars_Open_resizeLocals 47 .panic))) : Zig.CM Tgt Buf_scalars_Open_resizeLocals Buf_scalars_Open_resizeExit) with
          | .br44 => (do
            let i49 ← pure ((.ok i41) : Except Zig.ErrName (Zig.Slice))
            pure (.ret i49))
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_scalars_Open_resizeLocals Buf_scalars_Open_resizeExit).run' (default : Buf_scalars_Open_resizeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_scalars_Open_resize

structure Buf_scalars_Pack_appendLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_scalars_Pack_appendExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br27
  | br39
  | br55
  | br63

def Buf_scalars_Pack_append [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : P) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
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
    let i17 ← Zig.callC (mem_Allocator_realloc__anon_38beeadc48b3 p0 i13 i16)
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
          throw (.site Buf_scalars_Pack_appendLocals 30 .outOfBounds))) : Zig.CM Tgt Buf_scalars_Pack_appendLocals Buf_scalars_Pack_appendExit) with
      | .br27 => (do
        let i32 ← Zig.callMC (Zig.checkIndex v18.len i24) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 4 i24))
        let _i33 ← Zig.store (α := P) 4 i32 p2
        let i35 ← pure (((← get).local3).len)
        let i36 ← Zig.add false i35 (1 : BitVec 64)
        let i37 ← pure v18.len
        let i38 ← pure (Zig.lt false i36 i37)
        match ← ((do
          if i38 then (do
            pure .br39)
          else (do
            throw (.site Buf_scalars_Pack_appendLocals 42 .outOfBounds))) : Zig.CM Tgt Buf_scalars_Pack_appendLocals Buf_scalars_Pack_appendExit) with
        | .br39 => (do
          let i44 ← Zig.callMC (Zig.checkIndex v18.len i36) >>= fun _ => Zig.callMC (Zig.ptrProject v18.ptr (·.elem 4 i36))
          let _i45 ← Zig.store (α := P) 4 i44 (Zig.Packed.ofBits (4294967041 : BitVec 32) : P)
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
              throw (.site Buf_scalars_Pack_appendLocals 58 .outOfBounds))) : Zig.CM Tgt Buf_scalars_Pack_appendLocals Buf_scalars_Pack_appendExit) with
          | .br55 => (do
            let i60 ← Zig.callMC (Zig.checkSliceEnd v18.len (0 : BitVec 64) i51 1 >>= fun _ => pure (⟨i50, i51⟩ : Zig.Slice))
            let i61 ← Zig.callMC (Zig.checkSentinelIndex i60.len i51 >>= fun _ => Zig.load (P) 4 (i60.ptr.elem 4 i51))
            let i62 ← pure ((Zig.Packed.ofBits (4294967041 : BitVec 32) : P) == i61)
            match ← ((do
              if i62 then (do
                pure .br63)
              else (do
                throw (.site Buf_scalars_Pack_appendLocals 66 .panic))) : Zig.CM Tgt Buf_scalars_Pack_appendLocals Buf_scalars_Pack_appendExit) with
            | .br63 => (do
              let i68 ← pure ((.ok i60) : Except Zig.ErrName (Zig.Slice))
              pure (.ret i68))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_scalars_Pack_appendLocals Buf_scalars_Pack_appendExit).run' (default : Buf_scalars_Pack_appendLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_scalars_Pack_append

structure Buf_scalars_Pack_makeLocals where
  deriving Inhabited

inductive Buf_scalars_Pack_makeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def Buf_scalars_Pack_make [Ext] (p0 : mem_Allocator) (p1 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_allocSentinel__anon_0a71c1ad8f7d p0 p1)
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.CM Tgt Buf_scalars_Pack_makeLocals Buf_scalars_Pack_makeExit).run' (default : Buf_scalars_Pack_makeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Buf_scalars_Pack_make

structure Buf_scalars_Pack_releaseLocals where
  deriving Inhabited

inductive Buf_scalars_Pack_releaseExit where
  | ret

def Buf_scalars_Pack_release [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← Zig.callC (mem_Allocator_free__anon_5d506e3ea517 p0 p1)
    pure .ret) : Zig.CM Tgt Buf_scalars_Pack_releaseLocals Buf_scalars_Pack_releaseExit).run' (default : Buf_scalars_Pack_releaseLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] Buf_scalars_Pack_release

structure Buf_scalars_Pack_resizeLocals where
  local3 : Zig.Slice
  deriving Inhabited

inductive Buf_scalars_Pack_resizeExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br23
  | br36
  | br44

def Buf_scalars_Pack_resize [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := p1 })
    let i8 ← pure (((← get).local3).len)
    let i9 ← Zig.add false i8 (1 : BitVec 64)
    let i10 ← pure (((← get).local3).ptr)
    let i11 ← pure i10
    let i12 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
    let i13 ← pure (⟨i11, i12⟩ : Zig.Slice)
    let i14 ← Zig.add false p2 (1 : BitVec 64)
    let i15 ← Zig.callC (mem_Allocator_realloc__anon_38beeadc48b3 p0 i13 i14)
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
          throw (.site Buf_scalars_Pack_resizeLocals 26 .outOfBounds))) : Zig.CM Tgt Buf_scalars_Pack_resizeLocals Buf_scalars_Pack_resizeExit) with
      | .br23 => (do
        let i28 ← Zig.callMC (Zig.checkIndex v16.len p2) >>= fun _ => Zig.callMC (Zig.ptrProject v16.ptr (·.elem 4 p2))
        let _i29 ← Zig.store (α := P) 4 i28 (Zig.Packed.ofBits (4294967041 : BitVec 32) : P)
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
            throw (.site Buf_scalars_Pack_resizeLocals 39 .outOfBounds))) : Zig.CM Tgt Buf_scalars_Pack_resizeLocals Buf_scalars_Pack_resizeExit) with
        | .br36 => (do
          let i41 ← Zig.callMC (Zig.checkSliceEnd v16.len (0 : BitVec 64) i32 1 >>= fun _ => pure (⟨i31, i32⟩ : Zig.Slice))
          let i42 ← Zig.callMC (Zig.checkSentinelIndex i41.len i32 >>= fun _ => Zig.load (P) 4 (i41.ptr.elem 4 i32))
          let i43 ← pure ((Zig.Packed.ofBits (4294967041 : BitVec 32) : P) == i42)
          match ← ((do
            if i43 then (do
              pure .br44)
            else (do
              throw (.site Buf_scalars_Pack_resizeLocals 47 .panic))) : Zig.CM Tgt Buf_scalars_Pack_resizeLocals Buf_scalars_Pack_resizeExit) with
          | .br44 => (do
            let i49 ← pure ((.ok i41) : Except Zig.ErrName (Zig.Slice))
            pure (.ret i49))
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt Buf_scalars_Pack_resizeLocals Buf_scalars_Pack_resizeExit).run' (default : Buf_scalars_Pack_resizeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Buf_scalars_Pack_resize

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch [Ext] : Tgt → Zig.ConcM Tgt Unit :=
  fun t => nomatch t

attribute [zig_run] dispatch

end Interfaces.Scalars