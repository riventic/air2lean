-- air2lean-profile: {"allocator_model":"translated","correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
-- air2lean-interfaces: {"ext":[{"field":"call0","type":"fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8"},{"field":"call1","type":"fn (*anyopaque, []u8, mem.Alignment, usize) void"}],"interfaces":[{"contract":"Zig.CAllocSpec","interface":"std.mem.Allocator","premise":"EXT-05","struct":"mem.Allocator.VTable"}]}
import ZigLean


namespace Publish.V0_17_1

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

structure atomic_Value___u32 where
  raw : Option (Zig.Ptr)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc atomic_Value___u32 :=
  Zig.Enc.record 8 8 (fun (v : atomic_Value___u32) => (v.raw)) (fun t => ({ raw := t } : atomic_Value___u32)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))))

structure Thread_SpawnConfig where
  stack_size : BitVec 64
  allocator : Option (mem_Allocator)
  deriving Repr, Inhabited, DecidableEq

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["ThreadQuotaExceeded", "SystemResources", "OutOfMemory", "LockedMemoryLimitExceeded", "Unexpected", "ConcurrencyUnavailable", "Canceled", "InputOutput", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "WouldBlock", "AccessDenied", "LockViolation", "EndOfStream", "DiskQuota", "FileTooBig", "NoSpaceLeft", "DeviceBusy", "PermissionDenied", "BrokenPipe", "NotOpenForWriting", "NoDevice", "FileBusy", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "Unseekable", "Unimplemented", "CorruptedData", "ReadFailed", "NotTerminalDevice", "NonResizable", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "Unsupported", "WriteFailed", "Overflow", "InvalidDebugInfo", "MissingDebugInfo", "UnsupportedDebugInfo", "StreamTooLong", "NoSymtab", "NoStrtab", "BadSymtab", "TruncatedElfFile", "InvalidCompressedSection", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfClass", "InvalidElfEndian", "MemoryMappingNotSupported", "CrcMismatch", "MappingAlreadyExists", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "InvalidCharacter", "UnsupportedAddrSize", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidOperand", "InvalidRegister", "UnsupportedRegister", "UnsupportedDwarfVersion", "UnsupportedAugmentation", "IncompatibleRegisterSize", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "WindowTooSmall", "Closed", "ParseFailed", "UnresolvedScope", "InvalidEnd", "Incomplete", "NonCanonical", "InvalidDnsPacket", "InvalidHostName", "SectionOversize", "SizeTooSmall", "InvalidSyscallParameters"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. The program reads arbitrary words: query `k` of a run answers `arbitrary[k]` (`Mem.arbitrary`). -/
def mem0 (σ : Zig.Placement) (arbitrary : Array (BitVec 64)) : Zig.Mem := { Zig.Mem.ofGlobals σ globals0 with arbitrary }

/-- The spawn targets of the program; fields are captured by value. -/
inductive Tgt where
  | producer (a : (mem_Allocator) × (Zig.Ptr))

/-- The child protocol obligation for the complete captured tuple. Pointer
identities are copied; a proof must explicitly justify ownership transfer or sharing. -/
abbrev Tgt.spawnInit {γ : Type} (P : Zig.Conc.Proto Tgt γ) (target : Tgt) (ghost : γ) : Prop :=
  P.init target ghost

/-- Each captured field in source order. A value is copied and carries no ownership;
a pointer or slice copies only its identity, so a spawn proof must hand over or share its
region (`Zig.FCapture.grant`). An `other` field's obligation cannot be discharged. -/
def Tgt.captures : Tgt → List Zig.Conc.Capture
  | .producer (_, capture1) => [.other, .ptr capture1]

/-- The environment's implementations of the open interfaces (`docs/interfaces.md`,
premise EXT-05): `call<i> f args` runs the environment's function at `f`, a pointer that is no
function of the program. -/
class Ext where
  /-- `fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8` -/
  call0 : Zig.Ptr → (Zig.Ptr) → (BitVec 64) → (mem_Alignment) → (BitVec 64) → Zig.ConcM Tgt (Option (Zig.Ptr))
  /-- `fn (*anyopaque, []u8, mem.Alignment, usize) void` -/
  call1 : Zig.Ptr → (Zig.Ptr) → (Zig.Slice) → (mem_Alignment) → (BitVec 64) → Zig.ConcM Tgt (Unit)

/-- The closed program's environment: no function besides the program's. -/
@[reducible] def Ext.closed : Ext where
  call0 _ _ _ _ _ := throw .illegal
  call1 _ _ _ _ _ := throw .illegal

structure atomic_Value___u32_initLocals where
  local1 : atomic_Value___u32
  deriving Inhabited

inductive atomic_Value___u32_initExit where
  | ret (v : atomic_Value___u32)

def atomic_Value___u32_init (p0 : Option (Zig.Ptr)) : Zig.MemM (atomic_Value___u32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local1 := { s.local1 with raw := p0 } })
    pure (.ret (← get).local1)) : Zig.MM atomic_Value___u32_initLocals atomic_Value___u32_initExit).run' (default : atomic_Value___u32_initLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] atomic_Value___u32_init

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

structure mem_Allocator_create__anon_8f6a81b88324Locals where
  local11 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_create__anon_8f6a81b88324Exit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br2 (v : Except Zig.ErrName (Zig.Ptr))

def mem_Allocator_create__anon_8f6a81b88324 [Ext] (p0 : mem_Allocator) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let s11 ← Zig.allocStack 16 8
  let e ← ((do
    let i1 ← Zig.callMC Zig.returnAddress
    match ← ((do
      let i3 ← Zig.callC (mem_Allocator_allocBytesAligned__anon_c9141768de1a p0 (4 : BitVec 64) i1)
      match i3 with
      | .error _ => (do
        let i5 ← Zig.callRC (Zig.unwrapErr i3)
        let i6 ← pure ((.error i5) : Except Zig.ErrName (Zig.Ptr))
        pure (.br2 i6))
      | .ok v4 => (do
        let i8 ← pure (v4)
        let i9 ← pure ((.ok i8) : Except Zig.ErrName (Zig.Ptr))
        pure (.br2 i9))) : Zig.CM Tgt mem_Allocator_create__anon_8f6a81b88324Locals mem_Allocator_create__anon_8f6a81b88324Exit) with
    | .br2 v2 => (do
      let i11 ← pure (← get).local11
      let _i12 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Ptr)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Ptr))); Zig.store (α := Except Zig.ErrName (Zig.Ptr)) 8 i11 v2)
      let i13 ← pure (i11)
      let i14 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Ptr)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Ptr))); Zig.load (Except Zig.ErrName (Zig.Ptr)) 8 i13)
      pure (.ret i14))
    | e => pure e) : Zig.CM Tgt mem_Allocator_create__anon_8f6a81b88324Locals mem_Allocator_create__anon_8f6a81b88324Exit).run' { (default : mem_Allocator_create__anon_8f6a81b88324Locals) with local11 := s11 }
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

def mem_Allocator_destroy__anon_7fa4accb9a56 [Ext] (p0 : mem_Allocator) (p1 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← pure (p1)
    let i3 ← pure i2
    let i4 ← pure (i3)
    let i5 ← pure (⟨i4, (4 : BitVec 64)⟩ : Zig.Slice)
    let i6 ← Zig.callRC (mem_Alignment_fromByteUnits (4 : BitVec 64))
    let i7 ← Zig.callMC Zig.returnAddress
    match ← ((do
      let i9 ← pure ((p0).vtable)
      let i10 ← Zig.callMC (Zig.ptrProject i9 (·.add 24))
      let i11 ← Zig.load (Zig.Ptr) 8 i10
      let i12 ← pure ((p0).ptr)
      let _i13 ← (Zig.callC (Zig.extCall (Ext.call1 i11 i12 i5 i6 i7)))
      pure .br8) : Zig.CM Tgt mem_Allocator_destroy__anon_7fa4accb9a56Locals mem_Allocator_destroy__anon_7fa4accb9a56Exit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt mem_Allocator_destroy__anon_7fa4accb9a56Locals mem_Allocator_destroy__anon_7fa4accb9a56Exit).run' (default : mem_Allocator_destroy__anon_7fa4accb9a56Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_destroy__anon_7fa4accb9a56

structure producerLocals where
  deriving Inhabited

inductive producerExit where
  | ret
  | br2 (v : Zig.Ptr)
  | br12

def producer [Ext] (p0 : mem_Allocator) (p1 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    match ← ((do
      let i3 ← Zig.callC (mem_Allocator_create__anon_8f6a81b88324 p0)
      let i4 ← pure (Zig.isNonErr i3)
      if i4 then (do
        let i6 ← Zig.callRC (Zig.unwrapPayload i3)
        pure (.br2 i6))
      else (do
        let _i8 ← Zig.callRC (Zig.unwrapErr i3)
        pure .ret)) : Zig.CM Tgt producerLocals producerExit) with
    | .br2 v2 => (do
      let _i10 ← Zig.store (α := BitVec 32) 4 v2 (42 : BitVec 32)
      let i11 ← pure (some v2)
      match ← ((do
        let i13 ← pure p1
        let _i14 ← Zig.atomicStorePtrC (α := Option (Zig.Ptr)) Zig.AtomicOrder.release 8 i13 i11
        pure .br12) : Zig.CM Tgt producerLocals producerExit) with
      | .br12 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt producerLocals producerExit).run' (default : producerLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] producer

structure publishReadLocals where
  slot : Zig.Ptr
  deriving Inhabited

inductive publishReadExit where
  | ret (v : BitVec 32)
  | br4 (v : Zig.ThreadId)
  | br15 (v : Option (Zig.Ptr))
  | br13 (v : BitVec 32)
  | br28 (v : Option (Zig.Ptr))
  | br26

def publishRead [Ext] (p0 : mem_Allocator) : Zig.ConcM Tgt (BitVec 32) := do
  let s1 ← Zig.allocStack 8 8
  let e ← ((do
    let i1 ← pure (← get).slot
    let i2 ← Zig.callMC (atomic_Value___u32_init none)
    let _i3 ← Zig.store (α := atomic_Value___u32) 8 i1 i2
    match ← ((do
      let i5 ← pure (p0, i1)
      let i6 ← Zig.spawnC (Tgt.producer i5)
      let i7 ← pure (Zig.isNonErr i6)
      if i7 then (do
        let i9 ← Zig.callRC (Zig.unwrapPayload i6)
        pure (.br4 i9))
      else (do
        let _i11 ← Zig.callRC (Zig.unwrapErr i6)
        pure (.ret (0 : BitVec 32)))) : Zig.CM Tgt publishReadLocals publishReadExit) with
    | .br4 v4 => (do
      match ← ((do
        let i14 ← pure (i1)
        match ← ((do
          let i16 ← pure i14
          let i17 ← Zig.atomicLoadPtrC (Option (Zig.Ptr)) Zig.AtomicOrder.acquire 8 i16
          pure (.br15 i17)) : Zig.CM Tgt publishReadLocals publishReadExit) with
        | .br15 v15 => (do
          let i19 ← Zig.callRC (Zig.optPtrIsSome v15)
          if i19 then (do
            let i21 ← Zig.optPayload v15
            let i22 ← Zig.load (BitVec 32) 4 i21
            pure (.br13 i22))
          else (do
            pure (.br13 (0 : BitVec 32))))
        | e => pure e) : Zig.CM Tgt publishReadLocals publishReadExit) with
      | .br13 v13 => (do
        let _i25 ← Zig.joinC v4
        match ← ((do
          let i27 ← pure (i1)
          match ← ((do
            let i29 ← pure i27
            let i30 ← Zig.atomicLoadPtrC (Option (Zig.Ptr)) Zig.AtomicOrder.relaxed 8 i29
            pure (.br28 i30)) : Zig.CM Tgt publishReadLocals publishReadExit) with
          | .br28 v28 => (do
            let i32 ← Zig.callRC (Zig.optPtrIsSome v28)
            if i32 then (do
              let i34 ← Zig.optPayload v28
              let _i35 ← Zig.callC (mem_Allocator_destroy__anon_7fa4accb9a56 p0 i34)
              pure .br26)
            else (do
              pure .br26))
          | e => pure e) : Zig.CM Tgt publishReadLocals publishReadExit) with
        | .br26 => (do
          pure (.ret v13))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt publishReadLocals publishReadExit).run' { (default : publishReadLocals) with slot := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] publishRead

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch [Ext] : Tgt → Zig.ConcM Tgt Unit
  | .producer a =>
    let (capture0, capture1) := a
    discard (producer capture0 capture1)

attribute [zig_run] dispatch

end Publish.V0_17_1