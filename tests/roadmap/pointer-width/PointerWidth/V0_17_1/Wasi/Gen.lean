-- air2lean-profile: {"allocator_model":"translated","correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"lime1","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["bulk_memory_opt","call_indirect_overlong","extended_const","multivalue","mutable_globals","nontrapping_fptoint","sign_ext"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":32,"schema":12,"target_triple":"wasm32-wasi.0.1...0.3-musl","zig_version":"0.17.1"}}
-- air2lean-interfaces: {"ext":[{"field":"call0","type":"fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8"},{"field":"call1","type":"fn (*anyopaque, []u8, mem.Alignment, usize) void"}],"interfaces":[{"contract":"Zig.CAllocSpec","interface":"std.mem.Allocator","premise":"EXT-05","struct":"mem.Allocator.VTable"}]}
import ZigLean


namespace PointerWidth.V0_17_1.Wasi

open scoped Zig.Wasm32

structure View where
  first : Zig.Ptr
  rest : Zig.Slice32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc View :=
  Zig.Enc.record 12 4 (fun (v : View) => (v.first, v.rest)) (fun t => ({ first := t.1, rest := t.2 } : View)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (Zig.Slice32))))

structure mem_Allocator_VTable where
  alloc : Zig.Ptr
  resize : Zig.Ptr
  remap : Zig.Ptr
  free : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc mem_Allocator_VTable :=
  Zig.Enc.record 16 4 (fun (v : mem_Allocator_VTable) => (v.alloc, v.resize, v.remap, v.free)) (fun t => ({ alloc := t.1, resize := t.2.1, remap := t.2.2.1, free := t.2.2.2 } : mem_Allocator_VTable)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 4 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.last 12 (inferInstance : Zig.Enc (Zig.Ptr))))))

structure mem_Allocator where
  ptr : Zig.Ptr
  vtable : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc mem_Allocator :=
  Zig.Enc.record 8 4 (fun (v : mem_Allocator) => (v.ptr, v.vtable)) (fun t => ({ ptr := t.1, vtable := t.2 } : mem_Allocator)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (Zig.Ptr))))

structure mem_Alignment where
  bits : BitVec 5
  deriving Repr, Inhabited, DecidableEq

def mem_Alignment.«1» : mem_Alignment := ⟨(0 : BitVec 5)⟩
def mem_Alignment.«2» : mem_Alignment := ⟨(1 : BitVec 5)⟩
def mem_Alignment.«4» : mem_Alignment := ⟨(2 : BitVec 5)⟩
def mem_Alignment.«8» : mem_Alignment := ⟨(3 : BitVec 5)⟩
def mem_Alignment.«16» : mem_Alignment := ⟨(4 : BitVec 5)⟩
def mem_Alignment.«32» : mem_Alignment := ⟨(5 : BitVec 5)⟩
def mem_Alignment.«64» : mem_Alignment := ⟨(6 : BitVec 5)⟩

def mem_Alignment.toBits (e : mem_Alignment) : BitVec 5 := e.bits

def mem_Alignment.ofInt? (v : Int) : Option mem_Alignment :=
  if 0 ≤ v ∧ v ≤ 31 then Option.some ⟨BitVec.ofInt 5 v⟩ else Option.none

def mem_Alignment.tags : Zig.TagTree mem_Alignment :=
  (.node (.node (.node .nil 0 .«1» .nil) 1 .«2» (.node .nil 2 .«4» .nil)) 3 .«8» (.node (.node .nil 4 .«16» .nil) 5 .«32» (.node .nil 6 .«64» .nil)))

def mem_Alignment.isNamed (e : mem_Alignment) : Bool :=
  (Zig.TagTree.find? mem_Alignment.tags (Zig.val false e.bits)).isSome

instance : Zig.Packed mem_Alignment 5 where
  toBits := mem_Alignment.toBits
  ofBits b := ⟨b⟩

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["ConcurrencyUnavailable", "Canceled", "InputOutput", "SystemResources", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "WouldBlock", "AccessDenied", "LockViolation", "Unexpected", "EndOfStream", "DiskQuota", "FileTooBig", "NoSpaceLeft", "DeviceBusy", "PermissionDenied", "BrokenPipe", "NotOpenForWriting", "NoDevice", "FileBusy", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "Unseekable", "Unimplemented", "CorruptedData", "ReadFailed", "NotTerminalDevice", "NonResizable", "LockedMemoryLimitExceeded", "OutOfMemory", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "Unsupported", "WriteFailed", "UnsupportedTarget", "Closed", "Overflow", "SectionOversize", "MappingAlreadyExists"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. The program reads arbitrary words: query `k` of a run answers `arbitrary[k]` (`Mem.arbitrary`). -/
def mem0 (σ : Zig.Placement) (arbitrary : Array (BitVec 64)) : Zig.Mem := { Zig.Mem.ofGlobals σ globals0 with arbitrary }

/-- The spawn targets of the program. -/
inductive Tgt where

/-- The environment's implementations of the open interfaces (`docs/interfaces.md`,
premise EXT-05): `call<i> f args` runs the environment's function at `f`, a pointer that is no
function of the program. -/
class Ext where
  /-- `fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8` -/
  call0 : Zig.Ptr → (Zig.Ptr) → (BitVec 32) → (mem_Alignment) → (BitVec 32) → Zig.ConcM Tgt (Option (Zig.Ptr))
  /-- `fn (*anyopaque, []u8, mem.Alignment, usize) void` -/
  call1 : Zig.Ptr → (Zig.Ptr) → (Zig.Slice32) → (mem_Alignment) → (BitVec 32) → Zig.ConcM Tgt (Unit)

/-- The closed program's environment: no function besides the program's. -/
@[reducible] def Ext.closed : Ext where
  call0 _ _ _ _ _ := throw .illegal
  call1 _ _ _ _ _ := throw .illegal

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

def math_isPowerOfTwo__anon_38853e1fe316 (p0 : BitVec 32) : Zig.Result (Bool) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← pure (Zig.gt false i1 (0 : BitVec 32))
    let _i3 ← Zig.call (debug_assert i2)
    let i4 ← Zig.sub false p0 (1 : BitVec 32)
    let i5 ← pure (p0 &&& i4)
    let i6 ← pure (i5)
    let i7 ← pure (i6 == (0 : BitVec 32))
    pure (.ret i7)) : Zig.M math_isPowerOfTwo__anon_38853e1fe316Locals math_isPowerOfTwo__anon_38853e1fe316Exit).run' (default : math_isPowerOfTwo__anon_38853e1fe316Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_isPowerOfTwo__anon_38853e1fe316

structure math_mul__anon_44faaf286c79Locals where
  deriving Inhabited

inductive math_mul__anon_44faaf286c79Exit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br3

def math_mul__anon_44faaf286c79 (p0 : BitVec 32) (p1 : BitVec 32) : Zig.Result (Except Zig.ErrName (BitVec 32)) := do
  let e ← ((do
    let i2 ← pure (Zig.mulWithOverflow false p0 p1)
    match ← ((do
      let i4 ← pure ((i2).2)
      let i5 ← pure (i4 != (0 : BitVec 1))
      if i5 then (do
        pure (.ret (.error "Overflow" : Except Zig.ErrName (BitVec 32))))
      else (do
        pure .br3)) : Zig.M math_mul__anon_44faaf286c79Locals math_mul__anon_44faaf286c79Exit) with
    | .br3 => (do
      let i9 ← pure ((i2).1)
      let i10 ← pure ((.ok i9) : Except Zig.ErrName (BitVec 32))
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

def mem_Alignment_fromByteUnits (p0 : BitVec 32) : Zig.Result (mem_Alignment) := do
  let e ← ((do
    let i1 ← Zig.call (math_isPowerOfTwo__anon_38853e1fe316 p0)
    let _i2 ← Zig.call (debug_assert i1)
    let i3 ← pure (Zig.ctz 6 p0)
    let i4 ← Zig.intCast false false 5 i3
    let i5 ← Zig.enumOf (mem_Alignment.ofInt? (Zig.val false i4))
    pure (.ret i5)) : Zig.M mem_Alignment_fromByteUnitsLocals mem_Alignment_fromByteUnitsExit).run' (default : mem_Alignment_fromByteUnitsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Alignment_fromByteUnits

structure mem_Allocator_allocBytesAligned__anon_a2e1a5d586e3Locals where
  deriving Inhabited

inductive mem_Allocator_allocBytesAligned__anon_a2e1a5d586e3Exit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3
  | br10 (v : Option (Zig.Ptr))
  | br9 (v : Zig.Ptr)
  | br30

def mem_Allocator_allocBytesAligned__anon_a2e1a5d586e3 [Ext] (p0 : mem_Allocator) (p1 : BitVec 32) (p2 : BitVec 32) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p1)
      let i5 ← pure (i4 == (0 : BitVec 32))
      if i5 then (do
        pure (.ret (.ok (⟨none, 4294967292⟩ : Zig.Ptr) : Except Zig.ErrName (Zig.Ptr))))
      else (do
        pure .br3)) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_a2e1a5d586e3Locals mem_Allocator_allocBytesAligned__anon_a2e1a5d586e3Exit) with
    | .br3 => (do
      match ← ((do
        match ← ((do
          let i11 ← pure ((p0).vtable)
          let i12 ← pure i11
          let i13 ← Zig.load (Zig.Ptr) 4 i12
          let i14 ← pure ((p0).ptr)
          let i15 ← (Zig.callC (Zig.extCall (Ext.call0 i13 i14 p1 mem_Alignment.«4» p2)))
          pure (.br10 i15)) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_a2e1a5d586e3Locals mem_Allocator_allocBytesAligned__anon_a2e1a5d586e3Exit) with
        | .br10 v10 => (do
          let i17 ← Zig.callRC (Zig.optPtrIsSome v10)
          if i17 then (do
            let i19 ← Zig.optPayload v10
            pure (.br9 i19))
          else (do
            pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Ptr)))))
        | e => pure e) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_a2e1a5d586e3Locals mem_Allocator_allocBytesAligned__anon_a2e1a5d586e3Exit) with
      | .br9 v9 => (do
        let i22 ← pure v9
        let i23 ← Zig.sub false p1 (0 : BitVec 32) (safe := false)
        let i24 ← pure (⟨i22, i23⟩ : Zig.Slice32)
        let _i25 ← pure i24.len
        let _i26 ← Zig.callMC (Zig.memsetOf (α := BitVec 8) 1 i24.ptr i24.len none)
        let i27 ← Zig.callMC (Zig.ptrAddrOf .w32 v9)
        let i28 ← pure (i27 &&& (3 : BitVec 32))
        let i29 ← pure (i28 == (0 : BitVec 32))
        match ← ((do
          if i29 then (do
            pure .br30)
          else (do
            throw (.site mem_Allocator_allocBytesAligned__anon_a2e1a5d586e3Locals 33 .panic))) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_a2e1a5d586e3Locals mem_Allocator_allocBytesAligned__anon_a2e1a5d586e3Exit) with
        | .br30 => (do
          let i35 ← Zig.callMC (Zig.checkAlign 4 v9 >>= fun _ => pure v9)
          let i36 ← pure ((.ok i35) : Except Zig.ErrName (Zig.Ptr))
          pure (.ret i36))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocBytesAligned__anon_a2e1a5d586e3Locals mem_Allocator_allocBytesAligned__anon_a2e1a5d586e3Exit).run' (default : mem_Allocator_allocBytesAligned__anon_a2e1a5d586e3Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocBytesAligned__anon_a2e1a5d586e3

structure mem_Allocator_allocWithSizeAndAlignment__anon_a808c5039cf3Locals where
  deriving Inhabited

inductive mem_Allocator_allocWithSizeAndAlignment__anon_a808c5039cf3Exit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br3 (v : BitVec 32)

def mem_Allocator_allocWithSizeAndAlignment__anon_a808c5039cf3 [Ext] (p0 : mem_Allocator) (p1 : BitVec 32) (p2 : BitVec 32) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      let i4 ← Zig.callRC (math_mul__anon_44faaf286c79 (4 : BitVec 32) p1)
      let i5 ← pure (Zig.isNonErr i4)
      if i5 then (do
        let i7 ← Zig.callRC (Zig.unwrapPayload i4)
        pure (.br3 i7))
      else (do
        let _i9 ← Zig.callRC (Zig.unwrapErr i4)
        pure (.ret (.error "OutOfMemory" : Except Zig.ErrName (Zig.Ptr))))) : Zig.CM Tgt mem_Allocator_allocWithSizeAndAlignment__anon_a808c5039cf3Locals mem_Allocator_allocWithSizeAndAlignment__anon_a808c5039cf3Exit) with
    | .br3 v3 => (do
      let i11 ← Zig.callC (mem_Allocator_allocBytesAligned__anon_a2e1a5d586e3 p0 v3 p2)
      pure (.ret i11))
    | e => pure e) : Zig.CM Tgt mem_Allocator_allocWithSizeAndAlignment__anon_a808c5039cf3Locals mem_Allocator_allocWithSizeAndAlignment__anon_a808c5039cf3Exit).run' (default : mem_Allocator_allocWithSizeAndAlignment__anon_a808c5039cf3Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_allocWithSizeAndAlignment__anon_a808c5039cf3

structure mem_Allocator_alloc__anon_9d65d080a5efLocals where
  local15 : Zig.Ptr
  deriving Inhabited

inductive mem_Allocator_alloc__anon_9d65d080a5efExit where
  | ret (v : Except Zig.ErrName (Zig.Slice32))
  | br3 (v : Except Zig.ErrName (Zig.Slice32))

def mem_Allocator_alloc__anon_9d65d080a5ef [Ext] (p0 : mem_Allocator) (p1 : BitVec 32) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice32)) := do
  let s15 ← Zig.allocStack 12 4
  let e ← ((do
    let i2 ← Zig.callMC (Zig.returnAddressOf .w32)
    match ← ((do
      let i4 ← Zig.callC (mem_Allocator_allocWithSizeAndAlignment__anon_a808c5039cf3 p0 p1 i2)
      match i4 with
      | .error _ => (do
        let i6 ← Zig.callRC (Zig.unwrapErr i4)
        let i7 ← pure ((.error i6) : Except Zig.ErrName (Zig.Slice32))
        pure (.br3 i7))
      | .ok v5 => (do
        let i9 ← pure (v5)
        let i10 ← pure i9
        let i11 ← Zig.sub false p1 (0 : BitVec 32) (safe := false)
        let i12 ← pure (⟨i10, i11⟩ : Zig.Slice32)
        let i13 ← pure ((.ok i12) : Except Zig.ErrName (Zig.Slice32))
        pure (.br3 i13))) : Zig.CM Tgt mem_Allocator_alloc__anon_9d65d080a5efLocals mem_Allocator_alloc__anon_9d65d080a5efExit) with
    | .br3 v3 => (do
      let i15 ← pure (← get).local15
      let _i16 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice32)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice32))); Zig.store (α := Except Zig.ErrName (Zig.Slice32)) 4 i15 v3)
      let i17 ← pure (i15)
      let i18 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice32)) := Zig.errorUnionEnc (⟨#["OutOfMemory"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice32))); Zig.load (Except Zig.ErrName (Zig.Slice32)) 4 i17)
      pure (.ret i18))
    | e => pure e) : Zig.CM Tgt mem_Allocator_alloc__anon_9d65d080a5efLocals mem_Allocator_alloc__anon_9d65d080a5efExit).run' { (default : mem_Allocator_alloc__anon_9d65d080a5efLocals) with local15 := s15 }
  Zig.free s15
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_alloc__anon_9d65d080a5ef

structure mem_absorbSentinel__anon_6f5b4b6f7cb0Locals where
  deriving Inhabited

inductive mem_absorbSentinel__anon_6f5b4b6f7cb0Exit where
  | ret (v : Zig.Slice32)

def mem_absorbSentinel__anon_6f5b4b6f7cb0 (p0 : Zig.Slice32) : Zig.MemM (Zig.Slice32) := do
  let e ← ((do
    pure (.ret p0)) : Zig.MM mem_absorbSentinel__anon_6f5b4b6f7cb0Locals mem_absorbSentinel__anon_6f5b4b6f7cb0Exit).run' (default : mem_absorbSentinel__anon_6f5b4b6f7cb0Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_absorbSentinel__anon_6f5b4b6f7cb0

structure mem_Allocator_free__anon_10fd68fdc68dLocals where
  deriving Inhabited

inductive mem_Allocator_free__anon_10fd68fdc68dExit where
  | ret
  | br8
  | br19

def mem_Allocator_free__anon_10fd68fdc68d [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i2 ← Zig.callMC (mem_absorbSentinel__anon_6f5b4b6f7cb0 p1)
    let i3 ← pure i2.ptr
    let i4 ← pure i2.len
    let i5 ← Zig.mul false i4 (4 : BitVec 32) (safe := false)
    let i6 ← pure (i3)
    let i7 ← pure (⟨i6, i5⟩ : Zig.Slice32)
    match ← ((do
      let i9 ← pure i7.len
      let i10 ← pure (i9)
      let i11 ← pure (i10 == (0 : BitVec 32))
      if i11 then (do
        pure .ret)
      else (do
        pure .br8)) : Zig.CM Tgt mem_Allocator_free__anon_10fd68fdc68dLocals mem_Allocator_free__anon_10fd68fdc68dExit) with
    | .br8 => (do
      let _i15 ← pure i7.len
      let _i16 ← Zig.callMC (Zig.memsetOf (α := BitVec 8) 1 i7.ptr i7.len none)
      let i17 ← Zig.callRC (mem_Alignment_fromByteUnits (4 : BitVec 32))
      let i18 ← Zig.callMC (Zig.returnAddressOf .w32)
      match ← ((do
        let i20 ← pure ((p0).vtable)
        let i21 ← Zig.callMC (Zig.ptrProject i20 (·.add 12))
        let i22 ← Zig.load (Zig.Ptr) 4 i21
        let i23 ← pure ((p0).ptr)
        let _i24 ← (Zig.callC (Zig.extCall (Ext.call1 i22 i23 i7 i17 i18)))
        pure .br19) : Zig.CM Tgt mem_Allocator_free__anon_10fd68fdc68dLocals mem_Allocator_free__anon_10fd68fdc68dExit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_10fd68fdc68dLocals mem_Allocator_free__anon_10fd68fdc68dExit).run' (default : mem_Allocator_free__anon_10fd68fdc68dLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_10fd68fdc68d

structure atLocals where
  deriving Inhabited

inductive atExit where
  | ret (v : BitVec 32)
  | br4

def «at» (p0 : Array (BitVec 32)) (p1 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i2 ← pure (Zig.lenOf 32 p0)
    let i3 ← pure (Zig.lt false p1 i2)
    match ← ((do
      if i3 then (do
        pure .br4)
      else (do
        throw (.site atLocals 7 .outOfBounds))) : Zig.M atLocals atExit) with
    | .br4 => (do
      let i9 ← Zig.call (Zig.indexOf p0 p1)
      pure (.ret i9))
    | e => pure e) : Zig.M atLocals atExit).run' (default : atLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] «at»

structure byteCountLocals where
  deriving Inhabited

inductive byteCountExit where
  | ret (v : Option (BitVec 32))
  | br2

def byteCount (p0 : BitVec 32) : Zig.Result (Option (BitVec 32)) := do
  let e ← ((do
    let i1 ← pure (Zig.mulWithOverflow false p0 (4 : BitVec 32))
    match ← ((do
      let i3 ← pure ((i1).2)
      let i4 ← pure (i3 != (0 : BitVec 1))
      if i4 then (do
        pure (.ret none))
      else (do
        pure .br2)) : Zig.M byteCountLocals byteCountExit) with
    | .br2 => (do
      let i8 ← pure ((i1).1)
      let i9 ← pure (some i8)
      pure (.ret i9))
    | e => pure e) : Zig.M byteCountLocals byteCountExit).run' (default : byteCountLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] byteCount

structure copy4Locals where
  deriving Inhabited

inductive copy4Exit where
  | ret
  | br5
  | br19

def copy4 (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← pure (⟨p0, (4 : BitVec 32)⟩ : Zig.Slice32)
    let i3 ← pure i2.len
    let i4 ← pure (i3 == (4 : BitVec 32))
    match ← ((do
      if i4 then (do
        pure .br5)
      else (do
        throw (.site copy4Locals 8 .panic))) : Zig.MM copy4Locals copy4Exit) with
    | .br5 => (do
      let i10 ← pure i2.ptr
      let i11 ← pure (i10)
      let i12 ← pure (i11)
      let i13 ← pure (p1)
      let i14 ← Zig.callM (Zig.ptrProject i13 (·.elemOf 1 (4 : BitVec 32)))
      let i15 ← Zig.callM (Zig.ptrProject i12 (·.elemOf 1 (4 : BitVec 32)))
      let i16 ← Zig.callM (Zig.ptrLe i14 i12)
      let i17 ← Zig.callM (Zig.ptrLe i15 p1)
      let i18 ← pure (i16 || i17)
      match ← ((do
        if i18 then (do
          pure .br19)
        else (do
          throw (.site copy4Locals 22 .panic))) : Zig.MM copy4Locals copy4Exit) with
      | .br19 => (do
        let _i24 ← Zig.callM (Zig.memcpyOf 1 1 1 i11 p1 (4 : BitVec 32) (4 : BitVec 32))
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.MM copy4Locals copy4Exit).run' (default : copy4Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] copy4

structure offsetOfLocals where
  local2 : Zig.Slice32
  deriving Inhabited

inductive offsetOfExit where
  | ret (v : BitVec 32)
  | br8

def offsetOf (p0 : Zig.Slice32) (p1 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local2 := p0 })
    let i5 ← pure ((← get).local2)
    let i6 ← pure i5.len
    let i7 ← pure (Zig.lt false p1 i6)
    match ← ((do
      if i7 then (do
        pure .br8)
      else (do
        throw (.site offsetOfLocals 11 .outOfBounds))) : Zig.MM offsetOfLocals offsetOfExit) with
    | .br8 => (do
      let i13 ← Zig.callM (Zig.checkIndex i5.len p1) >>= fun _ => Zig.callM (Zig.ptrProject i5.ptr (·.elemOf 4 p1))
      let i14 ← Zig.callM (Zig.ptrAddrOf .w32 i13)
      let i16 ← pure (((← get).local2).ptr)
      let i17 ← Zig.callM (Zig.ptrAddrOf .w32 i16)
      let i18 ← Zig.sub false i14 i17
      pure (.ret i18))
    | e => pure e) : Zig.MM offsetOfLocals offsetOfExit).run' (default : offsetOfLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] offsetOf

structure releaseLocals where
  deriving Inhabited

inductive releaseExit where
  | ret

def release [Ext] (p0 : mem_Allocator) (p1 : Zig.Slice32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← Zig.callC (mem_Allocator_free__anon_10fd68fdc68d p0 p1)
    pure .ret) : Zig.CM Tgt releaseLocals releaseExit).run' (default : releaseLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] release

structure restLenLocals where
  deriving Inhabited

inductive restLenExit where
  | ret (v : BitVec 32)

def restLen (p0 : Zig.Ptr) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrProject p0 (·.add 4))
    let i2 ← Zig.callM (Zig.ptrProject i1 (·.add 4))
    let i3 ← Zig.load (BitVec 32) 4 i2
    pure (.ret i3)) : Zig.MM restLenLocals restLenExit).run' (default : restLenLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] restLen

structure setFirstLocals where
  deriving Inhabited

inductive setFirstExit where
  | ret

def setFirst (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.load (Zig.Ptr) 4 i2
    let _i4 ← Zig.store (α := BitVec 32) 4 i3 p1
    pure .ret) : Zig.MM setFirstLocals setFirstExit).run' (default : setFirstLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] setFirst

structure succLocals where
  deriving Inhabited

inductive succExit where
  | ret (v : BitVec 32)

def succ (p0 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← Zig.add false p0 (1 : BitVec 32)
    pure (.ret i1)) : Zig.M succLocals succExit).run' (default : succLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] succ

structure zerosLocals where
  deriving Inhabited

inductive zerosExit where
  | ret (v : Except Zig.ErrName (Zig.Slice32))

def zeros [Ext] (p0 : mem_Allocator) (p1 : BitVec 32) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice32)) := do
  let e ← ((do
    let i2 ← Zig.callC (mem_Allocator_alloc__anon_9d65d080a5ef p0 p1)
    match i2 with
    | .error _ => (do
      let i4 ← Zig.callRC (Zig.unwrapErr i2)
      let i5 ← pure (i4)
      let i6 ← pure ((.error i5) : Except Zig.ErrName (Zig.Slice32))
      pure (.ret i6))
    | .ok v3 => (do
      let _i8 ← pure v3.len
      let _i9 ← Zig.callMC (Zig.memsetOf (α := BitVec 32) 4 v3.ptr v3.len (some (0 : BitVec 32)))
      let i10 ← pure ((.ok v3) : Except Zig.ErrName (Zig.Slice32))
      pure (.ret i10))) : Zig.CM Tgt zerosLocals zerosExit).run' (default : zerosLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] zeros

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch [Ext] : Tgt → Zig.ConcM Tgt Unit :=
  fun t => nomatch t

attribute [zig_run] dispatch

end PointerWidth.V0_17_1.Wasi