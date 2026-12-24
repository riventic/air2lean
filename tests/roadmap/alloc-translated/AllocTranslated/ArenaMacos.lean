-- air2lean-profile: {"allocator_model":"translated","correspondence":"model","float_semantics":"ieee","profile":{"abi":"none","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"apple_m1","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["aes","aggressive_fma","alternate_sextload_cvt_f32_pattern","altnzcv","am","arith_bcc_fusion","arith_cbz_fusion","ccdp","ccidx","ccpp","complxnum","contextidr_el2","crc","disable_latency_sched_heuristic","dit","dotprod","el2vmsa","el3","flagm","fp16fml","fp_armv8","fptoint","fullfp16","fuse_address","fuse_arith_logic","fuse_crypto_eor","fuse_csel","fuse_literals","jsconv","lor","lse","lse2","max_interleave_factor_4","mpam","neon","no_zcz_fpr64","nv","pan","pan_rwv","pauth","perfmon","predres","ras","rcpc","rcpc_immo","rdm","sb","sel2","sha2","sha3","specrestrict","ssbs","store_pair_suppress","tlb_rmi","tracev8_4","uaops","v8_1a","v8_2a","v8_3a","v8_4a","v8a","vh","zcm_fpr128","zcm_gpr64","zcz_fpr128","zcz_gpr32","zcz_gpr64"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"aarch64-macos.15.0...27.0-none","zig_version":"0.17.1"}}
import ZigLean


namespace AllocTranslated.ArenaMacos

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

structure heap_ArenaAllocator_State where
  used_list : Option (Zig.Ptr)
  free_list : Option (Zig.Ptr)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc heap_ArenaAllocator_State :=
  Zig.Enc.record 16 8 (fun (v : heap_ArenaAllocator_State) => (v.used_list, v.free_list)) (fun t => ({ used_list := t.1, free_list := t.2 } : heap_ArenaAllocator_State)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Option (Zig.Ptr)))))

inductive heap_ArenaAllocator_PushResultTag where
  | success
  | failure
  deriving Repr, Inhabited, DecidableEq

def heap_ArenaAllocator_PushResultTag.toBits : heap_ArenaAllocator_PushResultTag → BitVec 1
  | .success => (0 : BitVec 1)
  | .failure => (1 : BitVec 1)

def heap_ArenaAllocator_PushResultTag.tags : Zig.TagTree heap_ArenaAllocator_PushResultTag :=
  (.node (.node .nil 0 .success .nil) 1 .failure .nil)

def heap_ArenaAllocator_PushResultTag.ofInt? (v : Int) : Option heap_ArenaAllocator_PushResultTag := Zig.TagTree.find? heap_ArenaAllocator_PushResultTag.tags v

def heap_ArenaAllocator_PushResultTag.isNamed (_ : heap_ArenaAllocator_PushResultTag) : Bool := true

instance : Zig.Packed heap_ArenaAllocator_PushResultTag 1 where
  toBits := heap_ArenaAllocator_PushResultTag.toBits
  ofBits b := (heap_ArenaAllocator_PushResultTag.ofInt? (Zig.val false b)).getD default
  valid b := (heap_ArenaAllocator_PushResultTag.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc heap_ArenaAllocator_PushResultTag where
  size := 1
  align := 1
  encode v := (Zig.intEncExt .little false 1).encode v.toBits
  decode bs := do
    let b : BitVec 1 ← (Zig.intEncExt .little false 1).decode bs
    match heap_ArenaAllocator_PushResultTag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive heap_ArenaAllocator_PushResult where
  | success
  | failure (v : Option (Zig.Ptr))
  | undef_failure (v : Option (Zig.Ptr)) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def heap_ArenaAllocator_PushResult.tag : heap_ArenaAllocator_PushResult → heap_ArenaAllocator_PushResultTag
  | .success => .success
  | .failure _ => .failure
  | .undef_failure _ _ => .failure

def heap_ArenaAllocator_PushResult.get_success : heap_ArenaAllocator_PushResult → Zig.Result (Unit)
  | .success => pure ()
  | _ => throw .illegal

def heap_ArenaAllocator_PushResult.modify_success (_g : Unit → Unit) : heap_ArenaAllocator_PushResult → heap_ArenaAllocator_PushResult
  | .success => .success
  | _ => .success

def heap_ArenaAllocator_PushResult.setTag_success : heap_ArenaAllocator_PushResult → heap_ArenaAllocator_PushResult
  | .success => .success
  | _ => .success

def heap_ArenaAllocator_PushResult.get_failure : heap_ArenaAllocator_PushResult → Zig.Result (Option (Zig.Ptr))
  | .failure v => pure v
  | .undef_failure _ _ => throw .unspecified
  | _ => throw .illegal

def heap_ArenaAllocator_PushResult.modify_failure (g : Option (Zig.Ptr) → Option (Zig.Ptr)) : heap_ArenaAllocator_PushResult → heap_ArenaAllocator_PushResult
  | .failure v => .failure (g v)
  | .undef_failure v w => .undef_failure (g v) w
  | _ => .undef_failure (g default) []

def heap_ArenaAllocator_PushResult.setTag_failure : heap_ArenaAllocator_PushResult → heap_ArenaAllocator_PushResult
  | .failure v => .failure v
  | .undef_failure v w => .undef_failure v w
  | _ => .undef_failure default []

def heap_ArenaAllocator_PushResult.set_failure (v : Option (Zig.Ptr)) (_ : heap_ArenaAllocator_PushResult) : heap_ArenaAllocator_PushResult := .failure v

/-- The arms of `heap_ArenaAllocator_PushResult`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def heap_ArenaAllocator_PushResult.encArms (d₀ : Zig.Enc (Option (Zig.Ptr))) : Zig.Enc.Arms heap_ArenaAllocator_PushResult heap_ArenaAllocator_PushResultTag where
  parts v := match v with
    | .success => []
    | .failure x₀ => [(0, d₀.encode x₀)]
    | .undef_failure _ _ => []
  decode t bs := match t with
    | .success => pure .success
    | .failure => do pure (.failure (← @Zig.Enc.decodeAt _ d₀ bs 0))

instance : Zig.Enc heap_ArenaAllocator_PushResult :=
  Zig.Enc.tagged 16 8 8 (inferInstance : Zig.Enc heap_ArenaAllocator_PushResultTag) heap_ArenaAllocator_PushResult.tag (heap_ArenaAllocator_PushResult.encArms (inferInstance : Zig.Enc (Option (Zig.Ptr))))

structure heap_ArenaAllocator_Node_Size where
  resizing : Bool
  «_» : BitVec 63
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed heap_ArenaAllocator_Node_Size 64 where
  toBits v := ((Zig.Packed.toBits v.resizing).setWidth 64 <<< 0) ||| ((Zig.Packed.toBits v.«_»).setWidth 64 <<< 1)
  ofBits b := { resizing := Zig.Packed.get b 0, «_» := Zig.Packed.get b 1 }

instance : Zig.Enc heap_ArenaAllocator_Node_Size where
  size := 8
  align := 8
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 64 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

structure heap_ArenaAllocator_Node where
  size : heap_ArenaAllocator_Node_Size
  end_index : BitVec 64
  next : Option (Zig.Ptr)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc heap_ArenaAllocator_Node :=
  Zig.Enc.record 24 8 (fun (v : heap_ArenaAllocator_Node) => (v.size, v.end_index, v.next)) (fun t => ({ size := t.1, end_index := t.2.1, next := t.2.2 } : heap_ArenaAllocator_Node)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (heap_ArenaAllocator_Node_Size)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 16 (inferInstance : Zig.Enc (Option (Zig.Ptr))))))

structure heap_ArenaAllocator where
  child_allocator : mem_Allocator
  state : heap_ArenaAllocator_State
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc heap_ArenaAllocator :=
  Zig.Enc.record 32 8 (fun (v : heap_ArenaAllocator) => (v.child_allocator, v.state)) (fun t => ({ child_allocator := t.1, state := t.2 } : heap_ArenaAllocator)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (mem_Allocator)) (Zig.Enc.Parts.last 16 (inferInstance : Zig.Enc (heap_ArenaAllocator_State))))

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["OutOfMemory", "ConcurrencyUnavailable", "Canceled", "InputOutput", "SystemResources", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "WouldBlock", "AccessDenied", "LockViolation", "Unexpected", "EndOfStream", "DiskQuota", "FileTooBig", "NoSpaceLeft", "DeviceBusy", "PermissionDenied", "BrokenPipe", "NotOpenForWriting", "NoDevice", "FileBusy", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "Unseekable", "Unimplemented", "CorruptedData", "ReadFailed", "NotTerminalDevice", "NonResizable", "LockedMemoryLimitExceeded", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "Unsupported", "WriteFailed", "InvalidDebugInfo", "MissingDebugInfo", "UnsupportedDebugInfo", "StreamTooLong", "Overflow", "InvalidMachO", "InvalidDwarf", "MemoryMappingNotSupported", "MappingAlreadyExists", "InvalidCharacter", "InvalidRegister", "UnsupportedRegister", "IncompatibleRegisterSize", "UnsupportedAddrSize", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidOperand", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "UnsupportedDwarfVersion", "UnsupportedAugmentation", "WindowTooSmall", "Closed", "SectionOversize", "ThreadQuotaExceeded", "SizeTooSmall"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: arena.buffer
  (Array.replicate (Zig.Enc.size (Vector (BitVec 128) 256)) .undef, 16, .global),
  -- 1: heap.ArenaAllocator.alloc
  (#[.undef], 1, .constGlobal),
  -- 2: heap.ArenaAllocator.resize
  (#[.undef], 1, .constGlobal),
  -- 3: heap.ArenaAllocator.remap
  (#[.undef], 1, .constGlobal),
  -- 4: heap.ArenaAllocator.free
  (#[.undef], 1, .constGlobal),
  -- 5: heap.FixedBufferAllocator.alloc
  (#[.undef], 1, .constGlobal),
  -- 6: heap.FixedBufferAllocator.resize
  (#[.undef], 1, .constGlobal),
  -- 7: heap.FixedBufferAllocator.remap
  (#[.undef], 1, .constGlobal),
  -- 8: heap.FixedBufferAllocator.free
  (#[.undef], 1, .constGlobal),
  -- 9: a constant
  (Zig.Enc.encode ((#v[] : Vector (BitVec 8) 0) : Vector (BitVec 8) 0), 1, .constGlobal),
  -- 10: a constant
  (Zig.Enc.encode (({ alloc := (⟨some 1, 0⟩ : Zig.Ptr), resize := (⟨some 2, 0⟩ : Zig.Ptr), remap := (⟨some 3, 0⟩ : Zig.Ptr), free := (⟨some 4, 0⟩ : Zig.Ptr) } : mem_Allocator_VTable) : mem_Allocator_VTable), 8, .constGlobal),
  -- 11: a constant
  (Zig.Enc.encode (({ alloc := (⟨some 5, 0⟩ : Zig.Ptr), resize := (⟨some 6, 0⟩ : Zig.Ptr), remap := (⟨some 7, 0⟩ : Zig.Ptr), free := (⟨some 8, 0⟩ : Zig.Ptr) } : mem_Allocator_VTable) : mem_Allocator_VTable), 8, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. The words of `@returnAddress()` and of `undefined` pointers are `arbitrary` (`Mem.arbitrary`). -/
def mem0 (σ : Zig.Placement) (arbitrary : Array (BitVec 64) := #[]) : Zig.Mem := { Zig.Mem.ofGlobals σ globals0 with arbitrary }

/-- The spawn targets of the program. -/
inductive Tgt where

structure mem_asBytes__anon_2d4f0a141bb5Locals where
  deriving Inhabited

inductive mem_asBytes__anon_2d4f0a141bb5Exit where
  | ret (v : Zig.Ptr)

def mem_asBytes__anon_2d4f0a141bb5 (p0 : Zig.Ptr) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← pure (p0)
    pure (.ret i1)) : Zig.MM mem_asBytes__anon_2d4f0a141bb5Locals mem_asBytes__anon_2d4f0a141bb5Exit).run' (default : mem_asBytes__anon_2d4f0a141bb5Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_asBytes__anon_2d4f0a141bb5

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
    let _i6 ← modify (fun s => { s with local1 := { s.local1 with vtable := (⟨some 11, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM heap_FixedBufferAllocator_allocatorLocals heap_FixedBufferAllocator_allocatorExit).run' (default : heap_FixedBufferAllocator_allocatorLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] heap_FixedBufferAllocator_allocator

structure heap_ArenaAllocator_State_promoteLocals where
  local2 : heap_ArenaAllocator
  deriving Inhabited

inductive heap_ArenaAllocator_State_promoteExit where
  | ret (v : heap_ArenaAllocator)

def heap_ArenaAllocator_State_promote (p0 : heap_ArenaAllocator_State) (p1 : mem_Allocator) : Zig.MemM (heap_ArenaAllocator) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local2 := { s.local2 with child_allocator := p1 } })
    let _i6 ← modify (fun s => { s with local2 := { s.local2 with state := p0 } })
    pure (.ret (← get).local2)) : Zig.MM heap_ArenaAllocator_State_promoteLocals heap_ArenaAllocator_State_promoteExit).run' (default : heap_ArenaAllocator_State_promoteLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] heap_ArenaAllocator_State_promote

structure heap_ArenaAllocator_initLocals where
  deriving Inhabited

inductive heap_ArenaAllocator_initExit where
  | ret (v : heap_ArenaAllocator)

def heap_ArenaAllocator_init (p0 : mem_Allocator) : Zig.MemM (heap_ArenaAllocator) := do
  let e ← ((do
    let i1 ← Zig.callM (heap_ArenaAllocator_State_promote ({ used_list := none, free_list := none } : heap_ArenaAllocator_State) p0)
    pure (.ret i1)) : Zig.MM heap_ArenaAllocator_initLocals heap_ArenaAllocator_initExit).run' (default : heap_ArenaAllocator_initLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] heap_ArenaAllocator_init

structure heap_ArenaAllocator_allocatorLocals where
  local1 : mem_Allocator
  deriving Inhabited

inductive heap_ArenaAllocator_allocatorExit where
  | ret (v : mem_Allocator)

def heap_ArenaAllocator_allocator (p0 : Zig.Ptr) : Zig.MemM (mem_Allocator) := do
  let e ← ((do
    let i3 ← pure (p0)
    let _i4 ← modify (fun s => { s with local1 := { s.local1 with ptr := i3 } })
    let _i6 ← modify (fun s => { s with local1 := { s.local1 with vtable := (⟨some 10, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM heap_ArenaAllocator_allocatorLocals heap_ArenaAllocator_allocatorExit).run' (default : heap_ArenaAllocator_allocatorLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] heap_ArenaAllocator_allocator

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

structure heap_ArenaAllocator_loadFirstNodeLocals where
  deriving Inhabited

inductive heap_ArenaAllocator_loadFirstNodeExit where
  | ret (v : Option (Zig.Ptr))

def heap_ArenaAllocator_loadFirstNode (p0 : Zig.Ptr) : Zig.ConcM Tgt (Option (Zig.Ptr)) := do
  let e ← ((do
    let i1 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let i2 ← pure i1
    let i3 ← pure (i2)
    let i4 ← Zig.atomicLoadPtrC (Option (Zig.Ptr)) Zig.AtomicOrder.acquire 8 i3
    pure (.ret i4)) : Zig.CM Tgt heap_ArenaAllocator_loadFirstNodeLocals heap_ArenaAllocator_loadFirstNodeExit).run' (default : heap_ArenaAllocator_loadFirstNodeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] heap_ArenaAllocator_loadFirstNode

structure heap_ArenaAllocator_Node_Size_toIntLocals where
  int : heap_ArenaAllocator_Node_Size
  deriving Inhabited

inductive heap_ArenaAllocator_Node_Size_toIntExit where
  | ret (v : BitVec 64)

def heap_ArenaAllocator_Node_Size_toInt (p0 : heap_ArenaAllocator_Node_Size) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with int := p0 })
    let _i4 ← modify (fun s => { s with int := { s.int with resizing := false } })
    let i5 ← pure ((← get).int)
    let i6 ← pure (Zig.Packed.toBits i5)
    pure (.ret i6)) : Zig.M heap_ArenaAllocator_Node_Size_toIntLocals heap_ArenaAllocator_Node_Size_toIntExit).run' (default : heap_ArenaAllocator_Node_Size_toIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] heap_ArenaAllocator_Node_Size_toInt

structure heap_ArenaAllocator_Node_loadBufLocals where
  deriving Inhabited

inductive heap_ArenaAllocator_Node_loadBufExit where
  | ret (v : Zig.Slice)
  | br13
  | br21

def heap_ArenaAllocator_Node_loadBuf (p0 : Zig.Ptr) : Zig.ConcM Tgt (Zig.Slice) := do
  let e ← ((do
    let i1 ← pure p0
    let i2 ← pure (i1)
    let i3 ← Zig.atomicLoadAsC (heap_ArenaAllocator_Node_Size) Zig.AtomicOrder.relaxed 8 i2
    let i4 ← pure (p0)
    let i5 ← Zig.callRC (heap_ArenaAllocator_Node_Size_toInt i3)
    let i6 ← pure i4
    let i7 ← Zig.sub false i5 (0 : BitVec 64) (safe := false)
    let i8 ← pure (⟨i6, i7⟩ : Zig.Slice)
    let i9 ← pure i8.ptr
    let i10 ← Zig.callMC (Zig.ptrProject i9 (·.elem 1 (24 : BitVec 64)))
    let i11 ← pure i8.len
    let i12 ← pure (Zig.le false (24 : BitVec 64) i11)
    match ← ((do
      if i12 then (do
        pure .br13)
      else (do
        throw (.site heap_ArenaAllocator_Node_loadBufLocals 16 .outOfBounds))) : Zig.CM Tgt heap_ArenaAllocator_Node_loadBufLocals heap_ArenaAllocator_Node_loadBufExit) with
    | .br13 => (do
      let i18 ← Zig.sub false i11 (24 : BitVec 64) (safe := false)
      let i19 ← pure i8.len
      let i20 ← pure (Zig.le false i11 i19)
      match ← ((do
        if i20 then (do
          pure .br21)
        else (do
          throw (.site heap_ArenaAllocator_Node_loadBufLocals 24 .outOfBounds))) : Zig.CM Tgt heap_ArenaAllocator_Node_loadBufLocals heap_ArenaAllocator_Node_loadBufExit) with
      | .br21 => (do
        let i26 ← Zig.callMC (Zig.checkSliceEnd i8.len (24 : BitVec 64) i18 0 >>= fun _ => pure (⟨i10, i18⟩ : Zig.Slice))
        pure (.ret i26))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt heap_ArenaAllocator_Node_loadBufLocals heap_ArenaAllocator_Node_loadBufExit).run' (default : heap_ArenaAllocator_Node_loadBufLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] heap_ArenaAllocator_Node_loadBuf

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

structure mem_Alignment_forwardLocals where
  deriving Inhabited

inductive mem_Alignment_forwardExit where
  | ret (v : BitVec 64)

def mem_Alignment_forward (p0 : mem_Alignment) (p1 : BitVec 64) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i2 ← pure (mem_Alignment.toBits p0)
    let i3 ← pure (Zig.shl (1 : BitVec 64) i2)
    let i4 ← Zig.sub false i3 (1 : BitVec 64)
    let i5 ← Zig.add false p1 i4
    let i6 ← pure (~~~i4)
    let i7 ← pure (i5 &&& i6)
    pure (.ret i7)) : Zig.M mem_Alignment_forwardLocals mem_Alignment_forwardExit).run' (default : mem_Alignment_forwardLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Alignment_forward

structure heap_ArenaAllocator_alignedIndexLocals where
  deriving Inhabited

inductive heap_ArenaAllocator_alignedIndexExit where
  | ret (v : BitVec 64)

def heap_ArenaAllocator_alignedIndex (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : mem_Alignment) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i3 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i4 ← pure (Zig.addWrap i3 p1)
    let i5 ← Zig.callR (mem_Alignment_forward p2 i4)
    let i6 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i7 ← pure (Zig.subWrap i5 i6)
    pure (.ret i7)) : Zig.MM heap_ArenaAllocator_alignedIndexLocals heap_ArenaAllocator_alignedIndexExit).run' (default : heap_ArenaAllocator_alignedIndexLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] heap_ArenaAllocator_alignedIndex

structure heap_ArenaAllocator_pushFreeListLocals where
  deriving Inhabited

inductive heap_ArenaAllocator_pushFreeListExit where
  | ret
  | br20
  | br18
  | rep19

def heap_ArenaAllocator_pushFreeList.again19 : heap_ArenaAllocator_pushFreeListExit → Bool
  | .rep19 => true
  | _ => false

def heap_ArenaAllocator_pushFreeList.loop19 (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : Zig.Ptr) : Zig.CM Tgt heap_ArenaAllocator_pushFreeListLocals heap_ArenaAllocator_pushFreeListExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i21 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let i22 ← Zig.callMC (Zig.ptrProject i21 (·.add 8))
    let i23 ← Zig.callMC (Zig.ptrProject p2 (·.add 16))
    let i24 ← Zig.load (Option (Zig.Ptr)) 8 i23
    let i25 ← pure (some p1)
    let i26 ← Zig.cmpxchgWeakPtrC (α := Option (Zig.Ptr)) Zig.AtomicOrder.release Zig.AtomicOrder.relaxed 8 i22 i24 i25
    let i27 ← pure ((i26).isSome)
    if i27 then (do
      let i29 ← Zig.optPayload i26
      let i30 ← Zig.callMC (Zig.ptrProject p2 (·.add 16))
      let _i31 ← Zig.store (α := Option (Zig.Ptr)) 8 i30 i29
      pure .br20)
    else (do
      pure .br18)) : Zig.CM Tgt heap_ArenaAllocator_pushFreeListLocals heap_ArenaAllocator_pushFreeListExit) with
  | .br20 => (do
    pure .rep19)
  | e => pure e

def heap_ArenaAllocator_pushFreeList (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← Zig.callMC (Zig.ptrProject p2 (·.add 16))
    let i4 ← Zig.load (Option (Zig.Ptr)) 8 i3
    let i5 ← pure (some p1)
    let i6 ← Zig.callMC (do pure (!(← Zig.optPtrEqAddr i5 i4)))
    let _i7 ← Zig.callRC (debug_assert i6)
    let i8 ← Zig.callMC (Zig.ptrProject p1 (·.add 16))
    let i9 ← Zig.load (Option (Zig.Ptr)) 8 i8
    let i10 ← pure (some p1)
    let i11 ← Zig.callMC (do pure (!(← Zig.optPtrEqAddr i10 i9)))
    let _i12 ← Zig.callRC (debug_assert i11)
    let i13 ← Zig.callMC (Zig.ptrProject p2 (·.add 16))
    let i14 ← Zig.load (Option (Zig.Ptr)) 8 i13
    let i15 ← pure (some p2)
    let i16 ← Zig.callMC (do pure (!(← Zig.optPtrEqAddr i15 i14)))
    let _i17 ← Zig.callRC (debug_assert i16)
    match ← ((do
      Zig.loop (heap_ArenaAllocator_pushFreeList.loop19 p0 p1 p2) heap_ArenaAllocator_pushFreeList.again19) : Zig.CM Tgt heap_ArenaAllocator_pushFreeListLocals heap_ArenaAllocator_pushFreeListExit) with
    | .br18 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt heap_ArenaAllocator_pushFreeListLocals heap_ArenaAllocator_pushFreeListExit).run' (default : heap_ArenaAllocator_pushFreeListLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] heap_ArenaAllocator_pushFreeList.loop19 heap_ArenaAllocator_pushFreeList

structure heap_ArenaAllocator_Node_beginResizeLocals where
  deriving Inhabited

inductive heap_ArenaAllocator_Node_beginResizeExit where
  | ret (v : Option (Zig.Slice))
  | br3

def heap_ArenaAllocator_Node_beginResize (p0 : Zig.Ptr) : Zig.ConcM Tgt (Option (Zig.Slice)) := do
  let e ← ((do
    let i1 ← pure p0
    let i2 ← Zig.atomicRmwAsC Zig.RmwOp.or Zig.AtomicOrder.acquire 8 i1 (Zig.Packed.ofBits (1 : BitVec 64) : heap_ArenaAllocator_Node_Size)
    match ← ((do
      let i4 ← pure ((i2).resizing)
      if i4 then (do
        pure (.ret none))
      else (do
        pure .br3)) : Zig.CM Tgt heap_ArenaAllocator_Node_beginResizeLocals heap_ArenaAllocator_Node_beginResizeExit) with
    | .br3 => (do
      let i8 ← pure (p0)
      let i9 ← Zig.callRC (heap_ArenaAllocator_Node_Size_toInt i2)
      let i10 ← pure i8
      let i11 ← Zig.sub false i9 (0 : BitVec 64) (safe := false)
      let i12 ← pure (⟨i10, i11⟩ : Zig.Slice)
      let i13 ← pure (some i12)
      pure (.ret i13))
    | e => pure e) : Zig.CM Tgt heap_ArenaAllocator_Node_beginResizeLocals heap_ArenaAllocator_Node_beginResizeExit).run' (default : heap_ArenaAllocator_Node_beginResizeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] heap_ArenaAllocator_Node_beginResize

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

structure heap_ArenaAllocator_Node_Size_fromIntLocals where
  deriving Inhabited

inductive heap_ArenaAllocator_Node_Size_fromIntExit where
  | ret (v : heap_ArenaAllocator_Node_Size)

def heap_ArenaAllocator_Node_Size_fromInt (p0 : BitVec 64) : Zig.Result (heap_ArenaAllocator_Node_Size) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← pure (Zig.ge false i1 (24 : BitVec 64))
    let _i3 ← Zig.call (debug_assert i2)
    let i4 ← Zig.Packed.ofBits? (α := heap_ArenaAllocator_Node_Size) p0
    let i5 ← pure ((i4).resizing)
    let i6 ← pure (!i5)
    let _i7 ← Zig.call (debug_assert i6)
    pure (.ret i4)) : Zig.M heap_ArenaAllocator_Node_Size_fromIntLocals heap_ArenaAllocator_Node_Size_fromIntExit).run' (default : heap_ArenaAllocator_Node_Size_fromIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] heap_ArenaAllocator_Node_Size_fromInt

structure heap_ArenaAllocator_Node_endResizeLocals where
  deriving Inhabited

inductive heap_ArenaAllocator_Node_endResizeExit where
  | ret

def heap_ArenaAllocator_Node_endResize (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← pure (p1)
    let i4 ← pure (p2)
    let i5 ← pure (Zig.ge false i3 i4)
    let _i6 ← Zig.callRC (debug_assert i5)
    let i7 ← pure p0
    let i8 ← pure (i7)
    let i9 ← Zig.atomicLoadUnorderedAsC (heap_ArenaAllocator_Node_Size) 8 i8
    let i10 ← Zig.callRC (heap_ArenaAllocator_Node_Size_toInt i9)
    let i11 ← pure (i10)
    let i12 ← pure (p2)
    let i13 ← pure (i11 == i12)
    let _i14 ← Zig.callRC (debug_assert i13)
    let i15 ← pure p0
    let i16 ← Zig.callRC (heap_ArenaAllocator_Node_Size_fromInt p1)
    let _i17 ← Zig.atomicStoreAsC Zig.AtomicOrder.release 8 i15 i16
    pure .ret) : Zig.CM Tgt heap_ArenaAllocator_Node_endResizeLocals heap_ArenaAllocator_Node_endResizeExit).run' (default : heap_ArenaAllocator_Node_endResizeLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] heap_ArenaAllocator_Node_endResize

structure heap_ArenaAllocator_stealFreeListLocals where
  deriving Inhabited

inductive heap_ArenaAllocator_stealFreeListExit where
  | ret (v : Option (Zig.Ptr))

def heap_ArenaAllocator_stealFreeList (p0 : Zig.Ptr) : Zig.ConcM Tgt (Option (Zig.Ptr)) := do
  let e ← ((do
    let i1 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let i2 ← Zig.callMC (Zig.ptrProject i1 (·.add 8))
    let i3 ← Zig.atomicXchgPtrC (α := Option (Zig.Ptr)) Zig.AtomicOrder.acquire 8 i2 none
    pure (.ret i3)) : Zig.CM Tgt heap_ArenaAllocator_stealFreeListLocals heap_ArenaAllocator_stealFreeListExit).run' (default : heap_ArenaAllocator_stealFreeListLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] heap_ArenaAllocator_stealFreeList

structure heap_ArenaAllocator_Node_allocatedSliceUnsafeLocals where
  deriving Inhabited

inductive heap_ArenaAllocator_Node_allocatedSliceUnsafeExit where
  | ret (v : Zig.Slice)

def heap_ArenaAllocator_Node_allocatedSliceUnsafe (p0 : Zig.Ptr) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← pure p0
    let i3 ← Zig.load (heap_ArenaAllocator_Node_Size) 8 i2
    let i4 ← Zig.callR (heap_ArenaAllocator_Node_Size_toInt i3)
    let i5 ← pure i1
    let i6 ← Zig.sub false i4 (0 : BitVec 64) (safe := false)
    let i7 ← pure (⟨i5, i6⟩ : Zig.Slice)
    pure (.ret i7)) : Zig.MM heap_ArenaAllocator_Node_allocatedSliceUnsafeLocals heap_ArenaAllocator_Node_allocatedSliceUnsafeExit).run' (default : heap_ArenaAllocator_Node_allocatedSliceUnsafeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] heap_ArenaAllocator_Node_allocatedSliceUnsafe

structure heap_ArenaAllocator_tryPushNodeLocals where
  local16 : heap_ArenaAllocator_PushResult
  deriving Inhabited

inductive heap_ArenaAllocator_tryPushNodeExit where
  | ret (v : heap_ArenaAllocator_PushResult)

def heap_ArenaAllocator_tryPushNode (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.ConcM Tgt (heap_ArenaAllocator_PushResult) := do
  let e ← ((do
    let i2 ← Zig.callMC (Zig.ptrProject p1 (·.add 16))
    let i3 ← Zig.load (Option (Zig.Ptr)) 8 i2
    let i4 ← pure (some p1)
    let i5 ← Zig.callMC (do pure (!(← Zig.optPtrEqAddr i4 i3)))
    let _i6 ← Zig.callRC (debug_assert i5)
    let i7 ← Zig.callMC (Zig.ptrProject p0 (·.add 16))
    let i8 ← pure i7
    let i9 ← Zig.callMC (Zig.ptrProject p1 (·.add 16))
    let i10 ← Zig.load (Option (Zig.Ptr)) 8 i9
    let i11 ← pure (some p1)
    let i12 ← Zig.cmpxchgPtrC (α := Option (Zig.Ptr)) Zig.AtomicOrder.release Zig.AtomicOrder.acquire 8 i8 i10 i11
    let i13 ← pure ((i12).isSome)
    if i13 then (do
      let i15 ← Zig.optPayload i12
      let _i17 ← modify (fun s => { s with local16 := (heap_ArenaAllocator_PushResult.setTag_failure s.local16) })
      let _i19 ← modify (fun s => { s with local16 := (heap_ArenaAllocator_PushResult.set_failure (i15) s.local16) })
      pure (.ret (← get).local16))
    else (do
      pure (.ret heap_ArenaAllocator_PushResult.success))) : Zig.CM Tgt heap_ArenaAllocator_tryPushNodeLocals heap_ArenaAllocator_tryPushNodeExit).run' (default : heap_ArenaAllocator_tryPushNodeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] heap_ArenaAllocator_tryPushNode

structure heap_ArenaAllocator_resizeLocals where
  local5 : Zig.Slice
  deriving Inhabited

inductive heap_ArenaAllocator_resizeExit where
  | ret (v : Bool)
  | br11
  | br27
  | br38
  | br54
  | br75

def heap_ArenaAllocator_resize (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) (p4 : BitVec 64) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    let _i6 ← modify (fun s => { s with local5 := p1 })
    let i8 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i9 ← pure (i8 &&& (7 : BitVec 64))
    let i10 ← pure (i9 == (0 : BitVec 64))
    match ← ((do
      if i10 then (do
        pure .br11)
      else (do
        throw (.site heap_ArenaAllocator_resizeLocals 14 .panic))) : Zig.CM Tgt heap_ArenaAllocator_resizeLocals heap_ArenaAllocator_resizeExit) with
    | .br11 => (do
      let i16 ← Zig.callMC (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      let i18 ← pure (((← get).local5).len)
      let i19 ← pure (i18)
      let i20 ← pure (Zig.gt false i19 (0 : BitVec 64))
      let _i21 ← Zig.callRC (debug_assert i20)
      let i22 ← pure (p3)
      let i23 ← pure (Zig.gt false i22 (0 : BitVec 64))
      let _i24 ← Zig.callRC (debug_assert i23)
      let i25 ← Zig.callC (heap_ArenaAllocator_loadFirstNode i16)
      let i26 ← Zig.callRC (Zig.optPtrIsSome i25)
      match ← ((do
        if i26 then (do
          pure .br27)
        else (do
          throw (.site heap_ArenaAllocator_resizeLocals 30 .panic))) : Zig.CM Tgt heap_ArenaAllocator_resizeLocals heap_ArenaAllocator_resizeExit) with
      | .br27 => (do
        let i32 ← Zig.optPayload i25
        let i33 ← pure (i32)
        let i34 ← Zig.callMC (Zig.ptrProject i33 (·.elem 1 (24 : BitVec 64)))
        let i35 ← Zig.callMC (Zig.ptrProject i32 (·.add 8))
        let i36 ← pure (i35)
        let i37 ← Zig.atomicLoadC (n := 64) Zig.AtomicOrder.relaxed 8 i36
        match ← ((do
          let i39 ← Zig.callMC (Zig.ptrProject i34 (·.elem 1 i37))
          let i41 ← pure (((← get).local5).ptr)
          let i43 ← pure (((← get).local5).len)
          let i44 ← Zig.callMC (Zig.ptrProject i41 (·.elem 1 i43))
          let i45 ← Zig.callMC (do pure (!(← Zig.ptrEqAddr i39 i44)))
          if i45 then (do
            let i48 ← pure (((← get).local5).len)
            let i49 ← pure (p3)
            let i50 ← pure (i48)
            let i51 ← pure (Zig.le false i49 i50)
            pure (.ret i51))
          else (do
            pure .br38)) : Zig.CM Tgt heap_ArenaAllocator_resizeLocals heap_ArenaAllocator_resizeExit) with
        | .br38 => (do
          match ← ((do
            let i56 ← pure (((← get).local5).len)
            let i57 ← pure (p3)
            let i58 ← pure (i56)
            let i59 ← pure (Zig.le false i57 i58)
            if i59 then (do
              let i62 ← pure (((← get).local5).len)
              let i63 ← Zig.sub false i62 p3
              let i64 ← Zig.sub false i37 i63
              let i65 ← Zig.callMC (Zig.ptrProject i34 (·.elem 1 i64))
              let i67 ← pure (((← get).local5).ptr)
              let i68 ← Zig.callMC (Zig.ptrProject i67 (·.elem 1 p3))
              let i69 ← Zig.callMC (Zig.ptrEqAddr i65 i68)
              let _i70 ← Zig.callRC (debug_assert i69)
              let i71 ← Zig.callMC (Zig.ptrProject i32 (·.add 8))
              let _i72 ← Zig.cmpxchgC Zig.AtomicOrder.release Zig.AtomicOrder.relaxed 8 i71 i37 i64
              pure (.ret true))
            else (do
              pure .br54)) : Zig.CM Tgt heap_ArenaAllocator_resizeLocals heap_ArenaAllocator_resizeExit) with
          | .br54 => (do
            match ← ((do
              let i76 ← Zig.callC (heap_ArenaAllocator_Node_loadBuf i32)
              let i77 ← pure i76.len
              let i78 ← pure (Zig.subSat false i77 i37)
              let i80 ← pure (((← get).local5).len)
              let i81 ← Zig.sub false p3 i80
              let i82 ← pure (i78)
              let i83 ← pure (i81)
              let i84 ← pure (Zig.ge false i82 i83)
              if i84 then (do
                let i87 ← pure (((← get).local5).len)
                let i88 ← Zig.sub false p3 i87
                let i89 ← Zig.add false i37 i88
                let i90 ← Zig.callMC (Zig.ptrProject i34 (·.elem 1 i89))
                let i92 ← pure (((← get).local5).ptr)
                let i93 ← Zig.callMC (Zig.ptrProject i92 (·.elem 1 p3))
                let i94 ← Zig.callMC (Zig.ptrEqAddr i90 i93)
                let _i95 ← Zig.callRC (debug_assert i94)
                let i96 ← Zig.callMC (Zig.ptrProject i32 (·.add 8))
                let i97 ← Zig.cmpxchgC Zig.AtomicOrder.acquire Zig.AtomicOrder.relaxed 8 i96 i37 i89
                let i98 ← pure ((i97).isNone)
                pure (.ret i98))
              else (do
                pure .br75)) : Zig.CM Tgt heap_ArenaAllocator_resizeLocals heap_ArenaAllocator_resizeExit) with
            | .br75 => (do
              pure (.ret false))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt heap_ArenaAllocator_resizeLocals heap_ArenaAllocator_resizeExit).run' (default : heap_ArenaAllocator_resizeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] heap_ArenaAllocator_resize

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

structure heap_ArenaAllocator_allocLocals where
  cur_first_node : Option (Zig.Ptr)
  cur_new_node : Option (Zig.Ptr)
  local23 : Option (Zig.Ptr)
  local24 : BitVec 64
  local36 : Zig.Slice
  local93 : Zig.Slice
  local127 : Zig.Slice
  size : BitVec 64
  local153 : Zig.Slice
  local233 : Zig.Slice
  local270 : Zig.Ptr
  local271 : Zig.Ptr
  local272 : Zig.Ptr
  local273 : Option (Zig.Ptr)
  best_fit_prev : Option (Zig.Ptr)
  best_fit : Option (Zig.Ptr)
  best_fit_diff : BitVec 64
  it_prev : Option (Zig.Ptr)
  it : Option (Zig.Ptr)
  local318 : Zig.Slice
  local376 : BitVec 64
  local377 : Bool
  local399 : Zig.Slice
  local544 : Zig.Slice
  local656 : Zig.Slice
  local696 : Zig.Slice
  deriving Inhabited

inductive heap_ArenaAllocator_allocExit where
  | ret (v : Option (Zig.Ptr))
  | br7
  | br26 (v : Zig.Ptr)
  | br25
  | br53
  | br66
  | br87
  | br98
  | br113 (v : Zig.Ptr)
  | br112
  | br120 (v : Zig.Slice)
  | br139
  | br147
  | br22
  | br165
  | br181
  | br184 (v : Bool)
  | br208
  | br216
  | br227
  | br242
  | br193
  | br178
  | br263 (v : Zig.Ptr)
  | br262
  | br304
  | br312
  | br328
  | br293
  | br288
  | br286
  | br353
  | br362
  | br274
  | br385
  | br393
  | br378
  | br428
  | br431 (v : Bool)
  | br423
  | br416
  | br456
  | br464
  | br488
  | br497 (v : Option (Zig.Ptr))
  | br507 (v : Option (Zig.Ptr))
  | br523
  | br518
  | br538
  | br549
  | br570 (v : Zig.Ptr)
  | br571
  | br578 (v : heap_ArenaAllocator_Node_Size)
  | br594
  | br597 (v : Option (Zig.Ptr))
  | br590 (v : Zig.Ptr)
  | br608
  | br622
  | br642
  | br650
  | br690
  | br701
  | br679
  | rep287
  | rep21

def heap_ArenaAllocator_alloc.again287 : heap_ArenaAllocator_allocExit → Bool
  | .rep287 => true
  | _ => false

def heap_ArenaAllocator_alloc.again21 : heap_ArenaAllocator_allocExit → Bool
  | .rep21 => true
  | _ => false

def heap_ArenaAllocator_alloc.loop287 (p1 : BitVec 64) (p2 : mem_Alignment) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i289 ← pure ((← get).it)
    let i290 ← Zig.callRC (Zig.optPtrIsSome i289)
    if i290 then (do
      let i292 ← Zig.optPayload i289
      match ← ((do
        let i294 ← pure i292
        let i295 ← pure i294
        let i296 ← Zig.loadBits (Bool) 8 8 0 i295
        let i297 ← pure (!i296)
        let _i298 ← Zig.callRC (debug_assert i297)
        let i299 ← Zig.callMC (heap_ArenaAllocator_Node_allocatedSliceUnsafe i292)
        let i300 ← pure i299.ptr
        let i301 ← Zig.callMC (Zig.ptrProject i300 (·.elem 1 (24 : BitVec 64)))
        let i302 ← pure i299.len
        let i303 ← pure (Zig.le false (24 : BitVec 64) i302)
        match ← ((do
          if i303 then (do
            pure .br304)
          else (do
            throw (.site heap_ArenaAllocator_allocLocals 307 .outOfBounds))) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
        | .br304 => (do
          let i309 ← Zig.sub false i302 (24 : BitVec 64) (safe := false)
          let i310 ← pure i299.len
          let i311 ← pure (Zig.le false i302 i310)
          match ← ((do
            if i311 then (do
              pure .br312)
            else (do
              throw (.site heap_ArenaAllocator_allocLocals 315 .outOfBounds))) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
          | .br312 => (do
            let i317 ← Zig.callMC (Zig.checkSliceEnd i299.len (24 : BitVec 64) i309 0 >>= fun _ => pure (⟨i301, i309⟩ : Zig.Slice))
            let _i319 ← modify (fun s => { s with local318 := i317 })
            let i322 ← pure (((← get).local318).ptr)
            let i323 ← Zig.callMC (heap_ArenaAllocator_alignedIndex i322 (0 : BitVec 64) p2)
            let i324 ← Zig.add false i323 p1
            let i326 ← pure (((← get).local318).len)
            let i327 ← pure (Zig.subSat false i324 i326)
            match ← ((do
              let i329 ← pure ((← get).best_fit_diff)
              let i330 ← pure (i327)
              let i331 ← pure (i329)
              let i332 ← pure (Zig.lt false i330 i331)
              if i332 then (do
                let i334 ← pure ((← get).it_prev)
                let _i335 ← modify (fun s => { s with best_fit_prev := i334 })
                let i336 ← pure (some i292)
                let _i337 ← modify (fun s => { s with best_fit := i336 })
                let _i338 ← modify (fun s => { s with best_fit_diff := i327 })
                pure .br328)
              else (do
                pure .br328)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
            | .br328 => (do
              pure .br293)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
      | .br293 => (do
        let i342 ← pure (some i292)
        let _i343 ← modify (fun s => { s with it_prev := i342 })
        let i344 ← Zig.callMC (Zig.ptrProject i292 (·.add 16))
        let i345 ← Zig.load (Option (Zig.Ptr)) 8 i344
        let _i346 ← modify (fun s => { s with it := i345 })
        pure .br288)
      | e => pure e)
    else (do
      pure .br286)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
  | .br288 => (do
    pure .rep287)
  | e => pure e

mutual

def heap_ArenaAllocator_alloc (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.ConcM Tgt (Option (Zig.Ptr)) := do
  Zig.ConcM.liftMem Zig.tick
  let e ← ((do
    let i4 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i5 ← pure (i4 &&& (7 : BitVec 64))
    let i6 ← pure (i5 == (0 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site heap_ArenaAllocator_allocLocals 10 .panic))) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
    | .br7 => (do
      let i12 ← Zig.callMC (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      let i13 ← pure (p1)
      let i14 ← pure (Zig.gt false i13 (0 : BitVec 64))
      let _i15 ← Zig.callRC (debug_assert i14)
      let i17 ← Zig.callC (heap_ArenaAllocator_loadFirstNode i12)
      let _i18 ← modify (fun s => { s with cur_first_node := i17 })
      let _i20 ← modify (fun s => { s with cur_new_node := none })
      Zig.loop (heap_ArenaAllocator_alloc.loop21 p1 p2 i12) heap_ArenaAllocator_alloc.again21)
    | e => pure e) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit).run' (default : heap_ArenaAllocator_allocLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic
partial_fixpoint

def heap_ArenaAllocator_alloc.loop21 (p1 : BitVec 64) (p2 : mem_Alignment) (i12 : Zig.Ptr) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit := do
  Zig.callMC Zig.tick
  match ← ((do
    match ← ((do
      match ← ((do
        let i27 ← pure ((← get).cur_first_node)
        let i28 ← Zig.callRC (Zig.optPtrIsSome i27)
        if i28 then (do
          let i30 ← Zig.optPayload i27
          pure (.br26 i30))
        else (do
          let _i32 ← modify (fun s => { s with local23 := none })
          let _i33 ← modify (fun s => { s with local24 := (0 : BitVec 64) })
          pure .br25)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
      | .br26 v26 => (do
        let i35 ← Zig.callC (heap_ArenaAllocator_Node_loadBuf v26)
        let _i37 ← modify (fun s => { s with local36 := i35 })
        let i39 ← Zig.callRC (mem_Alignment_toByteUnits p2)
        let i40 ← Zig.add false p1 i39
        let i41 ← Zig.sub false i40 (1 : BitVec 64)
        let i42 ← Zig.callMC (Zig.ptrProject v26 (·.add 8))
        let i43 ← Zig.atomicRmwC Zig.RmwOp.add false Zig.AtomicOrder.acquire 8 i42 i41
        let i45 ← pure (((← get).local36).ptr)
        let i46 ← Zig.callMC (heap_ArenaAllocator_alignedIndex i45 i43 p2)
        let i47 ← Zig.add false i43 i41
        let i48 ← Zig.add false i46 p1
        let i49 ← pure (i47)
        let i50 ← pure (i48)
        let i51 ← pure (Zig.ge false i49 i50)
        let _i52 ← Zig.callRC (debug_assert i51)
        match ← ((do
          let i54 ← Zig.add false i43 i41
          let i55 ← Zig.add false i46 p1
          let i56 ← pure (i54)
          let i57 ← pure (i55)
          let i58 ← pure (i56 != i57)
          if i58 then (do
            let i60 ← Zig.callMC (Zig.ptrProject v26 (·.add 8))
            let i61 ← Zig.add false i43 i41
            let i62 ← Zig.add false i46 p1
            let _i63 ← Zig.cmpxchgC Zig.AtomicOrder.relaxed Zig.AtomicOrder.relaxed 8 i60 i61 i62
            pure .br53)
          else (do
            pure .br53)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
        | .br53 => (do
          match ← ((do
            let i67 ← Zig.add false i46 p1
            let i69 ← pure (((← get).local36).len)
            let i70 ← pure (i67)
            let i71 ← pure (i69)
            let i72 ← pure (Zig.gt false i70 i71)
            if i72 then (do
              let i74 ← pure (some v26)
              let _i75 ← modify (fun s => { s with local23 := i74 })
              let i77 ← pure (((← get).local36).len)
              let _i78 ← modify (fun s => { s with local24 := i77 })
              pure .br25)
            else (do
              pure .br66)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
          | .br66 => (do
            let i81 ← pure ((← get).local36)
            let i82 ← pure i81.ptr
            let i83 ← Zig.callMC (Zig.ptrProject i82 (·.elem 1 i46))
            let i84 ← Zig.add false i46 p1 (safe := false)
            let i85 ← pure i81.len
            let i86 ← pure (Zig.le false i84 i85)
            match ← ((do
              if i86 then (do
                pure .br87)
              else (do
                throw (.site heap_ArenaAllocator_allocLocals 90 .outOfBounds))) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
            | .br87 => (do
              let i92 ← Zig.callMC (Zig.checkSliceEnd i81.len i46 p1 0 >>= fun _ => pure (⟨i83, p1⟩ : Zig.Slice))
              let _i94 ← modify (fun s => { s with local93 := i92 })
              let i97 ← pure (((← get).local93).ptr)
              match ← ((do
                let i99 ← pure ((← get).cur_new_node)
                let i100 ← Zig.callRC (Zig.optPtrIsSome i99)
                if i100 then (do
                  let i102 ← Zig.optPayload i99
                  let i103 ← Zig.callMC (Zig.ptrProject i102 (·.add 16))
                  let _i104 ← Zig.store (α := Option (Zig.Ptr)) 8 i103 none
                  let _i105 ← Zig.callC (heap_ArenaAllocator_pushFreeList i12 i102 i102)
                  pure .br98)
                else (do
                  pure .br98)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
              | .br98 => (do
                let i108 ← pure (some i97)
                pure (.ret i108))
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
    | .br25 => (do
      match ← ((do
        match ← ((do
          let i114 ← pure ((← get).local23)
          let i115 ← Zig.callRC (Zig.optPtrIsSome i114)
          if i115 then (do
            let i117 ← Zig.optPayload i114
            pure (.br113 i117))
          else (do
            pure .br112)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
        | .br113 v113 => (do
          match ← ((do
            let i121 ← Zig.callC (heap_ArenaAllocator_Node_beginResize v113)
            let i122 ← Zig.callRC (Zig.optPtrIsSome (i121.map (·.ptr)))
            if i122 then (do
              let i124 ← Zig.optPayload i121
              pure (.br120 i124))
            else (do
              pure .br112)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
          | .br120 v120 => (do
            let _i128 ← modify (fun s => { s with local127 := v120 })
            let i132 ← pure (((← get).local127).len)
            let _i133 ← modify (fun s => { s with size := i132 })
            let i134 ← pure ((← get).local127)
            let i135 ← pure i134.ptr
            let i136 ← Zig.callMC (Zig.ptrProject i135 (·.elem 1 (24 : BitVec 64)))
            let i137 ← pure i134.len
            let i138 ← pure (Zig.le false (24 : BitVec 64) i137)
            match ← ((do
              if i138 then (do
                pure .br139)
              else (do
                throw (.site heap_ArenaAllocator_allocLocals 142 .outOfBounds))) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
            | .br139 => (do
              let i144 ← Zig.sub false i137 (24 : BitVec 64) (safe := false)
              let i145 ← pure i134.len
              let i146 ← pure (Zig.le false i137 i145)
              match ← ((do
                if i146 then (do
                  pure .br147)
                else (do
                  throw (.site heap_ArenaAllocator_allocLocals 150 .outOfBounds))) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
              | .br147 => (do
                let i152 ← Zig.callMC (Zig.checkSliceEnd i134.len (24 : BitVec 64) i144 0 >>= fun _ => pure (⟨i136, i144⟩ : Zig.Slice))
                let _i154 ← modify (fun s => { s with local153 := i152 })
                let i156 ← Zig.callMC (Zig.ptrProject v113 (·.add 8))
                let i157 ← pure (i156)
                let i158 ← Zig.atomicLoadC (n := 64) Zig.AtomicOrder.relaxed 8 i157
                let i160 ← pure (((← get).local153).ptr)
                let i161 ← Zig.callMC (heap_ArenaAllocator_alignedIndex i160 i158 p2)
                let i162 ← Zig.add false (24 : BitVec 64) i161
                let i163 ← Zig.add false i162 p1
                let i164 ← Zig.callRC (mem_alignForward__anon_589277751031 i163 (2 : BitVec 64))
                match ← ((do
                  let i167 ← pure (((← get).local127).len)
                  let i168 ← pure (i164)
                  let i169 ← pure (i167)
                  let i170 ← pure (Zig.le false i168 i169)
                  if i170 then (do
                    let i172 ← pure ((← get).size)
                    let i174 ← pure (((← get).local127).len)
                    let _i175 ← Zig.callC (heap_ArenaAllocator_Node_endResize v113 i172 i174)
                    pure .br22)
                  else (do
                    pure .br165)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                | .br165 => (do
                  match ← ((do
                    let i179 ← pure i12
                    let i180 ← Zig.load (mem_Allocator) 8 i179
                    match ← ((do
                      pure .br181) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                    | .br181 => (do
                      let i183 ← Zig.callMC Zig.returnAddress
                      match ← ((do
                        let i185 ← pure ((i180).vtable)
                        let i186 ← Zig.callMC (Zig.ptrProject i185 (·.add 8))
                        let i187 ← Zig.load (Zig.Ptr) 8 i186
                        let i188 ← pure ((i180).ptr)
                        let i189 ← (if i187 == (⟨some 2, 0⟩ : Zig.Ptr) then Zig.callC (heap_ArenaAllocator_resize i188 v120 mem_Alignment.«8» i164 i183) else if i187 == (⟨some 6, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_resize i188 v120 mem_Alignment.«8» i164 i183) else throw .illegal)
                        pure (.br184 i189)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                      | .br184 v184 => (do
                        if v184 then (do
                          let _i192 ← modify (fun s => { s with size := i164 })
                          match ← ((do
                            let i194 ← Zig.callMC (Zig.ptrProject v113 (·.add 8))
                            let i195 ← Zig.add false i161 p1
                            let i196 ← Zig.cmpxchgC Zig.AtomicOrder.acquire Zig.AtomicOrder.relaxed 8 i194 i158 i195
                            let i197 ← pure ((i196).isNone)
                            if i197 then (do
                              let i200 ← pure (((← get).local127).ptr)
                              let i201 ← pure i200
                              let i202 ← Zig.sub false i164 (0 : BitVec 64) (safe := false)
                              let i203 ← pure (⟨i201, i202⟩ : Zig.Slice)
                              let i204 ← pure i203.ptr
                              let i205 ← Zig.callMC (Zig.ptrProject i204 (·.elem 1 (24 : BitVec 64)))
                              let i206 ← pure i203.len
                              let i207 ← pure (Zig.le false (24 : BitVec 64) i206)
                              match ← ((do
                                if i207 then (do
                                  pure .br208)
                                else (do
                                  throw (.site heap_ArenaAllocator_allocLocals 211 .outOfBounds))) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                              | .br208 => (do
                                let i213 ← Zig.sub false i206 (24 : BitVec 64) (safe := false)
                                let i214 ← pure i203.len
                                let i215 ← pure (Zig.le false i206 i214)
                                match ← ((do
                                  if i215 then (do
                                    pure .br216)
                                  else (do
                                    throw (.site heap_ArenaAllocator_allocLocals 219 .outOfBounds))) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                                | .br216 => (do
                                  let i221 ← Zig.callMC (Zig.checkSliceEnd i203.len (24 : BitVec 64) i213 0 >>= fun _ => pure (⟨i205, i213⟩ : Zig.Slice))
                                  let i222 ← pure i221.ptr
                                  let i223 ← Zig.callMC (Zig.ptrProject i222 (·.elem 1 i161))
                                  let i224 ← Zig.add false i161 p1 (safe := false)
                                  let i225 ← pure i221.len
                                  let i226 ← pure (Zig.le false i224 i225)
                                  match ← ((do
                                    if i226 then (do
                                      pure .br227)
                                    else (do
                                      throw (.site heap_ArenaAllocator_allocLocals 230 .outOfBounds))) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                                  | .br227 => (do
                                    let i232 ← Zig.callMC (Zig.checkSliceEnd i221.len i161 p1 0 >>= fun _ => pure (⟨i223, p1⟩ : Zig.Slice))
                                    let _i234 ← modify (fun s => { s with local233 := i232 })
                                    let i237 ← pure (((← get).local233).ptr)
                                    let i238 ← pure ((← get).size)
                                    let i240 ← pure (((← get).local127).len)
                                    let _i241 ← Zig.callC (heap_ArenaAllocator_Node_endResize v113 i238 i240)
                                    match ← ((do
                                      let i243 ← pure ((← get).cur_new_node)
                                      let i244 ← Zig.callRC (Zig.optPtrIsSome i243)
                                      if i244 then (do
                                        let i246 ← Zig.optPayload i243
                                        let i247 ← Zig.callMC (Zig.ptrProject i246 (·.add 16))
                                        let _i248 ← Zig.store (α := Option (Zig.Ptr)) 8 i247 none
                                        let _i249 ← Zig.callC (heap_ArenaAllocator_pushFreeList i12 i246 i246)
                                        pure .br242)
                                      else (do
                                        pure .br242)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                                    | .br242 => (do
                                      let i252 ← pure (some i237)
                                      pure (.ret i252))
                                    | e => pure e)
                                  | e => pure e)
                                | e => pure e)
                              | e => pure e)
                            else (do
                              pure .br193)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                          | .br193 => (do
                            pure .br178)
                          | e => pure e)
                        else (do
                          pure .br178))
                      | e => pure e)
                    | e => pure e) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                  | .br178 => (do
                    let i257 ← pure ((← get).size)
                    let i259 ← pure (((← get).local127).len)
                    let _i260 ← Zig.callC (heap_ArenaAllocator_Node_endResize v113 i257 i259)
                    pure .br112)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
      | .br112 => (do
        match ← ((do
          match ← ((do
            let i264 ← Zig.callC (heap_ArenaAllocator_stealFreeList i12)
            let i265 ← Zig.callRC (Zig.optPtrIsSome i264)
            if i265 then (do
              let i267 ← Zig.optPayload i264
              pure (.br263 i267))
            else (do
              pure .br262)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
          | .br263 v263 => (do
            match ← ((do
              let _i276 ← modify (fun s => { s with best_fit_prev := none })
              let _i278 ← modify (fun s => { s with best_fit := none })
              let _i280 ← modify (fun s => { s with best_fit_diff := (18446744073709551615 : BitVec 64) })
              let _i282 ← modify (fun s => { s with it_prev := none })
              let i284 ← pure (some v263)
              let _i285 ← modify (fun s => { s with it := i284 })
              match ← ((do
                Zig.loop (heap_ArenaAllocator_alloc.loop287 p1 p2) heap_ArenaAllocator_alloc.again287) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
              | .br286 => (do
                let _i350 ← modify (fun s => { s with local270 := v263 })
                let i351 ← pure ((← get).it_prev)
                let i352 ← Zig.callRC (Zig.optPtrIsSome i351)
                match ← ((do
                  if i352 then (do
                    pure .br353)
                  else (do
                    throw (.site heap_ArenaAllocator_allocLocals 356 .panic))) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                | .br353 => (do
                  let i358 ← Zig.optPayload i351
                  let _i359 ← modify (fun s => { s with local271 := i358 })
                  let i360 ← pure ((← get).best_fit)
                  let i361 ← Zig.callRC (Zig.optPtrIsSome i360)
                  match ← ((do
                    if i361 then (do
                      pure .br362)
                    else (do
                      throw (.site heap_ArenaAllocator_allocLocals 365 .panic))) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                  | .br362 => (do
                    let i367 ← Zig.optPayload i360
                    let _i368 ← modify (fun s => { s with local272 := i367 })
                    let i369 ← pure ((← get).best_fit_prev)
                    let _i370 ← modify (fun s => { s with local273 := i369 })
                    pure .br274)
                  | e => pure e)
                | e => pure e)
              | e => pure e) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
            | .br274 => (do
              match ← ((do
                let i379 ← pure ((← get).local272)
                let i380 ← Zig.callMC (heap_ArenaAllocator_Node_allocatedSliceUnsafe i379)
                let i381 ← pure i380.ptr
                let i382 ← Zig.callMC (Zig.ptrProject i381 (·.elem 1 (24 : BitVec 64)))
                let i383 ← pure i380.len
                let i384 ← pure (Zig.le false (24 : BitVec 64) i383)
                match ← ((do
                  if i384 then (do
                    pure .br385)
                  else (do
                    throw (.site heap_ArenaAllocator_allocLocals 388 .outOfBounds))) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                | .br385 => (do
                  let i390 ← Zig.sub false i383 (24 : BitVec 64) (safe := false)
                  let i391 ← pure i380.len
                  let i392 ← pure (Zig.le false i383 i391)
                  match ← ((do
                    if i392 then (do
                      pure .br393)
                    else (do
                      throw (.site heap_ArenaAllocator_allocLocals 396 .outOfBounds))) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                  | .br393 => (do
                    let i398 ← Zig.callMC (Zig.checkSliceEnd i380.len (24 : BitVec 64) i390 0 >>= fun _ => pure (⟨i382, i390⟩ : Zig.Slice))
                    let _i400 ← modify (fun s => { s with local399 := i398 })
                    let i403 ← pure (((← get).local399).ptr)
                    let i404 ← Zig.callMC (heap_ArenaAllocator_alignedIndex i403 (0 : BitVec 64) p2)
                    let _i405 ← modify (fun s => { s with local376 := i404 })
                    let i406 ← Zig.add false i404 p1
                    let i408 ← pure (((← get).local399).len)
                    let i409 ← pure (i406)
                    let i410 ← pure (i408)
                    let i411 ← pure (Zig.gt false i409 i410)
                    let _i412 ← modify (fun s => { s with local377 := i411 })
                    pure .br378)
                  | e => pure e)
                | e => pure e) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
              | .br378 => (do
                match ← ((do
                  let i417 ← pure ((← get).local377)
                  if i417 then (do
                    let i419 ← pure ((← get).local376)
                    let i420 ← Zig.add false (24 : BitVec 64) i419
                    let i421 ← Zig.add false i420 p1
                    let i422 ← Zig.callRC (mem_alignForward__anon_589277751031 i421 (2 : BitVec 64))
                    match ← ((do
                      let i424 ← pure i12
                      let i425 ← Zig.load (mem_Allocator) 8 i424
                      let i426 ← pure ((← get).local272)
                      let i427 ← Zig.callMC (heap_ArenaAllocator_Node_allocatedSliceUnsafe i426)
                      match ← ((do
                        pure .br428) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                      | .br428 => (do
                        let i430 ← Zig.callMC Zig.returnAddress
                        match ← ((do
                          let i432 ← pure ((i425).vtable)
                          let i433 ← Zig.callMC (Zig.ptrProject i432 (·.add 8))
                          let i434 ← Zig.load (Zig.Ptr) 8 i433
                          let i435 ← pure ((i425).ptr)
                          let i436 ← (if i434 == (⟨some 2, 0⟩ : Zig.Ptr) then Zig.callC (heap_ArenaAllocator_resize i435 i427 mem_Alignment.«8» i422 i430) else if i434 == (⟨some 6, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_resize i435 i427 mem_Alignment.«8» i422 i430) else throw .illegal)
                          pure (.br431 i436)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                        | .br431 v431 => (do
                          if v431 then (do
                            let i439 ← pure ((← get).local272)
                            let i440 ← pure i439
                            let i441 ← Zig.callRC (heap_ArenaAllocator_Node_Size_fromInt i422)
                            let _i442 ← Zig.store (α := heap_ArenaAllocator_Node_Size) 8 i440 i441
                            pure .br423)
                          else (do
                            let i444 ← pure ((← get).local270)
                            let i445 ← pure ((← get).local271)
                            let _i446 ← Zig.callC (heap_ArenaAllocator_pushFreeList i12 i444 i445)
                            pure .br262))
                        | e => pure e)
                      | e => pure e) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                    | .br423 => (do
                      pure .br416)
                    | e => pure e)
                  else (do
                    pure .br416)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                | .br416 => (do
                  let i450 ← pure ((← get).local272)
                  let i451 ← Zig.callMC (heap_ArenaAllocator_Node_allocatedSliceUnsafe i450)
                  let i452 ← pure i451.ptr
                  let i453 ← Zig.callMC (Zig.ptrProject i452 (·.elem 1 (24 : BitVec 64)))
                  let i454 ← pure i451.len
                  let i455 ← pure (Zig.le false (24 : BitVec 64) i454)
                  match ← ((do
                    if i455 then (do
                      pure .br456)
                    else (do
                      throw (.site heap_ArenaAllocator_allocLocals 459 .outOfBounds))) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                  | .br456 => (do
                    let i461 ← Zig.sub false i454 (24 : BitVec 64) (safe := false)
                    let i462 ← pure i451.len
                    let i463 ← pure (Zig.le false i454 i462)
                    match ← ((do
                      if i463 then (do
                        pure .br464)
                      else (do
                        throw (.site heap_ArenaAllocator_allocLocals 467 .outOfBounds))) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                    | .br464 => (do
                      let i469 ← Zig.callMC (Zig.checkSliceEnd i451.len (24 : BitVec 64) i461 0 >>= fun _ => pure (⟨i453, i461⟩ : Zig.Slice))
                      let i470 ← pure ((← get).local272)
                      let i471 ← Zig.callMC (Zig.ptrProject i470 (·.add 16))
                      let i472 ← Zig.load (Option (Zig.Ptr)) 8 i471
                      let i473 ← pure ((← get).local272)
                      let i474 ← Zig.callMC (Zig.ptrProject i473 (·.add 8))
                      let i475 ← pure ((← get).local376)
                      let i476 ← Zig.add false i475 p1
                      let _i477 ← Zig.store (α := BitVec 64) 8 i474 i476
                      let i478 ← pure ((← get).local272)
                      let i479 ← Zig.callMC (Zig.ptrProject i478 (·.add 16))
                      let i480 ← pure ((← get).local23)
                      let _i481 ← Zig.store (α := Option (Zig.Ptr)) 8 i479 i480
                      let i482 ← pure ((← get).local272)
                      let i483 ← Zig.callC (heap_ArenaAllocator_tryPushNode i12 i482)
                      let i484 ← pure (heap_ArenaAllocator_PushResult.tag i483)
                      match i484 with
                      | .success => (do
                        match ← ((do
                          let i489 ← pure ((← get).local273)
                          let i490 ← Zig.callRC (Zig.optPtrIsSome i489)
                          if i490 then (do
                            let i492 ← Zig.optPayload i489
                            let i493 ← Zig.callMC (Zig.ptrProject i492 (·.add 16))
                            let _i494 ← Zig.store (α := Option (Zig.Ptr)) 8 i493 i472
                            pure .br488)
                          else (do
                            pure .br488)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                        | .br488 => (do
                          match ← ((do
                            let i498 ← pure ((← get).local272)
                            let i499 ← pure ((← get).local270)
                            let i500 ← Zig.callMC (Zig.ptrEqAddr i498 i499)
                            if i500 then (do
                              pure (.br497 i472))
                            else (do
                              let i503 ← pure ((← get).local270)
                              ((do
                                let i505 ← pure (some i503)
                                pure (.br497 i505)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit))) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                          | .br497 v497 => (do
                            match ← ((do
                              let i508 ← pure ((← get).local272)
                              let i509 ← pure ((← get).local271)
                              let i510 ← Zig.callMC (Zig.ptrEqAddr i508 i509)
                              if i510 then (do
                                let i512 ← pure ((← get).local273)
                                pure (.br507 i512))
                              else (do
                                let i514 ← pure ((← get).local271)
                                ((do
                                  let i516 ← pure (some i514)
                                  pure (.br507 i516)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit))) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                            | .br507 v507 => (do
                              match ← ((do
                                let i519 ← Zig.callRC (Zig.optPtrIsSome v497)
                                if i519 then (do
                                  let i521 ← Zig.optPayload v497
                                  let i522 ← Zig.callRC (Zig.optPtrIsSome v507)
                                  match ← ((do
                                    if i522 then (do
                                      pure .br523)
                                    else (do
                                      throw (.site heap_ArenaAllocator_allocLocals 526 .panic))) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                                  | .br523 => (do
                                    let i528 ← Zig.optPayload v507
                                    let _i529 ← Zig.callC (heap_ArenaAllocator_pushFreeList i12 i521 i528)
                                    pure .br518)
                                  | e => pure e)
                                else (do
                                  pure .br518)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                              | .br518 => (do
                                let i532 ← pure ((← get).local376)
                                let i533 ← pure i469.ptr
                                let i534 ← Zig.callMC (Zig.ptrProject i533 (·.elem 1 i532))
                                let i535 ← Zig.add false i532 p1 (safe := false)
                                let i536 ← pure i469.len
                                let i537 ← pure (Zig.le false i535 i536)
                                match ← ((do
                                  if i537 then (do
                                    pure .br538)
                                  else (do
                                    throw (.site heap_ArenaAllocator_allocLocals 541 .outOfBounds))) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                                | .br538 => (do
                                  let i543 ← Zig.callMC (Zig.checkSliceEnd i469.len i532 p1 0 >>= fun _ => pure (⟨i534, p1⟩ : Zig.Slice))
                                  let _i545 ← modify (fun s => { s with local544 := i543 })
                                  let i548 ← pure (((← get).local544).ptr)
                                  match ← ((do
                                    let i550 ← pure ((← get).cur_new_node)
                                    let i551 ← Zig.callRC (Zig.optPtrIsSome i550)
                                    if i551 then (do
                                      let i553 ← Zig.optPayload i550
                                      let i554 ← Zig.callMC (Zig.ptrProject i553 (·.add 16))
                                      let _i555 ← Zig.store (α := Option (Zig.Ptr)) 8 i554 none
                                      let _i556 ← Zig.callC (heap_ArenaAllocator_pushFreeList i12 i553 i553)
                                      pure .br549)
                                    else (do
                                      pure .br549)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                                  | .br549 => (do
                                    let i559 ← pure (some i548)
                                    pure (.ret i559))
                                  | e => pure e)
                                | e => pure e)
                              | e => pure e)
                            | e => pure e)
                          | e => pure e)
                        | e => pure e)
                      | .failure => (do
                        let i561 ← Zig.callRC (heap_ArenaAllocator_PushResult.get_failure i483)
                        let i562 ← pure ((← get).local272)
                        let i563 ← Zig.callMC (Zig.ptrProject i562 (·.add 16))
                        let _i564 ← Zig.store (α := Option (Zig.Ptr)) 8 i563 i472
                        let i565 ← pure ((← get).local270)
                        let i566 ← pure ((← get).local271)
                        let _i567 ← Zig.callC (heap_ArenaAllocator_pushFreeList i12 i565 i566)
                        let _i568 ← modify (fun s => { s with cur_first_node := i561 })
                        pure .br22))
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
        | .br262 => (do
          match ← ((do
            match ← ((do
              let i572 ← pure ((← get).cur_new_node)
              let i573 ← Zig.callRC (Zig.optPtrIsSome i572)
              if i573 then (do
                let i575 ← Zig.optPayload i572
                pure (.br570 i575))
              else (do
                pure .br571)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
            | .br571 => (do
              match ← ((do
                let i579 ← Zig.callRC (mem_Alignment_toByteUnits p2)
                let i580 ← Zig.add false (24 : BitVec 64) i579
                let i581 ← Zig.add false i580 p1
                let i582 ← pure ((← get).local24)
                let i583 ← Zig.add false i582 i581
                let i584 ← Zig.add false i583 (16 : BitVec 64)
                let i585 ← Zig.divTrunc false i584 (2 : BitVec 64)
                let i586 ← Zig.add false i584 i585
                let i587 ← Zig.callRC (mem_alignForward__anon_589277751031 i586 (2 : BitVec 64))
                let i588 ← Zig.callRC (heap_ArenaAllocator_Node_Size_fromInt i587)
                pure (.br578 i588)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
              | .br578 v578 => (do
                match ← ((do
                  let i591 ← pure i12
                  let i592 ← Zig.load (mem_Allocator) 8 i591
                  let i593 ← Zig.callRC (heap_ArenaAllocator_Node_Size_toInt v578)
                  match ← ((do
                    pure .br594) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                  | .br594 => (do
                    let i596 ← Zig.callMC Zig.returnAddress
                    match ← ((do
                      let i598 ← pure ((i592).vtable)
                      let i599 ← pure i598
                      let i600 ← Zig.load (Zig.Ptr) 8 i599
                      let i601 ← pure ((i592).ptr)
                      let i602 ← (if i600 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callC (heap_ArenaAllocator_alloc i601 i593 mem_Alignment.«8» i596) else if i600 == (⟨some 5, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_alloc i601 i593 mem_Alignment.«8» i596) else throw .illegal)
                      pure (.br597 i602)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                    | .br597 v597 => (do
                      let i604 ← Zig.callRC (Zig.optPtrIsSome v597)
                      if i604 then (do
                        let i606 ← Zig.optPayload v597
                        pure (.br590 i606))
                      else (do
                        match ← ((do
                          let i609 ← pure ((← get).cur_new_node)
                          let i610 ← Zig.callRC (Zig.optPtrIsSome i609)
                          if i610 then (do
                            let i612 ← Zig.optPayload i609
                            let i613 ← Zig.callMC (Zig.ptrProject i612 (·.add 16))
                            let _i614 ← Zig.store (α := Option (Zig.Ptr)) 8 i613 none
                            let _i615 ← Zig.callC (heap_ArenaAllocator_pushFreeList i12 i612 i612)
                            pure .br608)
                          else (do
                            pure .br608)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                        | .br608 => (do
                          pure (.ret none))
                        | e => pure e))
                    | e => pure e)
                  | e => pure e) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                | .br590 v590 => (do
                  let i619 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr v590)))
                  let i620 ← pure (i619 &&& (7 : BitVec 64))
                  let i621 ← pure (i620 == (0 : BitVec 64))
                  match ← ((do
                    if i621 then (do
                      pure .br622)
                    else (do
                      throw (.site heap_ArenaAllocator_allocLocals 625 .panic))) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                  | .br622 => (do
                    let i627 ← Zig.callMC (Zig.checkAlign 8 v590 >>= fun _ => pure v590)
                    let i628 ← pure i627
                    let _i629 ← Zig.store (α := heap_ArenaAllocator_Node_Size) 8 i628 v578
                    let i630 ← Zig.callMC (Zig.ptrProject i627 (·.add 8))
                    let _i631 ← Zig.storeUndef (BitVec 64) 8 i630
                    let i632 ← Zig.callMC (Zig.ptrProject i627 (·.add 16))
                    let _i633 ← Zig.storeUndef (Option (Zig.Ptr)) 8 i632
                    let i634 ← pure (some i627)
                    let _i635 ← modify (fun s => { s with cur_new_node := i634 })
                    pure (.br570 i627))
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
          | .br570 v570 => (do
            let i637 ← Zig.callMC (heap_ArenaAllocator_Node_allocatedSliceUnsafe v570)
            let i638 ← pure i637.ptr
            let i639 ← Zig.callMC (Zig.ptrProject i638 (·.elem 1 (24 : BitVec 64)))
            let i640 ← pure i637.len
            let i641 ← pure (Zig.le false (24 : BitVec 64) i640)
            match ← ((do
              if i641 then (do
                pure .br642)
              else (do
                throw (.site heap_ArenaAllocator_allocLocals 645 .outOfBounds))) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
            | .br642 => (do
              let i647 ← Zig.sub false i640 (24 : BitVec 64) (safe := false)
              let i648 ← pure i637.len
              let i649 ← pure (Zig.le false i640 i648)
              match ← ((do
                if i649 then (do
                  pure .br650)
                else (do
                  throw (.site heap_ArenaAllocator_allocLocals 653 .outOfBounds))) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
              | .br650 => (do
                let i655 ← Zig.callMC (Zig.checkSliceEnd i637.len (24 : BitVec 64) i647 0 >>= fun _ => pure (⟨i639, i647⟩ : Zig.Slice))
                let _i657 ← modify (fun s => { s with local656 := i655 })
                let i660 ← pure (((← get).local656).ptr)
                let i661 ← Zig.callMC (heap_ArenaAllocator_alignedIndex i660 (0 : BitVec 64) p2)
                let i662 ← pure v570
                let i663 ← Zig.load (heap_ArenaAllocator_Node_Size) 8 i662
                let i664 ← Zig.callRC (heap_ArenaAllocator_Node_Size_toInt i663)
                let i665 ← Zig.add false (24 : BitVec 64) i661
                let i666 ← Zig.add false i665 p1
                let i667 ← pure (i664)
                let i668 ← pure (i666)
                let i669 ← pure (Zig.ge false i667 i668)
                let _i670 ← Zig.callRC (debug_assert i669)
                let i671 ← Zig.callMC (Zig.ptrProject v570 (·.add 8))
                let i672 ← Zig.add false i661 p1
                let _i673 ← Zig.store (α := BitVec 64) 8 i671 i672
                let i674 ← Zig.callMC (Zig.ptrProject v570 (·.add 16))
                let i675 ← pure ((← get).local23)
                let _i676 ← Zig.store (α := Option (Zig.Ptr)) 8 i674 i675
                let i677 ← Zig.callC (heap_ArenaAllocator_tryPushNode i12 v570)
                let i678 ← pure (heap_ArenaAllocator_PushResult.tag i677)
                match ← ((do
                  match i678 with
                  | .success => (do
                    let _i683 ← modify (fun s => { s with cur_new_node := none })
                    let i684 ← pure ((← get).local656)
                    let i685 ← pure i684.ptr
                    let i686 ← Zig.callMC (Zig.ptrProject i685 (·.elem 1 i661))
                    let i687 ← Zig.add false i661 p1 (safe := false)
                    let i688 ← pure i684.len
                    let i689 ← pure (Zig.le false i687 i688)
                    match ← ((do
                      if i689 then (do
                        pure .br690)
                      else (do
                        throw (.site heap_ArenaAllocator_allocLocals 693 .outOfBounds))) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                    | .br690 => (do
                      let i695 ← Zig.callMC (Zig.checkSliceEnd i684.len i661 p1 0 >>= fun _ => pure (⟨i686, p1⟩ : Zig.Slice))
                      let _i697 ← modify (fun s => { s with local696 := i695 })
                      let i700 ← pure (((← get).local696).ptr)
                      match ← ((do
                        let i702 ← pure ((← get).cur_new_node)
                        let i703 ← Zig.callRC (Zig.optPtrIsSome i702)
                        if i703 then (do
                          let i705 ← Zig.optPayload i702
                          let i706 ← Zig.callMC (Zig.ptrProject i705 (·.add 16))
                          let _i707 ← Zig.store (α := Option (Zig.Ptr)) 8 i706 none
                          let _i708 ← Zig.callC (heap_ArenaAllocator_pushFreeList i12 i705 i705)
                          pure .br701)
                        else (do
                          pure .br701)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                      | .br701 => (do
                        let i711 ← pure (some i700)
                        pure (.ret i711))
                      | e => pure e)
                    | e => pure e)
                  | .failure => (do
                    let i713 ← Zig.callRC (heap_ArenaAllocator_PushResult.get_failure i677)
                    let _i714 ← modify (fun s => { s with cur_first_node := i713 })
                    pure .br679)) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
                | .br679 => (do
                  pure .br22)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt heap_ArenaAllocator_allocLocals heap_ArenaAllocator_allocExit) with
  | .br22 => (do
    pure .rep21)
  | e => pure e
partial_fixpoint

end

attribute [zig_run] heap_ArenaAllocator_alloc.loop287 heap_ArenaAllocator_alloc.eq_def heap_ArenaAllocator_alloc.loop21.eq_def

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
          let i15 ← (if i13 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callC (heap_ArenaAllocator_alloc i14 p1 mem_Alignment.«1» p2) else if i13 == (⟨some 5, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_alloc i14 p1 mem_Alignment.«1» p2) else throw .illegal)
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

structure heap_ArenaAllocator_freeLocals where
  local4 : Zig.Slice
  deriving Inhabited

inductive heap_ArenaAllocator_freeExit where
  | ret
  | br10
  | br23
  | br34

def heap_ArenaAllocator_free (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i5 ← modify (fun s => { s with local4 := p1 })
    let i7 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i8 ← pure (i7 &&& (7 : BitVec 64))
    let i9 ← pure (i8 == (0 : BitVec 64))
    match ← ((do
      if i9 then (do
        pure .br10)
      else (do
        throw (.site heap_ArenaAllocator_freeLocals 13 .panic))) : Zig.CM Tgt heap_ArenaAllocator_freeLocals heap_ArenaAllocator_freeExit) with
    | .br10 => (do
      let i15 ← Zig.callMC (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      let i17 ← pure (((← get).local4).len)
      let i18 ← pure (i17)
      let i19 ← pure (Zig.gt false i18 (0 : BitVec 64))
      let _i20 ← Zig.callRC (debug_assert i19)
      let i21 ← Zig.callC (heap_ArenaAllocator_loadFirstNode i15)
      let i22 ← Zig.callRC (Zig.optPtrIsSome i21)
      match ← ((do
        if i22 then (do
          pure .br23)
        else (do
          throw (.site heap_ArenaAllocator_freeLocals 26 .panic))) : Zig.CM Tgt heap_ArenaAllocator_freeLocals heap_ArenaAllocator_freeExit) with
      | .br23 => (do
        let i28 ← Zig.optPayload i21
        let i29 ← pure (i28)
        let i30 ← Zig.callMC (Zig.ptrProject i29 (·.elem 1 (24 : BitVec 64)))
        let i31 ← Zig.callMC (Zig.ptrProject i28 (·.add 8))
        let i32 ← pure (i31)
        let i33 ← Zig.atomicLoadC (n := 64) Zig.AtomicOrder.relaxed 8 i32
        match ← ((do
          let i35 ← Zig.callMC (Zig.ptrProject i30 (·.elem 1 i33))
          let i37 ← pure (((← get).local4).ptr)
          let i39 ← pure (((← get).local4).len)
          let i40 ← Zig.callMC (Zig.ptrProject i37 (·.elem 1 i39))
          let i41 ← Zig.callMC (do pure (!(← Zig.ptrEqAddr i35 i40)))
          if i41 then (do
            pure .ret)
          else (do
            pure .br34)) : Zig.CM Tgt heap_ArenaAllocator_freeLocals heap_ArenaAllocator_freeExit) with
        | .br34 => (do
          let i46 ← pure (((← get).local4).len)
          let i47 ← Zig.sub false i33 i46
          let i48 ← Zig.callMC (Zig.ptrProject i30 (·.elem 1 i47))
          let i50 ← pure (((← get).local4).ptr)
          let i51 ← Zig.callMC (Zig.ptrEqAddr i48 i50)
          let _i52 ← Zig.callRC (debug_assert i51)
          let i53 ← Zig.callMC (Zig.ptrProject i28 (·.add 8))
          let _i54 ← Zig.cmpxchgC Zig.AtomicOrder.release Zig.AtomicOrder.relaxed 8 i53 i33 i47
          pure .ret)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt heap_ArenaAllocator_freeLocals heap_ArenaAllocator_freeExit).run' (default : heap_ArenaAllocator_freeLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] heap_ArenaAllocator_free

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

structure heap_ArenaAllocator_deinitLocals where
  local1 : BitVec 64
  it : Option (Zig.Ptr)
  deriving Inhabited

inductive heap_ArenaAllocator_deinitExit where
  | ret
  | br30
  | br33
  | br20
  | br18
  | br11
  | br8
  | rep19
  | rep9

def heap_ArenaAllocator_deinit.again19 : heap_ArenaAllocator_deinitExit → Bool
  | .rep19 => true
  | _ => false

def heap_ArenaAllocator_deinit.again9 : heap_ArenaAllocator_deinitExit → Bool
  | .rep9 => true
  | _ => false

def heap_ArenaAllocator_deinit.loop19 (p0 : heap_ArenaAllocator) : Zig.CM Tgt heap_ArenaAllocator_deinitLocals heap_ArenaAllocator_deinitExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i21 ← pure ((← get).it)
    let i22 ← Zig.callRC (Zig.optPtrIsSome i21)
    if i22 then (do
      let i24 ← Zig.optPayload i21
      let i25 ← Zig.callMC (Zig.ptrProject i24 (·.add 16))
      let i26 ← Zig.load (Option (Zig.Ptr)) 8 i25
      let _i27 ← modify (fun s => { s with it := i26 })
      let i28 ← pure ((p0).child_allocator)
      let i29 ← Zig.callMC (heap_ArenaAllocator_Node_allocatedSliceUnsafe i24)
      match ← ((do
        pure .br30) : Zig.CM Tgt heap_ArenaAllocator_deinitLocals heap_ArenaAllocator_deinitExit) with
      | .br30 => (do
        let i32 ← Zig.callMC Zig.returnAddress
        match ← ((do
          let i34 ← pure ((i28).vtable)
          let i35 ← Zig.callMC (Zig.ptrProject i34 (·.add 24))
          let i36 ← Zig.load (Zig.Ptr) 8 i35
          let i37 ← pure ((i28).ptr)
          let _i38 ← (if i36 == (⟨some 4, 0⟩ : Zig.Ptr) then Zig.callC (heap_ArenaAllocator_free i37 i29 mem_Alignment.«8» i32) else if i36 == (⟨some 8, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_free i37 i29 mem_Alignment.«8» i32) else throw .illegal)
          pure .br33) : Zig.CM Tgt heap_ArenaAllocator_deinitLocals heap_ArenaAllocator_deinitExit) with
        | .br33 => (do
          pure .br20)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br18)) : Zig.CM Tgt heap_ArenaAllocator_deinitLocals heap_ArenaAllocator_deinitExit) with
  | .br20 => (do
    pure .rep19)
  | e => pure e

def heap_ArenaAllocator_deinit.loop9 (p0 : heap_ArenaAllocator) (i7 : Vector (Option (Zig.Ptr)) 2) : Zig.CM Tgt heap_ArenaAllocator_deinitLocals heap_ArenaAllocator_deinitExit := do
  Zig.callMC Zig.tick
  let i10 ← pure ((← get).local1)
  match ← ((do
    let i12 ← pure (i10)
    let i13 ← pure (Zig.lt false i12 (2 : BitVec 64))
    if i13 then (do
      let i15 ← Zig.callRC (Zig.vindex i7 i10)
      let _i17 ← modify (fun s => { s with it := i15 })
      match ← ((do
        Zig.loop (heap_ArenaAllocator_deinit.loop19 p0) heap_ArenaAllocator_deinit.again19) : Zig.CM Tgt heap_ArenaAllocator_deinitLocals heap_ArenaAllocator_deinitExit) with
      | .br18 => (do
        pure .br11)
      | e => pure e)
    else (do
      pure .br8)) : Zig.CM Tgt heap_ArenaAllocator_deinitLocals heap_ArenaAllocator_deinitExit) with
  | .br11 => (do
    let i45 ← Zig.add false i10 (1 : BitVec 64) (safe := false)
    let _i46 ← modify (fun s => { s with local1 := i45 })
    pure .rep9)
  | e => pure e

def heap_ArenaAllocator_deinit (p0 : heap_ArenaAllocator) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := (0 : BitVec 64) })
    let i3 ← pure ((p0).state)
    let i4 ← pure ((i3).used_list)
    let i5 ← pure ((p0).state)
    let i6 ← pure ((i5).free_list)
    let i7 ← pure (#v[i4, i6] : Vector (Option (Zig.Ptr)) 2)
    match ← ((do
      Zig.loop (heap_ArenaAllocator_deinit.loop9 p0 i7) heap_ArenaAllocator_deinit.again9) : Zig.CM Tgt heap_ArenaAllocator_deinitLocals heap_ArenaAllocator_deinitExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt heap_ArenaAllocator_deinitLocals heap_ArenaAllocator_deinitExit).run' (default : heap_ArenaAllocator_deinitLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] heap_ArenaAllocator_deinit.loop19 heap_ArenaAllocator_deinit.loop9 heap_ArenaAllocator_deinit

structure patternLocals where
  deriving Inhabited

inductive patternExit where
  | ret (v : BitVec 8)

def pattern (p0 : BitVec 64) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← pure (Zig.mulWrap p0 (31 : BitVec 64))
    let i2 ← pure (Zig.addWrap i1 (7 : BitVec 64))
    let i3 ← pure (Zig.trunc 8 i2)
    pure (.ret i3)) : Zig.M patternLocals patternExit).run' (default : patternLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] pattern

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
        let _i20 ← (if i18 == (⟨some 4, 0⟩ : Zig.Ptr) then Zig.callC (heap_ArenaAllocator_free i19 i3 i13 i14) else if i18 == (⟨some 8, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_free i19 i3 i13 i14) else throw .illegal)
        pure .br15) : Zig.CM Tgt mem_Allocator_free__anon_1e60e7ef40f5Locals mem_Allocator_free__anon_1e60e7ef40f5Exit) with
      | .br15 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_free__anon_1e60e7ef40f5Locals mem_Allocator_free__anon_1e60e7ef40f5Exit).run' (default : mem_Allocator_free__anon_1e60e7ef40f5Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] mem_Allocator_free__anon_1e60e7ef40f5

structure heap_ArenaAllocator_remapLocals where
  local5 : Zig.Slice
  deriving Inhabited

inductive heap_ArenaAllocator_remapExit where
  | ret (v : Option (Zig.Ptr))
  | br8 (v : Option (Zig.Ptr))

def heap_ArenaAllocator_remap (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) (p4 : BitVec 64) : Zig.ConcM Tgt (Option (Zig.Ptr)) := do
  let e ← ((do
    let _i6 ← modify (fun s => { s with local5 := p1 })
    match ← ((do
      let i9 ← Zig.callC (heap_ArenaAllocator_resize p0 p1 p2 p3 p4)
      if i9 then (do
        let i12 ← pure (((← get).local5).ptr)
        let i13 ← pure (some i12)
        pure (.br8 i13))
      else (do
        pure (.br8 none))) : Zig.CM Tgt heap_ArenaAllocator_remapLocals heap_ArenaAllocator_remapExit) with
    | .br8 v8 => (do
      pure (.ret v8))
    | e => pure e) : Zig.CM Tgt heap_ArenaAllocator_remapLocals heap_ArenaAllocator_remapExit).run' (default : heap_ArenaAllocator_remapLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] heap_ArenaAllocator_remap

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

structure mem_Allocator_remap__anon_e29e4a94db2bLocals where
  deriving Inhabited

inductive mem_Allocator_remap__anon_e29e4a94db2bExit where
  | ret (v : Option (Zig.Slice))
  | br3
  | br16
  | br25 (v : BitVec 64)
  | br36 (v : Option (Zig.Ptr))
  | br33 (v : Zig.Ptr)

def mem_Allocator_remap__anon_e29e4a94db2b (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Option (Zig.Slice)) := do
  let e ← ((do
    match ← ((do
      let i4 ← pure (p2)
      let i5 ← pure (i4 == (0 : BitVec 64))
      if i5 then (do
        let _i7 ← Zig.callC (mem_Allocator_free__anon_1e60e7ef40f5 p0 p1)
        let i8 ← pure p1.ptr
        let i9 ← pure i8
        let i10 ← pure (i9)
        let _i11 ← pure p1.len
        let i12 ← pure (⟨i10, (0 : BitVec 64)⟩ : Zig.Slice)
        let i13 ← pure (some i12)
        pure (.ret i13))
      else (do
        pure .br3)) : Zig.CM Tgt mem_Allocator_remap__anon_e29e4a94db2bLocals mem_Allocator_remap__anon_e29e4a94db2bExit) with
    | .br3 => (do
      match ← ((do
        let i17 ← pure p1.len
        let i18 ← pure (i17)
        let i19 ← pure (i18 == (0 : BitVec 64))
        if i19 then (do
          pure (.ret none))
        else (do
          pure .br16)) : Zig.CM Tgt mem_Allocator_remap__anon_e29e4a94db2bLocals mem_Allocator_remap__anon_e29e4a94db2bExit) with
      | .br16 => (do
        let i23 ← Zig.callMC (mem_absorbSentinel__anon_7342b53a30ed p1)
        let i24 ← pure (i23)
        match ← ((do
          let i26 ← Zig.callRC (math_mul__anon_44faaf286c79 (1 : BitVec 64) p2)
          let i27 ← pure (Zig.isNonErr i26)
          if i27 then (do
            let i29 ← Zig.callRC (Zig.unwrapPayload i26)
            pure (.br25 i29))
          else (do
            let _i31 ← Zig.callRC (Zig.unwrapErr i26)
            pure (.ret none))) : Zig.CM Tgt mem_Allocator_remap__anon_e29e4a94db2bLocals mem_Allocator_remap__anon_e29e4a94db2bExit) with
        | .br25 v25 => (do
          match ← ((do
            let i34 ← Zig.callRC (mem_Alignment_fromByteUnits (1 : BitVec 64))
            let i35 ← Zig.callMC Zig.returnAddress
            match ← ((do
              let i37 ← pure ((p0).vtable)
              let i38 ← Zig.callMC (Zig.ptrProject i37 (·.add 16))
              let i39 ← Zig.load (Zig.Ptr) 8 i38
              let i40 ← pure ((p0).ptr)
              let i41 ← (if i39 == (⟨some 3, 0⟩ : Zig.Ptr) then Zig.callC (heap_ArenaAllocator_remap i40 i24 i34 v25 i35) else if i39 == (⟨some 7, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_remap i40 i24 i34 v25 i35) else throw .illegal)
              pure (.br36 i41)) : Zig.CM Tgt mem_Allocator_remap__anon_e29e4a94db2bLocals mem_Allocator_remap__anon_e29e4a94db2bExit) with
            | .br36 v36 => (do
              let i43 ← Zig.callRC (Zig.optPtrIsSome v36)
              if i43 then (do
                let i45 ← Zig.optPayload v36
                pure (.br33 i45))
              else (do
                pure (.ret none)))
            | e => pure e) : Zig.CM Tgt mem_Allocator_remap__anon_e29e4a94db2bLocals mem_Allocator_remap__anon_e29e4a94db2bExit) with
          | .br33 v33 => (do
            let i48 ← pure v33
            let i49 ← Zig.sub false v25 (0 : BitVec 64) (safe := false)
            let i50 ← pure (⟨i48, i49⟩ : Zig.Slice)
            let i51 ← pure (some i50)
            pure (.ret i51))
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt mem_Allocator_remap__anon_e29e4a94db2bLocals mem_Allocator_remap__anon_e29e4a94db2bExit).run' (default : mem_Allocator_remap__anon_e29e4a94db2bLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mem_Allocator_remap__anon_e29e4a94db2b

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

def mem_Allocator_reallocAdvanced__anon_0df1ef68623e (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) (p3 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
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
              let i50 ← (if i48 == (⟨some 3, 0⟩ : Zig.Ptr) then Zig.callC (heap_ArenaAllocator_remap i49 i34 i44 v35 p3) else if i48 == (⟨some 7, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_remap i49 i34 i44 v35 p3) else throw .illegal)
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
                let i69 ← (if i67 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callC (heap_ArenaAllocator_alloc i68 v35 i63 p3) else if i67 == (⟨some 5, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_alloc i68 v35 i63 p3) else throw .illegal)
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
                      let _i125 ← (if i123 == (⟨some 4, 0⟩ : Zig.Ptr) then Zig.callC (heap_ArenaAllocator_free i124 i34 i119 p3) else if i123 == (⟨some 8, 0⟩ : Zig.Ptr) then Zig.callMC (heap_FixedBufferAllocator_free i124 i34 i119 p3) else throw .illegal)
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

def mem_Allocator_realloc__anon_af0c43114565 (p0 : mem_Allocator) (p1 : Zig.Slice) (p2 : BitVec 64) : Zig.ConcM Tgt (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    let i3 ← Zig.callMC Zig.returnAddress
    let i4 ← Zig.callC (mem_Allocator_reallocAdvanced__anon_0df1ef68623e p0 p1 p2 i3)
    pure (.ret i4)) : Zig.CM Tgt mem_Allocator_realloc__anon_af0c43114565Locals mem_Allocator_realloc__anon_af0c43114565Exit).run' (default : mem_Allocator_realloc__anon_af0c43114565Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] mem_Allocator_realloc__anon_af0c43114565

structure keptLocals where
  local1 : BitVec 64
  deriving Inhabited

inductive keptExit where
  | ret (v : Bool)
  | br13
  | br7
  | br4
  | rep5

def kept.again5 : keptExit → Bool
  | .rep5 => true
  | _ => false

def kept.loop5 (p0 : Array (BitVec 8)) (i3 : BitVec 64) : Zig.M keptLocals keptExit := do
  let i6 ← pure ((← get).local1)
  match ← ((do
    let i8 ← pure (i6)
    let i9 ← pure (i3)
    let i10 ← pure (Zig.lt false i8 i9)
    if i10 then (do
      let i12 ← Zig.call (Zig.index p0 i6)
      match ← ((do
        let i14 ← Zig.call (pattern i6)
        let i15 ← pure (i12 != i14)
        if i15 then (do
          pure (.ret false))
        else (do
          pure .br13)) : Zig.M keptLocals keptExit) with
      | .br13 => (do
        pure .br7)
      | e => pure e)
    else (do
      pure .br4)) : Zig.M keptLocals keptExit) with
  | .br7 => (do
    let i21 ← Zig.add false i6 (1 : BitVec 64) (safe := false)
    let _i22 ← modify (fun s => { s with local1 := i21 })
    pure .rep5)
  | e => pure e

def kept (p0 : Array (BitVec 8)) : Zig.Result (Bool) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := (0 : BitVec 64) })
    let i3 ← pure (Zig.len p0)
    match ← ((do
      Zig.loop (kept.loop5 p0 i3) kept.again5) : Zig.M keptLocals keptExit) with
    | .br4 => (do
      pure (.ret true))
    | e => pure e) : Zig.M keptLocals keptExit).run' (default : keptLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] kept.loop5 kept

structure arena_growLocals where
  fba : Zig.Ptr
  arena : Zig.Ptr
  local24 : Zig.Slice
  local27 : BitVec 64
  r : BitVec 64
  local83 : Zig.Slice
  same : Bool
  local172 : BitVec 64
  deriving Inhabited

inductive arena_growExit where
  | ret (v : BitVec 64)
  | br14 (v : Zig.Slice)
  | br33
  | br30
  | br48 (v : Zig.Slice)
  | br46 (v : Zig.Slice)
  | br62 (v : Option (Zig.Slice))
  | br67 (v : Option (Zig.Slice))
  | br89
  | br116
  | br105
  | br134
  | br146
  | br141
  | br79
  | br160
  | br184
  | br178
  | br175
  | br195
  | rep31
  | rep176

def arena_grow.again176 : arena_growExit → Bool
  | .rep176 => true
  | _ => false

def arena_grow.again31 : arena_growExit → Bool
  | .rep31 => true
  | _ => false

def arena_grow.loop176 (i46 : Zig.Slice) (i174 : BitVec 64) : Zig.CM Tgt arena_growLocals arena_growExit := do
  Zig.callMC Zig.tick
  let i177 ← pure ((← get).local172)
  match ← ((do
    let i179 ← pure (i177)
    let i180 ← pure (i174)
    let i181 ← pure (Zig.lt false i179 i180)
    if i181 then (do
      let i183 ← Zig.callMC (Zig.checkIndex i46.len i177 >>= fun _ => Zig.load (BitVec 8) 1 (i46.ptr.elem 1 i177))
      match ← ((do
        let i185 ← pure (i183 != (90 : BitVec 8))
        if i185 then (do
          let _i187 ← modify (fun s => { s with same := false })
          pure .br184)
        else (do
          pure .br184)) : Zig.CM Tgt arena_growLocals arena_growExit) with
      | .br184 => (do
        pure .br178)
      | e => pure e)
    else (do
      pure .br175)) : Zig.CM Tgt arena_growLocals arena_growExit) with
  | .br178 => (do
    let i192 ← Zig.add false i177 (1 : BitVec 64) (safe := false)
    let _i193 ← modify (fun s => { s with local172 := i192 })
    pure .rep176)
  | e => pure e

def arena_grow.loop31 (i14 : Zig.Slice) (i29 : BitVec 64) : Zig.CM Tgt arena_growLocals arena_growExit := do
  Zig.callMC Zig.tick
  let i32 ← pure ((← get).local27)
  match ← ((do
    let i34 ← pure (i32)
    let i35 ← pure (i29)
    let i36 ← pure (Zig.lt false i34 i35)
    if i36 then (do
      let i38 ← Zig.callMC (Zig.checkIndex i14.len i32) >>= fun _ => Zig.callMC (Zig.ptrProject i14.ptr (·.elem 1 i32))
      let i39 ← Zig.callRC (pattern i32)
      let _i40 ← Zig.store (α := BitVec 8) 1 i38 i39
      pure .br33)
    else (do
      pure .br30)) : Zig.CM Tgt arena_growLocals arena_growExit) with
  | .br33 => (do
    let i43 ← Zig.add false i32 (1 : BitVec 64) (safe := false)
    let _i44 ← modify (fun s => { s with local27 := i43 })
    pure .rep31)
  | e => pure e

def arena_grow (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 8) (p3 : Bool) : Zig.ConcM Tgt (BitVec 64) := do
  let s4 ← Zig.allocStack 24 8
  let s9 ← Zig.allocStack 32 8
  let e ← ((do
    let i4 ← pure (← get).fba
    let i5 ← Zig.callMC (mem_asBytes__anon_2d4f0a141bb5 (⟨some 0, 0⟩ : Zig.Ptr))
    let i6 ← pure (⟨i5, (4096 : BitVec 64)⟩ : Zig.Slice)
    let i7 ← Zig.callMC (heap_FixedBufferAllocator_init i6)
    let _i8 ← Zig.store (α := heap_FixedBufferAllocator) 8 i4 i7
    let i9 ← pure (← get).arena
    let i10 ← Zig.callMC (heap_FixedBufferAllocator_allocator i4)
    let i11 ← Zig.callMC (heap_ArenaAllocator_init i10)
    let _i12 ← Zig.store (α := heap_ArenaAllocator) 8 i9 i11
    let i13 ← Zig.callMC (heap_ArenaAllocator_allocator i9)
    match ← ((do
      let i15 ← Zig.callC (mem_Allocator_alloc__anon_a8254a5f2b74 i13 p0)
      let i16 ← pure (Zig.isNonErr i15)
      if i16 then (do
        let i18 ← Zig.callRC (Zig.unwrapPayload i15)
        pure (.br14 i18))
      else (do
        let _i20 ← Zig.callRC (Zig.unwrapErr i15)
        let i21 ← Zig.load (heap_ArenaAllocator) 8 i9
        let _i22 ← Zig.callC (heap_ArenaAllocator_deinit i21)
        pure (.ret (32 : BitVec 64)))) : Zig.CM Tgt arena_growLocals arena_growExit) with
    | .br14 v14 => (do
      let _i25 ← modify (fun s => { s with local24 := v14 })
      let _i28 ← modify (fun s => { s with local27 := (0 : BitVec 64) })
      let i29 ← pure v14.len
      match ← ((do
        Zig.loop (arena_grow.loop31 v14 i29) arena_grow.again31) : Zig.CM Tgt arena_growLocals arena_growExit) with
      | .br30 => (do
        match ← ((do
          if p3 then (do
            match ← ((do
              let i49 ← Zig.callC (mem_Allocator_alloc__anon_a8254a5f2b74 i13 (8 : BitVec 64))
              let i50 ← pure (Zig.isNonErr i49)
              if i50 then (do
                let i52 ← Zig.callRC (Zig.unwrapPayload i49)
                pure (.br48 i52))
              else (do
                let _i54 ← Zig.callRC (Zig.unwrapErr i49)
                let i55 ← Zig.load (heap_ArenaAllocator) 8 i9
                let _i56 ← Zig.callC (heap_ArenaAllocator_deinit i55)
                pure (.ret (32 : BitVec 64)))) : Zig.CM Tgt arena_growLocals arena_growExit) with
            | .br48 v48 => (do
              pure (.br46 v48))
            | e => pure e)
          else (do
            pure (.br46 (⟨(⟨some 9, 0⟩ : Zig.Ptr), (0 : BitVec 64)⟩ : Zig.Slice)))) : Zig.CM Tgt arena_growLocals arena_growExit) with
        | .br46 v46 => (do
          let _i60 ← pure v46.len
          let _i61 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 v46.ptr v46.len (some (90 : BitVec 8)))
          match ← ((do
            let i63 ← pure (p2 == (0 : BitVec 8))
            if i63 then (do
              let i65 ← Zig.callC (mem_Allocator_remap__anon_e29e4a94db2b i13 v14 p1)
              pure (.br62 i65))
            else (do
              match ← ((do
                let i68 ← Zig.callC (mem_Allocator_realloc__anon_af0c43114565 i13 v14 p1)
                let i69 ← pure (Zig.isNonErr i68)
                if i69 then (do
                  let i71 ← Zig.callRC (Zig.unwrapPayload i68)
                  let i72 ← pure (some i71)
                  pure (.br67 i72))
                else (do
                  let _i74 ← Zig.callRC (Zig.unwrapErr i68)
                  pure (.br67 none))) : Zig.CM Tgt arena_growLocals arena_growExit) with
              | .br67 v67 => (do
                pure (.br62 v67))
              | e => pure e)) : Zig.CM Tgt arena_growLocals arena_growExit) with
          | .br62 v62 => (do
            let _i78 ← modify (fun s => { s with r := (0 : BitVec 64) })
            match ← ((do
              let i80 ← Zig.callRC (Zig.optPtrIsSome (v62.map (·.ptr)))
              if i80 then (do
                let i82 ← Zig.optPayload v62
                let _i84 ← modify (fun s => { s with local83 := i82 })
                let i86 ← pure ((← get).r)
                let i87 ← pure (i86 ||| (1 : BitVec 64))
                let _i88 ← modify (fun s => { s with r := i87 })
                match ← ((do
                  let i91 ← pure (((← get).local83).ptr)
                  let i92 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i91)))
                  let i94 ← pure (((← get).local24).ptr)
                  let i95 ← Zig.callMC (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i94)))
                  let i96 ← pure (i92)
                  let i97 ← pure (i95)
                  let i98 ← pure (i96 != i97)
                  if i98 then (do
                    let i100 ← pure ((← get).r)
                    let i101 ← pure (i100 ||| (2 : BitVec 64))
                    let _i102 ← modify (fun s => { s with r := i101 })
                    pure .br89)
                  else (do
                    pure .br89)) : Zig.CM Tgt arena_growLocals arena_growExit) with
                | .br89 => (do
                  match ← ((do
                    let i106 ← pure (p0)
                    let i107 ← pure (p1)
                    let i108 ← pure (Zig.min false i106 i107)
                    let i109 ← pure ((← get).local83)
                    let i110 ← pure i109.ptr
                    let i111 ← pure i110
                    let i112 ← pure (i108)
                    let i113 ← Zig.sub false i112 (0 : BitVec 64) (safe := false)
                    let i114 ← pure i109.len
                    let i115 ← pure (Zig.le false i112 i114)
                    match ← ((do
                      if i115 then (do
                        pure .br116)
                      else (do
                        throw (.site arena_growLocals 119 .outOfBounds))) : Zig.CM Tgt arena_growLocals arena_growExit) with
                    | .br116 => (do
                      let i121 ← Zig.callMC (Zig.checkSliceEnd i109.len (0 : BitVec 64) i113 0 >>= fun _ => pure (⟨i111, i113⟩ : Zig.Slice))
                      let i122 ← pure (i121)
                      let i123 ← Zig.callRC (kept (← Zig.callMC (Zig.readSlice (BitVec 8) 1 i122)))
                      if i123 then (do
                        let i125 ← pure ((← get).r)
                        let i126 ← pure (i125 ||| (4 : BitVec 64))
                        let _i127 ← modify (fun s => { s with r := i126 })
                        pure .br105)
                      else (do
                        pure .br105))
                    | e => pure e) : Zig.CM Tgt arena_growLocals arena_growExit) with
                  | .br105 => (do
                    let i130 ← Zig.sub false p1 (1 : BitVec 64)
                    let i131 ← pure ((← get).local83)
                    let i132 ← pure i131.len
                    let i133 ← pure (Zig.lt false i130 i132)
                    match ← ((do
                      if i133 then (do
                        pure .br134)
                      else (do
                        throw (.site arena_growLocals 137 .outOfBounds))) : Zig.CM Tgt arena_growLocals arena_growExit) with
                    | .br134 => (do
                      let i139 ← Zig.callMC (Zig.checkIndex i131.len i130) >>= fun _ => Zig.callMC (Zig.ptrProject i131.ptr (·.elem 1 i130))
                      let _i140 ← Zig.store (α := BitVec 8) 1 i139 (165 : BitVec 8)
                      match ← ((do
                        let i142 ← Zig.sub false p1 (1 : BitVec 64)
                        let i143 ← pure ((← get).local83)
                        let i144 ← pure i143.len
                        let i145 ← pure (Zig.lt false i142 i144)
                        match ← ((do
                          if i145 then (do
                            pure .br146)
                          else (do
                            throw (.site arena_growLocals 149 .outOfBounds))) : Zig.CM Tgt arena_growLocals arena_growExit) with
                        | .br146 => (do
                          let i151 ← Zig.callMC (Zig.checkIndex i143.len i142 >>= fun _ => Zig.load (BitVec 8) 1 (i143.ptr.elem 1 i142))
                          let i152 ← pure (i151 == (165 : BitVec 8))
                          if i152 then (do
                            let i154 ← pure ((← get).r)
                            let i155 ← pure (i154 ||| (8 : BitVec 64))
                            let _i156 ← modify (fun s => { s with r := i155 })
                            pure .br141)
                          else (do
                            pure .br141))
                        | e => pure e) : Zig.CM Tgt arena_growLocals arena_growExit) with
                      | .br141 => (do
                        pure .br79)
                      | e => pure e)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              else (do
                match ← ((do
                  let i161 ← pure (v14)
                  let i162 ← Zig.callRC (kept (← Zig.callMC (Zig.readSlice (BitVec 8) 1 i161)))
                  if i162 then (do
                    let i164 ← pure ((← get).r)
                    let i165 ← pure (i164 ||| (4 : BitVec 64))
                    let _i166 ← modify (fun s => { s with r := i165 })
                    pure .br160)
                  else (do
                    pure .br160)) : Zig.CM Tgt arena_growLocals arena_growExit) with
                | .br160 => (do
                  pure .br79)
                | e => pure e)) : Zig.CM Tgt arena_growLocals arena_growExit) with
            | .br79 => (do
              let _i171 ← modify (fun s => { s with same := p3 })
              let _i173 ← modify (fun s => { s with local172 := (0 : BitVec 64) })
              let i174 ← pure v46.len
              match ← ((do
                Zig.loop (arena_grow.loop176 v46 i174) arena_grow.again176) : Zig.CM Tgt arena_growLocals arena_growExit) with
              | .br175 => (do
                match ← ((do
                  let i196 ← pure ((← get).same)
                  if i196 then (do
                    let i198 ← pure ((← get).r)
                    let i199 ← pure (i198 ||| (16 : BitVec 64))
                    let _i200 ← modify (fun s => { s with r := i199 })
                    pure .br195)
                  else (do
                    pure .br195)) : Zig.CM Tgt arena_growLocals arena_growExit) with
                | .br195 => (do
                  let i203 ← pure ((← get).r)
                  let i204 ← pure i4
                  let i205 ← Zig.load (BitVec 64) 8 i204
                  let i206 ← pure (i205)
                  let i207 ← pure (Zig.shl i206 (8 : BitVec 6))
                  let i208 ← pure (i203 ||| i207)
                  let i209 ← Zig.load (heap_ArenaAllocator) 8 i9
                  let _i210 ← Zig.callC (heap_ArenaAllocator_deinit i209)
                  pure (.ret i208))
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt arena_growLocals arena_growExit).run' { (default : arena_growLocals) with fba := s4, arena := s9 }
  Zig.free s9
  Zig.free s4
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] arena_grow.loop176 arena_grow.loop31 arena_grow

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch : Tgt → Zig.ConcM Tgt Unit :=
  fun t => nomatch t

attribute [zig_run] dispatch

end AllocTranslated.ArenaMacos