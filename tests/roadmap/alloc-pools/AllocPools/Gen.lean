-- air2lean-profile: {"allocator_model":"translated","correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
-- air2lean-interfaces: {"ext":[{"field":"call0","type":"fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8"},{"field":"call1","type":"fn (*anyopaque, []u8, mem.Alignment, usize, usize) bool"},{"field":"call2","type":"fn (*anyopaque, []u8, mem.Alignment, usize) void"}],"interfaces":[{"contract":"Zig.CAllocSpec","interface":"std.mem.Allocator","premise":"EXT-05","struct":"mem.Allocator.VTable"}]}
import ZigLean


namespace AllocPools.Gen

structure Line where
  next : Option (Zig.Ptr)
  bytes : Vector (BitVec 8) 56
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Line :=
  Zig.Enc.record 64 8 (fun (v : Line) => (v.next, v.bytes)) (fun t => ({ next := t.1, bytes := t.2 } : Line)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Vector (BitVec 8) 56))))

structure line_buffer__struct_1 where
  lines : Vector (Line) 2
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc line_buffer__struct_1 :=
  Zig.Enc.record 128 64 (fun (v : line_buffer__struct_1) => (v.lines)) (fun t => ({ lines := t } : line_buffer__struct_1)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Vector (Line) 2)))

structure Tail where
  bytes : Vector (BitVec 8) 16
  next : Option (Zig.Ptr)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Tail :=
  Zig.Enc.record 24 8 (fun (v : Tail) => (v.bytes, v.next)) (fun t => ({ bytes := t.1, next := t.2 } : Tail)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Vector (BitVec 8) 16)) (Zig.Enc.Parts.last 16 (inferInstance : Zig.Enc (Option (Zig.Ptr)))))

structure Tails where
  tails : Zig.Slice
  cut : BitVec 64
  free : Option (Zig.Ptr)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Tails :=
  Zig.Enc.record 32 8 (fun (v : Tails) => (v.tails, v.cut, v.free)) (fun t => ({ tails := t.1, cut := t.2.1, free := t.2.2 } : Tails)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Slice)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (Option (Zig.Ptr))))))

structure Cell where
  next : Option (Zig.Ptr)
  data : Vector (BitVec 64) 2
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Cell :=
  Zig.Enc.record 24 8 (fun (v : Cell) => (v.next, v.data)) (fun t => ({ next := t.1, data := t.2 } : Cell)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Vector (BitVec 64) 2))))

structure Loose where
  cells : Zig.Slice
  out : BitVec 64
  free : Option (Zig.Ptr)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Loose :=
  Zig.Enc.record 32 8 (fun (v : Loose) => (v.cells, v.out, v.free)) (fun t => ({ cells := t.1, out := t.2.1, free := t.2.2 } : Loose)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Slice)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (Option (Zig.Ptr))))))

structure Link where
  next : Option (Zig.Ptr)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Link :=
  Zig.Enc.record 8 8 (fun (v : Link) => (v.next)) (fun t => ({ next := t } : Link)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))))

structure Lines where
  used : BitVec 64
  lines : Zig.Slice
  list : Option (Zig.Ptr)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Lines :=
  Zig.Enc.record 32 8 (fun (v : Lines) => (v.used, v.lines, v.list)) (fun t => ({ used := t.1, lines := t.2.1, list := t.2.2 } : Lines)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (Zig.Slice)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (Option (Zig.Ptr))))))

structure Counted where
  cells : Zig.Slice
  cut : BitVec 64
  refused : BitVec 64
  free : Option (Zig.Ptr)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Counted :=
  Zig.Enc.record 40 8 (fun (v : Counted) => (v.cells, v.cut, v.refused, v.free)) (fun t => ({ cells := t.1, cut := t.2.1, refused := t.2.2.1, free := t.2.2.2 } : Counted)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Slice)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.cons 24 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 32 (inferInstance : Zig.Enc (Option (Zig.Ptr)))))))

structure Cells where
  free : Option (Zig.Ptr)
  left : BitVec 64
  cells : Zig.Slice
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Cells :=
  Zig.Enc.record 32 8 (fun (v : Cells) => (v.free, v.left, v.cells)) (fun t => ({ free := t.1, left := t.2.1, cells := t.2.2 } : Cells)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 16 (inferInstance : Zig.Enc (Zig.Slice)))))

structure Blocks where
  blocks : Zig.Slice
  cut : BitVec 64
  free : Option (Zig.Ptr)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Blocks :=
  Zig.Enc.record 32 8 (fun (v : Blocks) => (v.blocks, v.cut, v.free)) (fun t => ({ blocks := t.1, cut := t.2.1, free := t.2.2 } : Blocks)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Slice)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (Option (Zig.Ptr))))))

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

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["OutOfMemory", "WriteFailed", "ConcurrencyUnavailable", "Canceled", "InputOutput", "SystemResources", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "WouldBlock", "AccessDenied", "LockViolation", "Unexpected", "EndOfStream", "DiskQuota", "FileTooBig", "NoSpaceLeft", "DeviceBusy", "PermissionDenied", "BrokenPipe", "NotOpenForWriting", "NoDevice", "FileBusy", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "Unseekable", "Unimplemented", "CorruptedData", "ReadFailed", "NotTerminalDevice", "NonResizable", "LockedMemoryLimitExceeded", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "Unsupported", "Overflow", "InvalidDebugInfo", "MissingDebugInfo", "UnsupportedDebugInfo", "StreamTooLong", "NoSymtab", "NoStrtab", "BadSymtab", "TruncatedElfFile", "InvalidCompressedSection", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfClass", "InvalidElfEndian", "MemoryMappingNotSupported", "CrcMismatch", "MappingAlreadyExists", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "InvalidCharacter", "UnsupportedAddrSize", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidOperand", "InvalidRegister", "UnsupportedRegister", "UnsupportedDwarfVersion", "UnsupportedAugmentation", "IncompatibleRegisterSize", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "WindowTooSmall", "Closed", "ParseFailed", "UnresolvedScope", "InvalidEnd", "Incomplete", "NonCanonical", "InvalidDnsPacket", "InvalidHostName", "SectionOversize", "ThreadQuotaExceeded", "SizeTooSmall", "InvalidSyscallParameters"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: pools.refusing
  (Zig.Enc.encode (({ alloc := (⟨some 1, 0⟩ : Zig.Ptr), resize := (⟨some 2, 0⟩ : Zig.Ptr), remap := (⟨some 3, 0⟩ : Zig.Ptr), free := (⟨some 4, 0⟩ : Zig.Ptr) } : mem_Allocator_VTable) : mem_Allocator_VTable), 8, .constGlobal),
  -- 1: pools.refuse
  (#[.undef], 1, .constGlobal),
  -- 2: mem.Allocator.noResize
  (#[.undef], 1, .constGlobal),
  -- 3: mem.Allocator.noRemap
  (#[.undef], 1, .constGlobal),
  -- 4: mem.Allocator.noFree
  (#[.undef], 1, .constGlobal),
  -- 5: pools.Cells.take
  (#[.undef], 1, .constGlobal),
  -- 6: pools.Cells.give
  (#[.undef], 1, .constGlobal),
  -- 7: pools.Lines.alloc
  (#[.undef], 1, .constGlobal),
  -- 8: pools.Lines.free
  (#[.undef], 1, .constGlobal),
  -- 9: pools.Loose.take
  (#[.undef], 1, .constGlobal),
  -- 10: pools.Loose.give
  (#[.undef], 1, .constGlobal),
  -- 11: pools.cell_buffer
  (Array.replicate (Zig.Enc.size (Vector (Cell) 2)) .undef, 8, .global),
  -- 12: pools.line_buffer
  (Array.replicate (Zig.Enc.size (line_buffer__struct_1)) .undef, 64, .global),
  -- 13: pools.tail_buffer
  (Array.replicate (Zig.Enc.size (Vector (Tail) 1)) .undef, 8, .global),
  -- 14: pools.block_buffer
  (Array.replicate (Zig.Enc.size (Vector (Vector (BitVec 64) 2) 1)) .undef, 8, .global),
  -- 15: a constant
  (Zig.Enc.encode (({ alloc := (⟨some 5, 0⟩ : Zig.Ptr), resize := (⟨some 2, 0⟩ : Zig.Ptr), remap := (⟨some 3, 0⟩ : Zig.Ptr), free := (⟨some 6, 0⟩ : Zig.Ptr) } : mem_Allocator_VTable) : mem_Allocator_VTable), 8, .constGlobal),
  -- 16: a constant
  (Zig.Enc.encode (({ alloc := (⟨some 7, 0⟩ : Zig.Ptr), resize := (⟨some 2, 0⟩ : Zig.Ptr), remap := (⟨some 3, 0⟩ : Zig.Ptr), free := (⟨some 8, 0⟩ : Zig.Ptr) } : mem_Allocator_VTable) : mem_Allocator_VTable), 8, .constGlobal),
  -- 17: a constant
  (Zig.Enc.encode (({ alloc := (⟨some 9, 0⟩ : Zig.Ptr), resize := (⟨some 2, 0⟩ : Zig.Ptr), remap := (⟨some 3, 0⟩ : Zig.Ptr), free := (⟨some 10, 0⟩ : Zig.Ptr) } : mem_Allocator_VTable) : mem_Allocator_VTable), 8, .constGlobal)]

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

structure refuseLocals where
  deriving Inhabited

inductive refuseExit where
  | ret (v : Option (Zig.Ptr))

def refuse (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    pure (.ret none)) : Zig.MM refuseLocals refuseExit).run' (default : refuseLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] refuse

structure Cells_takeLocals where
  deriving Inhabited

inductive Cells_takeExit where
  | ret (v : Option (Zig.Ptr))
  | br7
  | br16 (v : Bool)
  | br13
  | br26
  | br39
  | br57

def Cells_take (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let i4 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i5 ← pure (i4 &&& (7 : BitVec 64))
    let i6 ← pure (i5 == (0 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site Cells_takeLocals 10 .panic))) : Zig.MM Cells_takeLocals Cells_takeExit) with
    | .br7 => (do
      let i12 ← Zig.callM (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      match ← ((do
        let i14 ← pure (p1)
        let i15 ← pure (Zig.gt false i14 (24 : BitVec 64))
        match ← ((do
          if i15 then (do
            pure (.br16 true))
          else (do
            let i19 ← Zig.callR (mem_Alignment_toByteUnits p2)
            let i20 ← pure (i19)
            let i21 ← pure (Zig.gt false i20 (8 : BitVec 64))
            pure (.br16 i21))) : Zig.MM Cells_takeLocals Cells_takeExit) with
        | .br16 v16 => (do
          if v16 then (do
            pure (.ret none))
          else (do
            pure .br13))
        | e => pure e) : Zig.MM Cells_takeLocals Cells_takeExit) with
      | .br13 => (do
        match ← ((do
          let i27 ← pure i12
          let i28 ← Zig.load (Option (Zig.Ptr)) 8 i27
          let i29 ← Zig.callR (Zig.optPtrIsSome i28)
          if i29 then (do
            let i31 ← Zig.optPayload i28
            let i32 ← pure i12
            let i33 ← pure i31
            let i34 ← Zig.load (Option (Zig.Ptr)) 8 i33
            let _i35 ← Zig.store (α := Option (Zig.Ptr)) 8 i32 i34
            let i36 ← pure (some i31)
            pure (.ret i36))
          else (do
            pure .br26)) : Zig.MM Cells_takeLocals Cells_takeExit) with
        | .br26 => (do
          match ← ((do
            let i40 ← Zig.callM (Zig.ptrProject i12 (·.add 8))
            let i41 ← Zig.load (BitVec 64) 8 i40
            let i42 ← pure (i41)
            let i43 ← pure (i42 == (0 : BitVec 64))
            if i43 then (do
              pure (.ret none))
            else (do
              pure .br39)) : Zig.MM Cells_takeLocals Cells_takeExit) with
          | .br39 => (do
            let i47 ← Zig.callM (Zig.ptrProject i12 (·.add 16))
            let i48 ← Zig.callM (Zig.ptrProject i12 (·.add 16))
            let i49 ← Zig.callM (Zig.ptrProject i48 (·.add 8))
            let i50 ← Zig.load (BitVec 64) 8 i49
            let i51 ← Zig.callM (Zig.ptrProject i12 (·.add 8))
            let i52 ← Zig.load (BitVec 64) 8 i51
            let i53 ← Zig.sub false i50 i52
            let i54 ← Zig.load (Zig.Slice) 8 i47
            let i55 ← pure i54.len
            let i56 ← pure (Zig.lt false i53 i55)
            match ← ((do
              if i56 then (do
                pure .br57)
              else (do
                throw (.site Cells_takeLocals 60 .outOfBounds))) : Zig.MM Cells_takeLocals Cells_takeExit) with
            | .br57 => (do
              let i62 ← Zig.callM (Zig.checkIndex i54.len i53) >>= fun _ => Zig.callM (Zig.ptrProject i54.ptr (·.elem 24 i53))
              let i63 ← Zig.callM (Zig.ptrProject i12 (·.add 8))
              let i64 ← Zig.load (BitVec 64) 8 i63
              let i65 ← Zig.sub false i64 (1 : BitVec 64)
              let _i66 ← Zig.store (α := BitVec 64) 8 i63 i65
              let i67 ← pure (some i62)
              pure (.ret i67))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM Cells_takeLocals Cells_takeExit).run' (default : Cells_takeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Cells_take

structure Lines_allocLocals where
  deriving Inhabited

inductive Lines_allocExit where
  | ret (v : Option (Zig.Ptr))
  | br7
  | br16 (v : Bool)
  | br13
  | br26 (v : Zig.Ptr)
  | br33
  | br56

def Lines_alloc (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let i4 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i5 ← pure (i4 &&& (7 : BitVec 64))
    let i6 ← pure (i5 == (0 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site Lines_allocLocals 10 .panic))) : Zig.MM Lines_allocLocals Lines_allocExit) with
    | .br7 => (do
      let i12 ← Zig.callM (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      match ← ((do
        let i14 ← pure (p1)
        let i15 ← pure (Zig.gt false i14 (64 : BitVec 64))
        match ← ((do
          if i15 then (do
            pure (.br16 true))
          else (do
            let i19 ← Zig.callR (mem_Alignment_toByteUnits p2)
            let i20 ← pure (i19)
            let i21 ← pure (Zig.gt false i20 (64 : BitVec 64))
            pure (.br16 i21))) : Zig.MM Lines_allocLocals Lines_allocExit) with
        | .br16 v16 => (do
          if v16 then (do
            pure (.ret none))
          else (do
            pure .br13))
        | e => pure e) : Zig.MM Lines_allocLocals Lines_allocExit) with
      | .br13 => (do
        match ← ((do
          let i27 ← Zig.callM (Zig.ptrProject i12 (·.add 24))
          let i28 ← Zig.load (Option (Zig.Ptr)) 8 i27
          let i29 ← Zig.callR (Zig.optPtrIsSome i28)
          if i29 then (do
            let i31 ← Zig.optPayload i28
            pure (.br26 i31))
          else (do
            match ← ((do
              let i34 ← pure i12
              let i35 ← Zig.load (BitVec 64) 8 i34
              let i36 ← Zig.callM (Zig.ptrProject i12 (·.add 8))
              let i37 ← Zig.callM (Zig.ptrProject i36 (·.add 8))
              let i38 ← Zig.load (BitVec 64) 8 i37
              let i39 ← pure (i35)
              let i40 ← pure (i38)
              let i41 ← pure (i39 == i40)
              if i41 then (do
                pure (.ret none))
              else (do
                pure .br33)) : Zig.MM Lines_allocLocals Lines_allocExit) with
            | .br33 => (do
              let i45 ← pure i12
              let i46 ← Zig.load (BitVec 64) 8 i45
              let i47 ← Zig.add false i46 (1 : BitVec 64)
              let _i48 ← Zig.store (α := BitVec 64) 8 i45 i47
              let i49 ← Zig.callM (Zig.ptrProject i12 (·.add 8))
              let i50 ← pure i12
              let i51 ← Zig.load (BitVec 64) 8 i50
              let i52 ← Zig.sub false i51 (1 : BitVec 64)
              let i53 ← Zig.load (Zig.Slice) 8 i49
              let i54 ← pure i53.len
              let i55 ← pure (Zig.lt false i52 i54)
              match ← ((do
                if i55 then (do
                  pure .br56)
                else (do
                  throw (.site Lines_allocLocals 59 .outOfBounds))) : Zig.MM Lines_allocLocals Lines_allocExit) with
              | .br56 => (do
                let i61 ← Zig.callM (Zig.checkIndex i53.len i52) >>= fun _ => Zig.callM (Zig.ptrProject i53.ptr (·.elem 64 i52))
                let i62 ← pure (some i61)
                pure (.ret i62))
              | e => pure e)
            | e => pure e)) : Zig.MM Lines_allocLocals Lines_allocExit) with
        | .br26 v26 => (do
          let i64 ← Zig.callM (Zig.ptrProject i12 (·.add 24))
          let i65 ← pure v26
          let i66 ← Zig.load (Option (Zig.Ptr)) 8 i65
          let _i67 ← Zig.store (α := Option (Zig.Ptr)) 8 i64 i66
          let i68 ← pure (some v26)
          pure (.ret i68))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM Lines_allocLocals Lines_allocExit).run' (default : Lines_allocLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Lines_alloc

structure Loose_takeLocals where
  deriving Inhabited

inductive Loose_takeExit where
  | ret (v : Option (Zig.Ptr))
  | br7
  | br16 (v : Bool)
  | br13
  | br26 (v : Zig.Ptr)

def Loose_take (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let i4 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i5 ← pure (i4 &&& (7 : BitVec 64))
    let i6 ← pure (i5 == (0 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site Loose_takeLocals 10 .panic))) : Zig.MM Loose_takeLocals Loose_takeExit) with
    | .br7 => (do
      let i12 ← Zig.callM (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      match ← ((do
        let i14 ← pure (p1)
        let i15 ← pure (Zig.gt false i14 (24 : BitVec 64))
        match ← ((do
          if i15 then (do
            pure (.br16 true))
          else (do
            let i19 ← Zig.callR (mem_Alignment_toByteUnits p2)
            let i20 ← pure (i19)
            let i21 ← pure (Zig.gt false i20 (8 : BitVec 64))
            pure (.br16 i21))) : Zig.MM Loose_takeLocals Loose_takeExit) with
        | .br16 v16 => (do
          if v16 then (do
            pure (.ret none))
          else (do
            pure .br13))
        | e => pure e) : Zig.MM Loose_takeLocals Loose_takeExit) with
      | .br13 => (do
        match ← ((do
          let i27 ← Zig.callM (Zig.ptrProject i12 (·.add 24))
          let i28 ← Zig.load (Option (Zig.Ptr)) 8 i27
          let i29 ← Zig.callR (Zig.optPtrIsSome i28)
          if i29 then (do
            let i31 ← Zig.optPayload i28
            pure (.br26 i31))
          else (do
            pure (.ret none))) : Zig.MM Loose_takeLocals Loose_takeExit) with
        | .br26 v26 => (do
          let i34 ← Zig.callM (Zig.ptrProject i12 (·.add 24))
          let i35 ← pure v26
          let i36 ← Zig.load (Option (Zig.Ptr)) 8 i35
          let _i37 ← Zig.store (α := Option (Zig.Ptr)) 8 i34 i36
          let i38 ← Zig.callM (Zig.ptrProject i12 (·.add 16))
          let i39 ← Zig.load (BitVec 64) 8 i38
          let i40 ← Zig.add false i39 (1 : BitVec 64)
          let _i41 ← Zig.store (α := BitVec 64) 8 i38 i40
          let i42 ← pure (some v26)
          pure (.ret i42))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM Loose_takeLocals Loose_takeExit).run' (default : Loose_takeLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Loose_take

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
          let i15 ← (if i13 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callMC (refuse i14 p1 mem_Alignment.«1» p2) else if i13 == (⟨some 5, 0⟩ : Zig.Ptr) then Zig.callMC (Cells_take i14 p1 mem_Alignment.«1» p2) else if i13 == (⟨some 7, 0⟩ : Zig.Ptr) then Zig.callMC (Lines_alloc i14 p1 mem_Alignment.«1» p2) else if i13 == (⟨some 9, 0⟩ : Zig.Ptr) then Zig.callMC (Loose_take i14 p1 mem_Alignment.«1» p2) else Zig.callC (Zig.extCall (Ext.call0 i13 i14 p1 mem_Alignment.«1» p2)))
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

structure mem_Allocator_noFreeLocals where
  deriving Inhabited

inductive mem_Allocator_noFreeExit where
  | ret

def mem_Allocator_noFree (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    pure .ret) : Zig.MM mem_Allocator_noFreeLocals mem_Allocator_noFreeExit).run' (default : mem_Allocator_noFreeLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] mem_Allocator_noFree

structure Cells_giveLocals where
  local4 : Zig.Slice
  deriving Inhabited

inductive Cells_giveExit where
  | ret
  | br10
  | br21

def Cells_give (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i5 ← modify (fun s => { s with local4 := p1 })
    let i7 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i8 ← pure (i7 &&& (7 : BitVec 64))
    let i9 ← pure (i8 == (0 : BitVec 64))
    match ← ((do
      if i9 then (do
        pure .br10)
      else (do
        throw (.site Cells_giveLocals 13 .panic))) : Zig.MM Cells_giveLocals Cells_giveExit) with
    | .br10 => (do
      let i15 ← Zig.callM (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      let i17 ← pure (((← get).local4).ptr)
      let i18 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i17)))
      let i19 ← pure (i18 &&& (7 : BitVec 64))
      let i20 ← pure (i19 == (0 : BitVec 64))
      match ← ((do
        if i20 then (do
          pure .br21)
        else (do
          throw (.site Cells_giveLocals 24 .panic))) : Zig.MM Cells_giveLocals Cells_giveExit) with
      | .br21 => (do
        let i26 ← Zig.callM (Zig.checkAlign 8 i17 >>= fun _ => pure i17)
        let i27 ← pure i26
        let i28 ← pure i15
        let i29 ← Zig.load (Option (Zig.Ptr)) 8 i28
        let _i30 ← Zig.store (α := Option (Zig.Ptr)) 8 i27 i29
        let i31 ← pure i15
        let i32 ← pure (some i26)
        let _i33 ← Zig.store (α := Option (Zig.Ptr)) 8 i31 i32
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.MM Cells_giveLocals Cells_giveExit).run' (default : Cells_giveLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Cells_give

structure Lines_freeLocals where
  local4 : Zig.Slice
  deriving Inhabited

inductive Lines_freeExit where
  | ret
  | br10
  | br21

def Lines_free (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i5 ← modify (fun s => { s with local4 := p1 })
    let i7 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i8 ← pure (i7 &&& (7 : BitVec 64))
    let i9 ← pure (i8 == (0 : BitVec 64))
    match ← ((do
      if i9 then (do
        pure .br10)
      else (do
        throw (.site Lines_freeLocals 13 .panic))) : Zig.MM Lines_freeLocals Lines_freeExit) with
    | .br10 => (do
      let i15 ← Zig.callM (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      let i17 ← pure (((← get).local4).ptr)
      let i18 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i17)))
      let i19 ← pure (i18 &&& (7 : BitVec 64))
      let i20 ← pure (i19 == (0 : BitVec 64))
      match ← ((do
        if i20 then (do
          pure .br21)
        else (do
          throw (.site Lines_freeLocals 24 .panic))) : Zig.MM Lines_freeLocals Lines_freeExit) with
      | .br21 => (do
        let i26 ← Zig.callM (Zig.checkAlign 8 i17 >>= fun _ => pure i17)
        let i27 ← pure i26
        let i28 ← Zig.callM (Zig.ptrProject i15 (·.add 24))
        let i29 ← Zig.load (Option (Zig.Ptr)) 8 i28
        let _i30 ← Zig.store (α := Option (Zig.Ptr)) 8 i27 i29
        let i31 ← Zig.callM (Zig.ptrProject i15 (·.add 24))
        let i32 ← pure (some i26)
        let _i33 ← Zig.store (α := Option (Zig.Ptr)) 8 i31 i32
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.MM Lines_freeLocals Lines_freeExit).run' (default : Lines_freeLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Lines_free

structure Loose_giveLocals where
  local4 : Zig.Slice
  deriving Inhabited

inductive Loose_giveExit where
  | ret
  | br10
  | br21

def Loose_give (p0 : Zig.Ptr) (p1 : Zig.Slice) (p2 : mem_Alignment) (p3 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i5 ← modify (fun s => { s with local4 := p1 })
    let i7 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i8 ← pure (i7 &&& (7 : BitVec 64))
    let i9 ← pure (i8 == (0 : BitVec 64))
    match ← ((do
      if i9 then (do
        pure .br10)
      else (do
        throw (.site Loose_giveLocals 13 .panic))) : Zig.MM Loose_giveLocals Loose_giveExit) with
    | .br10 => (do
      let i15 ← Zig.callM (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      let i17 ← pure (((← get).local4).ptr)
      let i18 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i17)))
      let i19 ← pure (i18 &&& (7 : BitVec 64))
      let i20 ← pure (i19 == (0 : BitVec 64))
      match ← ((do
        if i20 then (do
          pure .br21)
        else (do
          throw (.site Loose_giveLocals 24 .panic))) : Zig.MM Loose_giveLocals Loose_giveExit) with
      | .br21 => (do
        let i26 ← Zig.callM (Zig.checkAlign 8 i17 >>= fun _ => pure i17)
        let i27 ← pure i26
        let i28 ← Zig.callM (Zig.ptrProject i15 (·.add 24))
        let i29 ← Zig.load (Option (Zig.Ptr)) 8 i28
        let _i30 ← Zig.store (α := Option (Zig.Ptr)) 8 i27 i29
        let i31 ← Zig.callM (Zig.ptrProject i15 (·.add 24))
        let i32 ← pure (some i26)
        let _i33 ← Zig.store (α := Option (Zig.Ptr)) 8 i31 i32
        let i34 ← Zig.callM (Zig.ptrProject i15 (·.add 16))
        let i35 ← Zig.load (BitVec 64) 8 i34
        let i36 ← Zig.sub false i35 (1 : BitVec 64)
        let _i37 ← Zig.store (α := BitVec 64) 8 i34 i36
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.MM Loose_giveLocals Loose_giveExit).run' (default : Loose_giveLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Loose_give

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
        let _i20 ← (if i18 == (⟨some 4, 0⟩ : Zig.Ptr) then Zig.callMC (mem_Allocator_noFree i19 i3 i13 i14) else if i18 == (⟨some 6, 0⟩ : Zig.Ptr) then Zig.callMC (Cells_give i19 i3 i13 i14) else if i18 == (⟨some 8, 0⟩ : Zig.Ptr) then Zig.callMC (Lines_free i19 i3 i13 i14) else if i18 == (⟨some 10, 0⟩ : Zig.Ptr) then Zig.callMC (Loose_give i19 i3 i13 i14) else Zig.callC (Zig.extCall (Ext.call2 i18 i19 i3 i13 i14)))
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
            let i34 ← (if i32 == (⟨some 2, 0⟩ : Zig.Ptr) then Zig.callMC (mem_Allocator_noResize i33 i18 i27 v19 i28) else Zig.callC (Zig.extCall (Ext.call1 i32 i33 i18 i27 v19 i28)))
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

structure Blocks_allocatorLocals where
  local1 : mem_Allocator
  deriving Inhabited

inductive Blocks_allocatorExit where
  | ret (v : mem_Allocator)

def Blocks_allocator (p0 : Zig.Ptr) : Zig.MemM (mem_Allocator) := do
  let e ← ((do
    let i3 ← pure (p0)
    let _i4 ← modify (fun s => { s with local1 := { s.local1 with ptr := i3 } })
    let _i6 ← modify (fun s => { s with local1 := { s.local1 with vtable := (⟨some 0, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM Blocks_allocatorLocals Blocks_allocatorExit).run' (default : Blocks_allocatorLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Blocks_allocator

structure Cells_allocatorLocals where
  local1 : mem_Allocator
  deriving Inhabited

inductive Cells_allocatorExit where
  | ret (v : mem_Allocator)

def Cells_allocator (p0 : Zig.Ptr) : Zig.MemM (mem_Allocator) := do
  let e ← ((do
    let i3 ← pure (p0)
    let _i4 ← modify (fun s => { s with local1 := { s.local1 with ptr := i3 } })
    let _i6 ← modify (fun s => { s with local1 := { s.local1 with vtable := (⟨some 15, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM Cells_allocatorLocals Cells_allocatorExit).run' (default : Cells_allocatorLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Cells_allocator

structure Cells_initLocals where
  local1 : Cells
  deriving Inhabited

inductive Cells_initExit where
  | ret (v : Cells)

def Cells_init (p0 : Zig.Slice) : Zig.MemM (Cells) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local1 := { s.local1 with free := none } })
    let i5 ← pure p0.len
    let _i6 ← modify (fun s => { s with local1 := { s.local1 with left := i5 } })
    let _i8 ← modify (fun s => { s with local1 := { s.local1 with cells := p0 } })
    pure (.ret (← get).local1)) : Zig.MM Cells_initLocals Cells_initExit).run' (default : Cells_initLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Cells_init

structure Counted_allocatorLocals where
  local1 : mem_Allocator
  deriving Inhabited

inductive Counted_allocatorExit where
  | ret (v : mem_Allocator)

def Counted_allocator (p0 : Zig.Ptr) : Zig.MemM (mem_Allocator) := do
  let e ← ((do
    let i3 ← pure (p0)
    let _i4 ← modify (fun s => { s with local1 := { s.local1 with ptr := i3 } })
    let _i6 ← modify (fun s => { s with local1 := { s.local1 with vtable := (⟨some 0, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM Counted_allocatorLocals Counted_allocatorExit).run' (default : Counted_allocatorLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Counted_allocator

structure Lines_allocatorLocals where
  local1 : mem_Allocator
  deriving Inhabited

inductive Lines_allocatorExit where
  | ret (v : mem_Allocator)

def Lines_allocator (p0 : Zig.Ptr) : Zig.MemM (mem_Allocator) := do
  let e ← ((do
    let i3 ← pure (p0)
    let _i4 ← modify (fun s => { s with local1 := { s.local1 with ptr := i3 } })
    let _i6 ← modify (fun s => { s with local1 := { s.local1 with vtable := (⟨some 16, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM Lines_allocatorLocals Lines_allocatorExit).run' (default : Lines_allocatorLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Lines_allocator

structure Lines_initLocals where
  local1 : Lines
  deriving Inhabited

inductive Lines_initExit where
  | ret (v : Lines)

def Lines_init (p0 : Zig.Slice) : Zig.MemM (Lines) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local1 := { s.local1 with used := (0 : BitVec 64) } })
    let _i5 ← modify (fun s => { s with local1 := { s.local1 with lines := p0 } })
    let _i7 ← modify (fun s => { s with local1 := { s.local1 with list := none } })
    pure (.ret (← get).local1)) : Zig.MM Lines_initLocals Lines_initExit).run' (default : Lines_initLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Lines_init

structure Loose_addLocals where
  deriving Inhabited

inductive Loose_addExit where
  | ret
  | br6
  | br21

def Loose_add (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let i3 ← Zig.load (Zig.Slice) 8 i2
    let i4 ← pure i3.len
    let i5 ← pure (Zig.lt false p1 i4)
    match ← ((do
      if i5 then (do
        pure .br6)
      else (do
        throw (.site Loose_addLocals 9 .outOfBounds))) : Zig.MM Loose_addLocals Loose_addExit) with
    | .br6 => (do
      let i11 ← Zig.callM (Zig.checkIndex i3.len p1) >>= fun _ => Zig.callM (Zig.ptrProject i3.ptr (·.elem 24 p1))
      let i12 ← pure i11
      let i13 ← Zig.callM (Zig.ptrProject p0 (·.add 24))
      let i14 ← Zig.load (Option (Zig.Ptr)) 8 i13
      let _i15 ← Zig.store (α := Option (Zig.Ptr)) 8 i12 i14
      let i16 ← Zig.callM (Zig.ptrProject p0 (·.add 24))
      let i17 ← pure p0
      let i18 ← Zig.load (Zig.Slice) 8 i17
      let i19 ← pure i18.len
      let i20 ← pure (Zig.lt false p1 i19)
      match ← ((do
        if i20 then (do
          pure .br21)
        else (do
          throw (.site Loose_addLocals 24 .outOfBounds))) : Zig.MM Loose_addLocals Loose_addExit) with
      | .br21 => (do
        let i26 ← Zig.callM (Zig.checkIndex i18.len p1) >>= fun _ => Zig.callM (Zig.ptrProject i18.ptr (·.elem 24 p1))
        let i27 ← pure (some i26)
        let _i28 ← Zig.store (α := Option (Zig.Ptr)) 8 i16 i27
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.MM Loose_addLocals Loose_addExit).run' (default : Loose_addLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] Loose_add

structure Loose_allocatorLocals where
  local1 : mem_Allocator
  deriving Inhabited

inductive Loose_allocatorExit where
  | ret (v : mem_Allocator)

def Loose_allocator (p0 : Zig.Ptr) : Zig.MemM (mem_Allocator) := do
  let e ← ((do
    let i3 ← pure (p0)
    let _i4 ← modify (fun s => { s with local1 := { s.local1 with ptr := i3 } })
    let _i6 ← modify (fun s => { s with local1 := { s.local1 with vtable := (⟨some 17, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM Loose_allocatorLocals Loose_allocatorExit).run' (default : Loose_allocatorLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Loose_allocator

structure Tails_allocatorLocals where
  local1 : mem_Allocator
  deriving Inhabited

inductive Tails_allocatorExit where
  | ret (v : mem_Allocator)

def Tails_allocator (p0 : Zig.Ptr) : Zig.MemM (mem_Allocator) := do
  let e ← ((do
    let i3 ← pure (p0)
    let _i4 ← modify (fun s => { s with local1 := { s.local1 with ptr := i3 } })
    let _i6 ← modify (fun s => { s with local1 := { s.local1 with vtable := (⟨some 0, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM Tails_allocatorLocals Tails_allocatorExit).run' (default : Tails_allocatorLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Tails_allocator

structure clientLocals where
  s : Zig.Slice
  deriving Inhabited

inductive clientExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br12 (v : Zig.Slice)
  | br28 (v : Zig.Slice)
  | br43
  | br57
  | br67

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
        let i13 ← Zig.callC (mem_Allocator_alloc__anon_a8254a5f2b74 p0 (20 : BitVec 64))
        let i14 ← pure (Zig.isNonErr i13)
        if i14 then (do
          let i16 ← Zig.callRC (Zig.unwrapPayload i13)
          pure (.br12 i16))
        else (do
          let _i18 ← Zig.callRC (Zig.unwrapErr i13)
          let i19 ← Zig.callRC (Zig.unwrapErr i13)
          let i20 ← pure ((← get).s)
          let _i21 ← Zig.callC (mem_Allocator_free__anon_1e60e7ef40f5 p0 i20)
          let i22 ← pure ((.error i19) : Except Zig.ErrName (BitVec 32))
          pure (.ret i22))) : Zig.CM Tgt clientLocals clientExit) with
      | .br12 v12 => (do
        let _i24 ← pure v12.len
        let _i25 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 v12.ptr v12.len (some (1 : BitVec 8)))
        let i26 ← pure ((← get).s)
        let _i27 ← Zig.callC (mem_Allocator_free__anon_1e60e7ef40f5 p0 i26)
        match ← ((do
          let i29 ← Zig.callC (mem_Allocator_alloc__anon_a8254a5f2b74 p0 (24 : BitVec 64))
          let i30 ← pure (Zig.isNonErr i29)
          if i30 then (do
            let i32 ← Zig.callRC (Zig.unwrapPayload i29)
            pure (.br28 i32))
          else (do
            let _i34 ← Zig.callRC (Zig.unwrapErr i29)
            let i35 ← Zig.callRC (Zig.unwrapErr i29)
            let _i36 ← Zig.callC (mem_Allocator_free__anon_1e60e7ef40f5 p0 v12)
            let i37 ← pure ((.error i35) : Except Zig.ErrName (BitVec 32))
            pure (.ret i37))) : Zig.CM Tgt clientLocals clientExit) with
        | .br28 v28 => (do
          let _i39 ← modify (fun s => { s with s := v28 })
          let i40 ← pure ((← get).s)
          let _i41 ← pure i40.len
          let _i42 ← Zig.callMC (Zig.memset (α := BitVec 8) 1 i40.ptr i40.len (some (2 : BitVec 8)))
          match ← ((do
            let i44 ← pure ((← get).s)
            let i45 ← Zig.callC (mem_Allocator_resize__anon_ec6bca265858 p0 i44 (8 : BitVec 64))
            if i45 then (do
              let _i48 ← modify (fun s => { s with s := { s.s with len := (8 : BitVec 64) } })
              pure .br43)
            else (do
              pure .br43)) : Zig.CM Tgt clientLocals clientExit) with
          | .br43 => (do
            let i52 ← pure (((← get).s).len)
            let i53 ← Zig.intCast false false 32 i52
            let i54 ← pure ((← get).s)
            let i55 ← pure i54.len
            let i56 ← pure (Zig.lt false (0 : BitVec 64) i55)
            match ← ((do
              if i56 then (do
                pure .br57)
              else (do
                throw (.site clientLocals 60 .outOfBounds))) : Zig.CM Tgt clientLocals clientExit) with
            | .br57 => (do
              let i62 ← Zig.callMC (Zig.checkIndex i54.len (0 : BitVec 64) >>= fun _ => Zig.load (BitVec 8) 1 (i54.ptr.elem 1 (0 : BitVec 64)))
              let i63 ← Zig.intCast false false 32 i62 (safe := false)
              let i64 ← Zig.add false i53 i63
              let i65 ← pure v12.len
              let i66 ← pure (Zig.lt false (19 : BitVec 64) i65)
              match ← ((do
                if i66 then (do
                  pure .br67)
                else (do
                  throw (.site clientLocals 70 .outOfBounds))) : Zig.CM Tgt clientLocals clientExit) with
              | .br67 => (do
                let i72 ← Zig.callMC (Zig.checkIndex v12.len (19 : BitVec 64) >>= fun _ => Zig.load (BitVec 8) 1 (v12.ptr.elem 1 (19 : BitVec 64)))
                let i73 ← Zig.intCast false false 32 i72 (safe := false)
                let i74 ← Zig.add false i64 i73
                let _i75 ← Zig.callC (mem_Allocator_free__anon_1e60e7ef40f5 p0 v12)
                let i76 ← pure ((← get).s)
                let _i77 ← Zig.callC (mem_Allocator_free__anon_1e60e7ef40f5 p0 i76)
                let i78 ← pure ((.ok i74) : Except Zig.ErrName (BitVec 32))
                pure (.ret i78))
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)) : Zig.CM Tgt clientLocals clientExit).run' (default : clientLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] client

structure pools_clientLocals where
  a : Zig.Ptr
  b : Zig.Ptr
  deriving Inhabited

inductive pools_clientExit where
  | ret (v : BitVec 64)
  | br9
  | br17 (v : BitVec 64)
  | br34
  | br42 (v : BitVec 64)

def pools_client [Ext] (p0 : BitVec 8) (p1 : BitVec 64) : Zig.ConcM Tgt (BitVec 64) := do
  let s2 ← Zig.allocStack 32 8
  let s27 ← Zig.allocStack 32 8
  let e ← ((do
    let i2 ← pure (← get).a
    let i3 ← pure (p1)
    let i4 ← pure (Zig.min false (2 : BitVec 64) i3)
    let i5 ← Zig.intCast false false 2 i4 (safe := false)
    let i6 ← Zig.intCast false false 64 i5 (safe := false)
    let i7 ← Zig.sub false i6 (0 : BitVec 64) (safe := false)
    let i8 ← pure (Zig.le false i6 (2 : BitVec 64))
    match ← ((do
      if i8 then (do
        pure .br9)
      else (do
        throw (.site pools_clientLocals 12 .outOfBounds))) : Zig.CM Tgt pools_clientLocals pools_clientExit) with
    | .br9 => (do
      let i14 ← pure (⟨(⟨some 11, 0⟩ : Zig.Ptr), i7⟩ : Zig.Slice)
      let i15 ← Zig.callMC (Cells_init i14)
      let _i16 ← Zig.store (α := Cells) 8 i2 i15
      match ← ((do
        let i18 ← Zig.callMC (Cells_allocator i2)
        let i19 ← Zig.callC (client i18 p0)
        let i20 ← pure (Zig.isNonErr i19)
        if i20 then (do
          let i22 ← Zig.callRC (Zig.unwrapPayload i19)
          let i23 ← Zig.intCast false false 64 i22 (safe := false)
          pure (.br17 i23))
        else (do
          let _i25 ← Zig.callRC (Zig.unwrapErr i19)
          pure (.br17 (1000 : BitVec 64)))) : Zig.CM Tgt pools_clientLocals pools_clientExit) with
      | .br17 v17 => (do
        let i27 ← pure (← get).b
        let i28 ← pure (p1)
        let i29 ← pure (Zig.min false (2 : BitVec 64) i28)
        let i30 ← Zig.intCast false false 2 i29 (safe := false)
        let i31 ← Zig.intCast false false 64 i30 (safe := false)
        let i32 ← Zig.sub false i31 (0 : BitVec 64) (safe := false)
        let i33 ← pure (Zig.le false i31 (2 : BitVec 64))
        match ← ((do
          if i33 then (do
            pure .br34)
          else (do
            throw (.site pools_clientLocals 37 .outOfBounds))) : Zig.CM Tgt pools_clientLocals pools_clientExit) with
        | .br34 => (do
          let i39 ← pure (⟨(⟨some 12, 0⟩ : Zig.Ptr), i32⟩ : Zig.Slice)
          let i40 ← Zig.callMC (Lines_init i39)
          let _i41 ← Zig.store (α := Lines) 8 i27 i40
          match ← ((do
            let i43 ← Zig.callMC (Lines_allocator i27)
            let i44 ← Zig.callC (client i43 p0)
            let i45 ← pure (Zig.isNonErr i44)
            if i45 then (do
              let i47 ← Zig.callRC (Zig.unwrapPayload i44)
              let i48 ← Zig.intCast false false 64 i47 (safe := false)
              pure (.br42 i48))
            else (do
              let _i50 ← Zig.callRC (Zig.unwrapErr i44)
              pure (.br42 (1000 : BitVec 64)))) : Zig.CM Tgt pools_clientLocals pools_clientExit) with
          | .br42 v42 => (do
            let i52 ← pure (Zig.shl v42 (32 : BitVec 6))
            let i53 ← Zig.add false v17 i52
            pure (.ret i53))
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt pools_clientLocals pools_clientExit).run' { (default : pools_clientLocals) with a := s2, b := s27 }
  Zig.free s27
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] pools_client

structure refusesLocals where
  deriving Inhabited

inductive refusesExit where
  | ret (v : Bool)
  | br2 (v : Bool)

def refuses [Ext] (p0 : mem_Allocator) (p1 : BitVec 8) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    match ← ((do
      let i3 ← Zig.callC (client p0 p1)
      let i4 ← pure (Zig.isNonErr i3)
      if i4 then (do
        let _i6 ← Zig.callRC (Zig.unwrapPayload i3)
        pure (.br2 false))
      else (do
        let _i8 ← Zig.callRC (Zig.unwrapErr i3)
        let _i9 ← Zig.callRC (Zig.unwrapErr i3)
        pure (.br2 true))) : Zig.CM Tgt refusesLocals refusesExit) with
    | .br2 v2 => (do
      pure (.ret v2))
    | e => pure e) : Zig.CM Tgt refusesLocals refusesExit).run' (default : refusesLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] refuses

structure pools_refusedLocals where
  a : Zig.Ptr
  t : Zig.Ptr
  b : Zig.Ptr
  c : Zig.Ptr
  deriving Inhabited

inductive pools_refusedExit where
  | ret (v : BitVec 32)
  | br10 (v : BitVec 32)
  | br46 (v : Bool)
  | br53 (v : Bool)
  | br42

def pools_refused [Ext] (p0 : BitVec 8) : Zig.ConcM Tgt (BitVec 32) := do
  let s1 ← Zig.allocStack 32 8
  let s19 ← Zig.allocStack 32 8
  let s26 ← Zig.allocStack 32 8
  let s33 ← Zig.allocStack 40 8
  let e ← ((do
    let i1 ← pure (← get).a
    let i2 ← pure i1
    let _i3 ← Zig.store (α := Zig.Slice) 8 i2 (⟨(⟨some 11, 0⟩ : Zig.Ptr), (2 : BitVec 64)⟩ : Zig.Slice)
    let i4 ← Zig.callMC (Zig.ptrProject i1 (·.add 16))
    let _i5 ← Zig.store (α := BitVec 64) 8 i4 (0 : BitVec 64)
    let i6 ← Zig.callMC (Zig.ptrProject i1 (·.add 24))
    let _i7 ← Zig.store (α := Option (Zig.Ptr)) 8 i6 none
    let _i8 ← Zig.callMC (Loose_add i1 (0 : BitVec 64))
    let _i9 ← Zig.callMC (Loose_add i1 (1 : BitVec 64))
    match ← ((do
      let i11 ← Zig.callMC (Loose_allocator i1)
      let i12 ← Zig.callC (client i11 p0)
      let i13 ← pure (Zig.isNonErr i12)
      if i13 then (do
        let i15 ← Zig.callRC (Zig.unwrapPayload i12)
        pure (.br10 i15))
      else (do
        let _i17 ← Zig.callRC (Zig.unwrapErr i12)
        pure (.br10 (1000 : BitVec 32)))) : Zig.CM Tgt pools_refusedLocals pools_refusedExit) with
    | .br10 v10 => (do
      let i19 ← pure (← get).t
      let i20 ← pure i19
      let _i21 ← Zig.store (α := Zig.Slice) 8 i20 (⟨(⟨some 13, 0⟩ : Zig.Ptr), (1 : BitVec 64)⟩ : Zig.Slice)
      let i22 ← Zig.callMC (Zig.ptrProject i19 (·.add 16))
      let _i23 ← Zig.store (α := BitVec 64) 8 i22 (0 : BitVec 64)
      let i24 ← Zig.callMC (Zig.ptrProject i19 (·.add 24))
      let _i25 ← Zig.store (α := Option (Zig.Ptr)) 8 i24 none
      let i26 ← pure (← get).b
      let i27 ← pure i26
      let _i28 ← Zig.store (α := Zig.Slice) 8 i27 (⟨(⟨some 14, 0⟩ : Zig.Ptr), (1 : BitVec 64)⟩ : Zig.Slice)
      let i29 ← Zig.callMC (Zig.ptrProject i26 (·.add 16))
      let _i30 ← Zig.store (α := BitVec 64) 8 i29 (0 : BitVec 64)
      let i31 ← Zig.callMC (Zig.ptrProject i26 (·.add 24))
      let _i32 ← Zig.store (α := Option (Zig.Ptr)) 8 i31 none
      let i33 ← pure (← get).c
      let i34 ← pure i33
      let _i35 ← Zig.store (α := Zig.Slice) 8 i34 (⟨(⟨some 11, 0⟩ : Zig.Ptr), (2 : BitVec 64)⟩ : Zig.Slice)
      let i36 ← Zig.callMC (Zig.ptrProject i33 (·.add 16))
      let _i37 ← Zig.store (α := BitVec 64) 8 i36 (0 : BitVec 64)
      let i38 ← Zig.callMC (Zig.ptrProject i33 (·.add 24))
      let _i39 ← Zig.store (α := BitVec 64) 8 i38 (0 : BitVec 64)
      let i40 ← Zig.callMC (Zig.ptrProject i33 (·.add 32))
      let _i41 ← Zig.store (α := Option (Zig.Ptr)) 8 i40 none
      match ← ((do
        let i43 ← Zig.callMC (Tails_allocator i19)
        let i44 ← Zig.callC (refuses i43 p0)
        let i45 ← pure (!i44)
        match ← ((do
          if i45 then (do
            pure (.br46 true))
          else (do
            let i49 ← Zig.callMC (Blocks_allocator i26)
            let i50 ← Zig.callC (refuses i49 p0)
            let i51 ← pure (!i50)
            pure (.br46 i51))) : Zig.CM Tgt pools_refusedLocals pools_refusedExit) with
        | .br46 v46 => (do
          match ← ((do
            if v46 then (do
              pure (.br53 true))
            else (do
              let i56 ← Zig.callMC (Counted_allocator i33)
              let i57 ← Zig.callC (refuses i56 p0)
              let i58 ← pure (!i57)
              pure (.br53 i58))) : Zig.CM Tgt pools_refusedLocals pools_refusedExit) with
          | .br53 v53 => (do
            if v53 then (do
              pure (.ret (2000 : BitVec 32)))
            else (do
              pure .br42))
          | e => pure e)
        | e => pure e) : Zig.CM Tgt pools_refusedLocals pools_refusedExit) with
      | .br42 => (do
        pure (.ret v10))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt pools_refusedLocals pools_refusedExit).run' { (default : pools_refusedLocals) with a := s1, t := s19, b := s26, c := s33 }
  Zig.free s33
  Zig.free s26
  Zig.free s19
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] pools_refused

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch [Ext] : Tgt → Zig.ConcM Tgt Unit :=
  fun t => nomatch t

attribute [zig_run] dispatch

end AllocPools.Gen