-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace TupleMemory.V0_17_1.Fields

structure Cfg where
  a : BitVec 8
  b : BitVec 16
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Cfg :=
  Zig.Enc.record 4 2 (fun (v : Cfg) => (v.a, v.b)) (fun t => ({ a := t.1, b := t.2 } : Cfg)) (Zig.Enc.Parts.cons 2 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 16))))

structure Buf where
  bytes : Vector (BitVec 8) 4
  len : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Buf :=
  Zig.Enc.record 16 8 (fun (v : Buf) => (v.bytes, v.len)) (fun t => ({ bytes := t.1, len := t.2 } : Buf)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (Vector (BitVec 8) 4)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 64))))

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["Odd", "Big", "Other", "ConcurrencyUnavailable", "Canceled", "InputOutput", "SystemResources", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "WouldBlock", "AccessDenied", "LockViolation", "Unexpected", "EndOfStream", "DiskQuota", "FileTooBig", "NoSpaceLeft", "DeviceBusy", "PermissionDenied", "BrokenPipe", "NotOpenForWriting", "NoDevice", "FileBusy", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "Unseekable", "Unimplemented", "CorruptedData", "ReadFailed", "NotTerminalDevice", "NonResizable", "LockedMemoryLimitExceeded", "OutOfMemory", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "Unsupported", "WriteFailed", "Overflow", "InvalidDebugInfo", "MissingDebugInfo", "UnsupportedDebugInfo", "StreamTooLong", "NoSymtab", "NoStrtab", "BadSymtab", "TruncatedElfFile", "InvalidCompressedSection", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfClass", "InvalidElfEndian", "MemoryMappingNotSupported", "CrcMismatch", "MappingAlreadyExists", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "InvalidCharacter", "UnsupportedAddrSize", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidOperand", "InvalidRegister", "UnsupportedRegister", "UnsupportedDwarfVersion", "UnsupportedAugmentation", "IncompatibleRegisterSize", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "WindowTooSmall", "Closed", "ParseFailed", "UnresolvedScope", "InvalidEnd", "Incomplete", "NonCanonical", "InvalidDnsPacket", "InvalidHostName", "SectionOversize", "ThreadQuotaExceeded", "SizeTooSmall", "InvalidSyscallParameters"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: tuple_fields.ge
  ((letI : Zig.Enc (Option (Zig.ErrName)) := Zig.optionalErrorEnc (⟨#["Big", "Odd"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.Enc.encode (none : Option (Zig.ErrName))), 2, .global),
  -- 1: tuple_fields.gt
  ((letI : Zig.Enc (Option (Zig.ErrName) × BitVec 64) := Zig.Enc.tupleCons 0 (Zig.optionalErrorEnc (⟨#["Big", "Odd"], by decide, by decide⟩ : Zig.ErrorDomain)) (Zig.Enc.tupleLast 16 8 8 (inferInstance : Zig.Enc (BitVec 64))); Zig.Enc.encode (((none, (0 : BitVec 64)) : Option (Zig.ErrName) × BitVec 64) : Option (Zig.ErrName) × BitVec 64)), 8, .global),
  -- 2: tuple_fields.gx
  (Zig.Enc.encode ((0 : BitVec 32) : BitVec 32), 4, .global),
  -- 3: tuple_fields.ga
  ((letI : Zig.Enc (Vector (BitVec 16 × BitVec 16) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 16)) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 16)))); Zig.Enc.encode ((#v[(((1 : BitVec 16), (2 : BitVec 16)) : BitVec 16 × BitVec 16), (((3 : BitVec 16), (4 : BitVec 16)) : BitVec 16 × BitVec 16)] : Vector (BitVec 16 × BitVec 16) 2) : Vector (BitVec 16 × BitVec 16) 2)), 2, .global),
  -- 4: tuple_fields.gc
  ((letI : Zig.Enc (BitVec 8 × BitVec 16) := Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 16))); Zig.Enc.encode ((((0 : BitVec 8), (0 : BitVec 16)) : BitVec 8 × BitVec 16) : BitVec 8 × BitVec 16)), 2, .global),
  -- 5: tuple_fields.gm
  ((letI : Zig.Enc (Unit × Unit × BitVec 16) := Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (Unit)) (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (Unit)) (Zig.Enc.tupleLast 2 2 0 (inferInstance : Zig.Enc (BitVec 16)))); Zig.Enc.encode ((((), (), (9 : BitVec 16)) : Unit × Unit × BitVec 16) : Unit × Unit × BitVec 16)), 2, .global),
  -- 6: tuple_fields.go
  ((letI : Zig.Enc (Option (BitVec 8 × BitVec 16)) := Zig.Enc.optionWith (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 16)))); Zig.Enc.encode (none : Option (BitVec 8 × BitVec 16))), 2, .global),
  -- 7: tuple_fields.gcfg
  (Zig.Enc.encode (({ a := (0 : BitVec 8), b := (0 : BitVec 16) } : Cfg) : Cfg), 2, .global)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure bumpFieldLocals where
  deriving Inhabited

inductive bumpFieldExit where
  | ret

def bumpField (p0 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let i1 ← pure p0
    let i2 ← Zig.load (BitVec 16) 2 i1
    let i3 ← pure (Zig.addWrap i2 (1 : BitVec 16))
    let _i4 ← Zig.store (α := BitVec 16) 2 i1 i3
    pure .ret) : Zig.MM bumpFieldLocals bumpFieldExit).run' (default : bumpFieldLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] bumpField

structure bumpItemLocals where
  deriving Inhabited

inductive bumpItemExit where
  | ret

def bumpItem (p0 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrProject p0 (·.add 2))
    let i2 ← Zig.load (BitVec 16) 2 i1
    let i3 ← pure (Zig.addWrap i2 (5 : BitVec 16))
    let _i4 ← Zig.store (α := BitVec 16) 2 i1 i3
    pure .ret) : Zig.MM bumpItemLocals bumpItemExit).run' (default : bumpItemLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] bumpItem

structure checkLocals where
  deriving Inhabited

inductive checkExit where
  | ret (v : Except Zig.ErrName (BitVec 32))
  | br1
  | br7

def check (p0 : BitVec 32) : Zig.Result (Except Zig.ErrName (BitVec 32)) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (p0 &&& (1 : BitVec 32))
      let i3 ← pure (i2 == (1 : BitVec 32))
      if i3 then (do
        pure (.ret (.error "Odd" : Except Zig.ErrName (BitVec 32))))
      else (do
        pure .br1)) : Zig.M checkLocals checkExit) with
    | .br1 => (do
      match ← ((do
        let i8 ← pure (Zig.gt false p0 (100 : BitVec 32))
        if i8 then (do
          pure (.ret (.error "Big" : Except Zig.ErrName (BitVec 32))))
        else (do
          pure .br7)) : Zig.M checkLocals checkExit) with
      | .br7 => (do
        let i12 ← Zig.add false p0 (1 : BitVec 32)
        let i13 ← pure ((.ok i12) : Except Zig.ErrName (BitVec 32))
        pure (.ret i13))
      | e => pure e)
    | e => pure e) : Zig.M checkLocals checkExit).run' (default : checkLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] check

structure firstLocals where
  deriving Inhabited

inductive firstExit where
  | ret (v : Option (Zig.ErrName))
  | br1 (v : Option (Zig.ErrName))

def first (p0 : BitVec 32) : Zig.Result (Option (Zig.ErrName)) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (p0 &&& (1 : BitVec 32))
      let i3 ← pure (i2 == (1 : BitVec 32))
      if i3 then (do
        pure (.br1 (some "Odd")))
      else (do
        pure (.br1 none))) : Zig.M firstLocals firstExit) with
    | .br1 v1 => (do
      pure (.ret v1))
    | e => pure e) : Zig.M firstLocals firstExit).run' (default : firstLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] first

structure coerceOptionalLocals where
  local4 : Zig.Ptr
  deriving Inhabited

inductive coerceOptionalExit where
  | ret (v : BitVec 32)
  | br12 (v : BitVec 32)
  | br8 (v : BitVec 32)

def coerceOptional (p0 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let s4 ← Zig.allocStack 2 2
  let e ← ((do
    let i1 ← Zig.callR (first p0)
    let _i2 ← (letI : Zig.Enc (Option (Zig.ErrName)) := Zig.optionalErrorEnc (⟨#["Big", "Odd"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.store (α := Option (Zig.ErrName)) 2 (⟨some 0, 0⟩ : Zig.Ptr) i1)
    let i3 ← (letI : Zig.Enc (Option (Zig.ErrName)) := Zig.optionalErrorEnc (⟨#["Big", "Odd"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.load (Option (Zig.ErrName)) 2 (⟨some 0, 0⟩ : Zig.Ptr))
    let i4 ← pure (← get).local4
    let _i5 ← (letI : Zig.Enc (Option (Zig.ErrName)) := Zig.optionalErrorEnc (⟨#["Big", "Odd"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.store (α := Option (Zig.ErrName)) 2 i4 i3)
    let i6 ← pure (i4)
    let i7 ← (letI : Zig.Enc (Option (Zig.ErrName)) := Zig.optionalErrorEnc (⟨#["Big", "Odd", "Other"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.load (Option (Zig.ErrName)) 2 i6)
    match ← ((do
      let i9 ← pure ((i7).isSome)
      if i9 then (do
        let i11 ← Zig.optPayload i7
        match ← ((do
          let i13 ← pure (i11 == "Odd")
          if i13 then (do
            pure (.br12 (1 : BitVec 32)))
          else (do
            pure (.br12 (2 : BitVec 32)))) : Zig.MM coerceOptionalLocals coerceOptionalExit) with
        | .br12 v12 => (do
          pure (.br8 v12))
        | e => pure e)
      else (do
        pure (.br8 (0 : BitVec 32)))) : Zig.MM coerceOptionalLocals coerceOptionalExit) with
    | .br8 v8 => (do
      pure (.ret v8))
    | e => pure e) : Zig.MM coerceOptionalLocals coerceOptionalExit).run' { (default : coerceOptionalLocals) with local4 := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] coerceOptional

structure windowLocals where
  deriving Inhabited

inductive windowExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))
  | br2
  | br16

def window (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Except Zig.ErrName (Zig.Slice)) := do
  let e ← ((do
    match ← ((do
      let i3 ← pure p0
      let i4 ← Zig.load (BitVec 64) 8 i3
      let i5 ← pure (p1)
      let i6 ← pure (i4)
      let i7 ← pure (Zig.gt false i5 i6)
      if i7 then (do
        pure (.ret (.error "Big" : Except Zig.ErrName (Zig.Slice))))
      else (do
        pure .br2)) : Zig.MM windowLocals windowExit) with
    | .br2 => (do
      let i11 ← Zig.callM (Zig.ptrProject p0 (·.add 8))
      let i12 ← pure (i11)
      let i13 ← pure i12
      let i14 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
      let i15 ← pure (Zig.le false p1 (4 : BitVec 64))
      match ← ((do
        if i15 then (do
          pure .br16)
        else (do
          throw (.site windowLocals 19 .outOfBounds))) : Zig.MM windowLocals windowExit) with
      | .br16 => (do
        let i21 ← Zig.callM (Zig.checkSliceEnd (4 : BitVec 64) (0 : BitVec 64) i14 0 >>= fun _ => pure (⟨i13, i14⟩ : Zig.Slice))
        let i22 ← pure ((.ok i21) : Except Zig.ErrName (Zig.Slice))
        pure (.ret i22))
      | e => pure e)
    | e => pure e) : Zig.MM windowLocals windowExit).run' (default : windowLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] window

structure viewLocals where
  local3 : Zig.Ptr
  deriving Inhabited

inductive viewExit where
  | ret (v : Except Zig.ErrName (Zig.Slice))

def view (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Except Zig.ErrName (Zig.Slice)) := do
  let s3 ← Zig.allocStack 24 8
  let e ← ((do
    let i2 ← Zig.callM (window p0 p1)
    let i3 ← pure (← get).local3
    let _i4 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["Big", "Odd"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.store (α := Except Zig.ErrName (Zig.Slice)) 8 i3 i2)
    let i5 ← pure (i3)
    let i6 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Slice)) := Zig.errorUnionEnc (⟨#["Big", "Odd", "Other"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Zig.Slice))); Zig.load (Except Zig.ErrName (Zig.Slice)) 8 i5)
    pure (.ret i6)) : Zig.MM viewLocals viewExit).run' { (default : viewLocals) with local3 := s3 }
  Zig.free s3
  match e with
  | .ret v => pure v

attribute [zig_run] view

structure coercePayloadLocals where
  b : Zig.Ptr
  deriving Inhabited

inductive coercePayloadExit where
  | ret (v : BitVec 64)
  | br13 (v : Zig.Slice)

def coercePayload (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let s1 ← Zig.allocStack 16 8
  let e ← ((do
    let i1 ← pure (← get).b
    let i2 ← Zig.callM (Zig.ptrProject i1 (·.add 8))
    let i3 ← pure i2
    let _i4 ← Zig.store (α := BitVec 8) 1 i3 (1 : BitVec 8)
    let i5 ← Zig.callM (Zig.ptrProject i2 (·.elem 1 (1 : BitVec 64)))
    let _i6 ← Zig.store (α := BitVec 8) 1 i5 (2 : BitVec 8)
    let i7 ← Zig.callM (Zig.ptrProject i2 (·.elem 1 (2 : BitVec 64)))
    let _i8 ← Zig.store (α := BitVec 8) 1 i7 (3 : BitVec 8)
    let i9 ← Zig.callM (Zig.ptrProject i2 (·.elem 1 (3 : BitVec 64)))
    let _i10 ← Zig.store (α := BitVec 8) 1 i9 (4 : BitVec 8)
    let i11 ← pure i1
    let _i12 ← Zig.store (α := BitVec 64) 8 i11 (4 : BitVec 64)
    match ← ((do
      let i14 ← Zig.callM (view i1 p0)
      let i15 ← pure (Zig.isNonErr i14)
      if i15 then (do
        let i17 ← Zig.callR (Zig.unwrapPayload i14)
        pure (.br13 i17))
      else (do
        let _i19 ← Zig.callR (Zig.unwrapErr i14)
        pure (.ret (99 : BitVec 64)))) : Zig.MM coercePayloadLocals coercePayloadExit) with
    | .br13 v13 => (do
      let i21 ← pure v13.len
      pure (.ret i21))
    | e => pure e) : Zig.MM coercePayloadLocals coercePayloadExit).run' { (default : coercePayloadLocals) with b := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] coercePayload

structure coerceTupleLocals where
  local6 : Zig.Ptr
  deriving Inhabited

inductive coerceTupleExit where
  | ret (v : BitVec 64)
  | br10 (v : BitVec 64)

def coerceTuple (p0 : BitVec 32) : Zig.MemM (BitVec 64) := do
  let s6 ← Zig.allocStack 16 8
  let e ← ((do
    let i1 ← Zig.callR (first p0)
    let _i2 ← (letI : Zig.Enc (Option (Zig.ErrName)) := Zig.optionalErrorEnc (⟨#["Big", "Odd"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.store (α := Option (Zig.ErrName)) 2 (⟨some 1, 0⟩ : Zig.Ptr) i1)
    let i3 ← Zig.intCast false false 64 p0 (safe := false)
    let _i4 ← Zig.store (α := BitVec 64) 8 (⟨some 1, 8⟩ : Zig.Ptr) i3
    let i5 ← (letI : Zig.Enc (Option (Zig.ErrName) × BitVec 64) := Zig.Enc.tupleCons 0 (Zig.optionalErrorEnc (⟨#["Big", "Odd"], by decide, by decide⟩ : Zig.ErrorDomain)) (Zig.Enc.tupleLast 16 8 8 (inferInstance : Zig.Enc (BitVec 64))); Zig.load (Option (Zig.ErrName) × BitVec 64) 8 (⟨some 1, 0⟩ : Zig.Ptr))
    let i6 ← pure (← get).local6
    let _i7 ← (letI : Zig.Enc (Option (Zig.ErrName) × BitVec 64) := Zig.Enc.tupleCons 0 (Zig.optionalErrorEnc (⟨#["Big", "Odd"], by decide, by decide⟩ : Zig.ErrorDomain)) (Zig.Enc.tupleLast 16 8 8 (inferInstance : Zig.Enc (BitVec 64))); Zig.store (α := Option (Zig.ErrName) × BitVec 64) 8 i6 i5)
    let i8 ← pure (i6)
    let i9 ← (letI : Zig.Enc (Option (Zig.ErrName) × BitVec 64) := Zig.Enc.tupleCons 0 (Zig.optionalErrorEnc (⟨#["Big", "Odd", "Other"], by decide, by decide⟩ : Zig.ErrorDomain)) (Zig.Enc.tupleLast 16 8 8 (inferInstance : Zig.Enc (BitVec 64))); Zig.load (Option (Zig.ErrName) × BitVec 64) 8 i8)
    match ← ((do
      let i11 ← pure ((i9).1)
      let i12 ← pure ((i11).isSome)
      if i12 then (do
        let i14 ← pure ((i9).2)
        let i15 ← Zig.add false (100 : BitVec 64) i14
        pure (.br10 i15))
      else (do
        let i17 ← pure ((i9).2)
        pure (.br10 i17))) : Zig.MM coerceTupleLocals coerceTupleExit) with
    | .br10 v10 => (do
      pure (.ret v10))
    | e => pure e) : Zig.MM coerceTupleLocals coerceTupleExit).run' { (default : coerceTupleLocals) with local6 := s6 }
  Zig.free s6
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] coerceTuple

structure widenLocals where
  deriving Inhabited

inductive widenExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def widen (p0 : BitVec 32) : Zig.Result (Except Zig.ErrName (BitVec 32)) := do
  let e ← ((do
    let i1 ← Zig.call (check p0)
    let i2 ← pure (i1)
    pure (.ret i2)) : Zig.M widenLocals widenExit).run' (default : widenLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] widen

structure coerceUnionLocals where
  deriving Inhabited

inductive coerceUnionExit where
  | ret (v : BitVec 32)
  | br5 (v : BitVec 32)

def coerceUnion (p0 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i1 ← Zig.store (α := BitVec 32) 4 (⟨some 2, 0⟩ : Zig.Ptr) p0
    let i2 ← Zig.load (BitVec 32) 4 (⟨some 2, 0⟩ : Zig.Ptr)
    let i3 ← Zig.callR (widen i2)
    let i4 ← pure (Zig.isNonErr i3)
    match ← ((do
      if i4 then (do
        let i7 ← Zig.callR (Zig.unwrapPayload i3)
        pure (.br5 i7))
      else (do
        let i9 ← Zig.callR (Zig.unwrapErr i3)
        if i9 == "Odd" then (do
          pure (.br5 (1000 : BitVec 32)))
        else (do
          if i9 == "Big" then (do
            pure (.br5 (2000 : BitVec 32)))
          else (do
            if i9 == "Other" then (do
              pure (.br5 (3000 : BitVec 32)))
            else (do
              throw (.site coerceUnionLocals 11 .panic)))))) : Zig.MM coerceUnionLocals coerceUnionExit) with
    | .br5 v5 => (do
      pure (.ret v5))
    | e => pure e) : Zig.MM coerceUnionLocals coerceUnionExit).run' (default : coerceUnionLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] coerceUnion

structure comptimeArrayLocals where
  deriving Inhabited

inductive comptimeArrayExit where
  | ret (v : BitVec 32)
  | br4

def comptimeArray (p0 : BitVec 64) (p1 : BitVec 16) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i2 ← Zig.store (α := BitVec 16) 2 (⟨some 3, 2⟩ : Zig.Ptr) p1
    let i3 ← pure (Zig.lt false p0 (2 : BitVec 64))
    match ← ((do
      if i3 then (do
        pure .br4)
      else (do
        throw (.site comptimeArrayLocals 7 .outOfBounds))) : Zig.MM comptimeArrayLocals comptimeArrayExit) with
    | .br4 => (do
      let i9 ← Zig.callM (Zig.checkIndex (2 : BitVec 64) p0) >>= fun _ => Zig.callM (Zig.ptrProject (⟨some 3, 0⟩ : Zig.Ptr) (·.elem 4 p0))
      let i10 ← pure i9
      let i11 ← Zig.load (BitVec 16) 2 i10
      let _i12 ← Zig.callM (Zig.checkIndex (2 : BitVec 64) p0) >>= fun _ => Zig.callM (Zig.ptrProject (⟨some 3, 0⟩ : Zig.Ptr) (·.elem 4 p0))
      let i13 ← Zig.intCast false false 32 i11 (safe := false)
      let i14 ← Zig.add false i13 (5 : BitVec 32)
      let i15 ← Zig.callM (Zig.checkIndex (2 : BitVec 64) p0) >>= fun _ => Zig.callM (Zig.ptrProject (⟨some 3, 0⟩ : Zig.Ptr) (·.elem 4 p0))
      let i16 ← Zig.callM (Zig.ptrProject i15 (·.add 2))
      let i17 ← Zig.load (BitVec 16) 2 i16
      let i18 ← Zig.intCast false false 32 i17 (safe := false)
      let i19 ← Zig.add false i14 i18
      pure (.ret i19))
    | e => pure e) : Zig.MM comptimeArrayLocals comptimeArrayExit).run' (default : comptimeArrayLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] comptimeArray

structure comptimeByteAtLocals where
  deriving Inhabited

inductive comptimeByteAtExit where
  | ret (v : BitVec 8)
  | br6

def comptimeByteAt (p0 : BitVec 8) (p1 : BitVec 16) (p2 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let e ← ((do
    let _i3 ← Zig.store (α := BitVec 8) 1 (⟨some 4, 0⟩ : Zig.Ptr) p0
    let _i4 ← Zig.store (α := BitVec 16) 2 (⟨some 4, 2⟩ : Zig.Ptr) p1
    let i5 ← pure (Zig.lt false p2 (4 : BitVec 64))
    match ← ((do
      if i5 then (do
        pure .br6)
      else (do
        throw (.site comptimeByteAtLocals 9 .outOfBounds))) : Zig.MM comptimeByteAtLocals comptimeByteAtExit) with
    | .br6 => (do
      let i11 ← Zig.callM (Zig.checkIndex (4 : BitVec 64) p2 >>= fun _ => Zig.load (BitVec 8) 1 ((⟨some 4, 0⟩ : Zig.Ptr).elem 1 p2))
      pure (.ret i11))
    | e => pure e) : Zig.MM comptimeByteAtLocals comptimeByteAtExit).run' (default : comptimeByteAtLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] comptimeByteAt

structure comptimeFieldPtrLocals where
  deriving Inhabited

inductive comptimeFieldPtrExit where
  | ret (v : BitVec 16)

def comptimeFieldPtr (p0 : BitVec 16) : Zig.MemM (BitVec 16) := do
  let e ← ((do
    let _i1 ← Zig.store (α := BitVec 8) 1 (⟨some 4, 0⟩ : Zig.Ptr) (1 : BitVec 8)
    let _i2 ← Zig.store (α := BitVec 16) 2 (⟨some 4, 2⟩ : Zig.Ptr) p0
    let _i3 ← Zig.callM (bumpItem (⟨some 4, 0⟩ : Zig.Ptr))
    let i4 ← Zig.load (BitVec 16) 2 (⟨some 4, 2⟩ : Zig.Ptr)
    pure (.ret i4)) : Zig.MM comptimeFieldPtrLocals comptimeFieldPtrExit).run' (default : comptimeFieldPtrLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] comptimeFieldPtr

structure comptimeMixedLocals where
  deriving Inhabited

inductive comptimeMixedExit where
  | ret (v : BitVec 64)

def comptimeMixed (p0 : BitVec 16) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.load (BitVec 16) 2 (⟨some 5, 0⟩ : Zig.Ptr)
    let i2 ← pure (Zig.addWrap i1 p0)
    let _i3 ← Zig.store (α := BitVec 16) 2 (⟨some 5, 0⟩ : Zig.Ptr) i2
    let i4 ← Zig.load (BitVec 16) 2 (⟨some 5, 0⟩ : Zig.Ptr)
    let i5 ← Zig.intCast false false 64 i4 (safe := false)
    let i6 ← Zig.add false (1099511627779 : BitVec 64) i5
    pure (.ret i6)) : Zig.MM comptimeMixedLocals comptimeMixedExit).run' (default : comptimeMixedLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] comptimeMixed

structure comptimeOptionalLocals where
  deriving Inhabited

inductive comptimeOptionalExit where
  | ret (v : BitVec 32)
  | br5

def comptimeOptional (p0 : BitVec 8) (p1 : BitVec 16) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i2 ← (letI : Zig.Enc (BitVec 8 × BitVec 16) := Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 16))); Zig.optSetSome (BitVec 8 × BitVec 16) (⟨some 6, 0⟩ : Zig.Ptr))
    let _i3 ← Zig.store (α := BitVec 8) 1 (⟨some 6, 0⟩ : Zig.Ptr) p0
    let _i4 ← Zig.store (α := BitVec 16) 2 (⟨some 6, 2⟩ : Zig.Ptr) p1
    match ← ((do
      let i6 ← (letI : Zig.Enc (Option (BitVec 8 × BitVec 16)) := Zig.Enc.optionWith (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 16)))); Zig.load (Option (BitVec 8 × BitVec 16)) 2 (⟨some 6, 0⟩ : Zig.Ptr))
      let i7 ← pure ((i6).isSome)
      if i7 then (do
        let i9 ← Zig.optPayload i6
        let i10 ← pure ((i9).1)
        let i11 ← Zig.intCast false false 32 i10 (safe := false)
        let i12 ← Zig.add false i11 (5 : BitVec 32)
        let i13 ← pure ((i9).2)
        let i14 ← Zig.intCast false false 32 i13 (safe := false)
        let i15 ← Zig.add false i12 i14
        pure (.ret i15))
      else (do
        pure .br5)) : Zig.MM comptimeOptionalLocals comptimeOptionalExit) with
    | .br5 => (do
      pure (.ret (0 : BitVec 32)))
    | e => pure e) : Zig.MM comptimeOptionalLocals comptimeOptionalExit).run' (default : comptimeOptionalLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] comptimeOptional

structure parentLocals where
  deriving Inhabited

inductive parentExit where
  | ret (v : Zig.Ptr)

def parent (p0 : Zig.Ptr) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← (do let q ← pure p0; Zig.callM (Zig.checkParent 4 2 q >>= fun _ => pure q))
    let i2 ← pure (i1)
    pure (.ret i2)) : Zig.MM parentLocals parentExit).run' (default : parentLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] parent

structure comptimeParentLocals where
  deriving Inhabited

inductive comptimeParentExit where
  | ret (v : BitVec 32)

def comptimeParent (p0 : BitVec 8) (p1 : BitVec 16) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i2 ← Zig.store (α := BitVec 8) 1 (⟨some 7, 2⟩ : Zig.Ptr) p0
    let _i3 ← Zig.store (α := BitVec 16) 2 (⟨some 7, 0⟩ : Zig.Ptr) p1
    let i4 ← Zig.callM (parent (⟨some 7, 0⟩ : Zig.Ptr))
    let i5 ← Zig.callM (Zig.ptrProject i4 (·.add 2))
    let i6 ← Zig.load (BitVec 8) 1 i5
    let i7 ← pure i4
    let i8 ← Zig.load (BitVec 16) 2 i7
    let i9 ← Zig.intCast false false 16 i6 (safe := false)
    let i10 ← Zig.add false i9 i8
    let i11 ← Zig.intCast false false 32 i10 (safe := false)
    pure (.ret i11)) : Zig.MM comptimeParentLocals comptimeParentExit).run' (default : comptimeParentLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] comptimeParent

structure comptimeStructLocals where
  deriving Inhabited

inductive comptimeStructExit where
  | ret (v : BitVec 32)

def comptimeStruct (p0 : BitVec 8) (p1 : BitVec 16) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i2 ← Zig.store (α := BitVec 8) 1 (⟨some 7, 2⟩ : Zig.Ptr) p0
    let _i3 ← Zig.store (α := BitVec 16) 2 (⟨some 7, 0⟩ : Zig.Ptr) p1
    let _i4 ← Zig.callM (bumpField (⟨some 7, 0⟩ : Zig.Ptr))
    let i5 ← Zig.load (Cfg) 2 (⟨some 7, 0⟩ : Zig.Ptr)
    let i6 ← pure ((i5).a)
    let i7 ← Zig.intCast false false 32 i6 (safe := false)
    let i8 ← Zig.add false i7 (7 : BitVec 32)
    let i9 ← pure ((i5).b)
    let i10 ← Zig.intCast false false 32 i9 (safe := false)
    let i11 ← Zig.add false i8 i10
    pure (.ret i11)) : Zig.MM comptimeStructLocals comptimeStructExit).run' (default : comptimeStructLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] comptimeStruct

structure comptimeTupleLocals where
  deriving Inhabited

inductive comptimeTupleExit where
  | ret (v : BitVec 32)

def comptimeTuple (p0 : BitVec 8) (p1 : BitVec 16) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i2 ← Zig.store (α := BitVec 8) 1 (⟨some 4, 0⟩ : Zig.Ptr) p0
    let _i3 ← Zig.store (α := BitVec 16) 2 (⟨some 4, 2⟩ : Zig.Ptr) p1
    let i4 ← (letI : Zig.Enc (BitVec 8 × BitVec 16) := Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 16))); Zig.load (BitVec 8 × BitVec 16) 2 (⟨some 4, 0⟩ : Zig.Ptr))
    let i5 ← pure ((i4).1)
    let i6 ← Zig.intCast false false 32 i5 (safe := false)
    let i7 ← Zig.add false i6 (5 : BitVec 32)
    let i8 ← pure ((i4).2)
    let i9 ← Zig.intCast false false 32 i8 (safe := false)
    let i10 ← Zig.add false i7 i9
    pure (.ret i10)) : Zig.MM comptimeTupleLocals comptimeTupleExit).run' (default : comptimeTupleLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] comptimeTuple

structure sum__anon_2f826290bfb9Locals where
  local1 : BitVec 32
  deriving Inhabited

inductive sum__anon_2f826290bfb9Exit where
  | ret (v : BitVec 32)

def sum__anon_2f826290bfb9 (p0 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with local1 := p0 })
    let i5 ← pure ((← get).local1)
    let i6 ← Zig.add false (5 : BitVec 32) i5
    let i7 ← Zig.add false i6 (6 : BitVec 32)
    pure (.ret i7)) : Zig.M sum__anon_2f826290bfb9Locals sum__anon_2f826290bfb9Exit).run' (default : sum__anon_2f826290bfb9Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] sum__anon_2f826290bfb9

structure literalLocals where
  deriving Inhabited

inductive literalExit where
  | ret (v : BitVec 32)

def literal (p0 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← Zig.call (sum__anon_2f826290bfb9 i1)
    pure (.ret i2)) : Zig.M literalLocals literalExit).run' (default : literalLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] literal

end TupleMemory.V0_17_1.Fields