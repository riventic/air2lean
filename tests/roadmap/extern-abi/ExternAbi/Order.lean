-- air2lean-profile: {"admission":"weak-exports","allocator_model":"translated","correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace ExternAbi.Order

structure zigc_c_stdlib_qsort_r_Context where
  base : Zig.Ptr
  size : BitVec 64
  compare : Zig.Ptr
  arg : Option (Zig.Ptr)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc zigc_c_stdlib_qsort_r_Context :=
  Zig.Enc.record 32 8 (fun (v : zigc_c_stdlib_qsort_r_Context) => (v.base, v.size, v.compare, v.arg)) (fun t => ({ base := t.1, size := t.2.1, compare := t.2.2.1, arg := t.2.2.2 } : zigc_c_stdlib_qsort_r_Context)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.last 24 (inferInstance : Zig.Enc (Option (Zig.Ptr)))))))

structure sort_pdq_Range where
  a : BitVec 64
  b : BitVec 64
  limit : BitVec 64
  leftmost : Bool
  balanced : Bool
  partitioned : Bool
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc sort_pdq_Range :=
  Zig.Enc.record 32 8 (fun (v : sort_pdq_Range) => (v.a, v.b, v.limit, v.leftmost, v.balanced, v.partitioned)) (fun t => ({ a := t.1, b := t.2.1, limit := t.2.2.1, leftmost := t.2.2.2.1, balanced := t.2.2.2.2.1, partitioned := t.2.2.2.2.2 } : sort_pdq_Range)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.cons 24 (inferInstance : Zig.Enc (Bool)) (Zig.Enc.Parts.cons 25 (inferInstance : Zig.Enc (Bool)) (Zig.Enc.Parts.last 26 (inferInstance : Zig.Enc (Bool))))))))

inductive sort_pdq_Hint where
  | increasing
  | decreasing
  | unknown
  deriving Repr, Inhabited, DecidableEq

def sort_pdq_Hint.toBits : sort_pdq_Hint → BitVec 2
  | .increasing => (0 : BitVec 2)
  | .decreasing => (1 : BitVec 2)
  | .unknown => (2 : BitVec 2)

def sort_pdq_Hint.tags : Zig.TagTree sort_pdq_Hint :=
  (.node (.node .nil 0 .increasing .nil) 1 .decreasing (.node .nil 2 .unknown .nil))

def sort_pdq_Hint.ofInt? (v : Int) : Option sort_pdq_Hint := Zig.TagTree.find? sort_pdq_Hint.tags v

def sort_pdq_Hint.isNamed (_ : sort_pdq_Hint) : Bool := true

instance : Zig.Packed sort_pdq_Hint 2 where
  toBits := sort_pdq_Hint.toBits
  ofBits b := (sort_pdq_Hint.ofInt? (Zig.val false b)).getD default
  valid b := (sort_pdq_Hint.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc sort_pdq_Hint where
  size := 1
  align := 1
  encode v := (Zig.intEncExt .little false 2).encode v.toBits
  decode bs := do
    let b : BitVec 2 ← (Zig.intEncExt .little false 2).decode bs
    match sort_pdq_Hint.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive math_Order where
  | gt
  | lt
  | eq
  deriving Repr, Inhabited, DecidableEq

def math_Order.toBits : math_Order → BitVec 2
  | .gt => (0 : BitVec 2)
  | .lt => (1 : BitVec 2)
  | .eq => (2 : BitVec 2)

def math_Order.tags : Zig.TagTree math_Order :=
  (.node (.node .nil 0 .gt .nil) 1 .lt (.node .nil 2 .eq .nil))

def math_Order.ofInt? (v : Int) : Option math_Order := Zig.TagTree.find? math_Order.tags v

def math_Order.isNamed (_ : math_Order) : Bool := true

instance : Zig.Packed math_Order 2 where
  toBits := math_Order.toBits
  ofBits b := (math_Order.ofInt? (Zig.val false b)).getD default
  valid b := (math_Order.ofInt? (Zig.val false b)).isSome

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["PermissionDenied", "SystemResources", "Unsupported", "Unexpected", "DiskQuota", "FileTooBig", "InputOutput", "NoSpaceLeft", "DeviceBusy", "AccessDenied", "BrokenPipe", "NotOpenForWriting", "LockViolation", "WouldBlock", "NoDevice", "FileBusy", "Canceled", "Unimplemented", "CorruptedData", "EndOfStream", "ReadFailed", "Unseekable", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "OutOfMemory", "ConcurrencyUnavailable", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "NotTerminalDevice", "NonResizable", "LockedMemoryLimitExceeded", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "WriteFailed", "Overflow", "InvalidDebugInfo", "MissingDebugInfo", "UnsupportedDebugInfo", "StreamTooLong", "NoSymtab", "NoStrtab", "BadSymtab", "TruncatedElfFile", "InvalidCompressedSection", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfClass", "InvalidElfEndian", "MemoryMappingNotSupported", "CrcMismatch", "MappingAlreadyExists", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "InvalidCharacter", "UnsupportedAddrSize", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidOperand", "InvalidRegister", "UnsupportedRegister", "UnsupportedDwarfVersion", "UnsupportedAugmentation", "IncompatibleRegisterSize", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "WindowTooSmall", "Closed", "ParseFailed", "UnresolvedScope", "InvalidEnd", "Incomplete", "NonCanonical", "InvalidDnsPacket", "InvalidHostName", "SectionOversize", "ThreadQuotaExceeded", "SizeTooSmall", "LimitTooBig", "InvalidSyscallParameters"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: order.counted
  (#[.undef], 1, .constGlobal),
  -- 1: order.up
  (#[.undef], 1, .constGlobal),
  -- 2: order.down
  (#[.undef], 1, .constGlobal),
  -- 3: zigc:c.stdlib.qsort__struct_1.wrap
  (#[.undef], 1, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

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

structure math_ceilPowerOfTwoPromote__anon_75e203999fd6Locals where
  deriving Inhabited

inductive math_ceilPowerOfTwoPromote__anon_75e203999fd6Exit where
  | ret (v : BitVec 65)
  | br9

def math_ceilPowerOfTwoPromote__anon_75e203999fd6 (p0 : BitVec 64) : Zig.Result (BitVec 65) := do
  let e ← ((do
    let i1 ← pure (p0 != (0 : BitVec 64))
    let _i2 ← Zig.call (debug_assert i1)
    let i3 ← Zig.sub false p0 (1 : BitVec 64)
    let i4 ← pure (Zig.clz 7 i3)
    let i5 ← Zig.intCast false false 16 i4 (safe := false)
    let i6 ← Zig.sub false (64 : BitVec 16) i5
    let i7 ← Zig.intCast false false 7 i6
    let i8 ← pure (Zig.lt false i7 (65 : BitVec 7))
    match ← ((do
      if i8 then (do
        pure .br9)
      else (do
        throw (.site math_ceilPowerOfTwoPromote__anon_75e203999fd6Locals 12 .overflow))) : Zig.M math_ceilPowerOfTwoPromote__anon_75e203999fd6Locals math_ceilPowerOfTwoPromote__anon_75e203999fd6Exit) with
    | .br9 => (do
      let i14 ← pure (Zig.shl (1 : BitVec 65) i7)
      pure (.ret i14))
    | e => pure e) : Zig.M math_ceilPowerOfTwoPromote__anon_75e203999fd6Locals math_ceilPowerOfTwoPromote__anon_75e203999fd6Exit).run' (default : math_ceilPowerOfTwoPromote__anon_75e203999fd6Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] math_ceilPowerOfTwoPromote__anon_75e203999fd6

structure math_ceilPowerOfTwo__anon_7ef8fa90eef8Locals where
  deriving Inhabited

inductive math_ceilPowerOfTwo__anon_7ef8fa90eef8Exit where
  | ret (v : Except Zig.ErrName (BitVec 64))
  | br2

def math_ceilPowerOfTwo__anon_7ef8fa90eef8 (p0 : BitVec 64) : Zig.Result (Except Zig.ErrName (BitVec 64)) := do
  let e ← ((do
    let i1 ← Zig.call (math_ceilPowerOfTwoPromote__anon_75e203999fd6 p0)
    match ← ((do
      let i3 ← pure ((18446744073709551616 : BitVec 65) &&& i1)
      let i4 ← pure (i3 != (0 : BitVec 65))
      if i4 then (do
        pure (.ret (.error "Overflow" : Except Zig.ErrName (BitVec 64))))
      else (do
        pure .br2)) : Zig.M math_ceilPowerOfTwo__anon_7ef8fa90eef8Locals math_ceilPowerOfTwo__anon_7ef8fa90eef8Exit) with
    | .br2 => (do
      let i8 ← Zig.intCast false false 64 i1
      let i9 ← pure ((.ok i8) : Except Zig.ErrName (BitVec 64))
      pure (.ret i9))
    | e => pure e) : Zig.M math_ceilPowerOfTwo__anon_7ef8fa90eef8Locals math_ceilPowerOfTwo__anon_7ef8fa90eef8Exit).run' (default : math_ceilPowerOfTwo__anon_7ef8fa90eef8Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] math_ceilPowerOfTwo__anon_7ef8fa90eef8

structure math_ceilPowerOfTwoAssert__anon_5fb7f609f71bLocals where
  deriving Inhabited

inductive math_ceilPowerOfTwoAssert__anon_5fb7f609f71bExit where
  | ret (v : BitVec 64)
  | br1 (v : BitVec 64)

def math_ceilPowerOfTwoAssert__anon_5fb7f609f71b (p0 : BitVec 64) : Zig.Result (BitVec 64) := do
  let e ← ((do
    match ← ((do
      let i2 ← Zig.call (math_ceilPowerOfTwo__anon_7ef8fa90eef8 p0)
      let i3 ← pure (Zig.isNonErr i2)
      if i3 then (do
        let i5 ← Zig.call (Zig.unwrapPayload i2)
        pure (.br1 i5))
      else (do
        let i7 ← Zig.call (Zig.unwrapErr i2)
        let _i8 ← pure (i7)
        throw (.site math_ceilPowerOfTwoAssert__anon_5fb7f609f71bLocals 9 .panic))) : Zig.M math_ceilPowerOfTwoAssert__anon_5fb7f609f71bLocals math_ceilPowerOfTwoAssert__anon_5fb7f609f71bExit) with
    | .br1 v1 => (do
      pure (.ret v1))
    | e => pure e) : Zig.M math_ceilPowerOfTwoAssert__anon_5fb7f609f71bLocals math_ceilPowerOfTwoAssert__anon_5fb7f609f71bExit).run' (default : math_ceilPowerOfTwoAssert__anon_5fb7f609f71bLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] math_ceilPowerOfTwoAssert__anon_5fb7f609f71b

structure math_log2_int__anon_605f24763ac4Locals where
  deriving Inhabited

inductive math_log2_int__anon_605f24763ac4Exit where
  | ret (v : BitVec 6)

def math_log2_int__anon_605f24763ac4 (p0 : BitVec 64) : Zig.Result (BitVec 6) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← pure (i1 != (0 : BitVec 64))
    let _i3 ← Zig.call (debug_assert i2)
    let i4 ← pure (Zig.clz 7 p0)
    let i5 ← Zig.intCast false false 16 i4 (safe := false)
    let i6 ← Zig.sub false (63 : BitVec 16) i5
    let i7 ← Zig.intCast false false 6 i6
    pure (.ret i7)) : Zig.M math_log2_int__anon_605f24763ac4Locals math_log2_int__anon_605f24763ac4Exit).run' (default : math_log2_int__anon_605f24763ac4Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_log2_int__anon_605f24763ac4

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

structure math_order__anon_460c95054abcLocals where
  deriving Inhabited

inductive math_order__anon_460c95054abcExit where
  | ret (v : math_Order)

def math_order__anon_460c95054abc (p0 : BitVec 32) : Zig.Result (math_Order) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← pure (i1 == (0 : BitVec 32))
    if i2 then (do
      pure (.ret math_Order.eq))
    else (do
      let i5 ← pure (p0)
      let i6 ← pure (Zig.lt true i5 (0 : BitVec 32))
      if i6 then (do
        pure (.ret math_Order.lt))
      else (do
        let i9 ← pure (p0)
        let i10 ← pure (Zig.gt true i9 (0 : BitVec 32))
        if i10 then (do
          pure (.ret math_Order.gt))
        else (do
          throw (.site math_order__anon_460c95054abcLocals 13 .unreachable))))) : Zig.M math_order__anon_460c95054abcLocals math_order__anon_460c95054abcExit).run' (default : math_order__anon_460c95054abcLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] math_order__anon_460c95054abc

structure math_sub__anon_b9091a243743Locals where
  deriving Inhabited

inductive math_sub__anon_b9091a243743Exit where
  | ret (v : Except Zig.ErrName (BitVec 64))
  | br3

def math_sub__anon_b9091a243743 (p0 : BitVec 64) (p1 : BitVec 64) : Zig.Result (Except Zig.ErrName (BitVec 64)) := do
  let e ← ((do
    let i2 ← pure (Zig.subWithOverflow false p0 p1)
    match ← ((do
      let i4 ← pure ((i2).2)
      let i5 ← pure (i4 != (0 : BitVec 1))
      if i5 then (do
        pure (.ret (.error "Overflow" : Except Zig.ErrName (BitVec 64))))
      else (do
        pure .br3)) : Zig.M math_sub__anon_b9091a243743Locals math_sub__anon_b9091a243743Exit) with
    | .br3 => (do
      let i9 ← pure ((i2).1)
      let i10 ← pure ((.ok i9) : Except Zig.ErrName (BitVec 64))
      pure (.ret i10))
    | e => pure e) : Zig.M math_sub__anon_b9091a243743Locals math_sub__anon_b9091a243743Exit).run' (default : math_sub__anon_b9091a243743Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] math_sub__anon_b9091a243743

structure upLocals where
  a : Option (Zig.Ptr)
  b : Option (Zig.Ptr)
  x : BitVec 32
  y : BitVec 32
  deriving Inhabited

inductive upExit where
  | ret (v : BitVec 32)
  | br11
  | br18
  | br30
  | br37
  | br44 (v : BitVec 32)

def up (p0 : Option (Zig.Ptr)) (p1 : Option (Zig.Ptr)) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with a := p0 })
    let _i5 ← modify (fun s => { s with b := p1 })
    let i7 ← pure ((← get).a)
    let i8 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.optPtrAddr i7)))
    let i9 ← pure (i8 &&& (3 : BitVec 64))
    let i10 ← pure (i9 == (0 : BitVec 64))
    match ← ((do
      if i10 then (do
        pure .br11)
      else (do
        throw (.site upLocals 14 .panic))) : Zig.MM upLocals upExit) with
    | .br11 => (do
      let i16 ← (do Zig.callM ((i7).forM (fun p => Zig.checkAlign 4 p)); pure (Zig.ptrOfOptional i7))
      let i17 ← Zig.callM (do pure (!(← Zig.ptrIsNull i16)))
      match ← ((do
        if i17 then (do
          pure .br18)
        else (do
          throw (.site upLocals 21 .panic))) : Zig.MM upLocals upExit) with
      | .br18 => (do
        let i23 ← Zig.load (BitVec 32) 4 i16
        let _i24 ← modify (fun s => { s with x := i23 })
        let i26 ← pure ((← get).b)
        let i27 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.optPtrAddr i26)))
        let i28 ← pure (i27 &&& (3 : BitVec 64))
        let i29 ← pure (i28 == (0 : BitVec 64))
        match ← ((do
          if i29 then (do
            pure .br30)
          else (do
            throw (.site upLocals 33 .panic))) : Zig.MM upLocals upExit) with
        | .br30 => (do
          let i35 ← (do Zig.callM ((i26).forM (fun p => Zig.checkAlign 4 p)); pure (Zig.ptrOfOptional i26))
          let i36 ← Zig.callM (do pure (!(← Zig.ptrIsNull i35)))
          match ← ((do
            if i36 then (do
              pure .br37)
            else (do
              throw (.site upLocals 40 .panic))) : Zig.MM upLocals upExit) with
          | .br37 => (do
            let i42 ← Zig.load (BitVec 32) 4 i35
            let _i43 ← modify (fun s => { s with y := i42 })
            match ← ((do
              let i45 ← pure ((← get).x)
              let i46 ← pure ((← get).y)
              let i47 ← pure (i45)
              let i48 ← pure (i46)
              let i49 ← pure (Zig.lt true i47 i48)
              if i49 then (do
                pure (.br44 (-(1 : BitVec 32))))
              else (do
                let i52 ← pure ((← get).x)
                let i53 ← pure ((← get).y)
                let i54 ← pure (i52)
                let i55 ← pure (i53)
                let i56 ← pure (Zig.gt true i54 i55)
                let i57 ← pure (if i56 then 1 else 0 : BitVec 1)
                let i58 ← Zig.intCast false true 32 i57 (safe := false)
                pure (.br44 i58))) : Zig.MM upLocals upExit) with
            | .br44 v44 => (do
              pure (.ret v44))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM upLocals upExit).run' (default : upLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] up

structure downLocals where
  a : Option (Zig.Ptr)
  b : Option (Zig.Ptr)
  deriving Inhabited

inductive downExit where
  | ret (v : BitVec 32)

def down (p0 : Option (Zig.Ptr)) (p1 : Option (Zig.Ptr)) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with a := p0 })
    let _i5 ← modify (fun s => { s with b := p1 })
    let i6 ← pure ((← get).b)
    let i7 ← pure ((← get).a)
    let i8 ← Zig.callM (up i6 i7)
    pure (.ret i8)) : Zig.MM downLocals downExit).run' (default : downLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] down

structure zigc_c_stdlib_qsort__struct_1_wrapLocals where
  deriving Inhabited

inductive zigc_c_stdlib_qsort__struct_1_wrapExit where
  | ret (v : BitVec 32)
  | br4

def zigc_c_stdlib_qsort__struct_1_wrap (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : Option (Zig.Ptr)) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i3 ← Zig.callR (Zig.optPtrIsSome p2)
    match ← ((do
      if i3 then (do
        pure .br4)
      else (do
        throw (.site zigc_c_stdlib_qsort__struct_1_wrapLocals 7 .panic))) : Zig.MM zigc_c_stdlib_qsort__struct_1_wrapLocals zigc_c_stdlib_qsort__struct_1_wrapExit) with
    | .br4 => (do
      let i9 ← Zig.optPayload p2
      let i10 ← pure (i9)
      let i11 ← (if i10 == (⟨some 1, 0⟩ : Zig.Ptr) then (do Zig.callM (up (← Zig.callM (Zig.abiPtrOpt ({ nonNull := false, align := 1, sentinel := none } : Zig.AbiPtrReq) p0)) (← Zig.callM (Zig.abiPtrOpt ({ nonNull := false, align := 1, sentinel := none } : Zig.AbiPtrReq) p1)))) else if i10 == (⟨some 2, 0⟩ : Zig.Ptr) then (do Zig.callM (down (← Zig.callM (Zig.abiPtrOpt ({ nonNull := false, align := 1, sentinel := none } : Zig.AbiPtrReq) p0)) (← Zig.callM (Zig.abiPtrOpt ({ nonNull := false, align := 1, sentinel := none } : Zig.AbiPtrReq) p1)))) else throw .illegal)
      pure (.ret i11))
    | e => pure e) : Zig.MM zigc_c_stdlib_qsort__struct_1_wrapLocals zigc_c_stdlib_qsort__struct_1_wrapExit).run' (default : zigc_c_stdlib_qsort__struct_1_wrapLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] zigc_c_stdlib_qsort__struct_1_wrap

structure countedLocals where
  a : Option (Zig.Ptr)
  b : Option (Zig.Ptr)
  count : Option (Zig.Ptr)
  deriving Inhabited

inductive countedExit where
  | ret (v : BitVec 32)
  | br13
  | br20

def counted (p0 : Option (Zig.Ptr)) (p1 : Option (Zig.Ptr)) (p2 : Option (Zig.Ptr)) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with a := p0 })
    let _i6 ← modify (fun s => { s with b := p1 })
    let _i8 ← modify (fun s => { s with count := p2 })
    let i9 ← pure ((← get).count)
    let i10 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.optPtrAddr i9)))
    let i11 ← pure (i10 &&& (3 : BitVec 64))
    let i12 ← pure (i11 == (0 : BitVec 64))
    match ← ((do
      if i12 then (do
        pure .br13)
      else (do
        throw (.site countedLocals 16 .panic))) : Zig.MM countedLocals countedExit) with
    | .br13 => (do
      let i18 ← (do Zig.callM ((i9).forM (fun p => Zig.checkAlign 4 p)); pure (Zig.ptrOfOptional i9))
      let i19 ← Zig.callM (do pure (!(← Zig.ptrIsNull i18)))
      match ← ((do
        if i19 then (do
          pure .br20)
        else (do
          throw (.site countedLocals 23 .panic))) : Zig.MM countedLocals countedExit) with
      | .br20 => (do
        let i25 ← Zig.callM (Zig.ptrRequireNonNull i18)
        let i26 ← Zig.load (BitVec 32) 4 i25
        let i27 ← Zig.add true i26 (1 : BitVec 32)
        let _i28 ← Zig.store (α := BitVec 32) 4 i25 i27
        let i29 ← pure ((← get).a)
        let i30 ← pure ((← get).b)
        let i31 ← Zig.callM (up i29 i30)
        pure (.ret i31))
      | e => pure e)
    | e => pure e) : Zig.MM countedLocals countedExit).run' (default : countedLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] counted

structure zigc_c_stdlib_qsort_r_Context_lessThanLocals where
  deriving Inhabited

inductive zigc_c_stdlib_qsort_r_Context_lessThanExit where
  | ret (v : Bool)

def zigc_c_stdlib_qsort_r_Context_lessThan (p0 : zigc_c_stdlib_qsort_r_Context) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Bool) := do
  let e ← ((do
    let i3 ← pure ((p0).compare)
    let i4 ← pure ((p0).base)
    let i5 ← pure ((p0).size)
    let i6 ← Zig.mul false p1 i5
    let i7 ← Zig.callM (Zig.ptrProject i4 (·.elem 1 i6))
    let i8 ← pure (i7)
    let i9 ← pure ((p0).base)
    let i10 ← pure ((p0).size)
    let i11 ← Zig.mul false p2 i10
    let i12 ← Zig.callM (Zig.ptrProject i9 (·.elem 1 i11))
    let i13 ← pure (i12)
    let i14 ← pure ((p0).arg)
    let i15 ← (if i3 == (⟨some 3, 0⟩ : Zig.Ptr) then Zig.callM (zigc_c_stdlib_qsort__struct_1_wrap i8 i13 i14) else if i3 == (⟨some 0, 0⟩ : Zig.Ptr) then (do Zig.callM (counted (← Zig.callM (Zig.abiPtrOpt ({ nonNull := false, align := 1, sentinel := none } : Zig.AbiPtrReq) i8)) (← Zig.callM (Zig.abiPtrOpt ({ nonNull := false, align := 1, sentinel := none } : Zig.AbiPtrReq) i13)) i14)) else throw .illegal)
    let i16 ← pure (i15)
    let i17 ← pure (Zig.lt true i16 (0 : BitVec 32))
    pure (.ret i17)) : Zig.MM zigc_c_stdlib_qsort_r_Context_lessThanLocals zigc_c_stdlib_qsort_r_Context_lessThanExit).run' (default : zigc_c_stdlib_qsort_r_Context_lessThanLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] zigc_c_stdlib_qsort_r_Context_lessThan

structure zigc_c_stdlib_qsort_r_Context_swapLocals where
  local17 : BitVec 64
  deriving Inhabited

inductive zigc_c_stdlib_qsort_r_Context_swapExit where
  | ret
  | br22
  | br30
  | br27
  | rep28

def zigc_c_stdlib_qsort_r_Context_swap.again28 : zigc_c_stdlib_qsort_r_Context_swapExit → Bool
  | .rep28 => true
  | _ => false

def zigc_c_stdlib_qsort_r_Context_swap.loop28 (i9 : Zig.Slice) (i16 : Zig.Slice) (i19 : BitVec 64) : Zig.MM zigc_c_stdlib_qsort_r_Context_swapLocals zigc_c_stdlib_qsort_r_Context_swapExit := do
  Zig.callM Zig.tick
  let i29 ← pure ((← get).local17)
  match ← ((do
    let i31 ← pure (i29)
    let i32 ← pure (i19)
    let i33 ← pure (Zig.lt false i31 i32)
    if i33 then (do
      let i35 ← Zig.callM (Zig.checkIndex i9.len i29) >>= fun _ => Zig.callM (Zig.ptrProject i9.ptr (·.elem 1 i29))
      let i36 ← Zig.callM (Zig.checkIndex i16.len i29) >>= fun _ => Zig.callM (Zig.ptrProject i16.ptr (·.elem 1 i29))
      let i37 ← Zig.load (BitVec 8) 1 i35
      let i38 ← Zig.load (BitVec 8) 1 i36
      let _i39 ← Zig.store (α := BitVec 8) 1 i35 i38
      let _i40 ← Zig.store (α := BitVec 8) 1 i36 i37
      pure .br30)
    else (do
      pure .br27)) : Zig.MM zigc_c_stdlib_qsort_r_Context_swapLocals zigc_c_stdlib_qsort_r_Context_swapExit) with
  | .br30 => (do
    let i43 ← Zig.add false i29 (1 : BitVec 64) (safe := false)
    let _i44 ← modify (fun s => { s with local17 := i43 })
    pure .rep28)
  | e => pure e

def zigc_c_stdlib_qsort_r_Context_swap (p0 : zigc_c_stdlib_qsort_r_Context) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure ((p0).base)
    let i4 ← pure ((p0).size)
    let i5 ← Zig.mul false p1 i4
    let i6 ← pure ((p0).size)
    let i7 ← Zig.callM (Zig.ptrProject i3 (·.elem 1 i5))
    let _i8 ← Zig.add false i5 i6 (safe := false)
    let i9 ← pure (⟨i7, i6⟩ : Zig.Slice)
    let i10 ← pure ((p0).base)
    let i11 ← pure ((p0).size)
    let i12 ← Zig.mul false p2 i11
    let i13 ← pure ((p0).size)
    let i14 ← Zig.callM (Zig.ptrProject i10 (·.elem 1 i12))
    let _i15 ← Zig.add false i12 i13 (safe := false)
    let i16 ← pure (⟨i14, i13⟩ : Zig.Slice)
    let _i18 ← modify (fun s => { s with local17 := (0 : BitVec 64) })
    let i19 ← pure i9.len
    let i20 ← pure i16.len
    let i21 ← pure (i19 == i20)
    match ← ((do
      if i21 then (do
        pure .br22)
      else (do
        throw (.site zigc_c_stdlib_qsort_r_Context_swapLocals 25 .panic))) : Zig.MM zigc_c_stdlib_qsort_r_Context_swapLocals zigc_c_stdlib_qsort_r_Context_swapExit) with
    | .br22 => (do
      match ← ((do
        Zig.loop (zigc_c_stdlib_qsort_r_Context_swap.loop28 i9 i16 i19) zigc_c_stdlib_qsort_r_Context_swap.again28) : Zig.MM zigc_c_stdlib_qsort_r_Context_swapLocals zigc_c_stdlib_qsort_r_Context_swapExit) with
      | .br27 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.MM zigc_c_stdlib_qsort_r_Context_swapLocals zigc_c_stdlib_qsort_r_Context_swapExit).run' (default : zigc_c_stdlib_qsort_r_Context_swapLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] zigc_c_stdlib_qsort_r_Context_swap.loop28 zigc_c_stdlib_qsort_r_Context_swap

structure sort_insertionContext__anon_60e06abf3885Locals where
  i : BitVec 64
  j : BitVec 64
  deriving Inhabited

inductive sort_insertionContext__anon_60e06abf3885Exit where
  | ret
  | br29 (v : Bool)
  | br24
  | br22
  | br18
  | br12
  | br10
  | rep23
  | rep11

def sort_insertionContext__anon_60e06abf3885.again23 : sort_insertionContext__anon_60e06abf3885Exit → Bool
  | .rep23 => true
  | _ => false

def sort_insertionContext__anon_60e06abf3885.again11 : sort_insertionContext__anon_60e06abf3885Exit → Bool
  | .rep11 => true
  | _ => false

def sort_insertionContext__anon_60e06abf3885.loop23 (p0 : BitVec 64) (p2 : zigc_c_stdlib_qsort_r_Context) : Zig.MM sort_insertionContext__anon_60e06abf3885Locals sort_insertionContext__anon_60e06abf3885Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i25 ← pure ((← get).j)
    let i26 ← pure (i25)
    let i27 ← pure (p0)
    let i28 ← pure (Zig.gt false i26 i27)
    match ← ((do
      if i28 then (do
        let i31 ← pure ((← get).j)
        let i32 ← pure ((← get).j)
        let i33 ← Zig.sub false i32 (1 : BitVec 64)
        let i34 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_lessThan p2 i31 i33)
        pure (.br29 i34))
      else (do
        pure (.br29 false))) : Zig.MM sort_insertionContext__anon_60e06abf3885Locals sort_insertionContext__anon_60e06abf3885Exit) with
    | .br29 v29 => (do
      if v29 then (do
        let i38 ← pure ((← get).j)
        let i39 ← pure ((← get).j)
        let i40 ← Zig.sub false i39 (1 : BitVec 64)
        let _i41 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_swap p2 i38 i40)
        let i42 ← pure ((← get).j)
        let i43 ← Zig.sub false i42 (1 : BitVec 64)
        let _i44 ← modify (fun s => { s with j := i43 })
        pure .br24)
      else (do
        pure .br22))
    | e => pure e) : Zig.MM sort_insertionContext__anon_60e06abf3885Locals sort_insertionContext__anon_60e06abf3885Exit) with
  | .br24 => (do
    pure .rep23)
  | e => pure e

def sort_insertionContext__anon_60e06abf3885.loop11 (p0 : BitVec 64) (p1 : BitVec 64) (p2 : zigc_c_stdlib_qsort_r_Context) : Zig.MM sort_insertionContext__anon_60e06abf3885Locals sort_insertionContext__anon_60e06abf3885Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i13 ← pure ((← get).i)
    let i14 ← pure (i13)
    let i15 ← pure (p1)
    let i16 ← pure (Zig.lt false i14 i15)
    if i16 then (do
      match ← ((do
        let i20 ← pure ((← get).i)
        let _i21 ← modify (fun s => { s with j := i20 })
        match ← ((do
          Zig.loop (sort_insertionContext__anon_60e06abf3885.loop23 p0 p2) sort_insertionContext__anon_60e06abf3885.again23) : Zig.MM sort_insertionContext__anon_60e06abf3885Locals sort_insertionContext__anon_60e06abf3885Exit) with
        | .br22 => (do
          pure .br18)
        | e => pure e) : Zig.MM sort_insertionContext__anon_60e06abf3885Locals sort_insertionContext__anon_60e06abf3885Exit) with
      | .br18 => (do
        let i49 ← pure ((← get).i)
        let i50 ← Zig.add false i49 (1 : BitVec 64)
        let _i51 ← modify (fun s => { s with i := i50 })
        pure .br12)
      | e => pure e)
    else (do
      pure .br10)) : Zig.MM sort_insertionContext__anon_60e06abf3885Locals sort_insertionContext__anon_60e06abf3885Exit) with
  | .br12 => (do
    pure .rep11)
  | e => pure e

def sort_insertionContext__anon_60e06abf3885 (p0 : BitVec 64) (p1 : BitVec 64) (p2 : zigc_c_stdlib_qsort_r_Context) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure (p0)
    let i4 ← pure (p1)
    let i5 ← pure (Zig.le false i3 i4)
    let _i6 ← Zig.callR (debug_assert i5)
    let i8 ← Zig.add false p0 (1 : BitVec 64)
    let _i9 ← modify (fun s => { s with i := i8 })
    match ← ((do
      Zig.loop (sort_insertionContext__anon_60e06abf3885.loop11 p0 p1 p2) sort_insertionContext__anon_60e06abf3885.again11) : Zig.MM sort_insertionContext__anon_60e06abf3885Locals sort_insertionContext__anon_60e06abf3885Exit) with
    | .br10 => (do
      pure .ret)
    | e => pure e) : Zig.MM sort_insertionContext__anon_60e06abf3885Locals sort_insertionContext__anon_60e06abf3885Exit).run' (default : sort_insertionContext__anon_60e06abf3885Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] sort_insertionContext__anon_60e06abf3885.loop23 sort_insertionContext__anon_60e06abf3885.loop11 sort_insertionContext__anon_60e06abf3885

structure sort_pdq_unguardedInsertionContext__anon_2070d7129c97Locals where
  i : BitVec 64
  j : BitVec 64
  deriving Inhabited

inductive sort_pdq_unguardedInsertionContext__anon_2070d7129c97Exit where
  | ret
  | br20
  | br18
  | br14
  | br8
  | br6
  | rep19
  | rep7

def sort_pdq_unguardedInsertionContext__anon_2070d7129c97.again19 : sort_pdq_unguardedInsertionContext__anon_2070d7129c97Exit → Bool
  | .rep19 => true
  | _ => false

def sort_pdq_unguardedInsertionContext__anon_2070d7129c97.again7 : sort_pdq_unguardedInsertionContext__anon_2070d7129c97Exit → Bool
  | .rep7 => true
  | _ => false

def sort_pdq_unguardedInsertionContext__anon_2070d7129c97.loop19 (p2 : zigc_c_stdlib_qsort_r_Context) : Zig.MM sort_pdq_unguardedInsertionContext__anon_2070d7129c97Locals sort_pdq_unguardedInsertionContext__anon_2070d7129c97Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i21 ← pure ((← get).j)
    let i22 ← pure ((← get).j)
    let i23 ← Zig.sub false i22 (1 : BitVec 64)
    let i24 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_lessThan p2 i21 i23)
    if i24 then (do
      let i26 ← pure ((← get).j)
      let i27 ← pure ((← get).j)
      let i28 ← Zig.sub false i27 (1 : BitVec 64)
      let _i29 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_swap p2 i26 i28)
      let i30 ← pure ((← get).j)
      let i31 ← Zig.sub false i30 (1 : BitVec 64)
      let _i32 ← modify (fun s => { s with j := i31 })
      pure .br20)
    else (do
      pure .br18)) : Zig.MM sort_pdq_unguardedInsertionContext__anon_2070d7129c97Locals sort_pdq_unguardedInsertionContext__anon_2070d7129c97Exit) with
  | .br20 => (do
    pure .rep19)
  | e => pure e

def sort_pdq_unguardedInsertionContext__anon_2070d7129c97.loop7 (p1 : BitVec 64) (p2 : zigc_c_stdlib_qsort_r_Context) : Zig.MM sort_pdq_unguardedInsertionContext__anon_2070d7129c97Locals sort_pdq_unguardedInsertionContext__anon_2070d7129c97Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i9 ← pure ((← get).i)
    let i10 ← pure (i9)
    let i11 ← pure (p1)
    let i12 ← pure (Zig.lt false i10 i11)
    if i12 then (do
      match ← ((do
        let i16 ← pure ((← get).i)
        let _i17 ← modify (fun s => { s with j := i16 })
        match ← ((do
          Zig.loop (sort_pdq_unguardedInsertionContext__anon_2070d7129c97.loop19 p2) sort_pdq_unguardedInsertionContext__anon_2070d7129c97.again19) : Zig.MM sort_pdq_unguardedInsertionContext__anon_2070d7129c97Locals sort_pdq_unguardedInsertionContext__anon_2070d7129c97Exit) with
        | .br18 => (do
          pure .br14)
        | e => pure e) : Zig.MM sort_pdq_unguardedInsertionContext__anon_2070d7129c97Locals sort_pdq_unguardedInsertionContext__anon_2070d7129c97Exit) with
      | .br14 => (do
        let i37 ← pure ((← get).i)
        let i38 ← Zig.add false i37 (1 : BitVec 64)
        let _i39 ← modify (fun s => { s with i := i38 })
        pure .br8)
      | e => pure e)
    else (do
      pure .br6)) : Zig.MM sort_pdq_unguardedInsertionContext__anon_2070d7129c97Locals sort_pdq_unguardedInsertionContext__anon_2070d7129c97Exit) with
  | .br8 => (do
    pure .rep7)
  | e => pure e

def sort_pdq_unguardedInsertionContext__anon_2070d7129c97 (p0 : BitVec 64) (p1 : BitVec 64) (p2 : zigc_c_stdlib_qsort_r_Context) : Zig.MemM (Unit) := do
  let e ← ((do
    let i4 ← Zig.add false p0 (1 : BitVec 64)
    let _i5 ← modify (fun s => { s with i := i4 })
    match ← ((do
      Zig.loop (sort_pdq_unguardedInsertionContext__anon_2070d7129c97.loop7 p1 p2) sort_pdq_unguardedInsertionContext__anon_2070d7129c97.again7) : Zig.MM sort_pdq_unguardedInsertionContext__anon_2070d7129c97Locals sort_pdq_unguardedInsertionContext__anon_2070d7129c97Exit) with
    | .br6 => (do
      pure .ret)
    | e => pure e) : Zig.MM sort_pdq_unguardedInsertionContext__anon_2070d7129c97Locals sort_pdq_unguardedInsertionContext__anon_2070d7129c97Exit).run' (default : sort_pdq_unguardedInsertionContext__anon_2070d7129c97Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] sort_pdq_unguardedInsertionContext__anon_2070d7129c97.loop19 sort_pdq_unguardedInsertionContext__anon_2070d7129c97.loop7 sort_pdq_unguardedInsertionContext__anon_2070d7129c97

structure sort_siftDown__anon_0b29b32c4800Locals where
  cur : BitVec 64
  child : BitVec 64
  deriving Inhabited

inductive sort_siftDown__anon_0b29b32c4800Exit where
  | ret
  | br10 (v : BitVec 64)
  | br6
  | br23
  | br38 (v : Bool)
  | br34
  | br48
  | br8
  | rep7

def sort_siftDown__anon_0b29b32c4800.again7 : sort_siftDown__anon_0b29b32c4800Exit → Bool
  | .rep7 => true
  | _ => false

def sort_siftDown__anon_0b29b32c4800.loop7 (p0 : BitVec 64) (p2 : BitVec 64) (p3 : zigc_c_stdlib_qsort_r_Context) : Zig.MM sort_siftDown__anon_0b29b32c4800Locals sort_siftDown__anon_0b29b32c4800Exit := do
  Zig.callM Zig.tick
  match ← ((do
    match ← ((do
      let i11 ← pure ((← get).cur)
      let i12 ← Zig.sub false i11 p0
      let i13 ← Zig.callR (math_mul__anon_44faaf286c79 i12 (2 : BitVec 64))
      let i14 ← pure (Zig.isNonErr i13)
      if i14 then (do
        let i16 ← Zig.callR (Zig.unwrapPayload i13)
        pure (.br10 i16))
      else (do
        let _i18 ← Zig.callR (Zig.unwrapErr i13)
        pure .br6)) : Zig.MM sort_siftDown__anon_0b29b32c4800Locals sort_siftDown__anon_0b29b32c4800Exit) with
    | .br10 v10 => (do
      let i20 ← Zig.add false v10 p0
      let i21 ← Zig.add false i20 (1 : BitVec 64)
      let _i22 ← modify (fun s => { s with child := i21 })
      match ← ((do
        let i24 ← pure ((← get).child)
        let i25 ← pure (i24)
        let i26 ← pure (p2)
        let i27 ← pure (Zig.lt false i25 i26)
        let i28 ← pure (!i27)
        if i28 then (do
          pure .br6)
        else (do
          pure .br23)) : Zig.MM sort_siftDown__anon_0b29b32c4800Locals sort_siftDown__anon_0b29b32c4800Exit) with
      | .br23 => (do
        let i32 ← pure ((← get).child)
        let i33 ← Zig.add false i32 (1 : BitVec 64)
        match ← ((do
          let i35 ← pure (i33)
          let i36 ← pure (p2)
          let i37 ← pure (Zig.lt false i35 i36)
          match ← ((do
            if i37 then (do
              let i40 ← pure ((← get).child)
              let i41 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_lessThan p3 i40 i33)
              pure (.br38 i41))
            else (do
              pure (.br38 false))) : Zig.MM sort_siftDown__anon_0b29b32c4800Locals sort_siftDown__anon_0b29b32c4800Exit) with
          | .br38 v38 => (do
            if v38 then (do
              let _i45 ← modify (fun s => { s with child := i33 })
              pure .br34)
            else (do
              pure .br34))
          | e => pure e) : Zig.MM sort_siftDown__anon_0b29b32c4800Locals sort_siftDown__anon_0b29b32c4800Exit) with
        | .br34 => (do
          match ← ((do
            let i49 ← pure ((← get).child)
            let i50 ← pure ((← get).cur)
            let i51 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_lessThan p3 i49 i50)
            if i51 then (do
              pure .br6)
            else (do
              pure .br48)) : Zig.MM sort_siftDown__anon_0b29b32c4800Locals sort_siftDown__anon_0b29b32c4800Exit) with
          | .br48 => (do
            let i55 ← pure ((← get).child)
            let i56 ← pure ((← get).cur)
            let _i57 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_swap p3 i55 i56)
            let i58 ← pure ((← get).child)
            let _i59 ← modify (fun s => { s with cur := i58 })
            pure .br8)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM sort_siftDown__anon_0b29b32c4800Locals sort_siftDown__anon_0b29b32c4800Exit) with
  | .br8 => (do
    pure .rep7)
  | e => pure e

def sort_siftDown__anon_0b29b32c4800 (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : zigc_c_stdlib_qsort_r_Context) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i5 ← modify (fun s => { s with cur := p1 })
    match ← ((do
      Zig.loop (sort_siftDown__anon_0b29b32c4800.loop7 p0 p2 p3) sort_siftDown__anon_0b29b32c4800.again7) : Zig.MM sort_siftDown__anon_0b29b32c4800Locals sort_siftDown__anon_0b29b32c4800Exit) with
    | .br6 => (do
      pure .ret)
    | e => pure e) : Zig.MM sort_siftDown__anon_0b29b32c4800Locals sort_siftDown__anon_0b29b32c4800Exit).run' (default : sort_siftDown__anon_0b29b32c4800Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] sort_siftDown__anon_0b29b32c4800.loop7 sort_siftDown__anon_0b29b32c4800

structure sort_heapContext__anon_56ca158c0f7fLocals where
  i : BitVec 64
  deriving Inhabited

inductive sort_heapContext__anon_56ca158c0f7fExit where
  | ret
  | br14
  | br12
  | br31
  | br29
  | rep13
  | rep30

def sort_heapContext__anon_56ca158c0f7f.again30 : sort_heapContext__anon_56ca158c0f7fExit → Bool
  | .rep30 => true
  | _ => false

def sort_heapContext__anon_56ca158c0f7f.again13 : sort_heapContext__anon_56ca158c0f7fExit → Bool
  | .rep13 => true
  | _ => false

def sort_heapContext__anon_56ca158c0f7f.loop30 (p0 : BitVec 64) (p2 : zigc_c_stdlib_qsort_r_Context) : Zig.MM sort_heapContext__anon_56ca158c0f7fLocals sort_heapContext__anon_56ca158c0f7fExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i32 ← pure ((← get).i)
    let i33 ← pure (i32)
    let i34 ← pure (p0)
    let i35 ← pure (Zig.gt false i33 i34)
    if i35 then (do
      let i37 ← pure ((← get).i)
      let i38 ← Zig.sub false i37 (1 : BitVec 64)
      let _i39 ← modify (fun s => { s with i := i38 })
      let i40 ← pure ((← get).i)
      let _i41 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_swap p2 p0 i40)
      let i42 ← pure ((← get).i)
      let _i43 ← Zig.callM (sort_siftDown__anon_0b29b32c4800 p0 p0 i42 p2)
      pure .br31)
    else (do
      pure .br29)) : Zig.MM sort_heapContext__anon_56ca158c0f7fLocals sort_heapContext__anon_56ca158c0f7fExit) with
  | .br31 => (do
    pure .rep30)
  | e => pure e

def sort_heapContext__anon_56ca158c0f7f.loop13 (p0 : BitVec 64) (p1 : BitVec 64) (p2 : zigc_c_stdlib_qsort_r_Context) : Zig.MM sort_heapContext__anon_56ca158c0f7fLocals sort_heapContext__anon_56ca158c0f7fExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i15 ← pure ((← get).i)
    let i16 ← pure (i15)
    let i17 ← pure (p0)
    let i18 ← pure (Zig.gt false i16 i17)
    if i18 then (do
      let i20 ← pure ((← get).i)
      let i21 ← Zig.sub false i20 (1 : BitVec 64)
      let _i22 ← modify (fun s => { s with i := i21 })
      let i23 ← pure ((← get).i)
      let _i24 ← Zig.callM (sort_siftDown__anon_0b29b32c4800 p0 i23 p1 p2)
      pure .br14)
    else (do
      pure .br12)) : Zig.MM sort_heapContext__anon_56ca158c0f7fLocals sort_heapContext__anon_56ca158c0f7fExit) with
  | .br14 => (do
    pure .rep13)
  | e => pure e

def sort_heapContext__anon_56ca158c0f7f (p0 : BitVec 64) (p1 : BitVec 64) (p2 : zigc_c_stdlib_qsort_r_Context) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure (p0)
    let i4 ← pure (p1)
    let i5 ← pure (Zig.le false i3 i4)
    let _i6 ← Zig.callR (debug_assert i5)
    let i8 ← Zig.sub false p1 p0
    let i9 ← Zig.divTrunc false i8 (2 : BitVec 64)
    let i10 ← Zig.add false p0 i9
    let _i11 ← modify (fun s => { s with i := i10 })
    match ← ((do
      Zig.loop (sort_heapContext__anon_56ca158c0f7f.loop13 p0 p1 p2) sort_heapContext__anon_56ca158c0f7f.again13) : Zig.MM sort_heapContext__anon_56ca158c0f7fLocals sort_heapContext__anon_56ca158c0f7fExit) with
    | .br12 => (do
      let _i28 ← modify (fun s => { s with i := p1 })
      match ← ((do
        Zig.loop (sort_heapContext__anon_56ca158c0f7f.loop30 p0 p2) sort_heapContext__anon_56ca158c0f7f.again30) : Zig.MM sort_heapContext__anon_56ca158c0f7fLocals sort_heapContext__anon_56ca158c0f7fExit) with
      | .br29 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.MM sort_heapContext__anon_56ca158c0f7fLocals sort_heapContext__anon_56ca158c0f7fExit).run' (default : sort_heapContext__anon_56ca158c0f7fLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] sort_heapContext__anon_56ca158c0f7f.loop30 sort_heapContext__anon_56ca158c0f7f.loop13 sort_heapContext__anon_56ca158c0f7f

structure sort_pdq_breakPatterns__anon_f34bc396fba2Locals where
  rand : BitVec 64
  i : BitVec 64
  other : BitVec 64
  deriving Inhabited

inductive sort_pdq_breakPatterns__anon_f34bc396fba2Exit where
  | ret
  | br4
  | br55
  | br33
  | br23
  | br21
  | rep22

def sort_pdq_breakPatterns__anon_f34bc396fba2.again22 : sort_pdq_breakPatterns__anon_f34bc396fba2Exit → Bool
  | .rep22 => true
  | _ => false

def sort_pdq_breakPatterns__anon_f34bc396fba2.loop22 (p0 : BitVec 64) (p2 : zigc_c_stdlib_qsort_r_Context) (i3 : BitVec 64) (i14 : BitVec 64) : Zig.MM sort_pdq_breakPatterns__anon_f34bc396fba2Locals sort_pdq_breakPatterns__anon_f34bc396fba2Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i24 ← pure ((← get).i)
    let i25 ← Zig.divTrunc false i3 (4 : BitVec 64)
    let i26 ← Zig.mul false i25 (2 : BitVec 64)
    let i27 ← Zig.add false p0 i26
    let i28 ← Zig.add false i27 (1 : BitVec 64)
    let i29 ← pure (i24)
    let i30 ← pure (i28)
    let i31 ← pure (Zig.le false i29 i30)
    if i31 then (do
      match ← ((do
        let i34 ← pure ((← get).rand)
        let i35 ← pure ((← get).rand)
        let i36 ← pure (Zig.shl i35 (13 : BitVec 6))
        let i37 ← pure (i34 ^^^ i36)
        let _i38 ← modify (fun s => { s with rand := i37 })
        let i39 ← pure ((← get).rand)
        let i40 ← pure ((← get).rand)
        let i41 ← pure (Zig.shr false i40 (7 : BitVec 6))
        let i42 ← pure (i39 ^^^ i41)
        let _i43 ← modify (fun s => { s with rand := i42 })
        let i44 ← pure ((← get).rand)
        let i45 ← pure ((← get).rand)
        let i46 ← pure (Zig.shl i45 (17 : BitVec 6))
        let i47 ← pure (i44 ^^^ i46)
        let _i48 ← modify (fun s => { s with rand := i47 })
        let i50 ← pure ((← get).rand)
        let i51 ← Zig.sub false i14 (1 : BitVec 64)
        let i52 ← pure (i50 &&& i51)
        let i53 ← Zig.intCast false false 64 i52
        let _i54 ← modify (fun s => { s with other := i53 })
        match ← ((do
          let i56 ← pure ((← get).other)
          let i57 ← pure (i56)
          let i58 ← pure (i3)
          let i59 ← pure (Zig.ge false i57 i58)
          if i59 then (do
            let i61 ← pure ((← get).other)
            let i62 ← Zig.sub false i61 i3
            let _i63 ← modify (fun s => { s with other := i62 })
            pure .br55)
          else (do
            pure .br55)) : Zig.MM sort_pdq_breakPatterns__anon_f34bc396fba2Locals sort_pdq_breakPatterns__anon_f34bc396fba2Exit) with
        | .br55 => (do
          let i66 ← pure ((← get).i)
          let i67 ← pure ((← get).other)
          let i68 ← Zig.add false p0 i67
          let _i69 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_swap p2 i66 i68)
          pure .br33)
        | e => pure e) : Zig.MM sort_pdq_breakPatterns__anon_f34bc396fba2Locals sort_pdq_breakPatterns__anon_f34bc396fba2Exit) with
      | .br33 => (do
        let i71 ← pure ((← get).i)
        let i72 ← Zig.add false i71 (1 : BitVec 64)
        let _i73 ← modify (fun s => { s with i := i72 })
        pure .br23)
      | e => pure e)
    else (do
      pure .br21)) : Zig.MM sort_pdq_breakPatterns__anon_f34bc396fba2Locals sort_pdq_breakPatterns__anon_f34bc396fba2Exit) with
  | .br23 => (do
    pure .rep22)
  | e => pure e

def sort_pdq_breakPatterns__anon_f34bc396fba2 (p0 : BitVec 64) (p1 : BitVec 64) (p2 : zigc_c_stdlib_qsort_r_Context) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← Zig.sub false p1 p0
    match ← ((do
      let i5 ← pure (i3)
      let i6 ← pure (Zig.lt false i5 (8 : BitVec 64))
      if i6 then (do
        pure .ret)
      else (do
        pure .br4)) : Zig.MM sort_pdq_breakPatterns__anon_f34bc396fba2Locals sort_pdq_breakPatterns__anon_f34bc396fba2Exit) with
    | .br4 => (do
      let i11 ← Zig.intCast false false 64 i3
      let _i12 ← modify (fun s => { s with rand := i11 })
      let i13 ← pure (i3)
      let i14 ← Zig.callR (math_ceilPowerOfTwoAssert__anon_5fb7f609f71b i13)
      let i16 ← Zig.divTrunc false i3 (4 : BitVec 64)
      let i17 ← Zig.mul false i16 (2 : BitVec 64)
      let i18 ← Zig.add false p0 i17
      let i19 ← Zig.sub false i18 (1 : BitVec 64)
      let _i20 ← modify (fun s => { s with i := i19 })
      match ← ((do
        Zig.loop (sort_pdq_breakPatterns__anon_f34bc396fba2.loop22 p0 p2 i3 i14) sort_pdq_breakPatterns__anon_f34bc396fba2.again22) : Zig.MM sort_pdq_breakPatterns__anon_f34bc396fba2Locals sort_pdq_breakPatterns__anon_f34bc396fba2Exit) with
      | .br21 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.MM sort_pdq_breakPatterns__anon_f34bc396fba2Locals sort_pdq_breakPatterns__anon_f34bc396fba2Exit).run' (default : sort_pdq_breakPatterns__anon_f34bc396fba2Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] sort_pdq_breakPatterns__anon_f34bc396fba2.loop22 sort_pdq_breakPatterns__anon_f34bc396fba2

structure sort_pdq_sort3__anon_f3372cc792f6Locals where
  deriving Inhabited

inductive sort_pdq_sort3__anon_f3372cc792f6Exit where
  | ret
  | br5
  | br14
  | br23

def sort_pdq_sort3__anon_f3372cc792f6 (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : Zig.Ptr) (p4 : zigc_c_stdlib_qsort_r_Context) : Zig.MemM (Unit) := do
  let e ← ((do
    match ← ((do
      let i6 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_lessThan p4 p1 p0)
      if i6 then (do
        let i8 ← Zig.load (BitVec 64) 8 p3
        let i9 ← Zig.add false i8 (1 : BitVec 64)
        let _i10 ← Zig.store (α := BitVec 64) 8 p3 i9
        let _i11 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_swap p4 p1 p0)
        pure .br5)
      else (do
        pure .br5)) : Zig.MM sort_pdq_sort3__anon_f3372cc792f6Locals sort_pdq_sort3__anon_f3372cc792f6Exit) with
    | .br5 => (do
      match ← ((do
        let i15 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_lessThan p4 p2 p1)
        if i15 then (do
          let i17 ← Zig.load (BitVec 64) 8 p3
          let i18 ← Zig.add false i17 (1 : BitVec 64)
          let _i19 ← Zig.store (α := BitVec 64) 8 p3 i18
          let _i20 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_swap p4 p2 p1)
          pure .br14)
        else (do
          pure .br14)) : Zig.MM sort_pdq_sort3__anon_f3372cc792f6Locals sort_pdq_sort3__anon_f3372cc792f6Exit) with
      | .br14 => (do
        match ← ((do
          let i24 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_lessThan p4 p1 p0)
          if i24 then (do
            let i26 ← Zig.load (BitVec 64) 8 p3
            let i27 ← Zig.add false i26 (1 : BitVec 64)
            let _i28 ← Zig.store (α := BitVec 64) 8 p3 i27
            let _i29 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_swap p4 p1 p0)
            pure .br23)
          else (do
            pure .br23)) : Zig.MM sort_pdq_sort3__anon_f3372cc792f6Locals sort_pdq_sort3__anon_f3372cc792f6Exit) with
        | .br23 => (do
          pure .ret)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM sort_pdq_sort3__anon_f3372cc792f6Locals sort_pdq_sort3__anon_f3372cc792f6Exit).run' (default : sort_pdq_sort3__anon_f3372cc792f6Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] sort_pdq_sort3__anon_f3372cc792f6

structure sort_pdq_chosePivot__anon_a81c9b7e40e3Locals where
  swaps : Zig.Ptr
  deriving Inhabited

inductive sort_pdq_chosePivot__anon_a81c9b7e40e3Exit where
  | ret (v : sort_pdq_Hint)
  | br20
  | br16
  | br40 (v : sort_pdq_Hint)

def sort_pdq_chosePivot__anon_a81c9b7e40e3 (p0 : BitVec 64) (p1 : BitVec 64) (p2 : Zig.Ptr) (p3 : zigc_c_stdlib_qsort_r_Context) : Zig.MemM (sort_pdq_Hint) := do
  let s14 ← Zig.allocStack 8 8
  let e ← ((do
    let i4 ← Zig.sub false p1 p0
    let i5 ← Zig.divTrunc false i4 (4 : BitVec 64)
    let i6 ← Zig.mul false i5 (1 : BitVec 64)
    let i7 ← Zig.add false p0 i6
    let i8 ← Zig.divTrunc false i4 (4 : BitVec 64)
    let i9 ← Zig.mul false i8 (2 : BitVec 64)
    let i10 ← Zig.add false p0 i9
    let i11 ← Zig.divTrunc false i4 (4 : BitVec 64)
    let i12 ← Zig.mul false i11 (3 : BitVec 64)
    let i13 ← Zig.add false p0 i12
    let i14 ← pure (← get).swaps
    let _i15 ← Zig.store (α := BitVec 64) 8 i14 (0 : BitVec 64)
    match ← ((do
      let i17 ← pure (i4)
      let i18 ← pure (Zig.ge false i17 (8 : BitVec 64))
      if i18 then (do
        match ← ((do
          let i21 ← pure (i4)
          let i22 ← pure (Zig.ge false i21 (50 : BitVec 64))
          if i22 then (do
            let i24 ← Zig.sub false i7 (1 : BitVec 64)
            let i25 ← Zig.add false i7 (1 : BitVec 64)
            let _i26 ← Zig.callM (sort_pdq_sort3__anon_f3372cc792f6 i24 i7 i25 i14 p3)
            let i27 ← Zig.sub false i10 (1 : BitVec 64)
            let i28 ← Zig.add false i10 (1 : BitVec 64)
            let _i29 ← Zig.callM (sort_pdq_sort3__anon_f3372cc792f6 i27 i10 i28 i14 p3)
            let i30 ← Zig.sub false i13 (1 : BitVec 64)
            let i31 ← Zig.add false i13 (1 : BitVec 64)
            let _i32 ← Zig.callM (sort_pdq_sort3__anon_f3372cc792f6 i30 i13 i31 i14 p3)
            pure .br20)
          else (do
            pure .br20)) : Zig.MM sort_pdq_chosePivot__anon_a81c9b7e40e3Locals sort_pdq_chosePivot__anon_a81c9b7e40e3Exit) with
        | .br20 => (do
          let _i35 ← Zig.callM (sort_pdq_sort3__anon_f3372cc792f6 i7 i10 i13 i14 p3)
          pure .br16)
        | e => pure e)
      else (do
        pure .br16)) : Zig.MM sort_pdq_chosePivot__anon_a81c9b7e40e3Locals sort_pdq_chosePivot__anon_a81c9b7e40e3Exit) with
    | .br16 => (do
      let _i38 ← Zig.store (α := BitVec 64) 8 p2 i10
      let i39 ← Zig.load (BitVec 64) 8 i14
      match ← ((do
        if i39 == (0 : BitVec 64) then (do
          pure (.br40 sort_pdq_Hint.increasing))
        else (do
          if i39 == (12 : BitVec 64) then (do
            pure (.br40 sort_pdq_Hint.decreasing))
          else (do
            pure (.br40 sort_pdq_Hint.unknown)))) : Zig.MM sort_pdq_chosePivot__anon_a81c9b7e40e3Locals sort_pdq_chosePivot__anon_a81c9b7e40e3Exit) with
      | .br40 v40 => (do
        pure (.ret v40))
      | e => pure e)
    | e => pure e) : Zig.MM sort_pdq_chosePivot__anon_a81c9b7e40e3Locals sort_pdq_chosePivot__anon_a81c9b7e40e3Exit).run' { (default : sort_pdq_chosePivot__anon_a81c9b7e40e3Locals) with swaps := s14 }
  Zig.free s14
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] sort_pdq_chosePivot__anon_a81c9b7e40e3

structure sort_pdq_reverseRange__anon_52a732c73329Locals where
  i : BitVec 64
  j : BitVec 64
  deriving Inhabited

inductive sort_pdq_reverseRange__anon_52a732c73329Exit where
  | ret
  | br10
  | br8
  | rep9

def sort_pdq_reverseRange__anon_52a732c73329.again9 : sort_pdq_reverseRange__anon_52a732c73329Exit → Bool
  | .rep9 => true
  | _ => false

def sort_pdq_reverseRange__anon_52a732c73329.loop9 (p2 : zigc_c_stdlib_qsort_r_Context) : Zig.MM sort_pdq_reverseRange__anon_52a732c73329Locals sort_pdq_reverseRange__anon_52a732c73329Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i11 ← pure ((← get).i)
    let i12 ← pure ((← get).j)
    let i13 ← pure (i11)
    let i14 ← pure (i12)
    let i15 ← pure (Zig.lt false i13 i14)
    if i15 then (do
      let i17 ← pure ((← get).i)
      let i18 ← pure ((← get).j)
      let _i19 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_swap p2 i17 i18)
      let i20 ← pure ((← get).i)
      let i21 ← Zig.add false i20 (1 : BitVec 64)
      let _i22 ← modify (fun s => { s with i := i21 })
      let i23 ← pure ((← get).j)
      let i24 ← Zig.sub false i23 (1 : BitVec 64)
      let _i25 ← modify (fun s => { s with j := i24 })
      pure .br10)
    else (do
      pure .br8)) : Zig.MM sort_pdq_reverseRange__anon_52a732c73329Locals sort_pdq_reverseRange__anon_52a732c73329Exit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def sort_pdq_reverseRange__anon_52a732c73329 (p0 : BitVec 64) (p1 : BitVec 64) (p2 : zigc_c_stdlib_qsort_r_Context) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with i := p0 })
    let i6 ← Zig.sub false p1 (1 : BitVec 64)
    let _i7 ← modify (fun s => { s with j := i6 })
    match ← ((do
      Zig.loop (sort_pdq_reverseRange__anon_52a732c73329.loop9 p2) sort_pdq_reverseRange__anon_52a732c73329.again9) : Zig.MM sort_pdq_reverseRange__anon_52a732c73329Locals sort_pdq_reverseRange__anon_52a732c73329Exit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM sort_pdq_reverseRange__anon_52a732c73329Locals sort_pdq_reverseRange__anon_52a732c73329Exit).run' (default : sort_pdq_reverseRange__anon_52a732c73329Locals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] sort_pdq_reverseRange__anon_52a732c73329.loop9 sort_pdq_reverseRange__anon_52a732c73329

structure sort_pdq_partialInsertionSort__anon_279e4aca6868Locals where
  i : BitVec 64
  local6 : BitVec 64
  j : BitVec 64
  j_air2lean1 : BitVec 64
  deriving Inhabited

inductive sort_pdq_partialInsertionSort__anon_279e4aca6868Exit where
  | ret (v : Bool)
  | br22 (v : Bool)
  | br17
  | br15
  | br38
  | br46
  | br67
  | br75
  | br69
  | br57
  | br106
  | br114
  | br108
  | br96
  | br11
  | br8
  | rep16
  | rep68
  | rep107
  | rep9

def sort_pdq_partialInsertionSort__anon_279e4aca6868.again107 : sort_pdq_partialInsertionSort__anon_279e4aca6868Exit → Bool
  | .rep107 => true
  | _ => false

def sort_pdq_partialInsertionSort__anon_279e4aca6868.again68 : sort_pdq_partialInsertionSort__anon_279e4aca6868Exit → Bool
  | .rep68 => true
  | _ => false

def sort_pdq_partialInsertionSort__anon_279e4aca6868.again16 : sort_pdq_partialInsertionSort__anon_279e4aca6868Exit → Bool
  | .rep16 => true
  | _ => false

def sort_pdq_partialInsertionSort__anon_279e4aca6868.again9 : sort_pdq_partialInsertionSort__anon_279e4aca6868Exit → Bool
  | .rep9 => true
  | _ => false

def sort_pdq_partialInsertionSort__anon_279e4aca6868.loop107 (p1 : BitVec 64) (p2 : zigc_c_stdlib_qsort_r_Context) : Zig.MM sort_pdq_partialInsertionSort__anon_279e4aca6868Locals sort_pdq_partialInsertionSort__anon_279e4aca6868Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i109 ← pure ((← get).j_air2lean1)
    let i110 ← pure (i109)
    let i111 ← pure (p1)
    let i112 ← pure (Zig.lt false i110 i111)
    if i112 then (do
      match ← ((do
        let i115 ← pure ((← get).j_air2lean1)
        let i116 ← pure ((← get).j_air2lean1)
        let i117 ← Zig.sub false i116 (1 : BitVec 64)
        let i118 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_lessThan p2 i115 i117)
        let i119 ← pure (!i118)
        if i119 then (do
          pure .br106)
        else (do
          pure .br114)) : Zig.MM sort_pdq_partialInsertionSort__anon_279e4aca6868Locals sort_pdq_partialInsertionSort__anon_279e4aca6868Exit) with
      | .br114 => (do
        let i123 ← pure ((← get).j_air2lean1)
        let i124 ← pure ((← get).j_air2lean1)
        let i125 ← Zig.sub false i124 (1 : BitVec 64)
        let _i126 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_swap p2 i123 i125)
        let i127 ← pure ((← get).j_air2lean1)
        let i128 ← Zig.add false i127 (1 : BitVec 64)
        let _i129 ← modify (fun s => { s with j_air2lean1 := i128 })
        pure .br108)
      | e => pure e)
    else (do
      pure .br106)) : Zig.MM sort_pdq_partialInsertionSort__anon_279e4aca6868Locals sort_pdq_partialInsertionSort__anon_279e4aca6868Exit) with
  | .br108 => (do
    pure .rep107)
  | e => pure e

def sort_pdq_partialInsertionSort__anon_279e4aca6868.loop68 (p0 : BitVec 64) (p2 : zigc_c_stdlib_qsort_r_Context) : Zig.MM sort_pdq_partialInsertionSort__anon_279e4aca6868Locals sort_pdq_partialInsertionSort__anon_279e4aca6868Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i70 ← pure ((← get).j)
    let i71 ← pure (i70)
    let i72 ← pure (p0)
    let i73 ← pure (Zig.gt false i71 i72)
    if i73 then (do
      match ← ((do
        let i76 ← pure ((← get).j)
        let i77 ← pure ((← get).j)
        let i78 ← Zig.sub false i77 (1 : BitVec 64)
        let i79 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_lessThan p2 i76 i78)
        let i80 ← pure (!i79)
        if i80 then (do
          pure .br67)
        else (do
          pure .br75)) : Zig.MM sort_pdq_partialInsertionSort__anon_279e4aca6868Locals sort_pdq_partialInsertionSort__anon_279e4aca6868Exit) with
      | .br75 => (do
        let i84 ← pure ((← get).j)
        let i85 ← pure ((← get).j)
        let i86 ← Zig.sub false i85 (1 : BitVec 64)
        let _i87 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_swap p2 i84 i86)
        let i88 ← pure ((← get).j)
        let i89 ← Zig.sub false i88 (1 : BitVec 64)
        let _i90 ← modify (fun s => { s with j := i89 })
        pure .br69)
      | e => pure e)
    else (do
      pure .br67)) : Zig.MM sort_pdq_partialInsertionSort__anon_279e4aca6868Locals sort_pdq_partialInsertionSort__anon_279e4aca6868Exit) with
  | .br69 => (do
    pure .rep68)
  | e => pure e

def sort_pdq_partialInsertionSort__anon_279e4aca6868.loop16 (p1 : BitVec 64) (p2 : zigc_c_stdlib_qsort_r_Context) : Zig.MM sort_pdq_partialInsertionSort__anon_279e4aca6868Locals sort_pdq_partialInsertionSort__anon_279e4aca6868Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i18 ← pure ((← get).i)
    let i19 ← pure (i18)
    let i20 ← pure (p1)
    let i21 ← pure (Zig.lt false i19 i20)
    match ← ((do
      if i21 then (do
        let i24 ← pure ((← get).i)
        let i25 ← pure ((← get).i)
        let i26 ← Zig.sub false i25 (1 : BitVec 64)
        let i27 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_lessThan p2 i24 i26)
        let i28 ← pure (!i27)
        pure (.br22 i28))
      else (do
        pure (.br22 false))) : Zig.MM sort_pdq_partialInsertionSort__anon_279e4aca6868Locals sort_pdq_partialInsertionSort__anon_279e4aca6868Exit) with
    | .br22 v22 => (do
      if v22 then (do
        let i32 ← pure ((← get).i)
        let i33 ← Zig.add false i32 (1 : BitVec 64)
        let _i34 ← modify (fun s => { s with i := i33 })
        pure .br17)
      else (do
        pure .br15))
    | e => pure e) : Zig.MM sort_pdq_partialInsertionSort__anon_279e4aca6868Locals sort_pdq_partialInsertionSort__anon_279e4aca6868Exit) with
  | .br17 => (do
    pure .rep16)
  | e => pure e

def sort_pdq_partialInsertionSort__anon_279e4aca6868.loop9 (p0 : BitVec 64) (p1 : BitVec 64) (p2 : zigc_c_stdlib_qsort_r_Context) : Zig.MM sort_pdq_partialInsertionSort__anon_279e4aca6868Locals sort_pdq_partialInsertionSort__anon_279e4aca6868Exit := do
  Zig.callM Zig.tick
  let i10 ← pure ((← get).local6)
  match ← ((do
    let i12 ← pure (i10)
    let i13 ← pure (Zig.lt false i12 (5 : BitVec 64))
    if i13 then (do
      match ← ((do
        Zig.loop (sort_pdq_partialInsertionSort__anon_279e4aca6868.loop16 p1 p2) sort_pdq_partialInsertionSort__anon_279e4aca6868.again16) : Zig.MM sort_pdq_partialInsertionSort__anon_279e4aca6868Locals sort_pdq_partialInsertionSort__anon_279e4aca6868Exit) with
      | .br15 => (do
        match ← ((do
          let i39 ← pure ((← get).i)
          let i40 ← pure (i39)
          let i41 ← pure (p1)
          let i42 ← pure (i40 == i41)
          if i42 then (do
            pure (.ret true))
          else (do
            pure .br38)) : Zig.MM sort_pdq_partialInsertionSort__anon_279e4aca6868Locals sort_pdq_partialInsertionSort__anon_279e4aca6868Exit) with
        | .br38 => (do
          match ← ((do
            let i47 ← Zig.sub false p1 p0
            let i48 ← pure (i47)
            let i49 ← pure (Zig.lt false i48 (50 : BitVec 64))
            if i49 then (do
              pure (.ret false))
            else (do
              pure .br46)) : Zig.MM sort_pdq_partialInsertionSort__anon_279e4aca6868Locals sort_pdq_partialInsertionSort__anon_279e4aca6868Exit) with
          | .br46 => (do
            let i53 ← pure ((← get).i)
            let i54 ← pure ((← get).i)
            let i55 ← Zig.sub false i54 (1 : BitVec 64)
            let _i56 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_swap p2 i53 i55)
            match ← ((do
              let i58 ← pure ((← get).i)
              let i59 ← Zig.sub false i58 p0
              let i60 ← pure (i59)
              let i61 ← pure (Zig.ge false i60 (2 : BitVec 64))
              if i61 then (do
                let i64 ← pure ((← get).i)
                let i65 ← Zig.sub false i64 (1 : BitVec 64)
                let _i66 ← modify (fun s => { s with j := i65 })
                match ← ((do
                  Zig.loop (sort_pdq_partialInsertionSort__anon_279e4aca6868.loop68 p0 p2) sort_pdq_partialInsertionSort__anon_279e4aca6868.again68) : Zig.MM sort_pdq_partialInsertionSort__anon_279e4aca6868Locals sort_pdq_partialInsertionSort__anon_279e4aca6868Exit) with
                | .br67 => (do
                  pure .br57)
                | e => pure e)
              else (do
                pure .br57)) : Zig.MM sort_pdq_partialInsertionSort__anon_279e4aca6868Locals sort_pdq_partialInsertionSort__anon_279e4aca6868Exit) with
            | .br57 => (do
              match ← ((do
                let i97 ← pure ((← get).i)
                let i98 ← Zig.sub false p1 i97
                let i99 ← pure (i98)
                let i100 ← pure (Zig.ge false i99 (2 : BitVec 64))
                if i100 then (do
                  let i103 ← pure ((← get).i)
                  let i104 ← Zig.add false i103 (1 : BitVec 64)
                  let _i105 ← modify (fun s => { s with j_air2lean1 := i104 })
                  match ← ((do
                    Zig.loop (sort_pdq_partialInsertionSort__anon_279e4aca6868.loop107 p1 p2) sort_pdq_partialInsertionSort__anon_279e4aca6868.again107) : Zig.MM sort_pdq_partialInsertionSort__anon_279e4aca6868Locals sort_pdq_partialInsertionSort__anon_279e4aca6868Exit) with
                  | .br106 => (do
                    pure .br96)
                  | e => pure e)
                else (do
                  pure .br96)) : Zig.MM sort_pdq_partialInsertionSort__anon_279e4aca6868Locals sort_pdq_partialInsertionSort__anon_279e4aca6868Exit) with
              | .br96 => (do
                pure .br11)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br8)) : Zig.MM sort_pdq_partialInsertionSort__anon_279e4aca6868Locals sort_pdq_partialInsertionSort__anon_279e4aca6868Exit) with
  | .br11 => (do
    let i137 ← Zig.add false i10 (1 : BitVec 64) (safe := false)
    let _i138 ← modify (fun s => { s with local6 := i137 })
    pure .rep9)
  | e => pure e

def sort_pdq_partialInsertionSort__anon_279e4aca6868 (p0 : BitVec 64) (p1 : BitVec 64) (p2 : zigc_c_stdlib_qsort_r_Context) : Zig.MemM (Bool) := do
  let e ← ((do
    let i4 ← Zig.add false p0 (1 : BitVec 64)
    let _i5 ← modify (fun s => { s with i := i4 })
    let _i7 ← modify (fun s => { s with local6 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (sort_pdq_partialInsertionSort__anon_279e4aca6868.loop9 p0 p1 p2) sort_pdq_partialInsertionSort__anon_279e4aca6868.again9) : Zig.MM sort_pdq_partialInsertionSort__anon_279e4aca6868Locals sort_pdq_partialInsertionSort__anon_279e4aca6868Exit) with
    | .br8 => (do
      pure (.ret false))
    | e => pure e) : Zig.MM sort_pdq_partialInsertionSort__anon_279e4aca6868Locals sort_pdq_partialInsertionSort__anon_279e4aca6868Exit).run' (default : sort_pdq_partialInsertionSort__anon_279e4aca6868Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] sort_pdq_partialInsertionSort__anon_279e4aca6868.loop107 sort_pdq_partialInsertionSort__anon_279e4aca6868.loop68 sort_pdq_partialInsertionSort__anon_279e4aca6868.loop16 sort_pdq_partialInsertionSort__anon_279e4aca6868.loop9 sort_pdq_partialInsertionSort__anon_279e4aca6868

structure sort_pdq_partitionEqual__anon_73e09c5f8c69Locals where
  i : BitVec 64
  j : BitVec 64
  deriving Inhabited

inductive sort_pdq_partitionEqual__anon_73e09c5f8c69Exit where
  | ret (v : BitVec 64)
  | br21 (v : Bool)
  | br15
  | br13
  | br43 (v : Bool)
  | br37
  | br35
  | br11
  | br56
  | rep14
  | rep36
  | rep12

def sort_pdq_partitionEqual__anon_73e09c5f8c69.again36 : sort_pdq_partitionEqual__anon_73e09c5f8c69Exit → Bool
  | .rep36 => true
  | _ => false

def sort_pdq_partitionEqual__anon_73e09c5f8c69.again14 : sort_pdq_partitionEqual__anon_73e09c5f8c69Exit → Bool
  | .rep14 => true
  | _ => false

def sort_pdq_partitionEqual__anon_73e09c5f8c69.again12 : sort_pdq_partitionEqual__anon_73e09c5f8c69Exit → Bool
  | .rep12 => true
  | _ => false

def sort_pdq_partitionEqual__anon_73e09c5f8c69.loop36 (p0 : BitVec 64) (p3 : zigc_c_stdlib_qsort_r_Context) : Zig.MM sort_pdq_partitionEqual__anon_73e09c5f8c69Locals sort_pdq_partitionEqual__anon_73e09c5f8c69Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i38 ← pure ((← get).i)
    let i39 ← pure ((← get).j)
    let i40 ← pure (i38)
    let i41 ← pure (i39)
    let i42 ← pure (Zig.le false i40 i41)
    match ← ((do
      if i42 then (do
        let i45 ← pure ((← get).j)
        let i46 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_lessThan p3 p0 i45)
        pure (.br43 i46))
      else (do
        pure (.br43 false))) : Zig.MM sort_pdq_partitionEqual__anon_73e09c5f8c69Locals sort_pdq_partitionEqual__anon_73e09c5f8c69Exit) with
    | .br43 v43 => (do
      if v43 then (do
        let i50 ← pure ((← get).j)
        let i51 ← Zig.sub false i50 (1 : BitVec 64)
        let _i52 ← modify (fun s => { s with j := i51 })
        pure .br37)
      else (do
        pure .br35))
    | e => pure e) : Zig.MM sort_pdq_partitionEqual__anon_73e09c5f8c69Locals sort_pdq_partitionEqual__anon_73e09c5f8c69Exit) with
  | .br37 => (do
    pure .rep36)
  | e => pure e

def sort_pdq_partitionEqual__anon_73e09c5f8c69.loop14 (p0 : BitVec 64) (p3 : zigc_c_stdlib_qsort_r_Context) : Zig.MM sort_pdq_partitionEqual__anon_73e09c5f8c69Locals sort_pdq_partitionEqual__anon_73e09c5f8c69Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i16 ← pure ((← get).i)
    let i17 ← pure ((← get).j)
    let i18 ← pure (i16)
    let i19 ← pure (i17)
    let i20 ← pure (Zig.le false i18 i19)
    match ← ((do
      if i20 then (do
        let i23 ← pure ((← get).i)
        let i24 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_lessThan p3 p0 i23)
        let i25 ← pure (!i24)
        pure (.br21 i25))
      else (do
        pure (.br21 false))) : Zig.MM sort_pdq_partitionEqual__anon_73e09c5f8c69Locals sort_pdq_partitionEqual__anon_73e09c5f8c69Exit) with
    | .br21 v21 => (do
      if v21 then (do
        let i29 ← pure ((← get).i)
        let i30 ← Zig.add false i29 (1 : BitVec 64)
        let _i31 ← modify (fun s => { s with i := i30 })
        pure .br15)
      else (do
        pure .br13))
    | e => pure e) : Zig.MM sort_pdq_partitionEqual__anon_73e09c5f8c69Locals sort_pdq_partitionEqual__anon_73e09c5f8c69Exit) with
  | .br15 => (do
    pure .rep14)
  | e => pure e

def sort_pdq_partitionEqual__anon_73e09c5f8c69.loop12 (p0 : BitVec 64) (p3 : zigc_c_stdlib_qsort_r_Context) : Zig.MM sort_pdq_partitionEqual__anon_73e09c5f8c69Locals sort_pdq_partitionEqual__anon_73e09c5f8c69Exit := do
  Zig.callM Zig.tick
  match ← ((do
    Zig.loop (sort_pdq_partitionEqual__anon_73e09c5f8c69.loop14 p0 p3) sort_pdq_partitionEqual__anon_73e09c5f8c69.again14) : Zig.MM sort_pdq_partitionEqual__anon_73e09c5f8c69Locals sort_pdq_partitionEqual__anon_73e09c5f8c69Exit) with
  | .br13 => (do
    match ← ((do
      Zig.loop (sort_pdq_partitionEqual__anon_73e09c5f8c69.loop36 p0 p3) sort_pdq_partitionEqual__anon_73e09c5f8c69.again36) : Zig.MM sort_pdq_partitionEqual__anon_73e09c5f8c69Locals sort_pdq_partitionEqual__anon_73e09c5f8c69Exit) with
    | .br35 => (do
      match ← ((do
        let i57 ← pure ((← get).i)
        let i58 ← pure ((← get).j)
        let i59 ← pure (i57)
        let i60 ← pure (i58)
        let i61 ← pure (Zig.gt false i59 i60)
        if i61 then (do
          pure .br11)
        else (do
          pure .br56)) : Zig.MM sort_pdq_partitionEqual__anon_73e09c5f8c69Locals sort_pdq_partitionEqual__anon_73e09c5f8c69Exit) with
      | .br56 => (do
        let i65 ← pure ((← get).i)
        let i66 ← pure ((← get).j)
        let _i67 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_swap p3 i65 i66)
        let i68 ← pure ((← get).i)
        let i69 ← Zig.add false i68 (1 : BitVec 64)
        let _i70 ← modify (fun s => { s with i := i69 })
        let i71 ← pure ((← get).j)
        let i72 ← Zig.sub false i71 (1 : BitVec 64)
        let _i73 ← modify (fun s => { s with j := i72 })
        pure .rep12)
      | e => pure e)
    | e => pure e)
  | e => pure e

def sort_pdq_partitionEqual__anon_73e09c5f8c69 (p0 : BitVec 64) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : zigc_c_stdlib_qsort_r_Context) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i4 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_swap p3 p0 p2)
    let i6 ← Zig.add false p0 (1 : BitVec 64)
    let _i7 ← modify (fun s => { s with i := i6 })
    let i9 ← Zig.sub false p1 (1 : BitVec 64)
    let _i10 ← modify (fun s => { s with j := i9 })
    match ← ((do
      Zig.loop (sort_pdq_partitionEqual__anon_73e09c5f8c69.loop12 p0 p3) sort_pdq_partitionEqual__anon_73e09c5f8c69.again12) : Zig.MM sort_pdq_partitionEqual__anon_73e09c5f8c69Locals sort_pdq_partitionEqual__anon_73e09c5f8c69Exit) with
    | .br11 => (do
      let i75 ← pure ((← get).i)
      pure (.ret i75))
    | e => pure e) : Zig.MM sort_pdq_partitionEqual__anon_73e09c5f8c69Locals sort_pdq_partitionEqual__anon_73e09c5f8c69Exit).run' (default : sort_pdq_partitionEqual__anon_73e09c5f8c69Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] sort_pdq_partitionEqual__anon_73e09c5f8c69.loop36 sort_pdq_partitionEqual__anon_73e09c5f8c69.loop14 sort_pdq_partitionEqual__anon_73e09c5f8c69.loop12 sort_pdq_partitionEqual__anon_73e09c5f8c69

structure sort_pdq_partition__anon_c2ba4a637b58Locals where
  i : BitVec 64
  j : BitVec 64
  offsets_l : Zig.Ptr
  offsets_r : Zig.Ptr
  offsets_l_base : BitVec 64
  offsets_r_base : BitVec 64
  num_l : BitVec 64
  num_r : BitVec 64
  start_l : BitVec 64
  start_r : BitVec 64
  local139 : BitVec 64
  local178 : BitVec 64
  local221 : BitVec 64
  deriving Inhabited

inductive sort_pdq_partition__anon_c2ba4a637b58Exit where
  | ret (v : Bool)
  | br20 (v : Bool)
  | br14
  | br12
  | br41 (v : Bool)
  | br35
  | br33
  | br55
  | br114 (v : BitVec 64)
  | br109 (v : BitVec 7)
  | br127 (v : BitVec 7)
  | br152
  | br145
  | br142
  | br191
  | br184
  | br181
  | br236
  | br248
  | br227
  | br224
  | br278
  | br288
  | br104
  | br97
  | br95
  | br322
  | br309
  | br307
  | br302
  | br363
  | br350
  | br348
  | br343
  | rep13
  | rep34
  | rep143
  | rep182
  | rep225
  | rep96
  | rep308
  | rep349

def sort_pdq_partition__anon_c2ba4a637b58.again349 : sort_pdq_partition__anon_c2ba4a637b58Exit → Bool
  | .rep349 => true
  | _ => false

def sort_pdq_partition__anon_c2ba4a637b58.again308 : sort_pdq_partition__anon_c2ba4a637b58Exit → Bool
  | .rep308 => true
  | _ => false

def sort_pdq_partition__anon_c2ba4a637b58.again225 : sort_pdq_partition__anon_c2ba4a637b58Exit → Bool
  | .rep225 => true
  | _ => false

def sort_pdq_partition__anon_c2ba4a637b58.again182 : sort_pdq_partition__anon_c2ba4a637b58Exit → Bool
  | .rep182 => true
  | _ => false

def sort_pdq_partition__anon_c2ba4a637b58.again143 : sort_pdq_partition__anon_c2ba4a637b58Exit → Bool
  | .rep143 => true
  | _ => false

def sort_pdq_partition__anon_c2ba4a637b58.again96 : sort_pdq_partition__anon_c2ba4a637b58Exit → Bool
  | .rep96 => true
  | _ => false

def sort_pdq_partition__anon_c2ba4a637b58.again34 : sort_pdq_partition__anon_c2ba4a637b58Exit → Bool
  | .rep34 => true
  | _ => false

def sort_pdq_partition__anon_c2ba4a637b58.again13 : sort_pdq_partition__anon_c2ba4a637b58Exit → Bool
  | .rep13 => true
  | _ => false

def sort_pdq_partition__anon_c2ba4a637b58.loop349 (p3 : zigc_c_stdlib_qsort_r_Context) (i79 : Zig.Ptr) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i351 ← pure ((← get).num_r)
    let i352 ← pure (i351)
    let i353 ← pure (Zig.gt false i352 (0 : BitVec 64))
    if i353 then (do
      let i355 ← pure ((← get).num_r)
      let i356 ← Zig.sub false i355 (1 : BitVec 64)
      let _i357 ← modify (fun s => { s with num_r := i356 })
      let i358 ← pure ((← get).offsets_r_base)
      let i359 ← pure ((← get).start_r)
      let i360 ← pure ((← get).num_r)
      let i361 ← Zig.add false i359 i360
      let i362 ← pure (Zig.lt false i361 (64 : BitVec 64))
      match ← ((do
        if i362 then (do
          pure .br363)
        else (do
          throw (.site sort_pdq_partition__anon_c2ba4a637b58Locals 366 .outOfBounds))) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
      | .br363 => (do
        let i368 ← Zig.callM (Zig.checkIndex (64 : BitVec 64) i361 >>= fun _ => Zig.load (BitVec 8) 1 (i79.elem 1 i361))
        let i369 ← Zig.intCast false false 64 i368 (safe := false)
        let i370 ← Zig.sub false i358 i369
        let i371 ← pure ((← get).i)
        let _i372 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_swap p3 i370 i371)
        let i373 ← pure ((← get).i)
        let i374 ← Zig.add false i373 (1 : BitVec 64)
        let _i375 ← modify (fun s => { s with i := i374 })
        pure .br350)
      | e => pure e)
    else (do
      pure .br348)) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
  | .br350 => (do
    pure .rep349)
  | e => pure e

def sort_pdq_partition__anon_c2ba4a637b58.loop308 (p3 : zigc_c_stdlib_qsort_r_Context) (i77 : Zig.Ptr) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i310 ← pure ((← get).num_l)
    let i311 ← pure (i310)
    let i312 ← pure (Zig.gt false i311 (0 : BitVec 64))
    if i312 then (do
      let i314 ← pure ((← get).num_l)
      let i315 ← Zig.sub false i314 (1 : BitVec 64)
      let _i316 ← modify (fun s => { s with num_l := i315 })
      let i317 ← pure ((← get).offsets_l_base)
      let i318 ← pure ((← get).start_l)
      let i319 ← pure ((← get).num_l)
      let i320 ← Zig.add false i318 i319
      let i321 ← pure (Zig.lt false i320 (64 : BitVec 64))
      match ← ((do
        if i321 then (do
          pure .br322)
        else (do
          throw (.site sort_pdq_partition__anon_c2ba4a637b58Locals 325 .outOfBounds))) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
      | .br322 => (do
        let i327 ← Zig.callM (Zig.checkIndex (64 : BitVec 64) i320 >>= fun _ => Zig.load (BitVec 8) 1 (i77.elem 1 i320))
        let i328 ← Zig.intCast false false 64 i327 (safe := false)
        let i329 ← Zig.add false i317 i328
        let i330 ← pure ((← get).j)
        let _i331 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_swap p3 i329 i330)
        let i332 ← pure ((← get).j)
        let i333 ← Zig.sub false i332 (1 : BitVec 64)
        let _i334 ← modify (fun s => { s with j := i333 })
        pure .br309)
      | e => pure e)
    else (do
      pure .br307)) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
  | .br309 => (do
    pure .rep308)
  | e => pure e

def sort_pdq_partition__anon_c2ba4a637b58.loop225 (p3 : zigc_c_stdlib_qsort_r_Context) (i77 : Zig.Ptr) (i79 : Zig.Ptr) (i223 : BitVec 64) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit := do
  Zig.callM Zig.tick
  let i226 ← pure ((← get).local221)
  match ← ((do
    let i228 ← pure (i226)
    let i229 ← pure (i223)
    let i230 ← pure (Zig.lt false i228 i229)
    if i230 then (do
      let i232 ← pure ((← get).offsets_l_base)
      let i233 ← pure ((← get).start_l)
      let i234 ← Zig.add false i233 i226
      let i235 ← pure (Zig.lt false i234 (64 : BitVec 64))
      match ← ((do
        if i235 then (do
          pure .br236)
        else (do
          throw (.site sort_pdq_partition__anon_c2ba4a637b58Locals 239 .outOfBounds))) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
      | .br236 => (do
        let i241 ← Zig.callM (Zig.checkIndex (64 : BitVec 64) i234 >>= fun _ => Zig.load (BitVec 8) 1 (i77.elem 1 i234))
        let i242 ← Zig.intCast false false 64 i241 (safe := false)
        let i243 ← Zig.add false i232 i242
        let i244 ← pure ((← get).offsets_r_base)
        let i245 ← pure ((← get).start_r)
        let i246 ← Zig.add false i245 i226
        let i247 ← pure (Zig.lt false i246 (64 : BitVec 64))
        match ← ((do
          if i247 then (do
            pure .br248)
          else (do
            throw (.site sort_pdq_partition__anon_c2ba4a637b58Locals 251 .outOfBounds))) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
        | .br248 => (do
          let i253 ← Zig.callM (Zig.checkIndex (64 : BitVec 64) i246 >>= fun _ => Zig.load (BitVec 8) 1 (i79.elem 1 i246))
          let i254 ← Zig.intCast false false 64 i253 (safe := false)
          let i255 ← Zig.sub false i244 i254
          let _i256 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_swap p3 i243 i255)
          pure .br227)
        | e => pure e)
      | e => pure e)
    else (do
      pure .br224)) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
  | .br227 => (do
    let i259 ← Zig.add false i226 (1 : BitVec 64) (safe := false)
    let _i260 ← modify (fun s => { s with local221 := i259 })
    pure .rep225)
  | e => pure e

def sort_pdq_partition__anon_c2ba4a637b58.loop182 (p0 : BitVec 64) (p3 : zigc_c_stdlib_qsort_r_Context) (i79 : Zig.Ptr) (i180 : BitVec 64) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit := do
  Zig.callM Zig.tick
  let i183 ← pure ((← get).local178)
  match ← ((do
    let i185 ← pure (i183)
    let i186 ← pure (i180)
    let i187 ← pure (Zig.lt false i185 i186)
    if i187 then (do
      let i189 ← pure ((← get).num_r)
      let i190 ← pure (Zig.lt false i189 (64 : BitVec 64))
      match ← ((do
        if i190 then (do
          pure .br191)
        else (do
          throw (.site sort_pdq_partition__anon_c2ba4a637b58Locals 194 .outOfBounds))) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
      | .br191 => (do
        let i196 ← Zig.callM (Zig.checkIndex (64 : BitVec 64) i189) >>= fun _ => Zig.callM (Zig.ptrProject i79 (·.elem 1 i189))
        let i197 ← Zig.intCast false false 8 i183
        let _i198 ← Zig.store (α := BitVec 8) 1 i196 i197
        let i199 ← pure ((← get).num_r)
        let i200 ← pure ((← get).j)
        let i201 ← Zig.sub false i200 i183
        let i202 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_lessThan p3 i201 p0)
        let i203 ← pure (if i202 then 1 else 0 : BitVec 1)
        let i204 ← Zig.intCast false false 64 i203 (safe := false)
        let i205 ← Zig.add false i199 i204
        let _i206 ← modify (fun s => { s with num_r := i205 })
        pure .br184)
      | e => pure e)
    else (do
      pure .br181)) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
  | .br184 => (do
    let i209 ← Zig.add false i183 (1 : BitVec 64) (safe := false)
    let _i210 ← modify (fun s => { s with local178 := i209 })
    pure .rep182)
  | e => pure e

def sort_pdq_partition__anon_c2ba4a637b58.loop143 (p0 : BitVec 64) (p3 : zigc_c_stdlib_qsort_r_Context) (i77 : Zig.Ptr) (i141 : BitVec 64) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit := do
  Zig.callM Zig.tick
  let i144 ← pure ((← get).local139)
  match ← ((do
    let i146 ← pure (i144)
    let i147 ← pure (i141)
    let i148 ← pure (Zig.lt false i146 i147)
    if i148 then (do
      let i150 ← pure ((← get).num_l)
      let i151 ← pure (Zig.lt false i150 (64 : BitVec 64))
      match ← ((do
        if i151 then (do
          pure .br152)
        else (do
          throw (.site sort_pdq_partition__anon_c2ba4a637b58Locals 155 .outOfBounds))) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
      | .br152 => (do
        let i157 ← Zig.callM (Zig.checkIndex (64 : BitVec 64) i150) >>= fun _ => Zig.callM (Zig.ptrProject i77 (·.elem 1 i150))
        let i158 ← Zig.intCast false false 8 i144
        let _i159 ← Zig.store (α := BitVec 8) 1 i157 i158
        let i160 ← pure ((← get).num_l)
        let i161 ← pure ((← get).i)
        let i162 ← Zig.add false i161 i144
        let i163 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_lessThan p3 i162 p0)
        let i164 ← pure (!i163)
        let i165 ← pure (if i164 then 1 else 0 : BitVec 1)
        let i166 ← Zig.intCast false false 64 i165 (safe := false)
        let i167 ← Zig.add false i160 i166
        let _i168 ← modify (fun s => { s with num_l := i167 })
        pure .br145)
      | e => pure e)
    else (do
      pure .br142)) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
  | .br145 => (do
    let i171 ← Zig.add false i144 (1 : BitVec 64) (safe := false)
    let _i172 ← modify (fun s => { s with local139 := i171 })
    pure .rep143)
  | e => pure e

def sort_pdq_partition__anon_c2ba4a637b58.loop96 (p0 : BitVec 64) (p3 : zigc_c_stdlib_qsort_r_Context) (i77 : Zig.Ptr) (i79 : Zig.Ptr) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i98 ← pure ((← get).i)
    let i99 ← pure ((← get).j)
    let i100 ← pure (i98)
    let i101 ← pure (i99)
    let i102 ← pure (Zig.le false i100 i101)
    if i102 then (do
      match ← ((do
        let i105 ← pure ((← get).j)
        let i106 ← Zig.add false i105 (1 : BitVec 64)
        let i107 ← pure ((← get).i)
        let i108 ← Zig.sub false i106 i107
        match ← ((do
          let i110 ← pure ((← get).num_l)
          let i111 ← pure (i110)
          let i112 ← pure (i111 == (0 : BitVec 64))
          if i112 then (do
            match ← ((do
              let i115 ← pure ((← get).num_r)
              let i116 ← pure (i115)
              let i117 ← pure (i116 == (0 : BitVec 64))
              if i117 then (do
                let i119 ← Zig.divTrunc false i108 (2 : BitVec 64)
                pure (.br114 i119))
              else (do
                pure (.br114 i108))) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
            | .br114 v114 => (do
              let i122 ← pure (v114)
              let i123 ← pure (Zig.min false (64 : BitVec 64) i122)
              let i124 ← Zig.intCast false false 7 i123 (safe := false)
              pure (.br109 i124))
            | e => pure e)
          else (do
            pure (.br109 (0 : BitVec 7)))) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
        | .br109 v109 => (do
          match ← ((do
            let i128 ← pure ((← get).num_r)
            let i129 ← pure (i128)
            let i130 ← pure (i129 == (0 : BitVec 64))
            if i130 then (do
              let i132 ← Zig.intCast false false 64 v109 (safe := false)
              let i133 ← Zig.sub false i108 i132
              let i134 ← pure (i133)
              let i135 ← pure (Zig.min false (64 : BitVec 64) i134)
              let i136 ← Zig.intCast false false 7 i135 (safe := false)
              pure (.br127 i136))
            else (do
              pure (.br127 (0 : BitVec 7)))) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
          | .br127 v127 => (do
            let _i140 ← modify (fun s => { s with local139 := (0 : BitVec 64) })
            let i141 ← Zig.intCast false false 64 v109 (safe := false)
            match ← ((do
              Zig.loop (sort_pdq_partition__anon_c2ba4a637b58.loop143 p0 p3 i77 i141) sort_pdq_partition__anon_c2ba4a637b58.again143) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
            | .br142 => (do
              let i174 ← pure ((← get).i)
              let i175 ← Zig.intCast false false 64 v109 (safe := false)
              let i176 ← Zig.add false i174 i175
              let _i177 ← modify (fun s => { s with i := i176 })
              let _i179 ← modify (fun s => { s with local178 := (0 : BitVec 64) })
              let i180 ← Zig.intCast false false 64 v127 (safe := false)
              match ← ((do
                Zig.loop (sort_pdq_partition__anon_c2ba4a637b58.loop182 p0 p3 i79 i180) sort_pdq_partition__anon_c2ba4a637b58.again182) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
              | .br181 => (do
                let i212 ← pure ((← get).j)
                let i213 ← Zig.intCast false false 64 v127 (safe := false)
                let i214 ← Zig.sub false i212 i213
                let _i215 ← modify (fun s => { s with j := i214 })
                let i216 ← pure ((← get).num_l)
                let i217 ← pure ((← get).num_r)
                let i218 ← pure (i216)
                let i219 ← pure (i217)
                let i220 ← pure (Zig.min false i218 i219)
                let _i222 ← modify (fun s => { s with local221 := (0 : BitVec 64) })
                let i223 ← pure (i220)
                match ← ((do
                  Zig.loop (sort_pdq_partition__anon_c2ba4a637b58.loop225 p3 i77 i79 i223) sort_pdq_partition__anon_c2ba4a637b58.again225) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
                | .br224 => (do
                  let i262 ← pure ((← get).num_l)
                  let i263 ← pure (i220)
                  let i264 ← Zig.sub false i262 i263
                  let _i265 ← modify (fun s => { s with num_l := i264 })
                  let i266 ← pure ((← get).num_r)
                  let i267 ← pure (i220)
                  let i268 ← Zig.sub false i266 i267
                  let _i269 ← modify (fun s => { s with num_r := i268 })
                  let i270 ← pure ((← get).start_l)
                  let i271 ← pure (i220)
                  let i272 ← Zig.add false i270 i271
                  let _i273 ← modify (fun s => { s with start_l := i272 })
                  let i274 ← pure ((← get).start_r)
                  let i275 ← pure (i220)
                  let i276 ← Zig.add false i274 i275
                  let _i277 ← modify (fun s => { s with start_r := i276 })
                  match ← ((do
                    let i279 ← pure ((← get).num_l)
                    let i280 ← pure (i279)
                    let i281 ← pure (i280 == (0 : BitVec 64))
                    if i281 then (do
                      let _i283 ← modify (fun s => { s with start_l := (0 : BitVec 64) })
                      let i284 ← pure ((← get).i)
                      let _i285 ← modify (fun s => { s with offsets_l_base := i284 })
                      pure .br278)
                    else (do
                      pure .br278)) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
                  | .br278 => (do
                    match ← ((do
                      let i289 ← pure ((← get).num_r)
                      let i290 ← pure (i289)
                      let i291 ← pure (i290 == (0 : BitVec 64))
                      if i291 then (do
                        let _i293 ← modify (fun s => { s with start_r := (0 : BitVec 64) })
                        let i294 ← pure ((← get).j)
                        let _i295 ← modify (fun s => { s with offsets_r_base := i294 })
                        pure .br288)
                      else (do
                        pure .br288)) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
                    | .br288 => (do
                      pure .br104)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
      | .br104 => (do
        pure .br97)
      | e => pure e)
    else (do
      pure .br95)) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
  | .br97 => (do
    pure .rep96)
  | e => pure e

def sort_pdq_partition__anon_c2ba4a637b58.loop34 (p0 : BitVec 64) (p3 : zigc_c_stdlib_qsort_r_Context) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i36 ← pure ((← get).i)
    let i37 ← pure ((← get).j)
    let i38 ← pure (i36)
    let i39 ← pure (i37)
    let i40 ← pure (Zig.le false i38 i39)
    match ← ((do
      if i40 then (do
        let i43 ← pure ((← get).j)
        let i44 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_lessThan p3 i43 p0)
        let i45 ← pure (!i44)
        pure (.br41 i45))
      else (do
        pure (.br41 false))) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
    | .br41 v41 => (do
      if v41 then (do
        let i49 ← pure ((← get).j)
        let i50 ← Zig.sub false i49 (1 : BitVec 64)
        let _i51 ← modify (fun s => { s with j := i50 })
        pure .br35)
      else (do
        pure .br33))
    | e => pure e) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
  | .br35 => (do
    pure .rep34)
  | e => pure e

def sort_pdq_partition__anon_c2ba4a637b58.loop13 (p0 : BitVec 64) (p3 : zigc_c_stdlib_qsort_r_Context) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i15 ← pure ((← get).i)
    let i16 ← pure ((← get).j)
    let i17 ← pure (i15)
    let i18 ← pure (i16)
    let i19 ← pure (Zig.le false i17 i18)
    match ← ((do
      if i19 then (do
        let i22 ← pure ((← get).i)
        let i23 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_lessThan p3 i22 p0)
        pure (.br20 i23))
      else (do
        pure (.br20 false))) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
    | .br20 v20 => (do
      if v20 then (do
        let i27 ← pure ((← get).i)
        let i28 ← Zig.add false i27 (1 : BitVec 64)
        let _i29 ← modify (fun s => { s with i := i28 })
        pure .br14)
      else (do
        pure .br12))
    | e => pure e) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
  | .br14 => (do
    pure .rep13)
  | e => pure e

def sort_pdq_partition__anon_c2ba4a637b58 (p0 : BitVec 64) (p1 : BitVec 64) (p2 : Zig.Ptr) (p3 : zigc_c_stdlib_qsort_r_Context) : Zig.MemM (Bool) := do
  let s77 ← Zig.allocStack 64 128
  let s79 ← Zig.allocStack 64 128
  let e ← ((do
    let i4 ← Zig.load (BitVec 64) 8 p2
    let _i5 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_swap p3 p0 i4)
    let i7 ← Zig.add false p0 (1 : BitVec 64)
    let _i8 ← modify (fun s => { s with i := i7 })
    let i10 ← Zig.sub false p1 (1 : BitVec 64)
    let _i11 ← modify (fun s => { s with j := i10 })
    match ← ((do
      Zig.loop (sort_pdq_partition__anon_c2ba4a637b58.loop13 p0 p3) sort_pdq_partition__anon_c2ba4a637b58.again13) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
    | .br12 => (do
      match ← ((do
        Zig.loop (sort_pdq_partition__anon_c2ba4a637b58.loop34 p0 p3) sort_pdq_partition__anon_c2ba4a637b58.again34) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
      | .br33 => (do
        match ← ((do
          let i56 ← pure ((← get).i)
          let i57 ← pure ((← get).j)
          let i58 ← pure (i56)
          let i59 ← pure (i57)
          let i60 ← pure (Zig.gt false i58 i59)
          if i60 then (do
            let i62 ← pure ((← get).j)
            let _i63 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_swap p3 i62 p0)
            let i64 ← pure ((← get).j)
            let _i65 ← Zig.store (α := BitVec 64) 8 p2 i64
            pure (.ret true))
          else (do
            pure .br55)) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
        | .br55 => (do
          let i68 ← pure ((← get).i)
          let i69 ← pure ((← get).j)
          let _i70 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_swap p3 i68 i69)
          let i71 ← pure ((← get).i)
          let i72 ← Zig.add false i71 (1 : BitVec 64)
          let _i73 ← modify (fun s => { s with i := i72 })
          let i74 ← pure ((← get).j)
          let i75 ← Zig.sub false i74 (1 : BitVec 64)
          let _i76 ← modify (fun s => { s with j := i75 })
          let i77 ← pure (← get).offsets_l
          let _i78 ← Zig.storeUndef (Vector (BitVec 8) 64) 128 i77
          let i79 ← pure (← get).offsets_r
          let _i80 ← Zig.storeUndef (Vector (BitVec 8) 64) 128 i79
          let i82 ← pure ((← get).i)
          let _i83 ← modify (fun s => { s with offsets_l_base := i82 })
          let i85 ← pure ((← get).j)
          let _i86 ← modify (fun s => { s with offsets_r_base := i85 })
          let _i88 ← modify (fun s => { s with num_l := (0 : BitVec 64) })
          let _i90 ← modify (fun s => { s with num_r := (0 : BitVec 64) })
          let _i92 ← modify (fun s => { s with start_l := (0 : BitVec 64) })
          let _i94 ← modify (fun s => { s with start_r := (0 : BitVec 64) })
          match ← ((do
            Zig.loop (sort_pdq_partition__anon_c2ba4a637b58.loop96 p0 p3 i77 i79) sort_pdq_partition__anon_c2ba4a637b58.again96) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
          | .br95 => (do
            match ← ((do
              let i303 ← pure ((← get).num_l)
              let i304 ← pure (i303)
              let i305 ← pure (Zig.gt false i304 (0 : BitVec 64))
              if i305 then (do
                match ← ((do
                  Zig.loop (sort_pdq_partition__anon_c2ba4a637b58.loop308 p3 i77) sort_pdq_partition__anon_c2ba4a637b58.again308) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
                | .br307 => (do
                  let i338 ← pure ((← get).j)
                  let i339 ← Zig.add false i338 (1 : BitVec 64)
                  let _i340 ← modify (fun s => { s with i := i339 })
                  pure .br302)
                | e => pure e)
              else (do
                pure .br302)) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
            | .br302 => (do
              match ← ((do
                let i344 ← pure ((← get).num_r)
                let i345 ← pure (i344)
                let i346 ← pure (Zig.gt false i345 (0 : BitVec 64))
                if i346 then (do
                  match ← ((do
                    Zig.loop (sort_pdq_partition__anon_c2ba4a637b58.loop349 p3 i79) sort_pdq_partition__anon_c2ba4a637b58.again349) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
                  | .br348 => (do
                    let i379 ← pure ((← get).i)
                    let i380 ← Zig.sub false i379 (1 : BitVec 64)
                    let _i381 ← modify (fun s => { s with j := i380 })
                    pure .br343)
                  | e => pure e)
                else (do
                  pure .br343)) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit) with
              | .br343 => (do
                let i384 ← pure ((← get).j)
                let _i385 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_swap p3 i384 p0)
                let i386 ← pure ((← get).j)
                let _i387 ← Zig.store (α := BitVec 64) 8 p2 i386
                pure (.ret false))
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM sort_pdq_partition__anon_c2ba4a637b58Locals sort_pdq_partition__anon_c2ba4a637b58Exit).run' { (default : sort_pdq_partition__anon_c2ba4a637b58Locals) with offsets_l := s77, offsets_r := s79 }
  Zig.free s79
  Zig.free s77
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] sort_pdq_partition__anon_c2ba4a637b58.loop349 sort_pdq_partition__anon_c2ba4a637b58.loop308 sort_pdq_partition__anon_c2ba4a637b58.loop225 sort_pdq_partition__anon_c2ba4a637b58.loop182 sort_pdq_partition__anon_c2ba4a637b58.loop143 sort_pdq_partition__anon_c2ba4a637b58.loop96 sort_pdq_partition__anon_c2ba4a637b58.loop34 sort_pdq_partition__anon_c2ba4a637b58.loop13 sort_pdq_partition__anon_c2ba4a637b58

structure sort_pdq_pdqContext__anon_91b5e0202444Locals where
  stack : Zig.Ptr
  range : sort_pdq_Range
  top : BitVec 64
  pivot : Zig.Ptr
  hint : sort_pdq_Hint
  mid : Zig.Ptr
  deriving Inhabited

inductive sort_pdq_pdqContext__anon_91b5e0202444Exit where
  | ret
  | br3 (v : BitVec 6)
  | br22
  | br30
  | br50
  | br63
  | br88
  | br112 (v : Bool)
  | br118 (v : Bool)
  | br125
  | br109
  | br142 (v : Bool)
  | br24
  | br136
  | br184 (v : BitVec 64)
  | br191 (v : BitVec 64)
  | br199 (v : BitVec 64)
  | br207 (v : BitVec 64)
  | br214 (v : BitVec 64)
  | br221 (v : Bool)
  | br227 (v : Bool)
  | br235
  | br270 (v : BitVec 64)
  | br20
  | br282
  | rep23
  | rep21

def sort_pdq_pdqContext__anon_91b5e0202444.again23 : sort_pdq_pdqContext__anon_91b5e0202444Exit → Bool
  | .rep23 => true
  | _ => false

def sort_pdq_pdqContext__anon_91b5e0202444.again21 : sort_pdq_pdqContext__anon_91b5e0202444Exit → Bool
  | .rep21 => true
  | _ => false

def sort_pdq_pdqContext__anon_91b5e0202444.loop23 (p0 : BitVec 64) (p2 : zigc_c_stdlib_qsort_r_Context) (i12 : Zig.Ptr) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit := do
  Zig.callM Zig.tick
  match ← ((do
    let i26 ← pure (((← get).range).b)
    let i28 ← pure (((← get).range).a)
    let i29 ← Zig.sub false i26 i28
    match ← ((do
      let i31 ← pure (i29)
      let i32 ← pure (Zig.le false i31 (24 : BitVec 64))
      if i32 then (do
        let i35 ← pure (((← get).range).leftmost)
        if i35 then (do
          let i38 ← pure (((← get).range).a)
          let i40 ← pure (((← get).range).b)
          let _i41 ← Zig.callM (sort_insertionContext__anon_60e06abf3885 i38 i40 p2)
          pure .br22)
        else (do
          let i44 ← pure (((← get).range).a)
          let i46 ← pure (((← get).range).b)
          let _i47 ← Zig.callM (sort_pdq_unguardedInsertionContext__anon_2070d7129c97 i44 i46 p2)
          pure .br22))
      else (do
        pure .br30)) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
    | .br30 => (do
      match ← ((do
        let i52 ← pure (((← get).range).limit)
        let i53 ← pure (i52)
        let i54 ← pure (i53 == (0 : BitVec 64))
        if i54 then (do
          let i57 ← pure (((← get).range).a)
          let i59 ← pure (((← get).range).b)
          let _i60 ← Zig.callM (sort_heapContext__anon_56ca158c0f7f i57 i59 p2)
          pure .br22)
        else (do
          pure .br50)) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
      | .br50 => (do
        match ← ((do
          let i65 ← pure (((← get).range).balanced)
          let i66 ← pure (!i65)
          if i66 then (do
            let i69 ← pure (((← get).range).a)
            let i71 ← pure (((← get).range).b)
            let _i72 ← Zig.callM (sort_pdq_breakPatterns__anon_f34bc396fba2 i69 i71 p2)
            let i74 ← pure (((← get).range).limit)
            let i75 ← Zig.sub false i74 (1 : BitVec 64)
            let _i76 ← modify (fun s => { s with range := { s.range with limit := i75 } })
            pure .br63)
          else (do
            pure .br63)) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
        | .br63 => (do
          let i79 ← pure (← get).pivot
          let _i80 ← Zig.store (α := BitVec 64) 8 i79 (0 : BitVec 64)
          let i83 ← pure (((← get).range).a)
          let i85 ← pure (((← get).range).b)
          let i86 ← Zig.callM (sort_pdq_chosePivot__anon_a81c9b7e40e3 i83 i85 i79 p2)
          let _i87 ← modify (fun s => { s with hint := i86 })
          match ← ((do
            let i89 ← pure ((← get).hint)
            let i90 ← pure (i89 == sort_pdq_Hint.decreasing)
            if i90 then (do
              let i93 ← pure (((← get).range).a)
              let i95 ← pure (((← get).range).b)
              let _i96 ← Zig.callM (sort_pdq_reverseRange__anon_52a732c73329 i93 i95 p2)
              let i98 ← pure (((← get).range).b)
              let i99 ← Zig.sub false i98 (1 : BitVec 64)
              let i100 ← Zig.load (BitVec 64) 8 i79
              let i102 ← pure (((← get).range).a)
              let i103 ← Zig.sub false i100 i102
              let i104 ← Zig.sub false i99 i103
              let _i105 ← Zig.store (α := BitVec 64) 8 i79 i104
              let _i106 ← modify (fun s => { s with hint := sort_pdq_Hint.increasing })
              pure .br88)
            else (do
              pure .br88)) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
          | .br88 => (do
            match ← ((do
              let i111 ← pure (((← get).range).balanced)
              match ← ((do
                if i111 then (do
                  let i115 ← pure (((← get).range).partitioned)
                  pure (.br112 i115))
                else (do
                  pure (.br112 false))) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
              | .br112 v112 => (do
                match ← ((do
                  if v112 then (do
                    let i120 ← pure ((← get).hint)
                    let i121 ← pure (i120 == sort_pdq_Hint.increasing)
                    pure (.br118 i121))
                  else (do
                    pure (.br118 false))) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
                | .br118 v118 => (do
                  if v118 then (do
                    match ← ((do
                      let i127 ← pure (((← get).range).a)
                      let i129 ← pure (((← get).range).b)
                      let i130 ← Zig.callM (sort_pdq_partialInsertionSort__anon_279e4aca6868 i127 i129 p2)
                      if i130 then (do
                        pure .br22)
                      else (do
                        pure .br125)) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
                    | .br125 => (do
                      pure .br109)
                    | e => pure e)
                  else (do
                    pure .br109))
                | e => pure e)
              | e => pure e) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
            | .br109 => (do
              match ← ((do
                let i138 ← pure (((← get).range).a)
                let i139 ← pure (i138)
                let i140 ← pure (p0)
                let i141 ← pure (Zig.gt false i139 i140)
                match ← ((do
                  if i141 then (do
                    let i145 ← pure (((← get).range).a)
                    let i146 ← Zig.sub false i145 (1 : BitVec 64)
                    let i147 ← Zig.load (BitVec 64) 8 i79
                    let i148 ← Zig.callM (zigc_c_stdlib_qsort_r_Context_lessThan p2 i146 i147)
                    let i149 ← pure (!i148)
                    pure (.br142 i149))
                  else (do
                    pure (.br142 false))) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
                | .br142 v142 => (do
                  if v142 then (do
                    let i155 ← pure (((← get).range).a)
                    let i157 ← pure (((← get).range).b)
                    let i158 ← Zig.load (BitVec 64) 8 i79
                    let i159 ← Zig.callM (sort_pdq_partitionEqual__anon_73e09c5f8c69 i155 i157 i158 p2)
                    let _i160 ← modify (fun s => { s with range := { s.range with a := i159 } })
                    pure .br24)
                  else (do
                    pure .br136))
                | e => pure e) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
              | .br136 => (do
                let i163 ← pure (← get).mid
                let i164 ← Zig.load (BitVec 64) 8 i79
                let _i165 ← Zig.store (α := BitVec 64) 8 i163 i164
                let i167 ← pure (((← get).range).a)
                let i169 ← pure (((← get).range).b)
                let i170 ← Zig.callM (sort_pdq_partition__anon_c2ba4a637b58 i167 i169 i163 p2)
                let i171 ← Zig.load (BitVec 64) 8 i163
                let i173 ← pure (((← get).range).a)
                let i174 ← Zig.sub false i171 i173
                let i176 ← pure (((← get).range).b)
                let i177 ← Zig.load (BitVec 64) 8 i163
                let i178 ← Zig.add false i177 (1 : BitVec 64)
                let i179 ← Zig.sub false i176 i178
                let i180 ← Zig.divTrunc false i29 (8 : BitVec 64)
                let i181 ← pure (i174)
                let i182 ← pure (i179)
                let i183 ← pure (Zig.lt false i181 i182)
                match ← ((do
                  if i183 then (do
                    pure (.br184 i174))
                  else (do
                    pure (.br184 i179))) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
                | .br184 v184 => (do
                  let i188 ← pure (v184)
                  let i189 ← pure (i180)
                  let i190 ← pure (Zig.ge false i188 i189)
                  match ← ((do
                    if i183 then (do
                      let i194 ← pure (((← get).range).a)
                      pure (.br191 i194))
                    else (do
                      let i196 ← Zig.load (BitVec 64) 8 i163
                      let i197 ← Zig.add false i196 (1 : BitVec 64)
                      pure (.br191 i197))) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
                  | .br191 v191 => (do
                    match ← ((do
                      if i183 then (do
                        let i201 ← Zig.load (BitVec 64) 8 i163
                        let i202 ← Zig.add false i201 (1 : BitVec 64)
                        pure (.br199 i202))
                      else (do
                        let i205 ← pure (((← get).range).a)
                        pure (.br199 i205))) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
                    | .br199 v199 => (do
                      match ← ((do
                        if i183 then (do
                          let i209 ← Zig.load (BitVec 64) 8 i163
                          pure (.br207 i209))
                        else (do
                          let i212 ← pure (((← get).range).b)
                          pure (.br207 i212))) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
                      | .br207 v207 => (do
                        match ← ((do
                          if i183 then (do
                            let i217 ← pure (((← get).range).b)
                            pure (.br214 i217))
                          else (do
                            let i219 ← Zig.load (BitVec 64) 8 i163
                            pure (.br214 i219))) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
                        | .br214 v214 => (do
                          match ← ((do
                            if i183 then (do
                              let i224 ← pure (((← get).range).leftmost)
                              pure (.br221 i224))
                            else (do
                              pure (.br221 false))) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
                          | .br221 v221 => (do
                            match ← ((do
                              if i183 then (do
                                pure (.br227 false))
                              else (do
                                let i231 ← pure (((← get).range).leftmost)
                                pure (.br227 i231))) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
                            | .br227 v227 => (do
                              let i233 ← pure ((← get).top)
                              let i234 ← pure (Zig.lt false i233 (64 : BitVec 64))
                              match ← ((do
                                if i234 then (do
                                  pure .br235)
                                else (do
                                  throw (.site sort_pdq_pdqContext__anon_91b5e0202444Locals 238 .outOfBounds))) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
                              | .br235 => (do
                                let i240 ← Zig.callM (Zig.checkIndex (64 : BitVec 64) i233) >>= fun _ => Zig.callM (Zig.ptrProject i12 (·.elem 32 i233))
                                let i241 ← pure i240
                                let _i242 ← Zig.store (α := BitVec 64) 8 i241 v199
                                let i243 ← Zig.callM (Zig.ptrProject i240 (·.add 8))
                                let _i244 ← Zig.store (α := BitVec 64) 8 i243 v214
                                let i245 ← Zig.callM (Zig.ptrProject i240 (·.add 16))
                                let i247 ← pure (((← get).range).limit)
                                let _i248 ← Zig.store (α := BitVec 64) 8 i245 i247
                                let i249 ← Zig.callM (Zig.ptrProject i240 (·.add 24))
                                let _i250 ← Zig.store (α := Bool) 1 i249 v227
                                let i251 ← Zig.callM (Zig.ptrProject i240 (·.add 25))
                                let _i252 ← Zig.store (α := Bool) 1 i251 i190
                                let i253 ← Zig.callM (Zig.ptrProject i240 (·.add 26))
                                let _i254 ← Zig.store (α := Bool) 1 i253 i170
                                let i255 ← pure ((← get).top)
                                let i256 ← Zig.add false i255 (1 : BitVec 64)
                                let _i257 ← modify (fun s => { s with top := i256 })
                                let _i259 ← modify (fun s => { s with range := { s.range with a := v191 } })
                                let _i261 ← modify (fun s => { s with range := { s.range with b := v207 } })
                                let _i263 ← modify (fun s => { s with range := { s.range with leftmost := v221 } })
                                let _i265 ← modify (fun s => { s with range := { s.range with balanced := true } })
                                let _i267 ← modify (fun s => { s with range := { s.range with partitioned := i170 } })
                                pure .br24)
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
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
  | .br24 => (do
    pure .rep23)
  | e => pure e

def sort_pdq_pdqContext__anon_91b5e0202444.loop21 (p0 : BitVec 64) (p2 : zigc_c_stdlib_qsort_r_Context) (i12 : Zig.Ptr) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit := do
  Zig.callM Zig.tick
  match ← ((do
    Zig.loop (sort_pdq_pdqContext__anon_91b5e0202444.loop23 p0 p2 i12) sort_pdq_pdqContext__anon_91b5e0202444.again23) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
  | .br22 => (do
    match ← ((do
      let i271 ← pure ((← get).top)
      let i272 ← Zig.callR (math_sub__anon_b9091a243743 i271 (1 : BitVec 64))
      let i273 ← pure (Zig.isNonErr i272)
      if i273 then (do
        let i275 ← Zig.callR (Zig.unwrapPayload i272)
        pure (.br270 i275))
      else (do
        let _i277 ← Zig.callR (Zig.unwrapErr i272)
        pure .br20)) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
    | .br270 v270 => (do
      let _i279 ← modify (fun s => { s with top := v270 })
      let i280 ← pure ((← get).top)
      let i281 ← pure (Zig.lt false i280 (64 : BitVec 64))
      match ← ((do
        if i281 then (do
          pure .br282)
        else (do
          throw (.site sort_pdq_pdqContext__anon_91b5e0202444Locals 285 .outOfBounds))) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
      | .br282 => (do
        let i287 ← Zig.callM (Zig.checkIndex (64 : BitVec 64) i280 >>= fun _ => Zig.load (sort_pdq_Range) 8 (i12.elem 32 i280))
        let _i288 ← modify (fun s => { s with range := i287 })
        pure .rep21)
      | e => pure e)
    | e => pure e)
  | e => pure e

def sort_pdq_pdqContext__anon_91b5e0202444 (p0 : BitVec 64) (p1 : BitVec 64) (p2 : zigc_c_stdlib_qsort_r_Context) : Zig.MemM (Unit) := do
  let s79 ← Zig.allocStack 8 8
  let s163 ← Zig.allocStack 8 8
  let s12 ← Zig.allocStack 2048 8
  let e ← ((do
    match ← ((do
      let i4 ← pure (p1)
      let i5 ← pure (p0)
      let i6 ← pure (Zig.gt false i4 i5)
      if i6 then (do
        let i8 ← Zig.sub false p1 p0
        let i9 ← Zig.callR (math_log2_int__anon_605f24763ac4 i8)
        pure (.br3 i9))
      else (do
        pure (.br3 (0 : BitVec 6)))) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
    | .br3 v3 => (do
      let i12 ← pure (← get).stack
      let _i13 ← Zig.storeUndef (Vector (sort_pdq_Range) 64) 8 i12
      let i15 ← Zig.intCast false false 64 v3 (safe := false)
      let i16 ← pure { a := p0, b := p1, limit := i15, leftmost := true, balanced := true, partitioned := true : sort_pdq_Range }
      let _i17 ← modify (fun s => { s with range := i16 })
      let _i19 ← modify (fun s => { s with top := (0 : BitVec 64) })
      match ← ((do
        Zig.loop (sort_pdq_pdqContext__anon_91b5e0202444.loop21 p0 p2 i12) sort_pdq_pdqContext__anon_91b5e0202444.again21) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit) with
      | .br20 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.MM sort_pdq_pdqContext__anon_91b5e0202444Locals sort_pdq_pdqContext__anon_91b5e0202444Exit).run' { (default : sort_pdq_pdqContext__anon_91b5e0202444Locals) with pivot := s79, mid := s163, stack := s12 }
  Zig.free s12
  Zig.free s163
  Zig.free s79
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] sort_pdq_pdqContext__anon_91b5e0202444.loop23 sort_pdq_pdqContext__anon_91b5e0202444.loop21 sort_pdq_pdqContext__anon_91b5e0202444

structure mem_sortUnstableContext__anon_3f55d1261a5cLocals where
  deriving Inhabited

inductive mem_sortUnstableContext__anon_3f55d1261a5cExit where
  | ret

def mem_sortUnstableContext__anon_3f55d1261a5c (p0 : BitVec 64) (p1 : BitVec 64) (p2 : zigc_c_stdlib_qsort_r_Context) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← Zig.callM (sort_pdq_pdqContext__anon_91b5e0202444 p0 p1 p2)
    pure .ret) : Zig.MM mem_sortUnstableContext__anon_3f55d1261a5cLocals mem_sortUnstableContext__anon_3f55d1261a5cExit).run' (default : mem_sortUnstableContext__anon_3f55d1261a5cLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] mem_sortUnstableContext__anon_3f55d1261a5c

structure zigc_c_stdlib_qsort_rLocals where
  deriving Inhabited

inductive zigc_c_stdlib_qsort_rExit where
  | ret

def zigc_c_stdlib_qsort_r (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : Zig.Ptr) (p4 : Option (Zig.Ptr)) : Zig.MemM (Unit) := do
  let e ← ((do
    let i5 ← pure (p0)
    let i6 ← pure { base := i5, size := p2, compare := p3, arg := p4 : zigc_c_stdlib_qsort_r_Context }
    let _i7 ← Zig.callM (mem_sortUnstableContext__anon_3f55d1261a5c (0 : BitVec 64) p1 i6)
    pure .ret) : Zig.MM zigc_c_stdlib_qsort_rLocals zigc_c_stdlib_qsort_rExit).run' (default : zigc_c_stdlib_qsort_rLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] zigc_c_stdlib_qsort_r

structure count_caseLocals where
  n : BitVec 32
  v : Zig.Ptr
  count : Zig.Ptr
  deriving Inhabited

inductive count_caseExit where
  | ret (v : BitVec 64)
  | br7

def count_case (p0 : BitVec 32) : Zig.MemM (BitVec 64) := do
  let s3 ← Zig.allocStack 16 4
  let s5 ← Zig.allocStack 4 4
  let e ← ((do
    let _i2 ← modify (fun s => { s with n := p0 })
    let i3 ← pure (← get).v
    let _i4 ← Zig.store (α := Vector (BitVec 32) 4) 4 i3 (#v[(4 : BitVec 32), (4 : BitVec 32), (4 : BitVec 32), (4 : BitVec 32)] : Vector (BitVec 32) 4)
    let i5 ← pure (← get).count
    let _i6 ← Zig.store (α := BitVec 32) 4 i5 (0 : BitVec 32)
    match ← ((do
      let i8 ← pure ((← get).n)
      let i9 ← pure (i8)
      let i10 ← pure (Zig.gt false i9 (4 : BitVec 32))
      if i10 then (do
        pure (.ret (-(1 : BitVec 64))))
      else (do
        pure .br7)) : Zig.MM count_caseLocals count_caseExit) with
    | .br7 => (do
      let i14 ← pure (i3)
      let i15 ← Zig.callM (Zig.ptrToOptional i14)
      let i16 ← pure ((← get).n)
      let i17 ← Zig.intCast false false 64 i16 (safe := false)
      let i18 ← pure (some i5)
      let _i19 ← Zig.callM (zigc_c_stdlib_qsort_r (← Zig.callM (Zig.abiPtr ({ nonNull := true, align := 1, sentinel := none } : Zig.AbiPtrReq) (Zig.ptrOfOptional i15))) i17 (4 : BitVec 64) (← Zig.callM (Zig.abiPtr ({ nonNull := true, align := 1, sentinel := none } : Zig.AbiPtrReq) (Zig.ptrOfOptional (some (⟨some 0, 0⟩ : Zig.Ptr))))) i18)
      let i20 ← Zig.load (BitVec 32) 4 i5
      let i21 ← Zig.intCast true true 64 i20 (safe := false)
      pure (.ret i21))
    | e => pure e) : Zig.MM count_caseLocals count_caseExit).run' { (default : count_caseLocals) with v := s3, count := s5 }
  Zig.free s5
  Zig.free s3
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] count_case

structure digitsLocals where
  v : Zig.Ptr
  n : BitVec 64
  r : BitVec 64
  i : BitVec 64
  deriving Inhabited

inductive digitsExit where
  | ret (v : BitVec 64)
  | br13
  | br11
  | br8
  | rep12

def digits.again12 : digitsExit → Bool
  | .rep12 => true
  | _ => false

def digits.loop12  : Zig.MM digitsLocals digitsExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i14 ← pure ((← get).i)
    let i15 ← pure ((← get).n)
    let i16 ← pure (i14)
    let i17 ← pure (i15)
    let i18 ← pure (Zig.lt false i16 i17)
    if i18 then (do
      let i20 ← pure ((← get).r)
      let i21 ← Zig.mul true i20 (10 : BitVec 64)
      let i22 ← pure ((← get).i)
      let i23 ← pure ((← get).v)
      let i24 ← Zig.callM (Zig.load (BitVec 32) 4 (i23.elemSigned 4 i22))
      let i25 ← Zig.intCast true true 64 i24 (safe := false)
      let i26 ← Zig.add true i21 i25
      let _i27 ← modify (fun s => { s with r := i26 })
      let i28 ← pure ((← get).i)
      let i29 ← pure (Zig.addWrap i28 (1 : BitVec 64))
      let _i30 ← modify (fun s => { s with i := i29 })
      pure .br13)
    else (do
      pure .br11)) : Zig.MM digitsLocals digitsExit) with
  | .br13 => (do
    pure .rep12)
  | e => pure e

def digits (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with v := p0 })
    let _i5 ← modify (fun s => { s with n := p1 })
    let _i7 ← modify (fun s => { s with r := (0 : BitVec 64) })
    match ← ((do
      let _i10 ← modify (fun s => { s with i := (0 : BitVec 64) })
      match ← ((do
        Zig.loop (digits.loop12 ) digits.again12) : Zig.MM digitsLocals digitsExit) with
      | .br11 => (do
        pure .br8)
      | e => pure e) : Zig.MM digitsLocals digitsExit) with
    | .br8 => (do
      let i35 ← pure ((← get).r)
      pure (.ret i35))
    | e => pure e) : Zig.MM digitsLocals digitsExit).run' (default : digitsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] digits.loop12 digits

structure zigc_c_stdlib_bsearchLocals where
  low : BitVec 64
  high : BitVec 64
  deriving Inhabited

inductive zigc_c_stdlib_bsearchExit where
  | ret (v : Option (Zig.Ptr))
  | br31
  | br19
  | br12
  | br10
  | rep11

def zigc_c_stdlib_bsearch.again11 : zigc_c_stdlib_bsearchExit → Bool
  | .rep11 => true
  | _ => false

def zigc_c_stdlib_bsearch.loop11 (p0 : Zig.Ptr) (p3 : BitVec 64) (p4 : Zig.Ptr) (i5 : Zig.Ptr) : Zig.MM zigc_c_stdlib_bsearchLocals zigc_c_stdlib_bsearchExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i13 ← pure ((← get).low)
    let i14 ← pure ((← get).high)
    let i15 ← pure (i13)
    let i16 ← pure (i14)
    let i17 ← pure (Zig.lt false i15 i16)
    if i17 then (do
      match ← ((do
        let i20 ← pure ((← get).low)
        let i21 ← pure ((← get).high)
        let i22 ← pure ((← get).low)
        let i23 ← Zig.sub false i21 i22
        let i24 ← Zig.divTrunc false i23 (2 : BitVec 64)
        let i25 ← Zig.add false i20 i24
        let i26 ← Zig.mul false i25 p3
        let i27 ← Zig.callM (Zig.ptrProject i5 (·.elem 1 i26))
        let i28 ← pure (i27)
        let i29 ← (if p4 == (⟨some 1, 0⟩ : Zig.Ptr) then (do Zig.callM (up (← Zig.callM (Zig.abiPtrOpt ({ nonNull := false, align := 1, sentinel := none } : Zig.AbiPtrReq) p0)) (← Zig.callM (Zig.abiPtrOpt ({ nonNull := false, align := 1, sentinel := none } : Zig.AbiPtrReq) i28)))) else if p4 == (⟨some 2, 0⟩ : Zig.Ptr) then (do Zig.callM (down (← Zig.callM (Zig.abiPtrOpt ({ nonNull := false, align := 1, sentinel := none } : Zig.AbiPtrReq) p0)) (← Zig.callM (Zig.abiPtrOpt ({ nonNull := false, align := 1, sentinel := none } : Zig.AbiPtrReq) i28)))) else throw .illegal)
        let i30 ← Zig.callR (math_order__anon_460c95054abc i29)
        match ← ((do
          match i30 with
          | .eq => (do
            let i35 ← pure (i27)
            let i36 ← pure (i35)
            let i37 ← pure (some i36)
            pure (.ret i37))
          | .gt => (do
            let i39 ← Zig.add false i25 (1 : BitVec 64)
            let _i40 ← modify (fun s => { s with low := i39 })
            pure .br31)
          | .lt => (do
            let _i42 ← modify (fun s => { s with high := i25 })
            pure .br31)) : Zig.MM zigc_c_stdlib_bsearchLocals zigc_c_stdlib_bsearchExit) with
        | .br31 => (do
          pure .br19)
        | e => pure e) : Zig.MM zigc_c_stdlib_bsearchLocals zigc_c_stdlib_bsearchExit) with
      | .br19 => (do
        pure .br12)
      | e => pure e)
    else (do
      pure .br10)) : Zig.MM zigc_c_stdlib_bsearchLocals zigc_c_stdlib_bsearchExit) with
  | .br12 => (do
    pure .rep11)
  | e => pure e

def zigc_c_stdlib_bsearch (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) (p3 : BitVec 64) (p4 : Zig.Ptr) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let i5 ← pure (p1)
    let _i7 ← modify (fun s => { s with low := (0 : BitVec 64) })
    let _i9 ← modify (fun s => { s with high := p2 })
    match ← ((do
      Zig.loop (zigc_c_stdlib_bsearch.loop11 p0 p3 p4 i5) zigc_c_stdlib_bsearch.again11) : Zig.MM zigc_c_stdlib_bsearchLocals zigc_c_stdlib_bsearchExit) with
    | .br10 => (do
      pure (.ret none))
    | e => pure e) : Zig.MM zigc_c_stdlib_bsearchLocals zigc_c_stdlib_bsearchExit).run' (default : zigc_c_stdlib_bsearchLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] zigc_c_stdlib_bsearch.loop11 zigc_c_stdlib_bsearch

structure find_caseLocals where
  key : Zig.Ptr
  n : BitVec 32
  v : Zig.Ptr
  p : Zig.Ptr
  deriving Inhabited

inductive find_caseExit where
  | ret (v : BitVec 64)
  | br10
  | br26
  | br46
  | br33 (v : BitVec 64)

def find_case (p0 : BitVec 32) (p1 : BitVec 32) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 4 4
  let s6 ← Zig.allocStack 20 4
  let e ← ((do
    let i2 ← pure (← get).key
    let _i3 ← Zig.store (α := BitVec 32) 4 i2 p0
    let _i5 ← modify (fun s => { s with n := p1 })
    let i6 ← pure (← get).v
    let _i7 ← Zig.store (α := Vector (BitVec 32) 5) 4 i6 (#v[(1 : BitVec 32), (3 : BitVec 32), (5 : BitVec 32), (7 : BitVec 32), (9 : BitVec 32)] : Vector (BitVec 32) 5)
    let _i9 ← modify (fun s => { s with p := default })
    match ← ((do
      let i11 ← pure ((← get).n)
      let i12 ← pure (i11)
      let i13 ← pure (Zig.gt false i12 (5 : BitVec 32))
      if i13 then (do
        pure (.ret (-(2 : BitVec 64))))
      else (do
        pure .br10)) : Zig.MM find_caseLocals find_caseExit) with
    | .br10 => (do
      let i17 ← pure (some i2)
      let i18 ← pure (i6)
      let i19 ← Zig.callM (Zig.ptrToOptional i18)
      let i20 ← pure ((← get).n)
      let i21 ← Zig.intCast false false 64 i20 (safe := false)
      let i22 ← Zig.callM (zigc_c_stdlib_bsearch (← Zig.callM (Zig.abiPtr ({ nonNull := true, align := 1, sentinel := none } : Zig.AbiPtrReq) (Zig.ptrOfOptional i17))) (← Zig.callM (Zig.abiPtr ({ nonNull := true, align := 1, sentinel := none } : Zig.AbiPtrReq) (Zig.ptrOfOptional i19))) i21 (4 : BitVec 64) (← Zig.callM (Zig.abiPtr ({ nonNull := true, align := 1, sentinel := none } : Zig.AbiPtrReq) (Zig.ptrOfOptional (some (⟨some 1, 0⟩ : Zig.Ptr))))))
      let i23 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.optPtrAddr i22)))
      let i24 ← pure (i23 &&& (3 : BitVec 64))
      let i25 ← pure (i24 == (0 : BitVec 64))
      match ← ((do
        if i25 then (do
          pure .br26)
        else (do
          throw (.site find_caseLocals 29 .panic))) : Zig.MM find_caseLocals find_caseExit) with
      | .br26 => (do
        let i31 ← (do Zig.callM ((i22).forM (fun p => Zig.checkAlign 4 p)); pure (Zig.ptrOfOptional i22))
        let _i32 ← modify (fun s => { s with p := i31 })
        match ← ((do
          let i34 ← pure ((← get).p)
          let i35 ← Zig.callM (do pure (!(← Zig.ptrIsNull i34)))
          if i35 then (do
            let i37 ← pure ((← get).p)
            let i38 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i37)))
            let i39 ← pure (i6)
            let i40 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i39)))
            let i41 ← pure (Zig.subWrap i38 i40)
            let i42 ← pure (i41)
            let i43 ← Zig.divTrunc true i42 (4 : BitVec 64)
            let i44 ← Zig.rem true i42 (4 : BitVec 64)
            let i45 ← pure (i44 == (0 : BitVec 64))
            match ← ((do
              if i45 then (do
                pure .br46)
              else (do
                throw (.site find_caseLocals 49 .panic))) : Zig.MM find_caseLocals find_caseExit) with
            | .br46 => (do
              pure (.br33 i43))
            | e => pure e)
          else (do
            pure (.br33 (-(1 : BitVec 64))))) : Zig.MM find_caseLocals find_caseExit) with
        | .br33 v33 => (do
          pure (.ret v33))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM find_caseLocals find_caseExit).run' { (default : find_caseLocals) with key := s2, v := s6 }
  Zig.free s6
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] find_case

structure zigc_c_stdlib_qsortLocals where
  deriving Inhabited

inductive zigc_c_stdlib_qsortExit where
  | ret

def zigc_c_stdlib_qsort (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let i4 ← pure (p3)
    let i5 ← pure (i4)
    let i6 ← pure (some i5)
    let _i7 ← Zig.callM (zigc_c_stdlib_qsort_r p0 p1 p2 (⟨some 3, 0⟩ : Zig.Ptr) i6)
    pure .ret) : Zig.MM zigc_c_stdlib_qsortLocals zigc_c_stdlib_qsortExit).run' (default : zigc_c_stdlib_qsortLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] zigc_c_stdlib_qsort

structure sort_caseLocals where
  k : BitVec 32
  n : BitVec 32
  v : Zig.Ptr
  deriving Inhabited

inductive sort_caseExit where
  | ret (v : BitVec 64)
  | br8
  | br19 (v : Option (Zig.Ptr))
  | br25 (v : Option (Zig.Ptr))

def sort_case (p0 : BitVec 32) (p1 : BitVec 32) : Zig.MemM (BitVec 64) := do
  let s6 ← Zig.allocStack 24 4
  let e ← ((do
    let _i3 ← modify (fun s => { s with k := p0 })
    let _i5 ← modify (fun s => { s with n := p1 })
    let i6 ← pure (← get).v
    let _i7 ← Zig.store (α := Vector (BitVec 32) 6) 4 i6 (#v[(3 : BitVec 32), (1 : BitVec 32), (2 : BitVec 32), (3 : BitVec 32), (1 : BitVec 32), (2 : BitVec 32)] : Vector (BitVec 32) 6)
    match ← ((do
      let i9 ← pure ((← get).n)
      let i10 ← pure (i9)
      let i11 ← pure (Zig.gt false i10 (6 : BitVec 32))
      if i11 then (do
        pure (.ret (-(1 : BitVec 64))))
      else (do
        pure .br8)) : Zig.MM sort_caseLocals sort_caseExit) with
    | .br8 => (do
      let i15 ← pure (i6)
      let i16 ← Zig.callM (Zig.ptrToOptional i15)
      let i17 ← pure ((← get).n)
      let i18 ← Zig.intCast false false 64 i17 (safe := false)
      match ← ((do
        let i20 ← pure ((← get).k)
        let i21 ← pure (i20)
        let i22 ← pure (i21 == (0 : BitVec 32))
        if i22 then (do
          pure (.br19 (some (⟨some 1, 0⟩ : Zig.Ptr))))
        else (do
          match ← ((do
            let i26 ← pure ((← get).k)
            let i27 ← pure (i26)
            let i28 ← pure (i27 == (1 : BitVec 32))
            if i28 then (do
              pure (.br25 (some (⟨some 2, 0⟩ : Zig.Ptr))))
            else (do
              pure (.br25 none))) : Zig.MM sort_caseLocals sort_caseExit) with
          | .br25 v25 => (do
            pure (.br19 v25))
          | e => pure e)) : Zig.MM sort_caseLocals sort_caseExit) with
      | .br19 v19 => (do
        let _i33 ← Zig.callM (zigc_c_stdlib_qsort (← Zig.callM (Zig.abiPtr ({ nonNull := true, align := 1, sentinel := none } : Zig.AbiPtrReq) (Zig.ptrOfOptional i16))) i18 (4 : BitVec 64) (← Zig.callM (Zig.abiPtr ({ nonNull := true, align := 1, sentinel := none } : Zig.AbiPtrReq) (Zig.ptrOfOptional v19))))
        let i34 ← pure (i6)
        let i35 ← Zig.callM (digits i34 (6 : BitVec 64))
        pure (.ret i35))
      | e => pure e)
    | e => pure e) : Zig.MM sort_caseLocals sort_caseExit).run' { (default : sort_caseLocals) with v := s6 }
  Zig.free s6
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] sort_case

end ExternAbi.Order