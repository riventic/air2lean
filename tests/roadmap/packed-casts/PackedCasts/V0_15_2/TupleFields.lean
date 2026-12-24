-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.16-musl","zig_version":"0.15.2"}}
import ZigLean


namespace PackedCasts.V0_15_2.TupleFields

inductive UTag where
  | a
  | b
  deriving Repr, Inhabited, DecidableEq

def UTag.toBits : UTag → BitVec 1
  | .a => (0 : BitVec 1)
  | .b => (1 : BitVec 1)

def UTag.tags : Zig.TagTree UTag :=
  (.node (.node .nil 0 .a .nil) 1 .b .nil)

def UTag.ofInt? (v : Int) : Option UTag := Zig.TagTree.find? UTag.tags v

def UTag.isNamed (_ : UTag) : Bool := true

instance : Zig.Packed UTag 1 where
  toBits := UTag.toBits
  ofBits b := (UTag.ofInt? (Zig.val false b)).getD default
  valid b := (UTag.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc UTag where
  size := 1
  align := 1
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 1 ← Zig.Enc.decode bs
    match UTag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive U where
  | a (v : BitVec 8)
  | b (v : BitVec 16)
  | undef_a (v : BitVec 8) (written : List String)
  | undef_b (v : BitVec 16) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def U.tag : U → UTag
  | .a _ => .a
  | .undef_a _ _ => .a
  | .b _ => .b
  | .undef_b _ _ => .b

def U.get_a : U → Zig.Result (BitVec 8)
  | .a v => pure v
  | .undef_a _ _ => throw .unspecified
  | _ => throw .illegal

def U.modify_a (g : BitVec 8 → BitVec 8) : U → U
  | .a v => .a (g v)
  | .undef_a v w => .undef_a (g v) w
  | _ => .undef_a (g default) []

def U.setTag_a : U → U
  | .a v => .a v
  | .undef_a v w => .undef_a v w
  | _ => .undef_a default []

def U.set_a (v : BitVec 8) (_ : U) : U := .a v

def U.get_b : U → Zig.Result (BitVec 16)
  | .b v => pure v
  | .undef_b _ _ => throw .unspecified
  | _ => throw .illegal

def U.modify_b (g : BitVec 16 → BitVec 16) : U → U
  | .b v => .b (g v)
  | .undef_b v w => .undef_b (g v) w
  | _ => .undef_b (g default) []

def U.setTag_b : U → U
  | .b v => .b v
  | .undef_b v w => .undef_b v w
  | _ => .undef_b default []

def U.set_b (v : BitVec 16) (_ : U) : U := .b v

/-- The arms of `U`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def U.encArms (d₀ : Zig.Enc (BitVec 8)) (d₁ : Zig.Enc (BitVec 16)) : Zig.Enc.Arms U UTag where
  parts v := match v with
    | .a x₀ => [(0, d₀.encode x₀)]
    | .b x₀ => [(0, d₁.encode x₀)]
    | .undef_a _ _ => []
    | .undef_b _ _ => []
  decode t bs := match t with
    | .a => do pure (.a (← @Zig.Enc.decodeAt _ d₀ bs 0))
    | .b => do pure (.b (← @Zig.Enc.decodeAt _ d₁ bs 0))

instance : Zig.Enc U :=
  Zig.Enc.tagged 4 2 2 (inferInstance : Zig.Enc UTag) U.tag (U.encArms (inferInstance : Zig.Enc (BitVec 8)) (inferInstance : Zig.Enc (BitVec 16)))

structure S where
  a : BitVec 16
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc S :=
  Zig.Enc.record 2 2 (fun (v : S) => (v.a)) (fun t => ({ a := t } : S)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 16)))

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["C", "D", "A", "B", "WriteFailed", "ReadFailed", "EndOfStream", "Unimplemented", "InputOutput", "SystemResources", "IsDir", "OperationAborted", "BrokenPipe", "ConnectionResetByPeer", "ConnectionTimedOut", "NotOpenForReading", "SocketNotConnected", "WouldBlock", "Canceled", "AccessDenied", "ProcessNotFound", "LockViolation", "Unexpected", "PermissionDenied", "Streaming", "Unseekable", "MissingDebugInfo", "UnsupportedOperatingSystem", "InvalidRegister", "UnimplementedArch", "UnimplementedOs", "RegisterContextRequired", "ThreadContextNotSupported", "IncompatibleRegisterSize", "OutOfMemory", "InvalidDebugInfo", "Found", "SharingViolation", "PathAlreadyExists", "FileNotFound", "PipeBusy", "NoDevice", "NameTooLong", "InvalidUtf8", "InvalidWtf8", "BadPathName", "NetworkNotFound", "AntivirusInterference", "SymLinkLoop", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "FileTooBig", "NoSpaceLeft", "NotDir", "DeviceBusy", "FileLocksNotSupported", "FileBusy", "NotSupported", "FileSystem", "NotLink", "UnrecognizedVolume", "UnknownName", "MemoryMappingNotSupported", "LockedMemoryLimitExceeded", "MappingAlreadyExists", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfEndian", "UnimplementedDwarfForeignEndian", "Overflow", "EndOfBuffer", "InvalidBuffer", "InvalidAddrSize", "PointerBaseNotSpecified", "NonNativeIndirection", "PointerOverflow", "UnsupportedAddrSize", "UnsupportedDwarfVersion", "UnsupportedDwarfSection", "EndOfFile", "DiskQuota", "InvalidArgument", "NotOpenForWriting", "MessageTooBig", "InvalidExe", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "UnsupportedOperation", "BadFileFlags", "Interrupted", "InvalidArguments", "CorruptedData", "OperationNotSupported", "SwapFile", "NotSameFileSystem", "MissingFDE", "MissingCIE", "AddressOutOfRange", "InvalidOperand", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidCFARule", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "InvalidExpressionValue", "NoExpressionValue", "InvalidCFA", "RegisterSizeMismatch", "InvalidAddress", "InvalidExpressionAddress", "UnimplementedRegisterRule", "PkgConfigCrashed", "PkgConfigFailed", "PkgConfigNotInstalled", "PkgConfigInvalidOutput", "CurrentWorkingDirectoryUnlinked", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "ProcessAlreadyExec", "InvalidProcessGroupId", "InvalidName", "InvalidHandle", "WaitAbandoned", "WaitTimeOut", "Timeout", "UnsupportedReparsePointType", "UnmappedMemory", "InvalidSyscallParameters", "StreamTooLong"]

structure anyFieldsToIntLocals where
  deriving Inhabited

inductive anyFieldsToIntExit where
  | ret (v : BitVec 64)

def anyFieldsToInt (p0 : Vector (BitVec 16 × Zig.ErrName) 2) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (BitVec 16 × Zig.ErrName) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 16)) (Zig.Enc.tupleLast 4 2 2 (Zig.errorCodeEnc 16 errorTable none))); Zig.reprCast (BitVec 64) (p0 : Vector (BitVec 16 × Zig.ErrName) 2))
    pure (.ret i1)) : Zig.M anyFieldsToIntLocals anyFieldsToIntExit).run' (default : anyFieldsToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] anyFieldsToInt

structure comptimeFieldToIntLocals where
  deriving Inhabited

inductive comptimeFieldToIntExit where
  | ret (v : BitVec 32)

def comptimeFieldToInt (p0 : Vector (BitVec 16) 2) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (BitVec 16) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleLast 2 2 0 (inferInstance : Zig.Enc (BitVec 16))); Zig.reprCast (BitVec 32) (p0 : Vector (BitVec 16) 2))
    pure (.ret i1)) : Zig.M comptimeFieldToIntLocals comptimeFieldToIntExit).run' (default : comptimeFieldToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] comptimeFieldToInt

structure errFieldsToIntLocals where
  deriving Inhabited

inductive errFieldsToIntExit where
  | ret (v : BitVec 64)

def errFieldsToInt (p0 : Vector (Zig.ErrName × BitVec 8 × BitVec 8) 2) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Zig.ErrName × BitVec 8 × BitVec 8) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (Zig.errorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain))) (Zig.Enc.tupleCons 2 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 4 2 3 (inferInstance : Zig.Enc (BitVec 8))))); Zig.reprCast (BitVec 64) (p0 : Vector (Zig.ErrName × BitVec 8 × BitVec 8) 2))
    pure (.ret i1)) : Zig.M errFieldsToIntLocals errFieldsToIntExit).run' (default : errFieldsToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] errFieldsToInt

structure ixLocals where
  deriving Inhabited

inductive ixExit where
  | ret (v : BitVec 8)
  | br1 (v : BitVec 8)
  | br5 (v : BitVec 8)
  | br9 (v : BitVec 8)
  | br13 (v : BitVec 8)

def ix (p0 : Zig.ErrName) : Zig.Result (BitVec 8) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (p0 == "A")
      if i2 then (do
        pure (.br1 (1 : BitVec 8)))
      else (do
        match ← ((do
          let i6 ← pure (p0 == "B")
          if i6 then (do
            pure (.br5 (2 : BitVec 8)))
          else (do
            match ← ((do
              let i10 ← pure (p0 == "C")
              if i10 then (do
                pure (.br9 (3 : BitVec 8)))
              else (do
                match ← ((do
                  let i14 ← pure (p0 == "D")
                  if i14 then (do
                    pure (.br13 (4 : BitVec 8)))
                  else (do
                    pure (.br13 (0 : BitVec 8)))) : Zig.M ixLocals ixExit) with
                | .br13 v13 => (do
                  pure (.br9 v13))
                | e => pure e)) : Zig.M ixLocals ixExit) with
            | .br9 v9 => (do
              pure (.br5 v9))
            | e => pure e)) : Zig.M ixLocals ixExit) with
        | .br5 v5 => (do
          pure (.br1 v5))
        | e => pure e)) : Zig.M ixLocals ixExit) with
    | .br1 v1 => (do
      pure (.ret v1))
    | e => pure e) : Zig.M ixLocals ixExit).run' (default : ixLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] ix

structure intToAnyFieldsLocals where
  deriving Inhabited

inductive intToAnyFieldsExit where
  | ret (v : BitVec 32)

def intToAnyFields (p0 : BitVec 64) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (BitVec 16 × Zig.ErrName) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 16)) (Zig.Enc.tupleLast 4 2 2 (Zig.errorCodeEnc 16 errorTable none))); Zig.reprCast (Vector (BitVec 16 × Zig.ErrName) 2) (p0 : BitVec 64))
    let i2 ← Zig.call (Zig.vindex i1 (0 : BitVec 64))
    let i3 ← pure ((i2).2)
    let i4 ← Zig.call (ix i3)
    let i5 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i6 ← pure ((i5).2)
    let i7 ← Zig.call (ix i6)
    let i8 ← Zig.intCast false false 32 i7 (safe := false)
    let i9 ← pure (Zig.shl i8 (4 : BitVec 5))
    let i10 ← Zig.intCast false false 32 i4 (safe := false)
    let i11 ← pure (i10 ||| i9)
    let i12 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i13 ← pure ((i12).1)
    let i14 ← Zig.intCast false false 32 i13 (safe := false)
    let i15 ← pure (Zig.shl i14 (16 : BitVec 5))
    let i16 ← pure (i11 ||| i15)
    pure (.ret i16)) : Zig.M intToAnyFieldsLocals intToAnyFieldsExit).run' (default : intToAnyFieldsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToAnyFields

structure intToAutoFieldsLocals where
  deriving Inhabited

inductive intToAutoFieldsExit where
  | ret (v : BitVec 16)

def intToAutoFields (p0 : BitVec 64) : Zig.Result (BitVec 16) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (S × BitVec 8) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (Zig.Enc.record 2 2 (fun (v : S) => (v.a)) (fun t => ({ a := t } : S)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 16)))) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 8)))); Zig.reprCast (Vector (S × BitVec 8) 2) (p0 : BitVec 64))
    let i2 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i3 ← pure ((i2).1)
    let i4 ← pure ((i3).a)
    let i5 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i6 ← pure ((i5).2)
    let i7 ← Zig.intCast false false 16 i6 (safe := false)
    let i8 ← pure (Zig.addWrap i4 i7)
    pure (.ret i8)) : Zig.M intToAutoFieldsLocals intToAutoFieldsExit).run' (default : intToAutoFieldsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToAutoFields

structure intToComptimeFieldLocals where
  deriving Inhabited

inductive intToComptimeFieldExit where
  | ret (v : BitVec 32)

def intToComptimeField (p0 : BitVec 32) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (BitVec 16) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleLast 2 2 0 (inferInstance : Zig.Enc (BitVec 16))); Zig.reprCast (Vector (BitVec 16) 2) (p0 : BitVec 32))
    let i2 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i3 ← pure ((i2))
    let _i4 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i5 ← Zig.intCast false false 32 i3 (safe := false)
    let i6 ← pure (i5 ||| (327680 : BitVec 32))
    pure (.ret i6)) : Zig.M intToComptimeFieldLocals intToComptimeFieldExit).run' (default : intToComptimeFieldLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToComptimeField

structure intToErrFieldsLocals where
  deriving Inhabited

inductive intToErrFieldsExit where
  | ret (v : BitVec 16)

def intToErrFields (p0 : BitVec 64) : Zig.Result (BitVec 16) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Zig.ErrName × BitVec 8 × BitVec 8) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (Zig.errorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain))) (Zig.Enc.tupleCons 2 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 4 2 3 (inferInstance : Zig.Enc (BitVec 8))))); Zig.reprCast (Vector (Zig.ErrName × BitVec 8 × BitVec 8) 2) (p0 : BitVec 64))
    let i2 ← Zig.call (Zig.vindex i1 (0 : BitVec 64))
    let i3 ← pure ((i2).1)
    let i4 ← pure (i3)
    let i5 ← Zig.call (ix i4)
    let i6 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i7 ← pure ((i6).1)
    let i8 ← pure (i7)
    let i9 ← Zig.call (ix i8)
    let i10 ← Zig.intCast false false 16 i9 (safe := false)
    let i11 ← pure (Zig.shl i10 (4 : BitVec 4))
    let i12 ← Zig.intCast false false 16 i5 (safe := false)
    let i13 ← pure (i12 ||| i11)
    let i14 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i15 ← pure ((i14).2.2)
    let i16 ← Zig.intCast false false 16 i15 (safe := false)
    let i17 ← pure (Zig.shl i16 (8 : BitVec 4))
    let i18 ← pure (i13 ||| i17)
    pure (.ret i18)) : Zig.M intToErrFieldsLocals intToErrFieldsExit).run' (default : intToErrFieldsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToErrFields

structure intToNestedLocals where
  deriving Inhabited

inductive intToNestedExit where
  | ret (v : BitVec 8)

def intToNested (p0 : BitVec 64) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector ((Zig.ErrName × BitVec 16)) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleLast 4 2 0 (Zig.Enc.tupleCons 0 (Zig.errorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain))) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 16))))); Zig.reprCast (Vector ((Zig.ErrName × BitVec 16)) 2) (p0 : BitVec 64))
    let i2 ← Zig.call (Zig.vindex i1 (0 : BitVec 64))
    let i3 ← pure ((i2))
    let i4 ← pure ((i3).1)
    let i5 ← pure (i4)
    let i6 ← Zig.call (ix i5)
    let i7 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i8 ← pure ((i7))
    let i9 ← pure ((i8).1)
    let i10 ← pure (i9)
    let i11 ← Zig.call (ix i10)
    let i12 ← pure (Zig.shl i11 (4 : BitVec 3))
    let i13 ← pure (i6 ||| i12)
    pure (.ret i13)) : Zig.M intToNestedLocals intToNestedExit).run' (default : intToNestedLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToNested

structure intToOptErrFieldsLocals where
  deriving Inhabited

inductive intToOptErrFieldsExit where
  | ret (v : BitVec 8)
  | br2 (v : BitVec 8)

def intToOptErrFields (p0 : BitVec 64) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Option (Zig.ErrName) × BitVec 16) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (Zig.optionalErrorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain))) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 16)))); Zig.reprCast (Vector (Option (Zig.ErrName) × BitVec 16) 2) (p0 : BitVec 64))
    match ← ((do
      let i3 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i4 ← pure ((i3).1)
      let i5 ← pure ((i4).isSome)
      if i5 then (do
        let i7 ← Zig.optPayload i4
        let i8 ← pure (i7)
        let i9 ← Zig.call (ix i8)
        pure (.br2 i9))
      else (do
        pure (.br2 (15 : BitVec 8)))) : Zig.M intToOptErrFieldsLocals intToOptErrFieldsExit) with
    | .br2 v2 => (do
      pure (.ret v2))
    | e => pure e) : Zig.M intToOptErrFieldsLocals intToOptErrFieldsExit).run' (default : intToOptErrFieldsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToOptErrFields

structure intToOptFieldsLocals where
  deriving Inhabited

inductive intToOptFieldsExit where
  | ret (v : BitVec 16)
  | br2 (v : BitVec 8)

def intToOptFields (p0 : BitVec 48) : Zig.Result (BitVec 16) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Option (BitVec 8) × BitVec 8) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (Zig.Enc.optionRepr ((inferInstance : Zig.Enc (BitVec 8)))) (Zig.Enc.tupleLast 3 1 2 (inferInstance : Zig.Enc (BitVec 8)))); Zig.reprCast (Vector (Option (BitVec 8) × BitVec 8) 2) (p0 : BitVec 48))
    match ← ((do
      let i3 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i4 ← pure ((i3).1)
      let i5 ← pure ((i4).isSome)
      if i5 then (do
        let i7 ← Zig.optPayload i4
        pure (.br2 i7))
      else (do
        pure (.br2 (255 : BitVec 8)))) : Zig.M intToOptFieldsLocals intToOptFieldsExit) with
    | .br2 v2 => (do
      let i10 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i11 ← pure ((i10).2)
      let i12 ← Zig.intCast false false 16 i11 (safe := false)
      let i13 ← pure (Zig.shl i12 (8 : BitVec 4))
      let i14 ← Zig.intCast false false 16 v2 (safe := false)
      let i15 ← pure (i14 ||| i13)
      pure (.ret i15))
    | e => pure e) : Zig.M intToOptFieldsLocals intToOptFieldsExit).run' (default : intToOptFieldsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToOptFields

structure intToOptTuplesLocals where
  deriving Inhabited

inductive intToOptTuplesExit where
  | ret (v : BitVec 32)
  | br2 (v : Zig.ErrName × BitVec 16)

def intToOptTuples (p0 : BitVec 96) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Option (Zig.ErrName × BitVec 16)) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.optionRepr (Zig.Enc.tupleCons 0 (Zig.errorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain))) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 16))))); Zig.reprCast (Vector (Option (Zig.ErrName × BitVec 16)) 2) (p0 : BitVec 96))
    match ← ((do
      let i3 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i4 ← pure ((i3).isSome)
      if i4 then (do
        let i6 ← Zig.optPayload i3
        pure (.br2 i6))
      else (do
        pure (.ret (768 : BitVec 32)))) : Zig.M intToOptTuplesLocals intToOptTuplesExit) with
    | .br2 v2 => (do
      let i9 ← pure ((v2).1)
      let i10 ← pure (i9)
      let i11 ← Zig.call (ix i10)
      let i12 ← pure ((v2).2)
      let i13 ← Zig.intCast false false 32 i12 (safe := false)
      let i14 ← pure (Zig.shl i13 (8 : BitVec 5))
      let i15 ← Zig.intCast false false 32 i11 (safe := false)
      let i16 ← pure (i15 ||| i14)
      pure (.ret i16))
    | e => pure e) : Zig.M intToOptTuplesLocals intToOptTuplesExit).run' (default : intToOptTuplesLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToOptTuples

structure intToOptUnionFieldsLocals where
  deriving Inhabited

inductive intToOptUnionFieldsExit where
  | ret (v : BitVec 16)
  | br2 (v : Except Zig.ErrName (BitVec 8))
  | br10 (v : BitVec 16)

def intToOptUnionFields (p0 : BitVec 128) : Zig.Result (BitVec 16) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Option (Except Zig.ErrName (BitVec 8)) × BitVec 16) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (Zig.Enc.optionRepr (Zig.errorUnionCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) ((inferInstance : Zig.Enc (BitVec 8))))) (Zig.Enc.tupleLast 8 2 6 (inferInstance : Zig.Enc (BitVec 16)))); Zig.reprCast (Vector (Option (Except Zig.ErrName (BitVec 8)) × BitVec 16) 2) (p0 : BitVec 128))
    match ← ((do
      let i3 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i4 ← pure ((i3).1)
      let i5 ← pure ((i4).isSome)
      if i5 then (do
        let i7 ← Zig.optPayload i4
        pure (.br2 i7))
      else (do
        pure (.ret (768 : BitVec 16)))) : Zig.M intToOptUnionFieldsLocals intToOptUnionFieldsExit) with
    | .br2 v2 => (do
      match ← ((do
        let i11 ← pure (Zig.isNonErr v2)
        if i11 then (do
          let i13 ← Zig.call (Zig.unwrapPayload v2)
          let i14 ← Zig.intCast false false 16 i13 (safe := false)
          pure (.br10 i14))
        else (do
          let _i16 ← Zig.call (Zig.unwrapErr v2)
          let i17 ← Zig.call (Zig.unwrapErr v2)
          let i18 ← pure (i17)
          let i19 ← Zig.call (ix i18)
          let i20 ← Zig.intCast false false 16 i19 (safe := false)
          let i21 ← Zig.add false (256 : BitVec 16) i20
          pure (.br10 i21))) : Zig.M intToOptUnionFieldsLocals intToOptUnionFieldsExit) with
      | .br10 v10 => (do
        pure (.ret v10))
      | e => pure e)
    | e => pure e) : Zig.M intToOptUnionFieldsLocals intToOptUnionFieldsExit).run' (default : intToOptUnionFieldsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToOptUnionFields

structure intToTaggedFieldsLocals where
  deriving Inhabited

inductive intToTaggedFieldsExit where
  | ret (v : BitVec 16)
  | br5 (v : BitVec 16)

def intToTaggedFields (p0 : BitVec 96) : Zig.Result (BitVec 16) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (U × BitVec 8) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (Zig.Enc.tagged 4 2 2 (inferInstance : Zig.Enc UTag) U.tag (U.encArms (inferInstance : Zig.Enc (BitVec 8)) (inferInstance : Zig.Enc (BitVec 16)))) (Zig.Enc.tupleLast 6 2 4 (inferInstance : Zig.Enc (BitVec 8)))); Zig.reprCast (Vector (U × BitVec 8) 2) (p0 : BitVec 96))
    let i2 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i3 ← pure ((i2).1)
    let i4 ← pure (U.tag i3)
    match ← ((do
      match i4 with
      | .a => (do
        let i9 ← Zig.call (U.get_a i3)
        let i10 ← Zig.intCast false false 16 i9 (safe := false)
        pure (.br5 i10))
      | .b => (do
        let i12 ← Zig.call (U.get_b i3)
        pure (.br5 i12))) : Zig.M intToTaggedFieldsLocals intToTaggedFieldsExit) with
    | .br5 v5 => (do
      let i14 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i15 ← pure ((i14).2)
      let i16 ← Zig.intCast false false 16 i15 (safe := false)
      let i17 ← pure (Zig.addWrap v5 i16)
      pure (.ret i17))
    | e => pure e) : Zig.M intToTaggedFieldsLocals intToTaggedFieldsExit).run' (default : intToTaggedFieldsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToTaggedFields

structure intToUnionFieldsLocals where
  deriving Inhabited

inductive intToUnionFieldsExit where
  | ret (v : BitVec 16)
  | br2 (v : BitVec 16)

def intToUnionFields (p0 : BitVec 96) : Zig.Result (BitVec 16) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (BitVec 8 × Except Zig.ErrName (BitVec 8)) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 6 2 2 (Zig.errorUnionCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) ((inferInstance : Zig.Enc (BitVec 8)))))); Zig.reprCast (Vector (BitVec 8 × Except Zig.ErrName (BitVec 8)) 2) (p0 : BitVec 96))
    match ← ((do
      let i3 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i4 ← pure ((i3).2)
      let i5 ← pure (Zig.isNonErr i4)
      if i5 then (do
        let i7 ← Zig.call (Zig.unwrapPayload i4)
        let i8 ← Zig.intCast false false 16 i7 (safe := false)
        pure (.br2 i8))
      else (do
        let _i10 ← Zig.call (Zig.unwrapErr i4)
        let i11 ← Zig.call (Zig.unwrapErr i4)
        let i12 ← pure (i11)
        let i13 ← Zig.call (ix i12)
        let i14 ← Zig.intCast false false 16 i13 (safe := false)
        let i15 ← Zig.add false (256 : BitVec 16) i14
        pure (.br2 i15))) : Zig.M intToUnionFieldsLocals intToUnionFieldsExit) with
    | .br2 v2 => (do
      pure (.ret v2))
    | e => pure e) : Zig.M intToUnionFieldsLocals intToUnionFieldsExit).run' (default : intToUnionFieldsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToUnionFields

structure intToUnionTuplesLocals where
  deriving Inhabited

inductive intToUnionTuplesExit where
  | ret (v : BitVec 32)
  | br2 (v : Zig.ErrName × BitVec 16)

def intToUnionTuples (p0 : BitVec 96) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Except Zig.ErrName (Zig.ErrName × BitVec 16)) 2) := Zig.Enc.vectorWith 2 (Zig.errorUnionCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) (Zig.Enc.tupleCons 0 (Zig.errorCodeEnc 16 errorTable (some (⟨#["C", "D"], by decide, by decide⟩ : Zig.ErrorDomain))) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 16))))); Zig.reprCast (Vector (Except Zig.ErrName (Zig.ErrName × BitVec 16)) 2) (p0 : BitVec 96))
    match ← ((do
      let i3 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i4 ← pure (Zig.isNonErr i3)
      if i4 then (do
        let i6 ← Zig.call (Zig.unwrapPayload i3)
        pure (.br2 i6))
      else (do
        let _i8 ← Zig.call (Zig.unwrapErr i3)
        let i9 ← Zig.call (Zig.unwrapErr i3)
        let i10 ← pure (i9)
        let i11 ← Zig.call (ix i10)
        let i12 ← Zig.intCast false false 32 i11 (safe := false)
        let i13 ← Zig.add false (65536 : BitVec 32) i12
        pure (.ret i13))) : Zig.M intToUnionTuplesLocals intToUnionTuplesExit) with
    | .br2 v2 => (do
      let i15 ← pure ((v2).1)
      let i16 ← pure (i15)
      let i17 ← Zig.call (ix i16)
      let i18 ← pure ((v2).2)
      let i19 ← Zig.intCast false false 32 i18 (safe := false)
      let i20 ← pure (Zig.shl i19 (8 : BitVec 5))
      let i21 ← Zig.intCast false false 32 i17 (safe := false)
      let i22 ← pure (i21 ||| i20)
      pure (.ret i22))
    | e => pure e) : Zig.M intToUnionTuplesLocals intToUnionTuplesExit).run' (default : intToUnionTuplesLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToUnionTuples

structure nestedToIntLocals where
  deriving Inhabited

inductive nestedToIntExit where
  | ret (v : BitVec 64)

def nestedToInt (p0 : Vector ((Zig.ErrName × BitVec 16)) 2) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector ((Zig.ErrName × BitVec 16)) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleLast 4 2 0 (Zig.Enc.tupleCons 0 (Zig.errorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain))) (Zig.Enc.tupleLast 4 2 2 (inferInstance : Zig.Enc (BitVec 16))))); Zig.reprCast (BitVec 64) (p0 : Vector ((Zig.ErrName × BitVec 16)) 2))
    pure (.ret i1)) : Zig.M nestedToIntLocals nestedToIntExit).run' (default : nestedToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] nestedToInt

structure optFieldsToIntLocals where
  deriving Inhabited

inductive optFieldsToIntExit where
  | ret (v : BitVec 48)

def optFieldsToInt (p0 : Vector (Option (BitVec 8) × BitVec 8) 2) : Zig.Result (BitVec 48) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Option (BitVec 8) × BitVec 8) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (Zig.Enc.optionRepr ((inferInstance : Zig.Enc (BitVec 8)))) (Zig.Enc.tupleLast 3 1 2 (inferInstance : Zig.Enc (BitVec 8)))); Zig.reprCast (BitVec 48) (p0 : Vector (Option (BitVec 8) × BitVec 8) 2))
    pure (.ret i1)) : Zig.M optFieldsToIntLocals optFieldsToIntExit).run' (default : optFieldsToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] optFieldsToInt

structure otherLocals where
  deriving Inhabited

inductive otherExit where
  | ret (v : Except Zig.ErrName (BitVec 8))
  | br1
  | br6

def other (p0 : BitVec 8) : Zig.Result (Except Zig.ErrName (BitVec 8)) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (p0 == (0 : BitVec 8))
      if i2 then (do
        pure (.ret (.error "C" : Except Zig.ErrName (BitVec 8))))
      else (do
        pure .br1)) : Zig.M otherLocals otherExit) with
    | .br1 => (do
      match ← ((do
        let i7 ← pure (p0 == (1 : BitVec 8))
        if i7 then (do
          pure (.ret (.error "D" : Except Zig.ErrName (BitVec 8))))
        else (do
          pure .br6)) : Zig.M otherLocals otherExit) with
      | .br6 => (do
        let i11 ← pure ((.ok p0) : Except Zig.ErrName (BitVec 8))
        pure (.ret i11))
      | e => pure e)
    | e => pure e) : Zig.M otherLocals otherExit).run' (default : otherLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] other

end PackedCasts.V0_15_2.TupleFields