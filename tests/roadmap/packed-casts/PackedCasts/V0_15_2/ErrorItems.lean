-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.16-musl","zig_version":"0.15.2"}}
import ZigLean


namespace PackedCasts.V0_15_2.ErrorItems

structure S where
  a : BitVec 16
  b : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc S :=
  Zig.Enc.record 4 2 (fun (v : S) => (v.a, v.b)) (fun t => ({ a := t.1, b := t.2 } : S)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 16)) (Zig.Enc.Parts.last 2 (inferInstance : Zig.Enc (BitVec 8))))

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["C", "D", "A", "B", "WriteFailed", "ReadFailed", "EndOfStream", "Unimplemented", "InputOutput", "SystemResources", "IsDir", "OperationAborted", "BrokenPipe", "ConnectionResetByPeer", "ConnectionTimedOut", "NotOpenForReading", "SocketNotConnected", "WouldBlock", "Canceled", "AccessDenied", "ProcessNotFound", "LockViolation", "Unexpected", "PermissionDenied", "Streaming", "Unseekable", "MissingDebugInfo", "UnsupportedOperatingSystem", "InvalidRegister", "UnimplementedArch", "UnimplementedOs", "RegisterContextRequired", "ThreadContextNotSupported", "IncompatibleRegisterSize", "OutOfMemory", "InvalidDebugInfo", "Found", "SharingViolation", "PathAlreadyExists", "FileNotFound", "PipeBusy", "NoDevice", "NameTooLong", "InvalidUtf8", "InvalidWtf8", "BadPathName", "NetworkNotFound", "AntivirusInterference", "SymLinkLoop", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "FileTooBig", "NoSpaceLeft", "NotDir", "DeviceBusy", "FileLocksNotSupported", "FileBusy", "NotSupported", "FileSystem", "NotLink", "UnrecognizedVolume", "UnknownName", "MemoryMappingNotSupported", "LockedMemoryLimitExceeded", "MappingAlreadyExists", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfEndian", "UnimplementedDwarfForeignEndian", "Overflow", "EndOfBuffer", "InvalidBuffer", "InvalidAddrSize", "PointerBaseNotSpecified", "NonNativeIndirection", "PointerOverflow", "UnsupportedAddrSize", "UnsupportedDwarfVersion", "UnsupportedDwarfSection", "EndOfFile", "DiskQuota", "InvalidArgument", "NotOpenForWriting", "MessageTooBig", "InvalidExe", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "UnsupportedOperation", "BadFileFlags", "Interrupted", "InvalidArguments", "CorruptedData", "OperationNotSupported", "SwapFile", "NotSameFileSystem", "MissingFDE", "MissingCIE", "AddressOutOfRange", "InvalidOperand", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidCFARule", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "InvalidExpressionValue", "NoExpressionValue", "InvalidCFA", "RegisterSizeMismatch", "InvalidAddress", "InvalidExpressionAddress", "UnimplementedRegisterRule", "PkgConfigCrashed", "PkgConfigFailed", "PkgConfigNotInstalled", "PkgConfigInvalidOutput", "CurrentWorkingDirectoryUnlinked", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "ProcessAlreadyExec", "InvalidProcessGroupId", "InvalidName", "InvalidHandle", "WaitAbandoned", "WaitTimeOut", "Timeout", "UnsupportedReparsePointType", "UnmappedMemory", "InvalidSyscallParameters", "StreamTooLong"]

structure anyErrorsToIntLocals where
  deriving Inhabited

inductive anyErrorsToIntExit where
  | ret (v : BitVec 32)

def anyErrorsToInt (p0 : Vector (Zig.ErrName) 2) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Zig.ErrName) 2) := Zig.Enc.vectorWith 2 (Zig.errorCodeEnc 16 errorTable none); Zig.reprCast (BitVec 32) (p0 : Vector (Zig.ErrName) 2))
    pure (.ret i1)) : Zig.M anyErrorsToIntLocals anyErrorsToIntExit).run' (default : anyErrorsToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] anyErrorsToInt

structure errorUnionsToIntLocals where
  deriving Inhabited

inductive errorUnionsToIntExit where
  | ret (v : BitVec 64)

def errorUnionsToInt (p0 : Vector (Except Zig.ErrName (BitVec 16)) 2) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Except Zig.ErrName (BitVec 16)) 2) := Zig.Enc.vectorWith 2 (Zig.errorUnionCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) ((inferInstance : Zig.Enc (BitVec 16)))); Zig.reprCast (BitVec 64) (p0 : Vector (Except Zig.ErrName (BitVec 16)) 2))
    pure (.ret i1)) : Zig.M errorUnionsToIntLocals errorUnionsToIntExit).run' (default : errorUnionsToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] errorUnionsToInt

structure errorsToIntLocals where
  deriving Inhabited

inductive errorsToIntExit where
  | ret (v : BitVec 32)

def errorsToInt (p0 : Vector (Zig.ErrName) 2) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Zig.ErrName) 2) := Zig.Enc.vectorWith 2 (Zig.errorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain))); Zig.reprCast (BitVec 32) (p0 : Vector (Zig.ErrName) 2))
    pure (.ret i1)) : Zig.M errorsToIntLocals errorsToIntExit).run' (default : errorsToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] errorsToInt

structure gridToIntLocals where
  deriving Inhabited

inductive gridToIntExit where
  | ret (v : BitVec 64)

def gridToInt (p0 : Vector (Vector (Zig.ErrName) 2) 2) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Vector (Zig.ErrName) 2) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.vectorWith 2 (Zig.errorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)))); Zig.reprCast (BitVec 64) (p0 : Vector (Vector (Zig.ErrName) 2) 2))
    pure (.ret i1)) : Zig.M gridToIntLocals gridToIntExit).run' (default : gridToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] gridToInt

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

structure intToAnyErrorsLocals where
  deriving Inhabited

inductive intToAnyErrorsExit where
  | ret (v : BitVec 8)

def intToAnyErrors (p0 : BitVec 32) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Zig.ErrName) 2) := Zig.Enc.vectorWith 2 (Zig.errorCodeEnc 16 errorTable none); Zig.reprCast (Vector (Zig.ErrName) 2) (p0 : BitVec 32))
    let i2 ← Zig.call (Zig.vindex i1 (0 : BitVec 64))
    let i3 ← Zig.call (ix i2)
    let i4 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i5 ← Zig.call (ix i4)
    let i6 ← pure (Zig.shl i5 (4 : BitVec 3))
    let i7 ← pure (i3 ||| i6)
    pure (.ret i7)) : Zig.M intToAnyErrorsLocals intToAnyErrorsExit).run' (default : intToAnyErrorsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToAnyErrors

structure intToErrorUnionsLocals where
  deriving Inhabited

inductive intToErrorUnionsExit where
  | ret (v : BitVec 32)
  | br2 (v : BitVec 32)

def intToErrorUnions (p0 : BitVec 64) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Except Zig.ErrName (BitVec 16)) 2) := Zig.Enc.vectorWith 2 (Zig.errorUnionCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) ((inferInstance : Zig.Enc (BitVec 16)))); Zig.reprCast (Vector (Except Zig.ErrName (BitVec 16)) 2) (p0 : BitVec 64))
    match ← ((do
      let i3 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i4 ← pure (Zig.isNonErr i3)
      if i4 then (do
        let i6 ← Zig.call (Zig.unwrapPayload i3)
        let i7 ← Zig.intCast false false 32 i6 (safe := false)
        pure (.br2 i7))
      else (do
        let _i9 ← Zig.call (Zig.unwrapErr i3)
        let i10 ← Zig.call (Zig.unwrapErr i3)
        let i11 ← pure (i10)
        let i12 ← Zig.call (ix i11)
        let i13 ← Zig.intCast false false 32 i12 (safe := false)
        let i14 ← Zig.add false (65536 : BitVec 32) i13
        pure (.br2 i14))) : Zig.M intToErrorUnionsLocals intToErrorUnionsExit) with
    | .br2 v2 => (do
      pure (.ret v2))
    | e => pure e) : Zig.M intToErrorUnionsLocals intToErrorUnionsExit).run' (default : intToErrorUnionsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToErrorUnions

structure intToErrorsLocals where
  deriving Inhabited

inductive intToErrorsExit where
  | ret (v : BitVec 8)

def intToErrors (p0 : BitVec 32) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Zig.ErrName) 2) := Zig.Enc.vectorWith 2 (Zig.errorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain))); Zig.reprCast (Vector (Zig.ErrName) 2) (p0 : BitVec 32))
    let i2 ← Zig.call (Zig.vindex i1 (0 : BitVec 64))
    let i3 ← pure (i2)
    let i4 ← Zig.call (ix i3)
    let i5 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i6 ← pure (i5)
    let i7 ← Zig.call (ix i6)
    let i8 ← pure (Zig.shl i7 (4 : BitVec 3))
    let i9 ← pure (i4 ||| i8)
    pure (.ret i9)) : Zig.M intToErrorsLocals intToErrorsExit).run' (default : intToErrorsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToErrors

structure intToGridLocals where
  deriving Inhabited

inductive intToGridExit where
  | ret (v : BitVec 8)

def intToGrid (p0 : BitVec 64) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Vector (Zig.ErrName) 2) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.vectorWith 2 (Zig.errorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)))); Zig.reprCast (Vector (Vector (Zig.ErrName) 2) 2) (p0 : BitVec 64))
    let i2 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i3 ← Zig.call (Zig.vindex i2 (0 : BitVec 64))
    let i4 ← pure (i3)
    let i5 ← Zig.call (ix i4)
    pure (.ret i5)) : Zig.M intToGridLocals intToGridExit).run' (default : intToGridLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToGrid

structure intToOptErrorUnionsLocals where
  deriving Inhabited

inductive intToOptErrorUnionsExit where
  | ret (v : BitVec 16)
  | br2 (v : Except Zig.ErrName (BitVec 8))
  | br9 (v : BitVec 16)

def intToOptErrorUnions (p0 : BitVec 96) : Zig.Result (BitVec 16) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Option (Except Zig.ErrName (BitVec 8))) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.optionRepr (Zig.errorUnionCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) ((inferInstance : Zig.Enc (BitVec 8))))); Zig.reprCast (Vector (Option (Except Zig.ErrName (BitVec 8))) 2) (p0 : BitVec 96))
    match ← ((do
      let i3 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i4 ← pure ((i3).isSome)
      if i4 then (do
        let i6 ← Zig.optPayload i3
        pure (.br2 i6))
      else (do
        pure (.ret (768 : BitVec 16)))) : Zig.M intToOptErrorUnionsLocals intToOptErrorUnionsExit) with
    | .br2 v2 => (do
      match ← ((do
        let i10 ← pure (Zig.isNonErr v2)
        if i10 then (do
          let i12 ← Zig.call (Zig.unwrapPayload v2)
          let i13 ← Zig.intCast false false 16 i12 (safe := false)
          pure (.br9 i13))
        else (do
          let _i15 ← Zig.call (Zig.unwrapErr v2)
          let i16 ← Zig.call (Zig.unwrapErr v2)
          let i17 ← pure (i16)
          let i18 ← Zig.call (ix i17)
          let i19 ← Zig.intCast false false 16 i18 (safe := false)
          let i20 ← Zig.add false (256 : BitVec 16) i19
          pure (.br9 i20))) : Zig.M intToOptErrorUnionsLocals intToOptErrorUnionsExit) with
      | .br9 v9 => (do
        pure (.ret v9))
      | e => pure e)
    | e => pure e) : Zig.M intToOptErrorUnionsLocals intToOptErrorUnionsExit).run' (default : intToOptErrorUnionsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToOptErrorUnions

structure intToOptErrorsLocals where
  n : BitVec 8
  local4 : BitVec 64
  deriving Inhabited

inductive intToOptErrorsExit where
  | ret (v : BitVec 8)
  | br15 (v : BitVec 8)
  | br9
  | br6
  | rep7

def intToOptErrors.again7 : intToOptErrorsExit → Bool
  | .rep7 => true
  | _ => false

def intToOptErrors.loop7 (i1 : Vector (Option (Zig.ErrName)) 2) : Zig.M intToOptErrorsLocals intToOptErrorsExit := do
  let i8 ← pure ((← get).local4)
  match ← ((do
    let i10 ← pure (i8)
    let i11 ← pure (Zig.lt false i10 (2 : BitVec 64))
    if i11 then (do
      let i13 ← Zig.call (Zig.vindex i1 i8)
      let i14 ← pure ((← get).n)
      match ← ((do
        let i16 ← pure ((i13).isSome)
        if i16 then (do
          let i18 ← Zig.optPayload i13
          let i19 ← pure (i18)
          let i20 ← Zig.call (ix i19)
          pure (.br15 i20))
        else (do
          pure (.br15 (15 : BitVec 8)))) : Zig.M intToOptErrorsLocals intToOptErrorsExit) with
      | .br15 v15 => (do
        let i23 ← Zig.mul false (4 : BitVec 64) i8
        let i24 ← Zig.intCast false false 3 i23
        let i25 ← pure (Zig.shl v15 i24)
        let i26 ← pure (i14 ||| i25)
        let _i27 ← modify (fun s => { s with n := i26 })
        pure .br9)
      | e => pure e)
    else (do
      pure .br6)) : Zig.M intToOptErrorsLocals intToOptErrorsExit) with
  | .br9 => (do
    let i30 ← Zig.add false i8 (1 : BitVec 64) (safe := false)
    let _i31 ← modify (fun s => { s with local4 := i30 })
    pure .rep7)
  | e => pure e

def intToOptErrors (p0 : BitVec 32) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Option (Zig.ErrName)) 2) := Zig.Enc.vectorWith 2 (Zig.optionalErrorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain))); Zig.reprCast (Vector (Option (Zig.ErrName)) 2) (p0 : BitVec 32))
    let _i3 ← modify (fun s => { s with n := (0 : BitVec 8) })
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (intToOptErrors.loop7 i1) intToOptErrors.again7) : Zig.M intToOptErrorsLocals intToOptErrorsExit) with
    | .br6 => (do
      let i33 ← pure ((← get).n)
      pure (.ret i33))
    | e => pure e) : Zig.M intToOptErrorsLocals intToOptErrorsExit).run' (default : intToOptErrorsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToOptErrors.loop7 intToOptErrors

structure intToStructUnionsLocals where
  deriving Inhabited

inductive intToStructUnionsExit where
  | ret (v : BitVec 32)
  | br2 (v : BitVec 32)

def intToStructUnions (p0 : BitVec 96) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Except Zig.ErrName (S)) 2) := Zig.Enc.vectorWith 2 (Zig.errorUnionCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) (Zig.Enc.record 4 2 (fun (v : S) => (v.a, v.b)) (fun t => ({ a := t.1, b := t.2 } : S)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 16)) (Zig.Enc.Parts.last 2 (inferInstance : Zig.Enc (BitVec 8)))))); Zig.reprCast (Vector (Except Zig.ErrName (S)) 2) (p0 : BitVec 96))
    match ← ((do
      let i3 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i4 ← pure (Zig.isNonErr i3)
      if i4 then (do
        let i6 ← Zig.call (Zig.unwrapPayload i3)
        let i7 ← pure ((i6).a)
        let i8 ← pure ((i6).b)
        let i9 ← Zig.intCast false false 16 i8 (safe := false)
        let i10 ← pure (Zig.addWrap i7 i9)
        let i11 ← Zig.intCast false false 32 i10 (safe := false)
        pure (.br2 i11))
      else (do
        let _i13 ← Zig.call (Zig.unwrapErr i3)
        let i14 ← Zig.call (Zig.unwrapErr i3)
        let i15 ← pure (i14)
        let i16 ← Zig.call (ix i15)
        let i17 ← Zig.intCast false false 32 i16 (safe := false)
        let i18 ← Zig.add false (65536 : BitVec 32) i17
        pure (.br2 i18))) : Zig.M intToStructUnionsLocals intToStructUnionsExit) with
    | .br2 v2 => (do
      pure (.ret v2))
    | e => pure e) : Zig.M intToStructUnionsLocals intToStructUnionsExit).run' (default : intToStructUnionsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToStructUnions

structure intToVoidUnionsLocals where
  n : BitVec 8
  local4 : BitVec 64
  deriving Inhabited

inductive intToVoidUnionsExit where
  | ret (v : BitVec 8)
  | br15 (v : BitVec 8)
  | br9
  | br6
  | rep7

def intToVoidUnions.again7 : intToVoidUnionsExit → Bool
  | .rep7 => true
  | _ => false

def intToVoidUnions.loop7 (i1 : Vector (Except Zig.ErrName (Unit)) 2) : Zig.M intToVoidUnionsLocals intToVoidUnionsExit := do
  let i8 ← pure ((← get).local4)
  match ← ((do
    let i10 ← pure (i8)
    let i11 ← pure (Zig.lt false i10 (2 : BitVec 64))
    if i11 then (do
      let i13 ← Zig.call (Zig.vindex i1 i8)
      let i14 ← pure ((← get).n)
      match ← ((do
        let i16 ← pure (Zig.isNonErr i13)
        if i16 then (do
          pure (.br15 (15 : BitVec 8)))
        else (do
          let _i19 ← Zig.call (Zig.unwrapErr i13)
          let i20 ← Zig.call (Zig.unwrapErr i13)
          let i21 ← pure (i20)
          let i22 ← Zig.call (ix i21)
          pure (.br15 i22))) : Zig.M intToVoidUnionsLocals intToVoidUnionsExit) with
      | .br15 v15 => (do
        let i24 ← Zig.mul false (4 : BitVec 64) i8
        let i25 ← Zig.intCast false false 3 i24
        let i26 ← pure (Zig.shl v15 i25)
        let i27 ← pure (i14 ||| i26)
        let _i28 ← modify (fun s => { s with n := i27 })
        pure .br9)
      | e => pure e)
    else (do
      pure .br6)) : Zig.M intToVoidUnionsLocals intToVoidUnionsExit) with
  | .br9 => (do
    let i31 ← Zig.add false i8 (1 : BitVec 64) (safe := false)
    let _i32 ← modify (fun s => { s with local4 := i31 })
    pure .rep7)
  | e => pure e

def intToVoidUnions (p0 : BitVec 32) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Except Zig.ErrName (Unit)) 2) := Zig.Enc.vectorWith 2 (Zig.errorUnionCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) ((inferInstance : Zig.Enc (Unit)))); Zig.reprCast (Vector (Except Zig.ErrName (Unit)) 2) (p0 : BitVec 32))
    let _i3 ← modify (fun s => { s with n := (0 : BitVec 8) })
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (intToVoidUnions.loop7 i1) intToVoidUnions.again7) : Zig.M intToVoidUnionsLocals intToVoidUnionsExit) with
    | .br6 => (do
      let i34 ← pure ((← get).n)
      pure (.ret i34))
    | e => pure e) : Zig.M intToVoidUnionsLocals intToVoidUnionsExit).run' (default : intToVoidUnionsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToVoidUnions.loop7 intToVoidUnions

structure optErrorsToIntLocals where
  deriving Inhabited

inductive optErrorsToIntExit where
  | ret (v : BitVec 32)

def optErrorsToInt (p0 : Vector (Option (Zig.ErrName)) 2) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Option (Zig.ErrName)) 2) := Zig.Enc.vectorWith 2 (Zig.optionalErrorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain))); Zig.reprCast (BitVec 32) (p0 : Vector (Option (Zig.ErrName)) 2))
    pure (.ret i1)) : Zig.M optErrorsToIntLocals optErrorsToIntExit).run' (default : optErrorsToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] optErrorsToInt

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

structure voidUnionsToIntLocals where
  deriving Inhabited

inductive voidUnionsToIntExit where
  | ret (v : BitVec 32)

def voidUnionsToInt (p0 : Vector (Except Zig.ErrName (Unit)) 2) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Except Zig.ErrName (Unit)) 2) := Zig.Enc.vectorWith 2 (Zig.errorUnionCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) ((inferInstance : Zig.Enc (Unit)))); Zig.reprCast (BitVec 32) (p0 : Vector (Except Zig.ErrName (Unit)) 2))
    pure (.ret i1)) : Zig.M voidUnionsToIntLocals voidUnionsToIntExit).run' (default : voidUnionsToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] voidUnionsToInt

end PackedCasts.V0_15_2.ErrorItems