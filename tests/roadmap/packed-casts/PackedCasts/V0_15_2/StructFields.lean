-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.16-musl","zig_version":"0.15.2"}}
import ZigLean


namespace PackedCasts.V0_15_2.StructFields

structure UStruct__struct_1 where
  a : BitVec 16
  b : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc UStruct__struct_1 where
  size := 4
  align := 2
  encode v := Zig.Enc.fields 4 [(0, Zig.Enc.encode v.a), (2, Zig.Enc.encode v.b)]
  decode bs := do pure { a := ← Zig.Enc.decodeAt bs 0, b := ← Zig.Enc.decodeAt bs 2 }

inductive UStructTag where
  | s
  | x
  deriving Repr, Inhabited, DecidableEq

def UStructTag.toBits : UStructTag → BitVec 1
  | .s => (0 : BitVec 1)
  | .x => (1 : BitVec 1)

def UStructTag.tags : Zig.TagTree UStructTag :=
  (.node (.node .nil 0 .s .nil) 1 .x .nil)

def UStructTag.ofInt? (v : Int) : Option UStructTag := Zig.TagTree.find? UStructTag.tags v

def UStructTag.isNamed (_ : UStructTag) : Bool := true

instance : Zig.Packed UStructTag 1 where
  toBits := UStructTag.toBits
  ofBits b := (UStructTag.ofInt? (Zig.val false b)).getD default
  valid b := (UStructTag.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc UStructTag where
  size := 1
  align := 1
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 1 ← Zig.Enc.decode bs
    match UStructTag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive UStruct where
  | s (v : UStruct__struct_1)
  | x (v : BitVec 8)
  | undef_s (v : UStruct__struct_1) (written : List String)
  | undef_x (v : BitVec 8) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def UStruct.tag : UStruct → UStructTag
  | .s _ => .s
  | .undef_s _ _ => .s
  | .x _ => .x
  | .undef_x _ _ => .x

def UStruct.get_s : UStruct → Zig.Result (UStruct__struct_1)
  | .s v => pure v
  | .undef_s _ _ => throw .unspecified
  | _ => throw .illegal

def UStruct.modify_s (g : UStruct__struct_1 → UStruct__struct_1) : UStruct → UStruct
  | .s v => .s (g v)
  | .undef_s v w => .undef_s (g v) w
  | _ => .undef_s (g default) []

def UStruct.setTag_s : UStruct → UStruct
  | .s v => .s v
  | .undef_s v w => .undef_s v w
  | _ => .undef_s default []

def UStruct.set_s (v : UStruct__struct_1) (_ : UStruct) : UStruct := .s v

def UStruct.setField_s (k : String) (g : UStruct__struct_1 → UStruct__struct_1) : UStruct → UStruct
  | .s v => .s (g v)
  | .undef_s v w => if ["a", "b"].all (k :: w).contains then .s (g v) else .undef_s (g v) (k :: w)
  | _ => if ["a", "b"].all ([k]).contains then .s (g default) else .undef_s (g default) ([k])

def UStruct.get_x : UStruct → Zig.Result (BitVec 8)
  | .x v => pure v
  | .undef_x _ _ => throw .unspecified
  | _ => throw .illegal

def UStruct.modify_x (g : BitVec 8 → BitVec 8) : UStruct → UStruct
  | .x v => .x (g v)
  | .undef_x v w => .undef_x (g v) w
  | _ => .undef_x (g default) []

def UStruct.setTag_x : UStruct → UStruct
  | .x v => .x v
  | .undef_x v w => .undef_x v w
  | _ => .undef_x default []

def UStruct.set_x (v : BitVec 8) (_ : UStruct) : UStruct := .x v

/-- The arms of `UStruct`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def UStruct.encArms (d₀ : Zig.Enc (UStruct__struct_1)) (d₁ : Zig.Enc (BitVec 8)) : Zig.Enc.Arms UStruct UStructTag where
  parts v := match v with
    | .s x₀ => [(0, d₀.encode x₀)]
    | .x x₀ => [(0, d₁.encode x₀)]
    | .undef_s _ _ => []
    | .undef_x _ _ => []
  decode t bs := match t with
    | .s => do pure (.s (← @Zig.Enc.decodeAt _ d₀ bs 0))
    | .x => do pure (.x (← @Zig.Enc.decodeAt _ d₁ bs 0))

instance : Zig.Enc UStruct :=
  Zig.Enc.tagged 6 2 4 (inferInstance : Zig.Enc UStructTag) UStruct.tag (UStruct.encArms (inferInstance : Zig.Enc (UStruct__struct_1)) (inferInstance : Zig.Enc (BitVec 8)))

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

structure SWithUnion where
  u : U
  e : Zig.ErrName
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc SWithUnion where
  size := 6
  align := 2
  encode v := Zig.Enc.fields 6 [(0, Zig.Enc.encode v.u), (4, (letI : Zig.Enc (Zig.ErrName) := Zig.errorEnc (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.Enc.encode v.e))]
  decode bs := do pure { u := ← Zig.Enc.decodeAt bs 0, e := ← (letI : Zig.Enc (Zig.ErrName) := Zig.errorEnc (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.Enc.decodeAt bs 4) }

structure SUnion where
  a : BitVec 8
  u : Except Zig.ErrName (BitVec 8)
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc SUnion where
  size := 6
  align := 2
  encode v := Zig.Enc.fields 6 [(4, Zig.Enc.encode v.a), (0, (letI : Zig.Enc (Except Zig.ErrName (BitVec 8)) := Zig.errorUnionEnc (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (BitVec 8))); Zig.Enc.encode v.u))]
  decode bs := do pure { a := ← Zig.Enc.decodeAt bs 4, u := ← (letI : Zig.Enc (Except Zig.ErrName (BitVec 8)) := Zig.errorUnionEnc (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (BitVec 8))); Zig.Enc.decodeAt bs 0) }

structure STupleOpt where
  t : Option (BitVec 8) × BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc STupleOpt where
  size := 3
  align := 1
  encode v := Zig.Enc.fields 3 [(0, (letI : Zig.Enc (Option (BitVec 8) × BitVec 8) := Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (Option (BitVec 8))) (Zig.Enc.tupleLast 3 1 2 (inferInstance : Zig.Enc (BitVec 8))); Zig.Enc.encode v.t))]
  decode bs := do pure { t := ← (letI : Zig.Enc (Option (BitVec 8) × BitVec 8) := Zig.Enc.tupleCons 0 (inferInstance : Zig.Enc (Option (BitVec 8))) (Zig.Enc.tupleLast 3 1 2 (inferInstance : Zig.Enc (BitVec 8))); Zig.Enc.decodeAt bs 0) }

structure STuple where
  t : Zig.ErrName × BitVec 8 × BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc STuple where
  size := 4
  align := 2
  encode v := Zig.Enc.fields 4 [(0, (letI : Zig.Enc (Zig.ErrName × BitVec 8 × BitVec 8) := Zig.Enc.tupleCons 0 (Zig.errorEnc (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) (Zig.Enc.tupleCons 2 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 4 2 3 (inferInstance : Zig.Enc (BitVec 8)))); Zig.Enc.encode v.t))]
  decode bs := do pure { t := ← (letI : Zig.Enc (Zig.ErrName × BitVec 8 × BitVec 8) := Zig.Enc.tupleCons 0 (Zig.errorEnc (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) (Zig.Enc.tupleCons 2 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 4 2 3 (inferInstance : Zig.Enc (BitVec 8)))); Zig.Enc.decodeAt bs 0) }

structure SOptUnion where
  o : Option (Except Zig.ErrName (BitVec 8))
  x : BitVec 16
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc SOptUnion where
  size := 8
  align := 2
  encode v := Zig.Enc.fields 8 [(0, (letI : Zig.Enc (Option (Except Zig.ErrName (BitVec 8))) := Zig.Enc.optionWith (Zig.errorUnionEnc (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (BitVec 8)))); Zig.Enc.encode v.o)), (6, Zig.Enc.encode v.x)]
  decode bs := do pure { o := ← (letI : Zig.Enc (Option (Except Zig.ErrName (BitVec 8))) := Zig.Enc.optionWith (Zig.errorUnionEnc (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (BitVec 8)))); Zig.Enc.decodeAt bs 0), x := ← Zig.Enc.decodeAt bs 6 }

structure SOptE where
  o : Option (Zig.ErrName)
  x : BitVec 16
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc SOptE where
  size := 4
  align := 2
  encode v := Zig.Enc.fields 4 [(0, (letI : Zig.Enc (Option (Zig.ErrName)) := Zig.optionalErrorEnc (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.Enc.encode v.o)), (2, Zig.Enc.encode v.x)]
  decode bs := do pure { o := ← (letI : Zig.Enc (Option (Zig.ErrName)) := Zig.optionalErrorEnc (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.Enc.decodeAt bs 0), x := ← Zig.Enc.decodeAt bs 2 }

structure SOpt where
  o : Option (BitVec 8)
  b : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc SOpt where
  size := 3
  align := 1
  encode v := Zig.Enc.fields 3 [(0, Zig.Enc.encode v.o), (2, Zig.Enc.encode v.b)]
  decode bs := do pure { o := ← Zig.Enc.decodeAt bs 0, b := ← Zig.Enc.decodeAt bs 2 }

structure Inner where
  e : Zig.ErrName
  y : BitVec 16
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Inner where
  size := 4
  align := 2
  encode v := Zig.Enc.fields 4 [(0, (letI : Zig.Enc (Zig.ErrName) := Zig.errorEnc (⟨#["C", "D"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.Enc.encode v.e)), (2, Zig.Enc.encode v.y)]
  decode bs := do pure { e := ← (letI : Zig.Enc (Zig.ErrName) := Zig.errorEnc (⟨#["C", "D"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.Enc.decodeAt bs 0), y := ← Zig.Enc.decodeAt bs 2 }

structure SNested where
  x : BitVec 16
  s : Inner
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc SNested where
  size := 6
  align := 2
  encode v := Zig.Enc.fields 6 [(0, Zig.Enc.encode v.x), (2, Zig.Enc.encode v.s)]
  decode bs := do pure { x := ← Zig.Enc.decodeAt bs 0, s := ← Zig.Enc.decodeAt bs 2 }

structure SE where
  a : BitVec 8
  e : Zig.ErrName
  b : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc SE where
  size := 4
  align := 2
  encode v := Zig.Enc.fields 4 [(2, Zig.Enc.encode v.a), (0, (letI : Zig.Enc (Zig.ErrName) := Zig.errorEnc (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.Enc.encode v.e)), (3, Zig.Enc.encode v.b)]
  decode bs := do pure { a := ← Zig.Enc.decodeAt bs 2, e := ← (letI : Zig.Enc (Zig.ErrName) := Zig.errorEnc (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain); Zig.Enc.decodeAt bs 0), b := ← Zig.Enc.decodeAt bs 3 }

structure SAny where
  x : BitVec 16
  e : Zig.ErrName
  deriving Repr, Inhabited, DecidableEq

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["C", "D", "A", "B", "WriteFailed", "ReadFailed", "EndOfStream", "Unimplemented", "InputOutput", "SystemResources", "IsDir", "OperationAborted", "BrokenPipe", "ConnectionResetByPeer", "ConnectionTimedOut", "NotOpenForReading", "SocketNotConnected", "WouldBlock", "Canceled", "AccessDenied", "ProcessNotFound", "LockViolation", "Unexpected", "PermissionDenied", "Streaming", "Unseekable", "MissingDebugInfo", "UnsupportedOperatingSystem", "InvalidRegister", "UnimplementedArch", "UnimplementedOs", "RegisterContextRequired", "ThreadContextNotSupported", "IncompatibleRegisterSize", "OutOfMemory", "InvalidDebugInfo", "Found", "SharingViolation", "PathAlreadyExists", "FileNotFound", "PipeBusy", "NoDevice", "NameTooLong", "InvalidUtf8", "InvalidWtf8", "BadPathName", "NetworkNotFound", "AntivirusInterference", "SymLinkLoop", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "FileTooBig", "NoSpaceLeft", "NotDir", "DeviceBusy", "FileLocksNotSupported", "FileBusy", "NotSupported", "FileSystem", "NotLink", "UnrecognizedVolume", "UnknownName", "MemoryMappingNotSupported", "LockedMemoryLimitExceeded", "MappingAlreadyExists", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfEndian", "UnimplementedDwarfForeignEndian", "Overflow", "EndOfBuffer", "InvalidBuffer", "InvalidAddrSize", "PointerBaseNotSpecified", "NonNativeIndirection", "PointerOverflow", "UnsupportedAddrSize", "UnsupportedDwarfVersion", "UnsupportedDwarfSection", "EndOfFile", "DiskQuota", "InvalidArgument", "NotOpenForWriting", "MessageTooBig", "InvalidExe", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "UnsupportedOperation", "BadFileFlags", "Interrupted", "InvalidArguments", "CorruptedData", "OperationNotSupported", "SwapFile", "NotSameFileSystem", "MissingFDE", "MissingCIE", "AddressOutOfRange", "InvalidOperand", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidCFARule", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "InvalidExpressionValue", "NoExpressionValue", "InvalidCFA", "RegisterSizeMismatch", "InvalidAddress", "InvalidExpressionAddress", "UnimplementedRegisterRule", "PkgConfigCrashed", "PkgConfigFailed", "PkgConfigNotInstalled", "PkgConfigInvalidOutput", "CurrentWorkingDirectoryUnlinked", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "ProcessAlreadyExec", "InvalidProcessGroupId", "InvalidName", "InvalidHandle", "WaitAbandoned", "WaitTimeOut", "Timeout", "UnsupportedReparsePointType", "UnmappedMemory", "InvalidSyscallParameters", "StreamTooLong"]

structure errStructsToIntLocals where
  deriving Inhabited

inductive errStructsToIntExit where
  | ret (v : BitVec 64)

def errStructsToInt (p0 : Vector (SE) 2) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (SE) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.record 4 2 (fun (v : SE) => (v.a, v.e, v.b)) (fun t => ({ a := t.1, e := t.2.1, b := t.2.2 } : SE)) (Zig.Enc.Parts.cons 2 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.cons 0 (Zig.errorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain))) (Zig.Enc.Parts.last 3 (inferInstance : Zig.Enc (BitVec 8)))))); Zig.reprCast (BitVec 64) (p0 : Vector (SE) 2))
    pure (.ret i1)) : Zig.M errStructsToIntLocals errStructsToIntExit).run' (default : errStructsToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] errStructsToInt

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

structure intToAnyStructsLocals where
  deriving Inhabited

inductive intToAnyStructsExit where
  | ret (v : BitVec 32)

def intToAnyStructs (p0 : BitVec 64) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (SAny) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.record 4 2 (fun (v : SAny) => (v.x, v.e)) (fun t => ({ x := t.1, e := t.2 } : SAny)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 16)) (Zig.Enc.Parts.last 2 (Zig.errorCodeEnc 16 errorTable none)))); Zig.reprCast (Vector (SAny) 2) (p0 : BitVec 64))
    let i2 ← Zig.call (Zig.vindex i1 (0 : BitVec 64))
    let i3 ← pure ((i2).e)
    let i4 ← Zig.call (ix i3)
    let i5 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i6 ← pure ((i5).e)
    let i7 ← Zig.call (ix i6)
    let i8 ← Zig.intCast false false 32 i7 (safe := false)
    let i9 ← pure (Zig.shl i8 (4 : BitVec 5))
    let i10 ← Zig.intCast false false 32 i4 (safe := false)
    let i11 ← pure (i10 ||| i9)
    let i12 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i13 ← pure ((i12).x)
    let i14 ← Zig.intCast false false 32 i13 (safe := false)
    let i15 ← pure (Zig.shl i14 (16 : BitVec 5))
    let i16 ← pure (i11 ||| i15)
    pure (.ret i16)) : Zig.M intToAnyStructsLocals intToAnyStructsExit).run' (default : intToAnyStructsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToAnyStructs

structure intToErrStructsLocals where
  deriving Inhabited

inductive intToErrStructsExit where
  | ret (v : BitVec 16)

def intToErrStructs (p0 : BitVec 64) : Zig.Result (BitVec 16) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (SE) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.record 4 2 (fun (v : SE) => (v.a, v.e, v.b)) (fun t => ({ a := t.1, e := t.2.1, b := t.2.2 } : SE)) (Zig.Enc.Parts.cons 2 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.cons 0 (Zig.errorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain))) (Zig.Enc.Parts.last 3 (inferInstance : Zig.Enc (BitVec 8)))))); Zig.reprCast (Vector (SE) 2) (p0 : BitVec 64))
    let i2 ← Zig.call (Zig.vindex i1 (0 : BitVec 64))
    let i3 ← pure ((i2).e)
    let i4 ← pure (i3)
    let i5 ← Zig.call (ix i4)
    let i6 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i7 ← pure ((i6).e)
    let i8 ← pure (i7)
    let i9 ← Zig.call (ix i8)
    let i10 ← Zig.intCast false false 16 i9 (safe := false)
    let i11 ← pure (Zig.shl i10 (4 : BitVec 4))
    let i12 ← Zig.intCast false false 16 i5 (safe := false)
    let i13 ← pure (i12 ||| i11)
    let i14 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i15 ← pure ((i14).b)
    let i16 ← Zig.intCast false false 16 i15 (safe := false)
    let i17 ← pure (Zig.shl i16 (8 : BitVec 4))
    let i18 ← pure (i13 ||| i17)
    pure (.ret i18)) : Zig.M intToErrStructsLocals intToErrStructsExit).run' (default : intToErrStructsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToErrStructs

structure intToNestedStructsLocals where
  deriving Inhabited

inductive intToNestedStructsExit where
  | ret (v : BitVec 32)

def intToNestedStructs (p0 : BitVec 96) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (SNested) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.record 6 2 (fun (v : SNested) => (v.x, v.s)) (fun t => ({ x := t.1, s := t.2 } : SNested)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 16)) (Zig.Enc.Parts.last 2 (Zig.Enc.record 4 2 (fun (v : Inner) => (v.e, v.y)) (fun t => ({ e := t.1, y := t.2 } : Inner)) (Zig.Enc.Parts.cons 0 (Zig.errorCodeEnc 16 errorTable (some (⟨#["C", "D"], by decide, by decide⟩ : Zig.ErrorDomain))) (Zig.Enc.Parts.last 2 (inferInstance : Zig.Enc (BitVec 16)))))))); Zig.reprCast (Vector (SNested) 2) (p0 : BitVec 96))
    let i2 ← Zig.call (Zig.vindex i1 (0 : BitVec 64))
    let i3 ← pure ((i2).s)
    let i4 ← pure ((i3).e)
    let i5 ← pure (i4)
    let i6 ← Zig.call (ix i5)
    let i7 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i8 ← pure ((i7).s)
    let i9 ← pure ((i8).e)
    let i10 ← pure (i9)
    let i11 ← Zig.call (ix i10)
    let i12 ← Zig.intCast false false 32 i11 (safe := false)
    let i13 ← pure (Zig.shl i12 (4 : BitVec 5))
    let i14 ← Zig.intCast false false 32 i6 (safe := false)
    let i15 ← pure (i14 ||| i13)
    let i16 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i17 ← pure ((i16).s)
    let i18 ← pure ((i17).y)
    let i19 ← Zig.intCast false false 32 i18 (safe := false)
    let i20 ← pure (Zig.shl i19 (8 : BitVec 5))
    let i21 ← pure (i15 ||| i20)
    let i22 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i23 ← pure ((i22).x)
    let i24 ← pure (i23 &&& (255 : BitVec 16))
    let i25 ← Zig.intCast false false 32 i24 (safe := false)
    let i26 ← pure (Zig.shl i25 (24 : BitVec 5))
    let i27 ← pure (i21 ||| i26)
    pure (.ret i27)) : Zig.M intToNestedStructsLocals intToNestedStructsExit).run' (default : intToNestedStructsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToNestedStructs

structure intToOptErrStructsLocals where
  deriving Inhabited

inductive intToOptErrStructsExit where
  | ret (v : BitVec 8)
  | br2 (v : BitVec 8)

def intToOptErrStructs (p0 : BitVec 64) : Zig.Result (BitVec 8) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (SOptE) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.record 4 2 (fun (v : SOptE) => (v.o, v.x)) (fun t => ({ o := t.1, x := t.2 } : SOptE)) (Zig.Enc.Parts.cons 0 (Zig.optionalErrorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain))) (Zig.Enc.Parts.last 2 (inferInstance : Zig.Enc (BitVec 16))))); Zig.reprCast (Vector (SOptE) 2) (p0 : BitVec 64))
    match ← ((do
      let i3 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i4 ← pure ((i3).o)
      let i5 ← pure ((i4).isSome)
      if i5 then (do
        let i7 ← Zig.optPayload i4
        let i8 ← pure (i7)
        let i9 ← Zig.call (ix i8)
        pure (.br2 i9))
      else (do
        pure (.br2 (15 : BitVec 8)))) : Zig.M intToOptErrStructsLocals intToOptErrStructsExit) with
    | .br2 v2 => (do
      pure (.ret v2))
    | e => pure e) : Zig.M intToOptErrStructsLocals intToOptErrStructsExit).run' (default : intToOptErrStructsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToOptErrStructs

structure intToOptStructItemsLocals where
  deriving Inhabited

inductive intToOptStructItemsExit where
  | ret (v : BitVec 32)
  | br2 (v : Inner)

def intToOptStructItems (p0 : BitVec 96) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Option (Inner)) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.optionRepr (Zig.Enc.record 4 2 (fun (v : Inner) => (v.e, v.y)) (fun t => ({ e := t.1, y := t.2 } : Inner)) (Zig.Enc.Parts.cons 0 (Zig.errorCodeEnc 16 errorTable (some (⟨#["C", "D"], by decide, by decide⟩ : Zig.ErrorDomain))) (Zig.Enc.Parts.last 2 (inferInstance : Zig.Enc (BitVec 16)))))); Zig.reprCast (Vector (Option (Inner)) 2) (p0 : BitVec 96))
    match ← ((do
      let i3 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i4 ← pure ((i3).isSome)
      if i4 then (do
        let i6 ← Zig.optPayload i3
        pure (.br2 i6))
      else (do
        pure (.ret (768 : BitVec 32)))) : Zig.M intToOptStructItemsLocals intToOptStructItemsExit) with
    | .br2 v2 => (do
      let i9 ← pure ((v2).e)
      let i10 ← pure (i9)
      let i11 ← Zig.call (ix i10)
      let i12 ← pure ((v2).y)
      let i13 ← Zig.intCast false false 32 i12 (safe := false)
      let i14 ← pure (Zig.shl i13 (8 : BitVec 5))
      let i15 ← Zig.intCast false false 32 i11 (safe := false)
      let i16 ← pure (i15 ||| i14)
      pure (.ret i16))
    | e => pure e) : Zig.M intToOptStructItemsLocals intToOptStructItemsExit).run' (default : intToOptStructItemsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToOptStructItems

structure intToOptStructsLocals where
  deriving Inhabited

inductive intToOptStructsExit where
  | ret (v : BitVec 16)
  | br2 (v : BitVec 8)

def intToOptStructs (p0 : BitVec 48) : Zig.Result (BitVec 16) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (SOpt) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.record 3 1 (fun (v : SOpt) => (v.o, v.b)) (fun t => ({ o := t.1, b := t.2 } : SOpt)) (Zig.Enc.Parts.cons 0 (Zig.Enc.optionRepr ((inferInstance : Zig.Enc (BitVec 8)))) (Zig.Enc.Parts.last 2 (inferInstance : Zig.Enc (BitVec 8))))); Zig.reprCast (Vector (SOpt) 2) (p0 : BitVec 48))
    match ← ((do
      let i3 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i4 ← pure ((i3).o)
      let i5 ← pure ((i4).isSome)
      if i5 then (do
        let i7 ← Zig.optPayload i4
        pure (.br2 i7))
      else (do
        pure (.br2 (255 : BitVec 8)))) : Zig.M intToOptStructsLocals intToOptStructsExit) with
    | .br2 v2 => (do
      let i10 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i11 ← pure ((i10).b)
      let i12 ← Zig.intCast false false 16 i11 (safe := false)
      let i13 ← pure (Zig.shl i12 (8 : BitVec 4))
      let i14 ← Zig.intCast false false 16 v2 (safe := false)
      let i15 ← pure (i14 ||| i13)
      pure (.ret i15))
    | e => pure e) : Zig.M intToOptStructsLocals intToOptStructsExit).run' (default : intToOptStructsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToOptStructs

structure intToOptUnionStructsLocals where
  deriving Inhabited

inductive intToOptUnionStructsExit where
  | ret (v : BitVec 16)
  | br2 (v : Except Zig.ErrName (BitVec 8))
  | br10 (v : BitVec 16)

def intToOptUnionStructs (p0 : BitVec 128) : Zig.Result (BitVec 16) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (SOptUnion) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.record 8 2 (fun (v : SOptUnion) => (v.o, v.x)) (fun t => ({ o := t.1, x := t.2 } : SOptUnion)) (Zig.Enc.Parts.cons 0 (Zig.Enc.optionRepr (Zig.errorUnionCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) ((inferInstance : Zig.Enc (BitVec 8))))) (Zig.Enc.Parts.last 6 (inferInstance : Zig.Enc (BitVec 16))))); Zig.reprCast (Vector (SOptUnion) 2) (p0 : BitVec 128))
    match ← ((do
      let i3 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i4 ← pure ((i3).o)
      let i5 ← pure ((i4).isSome)
      if i5 then (do
        let i7 ← Zig.optPayload i4
        pure (.br2 i7))
      else (do
        pure (.ret (768 : BitVec 16)))) : Zig.M intToOptUnionStructsLocals intToOptUnionStructsExit) with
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
          pure (.br10 i21))) : Zig.M intToOptUnionStructsLocals intToOptUnionStructsExit) with
      | .br10 v10 => (do
        pure (.ret v10))
      | e => pure e)
    | e => pure e) : Zig.M intToOptUnionStructsLocals intToOptUnionStructsExit).run' (default : intToOptUnionStructsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToOptUnionStructs

structure intToStructTuplesLocals where
  deriving Inhabited

inductive intToStructTuplesExit where
  | ret (v : BitVec 32)

def intToStructTuples (p0 : BitVec 96) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Inner × BitVec 16) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tupleCons 0 (Zig.Enc.record 4 2 (fun (v : Inner) => (v.e, v.y)) (fun t => ({ e := t.1, y := t.2 } : Inner)) (Zig.Enc.Parts.cons 0 (Zig.errorCodeEnc 16 errorTable (some (⟨#["C", "D"], by decide, by decide⟩ : Zig.ErrorDomain))) (Zig.Enc.Parts.last 2 (inferInstance : Zig.Enc (BitVec 16))))) (Zig.Enc.tupleLast 6 2 4 (inferInstance : Zig.Enc (BitVec 16)))); Zig.reprCast (Vector (Inner × BitVec 16) 2) (p0 : BitVec 96))
    let i2 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i3 ← pure ((i2).1)
    let i4 ← pure ((i3).e)
    let i5 ← pure (i4)
    let i6 ← Zig.call (ix i5)
    let i7 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i8 ← pure ((i7).1)
    let i9 ← pure ((i8).y)
    let i10 ← Zig.intCast false false 32 i9 (safe := false)
    let i11 ← pure (Zig.shl i10 (8 : BitVec 5))
    let i12 ← Zig.intCast false false 32 i6 (safe := false)
    let i13 ← pure (i12 ||| i11)
    let i14 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i15 ← pure ((i14).2)
    let i16 ← pure (i15 &&& (255 : BitVec 16))
    let i17 ← Zig.intCast false false 32 i16 (safe := false)
    let i18 ← pure (Zig.shl i17 (24 : BitVec 5))
    let i19 ← pure (i13 ||| i18)
    pure (.ret i19)) : Zig.M intToStructTuplesLocals intToStructTuplesExit).run' (default : intToStructTuplesLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToStructTuples

structure intToStructUnionsLocals where
  deriving Inhabited

inductive intToStructUnionsExit where
  | ret (v : BitVec 16)
  | br4 (v : BitVec 16)

def intToStructUnions (p0 : BitVec 96) : Zig.Result (BitVec 16) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (UStruct) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.tagged 6 2 4 (inferInstance : Zig.Enc UStructTag) UStruct.tag (UStruct.encArms (Zig.Enc.record 4 2 (fun (v : UStruct__struct_1) => (v.a, v.b)) (fun t => ({ a := t.1, b := t.2 } : UStruct__struct_1)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 16)) (Zig.Enc.Parts.last 2 (inferInstance : Zig.Enc (BitVec 8))))) (inferInstance : Zig.Enc (BitVec 8)))); Zig.reprCast (Vector (UStruct) 2) (p0 : BitVec 96))
    let i2 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i3 ← pure (UStruct.tag i2)
    match ← ((do
      match i3 with
      | .s => (do
        let i8 ← Zig.call (UStruct.get_s i2)
        let i9 ← pure ((i8).a)
        let i10 ← pure ((i8).b)
        let i11 ← Zig.intCast false false 16 i10 (safe := false)
        let i12 ← pure (Zig.addWrap i9 i11)
        pure (.br4 i12))
      | .x => (do
        let i14 ← Zig.call (UStruct.get_x i2)
        let i15 ← Zig.intCast false false 16 i14 (safe := false)
        pure (.br4 i15))) : Zig.M intToStructUnionsLocals intToStructUnionsExit) with
    | .br4 v4 => (do
      pure (.ret v4))
    | e => pure e) : Zig.M intToStructUnionsLocals intToStructUnionsExit).run' (default : intToStructUnionsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToStructUnions

structure intToTupleOptStructsLocals where
  deriving Inhabited

inductive intToTupleOptStructsExit where
  | ret (v : BitVec 16)
  | br2 (v : BitVec 8)

def intToTupleOptStructs (p0 : BitVec 48) : Zig.Result (BitVec 16) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (STupleOpt) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.record 3 1 (fun (v : STupleOpt) => (v.t)) (fun t => ({ t := t } : STupleOpt)) (Zig.Enc.Parts.last 0 (Zig.Enc.tupleCons 0 (Zig.Enc.optionRepr ((inferInstance : Zig.Enc (BitVec 8)))) (Zig.Enc.tupleLast 3 1 2 (inferInstance : Zig.Enc (BitVec 8)))))); Zig.reprCast (Vector (STupleOpt) 2) (p0 : BitVec 48))
    match ← ((do
      let i3 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i4 ← pure ((i3).t)
      let i5 ← pure ((i4).1)
      let i6 ← pure ((i5).isSome)
      if i6 then (do
        let i8 ← Zig.optPayload i5
        pure (.br2 i8))
      else (do
        pure (.br2 (255 : BitVec 8)))) : Zig.M intToTupleOptStructsLocals intToTupleOptStructsExit) with
    | .br2 v2 => (do
      let i11 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i12 ← pure ((i11).t)
      let i13 ← pure ((i12).2)
      let i14 ← Zig.intCast false false 16 i13 (safe := false)
      let i15 ← pure (Zig.shl i14 (8 : BitVec 4))
      let i16 ← Zig.intCast false false 16 v2 (safe := false)
      let i17 ← pure (i16 ||| i15)
      pure (.ret i17))
    | e => pure e) : Zig.M intToTupleOptStructsLocals intToTupleOptStructsExit).run' (default : intToTupleOptStructsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToTupleOptStructs

structure intToTupleStructsLocals where
  deriving Inhabited

inductive intToTupleStructsExit where
  | ret (v : BitVec 16)

def intToTupleStructs (p0 : BitVec 64) : Zig.Result (BitVec 16) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (STuple) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.record 4 2 (fun (v : STuple) => (v.t)) (fun t => ({ t := t } : STuple)) (Zig.Enc.Parts.last 0 (Zig.Enc.tupleCons 0 (Zig.errorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain))) (Zig.Enc.tupleCons 2 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.tupleLast 4 2 3 (inferInstance : Zig.Enc (BitVec 8))))))); Zig.reprCast (Vector (STuple) 2) (p0 : BitVec 64))
    let i2 ← Zig.call (Zig.vindex i1 (0 : BitVec 64))
    let i3 ← pure ((i2).t)
    let i4 ← pure ((i3).1)
    let i5 ← pure (i4)
    let i6 ← Zig.call (ix i5)
    let i7 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i8 ← pure ((i7).t)
    let i9 ← pure ((i8).1)
    let i10 ← pure (i9)
    let i11 ← Zig.call (ix i10)
    let i12 ← Zig.intCast false false 16 i11 (safe := false)
    let i13 ← pure (Zig.shl i12 (4 : BitVec 4))
    let i14 ← Zig.intCast false false 16 i6 (safe := false)
    let i15 ← pure (i14 ||| i13)
    let i16 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i17 ← pure ((i16).t)
    let i18 ← pure ((i17).2.2)
    let i19 ← Zig.intCast false false 16 i18 (safe := false)
    let i20 ← pure (Zig.shl i19 (8 : BitVec 4))
    let i21 ← pure (i15 ||| i20)
    pure (.ret i21)) : Zig.M intToTupleStructsLocals intToTupleStructsExit).run' (default : intToTupleStructsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] intToTupleStructs

structure intToUnionStructItemsLocals where
  deriving Inhabited

inductive intToUnionStructItemsExit where
  | ret (v : BitVec 32)
  | br2 (v : Inner)

def intToUnionStructItems (p0 : BitVec 96) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (Except Zig.ErrName (Inner)) 2) := Zig.Enc.vectorWith 2 (Zig.errorUnionCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) (Zig.Enc.record 4 2 (fun (v : Inner) => (v.e, v.y)) (fun t => ({ e := t.1, y := t.2 } : Inner)) (Zig.Enc.Parts.cons 0 (Zig.errorCodeEnc 16 errorTable (some (⟨#["C", "D"], by decide, by decide⟩ : Zig.ErrorDomain))) (Zig.Enc.Parts.last 2 (inferInstance : Zig.Enc (BitVec 16)))))); Zig.reprCast (Vector (Except Zig.ErrName (Inner)) 2) (p0 : BitVec 96))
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
        pure (.ret i13))) : Zig.M intToUnionStructItemsLocals intToUnionStructItemsExit) with
    | .br2 v2 => (do
      let i15 ← pure ((v2).e)
      let i16 ← pure (i15)
      let i17 ← Zig.call (ix i16)
      let i18 ← pure ((v2).y)
      let i19 ← Zig.intCast false false 32 i18 (safe := false)
      let i20 ← pure (Zig.shl i19 (8 : BitVec 5))
      let i21 ← Zig.intCast false false 32 i17 (safe := false)
      let i22 ← pure (i21 ||| i20)
      pure (.ret i22))
    | e => pure e) : Zig.M intToUnionStructItemsLocals intToUnionStructItemsExit).run' (default : intToUnionStructItemsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToUnionStructItems

structure intToUnionStructsLocals where
  deriving Inhabited

inductive intToUnionStructsExit where
  | ret (v : BitVec 32)
  | br2 (v : BitVec 32)

def intToUnionStructs (p0 : BitVec 96) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (SUnion) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.record 6 2 (fun (v : SUnion) => (v.a, v.u)) (fun t => ({ a := t.1, u := t.2 } : SUnion)) (Zig.Enc.Parts.cons 4 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.last 0 (Zig.errorUnionCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)) ((inferInstance : Zig.Enc (BitVec 8))))))); Zig.reprCast (Vector (SUnion) 2) (p0 : BitVec 96))
    match ← ((do
      let i3 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i4 ← pure ((i3).u)
      let i5 ← pure (Zig.isNonErr i4)
      if i5 then (do
        let i7 ← Zig.call (Zig.unwrapPayload i4)
        let i8 ← Zig.intCast false false 32 i7 (safe := false)
        pure (.br2 i8))
      else (do
        let _i10 ← Zig.call (Zig.unwrapErr i4)
        let i11 ← Zig.call (Zig.unwrapErr i4)
        let i12 ← pure (i11)
        let i13 ← Zig.call (ix i12)
        let i14 ← Zig.intCast false false 32 i13 (safe := false)
        let i15 ← Zig.add false (256 : BitVec 32) i14
        pure (.br2 i15))) : Zig.M intToUnionStructsLocals intToUnionStructsExit) with
    | .br2 v2 => (do
      let i17 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i18 ← pure ((i17).a)
      let i19 ← Zig.intCast false false 32 i18 (safe := false)
      let i20 ← pure (Zig.shl i19 (16 : BitVec 5))
      let i21 ← pure (v2 ||| i20)
      pure (.ret i21))
    | e => pure e) : Zig.M intToUnionStructsLocals intToUnionStructsExit).run' (default : intToUnionStructsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToUnionStructs

structure intToWithUnionStructsLocals where
  deriving Inhabited

inductive intToWithUnionStructsExit where
  | ret (v : BitVec 32)
  | br5 (v : BitVec 32)

def intToWithUnionStructs (p0 : BitVec 96) : Zig.Result (BitVec 32) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (SWithUnion) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.record 6 2 (fun (v : SWithUnion) => (v.u, v.e)) (fun t => ({ u := t.1, e := t.2 } : SWithUnion)) (Zig.Enc.Parts.cons 0 (Zig.Enc.tagged 4 2 2 (inferInstance : Zig.Enc UTag) U.tag (U.encArms (inferInstance : Zig.Enc (BitVec 8)) (inferInstance : Zig.Enc (BitVec 16)))) (Zig.Enc.Parts.last 4 (Zig.errorCodeEnc 16 errorTable (some (⟨#["A", "B"], by decide, by decide⟩ : Zig.ErrorDomain)))))); Zig.reprCast (Vector (SWithUnion) 2) (p0 : BitVec 96))
    let i2 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
    let i3 ← pure ((i2).u)
    let i4 ← pure (U.tag i3)
    match ← ((do
      match i4 with
      | .a => (do
        let i9 ← Zig.call (U.get_a i3)
        let i10 ← Zig.intCast false false 32 i9 (safe := false)
        pure (.br5 i10))
      | .b => (do
        let i12 ← Zig.call (U.get_b i3)
        let i13 ← Zig.intCast false false 32 i12 (safe := false)
        pure (.br5 i13))) : Zig.M intToWithUnionStructsLocals intToWithUnionStructsExit) with
    | .br5 v5 => (do
      let i15 ← Zig.call (Zig.vindex i1 (1 : BitVec 64))
      let i16 ← pure ((i15).e)
      let i17 ← pure (i16)
      let i18 ← Zig.call (ix i17)
      let i19 ← Zig.intCast false false 32 i18 (safe := false)
      let i20 ← pure (Zig.shl i19 (16 : BitVec 5))
      let i21 ← pure (v5 ||| i20)
      pure (.ret i21))
    | e => pure e) : Zig.M intToWithUnionStructsLocals intToWithUnionStructsExit).run' (default : intToWithUnionStructsLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] intToWithUnionStructs

structure nestedStructsToIntLocals where
  deriving Inhabited

inductive nestedStructsToIntExit where
  | ret (v : BitVec 96)

def nestedStructsToInt (p0 : Vector (SNested) 2) : Zig.Result (BitVec 96) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (SNested) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.record 6 2 (fun (v : SNested) => (v.x, v.s)) (fun t => ({ x := t.1, s := t.2 } : SNested)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 16)) (Zig.Enc.Parts.last 2 (Zig.Enc.record 4 2 (fun (v : Inner) => (v.e, v.y)) (fun t => ({ e := t.1, y := t.2 } : Inner)) (Zig.Enc.Parts.cons 0 (Zig.errorCodeEnc 16 errorTable (some (⟨#["C", "D"], by decide, by decide⟩ : Zig.ErrorDomain))) (Zig.Enc.Parts.last 2 (inferInstance : Zig.Enc (BitVec 16)))))))); Zig.reprCast (BitVec 96) (p0 : Vector (SNested) 2))
    pure (.ret i1)) : Zig.M nestedStructsToIntLocals nestedStructsToIntExit).run' (default : nestedStructsToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] nestedStructsToInt

structure optStructsToIntLocals where
  deriving Inhabited

inductive optStructsToIntExit where
  | ret (v : BitVec 48)

def optStructsToInt (p0 : Vector (SOpt) 2) : Zig.Result (BitVec 48) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Vector (SOpt) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.record 3 1 (fun (v : SOpt) => (v.o, v.b)) (fun t => ({ o := t.1, b := t.2 } : SOpt)) (Zig.Enc.Parts.cons 0 (Zig.Enc.optionRepr ((inferInstance : Zig.Enc (BitVec 8)))) (Zig.Enc.Parts.last 2 (inferInstance : Zig.Enc (BitVec 8))))); Zig.reprCast (BitVec 48) (p0 : Vector (SOpt) 2))
    pure (.ret i1)) : Zig.M optStructsToIntLocals optStructsToIntExit).run' (default : optStructsToIntLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] optStructsToInt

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

end PackedCasts.V0_15_2.StructFields