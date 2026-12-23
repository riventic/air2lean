-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"none","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"lime1","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["bulk_memory","extended_const","multivalue","mutable_globals","nontrapping_fptoint","sign_ext"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":32,"schema":12,"target_triple":"wasm32-freestanding-none","zig_version":"0.14.1"}}
import ZigLean


namespace PointerWidth.Names.V0_14_1.Wasm32

open scoped Zig.Wasm32

structure Level where
  bits : BitVec 8
  deriving Repr, Inhabited, DecidableEq

def Level.low : Level := ⟨(1 : BitVec 8)⟩
def Level.high : Level := ⟨(200 : BitVec 8)⟩

def Level.toBits (e : Level) : BitVec 8 := e.bits

def Level.ofInt? (v : Int) : Option Level :=
  if 0 ≤ v ∧ v ≤ 255 then Option.some ⟨BitVec.ofInt 8 v⟩ else Option.none

def Level.tags : Zig.TagTree Level :=
  (.node (.node .nil 1 .low .nil) 200 .high .nil)

def Level.isNamed (e : Level) : Bool :=
  (Zig.TagTree.find? Level.tags (Zig.val false e.bits)).isSome

instance : Zig.Packed Level 8 where
  toBits := Level.toBits
  ofBits b := ⟨b⟩

inductive Color where
  | red
  | green
  | blue
  deriving Repr, Inhabited, DecidableEq

def Color.toBits : Color → BitVec 2
  | .red => (0 : BitVec 2)
  | .green => (1 : BitVec 2)
  | .blue => (2 : BitVec 2)

def Color.tags : Zig.TagTree Color :=
  (.node (.node .nil 0 .red .nil) 1 .green (.node .nil 2 .blue .nil))

def Color.ofInt? (v : Int) : Option Color := Zig.TagTree.find? Color.tags v

def Color.isNamed (_ : Color) : Bool := true

instance : Zig.Packed Color 2 where
  toBits := Color.toBits
  ofBits b := (Color.ofInt? (Zig.val false b)).getD default
  valid b := (Color.ofInt? (Zig.val false b)).isSome

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["Empty", "TooLong", "NoSpaceLeft", "Overflow", "InvalidUtf8", "Utf8ExpectedContinuation", "Utf8OverlongEncoding", "Utf8EncodesSurrogateHalf", "Utf8CodepointTooLarge", "Utf8InvalidStartByte", "TruncatedInput", "Utf8CannotEncodeSurrogateHalf", "CodepointTooLarge"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: the name of Color.red
  (Zig.Enc.encode (#v[114, 101, 100, 0] : Vector (BitVec 8) 4), 1, .constGlobal),
  -- 1: the name of Color.green
  (Zig.Enc.encode (#v[103, 114, 101, 101, 110, 0] : Vector (BitVec 8) 6), 1, .constGlobal),
  -- 2: the name of Color.blue
  (Zig.Enc.encode (#v[98, 108, 117, 101, 0] : Vector (BitVec 8) 5), 1, .constGlobal),
  -- 3: the name of Level.low
  (Zig.Enc.encode (#v[108, 111, 119, 0] : Vector (BitVec 8) 4), 1, .constGlobal),
  -- 4: the name of Level.high
  (Zig.Enc.encode (#v[104, 105, 103, 104, 0] : Vector (BitVec 8) 5), 1, .constGlobal),
  -- 5: the name of error.Empty
  (Zig.Enc.encode (#v[69, 109, 112, 116, 121, 0] : Vector (BitVec 8) 6), 1, .constGlobal),
  -- 6: the name of error.TooLong
  (Zig.Enc.encode (#v[84, 111, 111, 76, 111, 110, 103, 0] : Vector (BitVec 8) 8), 1, .constGlobal),
  -- 7: the name of error.NoSpaceLeft
  (Zig.Enc.encode (#v[78, 111, 83, 112, 97, 99, 101, 76, 101, 102, 116, 0] : Vector (BitVec 8) 12), 1, .constGlobal),
  -- 8: the name of error.Overflow
  (Zig.Enc.encode (#v[79, 118, 101, 114, 102, 108, 111, 119, 0] : Vector (BitVec 8) 9), 1, .constGlobal),
  -- 9: the name of error.InvalidUtf8
  (Zig.Enc.encode (#v[73, 110, 118, 97, 108, 105, 100, 85, 116, 102, 56, 0] : Vector (BitVec 8) 12), 1, .constGlobal),
  -- 10: the name of error.Utf8ExpectedContinuation
  (Zig.Enc.encode (#v[85, 116, 102, 56, 69, 120, 112, 101, 99, 116, 101, 100, 67, 111, 110, 116, 105, 110, 117, 97, 116, 105, 111, 110, 0] : Vector (BitVec 8) 25), 1, .constGlobal),
  -- 11: the name of error.Utf8OverlongEncoding
  (Zig.Enc.encode (#v[85, 116, 102, 56, 79, 118, 101, 114, 108, 111, 110, 103, 69, 110, 99, 111, 100, 105, 110, 103, 0] : Vector (BitVec 8) 21), 1, .constGlobal),
  -- 12: the name of error.Utf8EncodesSurrogateHalf
  (Zig.Enc.encode (#v[85, 116, 102, 56, 69, 110, 99, 111, 100, 101, 115, 83, 117, 114, 114, 111, 103, 97, 116, 101, 72, 97, 108, 102, 0] : Vector (BitVec 8) 25), 1, .constGlobal),
  -- 13: the name of error.Utf8CodepointTooLarge
  (Zig.Enc.encode (#v[85, 116, 102, 56, 67, 111, 100, 101, 112, 111, 105, 110, 116, 84, 111, 111, 76, 97, 114, 103, 101, 0] : Vector (BitVec 8) 22), 1, .constGlobal),
  -- 14: the name of error.Utf8InvalidStartByte
  (Zig.Enc.encode (#v[85, 116, 102, 56, 73, 110, 118, 97, 108, 105, 100, 83, 116, 97, 114, 116, 66, 121, 116, 101, 0] : Vector (BitVec 8) 21), 1, .constGlobal),
  -- 15: the name of error.TruncatedInput
  (Zig.Enc.encode (#v[84, 114, 117, 110, 99, 97, 116, 101, 100, 73, 110, 112, 117, 116, 0] : Vector (BitVec 8) 15), 1, .constGlobal),
  -- 16: the name of error.Utf8CannotEncodeSurrogateHalf
  (Zig.Enc.encode (#v[85, 116, 102, 56, 67, 97, 110, 110, 111, 116, 69, 110, 99, 111, 100, 101, 83, 117, 114, 114, 111, 103, 97, 116, 101, 72, 97, 108, 102, 0] : Vector (BitVec 8) 30), 1, .constGlobal),
  -- 17: the name of error.CodepointTooLarge
  (Zig.Enc.encode (#v[67, 111, 100, 101, 112, 111, 105, 110, 116, 84, 111, 111, 76, 97, 114, 103, 101, 0] : Vector (BitVec 8) 18), 1, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

def Color.tagName (e : Color) : Zig.Result Zig.Slice32 :=
  match e with
  | .red => pure ⟨⟨Option.some 0, 0⟩, 3⟩
  | .green => pure ⟨⟨Option.some 1, 0⟩, 5⟩
  | .blue => pure ⟨⟨Option.some 2, 0⟩, 4⟩

def Level.tagName (e : Level) : Zig.Result Zig.Slice32 :=
  match Zig.TagTree.find? (α := Zig.Slice32) (.node (.node .nil 1 ⟨⟨Option.some 3, 0⟩, 3⟩ .nil) 200 ⟨⟨Option.some 4, 0⟩, 4⟩ .nil) (Zig.val false e.toBits) with
  | Option.some s => pure s
  | Option.none => throw .illegal

def errorNameOf (e : Zig.ErrName) : Zig.Result Zig.Slice32 :=
  match errorTable.idxOf? e with
  | some k => pure ⟨⟨some (5 + k), 0⟩, BitVec.ofNat 32 e.utf8ByteSize⟩
  | none => throw .unspecified

structure colorNameLocals where
  deriving Inhabited

inductive colorNameExit where
  | ret (v : Zig.Slice32)
  | br2

def colorName (p0 : Color) : Zig.MemM (Zig.Slice32) := do
  let e ← ((do
    let i1 ← pure (Color.isNamed p0)
    match ← ((do
      if i1 then (do
        pure .br2)
      else (do
        throw (.site colorNameLocals 5 .panic))) : Zig.MM colorNameLocals colorNameExit) with
    | .br2 => (do
      let i7 ← Zig.callR (Color.tagName p0)
      pure (.ret i7))
    | e => pure e) : Zig.MM colorNameLocals colorNameExit).run' (default : colorNameLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] colorName

structure faultNameLocals where
  deriving Inhabited

inductive faultNameExit where
  | ret (v : Zig.Slice32)

def faultName (p0 : Zig.ErrName) : Zig.MemM (Zig.Slice32) := do
  let e ← ((do
    let i1 ← pure (p0)
    let i2 ← Zig.callR (errorNameOf i1)
    pure (.ret i2)) : Zig.MM faultNameLocals faultNameExit).run' (default : faultNameLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] faultName

structure levelNameLocals where
  deriving Inhabited

inductive levelNameExit where
  | ret (v : Zig.Slice32)
  | br2

def levelName (p0 : Level) : Zig.MemM (Zig.Slice32) := do
  let e ← ((do
    let i1 ← pure (Level.isNamed p0)
    match ← ((do
      if i1 then (do
        pure .br2)
      else (do
        throw (.site levelNameLocals 5 .panic))) : Zig.MM levelNameLocals levelNameExit) with
    | .br2 => (do
      let i7 ← Zig.callR (Level.tagName p0)
      pure (.ret i7))
    | e => pure e) : Zig.MM levelNameLocals levelNameExit).run' (default : levelNameLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] levelName

structure nameByteLocals where
  deriving Inhabited

inductive nameByteExit where
  | ret (v : BitVec 8)
  | br3
  | br11

def nameByte (p0 : Color) (p1 : BitVec 32) : Zig.MemM (BitVec 8) := do
  let e ← ((do
    let i2 ← pure (Color.isNamed p0)
    match ← ((do
      if i2 then (do
        pure .br3)
      else (do
        throw (.site nameByteLocals 6 .panic))) : Zig.MM nameByteLocals nameByteExit) with
    | .br3 => (do
      let i8 ← Zig.callR (Color.tagName p0)
      let i9 ← pure i8.len
      let i10 ← pure (Zig.le false p1 i9)
      match ← ((do
        if i10 then (do
          pure .br11)
        else (do
          throw (.site nameByteLocals 14 .outOfBounds))) : Zig.MM nameByteLocals nameByteExit) with
      | .br11 => (do
        let i16 ← Zig.callM (Zig.checkSentinelIndex i8.len p1 >>= fun _ => Zig.load (BitVec 8) 1 (i8.ptr.elemOf 1 p1))
        pure (.ret i16))
      | e => pure e)
    | e => pure e) : Zig.MM nameByteLocals nameByteExit).run' (default : nameByteLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] nameByte

end PointerWidth.Names.V0_14_1.Wasm32