-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"arch11","endian":"big","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["dfp_packed_conversion","dfp_zoned_conversion","distinct_ops","enhanced_dat_2","execution_hint","fast_serialization","fp_extension","high_word","interlocked_access1","load_and_trap","load_and_zero_rightmost_byte","load_store_on_cond","load_store_on_cond_2","message_security_assist_extension3","message_security_assist_extension4","message_security_assist_extension5","miscellaneous_extensions","population_count","processor_assist","reset_reference_bits_multiple","transactional_execution","vector"],"float_mode":"per-instruction","name":"abi64-be-v1","pointer_bits":64,"schema":12,"target_triple":"s390x-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace BigEndian.WideAlign.V0_17_1.S390x

open scoped Zig.BigEndian

inductive TUTag where
  | a
  | b
  deriving Repr, Inhabited, DecidableEq

def TUTag.toBits : TUTag → BitVec 1
  | .a => (0 : BitVec 1)
  | .b => (1 : BitVec 1)

def TUTag.tags : Zig.TagTree TUTag :=
  (.node (.node .nil 0 .a .nil) 1 .b .nil)

def TUTag.ofInt? (v : Int) : Option TUTag := Zig.TagTree.find? TUTag.tags v

def TUTag.isNamed (_ : TUTag) : Bool := true

instance : Zig.Packed TUTag 1 where
  toBits := TUTag.toBits
  ofBits b := (TUTag.ofInt? (Zig.val false b)).getD default
  valid b := (TUTag.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc TUTag where
  size := 1
  align := 1
  encode v := (Zig.intEncExt .big false 1).encode v.toBits
  decode bs := do
    let b : BitVec 1 ← (Zig.intEncExt .big false 1).decode bs
    match TUTag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive TU where
  | a (v : BitVec 136)
  | b (v : BitVec 8)
  | undef_a (v : BitVec 136) (written : List String)
  | undef_b (v : BitVec 8) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def TU.tag : TU → TUTag
  | .a _ => .a
  | .undef_a _ _ => .a
  | .b _ => .b
  | .undef_b _ _ => .b

def TU.get_a : TU → Zig.Result (BitVec 136)
  | .a v => pure v
  | .undef_a _ _ => throw .unspecified
  | _ => throw .illegal

def TU.modify_a (g : BitVec 136 → BitVec 136) : TU → TU
  | .a v => .a (g v)
  | .undef_a v w => .undef_a (g v) w
  | _ => .undef_a (g default) []

def TU.setTag_a : TU → TU
  | .a v => .a v
  | .undef_a v w => .undef_a v w
  | _ => .undef_a default []

def TU.set_a (v : BitVec 136) (_ : TU) : TU := .a v

def TU.get_b : TU → Zig.Result (BitVec 8)
  | .b v => pure v
  | .undef_b _ _ => throw .unspecified
  | _ => throw .illegal

def TU.modify_b (g : BitVec 8 → BitVec 8) : TU → TU
  | .b v => .b (g v)
  | .undef_b v w => .undef_b (g v) w
  | _ => .undef_b (g default) []

def TU.setTag_b : TU → TU
  | .b v => .b v
  | .undef_b v w => .undef_b v w
  | _ => .undef_b default []

def TU.set_b (v : BitVec 8) (_ : TU) : TU := .b v

instance : Zig.Enc TU where
  size := 32
  align := 8
  encode v := match v with
    | .a x => Zig.Enc.fields 32 [(24, Zig.Enc.encode v.tag), (0, (letI : Zig.Enc (BitVec 136) := Zig.intEncExt .big false 136 (some 8); Zig.Enc.encode x))]
    | .b x => Zig.Enc.fields 32 [(24, Zig.Enc.encode v.tag), (0, Zig.Enc.encode x)]
    | .undef_a _ _ => Zig.Enc.fields 32 [(24, Zig.Enc.encode v.tag)]
    | .undef_b _ _ => Zig.Enc.fields 32 [(24, Zig.Enc.encode v.tag)]
  decode bs := do
    let t : TUTag ← Zig.Enc.decodeAt bs 24
    match t with
    | .a => pure (.a (← (letI : Zig.Enc (BitVec 136) := Zig.intEncExt .big false 136 (some 8); Zig.Enc.decodeAt bs 0)))
    | .b => pure (.b (← Zig.Enc.decodeAt bs 0))

structure SV where
  a : BitVec 8
  v : Zig.Vec (BitVec 32) 4
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc SV where
  size := 24
  align := 8
  encode v := Zig.Enc.fields 24 [(16, Zig.Enc.encode v.a), (0, (letI : Zig.Enc (Zig.Vec (BitVec 32) 4) := Zig.Vec.packedEncOf .big 4 32 id id (some 8); Zig.Enc.encode v.v))]
  decode bs := do pure { a := ← Zig.Enc.decodeAt bs 16, v := ← (letI : Zig.Enc (Zig.Vec (BitVec 32) 4) := Zig.Vec.packedEncOf .big 4 32 id id (some 8); Zig.Enc.decodeAt bs 0) }

structure SU where
  a : BitVec 8
  b : BitVec 128
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc SU where
  size := 24
  align := 8
  encode v := Zig.Enc.fields 24 [(16, Zig.Enc.encode v.a), (0, (letI : Zig.Enc (BitVec 128) := Zig.intEncOf .big 128 (some 8); Zig.Enc.encode v.b))]
  decode bs := do pure { a := ← Zig.Enc.decodeAt bs 16, b := ← (letI : Zig.Enc (BitVec 128) := Zig.intEncOf .big 128 (some 8); Zig.Enc.decodeAt bs 0) }

structure SF where
  a : BitVec 8
  f : Zig.F128
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc SF where
  size := 24
  align := 8
  encode v := Zig.Enc.fields 24 [(0, Zig.Enc.encode v.a), (8, (letI : Zig.Enc (Zig.F128) := Zig.floatEncOf .big .f128 (some 8); Zig.Enc.encode v.f))]
  decode bs := do pure { a := ← Zig.Enc.decodeAt bs 0, f := ← (letI : Zig.Enc (Zig.F128) := Zig.floatEncOf .big .f128 (some 8); Zig.Enc.decodeAt bs 8) }

structure PS where
  lo : BitVec 64
  hi : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed PS 128 where
  toBits v := ((Zig.Packed.toBits v.lo).setWidth 128 <<< 0) ||| ((Zig.Packed.toBits v.hi).setWidth 128 <<< 64)
  ofBits b := { lo := Zig.Packed.get b 0, hi := Zig.Packed.get b 64 }

instance : Zig.Enc PS where
  size := 16
  align := 8
  encode v := (Zig.intEncOf .big 128 (some 8)).encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 128 ← (Zig.intEncOf .big 128 (some 8)).decode bs
    Zig.Packed.ofBits? b

structure En where
  bits : BitVec 128
  deriving Repr, Inhabited, DecidableEq

def En.a : En := ⟨(1 : BitVec 128)⟩
def En.b : En := ⟨(1267650600228229401496703205376 : BitVec 128)⟩

def En.toBits (e : En) : BitVec 128 := e.bits

def En.ofInt? (v : Int) : Option En :=
  if 0 ≤ v ∧ v ≤ 340282366920938463463374607431768211455 then Option.some ⟨BitVec.ofInt 128 v⟩ else Option.none

def En.tags : Zig.TagTree En :=
  (.node (.node .nil 1 .a .nil) 1267650600228229401496703205376 .b .nil)

def En.isNamed (e : En) : Bool :=
  (Zig.TagTree.find? En.tags (Zig.val false e.bits)).isSome

instance : Zig.Packed En 128 where
  toBits := En.toBits
  ofBits b := ⟨b⟩

instance : Zig.Enc En where
  size := 16
  align := 8
  encode v := (Zig.intEncOf .big 128 (some 8)).encode v.toBits
  decode bs := do
    let b : BitVec 128 ← (Zig.intEncOf .big 128 (some 8)).decode bs
    pure ⟨b⟩

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure arrayAtLocals where
  deriving Inhabited

inductive arrayAtExit where
  | ret (v : BitVec 136)

def arrayAt (p0 : Zig.Ptr) : Zig.MemM (BitVec 136) := do
  let e ← ((do
    let i1 ← Zig.callM ((letI : Zig.Enc (BitVec 136) := Zig.intEncExt .big false 136 (some 8); Zig.load (BitVec 136) 8 (p0.elem 24 (1 : BitVec 64))))
    pure (.ret i1)) : Zig.MM arrayAtLocals arrayAtExit).run' (default : arrayAtLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] arrayAt

structure arrayItemLocals where
  a : Zig.Ptr
  deriving Inhabited

inductive arrayItemExit where
  | ret (v : BitVec 136)

def arrayItem (p0 : BitVec 136) : Zig.MemM (BitVec 136) := do
  let s1 ← Zig.allocStack 72 8
  let e ← ((do
    let i1 ← pure (← get).a
    let i2 ← pure (#v[(1 : BitVec 136), p0, (3 : BitVec 136)] : Vector (BitVec 136) 3)
    (letI : Zig.Enc (Vector (BitVec 136) 3) := Zig.Enc.vectorWith 3 (Zig.intEncExt .big false 136 (some 8)); Zig.store (α := Vector (BitVec 136) 3) 8 i1 i2)
    let i4 ← pure (i1)
    let i5 ← Zig.callM (arrayAt i4)
    pure (.ret i5)) : Zig.MM arrayItemLocals arrayItemExit).run' { (default : arrayItemLocals) with a := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] arrayItem

structure enumAtLocals where
  deriving Inhabited

inductive enumAtExit where
  | ret (v : BitVec 128)

def enumAt (p0 : Zig.Ptr) : Zig.MemM (BitVec 128) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.load (En) 8 (p0.elem 16 (1 : BitVec 64)))
    let i2 ← pure (En.toBits i1)
    pure (.ret i2)) : Zig.MM enumAtLocals enumAtExit).run' (default : enumAtLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] enumAt

structure enumTagLocals where
  a : Zig.Ptr
  deriving Inhabited

inductive enumTagExit where
  | ret (v : BitVec 128)

def enumTag (p0 : BitVec 128) : Zig.MemM (BitVec 128) := do
  let s1 ← Zig.allocStack 32 8
  let e ← ((do
    let i1 ← pure (← get).a
    let i2 ← Zig.enumOf (En.ofInt? (Zig.val false p0))
    let i3 ← pure (#v[En.a, i2] : Vector (En) 2)
    Zig.store (α := Vector (En) 2) 8 i1 i3
    let i5 ← pure (i1)
    let i6 ← Zig.callM (enumAt i5)
    pure (.ret i6)) : Zig.MM enumTagLocals enumTagExit).run' { (default : enumTagLocals) with a := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] enumTag

structure errorUnionAtLocals where
  deriving Inhabited

inductive errorUnionAtExit where
  | ret (v : BitVec 128)
  | br1 (v : BitVec 128)

def errorUnionAt (p0 : Zig.Ptr) : Zig.MemM (BitVec 128) := do
  let e ← ((do
    match ← ((do
      let i2 ← Zig.callM ((letI : Zig.Enc (Except Zig.ErrName (BitVec 128)) := Zig.errorUnionEnc (⟨#["Bad"], by decide, by decide⟩ : Zig.ErrorDomain) (Zig.intEncOf .big 128 (some 8)); Zig.load (Except Zig.ErrName (BitVec 128)) 8 (p0.elem 24 (1 : BitVec 64))))
      let i3 ← pure (Zig.isNonErr i2)
      if i3 then (do
        let i5 ← Zig.callR (Zig.unwrapPayload i2)
        pure (.br1 i5))
      else (do
        let _i7 ← Zig.callR (Zig.unwrapErr i2)
        pure (.br1 (9 : BitVec 128)))) : Zig.MM errorUnionAtLocals errorUnionAtExit) with
    | .br1 v1 => (do
      pure (.ret v1))
    | e => pure e) : Zig.MM errorUnionAtLocals errorUnionAtExit).run' (default : errorUnionAtLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] errorUnionAt

structure errorUnionLocals where
  a : Zig.Ptr
  deriving Inhabited

inductive errorUnionExit where
  | ret (v : BitVec 128)
  | br3 (v : Except Zig.ErrName (BitVec 128))

def errorUnion (p0 : BitVec 128) (p1 : Bool) : Zig.MemM (BitVec 128) := do
  let s2 ← Zig.allocStack 48 8
  let e ← ((do
    let i2 ← pure (← get).a
    match ← ((do
      if p1 then (do
        let i5 ← pure ((.ok p0) : Except Zig.ErrName (BitVec 128))
        pure (.br3 i5))
      else (do
        pure (.br3 (.error "Bad" : Except Zig.ErrName (BitVec 128))))) : Zig.MM errorUnionLocals errorUnionExit) with
    | .br3 v3 => (do
      let i8 ← pure (#v[(.ok (5 : BitVec 128) : Except Zig.ErrName (BitVec 128)), v3] : Vector (Except Zig.ErrName (BitVec 128)) 2)
      (letI : Zig.Enc (Vector (Except Zig.ErrName (BitVec 128)) 2) := Zig.Enc.vectorWith 2 (Zig.errorUnionEnc (⟨#["Bad"], by decide, by decide⟩ : Zig.ErrorDomain) (Zig.intEncOf .big 128 (some 8))); Zig.store (α := Vector (Except Zig.ErrName (BitVec 128)) 2) 8 i2 i8)
      let i10 ← pure (i2)
      let i11 ← Zig.callM (errorUnionAt i10)
      pure (.ret i11))
    | e => pure e) : Zig.MM errorUnionLocals errorUnionExit).run' { (default : errorUnionLocals) with a := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] errorUnion

structure externByte8Locals where
  s : Zig.Ptr
  deriving Inhabited

inductive externByte8Exit where
  | ret (v : BitVec 8)

def externByte8 (p0 : Zig.F128) : Zig.MemM (BitVec 8) := do
  let s1 ← Zig.allocStack 24 8
  let e ← ((do
    let i1 ← pure (← get).s
    Zig.storeUndef (SF) 8 i1
    let i3 ← pure (i1)
    Zig.callM (Zig.memset (α := BitVec 8) 1 i3 (24 : BitVec 64) (some (0 : BitVec 8)))
    let i5 ← Zig.callM (Zig.ptrProject i1 (·.add 8))
    (letI : Zig.Enc (Zig.F128) := Zig.floatEncOf .big .f128 (some 8); Zig.store (α := Zig.F128) 8 i5 p0)
    let i7 ← Zig.callM (Zig.load (BitVec 8) 1 (i3.elem 1 (8 : BitVec 64)))
    pure (.ret i7)) : Zig.MM externByte8Locals externByte8Exit).run' { (default : externByte8Locals) with s := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] externByte8

structure f128BytesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive f128BytesExit where
  | ret (v : Vector (BitVec 8) 16)

def f128Bytes (p0 : Zig.F128) : Zig.MemM (Vector (BitVec 8) 16) := do
  let s1 ← Zig.allocStack 16 8
  let e ← ((do
    let i1 ← pure (← get).v
    (letI : Zig.Enc (Zig.F128) := Zig.floatEncOf .big .f128 (some 8); Zig.store (α := Zig.F128) 8 i1 p0)
    let i3 ← pure (i1)
    let i4 ← Zig.load (Vector (BitVec 8) 16) 1 i3
    pure (.ret i4)) : Zig.MM f128BytesLocals f128BytesExit).run' { (default : f128BytesLocals) with v := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] f128Bytes

structure i128FromBytesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive i128FromBytesExit where
  | ret (v : BitVec 128)

def i128FromBytes (p0 : Vector (BitVec 8) 16) : Zig.MemM (BitVec 128) := do
  let s1 ← Zig.allocStack 16 8
  let e ← ((do
    let i1 ← pure (← get).v
    (letI : Zig.Enc (BitVec 128) := Zig.intEncOf .big 128 (some 8); Zig.store (α := BitVec 128) 8 i1 (0 : BitVec 128))
    let i3 ← pure (i1)
    Zig.store (α := Vector (BitVec 8) 16) 1 i3 p0
    let i5 ← (letI : Zig.Enc (BitVec 128) := Zig.intEncOf .big 128 (some 8); Zig.load (BitVec 128) 8 i1)
    pure (.ret i5)) : Zig.MM i128FromBytesLocals i128FromBytesExit).run' { (default : i128FromBytesLocals) with v := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] i128FromBytes

structure longDoubleLocals where
  v : Zig.F128
  deriving Inhabited

inductive longDoubleExit where
  | ret (v : Zig.F128)

def longDouble (p0 : Zig.F128) : Zig.Result (Zig.F128) := do
  let e ← ((do
    modify (fun s => { s with v := p0 })
    let i4 ← pure ((← get).v)
    pure (.ret i4)) : Zig.M longDoubleLocals longDoubleExit).run' (default : longDoubleLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] longDouble

structure optionalAtLocals where
  deriving Inhabited

inductive optionalAtExit where
  | ret (v : BitVec 128)
  | br1 (v : BitVec 128)

def optionalAt (p0 : Zig.Ptr) : Zig.MemM (BitVec 128) := do
  let e ← ((do
    match ← ((do
      let i2 ← Zig.callM ((letI : Zig.Enc (Option (BitVec 128)) := Zig.Enc.optionWith (Zig.intEncOf .big 128 (some 8)); Zig.load (Option (BitVec 128)) 8 (p0.elem 24 (1 : BitVec 64))))
      let i3 ← pure ((i2).isSome)
      if i3 then (do
        let i5 ← Zig.optPayload i2
        pure (.br1 i5))
      else (do
        pure (.br1 (7 : BitVec 128)))) : Zig.MM optionalAtLocals optionalAtExit) with
    | .br1 v1 => (do
      pure (.ret v1))
    | e => pure e) : Zig.MM optionalAtLocals optionalAtExit).run' (default : optionalAtLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] optionalAt

structure optionalLocals where
  a : Zig.Ptr
  deriving Inhabited

inductive optionalExit where
  | ret (v : BitVec 128)
  | br3 (v : Option (BitVec 128))

def optional (p0 : BitVec 128) (p1 : Bool) : Zig.MemM (BitVec 128) := do
  let s2 ← Zig.allocStack 48 8
  let e ← ((do
    let i2 ← pure (← get).a
    match ← ((do
      if p1 then (do
        let i5 ← pure (some p0)
        pure (.br3 i5))
      else (do
        pure (.br3 none))) : Zig.MM optionalLocals optionalExit) with
    | .br3 v3 => (do
      let i8 ← pure (#v[(some (5 : BitVec 128)), v3] : Vector (Option (BitVec 128)) 2)
      (letI : Zig.Enc (Vector (Option (BitVec 128)) 2) := Zig.Enc.vectorWith 2 (Zig.Enc.optionWith (Zig.intEncOf .big 128 (some 8))); Zig.store (α := Vector (Option (BitVec 128)) 2) 8 i2 i8)
      let i10 ← pure (i2)
      let i11 ← Zig.callM (optionalAt i10)
      pure (.ret i11))
    | e => pure e) : Zig.MM optionalLocals optionalExit).run' { (default : optionalLocals) with a := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] optional

structure packedAtLocals where
  deriving Inhabited

inductive packedAtExit where
  | ret (v : BitVec 64)

def packedAt (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrProject p0 (·.elem 16 (1 : BitVec 64)))
    let i2 ← pure i1
    let i3 ← Zig.loadBitsOf .big (BitVec 64) 16 8 64 i2
    pure (.ret i3)) : Zig.MM packedAtLocals packedAtExit).run' (default : packedAtLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] packedAt

structure packedHiLocals where
  a : Zig.Ptr
  deriving Inhabited

inductive packedHiExit where
  | ret (v : BitVec 64)

def packedHi (p0 : BitVec 128) : Zig.MemM (BitVec 64) := do
  let s1 ← Zig.allocStack 32 8
  let e ← ((do
    let i1 ← pure (← get).a
    let i2 ← Zig.Packed.ofBits? (α := PS) p0
    let i3 ← pure (#v[(Zig.Packed.ofBits (1 : BitVec 128) : PS), i2] : Vector (PS) 2)
    Zig.store (α := Vector (PS) 2) 8 i1 i3
    let i5 ← pure (i1)
    let i6 ← Zig.callM (packedAt i5)
    pure (.ret i6)) : Zig.MM packedHiLocals packedHiExit).run' { (default : packedHiLocals) with a := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] packedHi

structure structAtLocals where
  deriving Inhabited

inductive structAtExit where
  | ret (v : BitVec 128)

def structAt (p0 : Zig.Ptr) : Zig.MemM (BitVec 128) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrProject p0 (·.elem 24 (1 : BitVec 64)))
    let i2 ← pure i1
    let i3 ← (letI : Zig.Enc (BitVec 128) := Zig.intEncOf .big 128 (some 8); Zig.load (BitVec 128) 8 i2)
    let i4 ← Zig.callM (Zig.ptrProject p0 (·.elem 24 (1 : BitVec 64)))
    let i5 ← Zig.callM (Zig.ptrProject i4 (·.add 16))
    let i6 ← Zig.load (BitVec 8) 1 i5
    let i7 ← Zig.intCast false false 128 i6 (safe := false)
    let i8 ← pure (Zig.addWrap i3 i7)
    pure (.ret i8)) : Zig.MM structAtLocals structAtExit).run' (default : structAtLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] structAt

structure structFieldLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive structFieldExit where
  | ret (v : BitVec 128)

def structField (p0 : BitVec 8) (p1 : BitVec 128) : Zig.MemM (BitVec 128) := do
  let s2 ← Zig.allocStack 48 8
  let e ← ((do
    let i2 ← pure (← get).s
    let i3 ← pure { a := p0, b := p1 : SU }
    let i4 ← pure (#v[({ a := (1 : BitVec 8), b := (2 : BitVec 128) } : SU), i3] : Vector (SU) 2)
    Zig.store (α := Vector (SU) 2) 8 i2 i4
    let i6 ← pure (i2)
    let i7 ← Zig.callM (structAt i6)
    pure (.ret i7)) : Zig.MM structFieldLocals structFieldExit).run' { (default : structFieldLocals) with s := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] structField

structure taggedUnionAtLocals where
  deriving Inhabited

inductive taggedUnionAtExit where
  | ret (v : BitVec 136)
  | br3 (v : BitVec 136)

def taggedUnionAt (p0 : Zig.Ptr) : Zig.MemM (BitVec 136) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.load (TU) 8 (p0.elem 32 (1 : BitVec 64)))
    let i2 ← pure (TU.tag i1)
    match ← ((do
      match i2 with
      | .a => (do
        let i7 ← Zig.callR (TU.get_a i1)
        pure (.br3 i7))
      | .b => (do
        let i9 ← Zig.callR (TU.get_b i1)
        let i10 ← Zig.intCast false false 136 i9 (safe := false)
        pure (.br3 i10))) : Zig.MM taggedUnionAtLocals taggedUnionAtExit) with
    | .br3 v3 => (do
      pure (.ret v3))
    | e => pure e) : Zig.MM taggedUnionAtLocals taggedUnionAtExit).run' (default : taggedUnionAtLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] taggedUnionAt

structure taggedUnionLocals where
  a : Zig.Ptr
  deriving Inhabited

inductive taggedUnionExit where
  | ret (v : BitVec 136)

def taggedUnion (p0 : BitVec 136) : Zig.MemM (BitVec 136) := do
  let s1 ← Zig.allocStack 64 8
  let e ← ((do
    let i1 ← pure (← get).a
    let i2 ← pure (TU.a p0)
    let i3 ← pure (#v[(TU.b (1 : BitVec 8)), i2] : Vector (TU) 2)
    Zig.store (α := Vector (TU) 2) 8 i1 i3
    let i5 ← pure (i1)
    let i6 ← Zig.callM (taggedUnionAt i5)
    pure (.ret i6)) : Zig.MM taggedUnionLocals taggedUnionExit).run' { (default : taggedUnionLocals) with a := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] taggedUnion

structure u128BytesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u128BytesExit where
  | ret (v : Vector (BitVec 8) 16)

def u128Bytes (p0 : BitVec 128) : Zig.MemM (Vector (BitVec 8) 16) := do
  let s1 ← Zig.allocStack 16 8
  let e ← ((do
    let i1 ← pure (← get).v
    (letI : Zig.Enc (BitVec 128) := Zig.intEncOf .big 128 (some 8); Zig.store (α := BitVec 128) 8 i1 p0)
    let i3 ← pure (i1)
    let i4 ← Zig.load (Vector (BitVec 8) 16) 1 i3
    pure (.ret i4)) : Zig.MM u128BytesLocals u128BytesExit).run' { (default : u128BytesLocals) with v := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] u128Bytes

structure u136BytesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u136BytesExit where
  | ret (v : Vector (BitVec 8) 17)

def u136Bytes (p0 : BitVec 136) : Zig.MemM (Vector (BitVec 8) 17) := do
  let s1 ← Zig.allocStack 24 8
  let e ← ((do
    let i1 ← pure (← get).v
    (letI : Zig.Enc (BitVec 136) := Zig.intEncExt .big false 136 (some 8); Zig.store (α := BitVec 136) 8 i1 p0)
    let i3 ← pure (i1)
    let i4 ← pure (i3)
    let i5 ← Zig.callM (Zig.ptrProject i4 (·.elem 1 (7 : BitVec 64)))
    let i6 ← pure (i5)
    let i7 ← Zig.load (Vector (BitVec 8) 17) 1 i6
    pure (.ret i7)) : Zig.MM u136BytesLocals u136BytesExit).run' { (default : u136BytesLocals) with v := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] u136Bytes

structure u192LanesLocals where
  a : Vector (BitVec 192) 2
  local7 : Zig.Ptr
  local11 : Zig.Ptr
  deriving Inhabited

inductive u192LanesExit where
  | ret (v : BitVec 192)

def u192Lanes (p0 : BitVec 192) (p1 : BitVec 192) : Zig.MemM (BitVec 192) := do
  let s7 ← Zig.allocStack 64 8
  let s11 ← Zig.allocStack 48 8
  let e ← ((do
    let i3 ← pure (#v[p0, p1] : Vector (BitVec 192) 2)
    modify (fun s => { s with a := i3 })
    let i5 ← pure ((← get).a)
    let i6 ← (((pure (Zig.BitCast.ofLanes (i5)) : Zig.Result (BitVec 384)) >>= fun bits => pure ⟨Zig.BitCast.toLanes (n := 2) (w := 192) (bits)⟩) : Zig.Result (Zig.Vec (BitVec 192) 2))
    let i7 ← pure (← get).local7
    (letI : Zig.Enc (Zig.Vec (BitVec 192) 2) := Zig.Vec.packedEncOf .big 2 192 id id (some 8); Zig.store (α := Zig.Vec (BitVec 192) 2) 8 i7 i6)
    let i9 ← pure (i7)
    let i10 ← (((pure (Zig.BitCast.ofLanes (i6).lanes) : Zig.Result (BitVec 384)) >>= fun bits => pure (Zig.BitCast.toLanes (n := 2) (w := 192) (bits))) : Zig.Result (Vector (BitVec 192) 2))
    let i11 ← pure (← get).local11
    (letI : Zig.Enc (Vector (BitVec 192) 2) := Zig.Enc.vectorWith 2 (Zig.intEncOf .big 192 (some 8)); Zig.store (α := Vector (BitVec 192) 2) 8 i11 i10)
    let i13 ← pure (i11)
    let i14 ← pure i9
    let i15 ← Zig.loadLaneOf .big (BitVec 192) 48 8 0 i14
    let i16 ← Zig.callM ((letI : Zig.Enc (BitVec 192) := Zig.intEncOf .big 192 (some 8); Zig.load (BitVec 192) 8 (i13.elem 24 (0 : BitVec 64))))
    let i17 ← pure (Zig.subWrap i15 i16)
    pure (.ret i17)) : Zig.MM u192LanesLocals u192LanesExit).run' { (default : u192LanesLocals) with local7 := s7, local11 := s11 }
  Zig.free s11
  Zig.free s7
  match e with
  | .ret v => pure v

attribute [zig_run] u192Lanes

structure vectorAtLocals where
  deriving Inhabited

inductive vectorAtExit where
  | ret (v : BitVec 32)

def vectorAt (p0 : Zig.Ptr) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrProject p0 (·.elem 16 (1 : BitVec 64)))
    let i2 ← pure i1
    let i3 ← Zig.loadLaneOf .big (BitVec 32) 16 4 32 i2
    pure (.ret i3)) : Zig.MM vectorAtLocals vectorAtExit).run' (default : vectorAtLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] vectorAt

structure vectorFieldAtLocals where
  deriving Inhabited

inductive vectorFieldAtExit where
  | ret (v : BitVec 32)

def vectorFieldAt (p0 : Zig.Ptr) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrProject p0 (·.elem 24 (1 : BitVec 64)))
    let i2 ← pure i1
    let i3 ← pure i2
    let i4 ← Zig.loadLaneOf .big (BitVec 32) 16 4 0 i3
    let i5 ← Zig.callM (Zig.ptrProject p0 (·.elem 24 (1 : BitVec 64)))
    let i6 ← Zig.callM (Zig.ptrProject i5 (·.add 16))
    let i7 ← Zig.load (BitVec 8) 1 i6
    let i8 ← Zig.intCast false false 32 i7 (safe := false)
    let i9 ← pure (Zig.addWrap i4 i8)
    pure (.ret i9)) : Zig.MM vectorFieldAtLocals vectorFieldAtExit).run' (default : vectorFieldAtLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] vectorFieldAt

structure vectorFieldLocals where
  s : Zig.Ptr
  deriving Inhabited

inductive vectorFieldExit where
  | ret (v : BitVec 32)

def vectorField (p0 : BitVec 8) (p1 : Zig.Vec (BitVec 32) 4) : Zig.MemM (BitVec 32) := do
  let s2 ← Zig.allocStack 48 8
  let e ← ((do
    let i2 ← pure (← get).s
    let i3 ← pure { a := p0, v := p1 : SV }
    let i4 ← pure (#v[({ a := (0 : BitVec 8), v := ((⟨#v[(0 : BitVec 32), (0 : BitVec 32), (0 : BitVec 32), (0 : BitVec 32)]⟩) : Zig.Vec (BitVec 32) 4) } : SV), i3] : Vector (SV) 2)
    Zig.store (α := Vector (SV) 2) 8 i2 i4
    let i6 ← pure (i2)
    let i7 ← Zig.callM (vectorFieldAt i6)
    pure (.ret i7)) : Zig.MM vectorFieldLocals vectorFieldExit).run' { (default : vectorFieldLocals) with s := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] vectorField

structure vectorLaneLocals where
  a : Zig.Ptr
  deriving Inhabited

inductive vectorLaneExit where
  | ret (v : BitVec 32)

def vectorLane (p0 : Zig.Vec (BitVec 32) 4) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 32 8
  let e ← ((do
    let i1 ← pure (← get).a
    let i2 ← pure (#v[((⟨#v[(0 : BitVec 32), (0 : BitVec 32), (0 : BitVec 32), (0 : BitVec 32)]⟩) : Zig.Vec (BitVec 32) 4), p0] : Vector (Zig.Vec (BitVec 32) 4) 2)
    (letI : Zig.Enc (Vector (Zig.Vec (BitVec 32) 4) 2) := Zig.Enc.vectorWith 2 (Zig.Vec.packedEncOf .big 4 32 id id (some 8)); Zig.store (α := Vector (Zig.Vec (BitVec 32) 4) 2) 8 i1 i2)
    let i4 ← pure (i1)
    let i5 ← Zig.callM (vectorAt i4)
    pure (.ret i5)) : Zig.MM vectorLaneLocals vectorLaneExit).run' { (default : vectorLaneLocals) with a := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] vectorLane

structure wideVectorAtLocals where
  deriving Inhabited

inductive wideVectorAtExit where
  | ret (v : BitVec 64)

def wideVectorAt (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrProject p0 (·.elem 32 (1 : BitVec 64)))
    let i2 ← pure i1
    let i3 ← Zig.loadLaneOf .big (BitVec 64) 24 8 64 i2
    pure (.ret i3)) : Zig.MM wideVectorAtLocals wideVectorAtExit).run' (default : wideVectorAtLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] wideVectorAt

structure wideVectorLaneLocals where
  a : Zig.Ptr
  deriving Inhabited

inductive wideVectorLaneExit where
  | ret (v : BitVec 64)

def wideVectorLane (p0 : Zig.Vec (BitVec 64) 3) : Zig.MemM (BitVec 64) := do
  let s1 ← Zig.allocStack 64 8
  let e ← ((do
    let i1 ← pure (← get).a
    let i2 ← pure (#v[((⟨#v[(0 : BitVec 64), (0 : BitVec 64), (0 : BitVec 64)]⟩) : Zig.Vec (BitVec 64) 3), p0] : Vector (Zig.Vec (BitVec 64) 3) 2)
    (letI : Zig.Enc (Vector (Zig.Vec (BitVec 64) 3) 2) := Zig.Enc.vectorWith 2 (Zig.Vec.packedEncOf .big 3 64 id id (some 8)); Zig.store (α := Vector (Zig.Vec (BitVec 64) 3) 2) 8 i1 i2)
    let i4 ← pure (i1)
    let i5 ← Zig.callM (wideVectorAt i4)
    pure (.ret i5)) : Zig.MM wideVectorLaneLocals wideVectorLaneExit).run' { (default : wideVectorLaneLocals) with a := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] wideVectorLane

end BigEndian.WideAlign.V0_17_1.S390x