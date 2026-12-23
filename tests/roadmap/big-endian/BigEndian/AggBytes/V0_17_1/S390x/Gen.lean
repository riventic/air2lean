-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"arch11","endian":"big","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["dfp_packed_conversion","dfp_zoned_conversion","distinct_ops","enhanced_dat_2","execution_hint","fast_serialization","fp_extension","high_word","interlocked_access1","load_and_trap","load_and_zero_rightmost_byte","load_store_on_cond","load_store_on_cond_2","message_security_assist_extension3","message_security_assist_extension4","message_security_assist_extension5","miscellaneous_extensions","population_count","processor_assist","reset_reference_bits_multiple","transactional_execution","vector"],"float_mode":"per-instruction","name":"abi64-be-v1","pointer_bits":64,"schema":12,"target_triple":"s390x-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace BigEndian.AggBytes.V0_17_1.S390x

open scoped Zig.BigEndian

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
  encode v := (Zig.intEncExt .big false 1).encode v.toBits
  decode bs := do
    let b : BitVec 1 ← (Zig.intEncExt .big false 1).decode bs
    match UTag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive U where
  | a (v : BitVec 32)
  | b (v : BitVec 16)
  | undef_a (v : BitVec 32) (written : List String)
  | undef_b (v : BitVec 16) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def U.tag : U → UTag
  | .a _ => .a
  | .undef_a _ _ => .a
  | .b _ => .b
  | .undef_b _ _ => .b

def U.get_a : U → Zig.Result (BitVec 32)
  | .a v => pure v
  | .undef_a _ _ => throw .unspecified
  | _ => throw .illegal

def U.modify_a (g : BitVec 32 → BitVec 32) : U → U
  | .a v => .a (g v)
  | .undef_a v w => .undef_a (g v) w
  | _ => .undef_a (g default) []

def U.setTag_a : U → U
  | .a v => .a v
  | .undef_a v w => .undef_a v w
  | _ => .undef_a default []

def U.set_a (v : BitVec 32) (_ : U) : U := .a v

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
@[instance_reducible] def U.encArms (d₀ : Zig.Enc (BitVec 32)) (d₁ : Zig.Enc (BitVec 16)) : Zig.Enc.Arms U UTag where
  parts v := match v with
    | .a x₀ => [(0, d₀.encode x₀)]
    | .b x₀ => [(0, d₁.encode x₀)]
    | .undef_a _ _ => []
    | .undef_b _ _ => []
  decode t bs := match t with
    | .a => do pure (.a (← @Zig.Enc.decodeAt _ d₀ bs 0))
    | .b => do pure (.b (← @Zig.Enc.decodeAt _ d₁ bs 0))

instance : Zig.Enc U :=
  Zig.Enc.tagged 8 4 4 (inferInstance : Zig.Enc UTag) U.tag (U.encArms (inferInstance : Zig.Enc (BitVec 32)) (inferInstance : Zig.Enc (BitVec 16)))

structure A where
  a : BitVec 8
  b : BitVec 32
  c : BitVec 16
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc A :=
  Zig.Enc.record 8 4 (fun (v : A) => (v.a, v.b, v.c)) (fun t => ({ a := t.1, b := t.2.1, c := t.2.2 } : A)) (Zig.Enc.Parts.cons 6 (inferInstance : Zig.Enc (BitVec 8)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (BitVec 16)))))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure optional64ByteLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive optional64ByteExit where
  | ret (v : BitVec 8)
  | br7

def optional64Byte (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s2 ← Zig.allocStack 16 8
  let e ← ((do
    let i2 ← pure (← get).v
    let i3 ← pure (some p0)
    let _i4 ← Zig.store (α := Option (BitVec 64)) 8 i2 i3
    let i5 ← pure (i2)
    let i6 ← pure (Zig.lt false p1 (16 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw (.site optional64ByteLocals 10 .outOfBounds))) : Zig.MM optional64ByteLocals optional64ByteExit) with
    | .br7 => (do
      let i12 ← Zig.callM (Zig.checkIndex (16 : BitVec 64) p1 >>= fun _ => Zig.load (BitVec 8) 1 (i5.elem 1 p1))
      pure (.ret i12))
    | e => pure e) : Zig.MM optional64ByteLocals optional64ByteExit).run' { (default : optional64ByteLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] optional64Byte

structure optionalByteLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive optionalByteExit where
  | ret (v : BitVec 8)
  | br4 (v : Option (BitVec 32))
  | br12

def optionalByte (p0 : BitVec 32) (p1 : Bool) (p2 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s3 ← Zig.allocStack 8 4
  let e ← ((do
    let i3 ← pure (← get).v
    match ← ((do
      if p1 then (do
        let i6 ← pure (some p0)
        pure (.br4 i6))
      else (do
        pure (.br4 none))) : Zig.MM optionalByteLocals optionalByteExit) with
    | .br4 v4 => (do
      let _i9 ← Zig.store (α := Option (BitVec 32)) 4 i3 v4
      let i10 ← pure (i3)
      let i11 ← pure (Zig.lt false p2 (8 : BitVec 64))
      match ← ((do
        if i11 then (do
          pure .br12)
        else (do
          throw (.site optionalByteLocals 15 .outOfBounds))) : Zig.MM optionalByteLocals optionalByteExit) with
      | .br12 => (do
        let i17 ← Zig.callM (Zig.checkIndex (8 : BitVec 64) p2 >>= fun _ => Zig.load (BitVec 8) 1 (i10.elem 1 p2))
        pure (.ret i17))
      | e => pure e)
    | e => pure e) : Zig.MM optionalByteLocals optionalByteExit).run' { (default : optionalByteLocals) with v := s3 }
  Zig.free s3
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] optionalByte

structure optionalFromBytesLocals where
  bytes : Zig.Ptr
  deriving Inhabited

inductive optionalFromBytesExit where
  | ret (v : BitVec 32)
  | br23 (v : BitVec 32)

def optionalFromBytes (p0 : BitVec 8) (p1 : BitVec 8) (p2 : BitVec 8) (p3 : BitVec 8) (p4 : BitVec 8) : Zig.MemM (BitVec 32) := do
  let s5 ← Zig.allocStack 8 4
  let e ← ((do
    let i5 ← pure (← get).bytes
    let i6 ← pure i5
    let _i7 ← Zig.store (α := BitVec 8) 4 i6 p0
    let i8 ← Zig.callM (Zig.ptrProject i5 (·.elem 1 (1 : BitVec 64)))
    let _i9 ← Zig.store (α := BitVec 8) 1 i8 p1
    let i10 ← Zig.callM (Zig.ptrProject i5 (·.elem 1 (2 : BitVec 64)))
    let _i11 ← Zig.store (α := BitVec 8) 2 i10 p2
    let i12 ← Zig.callM (Zig.ptrProject i5 (·.elem 1 (3 : BitVec 64)))
    let _i13 ← Zig.store (α := BitVec 8) 1 i12 p3
    let i14 ← Zig.callM (Zig.ptrProject i5 (·.elem 1 (4 : BitVec 64)))
    let _i15 ← Zig.store (α := BitVec 8) 4 i14 p4
    let i16 ← Zig.callM (Zig.ptrProject i5 (·.elem 1 (5 : BitVec 64)))
    let _i17 ← Zig.store (α := BitVec 8) 1 i16 (0 : BitVec 8)
    let i18 ← Zig.callM (Zig.ptrProject i5 (·.elem 1 (6 : BitVec 64)))
    let _i19 ← Zig.store (α := BitVec 8) 2 i18 (0 : BitVec 8)
    let i20 ← Zig.callM (Zig.ptrProject i5 (·.elem 1 (7 : BitVec 64)))
    let _i21 ← Zig.store (α := BitVec 8) 1 i20 (0 : BitVec 8)
    let i22 ← pure (i5)
    match ← ((do
      let i24 ← Zig.load (Option (BitVec 32)) 4 i22
      let i25 ← pure ((i24).isSome)
      if i25 then (do
        let i27 ← Zig.optPayload i24
        pure (.br23 i27))
      else (do
        pure (.br23 (7 : BitVec 32)))) : Zig.MM optionalFromBytesLocals optionalFromBytesExit) with
    | .br23 v23 => (do
      pure (.ret v23))
    | e => pure e) : Zig.MM optionalFromBytesLocals optionalFromBytesExit).run' { (default : optionalFromBytesLocals) with bytes := s5 }
  Zig.free s5
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] optionalFromBytes

structure optionalStructByteLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive optionalStructByteExit where
  | ret (v : BitVec 8)
  | br14

def optionalStructByte (p0 : BitVec 8) (p1 : BitVec 32) (p2 : BitVec 16) (p3 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s4 ← Zig.allocStack 12 4
  let e ← ((do
    let i4 ← pure (← get).v
    let i5 ← Zig.optSetSome (A) i4
    let i6 ← Zig.callM (Zig.ptrProject i5 (·.add 6))
    let _i7 ← Zig.store (α := BitVec 8) 1 i6 p0
    let i8 ← pure i5
    let _i9 ← Zig.store (α := BitVec 32) 4 i8 p1
    let i10 ← Zig.callM (Zig.ptrProject i5 (·.add 4))
    let _i11 ← Zig.store (α := BitVec 16) 2 i10 p2
    let i12 ← pure (i4)
    let i13 ← pure (Zig.lt false p3 (12 : BitVec 64))
    match ← ((do
      if i13 then (do
        pure .br14)
      else (do
        throw (.site optionalStructByteLocals 17 .outOfBounds))) : Zig.MM optionalStructByteLocals optionalStructByteExit) with
    | .br14 => (do
      let i19 ← Zig.callM (Zig.checkIndex (12 : BitVec 64) p3 >>= fun _ => Zig.load (BitVec 8) 1 (i12.elem 1 p3))
      pure (.ret i19))
    | e => pure e) : Zig.MM optionalStructByteLocals optionalStructByteExit).run' { (default : optionalStructByteLocals) with v := s4 }
  Zig.free s4
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] optionalStructByte

structure optionalStructValueByteLocals where
  w : Zig.Ptr
  deriving Inhabited

inductive optionalStructValueByteExit where
  | ret (v : BitVec 8)
  | br6

def optionalStructValueByte (p0 : Option (A)) (p1 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s2 ← Zig.allocStack 12 4
  let e ← ((do
    let i2 ← pure (← get).w
    let _i3 ← Zig.store (α := Option (A)) 4 i2 p0
    let i4 ← pure (i2)
    let i5 ← pure (Zig.lt false p1 (12 : BitVec 64))
    match ← ((do
      if i5 then (do
        pure .br6)
      else (do
        throw (.site optionalStructValueByteLocals 9 .outOfBounds))) : Zig.MM optionalStructValueByteLocals optionalStructValueByteExit) with
    | .br6 => (do
      let i11 ← Zig.callM (Zig.checkIndex (12 : BitVec 64) p1 >>= fun _ => Zig.load (BitVec 8) 1 (i4.elem 1 p1))
      pure (.ret i11))
    | e => pure e) : Zig.MM optionalStructValueByteLocals optionalStructValueByteExit).run' { (default : optionalStructValueByteLocals) with w := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] optionalStructValueByte

structure structByteLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive structByteExit where
  | ret (v : BitVec 8)
  | br13 (v : BitVec 64)
  | br20

def structByte (p0 : BitVec 8) (p1 : BitVec 32) (p2 : BitVec 16) (p3 : BitVec 8) (p4 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s5 ← Zig.allocStack 8 4
  let e ← ((do
    let i5 ← pure (← get).v
    let i6 ← Zig.callM (Zig.ptrProject i5 (·.add 6))
    let _i7 ← Zig.store (α := BitVec 8) 1 i6 p0
    let i8 ← pure i5
    let _i9 ← Zig.store (α := BitVec 32) 4 i8 p1
    let i10 ← Zig.callM (Zig.ptrProject i5 (·.add 4))
    let _i11 ← Zig.store (α := BitVec 16) 2 i10 p2
    let i12 ← pure (i5)
    match ← ((do
      if p3 == (1 : BitVec 8) then (do
        pure (.br13 (0 : BitVec 64)))
      else (do
        if p3 == (2 : BitVec 8) then (do
          pure (.br13 (4 : BitVec 64)))
        else (do
          pure (.br13 (6 : BitVec 64))))) : Zig.MM structByteLocals structByteExit) with
    | .br13 v13 => (do
      let i18 ← Zig.add false v13 p4
      let i19 ← pure (Zig.lt false i18 (8 : BitVec 64))
      match ← ((do
        if i19 then (do
          pure .br20)
        else (do
          throw (.site structByteLocals 23 .outOfBounds))) : Zig.MM structByteLocals structByteExit) with
      | .br20 => (do
        let i25 ← Zig.callM (Zig.checkIndex (8 : BitVec 64) i18 >>= fun _ => Zig.load (BitVec 8) 1 (i12.elem 1 i18))
        pure (.ret i25))
      | e => pure e)
    | e => pure e) : Zig.MM structByteLocals structByteExit).run' { (default : structByteLocals) with v := s5 }
  Zig.free s5
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] structByte

structure structFromBytesLocals where
  bytes : Zig.Ptr
  deriving Inhabited

inductive structFromBytesExit where
  | ret (v : BitVec 32)
  | br6 (v : BitVec 32)

def structFromBytes (p0 : Vector (BitVec 8) 8) (p1 : BitVec 8) : Zig.MemM (BitVec 32) := do
  let s2 ← Zig.allocStack 8 4
  let e ← ((do
    let i2 ← pure (← get).bytes
    let _i3 ← Zig.store (α := Vector (BitVec 8) 8) 4 i2 p0
    let i4 ← pure (i2)
    let i5 ← Zig.load (A) 4 i4
    match ← ((do
      if p1 == (1 : BitVec 8) then (do
        let i11 ← pure ((i5).b)
        pure (.br6 i11))
      else (do
        if p1 == (2 : BitVec 8) then (do
          let i13 ← pure ((i5).c)
          let i14 ← Zig.intCast false false 32 i13 (safe := false)
          pure (.br6 i14))
        else (do
          let i8 ← pure ((i5).a)
          let i9 ← Zig.intCast false false 32 i8 (safe := false)
          pure (.br6 i9)))) : Zig.MM structFromBytesLocals structFromBytesExit) with
    | .br6 v6 => (do
      pure (.ret v6))
    | e => pure e) : Zig.MM structFromBytesLocals structFromBytesExit).run' { (default : structFromBytesLocals) with bytes := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] structFromBytes

structure structValueByteLocals where
  w : Zig.Ptr
  deriving Inhabited

inductive structValueByteExit where
  | ret (v : BitVec 8)
  | br6

def structValueByte (p0 : A) (p1 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s2 ← Zig.allocStack 8 4
  let e ← ((do
    let i2 ← pure (← get).w
    let _i3 ← Zig.store (α := A) 4 i2 p0
    let i4 ← pure (i2)
    let i5 ← pure (Zig.lt false p1 (8 : BitVec 64))
    match ← ((do
      if i5 then (do
        pure .br6)
      else (do
        throw (.site structValueByteLocals 9 .outOfBounds))) : Zig.MM structValueByteLocals structValueByteExit) with
    | .br6 => (do
      let i11 ← Zig.callM (Zig.checkIndex (8 : BitVec 64) p1 >>= fun _ => Zig.load (BitVec 8) 1 (i4.elem 1 p1))
      pure (.ret i11))
    | e => pure e) : Zig.MM structValueByteLocals structValueByteExit).run' { (default : structValueByteLocals) with w := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] structValueByte

structure unionByteLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive unionByteExit where
  | ret (v : BitVec 8)
  | br4
  | br17

def unionByte (p0 : BitVec 32) (p1 : Bool) (p2 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s3 ← Zig.allocStack 8 4
  let e ← ((do
    let i3 ← pure (← get).v
    match ← ((do
      if p1 then (do
        let _i6 ← Zig.store (α := UTag) 1 (i3.add 4) UTag.a
        let i7 ← pure i3
        let _i8 ← Zig.store (α := BitVec 32) 4 i7 p0
        pure .br4)
      else (do
        let _i10 ← Zig.store (α := UTag) 1 (i3.add 4) UTag.b
        let i11 ← pure i3
        let i12 ← pure (Zig.trunc 16 p0)
        let _i13 ← Zig.store (α := BitVec 16) 2 i11 i12
        pure .br4)) : Zig.MM unionByteLocals unionByteExit) with
    | .br4 => (do
      let i15 ← pure (i3)
      let i16 ← pure (Zig.lt false p2 (8 : BitVec 64))
      match ← ((do
        if i16 then (do
          pure .br17)
        else (do
          throw (.site unionByteLocals 20 .outOfBounds))) : Zig.MM unionByteLocals unionByteExit) with
      | .br17 => (do
        let i22 ← Zig.callM (Zig.checkIndex (8 : BitVec 64) p2 >>= fun _ => Zig.load (BitVec 8) 1 (i15.elem 1 p2))
        pure (.ret i22))
      | e => pure e)
    | e => pure e) : Zig.MM unionByteLocals unionByteExit).run' { (default : unionByteLocals) with v := s3 }
  Zig.free s3
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] unionByte

structure unionFromBytesLocals where
  bytes : Zig.Ptr
  deriving Inhabited

inductive unionFromBytesExit where
  | ret (v : BitVec 32)
  | br25 (v : BitVec 32)

def unionFromBytes (p0 : BitVec 8) (p1 : BitVec 8) (p2 : BitVec 8) (p3 : BitVec 8) (p4 : BitVec 8) : Zig.MemM (BitVec 32) := do
  let s5 ← Zig.allocStack 8 4
  let e ← ((do
    let i5 ← pure (← get).bytes
    let i6 ← pure i5
    let _i7 ← Zig.store (α := BitVec 8) 4 i6 p0
    let i8 ← Zig.callM (Zig.ptrProject i5 (·.elem 1 (1 : BitVec 64)))
    let _i9 ← Zig.store (α := BitVec 8) 1 i8 p1
    let i10 ← Zig.callM (Zig.ptrProject i5 (·.elem 1 (2 : BitVec 64)))
    let _i11 ← Zig.store (α := BitVec 8) 2 i10 p2
    let i12 ← Zig.callM (Zig.ptrProject i5 (·.elem 1 (3 : BitVec 64)))
    let _i13 ← Zig.store (α := BitVec 8) 1 i12 p3
    let i14 ← Zig.callM (Zig.ptrProject i5 (·.elem 1 (4 : BitVec 64)))
    let _i15 ← Zig.store (α := BitVec 8) 4 i14 p4
    let i16 ← Zig.callM (Zig.ptrProject i5 (·.elem 1 (5 : BitVec 64)))
    let _i17 ← Zig.store (α := BitVec 8) 1 i16 (0 : BitVec 8)
    let i18 ← Zig.callM (Zig.ptrProject i5 (·.elem 1 (6 : BitVec 64)))
    let _i19 ← Zig.store (α := BitVec 8) 2 i18 (0 : BitVec 8)
    let i20 ← Zig.callM (Zig.ptrProject i5 (·.elem 1 (7 : BitVec 64)))
    let _i21 ← Zig.store (α := BitVec 8) 1 i20 (0 : BitVec 8)
    let i22 ← pure (i5)
    let i23 ← Zig.load (U) 4 i22
    let i24 ← pure (U.tag i23)
    match ← ((do
      match i24 with
      | .a => (do
        let i29 ← Zig.callR (U.get_a i23)
        pure (.br25 i29))
      | .b => (do
        pure (.br25 (9 : BitVec 32)))) : Zig.MM unionFromBytesLocals unionFromBytesExit) with
    | .br25 v25 => (do
      pure (.ret v25))
    | e => pure e) : Zig.MM unionFromBytesLocals unionFromBytesExit).run' { (default : unionFromBytesLocals) with bytes := s5 }
  Zig.free s5
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] unionFromBytes

structure unionValueByteLocals where
  w : Zig.Ptr
  deriving Inhabited

inductive unionValueByteExit where
  | ret (v : BitVec 8)
  | br6

def unionValueByte (p0 : U) (p1 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s2 ← Zig.allocStack 8 4
  let e ← ((do
    let i2 ← pure (← get).w
    let _i3 ← Zig.store (α := U) 4 i2 p0
    let i4 ← pure (i2)
    let i5 ← pure (Zig.lt false p1 (8 : BitVec 64))
    match ← ((do
      if i5 then (do
        pure .br6)
      else (do
        throw (.site unionValueByteLocals 9 .outOfBounds))) : Zig.MM unionValueByteLocals unionValueByteExit) with
    | .br6 => (do
      let i11 ← Zig.callM (Zig.checkIndex (8 : BitVec 64) p1 >>= fun _ => Zig.load (BitVec 8) 1 (i4.elem 1 p1))
      pure (.ret i11))
    | e => pure e) : Zig.MM unionValueByteLocals unionValueByteExit).run' { (default : unionValueByteLocals) with w := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] unionValueByte

end BigEndian.AggBytes.V0_17_1.S390x