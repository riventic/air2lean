-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace NullableNative

structure Parent where
  first : BitVec 64
  second : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Parent :=
  Zig.Enc.record 16 8 (fun (v : Parent) => (v.first, v.second)) (fun t => ({ first := t.1, second := t.2 } : Parent)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (BitVec 64))))

structure Node where
  next : Zig.Ptr
  val : BitVec 8
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Node :=
  Zig.Enc.record 16 8 (fun (v : Node) => (v.next, v.val)) (fun t => ({ next := t.1, val := t.2 } : Node)) (Zig.Enc.Parts.cons 0 (Zig.nullablePtrEnc) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (BitVec 8))))

inductive BoxTag where
  | ptr
  | num
  deriving Repr, Inhabited, DecidableEq

def BoxTag.toBits : BoxTag → BitVec 1
  | .ptr => (0 : BitVec 1)
  | .num => (1 : BitVec 1)

def BoxTag.tags : Zig.TagTree BoxTag :=
  (.node (.node .nil 0 .ptr .nil) 1 .num .nil)

def BoxTag.ofInt? (v : Int) : Option BoxTag := Zig.TagTree.find? BoxTag.tags v

def BoxTag.isNamed (_ : BoxTag) : Bool := true

instance : Zig.Packed BoxTag 1 where
  toBits := BoxTag.toBits
  ofBits b := (BoxTag.ofInt? (Zig.val false b)).getD default
  valid b := (BoxTag.ofInt? (Zig.val false b)).isSome

instance : Zig.Enc BoxTag where
  size := 1
  align := 1
  encode v := (Zig.intEncExt .little false 1).encode v.toBits
  decode bs := do
    let b : BitVec 1 ← (Zig.intEncExt .little false 1).decode bs
    match BoxTag.ofInt? (Zig.val false b) with
    | some v => pure v
    | none => throw .illegal

inductive Box where
  | ptr (v : Zig.Ptr)
  | num (v : BitVec 32)
  | undef_ptr (v : Zig.Ptr) (written : List String)
  | undef_num (v : BitVec 32) (written : List String)
  deriving Repr, Inhabited, DecidableEq

def Box.tag : Box → BoxTag
  | .ptr _ => .ptr
  | .undef_ptr _ _ => .ptr
  | .num _ => .num
  | .undef_num _ _ => .num

def Box.get_ptr : Box → Zig.Result (Zig.Ptr)
  | .ptr v => pure v
  | .undef_ptr _ _ => throw .unspecified
  | _ => throw .illegal

def Box.modify_ptr (g : Zig.Ptr → Zig.Ptr) : Box → Box
  | .ptr v => .ptr (g v)
  | .undef_ptr v w => .undef_ptr (g v) w
  | _ => .undef_ptr (g default) []

def Box.setTag_ptr : Box → Box
  | .ptr v => .ptr v
  | .undef_ptr v w => .undef_ptr v w
  | _ => .undef_ptr default []

def Box.set_ptr (v : Zig.Ptr) (_ : Box) : Box := .ptr v

def Box.get_num : Box → Zig.Result (BitVec 32)
  | .num v => pure v
  | .undef_num _ _ => throw .unspecified
  | _ => throw .illegal

def Box.modify_num (g : BitVec 32 → BitVec 32) : Box → Box
  | .num v => .num (g v)
  | .undef_num v w => .undef_num (g v) w
  | _ => .undef_num (g default) []

def Box.setTag_num : Box → Box
  | .num v => .num v
  | .undef_num v w => .undef_num v w
  | _ => .undef_num default []

def Box.set_num (v : BitVec 32) (_ : Box) : Box := .num v

/-- The arms of `Box`'s storage dictionary (`Zig.Enc.tagged`) at its payloads' dictionaries. -/
@[instance_reducible] def Box.encArms (d₀ : Zig.Enc (Zig.Ptr)) (d₁ : Zig.Enc (BitVec 32)) : Zig.Enc.Arms Box BoxTag where
  parts v := match v with
    | .ptr x₀ => [(0, d₀.encode x₀)]
    | .num x₀ => [(0, d₁.encode x₀)]
    | .undef_ptr _ _ => []
    | .undef_num _ _ => []
  decode t bs := match t with
    | .ptr => do pure (.ptr (← @Zig.Enc.decodeAt _ d₀ bs 0))
    | .num => do pure (.num (← @Zig.Enc.decodeAt _ d₁ bs 0))

instance : Zig.Enc Box :=
  Zig.Enc.tagged 16 8 8 (inferInstance : Zig.Enc BoxTag) Box.tag (Box.encArms (Zig.nullablePtrEnc) (inferInstance : Zig.Enc (BitVec 32)))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure addIsNullLocals where
  deriving Inhabited

inductive addIsNullExit where
  | ret (v : Bool)

def addIsNull (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Bool) := do
  let e ← ((do
    let i2 ← Zig.callM (Zig.ptrProject p0 (·.elemSigned 1 p1))
    let i3 ← Zig.callM (Zig.ptrIsNull i2)
    pure (.ret i3)) : Zig.MM addIsNullLocals addIsNullExit).run' (default : addIsNullLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] addIsNull

structure allowzeroAddLocals where
  deriving Inhabited

inductive allowzeroAddExit where
  | ret (v : Zig.Ptr)

def allowzeroAdd (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i2 ← Zig.callM (Zig.ptrProject p0 (·.elem 1 p1))
    pure (.ret i2)) : Zig.MM allowzeroAddLocals allowzeroAddExit).run' (default : allowzeroAddLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] allowzeroAdd

structure allowzeroAddressLocals where
  deriving Inhabited

inductive allowzeroAddressExit where
  | ret (v : BitVec 64)

def allowzeroAddress (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrFromAddrNullable (p0).toNat)
    let i2 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i1)))
    pure (.ret i2)) : Zig.MM allowzeroAddressLocals allowzeroAddressExit).run' (default : allowzeroAddressLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] allowzeroAddress

structure allowzeroManyAddressLocals where
  deriving Inhabited

inductive allowzeroManyAddressExit where
  | ret (v : BitVec 64)

def allowzeroManyAddress (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrFromAddrNullable (p0).toNat)
    let i2 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i1)))
    pure (.ret i2)) : Zig.MM allowzeroManyAddressLocals allowzeroManyAddressExit).run' (default : allowzeroManyAddressLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] allowzeroManyAddress

structure allowzeroNextPtrLocals where
  deriving Inhabited

inductive allowzeroNextPtrExit where
  | ret (v : Zig.Ptr)

def allowzeroNextPtr (p0 : Zig.Ptr) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← pure p0
    pure (.ret i1)) : Zig.MM allowzeroNextPtrLocals allowzeroNextPtrExit).run' (default : allowzeroNextPtrLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] allowzeroNextPtr

structure allowzeroStoreLoadLocals where
  deriving Inhabited

inductive allowzeroStoreLoadExit where
  | ret (v : Zig.Ptr)

def allowzeroStoreLoad (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let _i2 ← (letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.store (α := Zig.Ptr) 8 p0 p1)
    let i3 ← (letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.load (Zig.Ptr) 8 p0)
    pure (.ret i3)) : Zig.MM allowzeroStoreLoadLocals allowzeroStoreLoadExit).run' (default : allowzeroStoreLoadLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] allowzeroStoreLoad

structure arrayAzLocals where
  deriving Inhabited

inductive arrayAzExit where
  | ret (v : Zig.Slice)

def arrayAz (p0 : Zig.Ptr) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let i1 ← pure (⟨p0, (2 : BitVec 64)⟩ : Zig.Slice)
    pure (.ret i1)) : Zig.MM arrayAzLocals arrayAzExit).run' (default : arrayAzLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] arrayAz

structure arrayItemLocals where
  deriving Inhabited

inductive arrayItemExit where
  | ret (v : Zig.Ptr)
  | br3

def arrayItem (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i2 ← pure (Zig.lt false p1 (2 : BitVec 64))
    match ← ((do
      if i2 then (do
        pure .br3)
      else (do
        throw (.site arrayItemLocals 6 .outOfBounds))) : Zig.MM arrayItemLocals arrayItemExit) with
    | .br3 => (do
      let i8 ← Zig.callM (Zig.checkIndex (2 : BitVec 64) p1 >>= fun _ => (letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.load (Zig.Ptr) 8 (p0.elem 8 p1)))
      pure (.ret i8))
    | e => pure e) : Zig.MM arrayItemLocals arrayItemExit).run' (default : arrayItemLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] arrayItem

structure arrayNonnullLocals where
  deriving Inhabited

inductive arrayNonnullExit where
  | ret (v : Zig.Slice)

def arrayNonnull (p0 : Zig.Ptr) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let i1 ← (Zig.callM (Zig.ptrRequireNonNull p0) >>= fun q => pure (⟨q, (2 : BitVec 64)⟩ : Zig.Slice))
    pure (.ret i1)) : Zig.MM arrayNonnullLocals arrayNonnullExit).run' (default : arrayNonnullLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] arrayNonnull

structure boxPtrLocals where
  deriving Inhabited

inductive boxPtrExit where
  | ret (v : BitVec 64)
  | br3 (v : BitVec 64)

def boxPtr (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.load (Box) 8 p0
    let i2 ← pure (Box.tag i1)
    match ← ((do
      match i2 with
      | .ptr => (do
        let i7 ← Zig.callR (Box.get_ptr i1)
        let i8 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i7)))
        pure (.br3 i8))
      | .num => (do
        let i10 ← Zig.callR (Box.get_num i1)
        let i11 ← Zig.intCast false false 64 i10 (safe := false)
        pure (.br3 i11))) : Zig.MM boxPtrLocals boxPtrExit) with
    | .br3 v3 => (do
      pure (.ret v3))
    | e => pure e) : Zig.MM boxPtrLocals boxPtrExit).run' (default : boxPtrLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] boxPtr

structure boxSetLocals where
  deriving Inhabited

inductive boxSetExit where
  | ret

def boxSet (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← Zig.store (α := BoxTag) 1 (p0.add 8) BoxTag.ptr
    let i3 ← pure p0
    let _i4 ← (letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.store (α := Zig.Ptr) 8 i3 p1)
    pure .ret) : Zig.MM boxSetLocals boxSetExit).run' (default : boxSetLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] boxSet

structure cAddLocals where
  deriving Inhabited

inductive cAddExit where
  | ret (v : Zig.Ptr)

def cAdd (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i2 ← Zig.callM (Zig.ptrProject p0 (·.elemSigned 1 p1))
    pure (.ret i2)) : Zig.MM cAddLocals cAddExit).run' (default : cAddLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] cAdd

structure cElemLocals where
  deriving Inhabited

inductive cElemExit where
  | ret (v : BitVec 8)

def cElem (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let e ← ((do
    let i2 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elemSigned 1 p1))
    pure (.ret i2)) : Zig.MM cElemLocals cElemExit).run' (default : cElemLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] cElem

structure cIndexLocals where
  deriving Inhabited

inductive cIndexExit where
  | ret (v : Zig.Ptr)

def cIndex (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i2 ← Zig.callM (Zig.ptrProject p0 (·.elemSigned 1 p1))
    let i3 ← pure (i2)
    pure (.ret i3)) : Zig.MM cIndexLocals cIndexExit).run' (default : cIndexLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] cIndex

structure cNullLocals where
  deriving Inhabited

inductive cNullExit where
  | ret (v : Bool)

def cNull (p0 : BitVec 64) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrFromAddrNullable (p0).toNat)
    let i2 ← Zig.callM (Zig.ptrIsNull i1)
    pure (.ret i2)) : Zig.MM cNullLocals cNullExit).run' (default : cNullLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] cNull

structure cReadLocals where
  deriving Inhabited

inductive cReadExit where
  | ret (v : BitVec 8)
  | br1
  | br7

def cRead (p0 : Zig.Ptr) : Zig.MemM (BitVec 8) := do
  let e ← ((do
    match ← ((do
      let i2 ← Zig.callM (Zig.ptrIsNull p0)
      if i2 then (do
        pure (.ret (0 : BitVec 8)))
      else (do
        pure .br1)) : Zig.MM cReadLocals cReadExit) with
    | .br1 => (do
      let i6 ← Zig.callM (do pure (!(← Zig.ptrIsNull p0)))
      match ← ((do
        if i6 then (do
          pure .br7)
        else (do
          throw (.site cReadLocals 10 .panic))) : Zig.MM cReadLocals cReadExit) with
      | .br7 => (do
        let i12 ← Zig.load (BitVec 8) 1 p0
        pure (.ret i12))
      | e => pure e)
    | e => pure e) : Zig.MM cReadLocals cReadExit).run' (default : cReadLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] cRead

structure cSubLocals where
  deriving Inhabited

inductive cSubExit where
  | ret (v : Zig.Ptr)

def cSub (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i2 ← Zig.callM (Zig.ptrProject p0 (·.elemSubSigned 1 p1))
    pure (.ret i2)) : Zig.MM cSubLocals cSubExit).run' (default : cSubLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] cSub

structure cZeroLocals where
  deriving Inhabited

inductive cZeroExit where
  | ret (v : Zig.Ptr)

def cZero  : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    pure (.ret Zig.Ptr.null)) : Zig.MM cZeroLocals cZeroExit).run' (default : cZeroLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] cZero

structure castCheckedLocals where
  deriving Inhabited

inductive castCheckedExit where
  | ret (v : Bool)
  | br2
  | br9

def castChecked (p0 : BitVec 64) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrFromAddrNullable (p0).toNat)
    match ← ((do
      let i3 ← Zig.callM (Zig.ptrIsNull i1)
      if i3 then (do
        pure (.ret false))
      else (do
        pure .br2)) : Zig.MM castCheckedLocals castCheckedExit) with
    | .br2 => (do
      let i7 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i1)))
      let i8 ← pure (i7 != (0 : BitVec 64))
      match ← ((do
        if i8 then (do
          pure .br9)
        else (do
          throw (.site castCheckedLocals 12 .panic))) : Zig.MM castCheckedLocals castCheckedExit) with
      | .br9 => (do
        let i14 ← Zig.callM (Zig.ptrRequireNonNull i1)
        let i15 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i14)))
        let i16 ← pure (i15)
        let i17 ← pure (p0)
        let i18 ← pure (i16 == i17)
        pure (.ret i18))
      | e => pure e)
    | e => pure e) : Zig.MM castCheckedLocals castCheckedExit).run' (default : castCheckedLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] castChecked

structure errPtrLocals where
  deriving Inhabited

inductive errPtrExit where
  | ret (v : Except Zig.ErrName (Zig.Ptr))
  | br2

def errPtr (p0 : Bool) (p1 : Zig.Ptr) : Zig.MemM (Except Zig.ErrName (Zig.Ptr)) := do
  let e ← ((do
    match ← ((do
      if p0 then (do
        pure (.ret (.error "Bad" : Except Zig.ErrName (Zig.Ptr))))
      else (do
        pure .br2)) : Zig.MM errPtrLocals errPtrExit) with
    | .br2 => (do
      let i6 ← pure ((.ok p1) : Except Zig.ErrName (Zig.Ptr))
      pure (.ret i6))
    | e => pure e) : Zig.MM errPtrLocals errPtrExit).run' (default : errPtrLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] errPtr

structure errStoreLocals where
  deriving Inhabited

inductive errStoreExit where
  | ret (v : BitVec 64)
  | br4 (v : Zig.Ptr)

def errStore (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i2 ← pure ((.ok p1) : Except Zig.ErrName (Zig.Ptr))
    let _i3 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Ptr)) := Zig.errorUnionEnc (⟨#["Bad"], by decide, by decide⟩ : Zig.ErrorDomain) (Zig.nullablePtrEnc); Zig.store (α := Except Zig.ErrName (Zig.Ptr)) 8 p0 i2)
    match ← ((do
      let i5 ← (letI : Zig.Enc (Except Zig.ErrName (Zig.Ptr)) := Zig.errorUnionEnc (⟨#["Bad"], by decide, by decide⟩ : Zig.ErrorDomain) (Zig.nullablePtrEnc); Zig.load (Except Zig.ErrName (Zig.Ptr)) 8 p0)
      let i6 ← pure (Zig.isNonErr i5)
      if i6 then (do
        let i8 ← Zig.callR (Zig.unwrapPayload i5)
        pure (.br4 i8))
      else (do
        let _i10 ← Zig.callR (Zig.unwrapErr i5)
        pure (.ret (7 : BitVec 64)))) : Zig.MM errStoreLocals errStoreExit) with
    | .br4 v4 => (do
      let i12 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr v4)))
      pure (.ret i12))
    | e => pure e) : Zig.MM errStoreLocals errStoreExit).run' (default : errStoreLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] errStore

structure fromOptionalLocals where
  deriving Inhabited

inductive fromOptionalExit where
  | ret (v : Zig.Ptr)

def fromOptional (p0 : Option (Zig.Ptr)) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← pure (Zig.ptrOfOptional p0)
    pure (.ret i1)) : Zig.MM fromOptionalLocals fromOptionalExit).run' (default : fromOptionalLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] fromOptional

structure memcpyAzLocals where
  deriving Inhabited

inductive memcpyAzExit where
  | ret
  | br5
  | br17

def memcpyAz (p0 : Zig.Slice) (p1 : Zig.Slice) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← pure p0.len
    let i3 ← pure p1.len
    let i4 ← pure (i2 == i3)
    match ← ((do
      if i4 then (do
        pure .br5)
      else (do
        throw (.site memcpyAzLocals 8 .panic))) : Zig.MM memcpyAzLocals memcpyAzExit) with
    | .br5 => (do
      let i10 ← pure p1.ptr
      let i11 ← pure p0.ptr
      let i12 ← Zig.callM (Zig.ptrProject i10 (·.elem 1 i2))
      let i13 ← Zig.callM (Zig.ptrProject i11 (·.elem 1 i2))
      let i14 ← Zig.callM (Zig.ptrLe i12 i11)
      let i15 ← Zig.callM (Zig.ptrLe i13 i10)
      let i16 ← pure (i14 || i15)
      match ← ((do
        if i16 then (do
          pure .br17)
        else (do
          throw (.site memcpyAzLocals 20 .panic))) : Zig.MM memcpyAzLocals memcpyAzExit) with
      | .br17 => (do
        let _i22 ← Zig.callM (Zig.memcpy 1 1 1 p0.ptr i10 p0.len p1.len)
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.MM memcpyAzLocals memcpyAzExit).run' (default : memcpyAzLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] memcpyAz

structure memsetAzLocals where
  deriving Inhabited

inductive memsetAzExit where
  | ret

def memsetAz (p0 : Zig.Slice) (p1 : BitVec 8) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← pure p0.len
    let _i3 ← Zig.callM (Zig.memset (α := BitVec 8) 1 p0.ptr p0.len (some p1))
    pure .ret) : Zig.MM memsetAzLocals memsetAzExit).run' (default : memsetAzLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] memsetAz

structure memsetCLocals where
  deriving Inhabited

inductive memsetCExit where
  | ret
  | br5

def memsetC (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 8) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i4 ← Zig.callM (do pure (!(← Zig.ptrIsNull p0)))
    match ← ((do
      if i4 then (do
        pure .br5)
      else (do
        throw (.site memsetCLocals 8 .panic))) : Zig.MM memsetCLocals memsetCExit) with
    | .br5 => (do
      let i10 ← pure p0
      let i11 ← Zig.callM (Zig.ptrNonnull i10 >>= fun _ => pure (⟨i10, i3⟩ : Zig.Slice))
      let _i12 ← pure i11.len
      let _i13 ← Zig.callM (Zig.memset (α := BitVec 8) 1 i11.ptr i11.len (some p2))
      pure .ret)
    | e => pure e) : Zig.MM memsetCLocals memsetCExit).run' (default : memsetCLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] memsetC

structure mmioIsNullLocals where
  deriving Inhabited

inductive mmioIsNullExit where
  | ret (v : Bool)
  | br4

def mmioIsNull (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (Bool) := do
  let e ← ((do
    let i2 ← pure (p0 &&& (3 : BitVec 64))
    let i3 ← pure (i2 == (0 : BitVec 64))
    match ← ((do
      if i3 then (do
        pure .br4)
      else (do
        throw (.site mmioIsNullLocals 7 .panic))) : Zig.MM mmioIsNullLocals mmioIsNullExit) with
    | .br4 => (do
      let i9 ← Zig.callM (Zig.checkAddr 4 false (p0).toNat >>= fun _ => Zig.ptrFromAddrNullable (p0).toNat)
      let i10 ← Zig.callM (Zig.ptrProject i9 (·.elemSigned 4 p1))
      let i11 ← Zig.callM (Zig.ptrIsNull i10)
      pure (.ret i11))
    | e => pure e) : Zig.MM mmioIsNullLocals mmioIsNullExit).run' (default : mmioIsNullLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] mmioIsNull

structure nextPtrLocals where
  deriving Inhabited

inductive nextPtrExit where
  | ret (v : Zig.Ptr)
  | br2

def nextPtr (p0 : Zig.Ptr) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← Zig.callM (do pure (!(← Zig.ptrIsNull p0)))
    match ← ((do
      if i1 then (do
        pure .br2)
      else (do
        throw (.site nextPtrLocals 5 .panic))) : Zig.MM nextPtrLocals nextPtrExit) with
    | .br2 => (do
      let i7 ← Zig.callM (Zig.ptrRequireNonNull p0)
      let i8 ← pure i7
      let i9 ← pure (i8)
      pure (.ret i9))
    | e => pure e) : Zig.MM nextPtrLocals nextPtrExit).run' (default : nextPtrLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] nextPtr

structure nodeNextLocals where
  deriving Inhabited

inductive nodeNextExit where
  | ret (v : Zig.Ptr)
  | br2

def nodeNext (p0 : Zig.Ptr) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← Zig.callM (do pure (!(← Zig.ptrIsNull p0)))
    match ← ((do
      if i1 then (do
        pure .br2)
      else (do
        throw (.site nodeNextLocals 5 .panic))) : Zig.MM nodeNextLocals nodeNextExit) with
    | .br2 => (do
      let i7 ← Zig.callM (Zig.ptrRequireNonNull p0)
      let i8 ← pure i7
      let i9 ← (letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.load (Zig.Ptr) 8 i8)
      pure (.ret i9))
    | e => pure e) : Zig.MM nodeNextLocals nodeNextExit).run' (default : nodeNextLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] nodeNext

structure nodeRoundTripLocals where
  deriving Inhabited

inductive nodeRoundTripExit where
  | ret (v : BitVec 8)
  | br7 (v : BitVec 8)

def nodeRoundTrip (p0 : Zig.Ptr) (p1 : BitVec 8) : Zig.MemM (BitVec 8) := do
  let e ← ((do
    let i2 ← pure p0
    let _i3 ← (letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.store (α := Zig.Ptr) 8 i2 Zig.Ptr.null)
    let i4 ← Zig.callM (Zig.ptrProject p0 (·.add 8))
    let _i5 ← Zig.store (α := BitVec 8) 8 i4 p1
    let i6 ← Zig.load (Node) 8 p0
    match ← ((do
      let i8 ← pure ((i6).next)
      let i9 ← Zig.callM (Zig.ptrIsNull i8)
      if i9 then (do
        let i11 ← pure ((i6).val)
        pure (.br7 i11))
      else (do
        pure (.br7 (0 : BitVec 8)))) : Zig.MM nodeRoundTripLocals nodeRoundTripExit) with
    | .br7 v7 => (do
      pure (.ret v7))
    | e => pure e) : Zig.MM nodeRoundTripLocals nodeRoundTripExit).run' (default : nodeRoundTripLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] nodeRoundTrip

structure nodeValLocals where
  deriving Inhabited

inductive nodeValExit where
  | ret (v : BitVec 8)
  | br2

def nodeVal (p0 : Zig.Ptr) : Zig.MemM (BitVec 8) := do
  let e ← ((do
    let i1 ← Zig.callM (do pure (!(← Zig.ptrIsNull p0)))
    match ← ((do
      if i1 then (do
        pure .br2)
      else (do
        throw (.site nodeValLocals 5 .panic))) : Zig.MM nodeValLocals nodeValExit) with
    | .br2 => (do
      let i7 ← Zig.callM (Zig.ptrRequireNonNull p0)
      let i8 ← Zig.callM (Zig.ptrProject i7 (·.add 8))
      let i9 ← Zig.load (BitVec 8) 8 i8
      pure (.ret i9))
    | e => pure e) : Zig.MM nodeValLocals nodeValExit).run' (default : nodeValLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] nodeVal

structure optCIsNullLocals where
  deriving Inhabited

inductive optCIsNullExit where
  | ret (v : Bool)

def optCIsNull (p0 : Option (Zig.Ptr)) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← pure ((p0).isNone)
    pure (.ret i1)) : Zig.MM optCIsNullLocals optCIsNullExit).run' (default : optCIsNullLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] optCIsNull

structure optEqLocals where
  deriving Inhabited

inductive optEqExit where
  | ret (v : Bool)

def optEq (p0 : Option (Zig.Ptr)) (p1 : Option (Zig.Ptr)) : Zig.MemM (Bool) := do
  let e ← ((do
    let i2 ← Zig.callM (Zig.optPtrEqAddr p0 p1)
    pure (.ret i2)) : Zig.MM optEqLocals optEqExit).run' (default : optEqLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] optEq

structure optFromOrdinaryLocals where
  deriving Inhabited

inductive optFromOrdinaryExit where
  | ret (v : Option (Zig.Ptr))

def optFromOrdinary (p0 : Option (Zig.Ptr)) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let i1 ← pure (Zig.ptrOfOptional p0)
    let i2 ← pure (some i1)
    pure (.ret i2)) : Zig.MM optFromOrdinaryLocals optFromOrdinaryExit).run' (default : optFromOrdinaryLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] optFromOrdinary

structure optIsNullLocals where
  deriving Inhabited

inductive optIsNullExit where
  | ret (v : Bool)

def optIsNull (p0 : Option (Zig.Ptr)) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← pure ((p0).isNone)
    pure (.ret i1)) : Zig.MM optIsNullLocals optIsNullExit).run' (default : optIsNullLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] optIsNull

structure optPayloadPtrLocals where
  deriving Inhabited

inductive optPayloadPtrExit where
  | ret (v : BitVec 64)
  | br1

def optPayloadPtr (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    match ← ((do
      let i2 ← (letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.optIsSome (Zig.Ptr) p0)
      if i2 then (do
        let i4 ← pure p0
        let i5 ← (letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.load (Zig.Ptr) 8 i4)
        let i6 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i5)))
        pure (.ret i6))
      else (do
        pure .br1)) : Zig.MM optPayloadPtrLocals optPayloadPtrExit) with
    | .br1 => (do
      pure (.ret (1 : BitVec 64)))
    | e => pure e) : Zig.MM optPayloadPtrLocals optPayloadPtrExit).run' (default : optPayloadPtrLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] optPayloadPtr

structure optStoreLoadLocals where
  deriving Inhabited

inductive optStoreLoadExit where
  | ret (v : Option (Zig.Ptr))

def optStoreLoad (p0 : Zig.Ptr) (p1 : Option (Zig.Ptr)) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let _i2 ← (letI : Zig.Enc (Option (Zig.Ptr)) := Zig.Enc.optionWith (Zig.nullablePtrEnc); Zig.store (α := Option (Zig.Ptr)) 8 p0 p1)
    let i3 ← (letI : Zig.Enc (Option (Zig.Ptr)) := Zig.Enc.optionWith (Zig.nullablePtrEnc); Zig.load (Option (Zig.Ptr)) 8 p0)
    pure (.ret i3)) : Zig.MM optStoreLoadLocals optStoreLoadExit).run' (default : optStoreLoadLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] optStoreLoad

structure optUnwrapLocals where
  deriving Inhabited

inductive optUnwrapExit where
  | ret (v : BitVec 64)
  | br2

def optUnwrap (p0 : Option (Zig.Ptr)) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← pure ((p0).isSome)
    match ← ((do
      if i1 then (do
        pure .br2)
      else (do
        throw (.site optUnwrapLocals 5 .panic))) : Zig.MM optUnwrapLocals optUnwrapExit) with
    | .br2 => (do
      let i7 ← Zig.optPayload p0
      let i8 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i7)))
      pure (.ret i8))
    | e => pure e) : Zig.MM optUnwrapLocals optUnwrapExit).run' (default : optUnwrapLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] optUnwrap

structure optWrapLocals where
  deriving Inhabited

inductive optWrapExit where
  | ret (v : Option (Zig.Ptr))

def optWrap (p0 : Zig.Ptr) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let i1 ← pure (some p0)
    pure (.ret i1)) : Zig.MM optWrapLocals optWrapExit).run' (default : optWrapLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] optWrap

structure pairMakeLocals where
  local1 : Zig.Ptr × BitVec 8
  deriving Inhabited

inductive pairMakeExit where
  | ret (v : Zig.Ptr × BitVec 8)

def pairMake (p0 : Zig.Ptr) : Zig.MemM (Zig.Ptr × BitVec 8) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local1 := { s.local1 with fst := p0 } })
    let _i5 ← modify (fun s => { s with local1 := { s.local1 with snd := (1 : BitVec 8) } })
    pure (.ret (← get).local1)) : Zig.MM pairMakeLocals pairMakeExit).run' (default : pairMakeLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] pairMake

structure pairFirstLocals where
  deriving Inhabited

inductive pairFirstExit where
  | ret (v : BitVec 64)

def pairFirst (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.callM (pairMake p0)
    let i2 ← pure ((i1).1)
    let i3 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i2)))
    pure (.ret i3)) : Zig.MM pairFirstLocals pairFirstExit).run' (default : pairFirstLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] pairFirst

structure parentFirstLocals where
  deriving Inhabited

inductive parentFirstExit where
  | ret (v : Zig.Ptr)

def parentFirst (p0 : Zig.Ptr) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← pure p0
    let i2 ← pure (i1)
    pure (.ret i2)) : Zig.MM parentFirstLocals parentFirstExit).run' (default : parentFirstLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] parentFirst

structure parentSecondLocals where
  deriving Inhabited

inductive parentSecondExit where
  | ret (v : Zig.Ptr)

def parentSecond (p0 : Zig.Ptr) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrProject p0 (·.add (-(8 : Int))))
    let i2 ← pure (i1)
    pure (.ret i2)) : Zig.MM parentSecondLocals parentSecondExit).run' (default : parentSecondLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] parentSecond

structure sliceAzLocals where
  deriving Inhabited

inductive sliceAzExit where
  | ret (v : Zig.Slice)
  | br4

def sliceAz (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let i3 ← pure (Zig.le false p1 p2)
    match ← ((do
      if i3 then (do
        pure .br4)
      else (do
        throw (.site sliceAzLocals 7 .outOfBounds))) : Zig.MM sliceAzLocals sliceAzExit) with
    | .br4 => (do
      let i9 ← Zig.sub false p2 p1 (safe := false)
      let i10 ← Zig.callM (Zig.ptrProject p0 (·.elem 1 p1))
      let i11 ← pure (⟨i10, i9⟩ : Zig.Slice)
      pure (.ret i11))
    | e => pure e) : Zig.MM sliceAzLocals sliceAzExit).run' (default : sliceAzLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] sliceAz

structure sliceCLocals where
  deriving Inhabited

inductive sliceCExit where
  | ret (v : Zig.Slice)
  | br4
  | br11

def sliceC (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 64) : Zig.MemM (Zig.Slice) := do
  let e ← ((do
    let i3 ← pure (Zig.le false p1 p2)
    match ← ((do
      if i3 then (do
        pure .br4)
      else (do
        throw (.site sliceCLocals 7 .outOfBounds))) : Zig.MM sliceCLocals sliceCExit) with
    | .br4 => (do
      let i9 ← Zig.sub false p2 p1 (safe := false)
      let i10 ← Zig.callM (do pure (!(← Zig.ptrIsNull p0)))
      match ← ((do
        if i10 then (do
          pure .br11)
        else (do
          throw (.site sliceCLocals 14 .panic))) : Zig.MM sliceCLocals sliceCExit) with
      | .br11 => (do
        let i16 ← Zig.callM (Zig.ptrProject p0 (·.elemSigned 1 p1))
        let i17 ← Zig.callM (Zig.ptrNonnull i16 >>= fun _ => pure (⟨i16, i9⟩ : Zig.Slice))
        pure (.ret i17))
      | e => pure e)
    | e => pure e) : Zig.MM sliceCLocals sliceCExit).run' (default : sliceCLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] sliceC

structure storeLoadLocals where
  deriving Inhabited

inductive storeLoadExit where
  | ret (v : Zig.Ptr)

def storeLoad (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let _i2 ← (letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.store (α := Zig.Ptr) 8 p0 p1)
    let i3 ← (letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.load (Zig.Ptr) 8 p0)
    pure (.ret i3)) : Zig.MM storeLoadLocals storeLoadExit).run' (default : storeLoadLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] storeLoad

structure storedIsNullLocals where
  deriving Inhabited

inductive storedIsNullExit where
  | ret (v : Bool)

def storedIsNull (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.load (Zig.Ptr) 8 p0)
    let i2 ← Zig.callM (Zig.ptrIsNull i1)
    pure (.ret i2)) : Zig.MM storedIsNullLocals storedIsNullExit).run' (default : storedIsNullLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] storedIsNull

structure toOptionalLocals where
  deriving Inhabited

inductive toOptionalExit where
  | ret (v : Option (Zig.Ptr))

def toOptional (p0 : Zig.Ptr) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrToOptional p0)
    pure (.ret i1)) : Zig.MM toOptionalLocals toOptionalExit).run' (default : toOptionalLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] toOptional

structure valPtrLocals where
  deriving Inhabited

inductive valPtrExit where
  | ret (v : Zig.Ptr)
  | br2

def valPtr (p0 : Zig.Ptr) : Zig.MemM (Zig.Ptr) := do
  let e ← ((do
    let i1 ← Zig.callM (do pure (!(← Zig.ptrIsNull p0)))
    match ← ((do
      if i1 then (do
        pure .br2)
      else (do
        throw (.site valPtrLocals 5 .panic))) : Zig.MM valPtrLocals valPtrExit) with
    | .br2 => (do
      let i7 ← Zig.callM (Zig.ptrRequireNonNull p0)
      let i8 ← Zig.callM (Zig.ptrProject i7 (·.add 8))
      let i9 ← pure (i8)
      pure (.ret i9))
    | e => pure e) : Zig.MM valPtrLocals valPtrExit).run' (default : valPtrLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] valPtr

end NullableNative