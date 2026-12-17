-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.4.19...6.13.4-musl","zig_version":"0.14.1"}}
import ZigLean


namespace PointerWidth.CPtrs.V0_14_1.X64

structure CBox where
  p : Zig.Ptr
  n : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc CBox where
  size := 16
  align := 8
  encode v := Zig.Enc.fields 16 [(0, (letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.Enc.encode v.p)), (8, Zig.Enc.encode v.n)]
  decode bs := do pure { p := ← (letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.Enc.decodeAt bs 0), n := ← Zig.Enc.decodeAt bs 8 }

structure AzBox where
  tag : BitVec 8
  p : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc AzBox where
  size := 16
  align := 8
  encode v := Zig.Enc.fields 16 [(0, Zig.Enc.encode v.tag), (8, (letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.Enc.encode v.p))]
  decode bs := do pure { tag := ← Zig.Enc.decodeAt bs 0, p := ← (letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.Enc.decodeAt bs 8) }

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ []

structure azAddrLocals where
  deriving Inhabited

inductive azAddrExit where
  | ret (v : BitVec 64)
  | br3

def azAddr (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← pure (p0 &&& (3 : BitVec 64))
    let i2 ← pure (i1 == (0 : BitVec 64))
    match ← ((do
      if i2 then (do
        pure .br3)
      else (do
        throw .panic)) : Zig.MM azAddrLocals azAddrExit) with
    | .br3 => (do
      let i8 ← Zig.callM (Zig.checkAddr 4 false (p0).toNat >>= fun _ => Zig.ptrFromAddrNullable (p0).toNat)
      let i9 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i8)))
      pure (.ret i9))
    | e => pure e) : Zig.MM azAddrLocals azAddrExit).run' (default : azAddrLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] azAddr

structure azManyItemLocals where
  a : Zig.Ptr
  deriving Inhabited

inductive azManyItemExit where
  | ret (v : BitVec 8)

def azManyItem (p0 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let s1 ← Zig.allocStack 3 1
  let e ← ((do
    let i1 ← pure (← get).a
    Zig.store (α := Vector (BitVec 8) 3) 1 i1 (#v[(7 : BitVec 8), (8 : BitVec 8), (9 : BitVec 8)] : Vector (BitVec 8) 3)
    let i3 ← pure (i1)
    let i4 ← Zig.callM (Zig.ptrProject i3 (·.elem 1 p0))
    let i5 ← Zig.callM (Zig.load (BitVec 8) 1 (i4.elem 1 (0 : BitVec 64)))
    pure (.ret i5)) : Zig.MM azManyItemLocals azManyItemExit).run' { (default : azManyItemLocals) with a := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] azManyItem

structure azSliceStoredLocals where
  s : Zig.Slice
  deriving Inhabited

inductive azSliceStoredExit where
  | ret (v : BitVec 64)
  | br13

def azSliceStored (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i2 ← Zig.callM (Zig.ptrFromAddrNullable (p0).toNat)
    let i4 ← pure i2
    let i5 ← pure (⟨i4, p1⟩ : Zig.Slice)
    modify (fun s => { s with s := i5 })
    let i7 ← Zig.divTrunc false p1 (2 : BitVec 64)
    let i8 ← pure ((← get).s)
    let i9 ← pure i8.ptr
    let i10 ← pure i9
    let i11 ← pure i8.len
    let i12 ← pure (Zig.le false i7 i11)
    match ← ((do
      if i12 then (do
        pure .br13)
      else (do
        throw .outOfBounds)) : Zig.MM azSliceStoredLocals azSliceStoredExit) with
    | .br13 => (do
      let i18 ← Zig.callM (Zig.checkSliceEnd i8.len (0 : BitVec 64) i7 0 >>= fun _ => pure (⟨i10, i7⟩ : Zig.Slice))
      modify (fun s => { s with s := i18 })
      let i20 ← pure ((← get).s)
      let i21 ← pure i20.ptr
      let i22 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i21)))
      let i23 ← pure ((← get).s)
      let i24 ← pure i23.len
      let i25 ← Zig.mul false i24 (1000 : BitVec 64)
      let i26 ← pure (Zig.addWrap i22 i25)
      pure (.ret i26))
    | e => pure e) : Zig.MM azSliceStoredLocals azSliceStoredExit).run' (default : azSliceStoredLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] azSliceStored

structure azStoredLocals where
  b : AzBox
  deriving Inhabited

inductive azStoredExit where
  | ret (v : BitVec 64)
  | br7

def azStored (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    modify (fun s => { s with b := { s.b with tag := (1 : BitVec 8) } })
    let i5 ← pure (p0 &&& (3 : BitVec 64))
    let i6 ← pure (i5 == (0 : BitVec 64))
    match ← ((do
      if i6 then (do
        pure .br7)
      else (do
        throw .panic)) : Zig.MM azStoredLocals azStoredExit) with
    | .br7 => (do
      let i12 ← Zig.callM (Zig.checkAddr 4 false (p0).toNat >>= fun _ => Zig.ptrFromAddrNullable (p0).toNat)
      modify (fun s => { s with b := { s.b with p := i12 } })
      let i15 ← pure (((← get).b).tag)
      let i16 ← Zig.add false i15 (1 : BitVec 8)
      modify (fun s => { s with b := { s.b with tag := i16 } })
      let i18 ← pure ((← get).b)
      let i19 ← pure ((i18).p)
      let i20 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i19)))
      let i21 ← pure (Zig.addWrap i20 (160 : BitVec 64))
      let i22 ← pure ((← get).b)
      let i23 ← pure ((i22).tag)
      let i24 ← Zig.intCast false false 64 i23 (safe := false)
      let i25 ← pure (Zig.addWrap i21 i24)
      pure (.ret i25))
    | e => pure e) : Zig.MM azStoredLocals azStoredExit).run' (default : azStoredLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] azStored

structure cAddDiffLocals where
  a : Zig.Ptr
  deriving Inhabited

inductive cAddDiffExit where
  | ret (v : BitVec 64)

def cAddDiff (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let s1 ← Zig.allocStack 10 2
  let e ← ((do
    let i1 ← pure (← get).a
    Zig.store (α := Vector (BitVec 16) 5) 2 i1 (#v[(10 : BitVec 16), (11 : BitVec 16), (12 : BitVec 16), (13 : BitVec 16), (14 : BitVec 16)] : Vector (BitVec 16) 5)
    let i3 ← pure (i1)
    let i4 ← Zig.callM (Zig.ptrProject i3 (·.elem 2 p0))
    let i5 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i4)))
    let i6 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i3)))
    let i7 ← Zig.sub false i5 i6
    let i8 ← Zig.mul false i7 (100 : BitVec 64)
    let i9 ← Zig.callM (Zig.load (BitVec 16) 2 (i4.elem 2 (0 : BitVec 64)))
    let i10 ← Zig.intCast false false 64 i9 (safe := false)
    let i11 ← Zig.add false i8 i10
    pure (.ret i11)) : Zig.MM cAddDiffLocals cAddDiffExit).run' { (default : cAddDiffLocals) with a := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] cAddDiff

structure cArrayDerefLocals where
  a : Zig.Ptr
  ps : Zig.Ptr
  deriving Inhabited

inductive cArrayDerefExit where
  | ret (v : BitVec 16)

def cArrayDeref (p0 : BitVec 64) : Zig.MemM (BitVec 16) := do
  let s3 ← Zig.allocStack 16 8
  let s1 ← Zig.allocStack 6 2
  let e ← ((do
    let i1 ← pure (← get).a
    Zig.store (α := Vector (BitVec 16) 3) 2 i1 (#v[(5 : BitVec 16), (6 : BitVec 16), (7 : BitVec 16)] : Vector (BitVec 16) 3)
    let i3 ← pure (← get).ps
    let i4 ← pure i3
    let i5 ← pure (i1)
    (letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.store (α := Zig.Ptr) 8 i4 i5)
    let i7 ← Zig.callM (Zig.ptrProject i3 (·.elem 8 (1 : BitVec 64)))
    (letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.store (α := Zig.Ptr) 8 i7 Zig.Ptr.null)
    let i9 ← Zig.callM (Zig.ptrProject i3 (·.elem 8 (1 : BitVec 64)))
    let i10 ← Zig.callM ((letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.load (Zig.Ptr) 8 (i3.elem 8 (0 : BitVec 64))))
    let i11 ← Zig.callM (Zig.ptrProject i10 (·.elem 2 p0))
    (letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.store (α := Zig.Ptr) 8 i9 i11)
    let i13 ← Zig.callM ((letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.load (Zig.Ptr) 8 (i3.elem 8 (0 : BitVec 64))))
    let i14 ← Zig.callM (do pure (!(← Zig.ptrIsNull i13)))
    let i15 ← pure (if i14 then 1 else 0 : BitVec 1)
    let i16 ← Zig.intCast false false 16 i15 (safe := false)
    let i17 ← Zig.mul false i16 (100 : BitVec 16)
    let i18 ← Zig.callM ((letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.load (Zig.Ptr) 8 (i3.elem 8 (1 : BitVec 64))))
    let i19 ← Zig.callM (Zig.load (BitVec 16) 2 (i18.elem 2 (0 : BitVec 64)))
    let i20 ← Zig.add false i17 i19
    pure (.ret i20)) : Zig.MM cArrayDerefLocals cArrayDerefExit).run' { (default : cArrayDerefLocals) with ps := s3, a := s1 }
  Zig.free s1
  Zig.free s3
  match e with
  | .ret v => pure v

attribute [zig_run] cArrayDeref

structure cCompareLocals where
  r : BitVec 8
  deriving Inhabited

inductive cCompareExit where
  | ret (v : BitVec 8)
  | br6
  | br14
  | br22

def cCompare (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (BitVec 8) := do
  let e ← ((do
    let i2 ← Zig.callM (Zig.ptrFromAddrNullable (p0).toNat)
    let i3 ← Zig.callM (Zig.ptrFromAddrNullable (p1).toNat)
    modify (fun s => { s with r := (0 : BitVec 8) })
    match ← ((do
      let i7 ← Zig.callM (Zig.ptrEqAddr i2 i3)
      if i7 then (do
        let i9 ← pure ((← get).r)
        let i10 ← pure (i9 ||| (1 : BitVec 8))
        modify (fun s => { s with r := i10 })
        pure .br6)
      else (do
        pure .br6)) : Zig.MM cCompareLocals cCompareExit) with
    | .br6 => (do
      match ← ((do
        let i15 ← Zig.callM (Zig.ptrLt i2 i3)
        if i15 then (do
          let i17 ← pure ((← get).r)
          let i18 ← pure (i17 ||| (2 : BitVec 8))
          modify (fun s => { s with r := i18 })
          pure .br14)
        else (do
          pure .br14)) : Zig.MM cCompareLocals cCompareExit) with
      | .br14 => (do
        match ← ((do
          let i23 ← Zig.callM (Zig.ptrIsNull i3)
          if i23 then (do
            let i25 ← pure ((← get).r)
            let i26 ← pure (i25 ||| (4 : BitVec 8))
            modify (fun s => { s with r := i26 })
            pure .br22)
          else (do
            pure .br22)) : Zig.MM cCompareLocals cCompareExit) with
        | .br22 => (do
          let i30 ← pure ((← get).r)
          pure (.ret i30))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM cCompareLocals cCompareExit).run' (default : cCompareLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] cCompare

structure cDerefLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive cDerefExit where
  | ret (v : BitVec 32)

def cDeref (p0 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let s1 ← Zig.allocStack 12 4
  let e ← ((do
    let i1 ← pure (← get).v
    let i2 ← pure i1
    Zig.store (α := BitVec 32) 4 i2 p0
    let i4 ← Zig.callM (Zig.ptrProject i1 (·.elem 4 (1 : BitVec 64)))
    let i5 ← pure (Zig.addWrap p0 (1 : BitVec 32))
    Zig.store (α := BitVec 32) 4 i4 i5
    let i7 ← Zig.callM (Zig.ptrProject i1 (·.elem 4 (2 : BitVec 64)))
    let i8 ← pure (Zig.addWrap p0 (2 : BitVec 32))
    Zig.store (α := BitVec 32) 4 i7 i8
    let i10 ← pure (i1)
    let i11 ← Zig.callM (Zig.ptrProject i10 (·.elem 4 (1 : BitVec 64)))
    let i12 ← Zig.load (BitVec 32) 4 i11
    let i13 ← pure (Zig.addWrap i12 (10 : BitVec 32))
    Zig.store (α := BitVec 32) 4 i11 i13
    let i15 ← Zig.callM (Zig.load (BitVec 32) 4 (i10.elem 4 (2 : BitVec 64)))
    let i16 ← Zig.callM (Zig.load (BitVec 32) 4 (i10.elem 4 (1 : BitVec 64)))
    let i17 ← pure (i15 ^^^ i16)
    Zig.store (α := BitVec 32) 4 i10 i17
    let i19 ← Zig.callM (Zig.load (BitVec 32) 4 (i1.elem 4 (0 : BitVec 64)))
    let i20 ← Zig.callM (Zig.load (BitVec 32) 4 (i1.elem 4 (1 : BitVec 64)))
    let i21 ← pure (Zig.addWrap i19 i20)
    pure (.ret i21)) : Zig.MM cDerefLocals cDerefExit).run' { (default : cDerefLocals) with v := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] cDeref

structure cFromOptionalLocals where
  deriving Inhabited

inductive cFromOptionalExit where
  | ret (v : BitVec 64)
  | br2 (v : Option (Zig.Ptr))

def cFromOptional (p0 : Bool) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    match ← ((do
      if p0 then (do
        let i4 ← Zig.callM (Zig.optPtrFromAddr (p1).toNat)
        pure (.br2 i4))
      else (do
        pure (.br2 none))) : Zig.MM cFromOptionalLocals cFromOptionalExit) with
    | .br2 v2 => (do
      let i7 ← pure (Zig.ptrOfOptional v2)
      let i8 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i7)))
      pure (.ret i8))
    | e => pure e) : Zig.MM cFromOptionalLocals cFromOptionalExit).run' (default : cFromOptionalLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] cFromOptional

structure cIsNullLocals where
  deriving Inhabited

inductive cIsNullExit where
  | ret (v : Bool)

def cIsNull (p0 : BitVec 64) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrFromAddrNullable (p0).toNat)
    let i2 ← Zig.callM (Zig.ptrIsNull i1)
    pure (.ret i2)) : Zig.MM cIsNullLocals cIsNullExit).run' (default : cIsNullLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] cIsNull

structure cStoredLocals where
  b : CBox
  deriving Inhabited

inductive cStoredExit where
  | ret (v : BitVec 64)

def cStored (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i3 ← Zig.callM (Zig.ptrFromAddrNullable (p0).toNat)
    modify (fun s => { s with b := { s.b with p := i3 } })
    modify (fun s => { s with b := { s.b with n := (7 : BitVec 32) } })
    let i8 ← pure (((← get).b).n)
    let i9 ← Zig.add false i8 (1 : BitVec 32)
    modify (fun s => { s with b := { s.b with n := i9 } })
    let i11 ← pure ((← get).b)
    let i12 ← pure ((i11).p)
    let i13 ← Zig.callM (Zig.ptrIsNull i12)
    let i14 ← pure (if i13 then 1 else 0 : BitVec 1)
    let i15 ← Zig.intCast false false 64 i14 (safe := false)
    let i16 ← Zig.mul false i15 (100 : BitVec 64)
    let i17 ← Zig.add false (16000 : BitVec 64) i16
    let i18 ← pure ((← get).b)
    let i19 ← pure ((i18).n)
    let i20 ← Zig.intCast false false 64 i19 (safe := false)
    let i21 ← Zig.add false i17 i20
    pure (.ret i21)) : Zig.MM cStoredLocals cStoredExit).run' (default : cStoredLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] cStored

structure cSubDiffLocals where
  a : Zig.Ptr
  deriving Inhabited

inductive cSubDiffExit where
  | ret (v : BitVec 64)
  | br10 (v : BitVec 32)

def cSubDiff (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let s1 ← Zig.allocStack 16 4
  let e ← ((do
    let i1 ← pure (← get).a
    Zig.store (α := Vector (BitVec 32) 4) 4 i1 (#v[(20 : BitVec 32), (21 : BitVec 32), (22 : BitVec 32), (23 : BitVec 32)] : Vector (BitVec 32) 4)
    let i3 ← pure (i1)
    let i4 ← Zig.callM (Zig.ptrProject i3 (·.elem 4 (4 : BitVec 64)))
    let i5 ← Zig.callM (Zig.ptrProject i4 (·.elemSub 4 p0))
    let i6 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i4)))
    let i7 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i5)))
    let i8 ← Zig.sub false i6 i7
    let i9 ← Zig.mul false i8 (100 : BitVec 64)
    match ← ((do
      let i11 ← pure (p0)
      let i12 ← pure (i11 == (0 : BitVec 64))
      if i12 then (do
        pure (.br10 (0 : BitVec 32)))
      else (do
        let i15 ← Zig.callM (Zig.load (BitVec 32) 4 (i5.elem 4 (0 : BitVec 64)))
        pure (.br10 i15))) : Zig.MM cSubDiffLocals cSubDiffExit) with
    | .br10 v10 => (do
      let i17 ← Zig.intCast false false 64 v10 (safe := false)
      let i18 ← Zig.add false i9 i17
      pure (.ret i18))
    | e => pure e) : Zig.MM cSubDiffLocals cSubDiffExit).run' { (default : cSubDiffLocals) with a := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] cSubDiff

structure cToOptionalLocals where
  deriving Inhabited

inductive cToOptionalExit where
  | ret (v : BitVec 64)
  | br3 (v : BitVec 64)

def cToOptional (p0 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrFromAddrNullable (p0).toNat)
    let i2 ← Zig.callM (Zig.ptrToOptional i1)
    match ← ((do
      let i4 ← pure ((i2).isSome)
      if i4 then (do
        let i6 ← Zig.optPayload i2
        let i7 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i6)))
        pure (.br3 i7))
      else (do
        pure (.br3 (18446744073709551615 : BitVec 64)))) : Zig.MM cToOptionalLocals cToOptionalExit) with
    | .br3 v3 => (do
      pure (.ret v3))
    | e => pure e) : Zig.MM cToOptionalLocals cToOptionalExit).run' (default : cToOptionalLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] cToOptional

structure cUnwrapLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive cUnwrapExit where
  | ret (v : BitVec 16)
  | br6

def cUnwrap (p0 : BitVec 16) : Zig.MemM (BitVec 16) := do
  let s1 ← Zig.allocStack 2 2
  let e ← ((do
    let i1 ← pure (← get).v
    Zig.store (α := BitVec 16) 2 i1 p0
    let i3 ← pure (i1)
    let i4 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i3)))
    let i5 ← pure (i4 != (0 : BitVec 64))
    match ← ((do
      if i5 then (do
        pure .br6)
      else (do
        throw .panic)) : Zig.MM cUnwrapLocals cUnwrapExit) with
    | .br6 => (do
      let i11 ← Zig.callM (Zig.ptrRequireNonNull i3)
      let i12 ← Zig.load (BitVec 16) 2 i11
      let i13 ← pure (Zig.addWrap i12 (1 : BitVec 16))
      pure (.ret i13))
    | e => pure e) : Zig.MM cUnwrapLocals cUnwrapExit).run' { (default : cUnwrapLocals) with v := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] cUnwrap

structure cWordIsNullLocals where
  deriving Inhabited

inductive cWordIsNullExit where
  | ret (v : Bool)
  | br3

def cWordIsNull (p0 : BitVec 64) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← pure (p0 &&& (3 : BitVec 64))
    let i2 ← pure (i1 == (0 : BitVec 64))
    match ← ((do
      if i2 then (do
        pure .br3)
      else (do
        throw .panic)) : Zig.MM cWordIsNullLocals cWordIsNullExit) with
    | .br3 => (do
      let i8 ← Zig.callM (Zig.checkAddr 4 false (p0).toNat >>= fun _ => Zig.ptrFromAddrNullable (p0).toNat)
      let i9 ← Zig.callM (Zig.ptrIsNull i8)
      pure (.ret i9))
    | e => pure e) : Zig.MM cWordIsNullLocals cWordIsNullExit).run' (default : cWordIsNullLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] cWordIsNull

structure cZeroedIsNullLocals where
  p : Zig.Ptr
  deriving Inhabited

inductive cZeroedIsNullExit where
  | ret (v : Bool)

def cZeroedIsNull  : Zig.MemM (Bool) := do
  let s0 ← Zig.allocStack 8 8
  let e ← ((do
    let i0 ← pure (← get).p
    (letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.storeUndef (Zig.Ptr) 8 i0)
    let i2 ← pure (i0)
    Zig.callM (Zig.memset (α := BitVec 8) 1 i2 (8 : BitVec 64) (some (0 : BitVec 8)))
    let i4 ← (letI : Zig.Enc (Zig.Ptr) := Zig.nullablePtrEnc; Zig.load (Zig.Ptr) 8 i0)
    let i5 ← Zig.callM (Zig.ptrIsNull i4)
    pure (.ret i5)) : Zig.MM cZeroedIsNullLocals cZeroedIsNullExit).run' { (default : cZeroedIsNullLocals) with p := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v

attribute [zig_run] cZeroedIsNull

structure optAddrLocals where
  deriving Inhabited

inductive optAddrExit where
  | ret (v : BitVec 64)
  | br6
  | br2 (v : Option (Zig.Ptr))

def optAddr (p0 : Bool) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    match ← ((do
      if p0 then (do
        let i4 ← pure (p1 &&& (1 : BitVec 64))
        let i5 ← pure (i4 == (0 : BitVec 64))
        match ← ((do
          if i5 then (do
            pure .br6)
          else (do
            throw .panic)) : Zig.MM optAddrLocals optAddrExit) with
        | .br6 => (do
          let i11 ← Zig.callM (Zig.checkAddr 2 false (p1).toNat >>= fun _ => Zig.optPtrFromAddr (p1).toNat)
          pure (.br2 i11))
        | e => pure e)
      else (do
        pure (.br2 none))) : Zig.MM optAddrLocals optAddrExit) with
    | .br2 v2 => (do
      let i14 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.optPtrAddr v2)))
      pure (.ret i14))
    | e => pure e) : Zig.MM optAddrLocals optAddrExit).run' (default : optAddrLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] optAddr

end PointerWidth.CPtrs.V0_14_1.X64