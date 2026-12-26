-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace Items

structure Node where
  next : Option (Zig.Ptr)
  val : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Node :=
  Zig.Enc.record 16 8 (fun (v : Node) => (v.next, v.val)) (fun t => ({ next := t.1, val := t.2 } : Node)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (BitVec 32))))

structure Job where
  cell : Zig.Ptr
  «by» : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Job :=
  Zig.Enc.record 16 8 (fun (v : Job) => (v.cell, v.«by»)) (fun t => ({ cell := t.1, «by» := t.2 } : Job)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (BitVec 32))))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure addLocals where
  deriving Inhabited

inductive addExit where
  | ret

def add (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← Zig.load (BitVec 32) 4 p0
    let i3 ← pure (Zig.addWrap i2 p1)
    let _i4 ← Zig.store (α := BitVec 32) 4 p0 i3
    pure .ret) : Zig.MM addLocals addExit).run' (default : addLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] add

structure addEachLocals where
  local3 : BitVec 64
  deriving Inhabited

inductive addEachExit where
  | ret
  | br12
  | br9
  | rep10

def addEach.again10 : addEachExit → Bool
  | .rep10 => true
  | _ => false

def addEach.loop10 (p2 : BitVec 32) (i7 : Zig.Slice) (i8 : BitVec 64) : Zig.MM addEachLocals addEachExit := do
  Zig.callM Zig.tick
  let i11 ← pure ((← get).local3)
  match ← ((do
    let i13 ← pure (i11)
    let i14 ← pure (i8)
    let i15 ← pure (Zig.lt false i13 i14)
    if i15 then (do
      let i17 ← Zig.callM (Zig.checkIndex i7.len i11 >>= fun _ => Zig.load (Zig.Ptr) 8 (i7.ptr.elem 8 i11))
      let _i18 ← Zig.callM (add i17 p2)
      pure .br12)
    else (do
      pure .br9)) : Zig.MM addEachLocals addEachExit) with
  | .br12 => (do
    let i21 ← Zig.add false i11 (1 : BitVec 64) (safe := false)
    let _i22 ← modify (fun s => { s with local3 := i21 })
    pure .rep10)
  | e => pure e

def addEach (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 64) })
    let i5 ← pure p0
    let i6 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i7 ← pure (⟨i5, i6⟩ : Zig.Slice)
    let i8 ← pure i7.len
    match ← ((do
      Zig.loop (addEach.loop10 p2 i7 i8) addEach.again10) : Zig.MM addEachLocals addEachExit) with
    | .br9 => (do
      pure .ret)
    | e => pure e) : Zig.MM addEachLocals addEachExit).run' (default : addEachLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] addEach.loop10 addEach

structure addFourLocals where
  local2 : BitVec 64
  deriving Inhabited

inductive addFourExit where
  | ret
  | br7
  | br4
  | rep5

def addFour.again5 : addFourExit → Bool
  | .rep5 => true
  | _ => false

def addFour.loop5 (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MM addFourLocals addFourExit := do
  Zig.callM Zig.tick
  let i6 ← pure ((← get).local2)
  match ← ((do
    let i8 ← pure (i6)
    let i9 ← pure (Zig.lt false i8 (4 : BitVec 64))
    if i9 then (do
      let i11 ← Zig.callM (Zig.checkIndex (4 : BitVec 64) i6 >>= fun _ => Zig.load (Zig.Ptr) 8 (p0.elem 8 i6))
      let _i12 ← Zig.callM (add i11 p1)
      pure .br7)
    else (do
      pure .br4)) : Zig.MM addFourLocals addFourExit) with
  | .br7 => (do
    let i15 ← Zig.add false i6 (1 : BitVec 64) (safe := false)
    let _i16 ← modify (fun s => { s with local2 := i15 })
    pure .rep5)
  | e => pure e

def addFour (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local2 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (addFour.loop5 p0 p1) addFour.again5) : Zig.MM addFourLocals addFourExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.MM addFourLocals addFourExit).run' (default : addFourLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] addFour.loop5 addFour

structure addHalfLocals where
  n : BitVec 64
  i : BitVec 64
  deriving Inhabited

inductive addHalfExit where
  | ret
  | br9
  | br7
  | rep8

def addHalf.again8 : addHalfExit → Bool
  | .rep8 => true
  | _ => false

def addHalf.loop8 (p0 : Zig.Ptr) (p2 : BitVec 32) : Zig.MM addHalfLocals addHalfExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i10 ← pure ((← get).i)
    let i11 ← pure ((← get).n)
    let i12 ← pure (i10)
    let i13 ← pure (i11)
    let i14 ← pure (Zig.lt false i12 i13)
    if i14 then (do
      let i16 ← pure ((← get).i)
      let i17 ← Zig.callM (Zig.load (Zig.Ptr) 8 (p0.elem 8 i16))
      let _i18 ← Zig.callM (add i17 p2)
      let i19 ← pure ((← get).n)
      let i20 ← Zig.sub false i19 (1 : BitVec 64)
      let _i21 ← modify (fun s => { s with n := i20 })
      let i22 ← pure ((← get).i)
      let i23 ← Zig.add false i22 (1 : BitVec 64)
      let _i24 ← modify (fun s => { s with i := i23 })
      pure .br9)
    else (do
      pure .br7)) : Zig.MM addHalfLocals addHalfExit) with
  | .br9 => (do
    pure .rep8)
  | e => pure e

def addHalf (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with n := p1 })
    let _i6 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (addHalf.loop8 p0 p2) addHalf.again8) : Zig.MM addHalfLocals addHalfExit) with
    | .br7 => (do
      pure .ret)
    | e => pure e) : Zig.MM addHalfLocals addHalfExit).run' (default : addHalfLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] addHalf.loop8 addHalf

structure addPairsLocals where
  local3 : BitVec 64
  deriving Inhabited

inductive addPairsExit where
  | ret
  | br14
  | br22
  | br19
  | rep20

def addPairs.again20 : addPairsExit → Bool
  | .rep20 => true
  | _ => false

def addPairs.loop20 (i7 : Zig.Slice) (i10 : Zig.Slice) (i11 : BitVec 64) : Zig.MM addPairsLocals addPairsExit := do
  Zig.callM Zig.tick
  let i21 ← pure ((← get).local3)
  match ← ((do
    let i23 ← pure (i21)
    let i24 ← pure (i11)
    let i25 ← pure (Zig.lt false i23 i24)
    if i25 then (do
      let i27 ← Zig.callM (Zig.checkIndex i7.len i21 >>= fun _ => Zig.load (Zig.Ptr) 8 (i7.ptr.elem 8 i21))
      let i28 ← Zig.callM (Zig.checkIndex i10.len i21 >>= fun _ => Zig.load (BitVec 32) 4 (i10.ptr.elem 4 i21))
      let _i29 ← Zig.callM (add i27 i28)
      pure .br22)
    else (do
      pure .br19)) : Zig.MM addPairsLocals addPairsExit) with
  | .br22 => (do
    let i32 ← Zig.add false i21 (1 : BitVec 64) (safe := false)
    let _i33 ← modify (fun s => { s with local3 := i32 })
    pure .rep20)
  | e => pure e

def addPairs (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 64) })
    let i5 ← pure p0
    let i6 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i7 ← pure (⟨i5, i6⟩ : Zig.Slice)
    let i8 ← pure p1
    let i9 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i10 ← pure (⟨i8, i9⟩ : Zig.Slice)
    let i11 ← pure i7.len
    let i12 ← pure i10.len
    let i13 ← pure (i11 == i12)
    match ← ((do
      if i13 then (do
        pure .br14)
      else (do
        throw (.site addPairsLocals 17 .panic))) : Zig.MM addPairsLocals addPairsExit) with
    | .br14 => (do
      match ← ((do
        Zig.loop (addPairs.loop20 i7 i10 i11) addPairs.again20) : Zig.MM addPairsLocals addPairsExit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.MM addPairsLocals addPairsExit).run' (default : addPairsLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] addPairs.loop20 addPairs

structure addUntilLocals where
  local3 : BitVec 64
  deriving Inhabited

inductive addUntilExit where
  | ret
  | br18
  | br12
  | br9
  | rep10

def addUntil.again10 : addUntilExit → Bool
  | .rep10 => true
  | _ => false

def addUntil.loop10 (p2 : BitVec 32) (i7 : Zig.Slice) (i8 : BitVec 64) : Zig.MM addUntilLocals addUntilExit := do
  Zig.callM Zig.tick
  let i11 ← pure ((← get).local3)
  match ← ((do
    let i13 ← pure (i11)
    let i14 ← pure (i8)
    let i15 ← pure (Zig.lt false i13 i14)
    if i15 then (do
      let i17 ← Zig.callM (Zig.checkIndex i7.len i11 >>= fun _ => Zig.load (Zig.Ptr) 8 (i7.ptr.elem 8 i11))
      match ← ((do
        let i19 ← Zig.load (BitVec 32) 4 i17
        let i20 ← pure (i19 == (0 : BitVec 32))
        if i20 then (do
          pure .ret)
        else (do
          pure .br18)) : Zig.MM addUntilLocals addUntilExit) with
      | .br18 => (do
        let _i24 ← Zig.callM (add i17 p2)
        pure .br12)
      | e => pure e)
    else (do
      pure .br9)) : Zig.MM addUntilLocals addUntilExit) with
  | .br12 => (do
    let i27 ← Zig.add false i11 (1 : BitVec 64) (safe := false)
    let _i28 ← modify (fun s => { s with local3 := i27 })
    pure .rep10)
  | e => pure e

def addUntil (p0 : Zig.Ptr) (p1 : BitVec 64) (p2 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 64) })
    let i5 ← pure p0
    let i6 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i7 ← pure (⟨i5, i6⟩ : Zig.Slice)
    let i8 ← pure i7.len
    match ← ((do
      Zig.loop (addUntil.loop10 p2 i7 i8) addUntil.again10) : Zig.MM addUntilLocals addUntilExit) with
    | .br9 => (do
      pure .ret)
    | e => pure e) : Zig.MM addUntilLocals addUntilExit).run' (default : addUntilLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] addUntil.loop10 addUntil

structure clearEachLocals where
  local2 : BitVec 64
  it : Option (Zig.Ptr)
  deriving Inhabited

inductive clearEachExit where
  | ret
  | br21
  | br19
  | br11
  | br8
  | rep20
  | rep9

def clearEach.again20 : clearEachExit → Bool
  | .rep20 => true
  | _ => false

def clearEach.again9 : clearEachExit → Bool
  | .rep9 => true
  | _ => false

def clearEach.loop20  : Zig.MM clearEachLocals clearEachExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i22 ← pure ((← get).it)
    let i23 ← Zig.callR (Zig.optPtrIsSome i22)
    if i23 then (do
      let i25 ← Zig.optPayload i22
      let i26 ← Zig.callM (Zig.ptrProject i25 (·.add 8))
      let _i27 ← Zig.store (α := BitVec 32) 4 i26 (0 : BitVec 32)
      let i28 ← pure i25
      let i29 ← Zig.load (Option (Zig.Ptr)) 8 i28
      let _i30 ← modify (fun s => { s with it := i29 })
      pure .br21)
    else (do
      pure .br19)) : Zig.MM clearEachLocals clearEachExit) with
  | .br21 => (do
    pure .rep20)
  | e => pure e

def clearEach.loop9 (i6 : Zig.Slice) (i7 : BitVec 64) : Zig.MM clearEachLocals clearEachExit := do
  Zig.callM Zig.tick
  let i10 ← pure ((← get).local2)
  match ← ((do
    let i12 ← pure (i10)
    let i13 ← pure (i7)
    let i14 ← pure (Zig.lt false i12 i13)
    if i14 then (do
      let i16 ← Zig.callM (Zig.checkIndex i6.len i10 >>= fun _ => Zig.load (Option (Zig.Ptr)) 8 (i6.ptr.elem 8 i10))
      let _i18 ← modify (fun s => { s with it := i16 })
      match ← ((do
        Zig.loop (clearEach.loop20 ) clearEach.again20) : Zig.MM clearEachLocals clearEachExit) with
      | .br19 => (do
        pure .br11)
      | e => pure e)
    else (do
      pure .br8)) : Zig.MM clearEachLocals clearEachExit) with
  | .br11 => (do
    let i36 ← Zig.add false i10 (1 : BitVec 64) (safe := false)
    let _i37 ← modify (fun s => { s with local2 := i36 })
    pure .rep9)
  | e => pure e

def clearEach (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local2 := (0 : BitVec 64) })
    let i4 ← pure p0
    let i5 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i6 ← pure (⟨i4, i5⟩ : Zig.Slice)
    let i7 ← pure i6.len
    match ← ((do
      Zig.loop (clearEach.loop9 i6 i7) clearEach.again9) : Zig.MM clearEachLocals clearEachExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM clearEachLocals clearEachExit).run' (default : clearEachLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] clearEach.loop20 clearEach.loop9 clearEach

structure halveLocals where
  deriving Inhabited

inductive halveExit where
  | ret

def halve (p0 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let i1 ← Zig.load (BitVec 32) 4 p0
    let i2 ← Zig.divTrunc false i1 (2 : BitVec 32)
    let _i3 ← Zig.store (α := BitVec 32) 4 p0 i2
    pure .ret) : Zig.MM halveLocals halveExit).run' (default : halveLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] halve

structure needLocals where
  deriving Inhabited

inductive needExit where
  | ret
  | br1

def need (p0 : BitVec 32) : Zig.Result (Unit) := do
  let e ← ((do
    match ← ((do
      let i2 ← pure (p0 == (0 : BitVec 32))
      if i2 then (do
        throw (.site needLocals 4 .unreachable))
      else (do
        pure .br1)) : Zig.M needLocals needExit) with
    | .br1 => (do
      pure .ret)
    | e => pure e) : Zig.M needLocals needExit).run' (default : needLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] need

structure needEachLocals where
  local2 : BitVec 64
  deriving Inhabited

inductive needEachExit where
  | ret
  | br11
  | br8
  | rep9

def needEach.again9 : needEachExit → Bool
  | .rep9 => true
  | _ => false

def needEach.loop9 (i6 : Zig.Slice) (i7 : BitVec 64) : Zig.MM needEachLocals needEachExit := do
  Zig.callM Zig.tick
  let i10 ← pure ((← get).local2)
  match ← ((do
    let i12 ← pure (i10)
    let i13 ← pure (i7)
    let i14 ← pure (Zig.lt false i12 i13)
    if i14 then (do
      let i16 ← Zig.callM (Zig.checkIndex i6.len i10 >>= fun _ => Zig.load (BitVec 32) 4 (i6.ptr.elem 4 i10))
      let _i17 ← Zig.callR (need i16)
      pure .br11)
    else (do
      pure .br8)) : Zig.MM needEachLocals needEachExit) with
  | .br11 => (do
    let i20 ← Zig.add false i10 (1 : BitVec 64) (safe := false)
    let _i21 ← modify (fun s => { s with local2 := i20 })
    pure .rep9)
  | e => pure e

def needEach (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local2 := (0 : BitVec 64) })
    let i4 ← pure p0
    let i5 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i6 ← pure (⟨i4, i5⟩ : Zig.Slice)
    let i7 ← pure i6.len
    match ← ((do
      Zig.loop (needEach.loop9 i6 i7) needEach.again9) : Zig.MM needEachLocals needEachExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM needEachLocals needEachExit).run' (default : needEachLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] needEach.loop9 needEach

structure withinLocals where
  deriving Inhabited

inductive withinExit where
  | ret (v : Bool)

def within (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Bool) := do
  let e ← ((do
    let i2 ← Zig.load (BitVec 32) 4 p0
    let i3 ← pure (Zig.le false p1 i2)
    pure (.ret i3)) : Zig.MM withinLocals withinExit).run' (default : withinLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] within

structure probeLocals where
  local3 : BitVec 64
  deriving Inhabited

inductive probeExit where
  | ret
  | br12
  | br9
  | rep10

def probe.again10 : probeExit → Bool
  | .rep10 => true
  | _ => false

def probe.loop10 (p0 : Zig.Ptr) (i7 : Zig.Slice) (i8 : BitVec 64) : Zig.MM probeLocals probeExit := do
  Zig.callM Zig.tick
  let i11 ← pure ((← get).local3)
  match ← ((do
    let i13 ← pure (i11)
    let i14 ← pure (i8)
    let i15 ← pure (Zig.lt false i13 i14)
    if i15 then (do
      let i17 ← Zig.callM (Zig.checkIndex i7.len i11 >>= fun _ => Zig.load (BitVec 32) 4 (i7.ptr.elem 4 i11))
      let _i18 ← Zig.callM (within p0 i17)
      pure .br12)
    else (do
      pure .br9)) : Zig.MM probeLocals probeExit) with
  | .br12 => (do
    let i21 ← Zig.add false i11 (1 : BitVec 64) (safe := false)
    let _i22 ← modify (fun s => { s with local3 := i21 })
    pure .rep10)
  | e => pure e

def probe (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 64) })
    let i5 ← pure p1
    let i6 ← Zig.sub false p2 (0 : BitVec 64) (safe := false)
    let i7 ← pure (⟨i5, i6⟩ : Zig.Slice)
    let i8 ← pure i7.len
    match ← ((do
      Zig.loop (probe.loop10 p0 i7 i8) probe.again10) : Zig.MM probeLocals probeExit) with
    | .br9 => (do
      pure .ret)
    | e => pure e) : Zig.MM probeLocals probeExit).run' (default : probeLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] probe.loop10 probe

structure putLocals where
  deriving Inhabited

inductive putExit where
  | ret

def put (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← Zig.store (α := BitVec 64) 8 p0 p1
    pure .ret) : Zig.MM putLocals putExit).run' (default : putLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] put

structure putPlaceLocals where
  local2 : BitVec 64
  deriving Inhabited

inductive putPlaceExit where
  | ret
  | br11
  | br8
  | rep9

def putPlace.again9 : putPlaceExit → Bool
  | .rep9 => true
  | _ => false

def putPlace.loop9 (i6 : Zig.Slice) (i7 : BitVec 64) : Zig.MM putPlaceLocals putPlaceExit := do
  Zig.callM Zig.tick
  let i10 ← pure ((← get).local2)
  match ← ((do
    let i12 ← pure (i10)
    let i13 ← pure (i7)
    let i14 ← pure (Zig.lt false i12 i13)
    if i14 then (do
      let i16 ← Zig.callM (Zig.checkIndex i6.len i10 >>= fun _ => Zig.load (Zig.Ptr) 8 (i6.ptr.elem 8 i10))
      let _i17 ← Zig.callM (put i16 i10)
      pure .br11)
    else (do
      pure .br8)) : Zig.MM putPlaceLocals putPlaceExit) with
  | .br11 => (do
    let i20 ← Zig.add false i10 (1 : BitVec 64) (safe := false)
    let _i21 ← modify (fun s => { s with local2 := i20 })
    pure .rep9)
  | e => pure e

def putPlace (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local2 := (0 : BitVec 64) })
    let i4 ← pure p0
    let i5 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i6 ← pure (⟨i4, i5⟩ : Zig.Slice)
    let i7 ← pure i6.len
    match ← ((do
      Zig.loop (putPlace.loop9 i6 i7) putPlace.again9) : Zig.MM putPlaceLocals putPlaceExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM putPlaceLocals putPlaceExit).run' (default : putPlaceLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] putPlace.loop9 putPlace

structure runJobsLocals where
  local2 : BitVec 64
  deriving Inhabited

inductive runJobsExit where
  | ret
  | br11
  | br8
  | rep9

def runJobs.again9 : runJobsExit → Bool
  | .rep9 => true
  | _ => false

def runJobs.loop9 (i6 : Zig.Slice) (i7 : BitVec 64) : Zig.MM runJobsLocals runJobsExit := do
  Zig.callM Zig.tick
  let i10 ← pure ((← get).local2)
  match ← ((do
    let i12 ← pure (i10)
    let i13 ← pure (i7)
    let i14 ← pure (Zig.lt false i12 i13)
    if i14 then (do
      let i16 ← Zig.callM (Zig.checkIndex i6.len i10 >>= fun _ => Zig.load (Job) 8 (i6.ptr.elem 16 i10))
      let i17 ← pure ((i16).cell)
      let i18 ← pure ((i16).«by»)
      let _i19 ← Zig.callM (add i17 i18)
      let i20 ← pure ((i16).cell)
      let _i21 ← Zig.callM (halve i20)
      pure .br11)
    else (do
      pure .br8)) : Zig.MM runJobsLocals runJobsExit) with
  | .br11 => (do
    let i24 ← Zig.add false i10 (1 : BitVec 64) (safe := false)
    let _i25 ← modify (fun s => { s with local2 := i24 })
    pure .rep9)
  | e => pure e

def runJobs (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local2 := (0 : BitVec 64) })
    let i4 ← pure p0
    let i5 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i6 ← pure (⟨i4, i5⟩ : Zig.Slice)
    let i7 ← pure i6.len
    match ← ((do
      Zig.loop (runJobs.loop9 i6 i7) runJobs.again9) : Zig.MM runJobsLocals runJobsExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM runJobsLocals runJobsExit).run' (default : runJobsLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] runJobs.loop9 runJobs

end Items