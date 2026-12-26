-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace Indexed

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure addBlockLocals where
  local2 : BitVec 64
  deriving Inhabited

inductive addBlockExit where
  | ret
  | br7
  | br4
  | rep5

def addBlock.again5 : addBlockExit → Bool
  | .rep5 => true
  | _ => false

def addBlock.loop5 (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MM addBlockLocals addBlockExit := do
  Zig.callM Zig.tick
  let i6 ← pure ((← get).local2)
  match ← ((do
    let i8 ← pure (i6)
    let i9 ← pure (Zig.lt false i8 (8 : BitVec 64))
    if i9 then (do
      let i11 ← Zig.callM (Zig.checkIndex (8 : BitVec 64) i6) >>= fun _ => Zig.callM (Zig.ptrProject p0 (·.elem 4 i6))
      let i12 ← Zig.callM (Zig.checkIndex (8 : BitVec 64) i6 >>= fun _ => Zig.load (BitVec 32) 4 (p1.elem 4 i6))
      let i13 ← Zig.load (BitVec 32) 4 i11
      let i14 ← pure (Zig.addWrap i13 i12)
      let _i15 ← Zig.store (α := BitVec 32) 4 i11 i14
      pure .br7)
    else (do
      pure .br4)) : Zig.MM addBlockLocals addBlockExit) with
  | .br7 => (do
    let i18 ← Zig.add false i6 (1 : BitVec 64) (safe := false)
    let _i19 ← modify (fun s => { s with local2 := i18 })
    pure .rep5)
  | e => pure e

def addBlock (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local2 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (addBlock.loop5 p0 p1) addBlock.again5) : Zig.MM addBlockLocals addBlockExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.MM addBlockLocals addBlockExit).run' (default : addBlockLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] addBlock.loop5 addBlock

structure addIntoLocals where
  local3 : BitVec 64
  deriving Inhabited

inductive addIntoExit where
  | ret
  | br14
  | br22
  | br19
  | rep20

def addInto.again20 : addIntoExit → Bool
  | .rep20 => true
  | _ => false

def addInto.loop20 (i7 : Zig.Slice) (i10 : Zig.Slice) (i11 : BitVec 64) : Zig.MM addIntoLocals addIntoExit := do
  Zig.callM Zig.tick
  let i21 ← pure ((← get).local3)
  match ← ((do
    let i23 ← pure (i21)
    let i24 ← pure (i11)
    let i25 ← pure (Zig.lt false i23 i24)
    if i25 then (do
      let i27 ← Zig.callM (Zig.checkIndex i7.len i21) >>= fun _ => Zig.callM (Zig.ptrProject i7.ptr (·.elem 2 i21))
      let i28 ← Zig.callM (Zig.checkIndex i10.len i21 >>= fun _ => Zig.load (BitVec 16) 2 (i10.ptr.elem 2 i21))
      let i29 ← Zig.load (BitVec 16) 2 i27
      let i30 ← pure (Zig.addWrap i29 i28)
      let _i31 ← Zig.store (α := BitVec 16) 2 i27 i30
      pure .br22)
    else (do
      pure .br19)) : Zig.MM addIntoLocals addIntoExit) with
  | .br22 => (do
    let i34 ← Zig.add false i21 (1 : BitVec 64) (safe := false)
    let _i35 ← modify (fun s => { s with local3 := i34 })
    pure .rep20)
  | e => pure e

def addInto (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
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
        throw (.site addIntoLocals 17 .panic))) : Zig.MM addIntoLocals addIntoExit) with
    | .br14 => (do
      match ← ((do
        Zig.loop (addInto.loop20 i7 i10 i11) addInto.again20) : Zig.MM addIntoLocals addIntoExit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.MM addIntoLocals addIntoExit).run' (default : addIntoLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] addInto.loop20 addInto

structure bytesOfLocals where
  local2 : BitVec 64
  deriving Inhabited

inductive bytesOfExit where
  | ret
  | br18
  | br7
  | br4
  | rep5

def bytesOf.again5 : bytesOfExit → Bool
  | .rep5 => true
  | _ => false

def bytesOf.loop5 (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MM bytesOfLocals bytesOfExit := do
  Zig.callM Zig.tick
  let i6 ← pure ((← get).local2)
  match ← ((do
    let i8 ← pure (i6)
    let i9 ← pure (Zig.lt false i8 (8 : BitVec 64))
    if i9 then (do
      let i11 ← Zig.callM (Zig.checkIndex (8 : BitVec 64) i6 >>= fun _ => Zig.load (BitVec 32) 4 (p1.elem 4 i6))
      let i12 ← Zig.mul false (4 : BitVec 64) i6
      let i13 ← pure (p0)
      let i14 ← Zig.callM (Zig.ptrProject i13 (·.elem 1 i12))
      let i15 ← Zig.add false i12 (4 : BitVec 64) (safe := false)
      let i16 ← pure (i14)
      let i17 ← pure (Zig.le false i15 (32 : BitVec 64))
      match ← ((do
        if i17 then (do
          pure .br18)
        else (do
          throw (.site bytesOfLocals 21 .outOfBounds))) : Zig.MM bytesOfLocals bytesOfExit) with
      | .br18 => (do
        let i23 ← pure (Zig.byteSwap i11)
        let i24 ← (pure (Zig.BitCast.toLanes (n := 4) (w := 8) (i23)) : Zig.Result (Vector (BitVec 8) 4))
        let _i25 ← Zig.store (α := Vector (BitVec 8) 4) 1 i16 i24
        pure .br7)
      | e => pure e)
    else (do
      pure .br4)) : Zig.MM bytesOfLocals bytesOfExit) with
  | .br7 => (do
    let i28 ← Zig.add false i6 (1 : BitVec 64) (safe := false)
    let _i29 ← modify (fun s => { s with local2 := i28 })
    pure .rep5)
  | e => pure e

def bytesOf (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local2 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (bytesOf.loop5 p0 p1) bytesOf.again5) : Zig.MM bytesOfLocals bytesOfExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.MM bytesOfLocals bytesOfExit).run' (default : bytesOfLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] bytesOf.loop5 bytesOf

structure fibLocals where
  i : BitVec 64
  deriving Inhabited

inductive fibExit where
  | ret
  | br10
  | br8
  | rep9

def fib.again9 : fibExit → Bool
  | .rep9 => true
  | _ => false

def fib.loop9 (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MM fibLocals fibExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i11 ← pure ((← get).i)
    let i12 ← pure (i11)
    let i13 ← pure (p1)
    let i14 ← pure (Zig.lt false i12 i13)
    if i14 then (do
      let i16 ← pure ((← get).i)
      let i17 ← Zig.callM (Zig.ptrProject p0 (·.elem 8 i16))
      let i18 ← pure ((← get).i)
      let i19 ← Zig.sub false i18 (1 : BitVec 64)
      let i20 ← Zig.callM (Zig.load (BitVec 64) 8 (p0.elem 8 i19))
      let i21 ← pure ((← get).i)
      let i22 ← Zig.sub false i21 (2 : BitVec 64)
      let i23 ← Zig.callM (Zig.load (BitVec 64) 8 (p0.elem 8 i22))
      let i24 ← pure (Zig.addWrap i20 i23)
      let _i25 ← Zig.store (α := BitVec 64) 8 i17 i24
      let i26 ← pure ((← get).i)
      let i27 ← Zig.add false i26 (1 : BitVec 64)
      let _i28 ← modify (fun s => { s with i := i27 })
      pure .br10)
    else (do
      pure .br8)) : Zig.MM fibLocals fibExit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def fib (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← pure p0
    let _i3 ← Zig.store (α := BitVec 64) 8 i2 (1 : BitVec 64)
    let i4 ← Zig.callM (Zig.ptrProject p0 (·.elem 8 (1 : BitVec 64)))
    let _i5 ← Zig.store (α := BitVec 64) 8 i4 (1 : BitVec 64)
    let _i7 ← modify (fun s => { s with i := (2 : BitVec 64) })
    match ← ((do
      Zig.loop (fib.loop9 p0 p1) fib.again9) : Zig.MM fibLocals fibExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM fibLocals fibExit).run' (default : fibLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] fib.loop9 fib

structure powersLocals where
  p : BitVec 32
  local4 : BitVec 64
  deriving Inhabited

inductive powersExit where
  | ret
  | br13
  | br10
  | rep11

def powers.again11 : powersExit → Bool
  | .rep11 => true
  | _ => false

def powers.loop11 (i8 : Zig.Slice) (i9 : BitVec 64) : Zig.MM powersLocals powersExit := do
  Zig.callM Zig.tick
  let i12 ← pure ((← get).local4)
  match ← ((do
    let i14 ← pure (i12)
    let i15 ← pure (i9)
    let i16 ← pure (Zig.lt false i14 i15)
    if i16 then (do
      let i18 ← Zig.callM (Zig.checkIndex i8.len i12) >>= fun _ => Zig.callM (Zig.ptrProject i8.ptr (·.elem 4 i12))
      let i19 ← pure ((← get).p)
      let _i20 ← Zig.store (α := BitVec 32) 4 i18 i19
      let i21 ← pure ((← get).p)
      let i22 ← pure (Zig.mulWrap i21 (3 : BitVec 32))
      let _i23 ← modify (fun s => { s with p := i22 })
      pure .br13)
    else (do
      pure .br10)) : Zig.MM powersLocals powersExit) with
  | .br13 => (do
    let i26 ← Zig.add false i12 (1 : BitVec 64) (safe := false)
    let _i27 ← modify (fun s => { s with local4 := i26 })
    pure .rep11)
  | e => pure e

def powers (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with p := (1 : BitVec 32) })
    let _i5 ← modify (fun s => { s with local4 := (0 : BitVec 64) })
    let i6 ← pure p0
    let i7 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i8 ← pure (⟨i6, i7⟩ : Zig.Slice)
    let i9 ← pure i8.len
    match ← ((do
      Zig.loop (powers.loop11 i8 i9) powers.again11) : Zig.MM powersLocals powersExit) with
    | .br10 => (do
      pure .ret)
    | e => pure e) : Zig.MM powersLocals powersExit).run' (default : powersLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] powers.loop11 powers

structure shiftedLocals where
  i : BitVec 64
  deriving Inhabited

inductive shiftedExit where
  | ret
  | br6
  | br4
  | rep5

def shifted.again5 : shiftedExit → Bool
  | .rep5 => true
  | _ => false

def shifted.loop5 (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MM shiftedLocals shiftedExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure (i7)
    let i9 ← pure (p1)
    let i10 ← pure (Zig.lt false i8 i9)
    if i10 then (do
      let i12 ← pure ((← get).i)
      let i13 ← Zig.callM (Zig.ptrProject p0 (·.elem 4 i12))
      let i14 ← pure ((← get).i)
      let i15 ← pure (i14 ^^^ (1 : BitVec 64))
      let i16 ← Zig.callM (Zig.load (BitVec 32) 4 (p0.elem 4 i15))
      let _i17 ← Zig.store (α := BitVec 32) 4 i13 i16
      let i18 ← pure ((← get).i)
      let i19 ← Zig.add false i18 (1 : BitVec 64)
      let _i20 ← modify (fun s => { s with i := i19 })
      pure .br6)
    else (do
      pure .br4)) : Zig.MM shiftedLocals shiftedExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def shifted (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (shifted.loop5 p0 p1) shifted.again5) : Zig.MM shiftedLocals shiftedExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.MM shiftedLocals shiftedExit).run' (default : shiftedLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] shifted.loop5 shifted

structure sumsLocals where
  i : BitVec 64
  deriving Inhabited

inductive sumsExit where
  | ret
  | br10
  | br8
  | rep9

def sums.again9 : sumsExit → Bool
  | .rep9 => true
  | _ => false

def sums.loop9 (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MM sumsLocals sumsExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i11 ← pure ((← get).i)
    let i12 ← pure (i11)
    let i13 ← pure (p2)
    let i14 ← pure (Zig.lt false i12 i13)
    if i14 then (do
      let i16 ← pure ((← get).i)
      let i17 ← Zig.callM (Zig.ptrProject p0 (·.elem 2 i16))
      let i18 ← pure ((← get).i)
      let i19 ← Zig.sub false i18 (1 : BitVec 64)
      let i20 ← Zig.callM (Zig.load (BitVec 16) 2 (p0.elem 2 i19))
      let i21 ← pure ((← get).i)
      let i22 ← Zig.callM (Zig.load (BitVec 16) 2 (p1.elem 2 i21))
      let i23 ← pure (Zig.addWrap i20 i22)
      let _i24 ← Zig.store (α := BitVec 16) 2 i17 i23
      let i25 ← pure ((← get).i)
      let i26 ← Zig.add false i25 (1 : BitVec 64)
      let _i27 ← modify (fun s => { s with i := i26 })
      pure .br10)
    else (do
      pure .br8)) : Zig.MM sumsLocals sumsExit) with
  | .br10 => (do
    pure .rep9)
  | e => pure e

def sums (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let i3 ← pure p0
    let i4 ← Zig.callM (Zig.load (BitVec 16) 2 (p1.elem 2 (0 : BitVec 64)))
    let _i5 ← Zig.store (α := BitVec 16) 2 i3 i4
    let _i7 ← modify (fun s => { s with i := (1 : BitVec 64) })
    match ← ((do
      Zig.loop (sums.loop9 p0 p1 p2) sums.again9) : Zig.MM sumsLocals sumsExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM sumsLocals sumsExit).run' (default : sumsLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] sums.loop9 sums

structure triplesLocals where
  local2 : BitVec 64
  deriving Inhabited

inductive triplesExit where
  | ret
  | br11
  | br8
  | rep9

def triples.again9 : triplesExit → Bool
  | .rep9 => true
  | _ => false

def triples.loop9 (i6 : Zig.Slice) (i7 : BitVec 64) : Zig.MM triplesLocals triplesExit := do
  Zig.callM Zig.tick
  let i10 ← pure ((← get).local2)
  match ← ((do
    let i12 ← pure (i10)
    let i13 ← pure (i7)
    let i14 ← pure (Zig.lt false i12 i13)
    if i14 then (do
      let i16 ← Zig.callM (Zig.checkIndex i6.len i10) >>= fun _ => Zig.callM (Zig.ptrProject i6.ptr (·.elem 4 i10))
      let i17 ← pure (Zig.trunc 32 i10)
      let i18 ← pure (Zig.mulWrap i17 (3 : BitVec 32))
      let _i19 ← Zig.store (α := BitVec 32) 4 i16 i18
      pure .br11)
    else (do
      pure .br8)) : Zig.MM triplesLocals triplesExit) with
  | .br11 => (do
    let i22 ← Zig.add false i10 (1 : BitVec 64) (safe := false)
    let _i23 ← modify (fun s => { s with local2 := i22 })
    pure .rep9)
  | e => pure e

def triples (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local2 := (0 : BitVec 64) })
    let i4 ← pure p0
    let i5 ← Zig.sub false p1 (0 : BitVec 64) (safe := false)
    let i6 ← pure (⟨i4, i5⟩ : Zig.Slice)
    let i7 ← pure i6.len
    match ← ((do
      Zig.loop (triples.loop9 i6 i7) triples.again9) : Zig.MM triplesLocals triplesExit) with
    | .br8 => (do
      pure .ret)
    | e => pure e) : Zig.MM triplesLocals triplesExit).run' (default : triplesLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] triples.loop9 triples

structure twiceLocals where
  i : BitVec 64
  deriving Inhabited

inductive twiceExit where
  | ret
  | br6
  | br4
  | rep5

def twice.again5 : twiceExit → Bool
  | .rep5 => true
  | _ => false

def twice.loop5 (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MM twiceLocals twiceExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure (i7)
    let i9 ← pure (p1)
    let i10 ← pure (Zig.lt false i8 i9)
    if i10 then (do
      let i12 ← pure ((← get).i)
      let i13 ← Zig.callM (Zig.ptrProject p0 (·.elem 4 i12))
      let _i14 ← Zig.store (α := BitVec 32) 4 i13 (0 : BitVec 32)
      let i15 ← pure ((← get).i)
      let i16 ← Zig.callM (Zig.ptrProject p0 (·.elem 4 i15))
      let _i17 ← Zig.store (α := BitVec 32) 4 i16 (1 : BitVec 32)
      let i18 ← pure ((← get).i)
      let i19 ← Zig.add false i18 (1 : BitVec 64)
      let _i20 ← modify (fun s => { s with i := i19 })
      pure .br6)
    else (do
      pure .br4)) : Zig.MM twiceLocals twiceExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def twice (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (twice.loop5 p0 p1) twice.again5) : Zig.MM twiceLocals twiceExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.MM twiceLocals twiceExit).run' (default : twiceLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] twice.loop5 twice

structure upToLocals where
  local3 : BitVec 64
  deriving Inhabited

inductive upToExit where
  | ret
  | br14
  | br19
  | br29
  | br22
  | rep20

def upTo.again20 : upToExit → Bool
  | .rep20 => true
  | _ => false

def upTo.loop20 (i7 : Zig.Slice) (i10 : Zig.Slice) (i11 : BitVec 64) : Zig.MM upToLocals upToExit := do
  Zig.callM Zig.tick
  let i21 ← pure ((← get).local3)
  match ← ((do
    let i23 ← pure (i21)
    let i24 ← pure (i11)
    let i25 ← pure (Zig.lt false i23 i24)
    if i25 then (do
      let i27 ← Zig.callM (Zig.checkIndex i7.len i21) >>= fun _ => Zig.callM (Zig.ptrProject i7.ptr (·.elem 4 i21))
      let i28 ← Zig.callM (Zig.checkIndex i10.len i21 >>= fun _ => Zig.load (BitVec 32) 4 (i10.ptr.elem 4 i21))
      match ← ((do
        let i30 ← pure (i28 == (0 : BitVec 32))
        if i30 then (do
          pure .br19)
        else (do
          pure .br29)) : Zig.MM upToLocals upToExit) with
      | .br29 => (do
        let _i34 ← Zig.store (α := BitVec 32) 4 i27 i28
        pure .br22)
      | e => pure e)
    else (do
      pure .br19)) : Zig.MM upToLocals upToExit) with
  | .br22 => (do
    let i37 ← Zig.add false i21 (1 : BitVec 64) (safe := false)
    let _i38 ← modify (fun s => { s with local3 := i37 })
    pure .rep20)
  | e => pure e

def upTo (p0 : Zig.Ptr) (p1 : Zig.Ptr) (p2 : BitVec 64) : Zig.MemM (Unit) := do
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
        throw (.site upToLocals 17 .panic))) : Zig.MM upToLocals upToExit) with
    | .br14 => (do
      match ← ((do
        Zig.loop (upTo.loop20 i7 i10 i11) upTo.again20) : Zig.MM upToLocals upToExit) with
      | .br19 => (do
        pure .ret)
      | e => pure e)
    | e => pure e) : Zig.MM upToLocals upToExit).run' (default : upToLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] upTo.loop20 upTo

end Indexed