-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.19-musl","zig_version":"0.16.0"}}
import ZigLean


namespace Consume

structure Node where
  next : Option (Zig.Ptr)
  val : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Node :=
  Zig.Enc.record 16 8 (fun (v : Node) => (v.next, v.val)) (fun t => ({ next := t.1, val := t.2 } : Node)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (BitVec 32))))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure clearLocals where
  deriving Inhabited

inductive clearExit where
  | ret

def clear (p0 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let i1 ← Zig.callM (Zig.ptrProject p0 (·.add 8))
    let _i2 ← Zig.store (α := BitVec 32) 4 i1 (0 : BitVec 32)
    pure .ret) : Zig.MM clearLocals clearExit).run' (default : clearLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] clear

structure clearAllLocals where
  it : Option (Zig.Ptr)
  deriving Inhabited

inductive clearAllExit where
  | ret
  | br5
  | br3
  | rep4

def clearAll.again4 : clearAllExit → Bool
  | .rep4 => true
  | _ => false

def clearAll.loop4  : Zig.MM clearAllLocals clearAllExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i6 ← pure ((← get).it)
    let i7 ← Zig.callR (Zig.optPtrIsSome i6)
    if i7 then (do
      let i9 ← Zig.optPayload i6
      let i10 ← pure i9
      let i11 ← Zig.load (Option (Zig.Ptr)) 8 i10
      let _i12 ← modify (fun s => { s with it := i11 })
      let _i13 ← Zig.callM (clear i9)
      pure .br5)
    else (do
      pure .br3)) : Zig.MM clearAllLocals clearAllExit) with
  | .br5 => (do
    pure .rep4)
  | e => pure e

def clearAll (p0 : Option (Zig.Ptr)) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with it := p0 })
    match ← ((do
      Zig.loop (clearAll.loop4 ) clearAll.again4) : Zig.MM clearAllLocals clearAllExit) with
    | .br3 => (do
      pure .ret)
    | e => pure e) : Zig.MM clearAllLocals clearAllExit).run' (default : clearAllLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] clearAll.loop4 clearAll

structure putLocals where
  deriving Inhabited

inductive putExit where
  | ret

def put (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let i2 ← pure p1
    let i3 ← Zig.load (Option (Zig.Ptr)) 8 p0
    let _i4 ← Zig.store (α := Option (Zig.Ptr)) 8 i2 i3
    let i5 ← pure (some p1)
    let _i6 ← Zig.store (α := Option (Zig.Ptr)) 8 p0 i5
    pure .ret) : Zig.MM putLocals putExit).run' (default : putLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] put

structure drainLocals where
  it : Option (Zig.Ptr)
  deriving Inhabited

inductive drainExit where
  | ret
  | br6
  | br4
  | rep5

def drain.again5 : drainExit → Bool
  | .rep5 => true
  | _ => false

def drain.loop5 (p0 : Zig.Ptr) : Zig.MM drainLocals drainExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).it)
    let i8 ← Zig.callR (Zig.optPtrIsSome i7)
    if i8 then (do
      let i10 ← Zig.optPayload i7
      let i11 ← pure i10
      let i12 ← Zig.load (Option (Zig.Ptr)) 8 i11
      let _i13 ← modify (fun s => { s with it := i12 })
      let _i14 ← Zig.callM (put p0 i10)
      pure .br6)
    else (do
      pure .br4)) : Zig.MM drainLocals drainExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def drain (p0 : Zig.Ptr) (p1 : Option (Zig.Ptr)) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with it := p1 })
    match ← ((do
      Zig.loop (drain.loop5 p0) drain.again5) : Zig.MM drainLocals drainExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.MM drainLocals drainExit).run' (default : drainLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] drain.loop5 drain

structure drainButLastLocals where
  it : Option (Zig.Ptr)
  deriving Inhabited

inductive drainButLastExit where
  | ret (v : Option (Zig.Ptr))
  | br14
  | br6
  | br4
  | rep5

def drainButLast.again5 : drainButLastExit → Bool
  | .rep5 => true
  | _ => false

def drainButLast.loop5 (p0 : Zig.Ptr) : Zig.MM drainButLastLocals drainButLastExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i7 ← pure ((← get).it)
    let i8 ← Zig.callR (Zig.optPtrIsSome i7)
    if i8 then (do
      let i10 ← Zig.optPayload i7
      let i11 ← pure i10
      let i12 ← Zig.load (Option (Zig.Ptr)) 8 i11
      let _i13 ← modify (fun s => { s with it := i12 })
      match ← ((do
        let i15 ← pure ((← get).it)
        let i16 ← Zig.callR (Zig.optPtrIsNull i15)
        if i16 then (do
          let i18 ← pure (some i10)
          pure (.ret i18))
        else (do
          pure .br14)) : Zig.MM drainButLastLocals drainButLastExit) with
      | .br14 => (do
        let _i21 ← Zig.callM (put p0 i10)
        pure .br6)
      | e => pure e)
    else (do
      pure .br4)) : Zig.MM drainButLastLocals drainButLastExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def drainButLast (p0 : Zig.Ptr) (p1 : Option (Zig.Ptr)) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with it := p1 })
    match ← ((do
      Zig.loop (drainButLast.loop5 p0) drainButLast.again5) : Zig.MM drainButLastLocals drainButLastExit) with
    | .br4 => (do
      pure (.ret none))
    | e => pure e) : Zig.MM drainButLastLocals drainButLastExit).run' (default : drainButLastLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] drainButLast.loop5 drainButLast

structure drainLastLocals where
  val : BitVec 32
  it : Option (Zig.Ptr)
  deriving Inhabited

inductive drainLastExit where
  | ret (v : BitVec 32)
  | br8
  | br6
  | rep7

def drainLast.again7 : drainLastExit → Bool
  | .rep7 => true
  | _ => false

def drainLast.loop7 (p0 : Zig.Ptr) : Zig.MM drainLastLocals drainLastExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i9 ← pure ((← get).it)
    let i10 ← Zig.callR (Zig.optPtrIsSome i9)
    if i10 then (do
      let i12 ← Zig.optPayload i9
      let i13 ← pure i12
      let i14 ← Zig.load (Option (Zig.Ptr)) 8 i13
      let _i15 ← modify (fun s => { s with it := i14 })
      let i16 ← Zig.callM (Zig.ptrProject i12 (·.add 8))
      let i17 ← Zig.load (BitVec 32) 4 i16
      let _i18 ← modify (fun s => { s with val := i17 })
      let _i19 ← Zig.callM (put p0 i12)
      pure .br8)
    else (do
      pure .br6)) : Zig.MM drainLastLocals drainLastExit) with
  | .br8 => (do
    pure .rep7)
  | e => pure e

def drainLast (p0 : Zig.Ptr) (p1 : Option (Zig.Ptr)) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with val := (0 : BitVec 32) })
    let _i5 ← modify (fun s => { s with it := p1 })
    match ← ((do
      Zig.loop (drainLast.loop7 p0) drainLast.again7) : Zig.MM drainLastLocals drainLastExit) with
    | .br6 => (do
      let i23 ← pure ((← get).val)
      pure (.ret i23))
    | e => pure e) : Zig.MM drainLastLocals drainLastExit).run' (default : drainLastLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] drainLast.loop7 drainLast

structure drainOtherLocals where
  it : Option (Zig.Ptr)
  deriving Inhabited

inductive drainOtherExit where
  | ret
  | br15
  | br7
  | br5
  | rep6

def drainOther.again6 : drainOtherExit → Bool
  | .rep6 => true
  | _ => false

def drainOther.loop6 (p0 : Zig.Ptr) (p2 : BitVec 32) : Zig.MM drainOtherLocals drainOtherExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i8 ← pure ((← get).it)
    let i9 ← Zig.callR (Zig.optPtrIsSome i8)
    if i9 then (do
      let i11 ← Zig.optPayload i8
      let i12 ← pure i11
      let i13 ← Zig.load (Option (Zig.Ptr)) 8 i12
      let _i14 ← modify (fun s => { s with it := i13 })
      match ← ((do
        let i16 ← Zig.callM (Zig.ptrProject i11 (·.add 8))
        let i17 ← Zig.load (BitVec 32) 4 i16
        let i18 ← pure (i17 != p2)
        if i18 then (do
          let _i20 ← Zig.callM (put p0 i11)
          pure .br15)
        else (do
          pure .br15)) : Zig.MM drainOtherLocals drainOtherExit) with
      | .br15 => (do
        pure .br7)
      | e => pure e)
    else (do
      pure .br5)) : Zig.MM drainOtherLocals drainOtherExit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

def drainOther (p0 : Zig.Ptr) (p1 : Option (Zig.Ptr)) (p2 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with it := p1 })
    match ← ((do
      Zig.loop (drainOther.loop6 p0 p2) drainOther.again6) : Zig.MM drainOtherLocals drainOtherExit) with
    | .br5 => (do
      pure .ret)
    | e => pure e) : Zig.MM drainOtherLocals drainOtherExit).run' (default : drainOtherLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] drainOther.loop6 drainOther

structure drainSumLocals where
  sum : BitVec 64
  k : BitVec 32
  it : Option (Zig.Ptr)
  deriving Inhabited

inductive drainSumExit where
  | ret (v : BitVec 64)
  | br11
  | br9
  | rep10

def drainSum.again10 : drainSumExit → Bool
  | .rep10 => true
  | _ => false

def drainSum.loop10 (p0 : Zig.Ptr) : Zig.MM drainSumLocals drainSumExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i12 ← pure ((← get).it)
    let i13 ← Zig.callR (Zig.optPtrIsSome i12)
    if i13 then (do
      let i15 ← Zig.optPayload i12
      let i16 ← pure i15
      let i17 ← Zig.load (Option (Zig.Ptr)) 8 i16
      let _i18 ← modify (fun s => { s with it := i17 })
      let i19 ← pure ((← get).sum)
      let i20 ← Zig.callM (Zig.ptrProject i15 (·.add 8))
      let i21 ← Zig.load (BitVec 32) 4 i20
      let i22 ← Zig.intCast false false 64 i21 (safe := false)
      let i23 ← Zig.add false i19 i22
      let _i24 ← modify (fun s => { s with sum := i23 })
      let i25 ← pure ((← get).k)
      let i26 ← Zig.add false i25 (1 : BitVec 32)
      let _i27 ← modify (fun s => { s with k := i26 })
      let _i28 ← Zig.callM (put p0 i15)
      pure .br11)
    else (do
      pure .br9)) : Zig.MM drainSumLocals drainSumExit) with
  | .br11 => (do
    pure .rep10)
  | e => pure e

def drainSum (p0 : Zig.Ptr) (p1 : Option (Zig.Ptr)) (p2 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with sum := (0 : BitVec 64) })
    let _i6 ← modify (fun s => { s with k := (0 : BitVec 32) })
    let _i8 ← modify (fun s => { s with it := p1 })
    match ← ((do
      Zig.loop (drainSum.loop10 p0) drainSum.again10) : Zig.MM drainSumLocals drainSumExit) with
    | .br9 => (do
      let i32 ← pure ((← get).k)
      let _i33 ← Zig.store (α := BitVec 32) 4 p2 i32
      let i34 ← pure ((← get).sum)
      pure (.ret i34))
    | e => pure e) : Zig.MM drainSumLocals drainSumExit).run' (default : drainSumLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] drainSum.loop10 drainSum

structure drainUntilLocals where
  it : Option (Zig.Ptr)
  deriving Inhabited

inductive drainUntilExit where
  | ret (v : Option (Zig.Ptr))
  | br12
  | br7
  | br5
  | rep6

def drainUntil.again6 : drainUntilExit → Bool
  | .rep6 => true
  | _ => false

def drainUntil.loop6 (p0 : Zig.Ptr) (p2 : BitVec 32) : Zig.MM drainUntilLocals drainUntilExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i8 ← pure ((← get).it)
    let i9 ← Zig.callR (Zig.optPtrIsSome i8)
    if i9 then (do
      let i11 ← Zig.optPayload i8
      match ← ((do
        let i13 ← Zig.callM (Zig.ptrProject i11 (·.add 8))
        let i14 ← Zig.load (BitVec 32) 4 i13
        let i15 ← pure (i14 == p2)
        if i15 then (do
          let i17 ← pure (some i11)
          pure (.ret i17))
        else (do
          pure .br12)) : Zig.MM drainUntilLocals drainUntilExit) with
      | .br12 => (do
        let i20 ← pure i11
        let i21 ← Zig.load (Option (Zig.Ptr)) 8 i20
        let _i22 ← modify (fun s => { s with it := i21 })
        let _i23 ← Zig.callM (put p0 i11)
        pure .br7)
      | e => pure e)
    else (do
      pure .br5)) : Zig.MM drainUntilLocals drainUntilExit) with
  | .br7 => (do
    pure .rep6)
  | e => pure e

def drainUntil (p0 : Zig.Ptr) (p1 : Option (Zig.Ptr)) (p2 : BitVec 32) : Zig.MemM (Option (Zig.Ptr)) := do
  let e ← ((do
    let _i4 ← modify (fun s => { s with it := p1 })
    match ← ((do
      Zig.loop (drainUntil.loop6 p0 p2) drainUntil.again6) : Zig.MM drainUntilLocals drainUntilExit) with
    | .br5 => (do
      pure (.ret none))
    | e => pure e) : Zig.MM drainUntilLocals drainUntilExit).run' (default : drainUntilLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] drainUntil.loop6 drainUntil

end Consume