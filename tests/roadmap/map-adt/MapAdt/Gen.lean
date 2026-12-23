-- air2lean-profile: {"allocator_model":"translated","correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
-- air2lean-interfaces: {"ext":[{"field":"call0","type":"fn (*anyopaque, u8) ?u32"},{"field":"call1","type":"fn (*anyopaque, u8, u32) bool"}],"interfaces":[{"contract":"Zig.mapGetPre","interface":"map.Map","premise":"EXT-05","struct":"map.Map"}]}
import ZigLean


namespace MapAdt

/-- How this translation stores a `bool`. -/
abbrev boolEnc : Zig.Enc Bool := inferInstance

structure Map where
  ptr : Zig.Ptr
  getFn : Zig.Ptr
  putFn : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Map :=
  Zig.Enc.record 24 8 (fun (v : Map) => (v.ptr, v.getFn, v.putFn)) (fun t => ({ ptr := t.1, getFn := t.2.1, putFn := t.2.2 } : Map)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.cons 8 (inferInstance : Zig.Enc (Zig.Ptr)) (Zig.Enc.Parts.last 16 (inferInstance : Zig.Enc (Zig.Ptr)))))

structure Direct where
  present : Zig.Slice
  vals : Zig.Slice
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Direct :=
  Zig.Enc.record 32 8 (fun (v : Direct) => (v.present, v.vals)) (fun t => ({ present := t.1, vals := t.2 } : Direct)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Zig.Slice)) (Zig.Enc.Parts.last 16 (inferInstance : Zig.Enc (Zig.Slice))))

structure Bits where
  mask : BitVec 64
  vals : Zig.Slice
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Bits :=
  Zig.Enc.record 24 8 (fun (v : Bits) => (v.mask, v.vals)) (fun t => ({ mask := t.1, vals := t.2 } : Bits)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Zig.Slice))))

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: map.Bits.get
  (#[.undef], 1, .constGlobal),
  -- 1: map.Bits.put
  (#[.undef], 1, .constGlobal),
  -- 2: map.Direct.get
  (#[.undef], 1, .constGlobal),
  -- 3: map.Direct.put
  (#[.undef], 1, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. The words of `@returnAddress()` and of `undefined` pointers are `arbitrary` (`Mem.arbitrary`). -/
def mem0 (σ : Zig.Placement) (arbitrary : Array (BitVec 64) := #[]) : Zig.Mem := { Zig.Mem.ofGlobals σ globals0 with arbitrary }

/-- The spawn targets of the program. -/
inductive Tgt where

/-- The environment's implementations of the open interfaces (`docs/interfaces.md`,
premise EXT-05): `call<i> f args` runs the environment's function at `f`, a pointer that is no
function of the program. -/
class Ext where
  /-- `fn (*anyopaque, u8) ?u32` -/
  call0 : Zig.Ptr → (Zig.Ptr) → (BitVec 8) → Zig.ConcM Tgt (Option (BitVec 32))
  /-- `fn (*anyopaque, u8, u32) bool` -/
  call1 : Zig.Ptr → (Zig.Ptr) → (BitVec 8) → (BitVec 32) → Zig.ConcM Tgt (Bool)

/-- The closed program's environment: no function besides the program's. -/
@[reducible] def Ext.closed : Ext where
  call0 _ _ _ := throw .illegal
  call1 _ _ _ _ := throw .illegal

structure Bits_getLocals where
  deriving Inhabited

inductive Bits_getExit where
  | ret (v : Option (BitVec 32))
  | br5
  | br13 (v : Bool)
  | br11
  | br27
  | br41

def Bits_get (p0 : Zig.Ptr) (p1 : BitVec 8) : Zig.MemM (Option (BitVec 32)) := do
  let e ← ((do
    let i2 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i3 ← pure (i2 &&& (7 : BitVec 64))
    let i4 ← pure (i3 == (0 : BitVec 64))
    match ← ((do
      if i4 then (do
        pure .br5)
      else (do
        throw (.site Bits_getLocals 8 .panic))) : Zig.MM Bits_getLocals Bits_getExit) with
    | .br5 => (do
      let i10 ← Zig.callM (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      match ← ((do
        let i12 ← pure (Zig.ge false p1 (64 : BitVec 8))
        match ← ((do
          if i12 then (do
            pure (.br13 true))
          else (do
            let i16 ← Zig.callM (Zig.ptrProject i10 (·.add 8))
            let i17 ← Zig.callM (Zig.ptrProject i16 (·.add 8))
            let i18 ← Zig.load (BitVec 64) 8 i17
            let i19 ← Zig.intCast false false 64 p1 (safe := false)
            let i20 ← pure (i18)
            let i21 ← pure (Zig.ge false i19 i20)
            pure (.br13 i21))) : Zig.MM Bits_getLocals Bits_getExit) with
        | .br13 v13 => (do
          if v13 then (do
            pure (.ret none))
          else (do
            pure .br11))
        | e => pure e) : Zig.MM Bits_getLocals Bits_getExit) with
      | .br11 => (do
        let i26 ← Zig.intCast false false 6 p1
        match ← ((do
          let i28 ← pure i10
          let i29 ← Zig.load (BitVec 64) 8 i28
          let i30 ← pure (Zig.shr false i29 i26)
          let i31 ← pure (i30 &&& (1 : BitVec 64))
          let i32 ← pure (i31 == (0 : BitVec 64))
          if i32 then (do
            pure (.ret none))
          else (do
            pure .br27)) : Zig.MM Bits_getLocals Bits_getExit) with
        | .br27 => (do
          let i36 ← Zig.callM (Zig.ptrProject i10 (·.add 8))
          let i37 ← Zig.intCast false false 64 p1 (safe := false)
          let i38 ← Zig.load (Zig.Slice) 8 i36
          let i39 ← pure i38.len
          let i40 ← pure (Zig.lt false i37 i39)
          match ← ((do
            if i40 then (do
              pure .br41)
            else (do
              throw (.site Bits_getLocals 44 .outOfBounds))) : Zig.MM Bits_getLocals Bits_getExit) with
          | .br41 => (do
            let i46 ← Zig.callM (Zig.checkIndex i38.len i37 >>= fun _ => Zig.load (BitVec 32) 4 (i38.ptr.elem 4 i37))
            let i47 ← pure (some i46)
            pure (.ret i47))
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM Bits_getLocals Bits_getExit).run' (default : Bits_getLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Bits_get

structure Bits_mapLocals where
  local1 : Map
  deriving Inhabited

inductive Bits_mapExit where
  | ret (v : Map)

def Bits_map (p0 : Zig.Ptr) : Zig.MemM (Map) := do
  let e ← ((do
    let i3 ← pure (p0)
    let _i4 ← modify (fun s => { s with local1 := { s.local1 with ptr := i3 } })
    let _i6 ← modify (fun s => { s with local1 := { s.local1 with getFn := (⟨some 0, 0⟩ : Zig.Ptr) } })
    let _i8 ← modify (fun s => { s with local1 := { s.local1 with putFn := (⟨some 1, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM Bits_mapLocals Bits_mapExit).run' (default : Bits_mapLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Bits_map

structure Bits_putLocals where
  deriving Inhabited

inductive Bits_putExit where
  | ret (v : Bool)
  | br6
  | br14 (v : Bool)
  | br12
  | br38

def Bits_put (p0 : Zig.Ptr) (p1 : BitVec 8) (p2 : BitVec 32) : Zig.MemM (Bool) := do
  let e ← ((do
    let i3 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i4 ← pure (i3 &&& (7 : BitVec 64))
    let i5 ← pure (i4 == (0 : BitVec 64))
    match ← ((do
      if i5 then (do
        pure .br6)
      else (do
        throw (.site Bits_putLocals 9 .panic))) : Zig.MM Bits_putLocals Bits_putExit) with
    | .br6 => (do
      let i11 ← Zig.callM (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      match ← ((do
        let i13 ← pure (Zig.ge false p1 (64 : BitVec 8))
        match ← ((do
          if i13 then (do
            pure (.br14 true))
          else (do
            let i17 ← Zig.callM (Zig.ptrProject i11 (·.add 8))
            let i18 ← Zig.callM (Zig.ptrProject i17 (·.add 8))
            let i19 ← Zig.load (BitVec 64) 8 i18
            let i20 ← Zig.intCast false false 64 p1 (safe := false)
            let i21 ← pure (i19)
            let i22 ← pure (Zig.ge false i20 i21)
            pure (.br14 i22))) : Zig.MM Bits_putLocals Bits_putExit) with
        | .br14 v14 => (do
          if v14 then (do
            pure (.ret false))
          else (do
            pure .br12))
        | e => pure e) : Zig.MM Bits_putLocals Bits_putExit) with
      | .br12 => (do
        let i27 ← Zig.intCast false false 6 p1
        let i28 ← pure i11
        let i29 ← Zig.load (BitVec 64) 8 i28
        let i30 ← pure (Zig.shl (1 : BitVec 64) i27)
        let i31 ← pure (i29 ||| i30)
        let _i32 ← Zig.store (α := BitVec 64) 8 i28 i31
        let i33 ← Zig.callM (Zig.ptrProject i11 (·.add 8))
        let i34 ← Zig.intCast false false 64 p1 (safe := false)
        let i35 ← Zig.load (Zig.Slice) 8 i33
        let i36 ← pure i35.len
        let i37 ← pure (Zig.lt false i34 i36)
        match ← ((do
          if i37 then (do
            pure .br38)
          else (do
            throw (.site Bits_putLocals 41 .outOfBounds))) : Zig.MM Bits_putLocals Bits_putExit) with
        | .br38 => (do
          let i43 ← Zig.callM (Zig.checkIndex i35.len i34) >>= fun _ => Zig.callM (Zig.ptrProject i35.ptr (·.elem 4 i34))
          let _i44 ← Zig.store (α := BitVec 32) 4 i43 p2
          pure (.ret true))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM Bits_putLocals Bits_putExit).run' (default : Bits_putLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Bits_put

structure Direct_getLocals where
  deriving Inhabited

inductive Direct_getExit where
  | ret (v : Option (BitVec 32))
  | br5
  | br11
  | br27
  | br21
  | br42

def Direct_get (p0 : Zig.Ptr) (p1 : BitVec 8) : Zig.MemM (Option (BitVec 32)) := do
  let e ← ((do
    let i2 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i3 ← pure (i2 &&& (7 : BitVec 64))
    let i4 ← pure (i3 == (0 : BitVec 64))
    match ← ((do
      if i4 then (do
        pure .br5)
      else (do
        throw (.site Direct_getLocals 8 .panic))) : Zig.MM Direct_getLocals Direct_getExit) with
    | .br5 => (do
      let i10 ← Zig.callM (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      match ← ((do
        let i12 ← pure i10
        let i13 ← Zig.callM (Zig.ptrProject i12 (·.add 8))
        let i14 ← Zig.load (BitVec 64) 8 i13
        let i15 ← Zig.intCast false false 64 p1 (safe := false)
        let i16 ← pure (i14)
        let i17 ← pure (Zig.ge false i15 i16)
        if i17 then (do
          pure (.ret none))
        else (do
          pure .br11)) : Zig.MM Direct_getLocals Direct_getExit) with
      | .br11 => (do
        match ← ((do
          let i22 ← pure i10
          let i23 ← Zig.intCast false false 64 p1 (safe := false)
          let i24 ← Zig.load (Zig.Slice) 8 i22
          let i25 ← pure i24.len
          let i26 ← pure (Zig.lt false i23 i25)
          match ← ((do
            if i26 then (do
              pure .br27)
            else (do
              throw (.site Direct_getLocals 30 .outOfBounds))) : Zig.MM Direct_getLocals Direct_getExit) with
          | .br27 => (do
            let i32 ← Zig.callM (Zig.checkIndex i24.len i23 >>= fun _ => Zig.load (Bool) 1 (i24.ptr.elem 1 i23))
            let i33 ← pure (!i32)
            if i33 then (do
              pure (.ret none))
            else (do
              pure .br21))
          | e => pure e) : Zig.MM Direct_getLocals Direct_getExit) with
        | .br21 => (do
          let i37 ← Zig.callM (Zig.ptrProject i10 (·.add 16))
          let i38 ← Zig.intCast false false 64 p1 (safe := false)
          let i39 ← Zig.load (Zig.Slice) 8 i37
          let i40 ← pure i39.len
          let i41 ← pure (Zig.lt false i38 i40)
          match ← ((do
            if i41 then (do
              pure .br42)
            else (do
              throw (.site Direct_getLocals 45 .outOfBounds))) : Zig.MM Direct_getLocals Direct_getExit) with
          | .br42 => (do
            let i47 ← Zig.callM (Zig.checkIndex i39.len i38 >>= fun _ => Zig.load (BitVec 32) 4 (i39.ptr.elem 4 i38))
            let i48 ← pure (some i47)
            pure (.ret i48))
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM Direct_getLocals Direct_getExit).run' (default : Direct_getLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Direct_get

structure Direct_mapLocals where
  local1 : Map
  deriving Inhabited

inductive Direct_mapExit where
  | ret (v : Map)

def Direct_map (p0 : Zig.Ptr) : Zig.MemM (Map) := do
  let e ← ((do
    let i3 ← pure (p0)
    let _i4 ← modify (fun s => { s with local1 := { s.local1 with ptr := i3 } })
    let _i6 ← modify (fun s => { s with local1 := { s.local1 with getFn := (⟨some 2, 0⟩ : Zig.Ptr) } })
    let _i8 ← modify (fun s => { s with local1 := { s.local1 with putFn := (⟨some 3, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM Direct_mapLocals Direct_mapExit).run' (default : Direct_mapLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Direct_map

structure Direct_putLocals where
  deriving Inhabited

inductive Direct_putExit where
  | ret (v : Bool)
  | br6
  | br12
  | br27
  | br39

def Direct_put (p0 : Zig.Ptr) (p1 : BitVec 8) (p2 : BitVec 32) : Zig.MemM (Bool) := do
  let e ← ((do
    let i3 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr p0)))
    let i4 ← pure (i3 &&& (7 : BitVec 64))
    let i5 ← pure (i4 == (0 : BitVec 64))
    match ← ((do
      if i5 then (do
        pure .br6)
      else (do
        throw (.site Direct_putLocals 9 .panic))) : Zig.MM Direct_putLocals Direct_putExit) with
    | .br6 => (do
      let i11 ← Zig.callM (Zig.checkAlign 8 p0 >>= fun _ => pure p0)
      match ← ((do
        let i13 ← pure i11
        let i14 ← Zig.callM (Zig.ptrProject i13 (·.add 8))
        let i15 ← Zig.load (BitVec 64) 8 i14
        let i16 ← Zig.intCast false false 64 p1 (safe := false)
        let i17 ← pure (i15)
        let i18 ← pure (Zig.ge false i16 i17)
        if i18 then (do
          pure (.ret false))
        else (do
          pure .br12)) : Zig.MM Direct_putLocals Direct_putExit) with
      | .br12 => (do
        let i22 ← pure i11
        let i23 ← Zig.intCast false false 64 p1 (safe := false)
        let i24 ← Zig.load (Zig.Slice) 8 i22
        let i25 ← pure i24.len
        let i26 ← pure (Zig.lt false i23 i25)
        match ← ((do
          if i26 then (do
            pure .br27)
          else (do
            throw (.site Direct_putLocals 30 .outOfBounds))) : Zig.MM Direct_putLocals Direct_putExit) with
        | .br27 => (do
          let i32 ← Zig.callM (Zig.checkIndex i24.len i23) >>= fun _ => Zig.callM (Zig.ptrProject i24.ptr (·.elem 1 i23))
          let _i33 ← Zig.store (α := Bool) 1 i32 true
          let i34 ← Zig.callM (Zig.ptrProject i11 (·.add 16))
          let i35 ← Zig.intCast false false 64 p1 (safe := false)
          let i36 ← Zig.load (Zig.Slice) 8 i34
          let i37 ← pure i36.len
          let i38 ← pure (Zig.lt false i35 i37)
          match ← ((do
            if i38 then (do
              pure .br39)
            else (do
              throw (.site Direct_putLocals 42 .outOfBounds))) : Zig.MM Direct_putLocals Direct_putExit) with
          | .br39 => (do
            let i44 ← Zig.callM (Zig.checkIndex i36.len i35) >>= fun _ => Zig.callM (Zig.ptrProject i36.ptr (·.elem 4 i35))
            let _i45 ← Zig.store (α := BitVec 32) 4 i44 p2
            pure (.ret true))
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM Direct_putLocals Direct_putExit).run' (default : Direct_putLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] Direct_put

structure Map_getLocals where
  deriving Inhabited

inductive Map_getExit where
  | ret (v : Option (BitVec 32))

def Map_get [Ext] (p0 : Map) (p1 : BitVec 8) : Zig.ConcM Tgt (Option (BitVec 32)) := do
  let e ← ((do
    let i2 ← pure ((p0).getFn)
    let i3 ← pure ((p0).ptr)
    let i4 ← (if i2 == (⟨some 0, 0⟩ : Zig.Ptr) then Zig.callMC (Bits_get i3 p1) else if i2 == (⟨some 2, 0⟩ : Zig.Ptr) then Zig.callMC (Direct_get i3 p1) else Zig.callC (Zig.extCall (Ext.call0 i2 i3 p1)))
    pure (.ret i4)) : Zig.CM Tgt Map_getLocals Map_getExit).run' (default : Map_getLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Map_get

structure Map_putLocals where
  deriving Inhabited

inductive Map_putExit where
  | ret (v : Bool)

def Map_put [Ext] (p0 : Map) (p1 : BitVec 8) (p2 : BitVec 32) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    let i3 ← pure ((p0).putFn)
    let i4 ← pure ((p0).ptr)
    let i5 ← (if i3 == (⟨some 1, 0⟩ : Zig.Ptr) then Zig.callMC (Bits_put i4 p1 p2) else if i3 == (⟨some 3, 0⟩ : Zig.Ptr) then Zig.callMC (Direct_put i4 p1 p2) else Zig.callC (Zig.extCall (Ext.call1 i3 i4 p1 p2)))
    pure (.ret i5)) : Zig.CM Tgt Map_putLocals Map_putExit).run' (default : Map_putLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Map_put

structure bumpLocals where
  deriving Inhabited

inductive bumpExit where
  | ret (v : Bool)
  | br2 (v : BitVec 32)

def bump [Ext] (p0 : Map) (p1 : BitVec 8) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    match ← ((do
      let i3 ← Zig.callC (Map_get p0 p1)
      let i4 ← pure ((i3).isSome)
      if i4 then (do
        let i6 ← Zig.optPayload i3
        pure (.br2 i6))
      else (do
        pure (.br2 (0 : BitVec 32)))) : Zig.CM Tgt bumpLocals bumpExit) with
    | .br2 v2 => (do
      let i9 ← pure (Zig.addWrap v2 (1 : BitVec 32))
      let i10 ← Zig.callC (Map_put p0 p1 i9)
      pure (.ret i10))
    | e => pure e) : Zig.CM Tgt bumpLocals bumpExit).run' (default : bumpLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] bump

structure swapLocals where
  deriving Inhabited

inductive swapExit where
  | ret (v : Bool)
  | br3 (v : BitVec 32)
  | br10 (v : BitVec 32)
  | br17
  | br24

def swap [Ext] (p0 : Map) (p1 : BitVec 8) (p2 : BitVec 8) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    match ← ((do
      let i4 ← Zig.callC (Map_get p0 p1)
      let i5 ← pure ((i4).isSome)
      if i5 then (do
        let i7 ← Zig.optPayload i4
        pure (.br3 i7))
      else (do
        pure (.ret false))) : Zig.CM Tgt swapLocals swapExit) with
    | .br3 v3 => (do
      match ← ((do
        let i11 ← Zig.callC (Map_get p0 p2)
        let i12 ← pure ((i11).isSome)
        if i12 then (do
          let i14 ← Zig.optPayload i11
          pure (.br10 i14))
        else (do
          pure (.ret false))) : Zig.CM Tgt swapLocals swapExit) with
      | .br10 v10 => (do
        match ← ((do
          let i18 ← Zig.callC (Map_put p0 p1 v10)
          let i19 ← pure (!i18)
          if i19 then (do
            throw (.site swapLocals 21 .unreachable))
          else (do
            pure .br17)) : Zig.CM Tgt swapLocals swapExit) with
        | .br17 => (do
          match ← ((do
            let i25 ← Zig.callC (Map_put p0 p2 v3)
            let i26 ← pure (!i25)
            if i26 then (do
              throw (.site swapLocals 28 .unreachable))
            else (do
              pure .br24)) : Zig.CM Tgt swapLocals swapExit) with
          | .br24 => (do
            pure (.ret true))
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.CM Tgt swapLocals swapExit).run' (default : swapLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] swap

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch [Ext] : Tgt → Zig.ConcM Tgt Unit :=
  fun t => nomatch t

attribute [zig_run] dispatch

end MapAdt