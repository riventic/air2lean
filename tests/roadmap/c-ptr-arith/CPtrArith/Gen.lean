-- air2lean-profile: {"allocator_model":"translated","correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace CPtrArith

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. The words of `@returnAddress()` and of `undefined` pointers are `arbitrary` (`Mem.arbitrary`). -/
def mem0 (σ : Zig.Placement) (arbitrary : Array (BitVec 64) := #[]) : Zig.Mem := { Zig.Mem.ofGlobals σ globals0 with arbitrary }

structure swap_prevLocals where
  p : Zig.Ptr
  t : BitVec 32
  deriving Inhabited

inductive swap_prevExit where
  | ret

def swap_prev (p0 : Zig.Ptr) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with p := p0 })
    let i4 ← pure ((← get).p)
    let i5 ← Zig.callM (Zig.load (BitVec 32) 4 (i4.elemSigned 4 (18446744073709551615 : BitVec 64)))
    let _i6 ← modify (fun s => { s with t := i5 })
    let i7 ← pure ((← get).p)
    let i8 ← Zig.callM (Zig.ptrProjectNonnull i7 (·.elemSigned 4 (18446744073709551615 : BitVec 64)))
    let i9 ← pure ((← get).p)
    let i10 ← Zig.callM (Zig.load (BitVec 32) 4 (i9.elem 4 (0 : BitVec 64)))
    let _i11 ← Zig.store (α := BitVec 32) 4 i8 i10
    let i12 ← pure ((← get).p)
    let i13 ← pure i12
    let i14 ← pure ((← get).t)
    let _i15 ← Zig.store (α := BitVec 32) 4 i13 i14
    pure .ret) : Zig.MM swap_prevLocals swap_prevExit).run' (default : swap_prevLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] swap_prev

structure sortLocals where
  v : Zig.Ptr
  n : BitVec 32
  i : BitVec 32
  p : Zig.Ptr
  deriving Inhabited

inductive sortExit where
  | ret
  | br38
  | br32 (v : Bool)
  | br28
  | br26
  | br18
  | br11
  | br9
  | br6
  | rep27
  | rep10

def sort.again27 : sortExit → Bool
  | .rep27 => true
  | _ => false

def sort.again10 : sortExit → Bool
  | .rep10 => true
  | _ => false

def sort.loop27  : Zig.MM sortLocals sortExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i29 ← pure ((← get).p)
    let i30 ← pure ((← get).v)
    let i31 ← Zig.callM (Zig.ptrLt i30 i29)
    match ← ((do
      if i31 then (do
        let i34 ← pure ((← get).p)
        let i35 ← Zig.callM (Zig.load (BitVec 32) 4 (i34.elemSigned 4 (18446744073709551615 : BitVec 64)))
        let i36 ← pure ((← get).p)
        let i37 ← Zig.callM (do pure (!(← Zig.ptrIsNull i36)))
        match ← ((do
          if i37 then (do
            pure .br38)
          else (do
            throw (.site sortLocals 41 .panic))) : Zig.MM sortLocals sortExit) with
        | .br38 => (do
          let i43 ← Zig.load (BitVec 32) 4 i36
          let i44 ← pure (i35)
          let i45 ← pure (i43)
          let i46 ← pure (Zig.gt false i44 i45)
          pure (.br32 i46))
        | e => pure e)
      else (do
        pure (.br32 false))) : Zig.MM sortLocals sortExit) with
    | .br32 v32 => (do
      if v32 then (do
        let i50 ← pure ((← get).p)
        let _i51 ← Zig.callM (swap_prev i50)
        let i52 ← pure ((← get).p)
        let i53 ← Zig.callM (Zig.ptrProject i52 (·.elemSub 4 (1 : BitVec 64)))
        let _i54 ← modify (fun s => { s with p := i53 })
        pure .br28)
      else (do
        pure .br26))
    | e => pure e) : Zig.MM sortLocals sortExit) with
  | .br28 => (do
    pure .rep27)
  | e => pure e

def sort.loop10  : Zig.MM sortLocals sortExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i12 ← pure ((← get).i)
    let i13 ← pure ((← get).n)
    let i14 ← pure (i12)
    let i15 ← pure (i13)
    let i16 ← pure (Zig.lt true i14 i15)
    if i16 then (do
      match ← ((do
        let i20 ← pure ((← get).v)
        let i21 ← pure ((← get).i)
        let i22 ← Zig.intCast true true 64 i21
        let i23 ← pure (i22)
        let i24 ← Zig.callM (Zig.ptrProject i20 (·.elemSigned 4 i23))
        let _i25 ← modify (fun s => { s with p := i24 })
        match ← ((do
          Zig.loop (sort.loop27 ) sort.again27) : Zig.MM sortLocals sortExit) with
        | .br26 => (do
          pure .br18)
        | e => pure e) : Zig.MM sortLocals sortExit) with
      | .br18 => (do
        let i59 ← pure ((← get).i)
        let i60 ← Zig.add true i59 (1 : BitVec 32)
        let _i61 ← modify (fun s => { s with i := i60 })
        pure .br11)
      | e => pure e)
    else (do
      pure .br9)) : Zig.MM sortLocals sortExit) with
  | .br11 => (do
    pure .rep10)
  | e => pure e

def sort (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with v := p0 })
    let _i5 ← modify (fun s => { s with n := p1 })
    match ← ((do
      let _i8 ← modify (fun s => { s with i := (1 : BitVec 32) })
      match ← ((do
        Zig.loop (sort.loop10 ) sort.again10) : Zig.MM sortLocals sortExit) with
      | .br9 => (do
        pure .br6)
      | e => pure e) : Zig.MM sortLocals sortExit) with
    | .br6 => (do
      pure .ret)
    | e => pure e) : Zig.MM sortLocals sortExit).run' (default : sortLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] sort.loop27 sort.loop10 sort

structure spanLocals where
  p : Zig.Ptr
  q : Zig.Ptr
  deriving Inhabited

inductive spanExit where
  | ret (v : BitVec 64)
  | br15

def span (p0 : Zig.Ptr) (p1 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with p := p0 })
    let _i5 ← modify (fun s => { s with q := p1 })
    let i6 ← pure ((← get).q)
    let i7 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i6)))
    let i8 ← pure ((← get).p)
    let i9 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i8)))
    let i10 ← pure (Zig.subWrap i7 i9)
    let i11 ← pure (i10)
    let i12 ← Zig.divTrunc true i11 (4 : BitVec 64)
    let i13 ← Zig.rem true i11 (4 : BitVec 64)
    let i14 ← pure (i13 == (0 : BitVec 64))
    match ← ((do
      if i14 then (do
        pure .br15)
      else (do
        throw (.site spanLocals 18 .panic))) : Zig.MM spanLocals spanExit) with
    | .br15 => (do
      pure (.ret i12))
    | e => pure e) : Zig.MM spanLocals spanExit).run' (default : spanLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] span

structure item_atLocals where
  p : Zig.Ptr
  d : BitVec 64
  deriving Inhabited

inductive item_atExit where
  | ret (v : BitVec 32)

def item_at (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with p := p0 })
    let _i5 ← modify (fun s => { s with d := p1 })
    let i6 ← pure ((← get).d)
    let i7 ← Zig.intCast true true 64 i6
    let i8 ← pure (i7)
    let i9 ← pure ((← get).p)
    let i10 ← Zig.callM (Zig.load (BitVec 32) 4 (i9.elemSigned 4 i8))
    pure (.ret i10)) : Zig.MM item_atLocals item_atExit).run' (default : item_atLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] item_at

structure entryLocals where
  a : BitVec 32
  b : BitVec 32
  v : Zig.Ptr
  i : BitVec 32
  «end» : Zig.Ptr
  r : BitVec 32
  d : BitVec 64
  deriving Inhabited

inductive entryExit where
  | ret (v : BitVec 32)
  | br22
  | br13
  | br11
  | br8
  | br71
  | br69
  | br66
  | rep12
  | rep70

def entry.again70 : entryExit → Bool
  | .rep70 => true
  | _ => false

def entry.again12 : entryExit → Bool
  | .rep12 => true
  | _ => false

def entry.loop70  : Zig.MM entryLocals entryExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i72 ← pure ((← get).d)
    let i73 ← pure (i72)
    let i74 ← pure (Zig.lt true i73 (0 : BitVec 64))
    if i74 then (do
      let i76 ← pure ((← get).r)
      let i77 ← pure (Zig.mulWrap i76 (103 : BitVec 32))
      let i78 ← pure ((← get).«end»)
      let i79 ← pure (i78)
      let i80 ← pure ((← get).d)
      let i81 ← Zig.callM (item_at i79 i80)
      let i82 ← pure (Zig.addWrap i77 i81)
      let _i83 ← modify (fun s => { s with r := i82 })
      let i84 ← pure ((← get).d)
      let i85 ← Zig.add true i84 (1 : BitVec 64)
      let _i86 ← modify (fun s => { s with d := i85 })
      pure .br71)
    else (do
      pure .br69)) : Zig.MM entryLocals entryExit) with
  | .br71 => (do
    pure .rep70)
  | e => pure e

def entry.loop12 (i6 : Zig.Ptr) : Zig.MM entryLocals entryExit := do
  Zig.callM Zig.tick
  match ← ((do
    let i14 ← pure ((← get).i)
    let i15 ← pure (i14)
    let i16 ← pure (Zig.lt true i15 (6 : BitVec 32))
    if i16 then (do
      let i18 ← pure ((← get).i)
      let i19 ← Zig.intCast true true 64 i18
      let i20 ← pure (i19)
      let i21 ← pure (Zig.lt false i20 (6 : BitVec 64))
      match ← ((do
        if i21 then (do
          pure .br22)
        else (do
          throw (.site entryLocals 25 .outOfBounds))) : Zig.MM entryLocals entryExit) with
      | .br22 => (do
        let i27 ← Zig.callM (Zig.checkIndex (6 : BitVec 64) i20) >>= fun _ => Zig.callM (Zig.ptrProject i6 (·.elem 4 i20))
        let i28 ← pure ((← get).a)
        let i29 ← pure ((← get).i)
        let i30 ← Zig.add true i29 (1 : BitVec 32)
        let i31 ← pure (i30)
        let i32 ← pure (Zig.mulWrap i28 i31)
        let i33 ← pure ((← get).b)
        let i34 ← pure (Zig.addWrap i32 i33)
        let i35 ← Zig.rem false i34 (101 : BitVec 32)
        let _i36 ← Zig.store (α := BitVec 32) 4 i27 i35
        let i37 ← pure ((← get).i)
        let i38 ← Zig.add true i37 (1 : BitVec 32)
        let _i39 ← modify (fun s => { s with i := i38 })
        pure .br13)
      | e => pure e)
    else (do
      pure .br11)) : Zig.MM entryLocals entryExit) with
  | .br13 => (do
    pure .rep12)
  | e => pure e

def entry (p0 : BitVec 32) (p1 : BitVec 32) : Zig.MemM (BitVec 32) := do
  let s6 ← Zig.allocStack 24 4
  let e ← ((do
    let _i3 ← modify (fun s => { s with a := p0 })
    let _i5 ← modify (fun s => { s with b := p1 })
    let i6 ← pure (← get).v
    let _i7 ← Zig.storeUndef (Vector (BitVec 32) 6) 4 i6
    match ← ((do
      let _i10 ← modify (fun s => { s with i := (0 : BitVec 32) })
      match ← ((do
        Zig.loop (entry.loop12 i6) entry.again12) : Zig.MM entryLocals entryExit) with
      | .br11 => (do
        pure .br8)
      | e => pure e) : Zig.MM entryLocals entryExit) with
    | .br8 => (do
      let i44 ← pure (i6)
      let _i45 ← Zig.callM (sort i44 (6 : BitVec 32))
      let i47 ← pure (i6)
      let i48 ← Zig.callM (Zig.ptrProject i47 (·.elem 4 (6 : BitVec 64)))
      let _i49 ← modify (fun s => { s with «end» := i48 })
      let i51 ← pure ((← get).«end»)
      let i52 ← pure (i51)
      let i53 ← pure (i6)
      let i54 ← Zig.callM (span i52 i53)
      let i55 ← pure (Zig.trunc 32 i54)
      let i56 ← pure (i55)
      let i57 ← pure (Zig.mulWrap i56 (7 : BitVec 32))
      let i58 ← pure (i6)
      let i59 ← pure ((← get).«end»)
      let i60 ← pure (i59)
      let i61 ← Zig.callM (span i58 i60)
      let i62 ← pure (Zig.trunc 32 i61)
      let i63 ← pure (i62)
      let i64 ← pure (Zig.addWrap i57 i63)
      let _i65 ← modify (fun s => { s with r := i64 })
      match ← ((do
        let _i68 ← modify (fun s => { s with d := (-(6 : BitVec 64)) })
        match ← ((do
          Zig.loop (entry.loop70 ) entry.again70) : Zig.MM entryLocals entryExit) with
        | .br69 => (do
          pure .br66)
        | e => pure e) : Zig.MM entryLocals entryExit) with
      | .br66 => (do
        let i91 ← pure ((← get).r)
        pure (.ret i91))
      | e => pure e)
    | e => pure e) : Zig.MM entryLocals entryExit).run' { (default : entryLocals) with v := s6 }
  Zig.free s6
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] entry.loop70 entry.loop12 entry

end CPtrArith