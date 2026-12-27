-- air2lean-profile: {"admission":"unqualified-build-mode","correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_x86_64","build_mode":"Debug","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...6.16-musl","zig_version":"0.15.2"}}
import ZigLean


namespace StridedRuntime

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := []

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure word__anon_68b67edaf609Locals where
  r : BitVec 64
  deriving Inhabited

inductive word__anon_68b67edaf609Exit where
  | ret (v : BitVec 64)
  | br3

def word__anon_68b67edaf609 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with r := (0 : BitVec 64) })
    match ← ((do
      let i4 ← pure ((← get).r)
      let i5 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (0 : BitVec 64)))
      let i6 ← Zig.intCast false false 64 i5 (safe := false)
      let i7 ← pure (i4 ||| i6)
      let _i8 ← modify (fun s => { s with r := i7 })
      pure .br3) : Zig.MM word__anon_68b67edaf609Locals word__anon_68b67edaf609Exit) with
    | .br3 => (do
      let i10 ← pure ((← get).r)
      pure (.ret i10))
    | e => pure e) : Zig.MM word__anon_68b67edaf609Locals word__anon_68b67edaf609Exit).run' (default : word__anon_68b67edaf609Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] word__anon_68b67edaf609

structure boolAtLocals where
  v : Zig.Ptr
  r : BitVec 64
  deriving Inhabited

inductive boolAtExit where
  | ret (v : BitVec 64)
  | br31
  | br43
  | br50
  | br61
  | br72
  | br83

def boolAt (p0 : BitVec 64) (p1 : Bool) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 2 2
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← (letI : Zig.Enc (Vector (Zig.Vec (Bool) 12) 1) := Zig.Enc.vectorWith 1 (Zig.Vec.x86BoolEnc 12 2); Zig.storeUndef (Vector (Zig.Vec (Bool) 12) 1) 2 i2)
    let i4 ← pure i2
    let i5 ← pure i4
    let _i6 ← Zig.storeLane (α := Bool) 2 2 0 i5 true
    let i7 ← pure i4
    let _i8 ← Zig.storeLane (α := Bool) 2 2 1 i7 false
    let i9 ← pure i4
    let _i10 ← Zig.storeLane (α := Bool) 2 2 2 i9 true
    let i11 ← pure i4
    let _i12 ← Zig.storeLane (α := Bool) 2 2 3 i11 false
    let i13 ← pure i4
    let _i14 ← Zig.storeLane (α := Bool) 2 2 4 i13 true
    let i15 ← pure i4
    let _i16 ← Zig.storeLane (α := Bool) 2 2 5 i15 false
    let i17 ← pure i4
    let _i18 ← Zig.storeLane (α := Bool) 2 2 6 i17 true
    let i19 ← pure i4
    let _i20 ← Zig.storeLane (α := Bool) 2 2 7 i19 false
    let i21 ← pure i4
    let _i22 ← Zig.storeLane (α := Bool) 2 2 8 i21 true
    let i23 ← pure i4
    let _i24 ← Zig.storeLane (α := Bool) 2 2 9 i23 false
    let i25 ← pure i4
    let _i26 ← Zig.storeLane (α := Bool) 2 2 10 i25 true
    let i27 ← pure i4
    let _i28 ← Zig.storeLane (α := Bool) 2 2 11 i27 false
    let i29 ← pure i2
    let i30 ← pure (Zig.lt false p0 (12 : BitVec 64))
    match ← ((do
      if i30 then (do
        pure .br31)
      else (do
        throw (.site boolAtLocals 34 .outOfBounds))) : Zig.MM boolAtLocals boolAtExit) with
    | .br31 => (do
      let _i36 ← Zig.storeLaneAt (α := Bool) 12 2 2 i29 p0 p1
      let i37 ← pure (i2)
      let i39 ← pure (i37)
      let i40 ← pure i39
      let i41 ← pure (i40)
      let i42 ← pure (Zig.le false (1 : BitVec 64) (2 : BitVec 64))
      match ← ((do
        if i42 then (do
          pure .br43)
        else (do
          throw (.site boolAtLocals 46 .outOfBounds))) : Zig.MM boolAtLocals boolAtExit) with
      | .br43 => (do
        let i48 ← Zig.callM (word__anon_68b67edaf609 i41)
        let _i49 ← modify (fun s => { s with r := i48 })
        match ← ((do
          let i51 ← pure ((← get).r)
          let i52 ← Zig.callM (Zig.loadCopy (Vector (Zig.Vec (Bool) 12) 1) 2 2 i2 (Zig.Bytes.Copy.items 1 2 ((letI : Zig.Enc (Zig.Vec (Bool) 12) := Zig.Vec.x86BoolEnc 12 2; Zig.Bytes.Copy.leaf (Zig.Vec (Bool) 12)))))
          let i53 ← Zig.callR ((letI : Zig.Enc (Zig.Vec (Bool) 12) := Zig.Vec.x86BoolEnc 12 2; Zig.Bytes.item (Zig.Vec (Bool) 12) i52 1 2 (0 : BitVec 64) >>= fun bs => Zig.Bytes.get (Zig.Vec (Bool) 12) bs 0))
          let i54 ← Zig.callR (Zig.vindex i53.lanes (8 : BitVec 64))
          let i55 ← pure (if i54 then 1 else 0 : BitVec 1)
          let i56 ← Zig.intCast false false 64 i55 (safe := false)
          let i57 ← pure (Zig.shl i56 (8 : BitVec 6))
          let i58 ← pure (i51 ||| i57)
          let _i59 ← modify (fun s => { s with r := i58 })
          pure .br50) : Zig.MM boolAtLocals boolAtExit) with
        | .br50 => (do
          match ← ((do
            let i62 ← pure ((← get).r)
            let i63 ← Zig.callM (Zig.loadCopy (Vector (Zig.Vec (Bool) 12) 1) 2 2 i2 (Zig.Bytes.Copy.items 1 2 ((letI : Zig.Enc (Zig.Vec (Bool) 12) := Zig.Vec.x86BoolEnc 12 2; Zig.Bytes.Copy.leaf (Zig.Vec (Bool) 12)))))
            let i64 ← Zig.callR ((letI : Zig.Enc (Zig.Vec (Bool) 12) := Zig.Vec.x86BoolEnc 12 2; Zig.Bytes.item (Zig.Vec (Bool) 12) i63 1 2 (0 : BitVec 64) >>= fun bs => Zig.Bytes.get (Zig.Vec (Bool) 12) bs 0))
            let i65 ← Zig.callR (Zig.vindex i64.lanes (9 : BitVec 64))
            let i66 ← pure (if i65 then 1 else 0 : BitVec 1)
            let i67 ← Zig.intCast false false 64 i66 (safe := false)
            let i68 ← pure (Zig.shl i67 (9 : BitVec 6))
            let i69 ← pure (i62 ||| i68)
            let _i70 ← modify (fun s => { s with r := i69 })
            pure .br61) : Zig.MM boolAtLocals boolAtExit) with
          | .br61 => (do
            match ← ((do
              let i73 ← pure ((← get).r)
              let i74 ← Zig.callM (Zig.loadCopy (Vector (Zig.Vec (Bool) 12) 1) 2 2 i2 (Zig.Bytes.Copy.items 1 2 ((letI : Zig.Enc (Zig.Vec (Bool) 12) := Zig.Vec.x86BoolEnc 12 2; Zig.Bytes.Copy.leaf (Zig.Vec (Bool) 12)))))
              let i75 ← Zig.callR ((letI : Zig.Enc (Zig.Vec (Bool) 12) := Zig.Vec.x86BoolEnc 12 2; Zig.Bytes.item (Zig.Vec (Bool) 12) i74 1 2 (0 : BitVec 64) >>= fun bs => Zig.Bytes.get (Zig.Vec (Bool) 12) bs 0))
              let i76 ← Zig.callR (Zig.vindex i75.lanes (10 : BitVec 64))
              let i77 ← pure (if i76 then 1 else 0 : BitVec 1)
              let i78 ← Zig.intCast false false 64 i77 (safe := false)
              let i79 ← pure (Zig.shl i78 (10 : BitVec 6))
              let i80 ← pure (i73 ||| i79)
              let _i81 ← modify (fun s => { s with r := i80 })
              pure .br72) : Zig.MM boolAtLocals boolAtExit) with
            | .br72 => (do
              match ← ((do
                let i84 ← pure ((← get).r)
                let i85 ← Zig.callM (Zig.loadCopy (Vector (Zig.Vec (Bool) 12) 1) 2 2 i2 (Zig.Bytes.Copy.items 1 2 ((letI : Zig.Enc (Zig.Vec (Bool) 12) := Zig.Vec.x86BoolEnc 12 2; Zig.Bytes.Copy.leaf (Zig.Vec (Bool) 12)))))
                let i86 ← Zig.callR ((letI : Zig.Enc (Zig.Vec (Bool) 12) := Zig.Vec.x86BoolEnc 12 2; Zig.Bytes.item (Zig.Vec (Bool) 12) i85 1 2 (0 : BitVec 64) >>= fun bs => Zig.Bytes.get (Zig.Vec (Bool) 12) bs 0))
                let i87 ← Zig.callR (Zig.vindex i86.lanes (11 : BitVec 64))
                let i88 ← pure (if i87 then 1 else 0 : BitVec 1)
                let i89 ← Zig.intCast false false 64 i88 (safe := false)
                let i90 ← pure (Zig.shl i89 (11 : BitVec 6))
                let i91 ← pure (i84 ||| i90)
                let _i92 ← modify (fun s => { s with r := i91 })
                pure .br83) : Zig.MM boolAtLocals boolAtExit) with
              | .br83 => (do
                let i94 ← pure ((← get).r)
                pure (.ret i94))
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM boolAtLocals boolAtExit).run' { (default : boolAtLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] boolAt

structure word__anon_f0ce03df17fcLocals where
  r : BitVec 64
  deriving Inhabited

inductive word__anon_f0ce03df17fcExit where
  | ret (v : BitVec 64)
  | br3
  | br10
  | br18
  | br26
  | br34
  | br42
  | br50
  | br58

def word__anon_f0ce03df17fc (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with r := (0 : BitVec 64) })
    match ← ((do
      let i4 ← pure ((← get).r)
      let i5 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (0 : BitVec 64)))
      let i6 ← Zig.intCast false false 64 i5 (safe := false)
      let i7 ← pure (i4 ||| i6)
      let _i8 ← modify (fun s => { s with r := i7 })
      pure .br3) : Zig.MM word__anon_f0ce03df17fcLocals word__anon_f0ce03df17fcExit) with
    | .br3 => (do
      match ← ((do
        let i11 ← pure ((← get).r)
        let i12 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (1 : BitVec 64)))
        let i13 ← Zig.intCast false false 64 i12 (safe := false)
        let i14 ← pure (Zig.shl i13 (8 : BitVec 6))
        let i15 ← pure (i11 ||| i14)
        let _i16 ← modify (fun s => { s with r := i15 })
        pure .br10) : Zig.MM word__anon_f0ce03df17fcLocals word__anon_f0ce03df17fcExit) with
      | .br10 => (do
        match ← ((do
          let i19 ← pure ((← get).r)
          let i20 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (2 : BitVec 64)))
          let i21 ← Zig.intCast false false 64 i20 (safe := false)
          let i22 ← pure (Zig.shl i21 (16 : BitVec 6))
          let i23 ← pure (i19 ||| i22)
          let _i24 ← modify (fun s => { s with r := i23 })
          pure .br18) : Zig.MM word__anon_f0ce03df17fcLocals word__anon_f0ce03df17fcExit) with
        | .br18 => (do
          match ← ((do
            let i27 ← pure ((← get).r)
            let i28 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (3 : BitVec 64)))
            let i29 ← Zig.intCast false false 64 i28 (safe := false)
            let i30 ← pure (Zig.shl i29 (24 : BitVec 6))
            let i31 ← pure (i27 ||| i30)
            let _i32 ← modify (fun s => { s with r := i31 })
            pure .br26) : Zig.MM word__anon_f0ce03df17fcLocals word__anon_f0ce03df17fcExit) with
          | .br26 => (do
            match ← ((do
              let i35 ← pure ((← get).r)
              let i36 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (4 : BitVec 64)))
              let i37 ← Zig.intCast false false 64 i36 (safe := false)
              let i38 ← pure (Zig.shl i37 (32 : BitVec 6))
              let i39 ← pure (i35 ||| i38)
              let _i40 ← modify (fun s => { s with r := i39 })
              pure .br34) : Zig.MM word__anon_f0ce03df17fcLocals word__anon_f0ce03df17fcExit) with
            | .br34 => (do
              match ← ((do
                let i43 ← pure ((← get).r)
                let i44 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (5 : BitVec 64)))
                let i45 ← Zig.intCast false false 64 i44 (safe := false)
                let i46 ← pure (Zig.shl i45 (40 : BitVec 6))
                let i47 ← pure (i43 ||| i46)
                let _i48 ← modify (fun s => { s with r := i47 })
                pure .br42) : Zig.MM word__anon_f0ce03df17fcLocals word__anon_f0ce03df17fcExit) with
              | .br42 => (do
                match ← ((do
                  let i51 ← pure ((← get).r)
                  let i52 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (6 : BitVec 64)))
                  let i53 ← Zig.intCast false false 64 i52 (safe := false)
                  let i54 ← pure (Zig.shl i53 (48 : BitVec 6))
                  let i55 ← pure (i51 ||| i54)
                  let _i56 ← modify (fun s => { s with r := i55 })
                  pure .br50) : Zig.MM word__anon_f0ce03df17fcLocals word__anon_f0ce03df17fcExit) with
                | .br50 => (do
                  match ← ((do
                    let i59 ← pure ((← get).r)
                    let i60 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (7 : BitVec 64)))
                    let i61 ← Zig.intCast false false 64 i60 (safe := false)
                    let i62 ← pure (Zig.shl i61 (56 : BitVec 6))
                    let i63 ← pure (i59 ||| i62)
                    let _i64 ← modify (fun s => { s with r := i63 })
                    pure .br58) : Zig.MM word__anon_f0ce03df17fcLocals word__anon_f0ce03df17fcExit) with
                  | .br58 => (do
                    let i66 ← pure ((← get).r)
                    pure (.ret i66))
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM word__anon_f0ce03df17fcLocals word__anon_f0ce03df17fcExit).run' (default : word__anon_f0ce03df17fcLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] word__anon_f0ce03df17fc

structure f80AtLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive f80AtExit where
  | ret (v : BitVec 64)
  | br11
  | br23
  | br33

def f80At (p0 : BitVec 64) (p1 : Zig.F64) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 32 16
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← (letI : Zig.Enc (Vector (Zig.Vec (Zig.F80) 2) 1) := Zig.Enc.vectorWith 1 (@Zig.Vec.stridedEnc (Zig.F80) ((inferInstance : Zig.Enc (Zig.F80))) 2 16); Zig.storeUndef (Vector (Zig.Vec (Zig.F80) 2) 1) 16 i2)
    let i4 ← pure i2
    let i5 ← pure i4
    let _i6 ← Zig.store (α := Zig.F80) 16 i5 (Zig.Float.ofBits (302240678275694148452352 : BitVec 80) : Zig.F80)
    let i7 ← pure i4
    let _i8 ← Zig.store (α := Zig.F80) 16 (i7.add 16) (Zig.Float.ofBits (906722034827082445357056 : BitVec 80) : Zig.F80)
    let i9 ← pure i2
    let i10 ← pure (Zig.lt false p0 (2 : BitVec 64))
    match ← ((do
      if i10 then (do
        pure .br11)
      else (do
        throw (.site f80AtLocals 14 .outOfBounds))) : Zig.MM f80AtLocals f80AtExit) with
    | .br11 => (do
      let i16 ← Zig.Float.convChk .f80 p1
      let _i17 ← Zig.storeCellAt (α := Zig.F80) 2 16 16 i9 p0 i16
      let i18 ← pure (i2)
      let i19 ← pure (i18)
      let i20 ← pure i19
      let i21 ← pure (i20)
      let i22 ← pure (Zig.le false (8 : BitVec 64) (32 : BitVec 64))
      match ← ((do
        if i22 then (do
          pure .br23)
        else (do
          throw (.site f80AtLocals 26 .outOfBounds))) : Zig.MM f80AtLocals f80AtExit) with
      | .br23 => (do
        let i28 ← Zig.callM (word__anon_f0ce03df17fc i21)
        let i29 ← pure (i18)
        let i30 ← Zig.callM (Zig.ptrProject i29 (·.elem 1 (16 : BitVec 64)))
        let i31 ← pure (i30)
        let i32 ← pure (Zig.le false (24 : BitVec 64) (32 : BitVec 64))
        match ← ((do
          if i32 then (do
            pure .br33)
          else (do
            throw (.site f80AtLocals 36 .outOfBounds))) : Zig.MM f80AtLocals f80AtExit) with
        | .br33 => (do
          let i38 ← Zig.callM (word__anon_f0ce03df17fc i31)
          let i39 ← pure (Zig.shr false i38 (1 : BitVec 6))
          let i40 ← pure (i28 ^^^ i39)
          pure (.ret i40))
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM f80AtLocals f80AtExit).run' { (default : f80AtLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] f80At

structure i24AtLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive i24AtExit where
  | ret (v : BitVec 64)
  | br13
  | br25

def i24At (p0 : BitVec 64) (p1 : BitVec 32) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 16 16
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← (letI : Zig.Enc (Vector (Zig.Vec (BitVec 24) 3) 1) := Zig.Enc.vectorWith 1 (@Zig.Vec.stridedEnc (BitVec 24) (Zig.intEncExt .little true 24) 3 16); Zig.storeUndef (Vector (Zig.Vec (BitVec 24) 3) 1) 16 i2)
    let i4 ← pure i2
    let i5 ← pure i4
    let _i6 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; Zig.store (α := BitVec 24) 16 i5 (-(1 : BitVec 24)))
    let i7 ← pure i4
    let _i8 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; Zig.store (α := BitVec 24) 4 (i7.add 4) (2 : BitVec 24))
    let i9 ← pure i4
    let _i10 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; Zig.store (α := BitVec 24) 8 (i9.add 8) (-(3 : BitVec 24)))
    let i11 ← pure i2
    let i12 ← pure (Zig.lt false p0 (3 : BitVec 64))
    match ← ((do
      if i12 then (do
        pure .br13)
      else (do
        throw (.site i24AtLocals 16 .outOfBounds))) : Zig.MM i24AtLocals i24AtExit) with
    | .br13 => (do
      let i18 ← pure (Zig.trunc 24 p1)
      let _i19 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; Zig.storeCellAt (α := BitVec 24) 3 4 4 i11 p0 i18)
      let i20 ← pure (i2)
      let i21 ← pure (i20)
      let i22 ← Zig.callM (Zig.ptrProject i21 (·.elem 1 (4 : BitVec 64)))
      let i23 ← pure (i22)
      let i24 ← pure (Zig.le false (12 : BitVec 64) (16 : BitVec 64))
      match ← ((do
        if i24 then (do
          pure .br25)
        else (do
          throw (.site i24AtLocals 28 .outOfBounds))) : Zig.MM i24AtLocals i24AtExit) with
      | .br25 => (do
        let i30 ← Zig.callM (word__anon_f0ce03df17fc i23)
        pure (.ret i30))
      | e => pure e)
    | e => pure e) : Zig.MM i24AtLocals i24AtExit).run' { (default : i24AtLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] i24At

structure u9AtLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u9AtExit where
  | ret (v : BitVec 64)
  | br15
  | br27

def u9At (p0 : BitVec 64) (p1 : BitVec 16) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 16 16
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← (letI : Zig.Enc (Vector (Zig.Vec (BitVec 9) 4) 1) := Zig.Enc.vectorWith 1 (@Zig.Vec.stridedEnc (BitVec 9) (Zig.intEncExt .little false 9) 4 16); Zig.storeUndef (Vector (Zig.Vec (BitVec 9) 4) 1) 16 i2)
    let i4 ← pure i2
    let i5 ← pure i4
    let _i6 ← (letI : Zig.Enc (BitVec 9) := Zig.intEncExt .little false 9; Zig.store (α := BitVec 9) 16 i5 (257 : BitVec 9))
    let i7 ← pure i4
    let _i8 ← (letI : Zig.Enc (BitVec 9) := Zig.intEncExt .little false 9; Zig.store (α := BitVec 9) 2 (i7.add 2) (258 : BitVec 9))
    let i9 ← pure i4
    let _i10 ← (letI : Zig.Enc (BitVec 9) := Zig.intEncExt .little false 9; Zig.store (α := BitVec 9) 4 (i9.add 4) (259 : BitVec 9))
    let i11 ← pure i4
    let _i12 ← (letI : Zig.Enc (BitVec 9) := Zig.intEncExt .little false 9; Zig.store (α := BitVec 9) 2 (i11.add 6) (260 : BitVec 9))
    let i13 ← pure i2
    let i14 ← pure (Zig.lt false p0 (4 : BitVec 64))
    match ← ((do
      if i14 then (do
        pure .br15)
      else (do
        throw (.site u9AtLocals 18 .outOfBounds))) : Zig.MM u9AtLocals u9AtExit) with
    | .br15 => (do
      let i20 ← pure (Zig.trunc 9 p1)
      let _i21 ← (letI : Zig.Enc (BitVec 9) := Zig.intEncExt .little false 9; Zig.storeCellAt (α := BitVec 9) 4 2 2 i13 p0 i20)
      let i22 ← pure (i2)
      let i23 ← pure (i22)
      let i24 ← pure i23
      let i25 ← pure (i24)
      let i26 ← pure (Zig.le false (8 : BitVec 64) (16 : BitVec 64))
      match ← ((do
        if i26 then (do
          pure .br27)
        else (do
          throw (.site u9AtLocals 30 .outOfBounds))) : Zig.MM u9AtLocals u9AtExit) with
      | .br27 => (do
        let i32 ← Zig.callM (word__anon_f0ce03df17fc i25)
        pure (.ret i32))
      | e => pure e)
    | e => pure e) : Zig.MM u9AtLocals u9AtExit).run' { (default : u9AtLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] u9At

end StridedRuntime