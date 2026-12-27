-- air2lean-profile: {"admission":"unqualified-build-mode","correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_x86_64","build_mode":"Debug","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
import ZigLean


namespace StridedLanes

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: strided_lanes.global
  ((letI : Zig.Enc (Vector (Zig.Vec (BitVec 24) 3) 1) := Zig.Enc.vectorWith 1 (@Zig.Vec.stridedEnc (BitVec 24) (Zig.intEncExt .little false 24) 3 16); Zig.Enc.encode ((#v[((⟨#v[(1118481 : BitVec 24), (2236962 : BitVec 24), (3355443 : BitVec 24)]⟩) : Zig.Vec (BitVec 24) 3)] : Vector (Zig.Vec (BitVec 24) 3) 1) : Vector (Zig.Vec (BitVec 24) 3) 1)), 4, .global)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

structure bits64Locals where
  deriving Inhabited

inductive bits64Exit where
  | ret (v : BitVec 64)

def bits64 (p0 : Zig.F64) : Zig.Result (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.Float.toBits? p0
    pure (.ret i1)) : Zig.M bits64Locals bits64Exit).run' (default : bits64Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] bits64

structure put__anon_28822bbe32e5Locals where
  deriving Inhabited

inductive put__anon_28822bbe32e5Exit where
  | ret

def put__anon_28822bbe32e5 (p0 : Zig.Ptr) (p1 : Bool) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← Zig.storeLane (α := Bool) 3 1 16 p0 p1
    pure .ret) : Zig.MM put__anon_28822bbe32e5Locals put__anon_28822bbe32e5Exit).run' (default : put__anon_28822bbe32e5Locals)
  match e with
  | .ret => pure ()

attribute [zig_run] put__anon_28822bbe32e5

structure word__anon_371e4350182aLocals where
  r : BitVec 64
  deriving Inhabited

inductive word__anon_371e4350182aExit where
  | ret (v : BitVec 64)
  | br3
  | br10

def word__anon_371e4350182a (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with r := (0 : BitVec 64) })
    match ← ((do
      let i4 ← pure ((← get).r)
      let i5 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (0 : BitVec 64)))
      let i6 ← Zig.intCast false false 64 i5 (safe := false)
      let i7 ← pure (i4 ||| i6)
      let _i8 ← modify (fun s => { s with r := i7 })
      pure .br3) : Zig.MM word__anon_371e4350182aLocals word__anon_371e4350182aExit) with
    | .br3 => (do
      match ← ((do
        let i11 ← pure ((← get).r)
        let i12 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (1 : BitVec 64)))
        let i13 ← Zig.intCast false false 64 i12 (safe := false)
        let i14 ← pure (Zig.shl i13 (8 : BitVec 6))
        let i15 ← pure (i11 ||| i14)
        let _i16 ← modify (fun s => { s with r := i15 })
        pure .br10) : Zig.MM word__anon_371e4350182aLocals word__anon_371e4350182aExit) with
      | .br10 => (do
        let i18 ← pure ((← get).r)
        pure (.ret i18))
      | e => pure e)
    | e => pure e) : Zig.MM word__anon_371e4350182aLocals word__anon_371e4350182aExit).run' (default : word__anon_371e4350182aLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] word__anon_371e4350182a

structure get__anon_5b3fa7f7d5edLocals where
  deriving Inhabited

inductive get__anon_5b3fa7f7d5edExit where
  | ret (v : Bool)

def get__anon_5b3fa7f7d5ed (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 3 1 0 p0
    pure (.ret i1)) : Zig.MM get__anon_5b3fa7f7d5edLocals get__anon_5b3fa7f7d5edExit).run' (default : get__anon_5b3fa7f7d5edLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_5b3fa7f7d5ed

structure get__anon_aeac7e960342Locals where
  deriving Inhabited

inductive get__anon_aeac7e960342Exit where
  | ret (v : Bool)

def get__anon_aeac7e960342 (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 3 1 1 p0
    pure (.ret i1)) : Zig.MM get__anon_aeac7e960342Locals get__anon_aeac7e960342Exit).run' (default : get__anon_aeac7e960342Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_aeac7e960342

structure get__anon_8223464e3f03Locals where
  deriving Inhabited

inductive get__anon_8223464e3f03Exit where
  | ret (v : Bool)

def get__anon_8223464e3f03 (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 3 1 2 p0
    pure (.ret i1)) : Zig.MM get__anon_8223464e3f03Locals get__anon_8223464e3f03Exit).run' (default : get__anon_8223464e3f03Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_8223464e3f03

structure get__anon_15ed86ce48b5Locals where
  deriving Inhabited

inductive get__anon_15ed86ce48b5Exit where
  | ret (v : Bool)

def get__anon_15ed86ce48b5 (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 3 1 3 p0
    pure (.ret i1)) : Zig.MM get__anon_15ed86ce48b5Locals get__anon_15ed86ce48b5Exit).run' (default : get__anon_15ed86ce48b5Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_15ed86ce48b5

structure get__anon_f884f0275e5aLocals where
  deriving Inhabited

inductive get__anon_f884f0275e5aExit where
  | ret (v : Bool)

def get__anon_f884f0275e5a (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 3 1 4 p0
    pure (.ret i1)) : Zig.MM get__anon_f884f0275e5aLocals get__anon_f884f0275e5aExit).run' (default : get__anon_f884f0275e5aLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_f884f0275e5a

structure get__anon_d32e6c15ab61Locals where
  deriving Inhabited

inductive get__anon_d32e6c15ab61Exit where
  | ret (v : Bool)

def get__anon_d32e6c15ab61 (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 3 1 5 p0
    pure (.ret i1)) : Zig.MM get__anon_d32e6c15ab61Locals get__anon_d32e6c15ab61Exit).run' (default : get__anon_d32e6c15ab61Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_d32e6c15ab61

structure get__anon_354334f7eb04Locals where
  deriving Inhabited

inductive get__anon_354334f7eb04Exit where
  | ret (v : Bool)

def get__anon_354334f7eb04 (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 3 1 6 p0
    pure (.ret i1)) : Zig.MM get__anon_354334f7eb04Locals get__anon_354334f7eb04Exit).run' (default : get__anon_354334f7eb04Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_354334f7eb04

structure get__anon_71b944a30f2cLocals where
  deriving Inhabited

inductive get__anon_71b944a30f2cExit where
  | ret (v : Bool)

def get__anon_71b944a30f2c (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 3 1 7 p0
    pure (.ret i1)) : Zig.MM get__anon_71b944a30f2cLocals get__anon_71b944a30f2cExit).run' (default : get__anon_71b944a30f2cLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_71b944a30f2c

structure get__anon_19f59f14a208Locals where
  deriving Inhabited

inductive get__anon_19f59f14a208Exit where
  | ret (v : Bool)

def get__anon_19f59f14a208 (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 3 1 8 p0
    pure (.ret i1)) : Zig.MM get__anon_19f59f14a208Locals get__anon_19f59f14a208Exit).run' (default : get__anon_19f59f14a208Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_19f59f14a208

structure get__anon_5ab96ed69852Locals where
  deriving Inhabited

inductive get__anon_5ab96ed69852Exit where
  | ret (v : Bool)

def get__anon_5ab96ed69852 (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 3 1 9 p0
    pure (.ret i1)) : Zig.MM get__anon_5ab96ed69852Locals get__anon_5ab96ed69852Exit).run' (default : get__anon_5ab96ed69852Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_5ab96ed69852

structure get__anon_63b3e021e981Locals where
  deriving Inhabited

inductive get__anon_63b3e021e981Exit where
  | ret (v : Bool)

def get__anon_63b3e021e981 (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 3 1 10 p0
    pure (.ret i1)) : Zig.MM get__anon_63b3e021e981Locals get__anon_63b3e021e981Exit).run' (default : get__anon_63b3e021e981Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_63b3e021e981

structure get__anon_dd7671b44bdaLocals where
  deriving Inhabited

inductive get__anon_dd7671b44bdaExit where
  | ret (v : Bool)

def get__anon_dd7671b44bda (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 3 1 11 p0
    pure (.ret i1)) : Zig.MM get__anon_dd7671b44bdaLocals get__anon_dd7671b44bdaExit).run' (default : get__anon_dd7671b44bdaLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_dd7671b44bda

structure get__anon_309cd10a7c6bLocals where
  deriving Inhabited

inductive get__anon_309cd10a7c6bExit where
  | ret (v : Bool)

def get__anon_309cd10a7c6b (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 3 1 12 p0
    pure (.ret i1)) : Zig.MM get__anon_309cd10a7c6bLocals get__anon_309cd10a7c6bExit).run' (default : get__anon_309cd10a7c6bLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_309cd10a7c6b

structure get__anon_d02783d5ef2fLocals where
  deriving Inhabited

inductive get__anon_d02783d5ef2fExit where
  | ret (v : Bool)

def get__anon_d02783d5ef2f (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 3 1 13 p0
    pure (.ret i1)) : Zig.MM get__anon_d02783d5ef2fLocals get__anon_d02783d5ef2fExit).run' (default : get__anon_d02783d5ef2fLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_d02783d5ef2f

structure get__anon_4d620d1a191dLocals where
  deriving Inhabited

inductive get__anon_4d620d1a191dExit where
  | ret (v : Bool)

def get__anon_4d620d1a191d (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 3 1 14 p0
    pure (.ret i1)) : Zig.MM get__anon_4d620d1a191dLocals get__anon_4d620d1a191dExit).run' (default : get__anon_4d620d1a191dLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_4d620d1a191d

structure get__anon_65c92ee7c01cLocals where
  deriving Inhabited

inductive get__anon_65c92ee7c01cExit where
  | ret (v : Bool)

def get__anon_65c92ee7c01c (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 3 1 15 p0
    pure (.ret i1)) : Zig.MM get__anon_65c92ee7c01cLocals get__anon_65c92ee7c01cExit).run' (default : get__anon_65c92ee7c01cLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_65c92ee7c01c

structure get__anon_a14a158af09aLocals where
  deriving Inhabited

inductive get__anon_a14a158af09aExit where
  | ret (v : Bool)

def get__anon_a14a158af09a (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 3 1 16 p0
    pure (.ret i1)) : Zig.MM get__anon_a14a158af09aLocals get__anon_a14a158af09aExit).run' (default : get__anon_a14a158af09aLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_a14a158af09a

structure laneBits__anon_f697dd92270aLocals where
  r : BitVec 64
  deriving Inhabited

inductive laneBits__anon_f697dd92270aExit where
  | ret (v : BitVec 64)
  | br3
  | br12
  | br22
  | br32
  | br42
  | br52
  | br62
  | br72
  | br82
  | br92
  | br102
  | br112
  | br122
  | br132
  | br142
  | br152
  | br162

def laneBits__anon_f697dd92270a (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with r := (0 : BitVec 64) })
    match ← ((do
      let i4 ← pure ((← get).r)
      let i5 ← pure p0
      let i6 ← Zig.callM (get__anon_5b3fa7f7d5ed i5)
      let i7 ← pure (if i6 then 1 else 0 : BitVec 1)
      let i8 ← Zig.intCast false false 64 i7 (safe := false)
      let i9 ← pure (i4 ||| i8)
      let _i10 ← modify (fun s => { s with r := i9 })
      pure .br3) : Zig.MM laneBits__anon_f697dd92270aLocals laneBits__anon_f697dd92270aExit) with
    | .br3 => (do
      match ← ((do
        let i13 ← pure ((← get).r)
        let i14 ← pure p0
        let i15 ← Zig.callM (get__anon_aeac7e960342 i14)
        let i16 ← pure (if i15 then 1 else 0 : BitVec 1)
        let i17 ← Zig.intCast false false 64 i16 (safe := false)
        let i18 ← pure (Zig.shl i17 (1 : BitVec 6))
        let i19 ← pure (i13 ||| i18)
        let _i20 ← modify (fun s => { s with r := i19 })
        pure .br12) : Zig.MM laneBits__anon_f697dd92270aLocals laneBits__anon_f697dd92270aExit) with
      | .br12 => (do
        match ← ((do
          let i23 ← pure ((← get).r)
          let i24 ← pure p0
          let i25 ← Zig.callM (get__anon_8223464e3f03 i24)
          let i26 ← pure (if i25 then 1 else 0 : BitVec 1)
          let i27 ← Zig.intCast false false 64 i26 (safe := false)
          let i28 ← pure (Zig.shl i27 (2 : BitVec 6))
          let i29 ← pure (i23 ||| i28)
          let _i30 ← modify (fun s => { s with r := i29 })
          pure .br22) : Zig.MM laneBits__anon_f697dd92270aLocals laneBits__anon_f697dd92270aExit) with
        | .br22 => (do
          match ← ((do
            let i33 ← pure ((← get).r)
            let i34 ← pure p0
            let i35 ← Zig.callM (get__anon_15ed86ce48b5 i34)
            let i36 ← pure (if i35 then 1 else 0 : BitVec 1)
            let i37 ← Zig.intCast false false 64 i36 (safe := false)
            let i38 ← pure (Zig.shl i37 (3 : BitVec 6))
            let i39 ← pure (i33 ||| i38)
            let _i40 ← modify (fun s => { s with r := i39 })
            pure .br32) : Zig.MM laneBits__anon_f697dd92270aLocals laneBits__anon_f697dd92270aExit) with
          | .br32 => (do
            match ← ((do
              let i43 ← pure ((← get).r)
              let i44 ← pure p0
              let i45 ← Zig.callM (get__anon_f884f0275e5a i44)
              let i46 ← pure (if i45 then 1 else 0 : BitVec 1)
              let i47 ← Zig.intCast false false 64 i46 (safe := false)
              let i48 ← pure (Zig.shl i47 (4 : BitVec 6))
              let i49 ← pure (i43 ||| i48)
              let _i50 ← modify (fun s => { s with r := i49 })
              pure .br42) : Zig.MM laneBits__anon_f697dd92270aLocals laneBits__anon_f697dd92270aExit) with
            | .br42 => (do
              match ← ((do
                let i53 ← pure ((← get).r)
                let i54 ← pure p0
                let i55 ← Zig.callM (get__anon_d32e6c15ab61 i54)
                let i56 ← pure (if i55 then 1 else 0 : BitVec 1)
                let i57 ← Zig.intCast false false 64 i56 (safe := false)
                let i58 ← pure (Zig.shl i57 (5 : BitVec 6))
                let i59 ← pure (i53 ||| i58)
                let _i60 ← modify (fun s => { s with r := i59 })
                pure .br52) : Zig.MM laneBits__anon_f697dd92270aLocals laneBits__anon_f697dd92270aExit) with
              | .br52 => (do
                match ← ((do
                  let i63 ← pure ((← get).r)
                  let i64 ← pure p0
                  let i65 ← Zig.callM (get__anon_354334f7eb04 i64)
                  let i66 ← pure (if i65 then 1 else 0 : BitVec 1)
                  let i67 ← Zig.intCast false false 64 i66 (safe := false)
                  let i68 ← pure (Zig.shl i67 (6 : BitVec 6))
                  let i69 ← pure (i63 ||| i68)
                  let _i70 ← modify (fun s => { s with r := i69 })
                  pure .br62) : Zig.MM laneBits__anon_f697dd92270aLocals laneBits__anon_f697dd92270aExit) with
                | .br62 => (do
                  match ← ((do
                    let i73 ← pure ((← get).r)
                    let i74 ← pure p0
                    let i75 ← Zig.callM (get__anon_71b944a30f2c i74)
                    let i76 ← pure (if i75 then 1 else 0 : BitVec 1)
                    let i77 ← Zig.intCast false false 64 i76 (safe := false)
                    let i78 ← pure (Zig.shl i77 (7 : BitVec 6))
                    let i79 ← pure (i73 ||| i78)
                    let _i80 ← modify (fun s => { s with r := i79 })
                    pure .br72) : Zig.MM laneBits__anon_f697dd92270aLocals laneBits__anon_f697dd92270aExit) with
                  | .br72 => (do
                    match ← ((do
                      let i83 ← pure ((← get).r)
                      let i84 ← pure p0
                      let i85 ← Zig.callM (get__anon_19f59f14a208 i84)
                      let i86 ← pure (if i85 then 1 else 0 : BitVec 1)
                      let i87 ← Zig.intCast false false 64 i86 (safe := false)
                      let i88 ← pure (Zig.shl i87 (8 : BitVec 6))
                      let i89 ← pure (i83 ||| i88)
                      let _i90 ← modify (fun s => { s with r := i89 })
                      pure .br82) : Zig.MM laneBits__anon_f697dd92270aLocals laneBits__anon_f697dd92270aExit) with
                    | .br82 => (do
                      match ← ((do
                        let i93 ← pure ((← get).r)
                        let i94 ← pure p0
                        let i95 ← Zig.callM (get__anon_5ab96ed69852 i94)
                        let i96 ← pure (if i95 then 1 else 0 : BitVec 1)
                        let i97 ← Zig.intCast false false 64 i96 (safe := false)
                        let i98 ← pure (Zig.shl i97 (9 : BitVec 6))
                        let i99 ← pure (i93 ||| i98)
                        let _i100 ← modify (fun s => { s with r := i99 })
                        pure .br92) : Zig.MM laneBits__anon_f697dd92270aLocals laneBits__anon_f697dd92270aExit) with
                      | .br92 => (do
                        match ← ((do
                          let i103 ← pure ((← get).r)
                          let i104 ← pure p0
                          let i105 ← Zig.callM (get__anon_63b3e021e981 i104)
                          let i106 ← pure (if i105 then 1 else 0 : BitVec 1)
                          let i107 ← Zig.intCast false false 64 i106 (safe := false)
                          let i108 ← pure (Zig.shl i107 (10 : BitVec 6))
                          let i109 ← pure (i103 ||| i108)
                          let _i110 ← modify (fun s => { s with r := i109 })
                          pure .br102) : Zig.MM laneBits__anon_f697dd92270aLocals laneBits__anon_f697dd92270aExit) with
                        | .br102 => (do
                          match ← ((do
                            let i113 ← pure ((← get).r)
                            let i114 ← pure p0
                            let i115 ← Zig.callM (get__anon_dd7671b44bda i114)
                            let i116 ← pure (if i115 then 1 else 0 : BitVec 1)
                            let i117 ← Zig.intCast false false 64 i116 (safe := false)
                            let i118 ← pure (Zig.shl i117 (11 : BitVec 6))
                            let i119 ← pure (i113 ||| i118)
                            let _i120 ← modify (fun s => { s with r := i119 })
                            pure .br112) : Zig.MM laneBits__anon_f697dd92270aLocals laneBits__anon_f697dd92270aExit) with
                          | .br112 => (do
                            match ← ((do
                              let i123 ← pure ((← get).r)
                              let i124 ← pure p0
                              let i125 ← Zig.callM (get__anon_309cd10a7c6b i124)
                              let i126 ← pure (if i125 then 1 else 0 : BitVec 1)
                              let i127 ← Zig.intCast false false 64 i126 (safe := false)
                              let i128 ← pure (Zig.shl i127 (12 : BitVec 6))
                              let i129 ← pure (i123 ||| i128)
                              let _i130 ← modify (fun s => { s with r := i129 })
                              pure .br122) : Zig.MM laneBits__anon_f697dd92270aLocals laneBits__anon_f697dd92270aExit) with
                            | .br122 => (do
                              match ← ((do
                                let i133 ← pure ((← get).r)
                                let i134 ← pure p0
                                let i135 ← Zig.callM (get__anon_d02783d5ef2f i134)
                                let i136 ← pure (if i135 then 1 else 0 : BitVec 1)
                                let i137 ← Zig.intCast false false 64 i136 (safe := false)
                                let i138 ← pure (Zig.shl i137 (13 : BitVec 6))
                                let i139 ← pure (i133 ||| i138)
                                let _i140 ← modify (fun s => { s with r := i139 })
                                pure .br132) : Zig.MM laneBits__anon_f697dd92270aLocals laneBits__anon_f697dd92270aExit) with
                              | .br132 => (do
                                match ← ((do
                                  let i143 ← pure ((← get).r)
                                  let i144 ← pure p0
                                  let i145 ← Zig.callM (get__anon_4d620d1a191d i144)
                                  let i146 ← pure (if i145 then 1 else 0 : BitVec 1)
                                  let i147 ← Zig.intCast false false 64 i146 (safe := false)
                                  let i148 ← pure (Zig.shl i147 (14 : BitVec 6))
                                  let i149 ← pure (i143 ||| i148)
                                  let _i150 ← modify (fun s => { s with r := i149 })
                                  pure .br142) : Zig.MM laneBits__anon_f697dd92270aLocals laneBits__anon_f697dd92270aExit) with
                                | .br142 => (do
                                  match ← ((do
                                    let i153 ← pure ((← get).r)
                                    let i154 ← pure p0
                                    let i155 ← Zig.callM (get__anon_65c92ee7c01c i154)
                                    let i156 ← pure (if i155 then 1 else 0 : BitVec 1)
                                    let i157 ← Zig.intCast false false 64 i156 (safe := false)
                                    let i158 ← pure (Zig.shl i157 (15 : BitVec 6))
                                    let i159 ← pure (i153 ||| i158)
                                    let _i160 ← modify (fun s => { s with r := i159 })
                                    pure .br152) : Zig.MM laneBits__anon_f697dd92270aLocals laneBits__anon_f697dd92270aExit) with
                                  | .br152 => (do
                                    match ← ((do
                                      let i163 ← pure ((← get).r)
                                      let i164 ← pure p0
                                      let i165 ← Zig.callM (get__anon_a14a158af09a i164)
                                      let i166 ← pure (if i165 then 1 else 0 : BitVec 1)
                                      let i167 ← Zig.intCast false false 64 i166 (safe := false)
                                      let i168 ← pure (Zig.shl i167 (16 : BitVec 6))
                                      let i169 ← pure (i163 ||| i168)
                                      let _i170 ← modify (fun s => { s with r := i169 })
                                      pure .br162) : Zig.MM laneBits__anon_f697dd92270aLocals laneBits__anon_f697dd92270aExit) with
                                    | .br162 => (do
                                      let i172 ← pure ((← get).r)
                                      pure (.ret i172))
                                    | e => pure e)
                                  | e => pure e)
                                | e => pure e)
                              | e => pure e)
                            | e => pure e)
                          | e => pure e)
                        | e => pure e)
                      | e => pure e)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM laneBits__anon_f697dd92270aLocals laneBits__anon_f697dd92270aExit).run' (default : laneBits__anon_f697dd92270aLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] laneBits__anon_f697dd92270a

structure get__anon_948cea3f1a62Locals where
  deriving Inhabited

inductive get__anon_948cea3f1a62Exit where
  | ret (v : Bool)

def get__anon_948cea3f1a62 (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 3 1 16 p0
    pure (.ret i1)) : Zig.MM get__anon_948cea3f1a62Locals get__anon_948cea3f1a62Exit).run' (default : get__anon_948cea3f1a62Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_948cea3f1a62

structure get__anon_0c4fbb53b33fLocals where
  deriving Inhabited

inductive get__anon_0c4fbb53b33fExit where
  | ret (v : Bool)

def get__anon_0c4fbb53b33f (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 3 1 0 p0
    pure (.ret i1)) : Zig.MM get__anon_0c4fbb53b33fLocals get__anon_0c4fbb53b33fExit).run' (default : get__anon_0c4fbb53b33fLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_0c4fbb53b33f

structure bool17LanesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive bool17LanesExit where
  | ret (v : BitVec 64)

def bool17Lanes (p0 : Bool) (p1 : Bool) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 4 4
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← (letI : Zig.Enc (Vector (Zig.Vec (Bool) 17) 1) := Zig.Enc.vectorWith 1 (Zig.Vec.x86BoolEnc 17 4); Zig.storeUndef (Vector (Zig.Vec (Bool) 17) 1) 4 i2)
    let i4 ← pure i2
    let i5 ← pure i4
    let _i6 ← Zig.storeLane (α := Bool) 3 1 0 i5 p0
    let i7 ← pure i4
    let _i8 ← Zig.storeLane (α := Bool) 3 1 1 i7 true
    let i9 ← pure i4
    let _i10 ← Zig.storeLane (α := Bool) 3 1 2 i9 false
    let i11 ← pure i4
    let _i12 ← Zig.storeLane (α := Bool) 3 1 3 i11 true
    let i13 ← pure i4
    let _i14 ← Zig.storeLane (α := Bool) 3 1 4 i13 false
    let i15 ← pure i4
    let _i16 ← Zig.storeLane (α := Bool) 3 1 5 i15 true
    let i17 ← pure i4
    let _i18 ← Zig.storeLane (α := Bool) 3 1 6 i17 false
    let i19 ← pure i4
    let _i20 ← Zig.storeLane (α := Bool) 3 1 7 i19 true
    let i21 ← pure i4
    let _i22 ← Zig.storeLane (α := Bool) 3 1 8 i21 false
    let i23 ← pure i4
    let _i24 ← Zig.storeLane (α := Bool) 3 1 9 i23 true
    let i25 ← pure i4
    let _i26 ← Zig.storeLane (α := Bool) 3 1 10 i25 false
    let i27 ← pure i4
    let _i28 ← Zig.storeLane (α := Bool) 3 1 11 i27 true
    let i29 ← pure i4
    let _i30 ← Zig.storeLane (α := Bool) 3 1 12 i29 false
    let i31 ← pure i4
    let _i32 ← Zig.storeLane (α := Bool) 3 1 13 i31 true
    let i33 ← pure i4
    let _i34 ← Zig.storeLane (α := Bool) 3 1 14 i33 false
    let i35 ← pure i4
    let _i36 ← Zig.storeLane (α := Bool) 3 1 15 i35 true
    let i37 ← pure i4
    let _i38 ← Zig.storeLane (α := Bool) 3 1 16 i37 false
    let i39 ← pure i2
    let i40 ← pure i39
    let _i41 ← Zig.callM (put__anon_28822bbe32e5 i40 p1)
    let i42 ← pure (i2)
    let i43 ← pure (i42)
    let i44 ← pure i43
    let i45 ← pure (i44)
    let i46 ← Zig.callM (word__anon_371e4350182a i45)
    let i47 ← pure i2
    let i48 ← pure (i47)
    let i49 ← Zig.callM (laneBits__anon_f697dd92270a i48)
    let i50 ← pure (Zig.shl i49 (16 : BitVec 6))
    let i51 ← pure (i46 ||| i50)
    let i52 ← pure i2
    let i53 ← pure i52
    let i54 ← Zig.callM (get__anon_948cea3f1a62 i53)
    let i55 ← pure (if i54 then 1 else 0 : BitVec 1)
    let i56 ← Zig.intCast false false 64 i55 (safe := false)
    let i57 ← pure (Zig.shl i56 (40 : BitVec 6))
    let i58 ← pure (i51 ||| i57)
    let i59 ← pure i2
    let i60 ← pure i59
    let i61 ← Zig.callM (get__anon_0c4fbb53b33f i60)
    let i62 ← pure (if i61 then 1 else 0 : BitVec 1)
    let i63 ← Zig.intCast false false 64 i62 (safe := false)
    let i64 ← pure (Zig.shl i63 (41 : BitVec 6))
    let i65 ← pure (i58 ||| i64)
    pure (.ret i65)) : Zig.MM bool17LanesLocals bool17LanesExit).run' { (default : bool17LanesLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] bool17Lanes

structure put__anon_def76715975fLocals where
  deriving Inhabited

inductive put__anon_def76715975fExit where
  | ret

def put__anon_def76715975f (p0 : Zig.Ptr) (p1 : Bool) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← Zig.storeLane (α := Bool) 5 1 33 p0 p1
    pure .ret) : Zig.MM put__anon_def76715975fLocals put__anon_def76715975fExit).run' (default : put__anon_def76715975fLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] put__anon_def76715975f

structure word__anon_09386f8b775bLocals where
  r : BitVec 64
  deriving Inhabited

inductive word__anon_09386f8b775bExit where
  | ret (v : BitVec 64)
  | br3
  | br10
  | br18
  | br26
  | br34

def word__anon_09386f8b775b (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with r := (0 : BitVec 64) })
    match ← ((do
      let i4 ← pure ((← get).r)
      let i5 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (0 : BitVec 64)))
      let i6 ← Zig.intCast false false 64 i5 (safe := false)
      let i7 ← pure (i4 ||| i6)
      let _i8 ← modify (fun s => { s with r := i7 })
      pure .br3) : Zig.MM word__anon_09386f8b775bLocals word__anon_09386f8b775bExit) with
    | .br3 => (do
      match ← ((do
        let i11 ← pure ((← get).r)
        let i12 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (1 : BitVec 64)))
        let i13 ← Zig.intCast false false 64 i12 (safe := false)
        let i14 ← pure (Zig.shl i13 (8 : BitVec 6))
        let i15 ← pure (i11 ||| i14)
        let _i16 ← modify (fun s => { s with r := i15 })
        pure .br10) : Zig.MM word__anon_09386f8b775bLocals word__anon_09386f8b775bExit) with
      | .br10 => (do
        match ← ((do
          let i19 ← pure ((← get).r)
          let i20 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (2 : BitVec 64)))
          let i21 ← Zig.intCast false false 64 i20 (safe := false)
          let i22 ← pure (Zig.shl i21 (16 : BitVec 6))
          let i23 ← pure (i19 ||| i22)
          let _i24 ← modify (fun s => { s with r := i23 })
          pure .br18) : Zig.MM word__anon_09386f8b775bLocals word__anon_09386f8b775bExit) with
        | .br18 => (do
          match ← ((do
            let i27 ← pure ((← get).r)
            let i28 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (3 : BitVec 64)))
            let i29 ← Zig.intCast false false 64 i28 (safe := false)
            let i30 ← pure (Zig.shl i29 (24 : BitVec 6))
            let i31 ← pure (i27 ||| i30)
            let _i32 ← modify (fun s => { s with r := i31 })
            pure .br26) : Zig.MM word__anon_09386f8b775bLocals word__anon_09386f8b775bExit) with
          | .br26 => (do
            match ← ((do
              let i35 ← pure ((← get).r)
              let i36 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (4 : BitVec 64)))
              let i37 ← Zig.intCast false false 64 i36 (safe := false)
              let i38 ← pure (Zig.shl i37 (32 : BitVec 6))
              let i39 ← pure (i35 ||| i38)
              let _i40 ← modify (fun s => { s with r := i39 })
              pure .br34) : Zig.MM word__anon_09386f8b775bLocals word__anon_09386f8b775bExit) with
            | .br34 => (do
              let i42 ← pure ((← get).r)
              pure (.ret i42))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM word__anon_09386f8b775bLocals word__anon_09386f8b775bExit).run' (default : word__anon_09386f8b775bLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] word__anon_09386f8b775b

structure get__anon_dbd4adf4a67dLocals where
  deriving Inhabited

inductive get__anon_dbd4adf4a67dExit where
  | ret (v : Bool)

def get__anon_dbd4adf4a67d (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 5 1 33 p0
    pure (.ret i1)) : Zig.MM get__anon_dbd4adf4a67dLocals get__anon_dbd4adf4a67dExit).run' (default : get__anon_dbd4adf4a67dLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_dbd4adf4a67d

structure bool40LanesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive bool40LanesExit where
  | ret (v : BitVec 64)
  | br6
  | br13
  | br21
  | br29
  | br37
  | br45
  | br53
  | br61
  | br69
  | br77
  | br85
  | br93
  | br101
  | br109
  | br117
  | br125
  | br133
  | br141
  | br149
  | br157
  | br165
  | br173
  | br181
  | br189
  | br197
  | br205
  | br213
  | br221
  | br229
  | br237
  | br245
  | br253
  | br261
  | br269
  | br277
  | br285
  | br293
  | br301
  | br309
  | br317

def bool40Lanes.part4 (p0 : BitVec 64) (p1 : Bool) (i2 : Zig.Ptr) : Zig.MM bool40LanesLocals bool40LanesExit := do
  let i4 ← pure i2
  let _i5 ← (letI : Zig.Enc (Zig.Vec (Bool) 40) := Zig.Vec.x86BoolEnc 40 8; Zig.store (α := Zig.Vec (Bool) 40) 8 i4 ((⟨#v[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]⟩) : Zig.Vec (Bool) 40))
  match ← ((do
    let i7 ← pure i2
    let i8 ← pure i7
    let i9 ← pure (p0 &&& (1 : BitVec 64))
    let i10 ← pure (i9 == (1 : BitVec 64))
    let _i11 ← Zig.storeLane (α := Bool) 5 1 0 i8 i10
    pure .br6) : Zig.MM bool40LanesLocals bool40LanesExit) with
  | .br6 => (do
    match ← ((do
      let i14 ← pure i2
      let i15 ← pure i14
      let i16 ← pure (Zig.shr false p0 (1 : BitVec 6))
      let i17 ← pure (i16 &&& (1 : BitVec 64))
      let i18 ← pure (i17 == (1 : BitVec 64))
      let _i19 ← Zig.storeLane (α := Bool) 5 1 1 i15 i18
      pure .br13) : Zig.MM bool40LanesLocals bool40LanesExit) with
    | .br13 => (do
      match ← ((do
        let i22 ← pure i2
        let i23 ← pure i22
        let i24 ← pure (Zig.shr false p0 (2 : BitVec 6))
        let i25 ← pure (i24 &&& (1 : BitVec 64))
        let i26 ← pure (i25 == (1 : BitVec 64))
        let _i27 ← Zig.storeLane (α := Bool) 5 1 2 i23 i26
        pure .br21) : Zig.MM bool40LanesLocals bool40LanesExit) with
      | .br21 => (do
        match ← ((do
          let i30 ← pure i2
          let i31 ← pure i30
          let i32 ← pure (Zig.shr false p0 (3 : BitVec 6))
          let i33 ← pure (i32 &&& (1 : BitVec 64))
          let i34 ← pure (i33 == (1 : BitVec 64))
          let _i35 ← Zig.storeLane (α := Bool) 5 1 3 i31 i34
          pure .br29) : Zig.MM bool40LanesLocals bool40LanesExit) with
        | .br29 => (do
          match ← ((do
            let i38 ← pure i2
            let i39 ← pure i38
            let i40 ← pure (Zig.shr false p0 (4 : BitVec 6))
            let i41 ← pure (i40 &&& (1 : BitVec 64))
            let i42 ← pure (i41 == (1 : BitVec 64))
            let _i43 ← Zig.storeLane (α := Bool) 5 1 4 i39 i42
            pure .br37) : Zig.MM bool40LanesLocals bool40LanesExit) with
          | .br37 => (do
            match ← ((do
              let i46 ← pure i2
              let i47 ← pure i46
              let i48 ← pure (Zig.shr false p0 (5 : BitVec 6))
              let i49 ← pure (i48 &&& (1 : BitVec 64))
              let i50 ← pure (i49 == (1 : BitVec 64))
              let _i51 ← Zig.storeLane (α := Bool) 5 1 5 i47 i50
              pure .br45) : Zig.MM bool40LanesLocals bool40LanesExit) with
            | .br45 => (do
              match ← ((do
                let i54 ← pure i2
                let i55 ← pure i54
                let i56 ← pure (Zig.shr false p0 (6 : BitVec 6))
                let i57 ← pure (i56 &&& (1 : BitVec 64))
                let i58 ← pure (i57 == (1 : BitVec 64))
                let _i59 ← Zig.storeLane (α := Bool) 5 1 6 i55 i58
                pure .br53) : Zig.MM bool40LanesLocals bool40LanesExit) with
              | .br53 => (do
                match ← ((do
                  let i62 ← pure i2
                  let i63 ← pure i62
                  let i64 ← pure (Zig.shr false p0 (7 : BitVec 6))
                  let i65 ← pure (i64 &&& (1 : BitVec 64))
                  let i66 ← pure (i65 == (1 : BitVec 64))
                  let _i67 ← Zig.storeLane (α := Bool) 5 1 7 i63 i66
                  pure .br61) : Zig.MM bool40LanesLocals bool40LanesExit) with
                | .br61 => (do
                  match ← ((do
                    let i70 ← pure i2
                    let i71 ← pure i70
                    let i72 ← pure (Zig.shr false p0 (8 : BitVec 6))
                    let i73 ← pure (i72 &&& (1 : BitVec 64))
                    let i74 ← pure (i73 == (1 : BitVec 64))
                    let _i75 ← Zig.storeLane (α := Bool) 5 1 8 i71 i74
                    pure .br69) : Zig.MM bool40LanesLocals bool40LanesExit) with
                  | .br69 => (do
                    match ← ((do
                      let i78 ← pure i2
                      let i79 ← pure i78
                      let i80 ← pure (Zig.shr false p0 (9 : BitVec 6))
                      let i81 ← pure (i80 &&& (1 : BitVec 64))
                      let i82 ← pure (i81 == (1 : BitVec 64))
                      let _i83 ← Zig.storeLane (α := Bool) 5 1 9 i79 i82
                      pure .br77) : Zig.MM bool40LanesLocals bool40LanesExit) with
                    | .br77 => (do
                      match ← ((do
                        let i86 ← pure i2
                        let i87 ← pure i86
                        let i88 ← pure (Zig.shr false p0 (10 : BitVec 6))
                        let i89 ← pure (i88 &&& (1 : BitVec 64))
                        let i90 ← pure (i89 == (1 : BitVec 64))
                        let _i91 ← Zig.storeLane (α := Bool) 5 1 10 i87 i90
                        pure .br85) : Zig.MM bool40LanesLocals bool40LanesExit) with
                      | .br85 => (do
                        match ← ((do
                          let i94 ← pure i2
                          let i95 ← pure i94
                          let i96 ← pure (Zig.shr false p0 (11 : BitVec 6))
                          let i97 ← pure (i96 &&& (1 : BitVec 64))
                          let i98 ← pure (i97 == (1 : BitVec 64))
                          let _i99 ← Zig.storeLane (α := Bool) 5 1 11 i95 i98
                          pure .br93) : Zig.MM bool40LanesLocals bool40LanesExit) with
                        | .br93 => (do
                          match ← ((do
                            let i102 ← pure i2
                            let i103 ← pure i102
                            let i104 ← pure (Zig.shr false p0 (12 : BitVec 6))
                            let i105 ← pure (i104 &&& (1 : BitVec 64))
                            let i106 ← pure (i105 == (1 : BitVec 64))
                            let _i107 ← Zig.storeLane (α := Bool) 5 1 12 i103 i106
                            pure .br101) : Zig.MM bool40LanesLocals bool40LanesExit) with
                          | .br101 => (do
                            match ← ((do
                              let i110 ← pure i2
                              let i111 ← pure i110
                              let i112 ← pure (Zig.shr false p0 (13 : BitVec 6))
                              let i113 ← pure (i112 &&& (1 : BitVec 64))
                              let i114 ← pure (i113 == (1 : BitVec 64))
                              let _i115 ← Zig.storeLane (α := Bool) 5 1 13 i111 i114
                              pure .br109) : Zig.MM bool40LanesLocals bool40LanesExit) with
                            | .br109 => (do
                              match ← ((do
                                let i118 ← pure i2
                                let i119 ← pure i118
                                let i120 ← pure (Zig.shr false p0 (14 : BitVec 6))
                                let i121 ← pure (i120 &&& (1 : BitVec 64))
                                let i122 ← pure (i121 == (1 : BitVec 64))
                                let _i123 ← Zig.storeLane (α := Bool) 5 1 14 i119 i122
                                pure .br117) : Zig.MM bool40LanesLocals bool40LanesExit) with
                              | .br117 => (do
                                match ← ((do
                                  let i126 ← pure i2
                                  let i127 ← pure i126
                                  let i128 ← pure (Zig.shr false p0 (15 : BitVec 6))
                                  let i129 ← pure (i128 &&& (1 : BitVec 64))
                                  let i130 ← pure (i129 == (1 : BitVec 64))
                                  let _i131 ← Zig.storeLane (α := Bool) 5 1 15 i127 i130
                                  pure .br125) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                | .br125 => (do
                                  match ← ((do
                                    let i134 ← pure i2
                                    let i135 ← pure i134
                                    let i136 ← pure (Zig.shr false p0 (16 : BitVec 6))
                                    let i137 ← pure (i136 &&& (1 : BitVec 64))
                                    let i138 ← pure (i137 == (1 : BitVec 64))
                                    let _i139 ← Zig.storeLane (α := Bool) 5 1 16 i135 i138
                                    pure .br133) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                  | .br133 => (do
                                    match ← ((do
                                      let i142 ← pure i2
                                      let i143 ← pure i142
                                      let i144 ← pure (Zig.shr false p0 (17 : BitVec 6))
                                      let i145 ← pure (i144 &&& (1 : BitVec 64))
                                      let i146 ← pure (i145 == (1 : BitVec 64))
                                      let _i147 ← Zig.storeLane (α := Bool) 5 1 17 i143 i146
                                      pure .br141) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                    | .br141 => (do
                                      match ← ((do
                                        let i150 ← pure i2
                                        let i151 ← pure i150
                                        let i152 ← pure (Zig.shr false p0 (18 : BitVec 6))
                                        let i153 ← pure (i152 &&& (1 : BitVec 64))
                                        let i154 ← pure (i153 == (1 : BitVec 64))
                                        let _i155 ← Zig.storeLane (α := Bool) 5 1 18 i151 i154
                                        pure .br149) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                      | .br149 => (do
                                        match ← ((do
                                          let i158 ← pure i2
                                          let i159 ← pure i158
                                          let i160 ← pure (Zig.shr false p0 (19 : BitVec 6))
                                          let i161 ← pure (i160 &&& (1 : BitVec 64))
                                          let i162 ← pure (i161 == (1 : BitVec 64))
                                          let _i163 ← Zig.storeLane (α := Bool) 5 1 19 i159 i162
                                          pure .br157) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                        | .br157 => (do
                                          match ← ((do
                                            let i166 ← pure i2
                                            let i167 ← pure i166
                                            let i168 ← pure (Zig.shr false p0 (20 : BitVec 6))
                                            let i169 ← pure (i168 &&& (1 : BitVec 64))
                                            let i170 ← pure (i169 == (1 : BitVec 64))
                                            let _i171 ← Zig.storeLane (α := Bool) 5 1 20 i167 i170
                                            pure .br165) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                          | .br165 => (do
                                            match ← ((do
                                              let i174 ← pure i2
                                              let i175 ← pure i174
                                              let i176 ← pure (Zig.shr false p0 (21 : BitVec 6))
                                              let i177 ← pure (i176 &&& (1 : BitVec 64))
                                              let i178 ← pure (i177 == (1 : BitVec 64))
                                              let _i179 ← Zig.storeLane (α := Bool) 5 1 21 i175 i178
                                              pure .br173) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                            | .br173 => (do
                                              match ← ((do
                                                let i182 ← pure i2
                                                let i183 ← pure i182
                                                let i184 ← pure (Zig.shr false p0 (22 : BitVec 6))
                                                let i185 ← pure (i184 &&& (1 : BitVec 64))
                                                let i186 ← pure (i185 == (1 : BitVec 64))
                                                let _i187 ← Zig.storeLane (α := Bool) 5 1 22 i183 i186
                                                pure .br181) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                              | .br181 => (do
                                                match ← ((do
                                                  let i190 ← pure i2
                                                  let i191 ← pure i190
                                                  let i192 ← pure (Zig.shr false p0 (23 : BitVec 6))
                                                  let i193 ← pure (i192 &&& (1 : BitVec 64))
                                                  let i194 ← pure (i193 == (1 : BitVec 64))
                                                  let _i195 ← Zig.storeLane (α := Bool) 5 1 23 i191 i194
                                                  pure .br189) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                                | .br189 => (do
                                                  match ← ((do
                                                    let i198 ← pure i2
                                                    let i199 ← pure i198
                                                    let i200 ← pure (Zig.shr false p0 (24 : BitVec 6))
                                                    let i201 ← pure (i200 &&& (1 : BitVec 64))
                                                    let i202 ← pure (i201 == (1 : BitVec 64))
                                                    let _i203 ← Zig.storeLane (α := Bool) 5 1 24 i199 i202
                                                    pure .br197) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                                  | .br197 => (do
                                                    match ← ((do
                                                      let i206 ← pure i2
                                                      let i207 ← pure i206
                                                      let i208 ← pure (Zig.shr false p0 (25 : BitVec 6))
                                                      let i209 ← pure (i208 &&& (1 : BitVec 64))
                                                      let i210 ← pure (i209 == (1 : BitVec 64))
                                                      let _i211 ← Zig.storeLane (α := Bool) 5 1 25 i207 i210
                                                      pure .br205) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                                    | .br205 => (do
                                                      match ← ((do
                                                        let i214 ← pure i2
                                                        let i215 ← pure i214
                                                        let i216 ← pure (Zig.shr false p0 (26 : BitVec 6))
                                                        let i217 ← pure (i216 &&& (1 : BitVec 64))
                                                        let i218 ← pure (i217 == (1 : BitVec 64))
                                                        let _i219 ← Zig.storeLane (α := Bool) 5 1 26 i215 i218
                                                        pure .br213) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                                      | .br213 => (do
                                                        match ← ((do
                                                          let i222 ← pure i2
                                                          let i223 ← pure i222
                                                          let i224 ← pure (Zig.shr false p0 (27 : BitVec 6))
                                                          let i225 ← pure (i224 &&& (1 : BitVec 64))
                                                          let i226 ← pure (i225 == (1 : BitVec 64))
                                                          let _i227 ← Zig.storeLane (α := Bool) 5 1 27 i223 i226
                                                          pure .br221) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                                        | .br221 => (do
                                                          match ← ((do
                                                            let i230 ← pure i2
                                                            let i231 ← pure i230
                                                            let i232 ← pure (Zig.shr false p0 (28 : BitVec 6))
                                                            let i233 ← pure (i232 &&& (1 : BitVec 64))
                                                            let i234 ← pure (i233 == (1 : BitVec 64))
                                                            let _i235 ← Zig.storeLane (α := Bool) 5 1 28 i231 i234
                                                            pure .br229) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                                          | .br229 => (do
                                                            match ← ((do
                                                              let i238 ← pure i2
                                                              let i239 ← pure i238
                                                              let i240 ← pure (Zig.shr false p0 (29 : BitVec 6))
                                                              let i241 ← pure (i240 &&& (1 : BitVec 64))
                                                              let i242 ← pure (i241 == (1 : BitVec 64))
                                                              let _i243 ← Zig.storeLane (α := Bool) 5 1 29 i239 i242
                                                              pure .br237) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                                            | .br237 => (do
                                                              match ← ((do
                                                                let i246 ← pure i2
                                                                let i247 ← pure i246
                                                                let i248 ← pure (Zig.shr false p0 (30 : BitVec 6))
                                                                let i249 ← pure (i248 &&& (1 : BitVec 64))
                                                                let i250 ← pure (i249 == (1 : BitVec 64))
                                                                let _i251 ← Zig.storeLane (α := Bool) 5 1 30 i247 i250
                                                                pure .br245) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                                              | .br245 => (do
                                                                match ← ((do
                                                                  let i254 ← pure i2
                                                                  let i255 ← pure i254
                                                                  let i256 ← pure (Zig.shr false p0 (31 : BitVec 6))
                                                                  let i257 ← pure (i256 &&& (1 : BitVec 64))
                                                                  let i258 ← pure (i257 == (1 : BitVec 64))
                                                                  let _i259 ← Zig.storeLane (α := Bool) 5 1 31 i255 i258
                                                                  pure .br253) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                                                | .br253 => (do
                                                                  match ← ((do
                                                                    let i262 ← pure i2
                                                                    let i263 ← pure i262
                                                                    let i264 ← pure (Zig.shr false p0 (32 : BitVec 6))
                                                                    let i265 ← pure (i264 &&& (1 : BitVec 64))
                                                                    let i266 ← pure (i265 == (1 : BitVec 64))
                                                                    let _i267 ← Zig.storeLane (α := Bool) 5 1 32 i263 i266
                                                                    pure .br261) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                                                  | .br261 => (do
                                                                    match ← ((do
                                                                      let i270 ← pure i2
                                                                      let i271 ← pure i270
                                                                      let i272 ← pure (Zig.shr false p0 (33 : BitVec 6))
                                                                      let i273 ← pure (i272 &&& (1 : BitVec 64))
                                                                      let i274 ← pure (i273 == (1 : BitVec 64))
                                                                      let _i275 ← Zig.storeLane (α := Bool) 5 1 33 i271 i274
                                                                      pure .br269) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                                                    | .br269 => (do
                                                                      match ← ((do
                                                                        let i278 ← pure i2
                                                                        let i279 ← pure i278
                                                                        let i280 ← pure (Zig.shr false p0 (34 : BitVec 6))
                                                                        let i281 ← pure (i280 &&& (1 : BitVec 64))
                                                                        let i282 ← pure (i281 == (1 : BitVec 64))
                                                                        let _i283 ← Zig.storeLane (α := Bool) 5 1 34 i279 i282
                                                                        pure .br277) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                                                      | .br277 => (do
                                                                        match ← ((do
                                                                          let i286 ← pure i2
                                                                          let i287 ← pure i286
                                                                          let i288 ← pure (Zig.shr false p0 (35 : BitVec 6))
                                                                          let i289 ← pure (i288 &&& (1 : BitVec 64))
                                                                          let i290 ← pure (i289 == (1 : BitVec 64))
                                                                          let _i291 ← Zig.storeLane (α := Bool) 5 1 35 i287 i290
                                                                          pure .br285) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                                                        | .br285 => (do
                                                                          match ← ((do
                                                                            let i294 ← pure i2
                                                                            let i295 ← pure i294
                                                                            let i296 ← pure (Zig.shr false p0 (36 : BitVec 6))
                                                                            let i297 ← pure (i296 &&& (1 : BitVec 64))
                                                                            let i298 ← pure (i297 == (1 : BitVec 64))
                                                                            let _i299 ← Zig.storeLane (α := Bool) 5 1 36 i295 i298
                                                                            pure .br293) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                                                          | .br293 => (do
                                                                            match ← ((do
                                                                              let i302 ← pure i2
                                                                              let i303 ← pure i302
                                                                              let i304 ← pure (Zig.shr false p0 (37 : BitVec 6))
                                                                              let i305 ← pure (i304 &&& (1 : BitVec 64))
                                                                              let i306 ← pure (i305 == (1 : BitVec 64))
                                                                              let _i307 ← Zig.storeLane (α := Bool) 5 1 37 i303 i306
                                                                              pure .br301) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                                                            | .br301 => (do
                                                                              match ← ((do
                                                                                let i310 ← pure i2
                                                                                let i311 ← pure i310
                                                                                let i312 ← pure (Zig.shr false p0 (38 : BitVec 6))
                                                                                let i313 ← pure (i312 &&& (1 : BitVec 64))
                                                                                let i314 ← pure (i313 == (1 : BitVec 64))
                                                                                let _i315 ← Zig.storeLane (α := Bool) 5 1 38 i311 i314
                                                                                pure .br309) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                                                              | .br309 => (do
                                                                                match ← ((do
                                                                                  let i318 ← pure i2
                                                                                  let i319 ← pure i318
                                                                                  let i320 ← pure (Zig.shr false p0 (39 : BitVec 6))
                                                                                  let i321 ← pure (i320 &&& (1 : BitVec 64))
                                                                                  let i322 ← pure (i321 == (1 : BitVec 64))
                                                                                  let _i323 ← Zig.storeLane (α := Bool) 5 1 39 i319 i322
                                                                                  pure .br317) : Zig.MM bool40LanesLocals bool40LanesExit) with
                                                                                | .br317 => (do
                                                                                  let i325 ← pure i2
                                                                                  let i326 ← pure i325
                                                                                  let _i327 ← Zig.callM (put__anon_def76715975f i326 p1)
                                                                                  let i328 ← pure (i2)
                                                                                  let i329 ← pure (i328)
                                                                                  let i330 ← pure i329
                                                                                  let i331 ← pure (i330)
                                                                                  let i332 ← Zig.callM (word__anon_09386f8b775b i331)
                                                                                  let i333 ← pure i2
                                                                                  let i334 ← pure i333
                                                                                  let i335 ← Zig.callM (get__anon_dbd4adf4a67d i334)
                                                                                  let i336 ← pure (if i335 then 1 else 0 : BitVec 1)
                                                                                  let i337 ← Zig.intCast false false 64 i336 (safe := false)
                                                                                  let i338 ← pure (Zig.shl i337 (40 : BitVec 6))
                                                                                  let i339 ← pure (i332 ||| i338)
                                                                                  pure (.ret i339))
                                                                                | e => pure e)
                                                                              | e => pure e)
                                                                            | e => pure e)
                                                                          | e => pure e)
                                                                        | e => pure e)
                                                                      | e => pure e)
                                                                    | e => pure e)
                                                                  | e => pure e)
                                                                | e => pure e)
                                                              | e => pure e)
                                                            | e => pure e)
                                                          | e => pure e)
                                                        | e => pure e)
                                                      | e => pure e)
                                                    | e => pure e)
                                                  | e => pure e)
                                                | e => pure e)
                                              | e => pure e)
                                            | e => pure e)
                                          | e => pure e)
                                        | e => pure e)
                                      | e => pure e)
                                    | e => pure e)
                                  | e => pure e)
                                | e => pure e)
                              | e => pure e)
                            | e => pure e)
                          | e => pure e)
                        | e => pure e)
                      | e => pure e)
                    | e => pure e)
                  | e => pure e)
                | e => pure e)
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e)
  | e => pure e

def bool40Lanes (p0 : BitVec 64) (p1 : Bool) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 8 8
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← (letI : Zig.Enc (Vector (Zig.Vec (Bool) 40) 1) := Zig.Enc.vectorWith 1 (Zig.Vec.x86BoolEnc 40 8); Zig.storeUndef (Vector (Zig.Vec (Bool) 40) 1) 8 i2)
    bool40Lanes.part4 p0 p1 i2) : Zig.MM bool40LanesLocals bool40LanesExit).run' { (default : bool40LanesLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] bool40Lanes.part4 bool40Lanes

structure put__anon_b62d77daceb9Locals where
  deriving Inhabited

inductive put__anon_b62d77daceb9Exit where
  | ret

def put__anon_b62d77daceb9 (p0 : Zig.Ptr) (p1 : Bool) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← Zig.storeLane (α := Bool) 1 1 3 p0 p1
    pure .ret) : Zig.MM put__anon_b62d77daceb9Locals put__anon_b62d77daceb9Exit).run' (default : put__anon_b62d77daceb9Locals)
  match e with
  | .ret => pure ()

attribute [zig_run] put__anon_b62d77daceb9

structure get__anon_91a619c8d17cLocals where
  deriving Inhabited

inductive get__anon_91a619c8d17cExit where
  | ret (v : Bool)

def get__anon_91a619c8d17c (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 1 1 0 p0
    pure (.ret i1)) : Zig.MM get__anon_91a619c8d17cLocals get__anon_91a619c8d17cExit).run' (default : get__anon_91a619c8d17cLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_91a619c8d17c

structure get__anon_62eb275adf27Locals where
  deriving Inhabited

inductive get__anon_62eb275adf27Exit where
  | ret (v : Bool)

def get__anon_62eb275adf27 (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 1 1 1 p0
    pure (.ret i1)) : Zig.MM get__anon_62eb275adf27Locals get__anon_62eb275adf27Exit).run' (default : get__anon_62eb275adf27Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_62eb275adf27

structure get__anon_d095cf359ac6Locals where
  deriving Inhabited

inductive get__anon_d095cf359ac6Exit where
  | ret (v : Bool)

def get__anon_d095cf359ac6 (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 1 1 2 p0
    pure (.ret i1)) : Zig.MM get__anon_d095cf359ac6Locals get__anon_d095cf359ac6Exit).run' (default : get__anon_d095cf359ac6Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_d095cf359ac6

structure get__anon_425523c12e01Locals where
  deriving Inhabited

inductive get__anon_425523c12e01Exit where
  | ret (v : Bool)

def get__anon_425523c12e01 (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 1 1 3 p0
    pure (.ret i1)) : Zig.MM get__anon_425523c12e01Locals get__anon_425523c12e01Exit).run' (default : get__anon_425523c12e01Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_425523c12e01

structure get__anon_ab67b04056a1Locals where
  deriving Inhabited

inductive get__anon_ab67b04056a1Exit where
  | ret (v : Bool)

def get__anon_ab67b04056a1 (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 1 1 4 p0
    pure (.ret i1)) : Zig.MM get__anon_ab67b04056a1Locals get__anon_ab67b04056a1Exit).run' (default : get__anon_ab67b04056a1Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_ab67b04056a1

structure laneBits__anon_5609e49569e5Locals where
  r : BitVec 64
  deriving Inhabited

inductive laneBits__anon_5609e49569e5Exit where
  | ret (v : BitVec 64)
  | br3
  | br12
  | br22
  | br32
  | br42

def laneBits__anon_5609e49569e5 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with r := (0 : BitVec 64) })
    match ← ((do
      let i4 ← pure ((← get).r)
      let i5 ← pure p0
      let i6 ← Zig.callM (get__anon_91a619c8d17c i5)
      let i7 ← pure (if i6 then 1 else 0 : BitVec 1)
      let i8 ← Zig.intCast false false 64 i7 (safe := false)
      let i9 ← pure (i4 ||| i8)
      let _i10 ← modify (fun s => { s with r := i9 })
      pure .br3) : Zig.MM laneBits__anon_5609e49569e5Locals laneBits__anon_5609e49569e5Exit) with
    | .br3 => (do
      match ← ((do
        let i13 ← pure ((← get).r)
        let i14 ← pure p0
        let i15 ← Zig.callM (get__anon_62eb275adf27 i14)
        let i16 ← pure (if i15 then 1 else 0 : BitVec 1)
        let i17 ← Zig.intCast false false 64 i16 (safe := false)
        let i18 ← pure (Zig.shl i17 (1 : BitVec 6))
        let i19 ← pure (i13 ||| i18)
        let _i20 ← modify (fun s => { s with r := i19 })
        pure .br12) : Zig.MM laneBits__anon_5609e49569e5Locals laneBits__anon_5609e49569e5Exit) with
      | .br12 => (do
        match ← ((do
          let i23 ← pure ((← get).r)
          let i24 ← pure p0
          let i25 ← Zig.callM (get__anon_d095cf359ac6 i24)
          let i26 ← pure (if i25 then 1 else 0 : BitVec 1)
          let i27 ← Zig.intCast false false 64 i26 (safe := false)
          let i28 ← pure (Zig.shl i27 (2 : BitVec 6))
          let i29 ← pure (i23 ||| i28)
          let _i30 ← modify (fun s => { s with r := i29 })
          pure .br22) : Zig.MM laneBits__anon_5609e49569e5Locals laneBits__anon_5609e49569e5Exit) with
        | .br22 => (do
          match ← ((do
            let i33 ← pure ((← get).r)
            let i34 ← pure p0
            let i35 ← Zig.callM (get__anon_425523c12e01 i34)
            let i36 ← pure (if i35 then 1 else 0 : BitVec 1)
            let i37 ← Zig.intCast false false 64 i36 (safe := false)
            let i38 ← pure (Zig.shl i37 (3 : BitVec 6))
            let i39 ← pure (i33 ||| i38)
            let _i40 ← modify (fun s => { s with r := i39 })
            pure .br32) : Zig.MM laneBits__anon_5609e49569e5Locals laneBits__anon_5609e49569e5Exit) with
          | .br32 => (do
            match ← ((do
              let i43 ← pure ((← get).r)
              let i44 ← pure p0
              let i45 ← Zig.callM (get__anon_ab67b04056a1 i44)
              let i46 ← pure (if i45 then 1 else 0 : BitVec 1)
              let i47 ← Zig.intCast false false 64 i46 (safe := false)
              let i48 ← pure (Zig.shl i47 (4 : BitVec 6))
              let i49 ← pure (i43 ||| i48)
              let _i50 ← modify (fun s => { s with r := i49 })
              pure .br42) : Zig.MM laneBits__anon_5609e49569e5Locals laneBits__anon_5609e49569e5Exit) with
            | .br42 => (do
              let i52 ← pure ((← get).r)
              pure (.ret i52))
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM laneBits__anon_5609e49569e5Locals laneBits__anon_5609e49569e5Exit).run' (default : laneBits__anon_5609e49569e5Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] laneBits__anon_5609e49569e5

structure get__anon_7ed865160291Locals where
  deriving Inhabited

inductive get__anon_7ed865160291Exit where
  | ret (v : Bool)

def get__anon_7ed865160291 (p0 : Zig.Ptr) : Zig.MemM (Bool) := do
  let e ← ((do
    let i1 ← Zig.loadLane (Bool) 1 1 3 p0
    pure (.ret i1)) : Zig.MM get__anon_7ed865160291Locals get__anon_7ed865160291Exit).run' (default : get__anon_7ed865160291Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_7ed865160291

structure bool5LanesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive bool5LanesExit where
  | ret (v : BitVec 64)

def bool5Lanes (p0 : Bool) (p1 : Bool) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 1 1
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← (letI : Zig.Enc (Vector (Zig.Vec (Bool) 5) 1) := Zig.Enc.vectorWith 1 (Zig.Vec.x86BoolEnc 5 1); Zig.storeUndef (Vector (Zig.Vec (Bool) 5) 1) 1 i2)
    let i4 ← pure i2
    let i5 ← pure i4
    let _i6 ← Zig.storeLane (α := Bool) 1 1 0 i5 p0
    let i7 ← pure i4
    let _i8 ← Zig.storeLane (α := Bool) 1 1 1 i7 true
    let i9 ← pure i4
    let _i10 ← Zig.storeLane (α := Bool) 1 1 2 i9 false
    let i11 ← pure i4
    let _i12 ← Zig.storeLane (α := Bool) 1 1 3 i11 true
    let i13 ← pure i4
    let _i14 ← Zig.storeLane (α := Bool) 1 1 4 i13 false
    let i15 ← pure i2
    let i16 ← pure i15
    let _i17 ← Zig.callM (put__anon_b62d77daceb9 i16 p1)
    let i18 ← pure i2
    let i19 ← pure (i18)
    let i20 ← Zig.callM (laneBits__anon_5609e49569e5 i19)
    let i21 ← pure i2
    let i22 ← pure i21
    let i23 ← Zig.callM (get__anon_7ed865160291 i22)
    let i24 ← pure (if i23 then 1 else 0 : BitVec 1)
    let i25 ← Zig.intCast false false 64 i24 (safe := false)
    let i26 ← pure (Zig.shl i25 (8 : BitVec 6))
    let i27 ← pure (i20 ||| i26)
    pure (.ret i27)) : Zig.MM bool5LanesLocals bool5LanesExit).run' { (default : bool5LanesLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] bool5Lanes

structure put__anon_1074c2003bedLocals where
  deriving Inhabited

inductive put__anon_1074c2003bedExit where
  | ret

def put__anon_1074c2003bed (p0 : Zig.Ptr) (p1 : Zig.F128) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← Zig.store (α := Zig.F128) 16 p0 p1
    pure .ret) : Zig.MM put__anon_1074c2003bedLocals put__anon_1074c2003bedExit).run' (default : put__anon_1074c2003bedLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] put__anon_1074c2003bed

structure get__anon_7e69e5924ddaLocals where
  deriving Inhabited

inductive get__anon_7e69e5924ddaExit where
  | ret (v : Zig.F128)

def get__anon_7e69e5924dda (p0 : Zig.Ptr) : Zig.MemM (Zig.F128) := do
  let e ← ((do
    let i1 ← Zig.load (Zig.F128) 16 p0
    pure (.ret i1)) : Zig.MM get__anon_7e69e5924ddaLocals get__anon_7e69e5924ddaExit).run' (default : get__anon_7e69e5924ddaLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_7e69e5924dda

structure word__anon_6f9c3cef3627Locals where
  r : BitVec 64
  deriving Inhabited

inductive word__anon_6f9c3cef3627Exit where
  | ret (v : BitVec 64)
  | br3
  | br10
  | br18
  | br26
  | br34
  | br42
  | br50
  | br58

def word__anon_6f9c3cef3627 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with r := (0 : BitVec 64) })
    match ← ((do
      let i4 ← pure ((← get).r)
      let i5 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (0 : BitVec 64)))
      let i6 ← Zig.intCast false false 64 i5 (safe := false)
      let i7 ← pure (i4 ||| i6)
      let _i8 ← modify (fun s => { s with r := i7 })
      pure .br3) : Zig.MM word__anon_6f9c3cef3627Locals word__anon_6f9c3cef3627Exit) with
    | .br3 => (do
      match ← ((do
        let i11 ← pure ((← get).r)
        let i12 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (1 : BitVec 64)))
        let i13 ← Zig.intCast false false 64 i12 (safe := false)
        let i14 ← pure (Zig.shl i13 (8 : BitVec 6))
        let i15 ← pure (i11 ||| i14)
        let _i16 ← modify (fun s => { s with r := i15 })
        pure .br10) : Zig.MM word__anon_6f9c3cef3627Locals word__anon_6f9c3cef3627Exit) with
      | .br10 => (do
        match ← ((do
          let i19 ← pure ((← get).r)
          let i20 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (2 : BitVec 64)))
          let i21 ← Zig.intCast false false 64 i20 (safe := false)
          let i22 ← pure (Zig.shl i21 (16 : BitVec 6))
          let i23 ← pure (i19 ||| i22)
          let _i24 ← modify (fun s => { s with r := i23 })
          pure .br18) : Zig.MM word__anon_6f9c3cef3627Locals word__anon_6f9c3cef3627Exit) with
        | .br18 => (do
          match ← ((do
            let i27 ← pure ((← get).r)
            let i28 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (3 : BitVec 64)))
            let i29 ← Zig.intCast false false 64 i28 (safe := false)
            let i30 ← pure (Zig.shl i29 (24 : BitVec 6))
            let i31 ← pure (i27 ||| i30)
            let _i32 ← modify (fun s => { s with r := i31 })
            pure .br26) : Zig.MM word__anon_6f9c3cef3627Locals word__anon_6f9c3cef3627Exit) with
          | .br26 => (do
            match ← ((do
              let i35 ← pure ((← get).r)
              let i36 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (4 : BitVec 64)))
              let i37 ← Zig.intCast false false 64 i36 (safe := false)
              let i38 ← pure (Zig.shl i37 (32 : BitVec 6))
              let i39 ← pure (i35 ||| i38)
              let _i40 ← modify (fun s => { s with r := i39 })
              pure .br34) : Zig.MM word__anon_6f9c3cef3627Locals word__anon_6f9c3cef3627Exit) with
            | .br34 => (do
              match ← ((do
                let i43 ← pure ((← get).r)
                let i44 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (5 : BitVec 64)))
                let i45 ← Zig.intCast false false 64 i44 (safe := false)
                let i46 ← pure (Zig.shl i45 (40 : BitVec 6))
                let i47 ← pure (i43 ||| i46)
                let _i48 ← modify (fun s => { s with r := i47 })
                pure .br42) : Zig.MM word__anon_6f9c3cef3627Locals word__anon_6f9c3cef3627Exit) with
              | .br42 => (do
                match ← ((do
                  let i51 ← pure ((← get).r)
                  let i52 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (6 : BitVec 64)))
                  let i53 ← Zig.intCast false false 64 i52 (safe := false)
                  let i54 ← pure (Zig.shl i53 (48 : BitVec 6))
                  let i55 ← pure (i51 ||| i54)
                  let _i56 ← modify (fun s => { s with r := i55 })
                  pure .br50) : Zig.MM word__anon_6f9c3cef3627Locals word__anon_6f9c3cef3627Exit) with
                | .br50 => (do
                  match ← ((do
                    let i59 ← pure ((← get).r)
                    let i60 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (7 : BitVec 64)))
                    let i61 ← Zig.intCast false false 64 i60 (safe := false)
                    let i62 ← pure (Zig.shl i61 (56 : BitVec 6))
                    let i63 ← pure (i59 ||| i62)
                    let _i64 ← modify (fun s => { s with r := i63 })
                    pure .br58) : Zig.MM word__anon_6f9c3cef3627Locals word__anon_6f9c3cef3627Exit) with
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
    | e => pure e) : Zig.MM word__anon_6f9c3cef3627Locals word__anon_6f9c3cef3627Exit).run' (default : word__anon_6f9c3cef3627Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] word__anon_6f9c3cef3627

structure f128LanesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive f128LanesExit where
  | ret (v : BitVec 64)

def f128Lanes (p0 : Zig.F64) (p1 : Zig.F64) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 32 16
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← (letI : Zig.Enc (Vector (Zig.Vec (Zig.F128) 2) 1) := Zig.Enc.vectorWith 1 (@Zig.Vec.stridedEnc (Zig.F128) ((inferInstance : Zig.Enc (Zig.F128))) 2 16); Zig.storeUndef (Vector (Zig.Vec (Zig.F128) 2) 1) 16 i2)
    let i4 ← pure i2
    let i5 ← pure i4
    let i6 ← Zig.Float.convChk .f128 p0
    let _i7 ← Zig.store (α := Zig.F128) 16 i5 i6
    let i8 ← pure i4
    let _i9 ← Zig.store (α := Zig.F128) 16 (i8.add 16) (Zig.Float.ofBits (255206582893845312769902425077496938496 : BitVec 128) : Zig.F128)
    let i10 ← pure i2
    let i11 ← pure i10
    let i12 ← Zig.Float.convChk .f128 p1
    let _i13 ← Zig.callM (put__anon_1074c2003bed i11 i12)
    let i14 ← pure (i2)
    let i15 ← pure i2
    let i16 ← pure i15
    let i17 ← Zig.callM (get__anon_7e69e5924dda i16)
    let i18 ← Zig.Float.toBits? i17
    let i19 ← pure (i14)
    let i20 ← Zig.callM (Zig.ptrProject i19 (·.elem 1 (8 : BitVec 64)))
    let i21 ← pure (i20)
    let i22 ← Zig.callM (word__anon_6f9c3cef3627 i21)
    let i23 ← pure (Zig.shr false i18 (64 : BitVec 7))
    let i24 ← pure (Zig.trunc 64 i23)
    let i25 ← pure (Zig.shl i24 (1 : BitVec 6))
    let i26 ← pure (i22 ^^^ i25)
    pure (.ret i26)) : Zig.MM f128LanesLocals f128LanesExit).run' { (default : f128LanesLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] f128Lanes

structure put__anon_df08e2a39746Locals where
  deriving Inhabited

inductive put__anon_df08e2a39746Exit where
  | ret

def put__anon_df08e2a39746 (p0 : Zig.Ptr) (p1 : Zig.F16) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← Zig.store (α := Zig.F16) 2 (p0.add 2) p1
    pure .ret) : Zig.MM put__anon_df08e2a39746Locals put__anon_df08e2a39746Exit).run' (default : put__anon_df08e2a39746Locals)
  match e with
  | .ret => pure ()

attribute [zig_run] put__anon_df08e2a39746

structure word__anon_7823ce796f21Locals where
  r : BitVec 64
  deriving Inhabited

inductive word__anon_7823ce796f21Exit where
  | ret (v : BitVec 64)
  | br3
  | br10
  | br18
  | br26
  | br34
  | br42

def word__anon_7823ce796f21 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with r := (0 : BitVec 64) })
    match ← ((do
      let i4 ← pure ((← get).r)
      let i5 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (0 : BitVec 64)))
      let i6 ← Zig.intCast false false 64 i5 (safe := false)
      let i7 ← pure (i4 ||| i6)
      let _i8 ← modify (fun s => { s with r := i7 })
      pure .br3) : Zig.MM word__anon_7823ce796f21Locals word__anon_7823ce796f21Exit) with
    | .br3 => (do
      match ← ((do
        let i11 ← pure ((← get).r)
        let i12 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (1 : BitVec 64)))
        let i13 ← Zig.intCast false false 64 i12 (safe := false)
        let i14 ← pure (Zig.shl i13 (8 : BitVec 6))
        let i15 ← pure (i11 ||| i14)
        let _i16 ← modify (fun s => { s with r := i15 })
        pure .br10) : Zig.MM word__anon_7823ce796f21Locals word__anon_7823ce796f21Exit) with
      | .br10 => (do
        match ← ((do
          let i19 ← pure ((← get).r)
          let i20 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (2 : BitVec 64)))
          let i21 ← Zig.intCast false false 64 i20 (safe := false)
          let i22 ← pure (Zig.shl i21 (16 : BitVec 6))
          let i23 ← pure (i19 ||| i22)
          let _i24 ← modify (fun s => { s with r := i23 })
          pure .br18) : Zig.MM word__anon_7823ce796f21Locals word__anon_7823ce796f21Exit) with
        | .br18 => (do
          match ← ((do
            let i27 ← pure ((← get).r)
            let i28 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (3 : BitVec 64)))
            let i29 ← Zig.intCast false false 64 i28 (safe := false)
            let i30 ← pure (Zig.shl i29 (24 : BitVec 6))
            let i31 ← pure (i27 ||| i30)
            let _i32 ← modify (fun s => { s with r := i31 })
            pure .br26) : Zig.MM word__anon_7823ce796f21Locals word__anon_7823ce796f21Exit) with
          | .br26 => (do
            match ← ((do
              let i35 ← pure ((← get).r)
              let i36 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (4 : BitVec 64)))
              let i37 ← Zig.intCast false false 64 i36 (safe := false)
              let i38 ← pure (Zig.shl i37 (32 : BitVec 6))
              let i39 ← pure (i35 ||| i38)
              let _i40 ← modify (fun s => { s with r := i39 })
              pure .br34) : Zig.MM word__anon_7823ce796f21Locals word__anon_7823ce796f21Exit) with
            | .br34 => (do
              match ← ((do
                let i43 ← pure ((← get).r)
                let i44 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (5 : BitVec 64)))
                let i45 ← Zig.intCast false false 64 i44 (safe := false)
                let i46 ← pure (Zig.shl i45 (40 : BitVec 6))
                let i47 ← pure (i43 ||| i46)
                let _i48 ← modify (fun s => { s with r := i47 })
                pure .br42) : Zig.MM word__anon_7823ce796f21Locals word__anon_7823ce796f21Exit) with
              | .br42 => (do
                let i50 ← pure ((← get).r)
                pure (.ret i50))
              | e => pure e)
            | e => pure e)
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM word__anon_7823ce796f21Locals word__anon_7823ce796f21Exit).run' (default : word__anon_7823ce796f21Locals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] word__anon_7823ce796f21

structure get__anon_9d39b8535dfcLocals where
  deriving Inhabited

inductive get__anon_9d39b8535dfcExit where
  | ret (v : Zig.F16)

def get__anon_9d39b8535dfc (p0 : Zig.Ptr) : Zig.MemM (Zig.F16) := do
  let e ← ((do
    let i1 ← Zig.load (Zig.F16) 2 (p0.add 4)
    pure (.ret i1)) : Zig.MM get__anon_9d39b8535dfcLocals get__anon_9d39b8535dfcExit).run' (default : get__anon_9d39b8535dfcLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_9d39b8535dfc

structure f16LanesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive f16LanesExit where
  | ret (v : BitVec 64)

def f16Lanes (p0 : BitVec 16) (p1 : BitVec 16) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 16 16
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← (letI : Zig.Enc (Vector (Zig.Vec (Zig.F16) 3) 1) := Zig.Enc.vectorWith 1 (@Zig.Vec.stridedEnc (Zig.F16) ((inferInstance : Zig.Enc (Zig.F16))) 3 16); Zig.storeUndef (Vector (Zig.Vec (Zig.F16) 3) 1) 16 i2)
    let i4 ← pure i2
    let i5 ← pure i4
    let i6 ← pure ((Zig.Float.ofBits p0) : Zig.F16)
    let _i7 ← Zig.store (α := Zig.F16) 2 i5 i6
    let i8 ← pure i4
    let _i9 ← Zig.store (α := Zig.F16) 2 (i8.add 2) (Zig.Float.ofBits (15360 : BitVec 16) : Zig.F16)
    let i10 ← pure i4
    let _i11 ← Zig.store (α := Zig.F16) 2 (i10.add 4) (Zig.Float.ofBits (49152 : BitVec 16) : Zig.F16)
    let i12 ← pure i2
    let i13 ← pure i12
    let i14 ← pure ((Zig.Float.ofBits p1) : Zig.F16)
    let _i15 ← Zig.callM (put__anon_df08e2a39746 i13 i14)
    let i16 ← pure (i2)
    let i17 ← pure (i16)
    let i18 ← pure i17
    let i19 ← pure (i18)
    let i20 ← Zig.callM (word__anon_7823ce796f21 i19)
    let i21 ← pure i2
    let i22 ← pure i21
    let i23 ← Zig.callM (get__anon_9d39b8535dfc i22)
    let i24 ← Zig.Float.toBits? i23
    let i25 ← Zig.intCast false false 64 i24 (safe := false)
    let i26 ← pure (Zig.shl i25 (48 : BitVec 6))
    let i27 ← pure (i20 ||| i26)
    pure (.ret i27)) : Zig.MM f16LanesLocals f16LanesExit).run' { (default : f16LanesLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] f16Lanes

structure put__anon_022476904372Locals where
  deriving Inhabited

inductive put__anon_022476904372Exit where
  | ret

def put__anon_022476904372 (p0 : Zig.Ptr) (p1 : Zig.F32) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← Zig.store (α := Zig.F32) 4 (p0.add 8) p1
    pure .ret) : Zig.MM put__anon_022476904372Locals put__anon_022476904372Exit).run' (default : put__anon_022476904372Locals)
  match e with
  | .ret => pure ()

attribute [zig_run] put__anon_022476904372

structure word__anon_1f15afa2206aLocals where
  r : BitVec 64
  deriving Inhabited

inductive word__anon_1f15afa2206aExit where
  | ret (v : BitVec 64)
  | br3
  | br10
  | br18
  | br26

def word__anon_1f15afa2206a (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let _i2 ← modify (fun s => { s with r := (0 : BitVec 64) })
    match ← ((do
      let i4 ← pure ((← get).r)
      let i5 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (0 : BitVec 64)))
      let i6 ← Zig.intCast false false 64 i5 (safe := false)
      let i7 ← pure (i4 ||| i6)
      let _i8 ← modify (fun s => { s with r := i7 })
      pure .br3) : Zig.MM word__anon_1f15afa2206aLocals word__anon_1f15afa2206aExit) with
    | .br3 => (do
      match ← ((do
        let i11 ← pure ((← get).r)
        let i12 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (1 : BitVec 64)))
        let i13 ← Zig.intCast false false 64 i12 (safe := false)
        let i14 ← pure (Zig.shl i13 (8 : BitVec 6))
        let i15 ← pure (i11 ||| i14)
        let _i16 ← modify (fun s => { s with r := i15 })
        pure .br10) : Zig.MM word__anon_1f15afa2206aLocals word__anon_1f15afa2206aExit) with
      | .br10 => (do
        match ← ((do
          let i19 ← pure ((← get).r)
          let i20 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (2 : BitVec 64)))
          let i21 ← Zig.intCast false false 64 i20 (safe := false)
          let i22 ← pure (Zig.shl i21 (16 : BitVec 6))
          let i23 ← pure (i19 ||| i22)
          let _i24 ← modify (fun s => { s with r := i23 })
          pure .br18) : Zig.MM word__anon_1f15afa2206aLocals word__anon_1f15afa2206aExit) with
        | .br18 => (do
          match ← ((do
            let i27 ← pure ((← get).r)
            let i28 ← Zig.callM (Zig.load (BitVec 8) 1 (p0.elem 1 (3 : BitVec 64)))
            let i29 ← Zig.intCast false false 64 i28 (safe := false)
            let i30 ← pure (Zig.shl i29 (24 : BitVec 6))
            let i31 ← pure (i27 ||| i30)
            let _i32 ← modify (fun s => { s with r := i31 })
            pure .br26) : Zig.MM word__anon_1f15afa2206aLocals word__anon_1f15afa2206aExit) with
          | .br26 => (do
            let i34 ← pure ((← get).r)
            pure (.ret i34))
          | e => pure e)
        | e => pure e)
      | e => pure e)
    | e => pure e) : Zig.MM word__anon_1f15afa2206aLocals word__anon_1f15afa2206aExit).run' (default : word__anon_1f15afa2206aLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] word__anon_1f15afa2206a

structure get__anon_aa47e7ac72c1Locals where
  deriving Inhabited

inductive get__anon_aa47e7ac72c1Exit where
  | ret (v : Zig.F32)

def get__anon_aa47e7ac72c1 (p0 : Zig.Ptr) : Zig.MemM (Zig.F32) := do
  let e ← ((do
    let i1 ← Zig.load (Zig.F32) 4 p0
    pure (.ret i1)) : Zig.MM get__anon_aa47e7ac72c1Locals get__anon_aa47e7ac72c1Exit).run' (default : get__anon_aa47e7ac72c1Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_aa47e7ac72c1

structure f32LanesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive f32LanesExit where
  | ret (v : BitVec 64)

def f32Lanes (p0 : BitVec 32) (p1 : BitVec 32) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 16 16
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← (letI : Zig.Enc (Vector (Zig.Vec (Zig.F32) 3) 1) := Zig.Enc.vectorWith 1 (@Zig.Vec.stridedEnc (Zig.F32) ((inferInstance : Zig.Enc (Zig.F32))) 3 16); Zig.storeUndef (Vector (Zig.Vec (Zig.F32) 3) 1) 16 i2)
    let i4 ← pure i2
    let i5 ← pure i4
    let i6 ← pure ((Zig.Float.ofBits p0) : Zig.F32)
    let _i7 ← Zig.store (α := Zig.F32) 4 i5 i6
    let i8 ← pure i4
    let _i9 ← Zig.store (α := Zig.F32) 4 (i8.add 4) (Zig.Float.ofBits (1069547520 : BitVec 32) : Zig.F32)
    let i10 ← pure i4
    let _i11 ← Zig.store (α := Zig.F32) 4 (i10.add 8) (Zig.Float.ofBits (1048576000 : BitVec 32) : Zig.F32)
    let i12 ← pure i2
    let i13 ← pure i12
    let i14 ← pure ((Zig.Float.ofBits p1) : Zig.F32)
    let _i15 ← Zig.callM (put__anon_022476904372 i13 i14)
    let i16 ← pure (i2)
    let i17 ← pure (i16)
    let i18 ← Zig.callM (Zig.ptrProject i17 (·.elem 1 (8 : BitVec 64)))
    let i19 ← pure (i18)
    let i20 ← Zig.callM (word__anon_1f15afa2206a i19)
    let i21 ← pure i2
    let i22 ← pure i21
    let i23 ← Zig.callM (get__anon_aa47e7ac72c1 i22)
    let i24 ← Zig.Float.toBits? i23
    let i25 ← Zig.intCast false false 64 i24 (safe := false)
    let i26 ← pure (Zig.shl i25 (32 : BitVec 6))
    let i27 ← pure (i20 ||| i26)
    pure (.ret i27)) : Zig.MM f32LanesLocals f32LanesExit).run' { (default : f32LanesLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] f32Lanes

structure put__anon_64d8b19de09fLocals where
  deriving Inhabited

inductive put__anon_64d8b19de09fExit where
  | ret

def put__anon_64d8b19de09f (p0 : Zig.Ptr) (p1 : Zig.F64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← Zig.store (α := Zig.F64) 8 (p0.add 8) p1
    pure .ret) : Zig.MM put__anon_64d8b19de09fLocals put__anon_64d8b19de09fExit).run' (default : put__anon_64d8b19de09fLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] put__anon_64d8b19de09f

structure get__anon_1ae800334f88Locals where
  deriving Inhabited

inductive get__anon_1ae800334f88Exit where
  | ret (v : Zig.F64)

def get__anon_1ae800334f88 (p0 : Zig.Ptr) : Zig.MemM (Zig.F64) := do
  let e ← ((do
    let i1 ← Zig.load (Zig.F64) 8 p0
    pure (.ret i1)) : Zig.MM get__anon_1ae800334f88Locals get__anon_1ae800334f88Exit).run' (default : get__anon_1ae800334f88Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_1ae800334f88

structure f64LanesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive f64LanesExit where
  | ret (v : BitVec 64)

def f64Lanes (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 16 16
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← (letI : Zig.Enc (Vector (Zig.Vec (Zig.F64) 2) 1) := Zig.Enc.vectorWith 1 (@Zig.Vec.stridedEnc (Zig.F64) ((inferInstance : Zig.Enc (Zig.F64))) 2 16); Zig.storeUndef (Vector (Zig.Vec (Zig.F64) 2) 1) 16 i2)
    let i4 ← pure i2
    let i5 ← pure i4
    let i6 ← pure ((Zig.Float.ofBits p0) : Zig.F64)
    let _i7 ← Zig.store (α := Zig.F64) 8 i5 i6
    let i8 ← pure i4
    let _i9 ← Zig.store (α := Zig.F64) 8 (i8.add 8) (Zig.Float.ofBits (4611686018427387904 : BitVec 64) : Zig.F64)
    let i10 ← pure i2
    let i11 ← pure i10
    let i12 ← pure ((Zig.Float.ofBits p1) : Zig.F64)
    let _i13 ← Zig.callM (put__anon_64d8b19de09f i11 i12)
    let i14 ← pure (i2)
    let i15 ← pure (i14)
    let i16 ← Zig.callM (Zig.ptrProject i15 (·.elem 1 (8 : BitVec 64)))
    let i17 ← pure (i16)
    let i18 ← Zig.callM (word__anon_6f9c3cef3627 i17)
    let i19 ← pure i2
    let i20 ← pure i19
    let i21 ← Zig.callM (get__anon_1ae800334f88 i20)
    let i22 ← Zig.callR (bits64 i21)
    let i23 ← pure (i18 ^^^ i22)
    pure (.ret i23)) : Zig.MM f64LanesLocals f64LanesExit).run' { (default : f64LanesLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] f64Lanes

structure put__anon_b8e192266cfaLocals where
  deriving Inhabited

inductive put__anon_b8e192266cfaExit where
  | ret

def put__anon_b8e192266cfa (p0 : Zig.Ptr) (p1 : Zig.F80) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← Zig.store (α := Zig.F80) 16 (p0.add 16) p1
    pure .ret) : Zig.MM put__anon_b8e192266cfaLocals put__anon_b8e192266cfaExit).run' (default : put__anon_b8e192266cfaLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] put__anon_b8e192266cfa

structure get__anon_68bc1b632652Locals where
  deriving Inhabited

inductive get__anon_68bc1b632652Exit where
  | ret (v : Zig.F80)

def get__anon_68bc1b632652 (p0 : Zig.Ptr) : Zig.MemM (Zig.F80) := do
  let e ← ((do
    let i1 ← Zig.load (Zig.F80) 16 (p0.add 16)
    pure (.ret i1)) : Zig.MM get__anon_68bc1b632652Locals get__anon_68bc1b632652Exit).run' (default : get__anon_68bc1b632652Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_68bc1b632652

structure f80LanesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive f80LanesExit where
  | ret (v : BitVec 64)
  | br25

def f80Lanes (p0 : Zig.F64) (p1 : Zig.F64) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 32 16
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← (letI : Zig.Enc (Vector (Zig.Vec (Zig.F80) 2) 1) := Zig.Enc.vectorWith 1 (@Zig.Vec.stridedEnc (Zig.F80) ((inferInstance : Zig.Enc (Zig.F80))) 2 16); Zig.storeUndef (Vector (Zig.Vec (Zig.F80) 2) 1) 16 i2)
    let i4 ← pure i2
    let i5 ← pure i4
    let i6 ← Zig.Float.convChk .f80 p0
    let _i7 ← Zig.store (α := Zig.F80) 16 i5 i6
    let i8 ← pure i4
    let _i9 ← Zig.store (α := Zig.F80) 16 (i8.add 16) (Zig.Float.ofBits (302222231531620438900736 : BitVec 80) : Zig.F80)
    let i10 ← pure i2
    let i11 ← pure i10
    let i12 ← Zig.Float.convChk .f80 p1
    let _i13 ← Zig.callM (put__anon_b8e192266cfa i11 i12)
    let i14 ← pure (i2)
    let i15 ← pure i2
    let i16 ← pure i15
    let i17 ← Zig.callM (get__anon_68bc1b632652 i16)
    let i18 ← Zig.Float.toBits? i17
    let i19 ← pure (i14)
    let i20 ← Zig.callM (Zig.ptrProject i19 (·.elem 1 (16 : BitVec 64)))
    let i21 ← pure (i20)
    let i22 ← Zig.callM (word__anon_6f9c3cef3627 i21)
    let i23 ← pure (Zig.shr false i18 (64 : BitVec 7))
    let i24 ← pure (Zig.lt false (64 : BitVec 7) (80 : BitVec 7))
    match ← ((do
      if i24 then (do
        pure .br25)
      else (do
        throw (.site f80LanesLocals 28 .overflow))) : Zig.MM f80LanesLocals f80LanesExit) with
    | .br25 => (do
      let i30 ← pure (Zig.trunc 16 i23)
      let i31 ← Zig.intCast false false 64 i30 (safe := false)
      let i32 ← pure (Zig.shl i31 (48 : BitVec 6))
      let i33 ← pure (i22 ^^^ i32)
      pure (.ret i33))
    | e => pure e) : Zig.MM f80LanesLocals f80LanesExit).run' { (default : f80LanesLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] f80Lanes

structure get__anon_0909c7579f1bLocals where
  deriving Inhabited

inductive get__anon_0909c7579f1bExit where
  | ret (v : BitVec 65)

def get__anon_0909c7579f1b (p0 : Zig.Ptr) : Zig.MemM (BitVec 65) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (BitVec 65) := Zig.intEncExt .little false 65; Zig.load (BitVec 65) 16 (p0.add 16))
    pure (.ret i1)) : Zig.MM get__anon_0909c7579f1bLocals get__anon_0909c7579f1bExit).run' (default : get__anon_0909c7579f1bLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_0909c7579f1b

structure get__anon_4edf6fb5b2f9Locals where
  deriving Inhabited

inductive get__anon_4edf6fb5b2f9Exit where
  | ret (v : BitVec 64)

def get__anon_4edf6fb5b2f9 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.load (BitVec 64) 8 p0
    pure (.ret i1)) : Zig.MM get__anon_4edf6fb5b2f9Locals get__anon_4edf6fb5b2f9Exit).run' (default : get__anon_4edf6fb5b2f9Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_4edf6fb5b2f9

structure get__anon_657ea62f79c6Locals where
  deriving Inhabited

inductive get__anon_657ea62f79c6Exit where
  | ret (v : BitVec 128)

def get__anon_657ea62f79c6 (p0 : Zig.Ptr) : Zig.MemM (BitVec 128) := do
  let e ← ((do
    let i1 ← Zig.load (BitVec 128) 16 (p0.add 16)
    pure (.ret i1)) : Zig.MM get__anon_657ea62f79c6Locals get__anon_657ea62f79c6Exit).run' (default : get__anon_657ea62f79c6Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_657ea62f79c6

structure get__anon_82ce1ed25649Locals where
  deriving Inhabited

inductive get__anon_82ce1ed25649Exit where
  | ret (v : BitVec 8)

def get__anon_82ce1ed25649 (p0 : Zig.Ptr) : Zig.MemM (BitVec 8) := do
  let e ← ((do
    let i1 ← Zig.load (BitVec 8) 1 (p0.add 4)
    pure (.ret i1)) : Zig.MM get__anon_82ce1ed25649Locals get__anon_82ce1ed25649Exit).run' (default : get__anon_82ce1ed25649Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_82ce1ed25649

structure get__anon_861c82c5ac4fLocals where
  deriving Inhabited

inductive get__anon_861c82c5ac4fExit where
  | ret (v : BitVec 9)

def get__anon_861c82c5ac4f (p0 : Zig.Ptr) : Zig.MemM (BitVec 9) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (BitVec 9) := Zig.intEncExt .little false 9; Zig.load (BitVec 9) 2 (p0.add 4))
    pure (.ret i1)) : Zig.MM get__anon_861c82c5ac4fLocals get__anon_861c82c5ac4fExit).run' (default : get__anon_861c82c5ac4fLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_861c82c5ac4f

structure get__anon_8626f135b866Locals where
  deriving Inhabited

inductive get__anon_8626f135b866Exit where
  | ret (v : BitVec 24)

def get__anon_8626f135b866 (p0 : Zig.Ptr) : Zig.MemM (BitVec 24) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.load (BitVec 24) 4 (p0.add 8))
    pure (.ret i1)) : Zig.MM get__anon_8626f135b866Locals get__anon_8626f135b866Exit).run' (default : get__anon_8626f135b866Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_8626f135b866

structure get__anon_8f8867eb8f09Locals where
  deriving Inhabited

inductive get__anon_8f8867eb8f09Exit where
  | ret (v : BitVec 64)

def get__anon_8f8867eb8f09 (p0 : Zig.Ptr) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← Zig.load (BitVec 64) 8 (p0.add 16)
    pure (.ret i1)) : Zig.MM get__anon_8f8867eb8f09Locals get__anon_8f8867eb8f09Exit).run' (default : get__anon_8f8867eb8f09Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_8f8867eb8f09

structure get__anon_9085e5915c69Locals where
  deriving Inhabited

inductive get__anon_9085e5915c69Exit where
  | ret (v : BitVec 32)

def get__anon_9085e5915c69 (p0 : Zig.Ptr) : Zig.MemM (BitVec 32) := do
  let e ← ((do
    let i1 ← Zig.load (BitVec 32) 4 (p0.add 24)
    pure (.ret i1)) : Zig.MM get__anon_9085e5915c69Locals get__anon_9085e5915c69Exit).run' (default : get__anon_9085e5915c69Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_9085e5915c69

structure get__anon_966cf97ce110Locals where
  deriving Inhabited

inductive get__anon_966cf97ce110Exit where
  | ret (v : BitVec 24)

def get__anon_966cf97ce110 (p0 : Zig.Ptr) : Zig.MemM (BitVec 24) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; Zig.load (BitVec 24) 4 (p0.add 4))
    pure (.ret i1)) : Zig.MM get__anon_966cf97ce110Locals get__anon_966cf97ce110Exit).run' (default : get__anon_966cf97ce110Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_966cf97ce110

structure get__anon_af1c3565179bLocals where
  deriving Inhabited

inductive get__anon_af1c3565179bExit where
  | ret (v : BitVec 16)

def get__anon_af1c3565179b (p0 : Zig.Ptr) : Zig.MemM (BitVec 16) := do
  let e ← ((do
    let i1 ← Zig.load (BitVec 16) 2 (p0.add 2)
    pure (.ret i1)) : Zig.MM get__anon_af1c3565179bLocals get__anon_af1c3565179bExit).run' (default : get__anon_af1c3565179bLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_af1c3565179b

structure get__anon_e48ce309b00fLocals where
  deriving Inhabited

inductive get__anon_e48ce309b00fExit where
  | ret (v : BitVec 9)

def get__anon_e48ce309b00f (p0 : Zig.Ptr) : Zig.MemM (BitVec 9) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (BitVec 9) := Zig.intEncExt .little true 9; Zig.load (BitVec 9) 2 p0)
    pure (.ret i1)) : Zig.MM get__anon_e48ce309b00fLocals get__anon_e48ce309b00fExit).run' (default : get__anon_e48ce309b00fLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_e48ce309b00f

structure get__anon_e82343eaceafLocals where
  deriving Inhabited

inductive get__anon_e82343eaceafExit where
  | ret (v : BitVec 1)

def get__anon_e82343eaceaf (p0 : Zig.Ptr) : Zig.MemM (BitVec 1) := do
  let e ← ((do
    let i1 ← (letI : Zig.Enc (BitVec 1) := Zig.intEncExt .little false 1; Zig.load (BitVec 1) 1 (p0.add 8))
    pure (.ret i1)) : Zig.MM get__anon_e82343eaceafLocals get__anon_e82343eaceafExit).run' (default : get__anon_e82343eaceafLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] get__anon_e82343eaceaf

structure put__anon_66d893e2f13dLocals where
  deriving Inhabited

inductive put__anon_66d893e2f13dExit where
  | ret

def put__anon_66d893e2f13d (p0 : Zig.Ptr) (p1 : BitVec 24) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.store (α := BitVec 24) 4 (p0.add 8) p1)
    pure .ret) : Zig.MM put__anon_66d893e2f13dLocals put__anon_66d893e2f13dExit).run' (default : put__anon_66d893e2f13dLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] put__anon_66d893e2f13d

structure globalLaneLocals where
  deriving Inhabited

inductive globalLaneExit where
  | ret (v : BitVec 64)

def globalLane (p0 : BitVec 32) : Zig.MemM (BitVec 64) := do
  let e ← ((do
    let i1 ← pure (Zig.trunc 24 p0)
    let _i2 ← Zig.callM (put__anon_66d893e2f13d (⟨some 0, 0⟩ : Zig.Ptr) i1)
    let i3 ← Zig.callM (word__anon_6f9c3cef3627 (⟨some 0, 4⟩ : Zig.Ptr))
    let i4 ← Zig.callM (get__anon_8626f135b866 (⟨some 0, 0⟩ : Zig.Ptr))
    let i5 ← Zig.intCast false false 64 i4 (safe := false)
    let i6 ← pure (Zig.shl i5 (40 : BitVec 6))
    let i7 ← pure (i3 ^^^ i6)
    pure (.ret i7)) : Zig.MM globalLaneLocals globalLaneExit).run' (default : globalLaneLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] globalLane

structure put__anon_131d81e78cf3Locals where
  deriving Inhabited

inductive put__anon_131d81e78cf3Exit where
  | ret

def put__anon_131d81e78cf3 (p0 : Zig.Ptr) (p1 : BitVec 16) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← Zig.store (α := BitVec 16) 2 (p0.add 2) p1
    pure .ret) : Zig.MM put__anon_131d81e78cf3Locals put__anon_131d81e78cf3Exit).run' (default : put__anon_131d81e78cf3Locals)
  match e with
  | .ret => pure ()

attribute [zig_run] put__anon_131d81e78cf3

structure i16LanesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive i16LanesExit where
  | ret (v : BitVec 64)

def i16Lanes (p0 : BitVec 16) (p1 : BitVec 16) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 16 16
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← (letI : Zig.Enc (Vector (Zig.Vec (BitVec 16) 3) 1) := Zig.Enc.vectorWith 1 (@Zig.Vec.stridedEnc (BitVec 16) ((inferInstance : Zig.Enc (BitVec 16))) 3 16); Zig.storeUndef (Vector (Zig.Vec (BitVec 16) 3) 1) 16 i2)
    let i4 ← pure i2
    let i5 ← pure i4
    let _i6 ← Zig.store (α := BitVec 16) 2 i5 p0
    let i7 ← pure i4
    let _i8 ← Zig.store (α := BitVec 16) 2 (i7.add 2) (7 : BitVec 16)
    let i9 ← pure i4
    let _i10 ← Zig.store (α := BitVec 16) 2 (i9.add 4) (-(7 : BitVec 16))
    let i11 ← pure i2
    let i12 ← pure i11
    let _i13 ← Zig.callM (put__anon_131d81e78cf3 i12 p1)
    let i14 ← pure (i2)
    let i15 ← pure (i14)
    let i16 ← pure i15
    let i17 ← pure (i16)
    let i18 ← Zig.callM (word__anon_7823ce796f21 i17)
    let i19 ← pure i2
    let i20 ← pure i19
    let i21 ← Zig.callM (get__anon_af1c3565179b i20)
    let i22 ← pure (i21)
    let i23 ← Zig.intCast false false 64 i22 (safe := false)
    let i24 ← pure (Zig.shl i23 (48 : BitVec 6))
    let i25 ← pure (i18 ^^^ i24)
    pure (.ret i25)) : Zig.MM i16LanesLocals i16LanesExit).run' { (default : i16LanesLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] i16Lanes

structure put__anon_5d60462524e7Locals where
  deriving Inhabited

inductive put__anon_5d60462524e7Exit where
  | ret

def put__anon_5d60462524e7 (p0 : Zig.Ptr) (p1 : BitVec 24) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; Zig.store (α := BitVec 24) 4 (p0.add 4) p1)
    pure .ret) : Zig.MM put__anon_5d60462524e7Locals put__anon_5d60462524e7Exit).run' (default : put__anon_5d60462524e7Locals)
  match e with
  | .ret => pure ()

attribute [zig_run] put__anon_5d60462524e7

structure i24LanesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive i24LanesExit where
  | ret (v : BitVec 64)

def i24Lanes (p0 : BitVec 32) (p1 : BitVec 32) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 16 16
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← (letI : Zig.Enc (Vector (Zig.Vec (BitVec 24) 2) 1) := Zig.Enc.vectorWith 1 (@Zig.Vec.stridedEnc (BitVec 24) (Zig.intEncExt .little true 24) 2 16); Zig.storeUndef (Vector (Zig.Vec (BitVec 24) 2) 1) 16 i2)
    let i4 ← pure i2
    let i5 ← pure i4
    let i6 ← pure (Zig.trunc 24 p0)
    let _i7 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; Zig.store (α := BitVec 24) 4 i5 i6)
    let i8 ← pure i4
    let _i9 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little true 24; Zig.store (α := BitVec 24) 4 (i8.add 4) (74565 : BitVec 24))
    let i10 ← pure i2
    let i11 ← pure i10
    let i12 ← pure (Zig.trunc 24 p1)
    let _i13 ← Zig.callM (put__anon_5d60462524e7 i11 i12)
    let i14 ← pure (i2)
    let i15 ← pure (i14)
    let i16 ← pure i15
    let i17 ← pure (i16)
    let i18 ← Zig.callM (word__anon_6f9c3cef3627 i17)
    let i19 ← pure i2
    let i20 ← pure i19
    let i21 ← Zig.callM (get__anon_966cf97ce110 i20)
    let i22 ← Zig.intCast true true 32 i21 (safe := false)
    let i23 ← pure (i22)
    let i24 ← Zig.intCast false false 64 i23 (safe := false)
    let i25 ← pure (Zig.addWrap i18 i24)
    pure (.ret i25)) : Zig.MM i24LanesLocals i24LanesExit).run' { (default : i24LanesLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] i24Lanes

structure put__anon_b6a1087f4dd1Locals where
  deriving Inhabited

inductive put__anon_b6a1087f4dd1Exit where
  | ret

def put__anon_b6a1087f4dd1 (p0 : Zig.Ptr) (p1 : BitVec 9) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← (letI : Zig.Enc (BitVec 9) := Zig.intEncExt .little true 9; Zig.store (α := BitVec 9) 2 (p0.add 4) p1)
    pure .ret) : Zig.MM put__anon_b6a1087f4dd1Locals put__anon_b6a1087f4dd1Exit).run' (default : put__anon_b6a1087f4dd1Locals)
  match e with
  | .ret => pure ()

attribute [zig_run] put__anon_b6a1087f4dd1

structure i9LanesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive i9LanesExit where
  | ret (v : BitVec 64)

def i9Lanes (p0 : BitVec 16) (p1 : BitVec 16) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 16 16
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← (letI : Zig.Enc (Vector (Zig.Vec (BitVec 9) 3) 1) := Zig.Enc.vectorWith 1 (@Zig.Vec.stridedEnc (BitVec 9) (Zig.intEncExt .little true 9) 3 16); Zig.storeUndef (Vector (Zig.Vec (BitVec 9) 3) 1) 16 i2)
    let i4 ← pure i2
    let i5 ← pure i4
    let i6 ← pure (Zig.trunc 9 p0)
    let _i7 ← (letI : Zig.Enc (BitVec 9) := Zig.intEncExt .little true 9; Zig.store (α := BitVec 9) 2 i5 i6)
    let i8 ← pure i4
    let _i9 ← (letI : Zig.Enc (BitVec 9) := Zig.intEncExt .little true 9; Zig.store (α := BitVec 9) 2 (i8.add 2) (-(3 : BitVec 9)))
    let i10 ← pure i4
    let _i11 ← (letI : Zig.Enc (BitVec 9) := Zig.intEncExt .little true 9; Zig.store (α := BitVec 9) 2 (i10.add 4) (100 : BitVec 9))
    let i12 ← pure i2
    let i13 ← pure i12
    let i14 ← pure (Zig.trunc 9 p1)
    let _i15 ← Zig.callM (put__anon_b6a1087f4dd1 i13 i14)
    let i16 ← pure (i2)
    let i17 ← pure (i16)
    let i18 ← pure i17
    let i19 ← pure (i18)
    let i20 ← Zig.callM (word__anon_7823ce796f21 i19)
    let i21 ← pure i2
    let i22 ← pure i21
    let i23 ← Zig.callM (get__anon_e48ce309b00f i22)
    let i24 ← Zig.intCast true true 16 i23 (safe := false)
    let i25 ← pure (i24)
    let i26 ← Zig.intCast false false 64 i25 (safe := false)
    let i27 ← pure (Zig.shl i26 (48 : BitVec 6))
    let i28 ← pure (i20 ^^^ i27)
    pure (.ret i28)) : Zig.MM i9LanesLocals i9LanesExit).run' { (default : i9LanesLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] i9Lanes

structure put__anon_1666f147ed73Locals where
  deriving Inhabited

inductive put__anon_1666f147ed73Exit where
  | ret

def put__anon_1666f147ed73 (p0 : Zig.Ptr) (p1 : BitVec 9) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← (letI : Zig.Enc (BitVec 9) := Zig.intEncExt .little false 9; Zig.store (α := BitVec 9) 2 (p0.add 2) p1)
    pure .ret) : Zig.MM put__anon_1666f147ed73Locals put__anon_1666f147ed73Exit).run' (default : put__anon_1666f147ed73Locals)
  match e with
  | .ret => pure ()

attribute [zig_run] put__anon_1666f147ed73

structure put__anon_1dd72230d1a6Locals where
  deriving Inhabited

inductive put__anon_1dd72230d1a6Exit where
  | ret

def put__anon_1dd72230d1a6 (p0 : Zig.Ptr) (p1 : BitVec 8) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← Zig.store (α := BitVec 8) 1 (p0.add 3) p1
    pure .ret) : Zig.MM put__anon_1dd72230d1a6Locals put__anon_1dd72230d1a6Exit).run' (default : put__anon_1dd72230d1a6Locals)
  match e with
  | .ret => pure ()

attribute [zig_run] put__anon_1dd72230d1a6

structure put__anon_301b2f7e91d1Locals where
  deriving Inhabited

inductive put__anon_301b2f7e91d1Exit where
  | ret

def put__anon_301b2f7e91d1 (p0 : Zig.Ptr) (p1 : BitVec 1) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← (letI : Zig.Enc (BitVec 1) := Zig.intEncExt .little false 1; Zig.store (α := BitVec 1) 1 (p0.add 8) p1)
    pure .ret) : Zig.MM put__anon_301b2f7e91d1Locals put__anon_301b2f7e91d1Exit).run' (default : put__anon_301b2f7e91d1Locals)
  match e with
  | .ret => pure ()

attribute [zig_run] put__anon_301b2f7e91d1

structure put__anon_6b61bac934b0Locals where
  deriving Inhabited

inductive put__anon_6b61bac934b0Exit where
  | ret

def put__anon_6b61bac934b0 (p0 : Zig.Ptr) (p1 : BitVec 65) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← (letI : Zig.Enc (BitVec 65) := Zig.intEncExt .little false 65; Zig.store (α := BitVec 65) 16 (p0.add 16) p1)
    pure .ret) : Zig.MM put__anon_6b61bac934b0Locals put__anon_6b61bac934b0Exit).run' (default : put__anon_6b61bac934b0Locals)
  match e with
  | .ret => pure ()

attribute [zig_run] put__anon_6b61bac934b0

structure put__anon_bf460f672491Locals where
  deriving Inhabited

inductive put__anon_bf460f672491Exit where
  | ret

def put__anon_bf460f672491 (p0 : Zig.Ptr) (p1 : BitVec 64) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← Zig.store (α := BitVec 64) 8 (p0.add 16) p1
    pure .ret) : Zig.MM put__anon_bf460f672491Locals put__anon_bf460f672491Exit).run' (default : put__anon_bf460f672491Locals)
  match e with
  | .ret => pure ()

attribute [zig_run] put__anon_bf460f672491

structure put__anon_d67a2a8ac51cLocals where
  deriving Inhabited

inductive put__anon_d67a2a8ac51cExit where
  | ret

def put__anon_d67a2a8ac51c (p0 : Zig.Ptr) (p1 : BitVec 24) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.store (α := BitVec 24) 4 p0 p1)
    pure .ret) : Zig.MM put__anon_d67a2a8ac51cLocals put__anon_d67a2a8ac51cExit).run' (default : put__anon_d67a2a8ac51cLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] put__anon_d67a2a8ac51c

structure put__anon_e60699f8111fLocals where
  deriving Inhabited

inductive put__anon_e60699f8111fExit where
  | ret

def put__anon_e60699f8111f (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← Zig.store (α := BitVec 32) 4 (p0.add 28) p1
    pure .ret) : Zig.MM put__anon_e60699f8111fLocals put__anon_e60699f8111fExit).run' (default : put__anon_e60699f8111fLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] put__anon_e60699f8111f

structure put__anon_f8f7f5b638bbLocals where
  deriving Inhabited

inductive put__anon_f8f7f5b638bbExit where
  | ret

def put__anon_f8f7f5b638bb (p0 : Zig.Ptr) (p1 : BitVec 128) : Zig.MemM (Unit) := do
  let e ← ((do
    let _i2 ← Zig.store (α := BitVec 128) 16 (p0.add 16) p1
    pure .ret) : Zig.MM put__anon_f8f7f5b638bbLocals put__anon_f8f7f5b638bbExit).run' (default : put__anon_f8f7f5b638bbLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] put__anon_f8f7f5b638bb

structure u128LanesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u128LanesExit where
  | ret (v : BitVec 64)

def u128Lanes (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 32 16
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← (letI : Zig.Enc (Vector (Zig.Vec (BitVec 128) 2) 1) := Zig.Enc.vectorWith 1 (@Zig.Vec.stridedEnc (BitVec 128) ((inferInstance : Zig.Enc (BitVec 128))) 2 16); Zig.storeUndef (Vector (Zig.Vec (BitVec 128) 2) 1) 16 i2)
    let i4 ← pure i2
    let i5 ← pure i4
    let i6 ← Zig.intCast false false 128 p0 (safe := false)
    let _i7 ← Zig.store (α := BitVec 128) 16 i5 i6
    let i8 ← pure i4
    let _i9 ← Zig.store (α := BitVec 128) 16 (i8.add 16) (9 : BitVec 128)
    let i10 ← pure i2
    let i11 ← pure i10
    let i12 ← Zig.intCast false false 128 p1 (safe := false)
    let i13 ← pure (Zig.shl i12 (64 : BitVec 7))
    let i14 ← Zig.intCast false false 128 p0 (safe := false)
    let i15 ← pure (i13 ||| i14)
    let _i16 ← Zig.callM (put__anon_f8f7f5b638bb i11 i15)
    let i17 ← pure (i2)
    let i18 ← pure i2
    let i19 ← pure i18
    let i20 ← Zig.callM (get__anon_657ea62f79c6 i19)
    let i21 ← pure (i17)
    let i22 ← Zig.callM (Zig.ptrProject i21 (·.elem 1 (24 : BitVec 64)))
    let i23 ← pure (i22)
    let i24 ← Zig.callM (word__anon_6f9c3cef3627 i23)
    let i25 ← pure (Zig.trunc 64 i20)
    let i26 ← pure (i24 ^^^ i25)
    let i27 ← pure (Zig.shr false i20 (64 : BitVec 7))
    let i28 ← pure (Zig.trunc 64 i27)
    let i29 ← pure (Zig.shl i28 (1 : BitVec 6))
    let i30 ← pure (i26 ^^^ i29)
    pure (.ret i30)) : Zig.MM u128LanesLocals u128LanesExit).run' { (default : u128LanesLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] u128Lanes

structure u1LanesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u1LanesExit where
  | ret (v : BitVec 64)

def u1Lanes (p0 : BitVec 8) (p1 : BitVec 8) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 16 16
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← (letI : Zig.Enc (Vector (Zig.Vec (BitVec 1) 9) 1) := Zig.Enc.vectorWith 1 (@Zig.Vec.stridedEnc (BitVec 1) (Zig.intEncExt .little false 1) 9 16); Zig.storeUndef (Vector (Zig.Vec (BitVec 1) 9) 1) 16 i2)
    let i4 ← pure i2
    let i5 ← pure i4
    let i6 ← pure (Zig.trunc 1 p0)
    let _i7 ← (letI : Zig.Enc (BitVec 1) := Zig.intEncExt .little false 1; Zig.store (α := BitVec 1) 1 i5 i6)
    let i8 ← pure i4
    let _i9 ← (letI : Zig.Enc (BitVec 1) := Zig.intEncExt .little false 1; Zig.store (α := BitVec 1) 1 (i8.add 1) (0 : BitVec 1))
    let i10 ← pure i4
    let _i11 ← (letI : Zig.Enc (BitVec 1) := Zig.intEncExt .little false 1; Zig.store (α := BitVec 1) 1 (i10.add 2) (1 : BitVec 1))
    let i12 ← pure i4
    let _i13 ← (letI : Zig.Enc (BitVec 1) := Zig.intEncExt .little false 1; Zig.store (α := BitVec 1) 1 (i12.add 3) (0 : BitVec 1))
    let i14 ← pure i4
    let _i15 ← (letI : Zig.Enc (BitVec 1) := Zig.intEncExt .little false 1; Zig.store (α := BitVec 1) 1 (i14.add 4) (1 : BitVec 1))
    let i16 ← pure i4
    let _i17 ← (letI : Zig.Enc (BitVec 1) := Zig.intEncExt .little false 1; Zig.store (α := BitVec 1) 1 (i16.add 5) (0 : BitVec 1))
    let i18 ← pure i4
    let _i19 ← (letI : Zig.Enc (BitVec 1) := Zig.intEncExt .little false 1; Zig.store (α := BitVec 1) 1 (i18.add 6) (1 : BitVec 1))
    let i20 ← pure i4
    let _i21 ← (letI : Zig.Enc (BitVec 1) := Zig.intEncExt .little false 1; Zig.store (α := BitVec 1) 1 (i20.add 7) (0 : BitVec 1))
    let i22 ← pure i4
    let _i23 ← (letI : Zig.Enc (BitVec 1) := Zig.intEncExt .little false 1; Zig.store (α := BitVec 1) 1 (i22.add 8) (0 : BitVec 1))
    let i24 ← pure i2
    let i25 ← pure i24
    let i26 ← pure (Zig.trunc 1 p1)
    let _i27 ← Zig.callM (put__anon_301b2f7e91d1 i25 i26)
    let i28 ← pure (i2)
    let i29 ← pure (i28)
    let i30 ← pure i29
    let i31 ← pure (i30)
    let i32 ← Zig.callM (word__anon_6f9c3cef3627 i31)
    let i33 ← Zig.callM (Zig.load (BitVec 8) 1 (i28.elem 1 (8 : BitVec 64)))
    let i34 ← Zig.intCast false false 64 i33 (safe := false)
    let i35 ← pure (Zig.shl i34 (56 : BitVec 6))
    let i36 ← pure (i32 ^^^ i35)
    let i37 ← pure i2
    let i38 ← pure i37
    let i39 ← Zig.callM (get__anon_e82343eaceaf i38)
    let i40 ← Zig.intCast false false 64 i39 (safe := false)
    let i41 ← pure (Zig.shl i40 (48 : BitVec 6))
    let i42 ← pure (i36 ^^^ i41)
    pure (.ret i42)) : Zig.MM u1LanesLocals u1LanesExit).run' { (default : u1LanesLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] u1Lanes

structure u24LanesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u24LanesExit where
  | ret (v : BitVec 64)

def u24Lanes (p0 : BitVec 32) (p1 : BitVec 32) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 16 16
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← (letI : Zig.Enc (Vector (Zig.Vec (BitVec 24) 3) 1) := Zig.Enc.vectorWith 1 (@Zig.Vec.stridedEnc (BitVec 24) (Zig.intEncExt .little false 24) 3 16); Zig.storeUndef (Vector (Zig.Vec (BitVec 24) 3) 1) 16 i2)
    let i4 ← pure i2
    let i5 ← pure i4
    let _i6 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.store (α := BitVec 24) 4 i5 (1 : BitVec 24))
    let i7 ← pure i4
    let _i8 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.store (α := BitVec 24) 4 (i7.add 4) (2 : BitVec 24))
    let i9 ← pure i4
    let i10 ← pure (Zig.trunc 24 p1)
    let _i11 ← (letI : Zig.Enc (BitVec 24) := Zig.intEncExt .little false 24; Zig.store (α := BitVec 24) 4 (i9.add 8) i10)
    let i12 ← pure i2
    let i13 ← pure i12
    let i14 ← pure (Zig.trunc 24 p0)
    let _i15 ← Zig.callM (put__anon_d67a2a8ac51c i13 i14)
    let i16 ← pure (i2)
    let i17 ← pure i2
    let i18 ← pure i17
    let i19 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i18)))
    let i20 ← pure i2
    let i21 ← pure i20
    let i22 ← Zig.callM (do pure (BitVec.ofInt 64 (← Zig.ptrAddr i21)))
    let i23 ← pure (Zig.subWrap i19 i22)
    let i24 ← pure (i23)
    let i25 ← pure (i16)
    let i26 ← pure i25
    let i27 ← pure (i26)
    let i28 ← Zig.callM (word__anon_6f9c3cef3627 i27)
    let i29 ← pure i2
    let i30 ← pure i29
    let i31 ← Zig.callM (get__anon_8626f135b866 i30)
    let i32 ← Zig.intCast false false 64 i31 (safe := false)
    let i33 ← pure (Zig.shl i32 (32 : BitVec 6))
    let i34 ← pure (i28 ^^^ i33)
    let i35 ← pure (Zig.shl i24 (60 : BitVec 6))
    let i36 ← pure (i34 ^^^ i35)
    pure (.ret i36)) : Zig.MM u24LanesLocals u24LanesExit).run' { (default : u24LanesLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] u24Lanes

structure u32LanesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u32LanesExit where
  | ret (v : BitVec 64)

def u32Lanes (p0 : BitVec 32) (p1 : BitVec 32) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 32 16
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← (letI : Zig.Enc (Vector (Zig.Vec (BitVec 32) 8) 1) := Zig.Enc.vectorWith 1 (@Zig.Vec.stridedEnc (BitVec 32) ((inferInstance : Zig.Enc (BitVec 32))) 8 16); Zig.storeUndef (Vector (Zig.Vec (BitVec 32) 8) 1) 16 i2)
    let i4 ← pure i2
    let i5 ← pure i4
    let _i6 ← Zig.store (α := BitVec 32) 4 i5 p0
    let i7 ← pure i4
    let _i8 ← Zig.store (α := BitVec 32) 4 (i7.add 4) (1 : BitVec 32)
    let i9 ← pure i4
    let _i10 ← Zig.store (α := BitVec 32) 4 (i9.add 8) (2 : BitVec 32)
    let i11 ← pure i4
    let _i12 ← Zig.store (α := BitVec 32) 4 (i11.add 12) (3 : BitVec 32)
    let i13 ← pure i4
    let _i14 ← Zig.store (α := BitVec 32) 4 (i13.add 16) (4 : BitVec 32)
    let i15 ← pure i4
    let _i16 ← Zig.store (α := BitVec 32) 4 (i15.add 20) (5 : BitVec 32)
    let i17 ← pure i4
    let i18 ← pure (p0 ^^^ (65535 : BitVec 32))
    let _i19 ← Zig.store (α := BitVec 32) 4 (i17.add 24) i18
    let i20 ← pure i4
    let _i21 ← Zig.store (α := BitVec 32) 4 (i20.add 28) (7 : BitVec 32)
    let i22 ← pure i2
    let i23 ← pure i22
    let _i24 ← Zig.callM (put__anon_e60699f8111f i23 p1)
    let i25 ← pure (i2)
    let i26 ← pure (i25)
    let i27 ← Zig.callM (Zig.ptrProject i26 (·.elem 1 (28 : BitVec 64)))
    let i28 ← pure (i27)
    let i29 ← Zig.callM (word__anon_1f15afa2206a i28)
    let i30 ← pure i2
    let i31 ← pure i30
    let i32 ← Zig.callM (get__anon_9085e5915c69 i31)
    let i33 ← Zig.intCast false false 64 i32 (safe := false)
    let i34 ← pure (Zig.shl i33 (32 : BitVec 6))
    let i35 ← pure (i29 ||| i34)
    pure (.ret i35)) : Zig.MM u32LanesLocals u32LanesExit).run' { (default : u32LanesLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] u32Lanes

structure u64LanesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u64LanesExit where
  | ret (v : BitVec 64)

def u64Lanes (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 32 16
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← (letI : Zig.Enc (Vector (Zig.Vec (BitVec 64) 3) 1) := Zig.Enc.vectorWith 1 (@Zig.Vec.stridedEnc (BitVec 64) ((inferInstance : Zig.Enc (BitVec 64))) 3 16); Zig.storeUndef (Vector (Zig.Vec (BitVec 64) 3) 1) 16 i2)
    let i4 ← pure i2
    let i5 ← pure i4
    let _i6 ← Zig.store (α := BitVec 64) 8 i5 p0
    let i7 ← pure i4
    let _i8 ← Zig.store (α := BitVec 64) 8 (i7.add 8) (85 : BitVec 64)
    let i9 ← pure i4
    let _i10 ← Zig.store (α := BitVec 64) 8 (i9.add 16) (102 : BitVec 64)
    let i11 ← pure i2
    let i12 ← pure i11
    let _i13 ← Zig.callM (put__anon_bf460f672491 i12 p1)
    let i14 ← pure (i2)
    let i15 ← pure (i14)
    let i16 ← Zig.callM (Zig.ptrProject i15 (·.elem 1 (16 : BitVec 64)))
    let i17 ← pure (i16)
    let i18 ← Zig.callM (word__anon_6f9c3cef3627 i17)
    let i19 ← pure i2
    let i20 ← pure i19
    let i21 ← Zig.callM (get__anon_8f8867eb8f09 i20)
    let i22 ← pure i2
    let i23 ← pure i22
    let i24 ← Zig.callM (get__anon_4edf6fb5b2f9 i23)
    let i25 ← pure (Zig.addWrap i21 i24)
    let i26 ← pure (i18 ^^^ i25)
    pure (.ret i26)) : Zig.MM u64LanesLocals u64LanesExit).run' { (default : u64LanesLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] u64Lanes

structure u65LanesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u65LanesExit where
  | ret (v : BitVec 64)
  | br29

def u65Lanes (p0 : BitVec 64) (p1 : BitVec 64) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 32 16
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← (letI : Zig.Enc (Vector (Zig.Vec (BitVec 65) 2) 1) := Zig.Enc.vectorWith 1 (@Zig.Vec.stridedEnc (BitVec 65) (Zig.intEncExt .little false 65) 2 16); Zig.storeUndef (Vector (Zig.Vec (BitVec 65) 2) 1) 16 i2)
    let i4 ← pure i2
    let i5 ← pure i4
    let i6 ← Zig.intCast false false 65 p0 (safe := false)
    let _i7 ← (letI : Zig.Enc (BitVec 65) := Zig.intEncExt .little false 65; Zig.store (α := BitVec 65) 16 i5 i6)
    let i8 ← pure i4
    let _i9 ← (letI : Zig.Enc (BitVec 65) := Zig.intEncExt .little false 65; Zig.store (α := BitVec 65) 16 (i8.add 16) (3 : BitVec 65))
    let i10 ← pure i2
    let i11 ← pure i10
    let i12 ← Zig.intCast false false 65 p1 (safe := false)
    let i13 ← pure (i12 ||| (18446744073709551616 : BitVec 65))
    let _i14 ← Zig.callM (put__anon_6b61bac934b0 i11 i13)
    let i15 ← pure (i2)
    let i16 ← pure i2
    let i17 ← pure i16
    let i18 ← Zig.callM (get__anon_0909c7579f1b i17)
    let i19 ← pure (i15)
    let i20 ← Zig.callM (Zig.ptrProject i19 (·.elem 1 (16 : BitVec 64)))
    let i21 ← pure (i20)
    let i22 ← Zig.callM (word__anon_6f9c3cef3627 i21)
    let i23 ← Zig.callM (Zig.load (BitVec 8) 1 (i15.elem 1 (24 : BitVec 64)))
    let i24 ← Zig.intCast false false 64 i23 (safe := false)
    let i25 ← pure (Zig.shl i24 (56 : BitVec 6))
    let i26 ← pure (i22 ^^^ i25)
    let i27 ← pure (Zig.shr false i18 (1 : BitVec 7))
    let i28 ← pure (Zig.lt false (1 : BitVec 7) (65 : BitVec 7))
    match ← ((do
      if i28 then (do
        pure .br29)
      else (do
        throw (.site u65LanesLocals 32 .overflow))) : Zig.MM u65LanesLocals u65LanesExit) with
    | .br29 => (do
      let i34 ← pure (Zig.trunc 64 i27)
      let i35 ← pure (i26 ^^^ i34)
      pure (.ret i35))
    | e => pure e) : Zig.MM u65LanesLocals u65LanesExit).run' { (default : u65LanesLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] u65Lanes

structure u8LanesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u8LanesExit where
  | ret (v : BitVec 64)

def u8Lanes (p0 : BitVec 8) (p1 : BitVec 8) : Zig.MemM (BitVec 64) := do
  let s2 ← Zig.allocStack 16 16
  let e ← ((do
    let i2 ← pure (← get).v
    let _i3 ← (letI : Zig.Enc (Vector (Zig.Vec (BitVec 8) 5) 1) := Zig.Enc.vectorWith 1 (@Zig.Vec.stridedEnc (BitVec 8) ((inferInstance : Zig.Enc (BitVec 8))) 5 16); Zig.storeUndef (Vector (Zig.Vec (BitVec 8) 5) 1) 16 i2)
    let i4 ← pure i2
    let i5 ← pure i4
    let _i6 ← Zig.store (α := BitVec 8) 1 i5 p0
    let i7 ← pure i4
    let i8 ← pure (Zig.addWrap p0 (1 : BitVec 8))
    let _i9 ← Zig.store (α := BitVec 8) 1 (i7.add 1) i8
    let i10 ← pure i4
    let i11 ← pure (Zig.addWrap p0 (2 : BitVec 8))
    let _i12 ← Zig.store (α := BitVec 8) 1 (i10.add 2) i11
    let i13 ← pure i4
    let i14 ← pure (Zig.addWrap p0 (3 : BitVec 8))
    let _i15 ← Zig.store (α := BitVec 8) 1 (i13.add 3) i14
    let i16 ← pure i4
    let i17 ← pure (Zig.addWrap p0 (4 : BitVec 8))
    let _i18 ← Zig.store (α := BitVec 8) 1 (i16.add 4) i17
    let i19 ← pure i2
    let i20 ← pure i19
    let _i21 ← Zig.callM (put__anon_1dd72230d1a6 i20 p1)
    let i22 ← pure (i2)
    let i23 ← pure (i22)
    let i24 ← pure i23
    let i25 ← pure (i24)
    let i26 ← Zig.callM (word__anon_09386f8b775b i25)
    let i27 ← pure i2
    let i28 ← pure i27
    let i29 ← Zig.callM (get__anon_82ce1ed25649 i28)
    let i30 ← Zig.intCast false false 64 i29 (safe := false)
    let i31 ← pure (Zig.shl i30 (40 : BitVec 6))
    let i32 ← pure (i26 ||| i31)
    pure (.ret i32)) : Zig.MM u8LanesLocals u8LanesExit).run' { (default : u8LanesLocals) with v := s2 }
  Zig.free s2
  match e with
  | .ret v => pure v

attribute [zig_run] u8Lanes

structure u9LanesLocals where
  v : Zig.Ptr
  deriving Inhabited

inductive u9LanesExit where
  | ret (v : BitVec 64)

def u9Lanes (p0 : BitVec 16) (p1 : BitVec 16) (p2 : BitVec 16) : Zig.MemM (BitVec 64) := do
  let s3 ← Zig.allocStack 16 16
  let e ← ((do
    let i3 ← pure (← get).v
    let _i4 ← (letI : Zig.Enc (Vector (Zig.Vec (BitVec 9) 3) 1) := Zig.Enc.vectorWith 1 (@Zig.Vec.stridedEnc (BitVec 9) (Zig.intEncExt .little false 9) 3 16); Zig.storeUndef (Vector (Zig.Vec (BitVec 9) 3) 1) 16 i3)
    let i5 ← pure i3
    let i6 ← pure i5
    let i7 ← pure (Zig.trunc 9 p0)
    let _i8 ← (letI : Zig.Enc (BitVec 9) := Zig.intEncExt .little false 9; Zig.store (α := BitVec 9) 2 i6 i7)
    let i9 ← pure i5
    let i10 ← pure (Zig.trunc 9 p1)
    let _i11 ← (letI : Zig.Enc (BitVec 9) := Zig.intEncExt .little false 9; Zig.store (α := BitVec 9) 2 (i9.add 2) i10)
    let i12 ← pure i5
    let _i13 ← (letI : Zig.Enc (BitVec 9) := Zig.intEncExt .little false 9; Zig.store (α := BitVec 9) 2 (i12.add 4) (421 : BitVec 9))
    let i14 ← pure i3
    let i15 ← pure i14
    let i16 ← pure (Zig.trunc 9 p2)
    let _i17 ← Zig.callM (put__anon_1666f147ed73 i15 i16)
    let i18 ← pure (i3)
    let i19 ← pure (i18)
    let i20 ← pure i19
    let i21 ← pure (i20)
    let i22 ← Zig.callM (word__anon_7823ce796f21 i21)
    let i23 ← pure i3
    let i24 ← pure i23
    let i25 ← Zig.callM (get__anon_861c82c5ac4f i24)
    let i26 ← Zig.intCast false false 64 i25 (safe := false)
    let i27 ← pure (Zig.shl i26 (48 : BitVec 6))
    let i28 ← pure (i22 ||| i27)
    pure (.ret i28)) : Zig.MM u9LanesLocals u9LanesExit).run' { (default : u9LanesLocals) with v := s3 }
  Zig.free s3
  match e with
  | .ret v => pure v

attribute [zig_run] u9Lanes

end StridedLanes